import Proof.WF
import Proof.Decode
import Proof.Core
import Proof.Approx

/-!
# Correctness of the reduction from REACHd
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

attribute [local instance] Spec.encStr

variable {P : Problem.Param} {tc : Problem.TwoCycle P.q} {c : ℕ}
  {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

/-! ### Gadget nodes as bit positions -/

section Nodes

variable (m0 : A)

/-- The kind and the coordinate of a gadget node (the coordinate of `top` is `m0`). -/
def nodeKind : Gadget.Node A → Kind × A
  | .vtx x => (.vtx, x)
  | .esc x => (.esc, x)
  | .top => (.top, m0)

theorem toNode_nodeKind (n : Gadget.Node A) : (nodeKind m0 n).1.toNode (nodeKind m0 n).2 = n := by
  cases n <;> rfl

theorem nodeKind_inj : Function.Injective (nodeKind m0) := by
  intro a b h
  rw [← toNode_nodeKind m0 a, h, toNode_nodeKind]

variable (P tc c)

/-- The bit position of a gadget node. -/
def nodePos (n : Gadget.Node A) : (interp P tc c).MapRel A :=
  posN P tc c (nodeKind m0 n).1 (nodeKind m0 n).2

/-- The bit position of a pair of gadget nodes. -/
def pairPos (a b : Gadget.Node A) : (interp P tc c).MapRel A :=
  posP P tc c (nodeKind m0 a).1 (nodeKind m0 b).1 (nodeKind m0 a).2 (nodeKind m0 b).2

variable {P tc c}

theorem posN_inj {k k' : Kind} {a a' : A} (h : posN P tc c k a = posN P tc c k' a') :
    k = k' ∧ a = a' := by
  obtain ⟨h1, h2, _⟩ := (eq_posN _ k' a').mp h
  have : OTag.node (n := P.q.length) (c := c) k = .node k' := h1
  injection this with h3
  exact ⟨h3, h2⟩

theorem posP_inj {k₁ k₂ k₁' k₂' : Kind} {a b a' b' : A}
    (h : posP P tc c k₁ k₂ a b = posP P tc c k₁' k₂' a' b') :
    k₁ = k₁' ∧ k₂ = k₂' ∧ a = a' ∧ b = b' := by
  obtain ⟨h1, h2, h3⟩ := (eq_posP _ k₁' k₂' a' b').mp h
  have : OTag.pair (n := P.q.length) (c := c) k₁ k₂ = .pair k₁' k₂' := h1
  injection this with h4 h5
  exact ⟨h4, h5, h2, h3⟩

theorem nodePos_inj {a b : Gadget.Node A} (h : nodePos P tc c m0 a = nodePos P tc c m0 b) :
    a = b := by
  obtain ⟨h1, h2⟩ := posN_inj h
  exact nodeKind_inj m0 (Prod.ext h1 h2)

theorem pairPos_inj {a b a' b' : Gadget.Node A}
    (h : pairPos P tc c m0 a b = pairPos P tc c m0 a' b') : a = a' ∧ b = b' := by
  obtain ⟨h1, h2, h3, h4⟩ := posP_inj h
  exact ⟨nodeKind_inj m0 (Prod.ext h1 h3), nodeKind_inj m0 (Prod.ext h2 h4)⟩

theorem posN_canon (hm0 : ∀ a, m0 ≤ a) {k : Kind} {w : A} (hc : k = .top → ∀ a : A, w ≤ a) :
    posN P tc c k w = nodePos P tc c m0 (k.toNode w) := by
  cases k with
  | vtx => rfl
  | esc => rfl
  | top =>
    have : w = m0 := le_antisymm (hc rfl m0) (hm0 w)
    subst this; rfl

theorem posP_canon (hm0 : ∀ a, m0 ≤ a) {k₁ k₂ : Kind} {w₁ w₂ : A}
    (hc₁ : k₁ = .top → ∀ a : A, w₁ ≤ a) (hc₂ : k₂ = .top → ∀ a : A, w₂ ≤ a) :
    posP P tc c k₁ k₂ w₁ w₂ = pairPos P tc c m0 (k₁.toNode w₁) (k₂.toNode w₂) := by
  have e1 : nodeKind m0 (k₁.toNode w₁) = (k₁, w₁) := by
    cases k₁ with
    | vtx => rfl
    | esc => rfl
    | top =>
      have : w₁ = m0 := le_antisymm (hc₁ rfl m0) (hm0 w₁)
      subst this; rfl
  have e2 : nodeKind m0 (k₂.toNode w₂) = (k₂, w₂) := by
    cases k₂ with
    | vtx => rfl
    | esc => rfl
    | top =>
      have : w₂ = m0 := le_antisymm (hc₂ rfl m0) (hm0 w₂)
      subst this; rfl
  simp only [pairPos, e1, e2]

theorem posN_notFact (k : Kind) (a : A) : ¬ Spec.IsFact (q := P) (posN P tc c k a) := by
  rw [isFact_iff']; simp [posN, OTag.isPos]

theorem posP_notFact (k₁ k₂ : Kind) (a b : A) :
    ¬ Spec.IsFact (q := P) (posP P tc c k₁ k₂ a b) := by
  rw [isFact_iff']; simp [posP, OTag.isPos]

theorem posPad_notFact (i : Fin c) (a : A) : ¬ Spec.IsFact (q := P) (posPad P tc c i a) := by
  rw [isFact_iff']; simp [posPad, OTag.isPos]

end Nodes

/-! ### The values -/

section Values

variable {D : Problem.Instance} (hs : Spec.Shaped P D)
  (e : (interp P tc c).MapRel A ≃[Spec.L P] Fin (Spec.card P D)) (m0 : A)

/-- The number whose single bit is at the position `y`. -/
noncomputable def val (y : (interp P tc c).MapRel A) : ℕ := 2 ^ ((e y : ℕ) - D.length)

include hs in
theorem val_inj {y y' : (interp P tc c).MapRel A} (hy : ¬ Spec.IsFact (q := P) y)
    (hy' : ¬ Spec.IsFact (q := P) y') (h : val e y = val e y') : y = y' := by
  have := Nat.pow_right_injective (le_refl 2) h
  rw [isFact_iff hs e] at hy hy'
  apply e.injective
  apply Fin.ext
  omega

/-- The values of the gadget constants. -/
noncomputable def vals : Problem.Vals (Gadget.Node A) where
  c0 := 0
  vN n := val e (nodePos P tc c m0 n)
  vP a b := val e (pairPos P tc c m0 a b)
  vN_inj := fun _ _ h => nodePos_inj m0 (val_inj hs e (posN_notFact _ _) (posN_notFact _ _) h)
  vP_inj := fun _ _ _ _ h => pairPos_inj m0 (val_inj hs e (posP_notFact _ _ _ _)
    (posP_notFact _ _ _ _) h)

variable (hm0 : ∀ a, m0 ≤ a)

include hm0 in
/-- **The fact at the position of a fact element.** -/
theorem read (x : (interp P tc c).MapRel A) (j : Fin P.q.length) (ka kb : Kind)
    (hxt : x.1.1 = .fact j ka kb) :
    ∃ h : (e x : ℕ) < D.length, D[(e x : ℕ)] =
      { rel := (P.q.atom j).rel,
        args := tc.tup (vals hs e m0) j (ka.toNode (x.1.2 0), kb.toNode (x.1.2 1)),
        ann := 2 ^ Spec.width D - 1 } := by
  classical
  have hd := x.2
  change (domF P tc c x.1.1).Realize x.1.2 at hd
  rw [hxt, dom_fact] at hd
  obtain ⟨hca, hcb, _, _, _⟩ := hd
  let vls : Fin (P.q.atom j).arity → Option ((interp P tc c).MapRel A) := fun t =>
    if tc.Fp (varAt P j t) then
      (if tc.Gp (varAt P j t) then none else some (posN P tc c ka (x.1.2 0)))
    else if tc.Gp (varAt P j t) then some (posN P tc c kb (x.1.2 1))
    else some (posP P tc c ka kb (x.1.2 0) (x.1.2 1))
  have hvals : ∀ t y, Spec.Arg j t x y ↔ vls t = some y := by
    intro t y
    rw [arg_fact x y t hxt]
    simp only [vls]
    by_cases hF : tc.Fp (varAt P j t) <;> by_cases hG : tc.Gp (varAt P j t) <;>
      simp only [hF, hG, if_true, if_false, true_and, not_true, not_false_eq_true, false_and,
        and_false, false_or, or_false, reduceCtorEq, Option.some.injEq]
    · constructor
      · rintro ⟨h1, h2, h3⟩; exact ((eq_posN y ka _).mpr ⟨by rw [h1], h2, h3⟩).symm
      · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · constructor
      · rintro ⟨h1, h2, h3⟩; exact ((eq_posN y kb _).mpr ⟨by rw [h1], h2, h3⟩).symm
      · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · constructor
      · rintro ⟨h1, h2, h3⟩; exact ((eq_posP y ka kb _ _).mpr ⟨by rw [h1], h2, h3⟩).symm
      · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  have hvf : ∀ t y, vls t = some y → ¬ Spec.IsFact (q := P) y := by
    intro t y h
    simp only [vls] at h
    split_ifs at h <;> cases h
    · exact posN_notFact _ _
    · exact posN_notFact _ _
    · exact posP_notFact _ _ _ _
  have hann : ∀ y, ¬ Spec.IsFact (q := P) y → Spec.Ann (q := P) x y := by
    intro y hy
    rw [ann_iff']
    rw [isFact_iff'] at hy
    refine ⟨by rw [hxt]; rfl, ?_⟩
    rcases isPos_cases y.1.1 with h | h
    · exact absurd h hy
    · exact h
  obtain ⟨h, hD⟩ := read_fact hs e x j (by rw [isAtom_iff', hxt]; rfl) vls hvals hvf hann
  refine ⟨h, hD.trans ?_⟩
  congr 1
  apply List.ext_getElem
  · simp [Problem.TwoCycle.tup, length_vars]
  intro i h1 h2
  simp only [List.getElem_ofFn, Problem.TwoCycle.tup, List.getElem_map]
  have hi : i < (P.q.atom j).arity := by simpa using h1
  have hv : (P.q.atom j).vars[i]'(by rw [length_vars]; exact hi) = varAt P j ⟨i, hi⟩ := rfl
  rw [hv]
  simp only [vls, Problem.TwoCycle.mu]
  by_cases hF : tc.Fp (varAt P j ⟨i, hi⟩) <;> by_cases hG : tc.Gp (varAt P j ⟨i, hi⟩) <;>
    simp only [hF, hG, if_true, if_false]
  · rfl
  · simp only [vals]; rw [posN_canon m0 hm0 hca]; rfl
  · simp only [vals]; rw [posN_canon m0 hm0 hcb]; rfl
  · simp only [vals]; rw [posP_canon m0 hm0 hca hcb]; rfl

end Values

/-! ### Correctness -/

theorem toDB_ne_zero_iff' {D : Problem.Instance} {v : ℕ} (hv : v ≠ 0)
    (hall : ∀ f ∈ D, f.ann = v) (r : ℕ) (t : List ℕ) :
    D.toDB r t ≠ 0 ↔ ∃ f ∈ D, f.rel = r ∧ f.args = t := by
  constructor
  · exact Problem.toDB_ne_zero
  · rintro ⟨f, hf, rfl, rfl⟩
    have hmem : f.ann ∈ (List.filter (fun g : Problem.Fact => decide (g.rel = f.rel ∧
        g.args = f.args)) D).map Problem.Fact.ann :=
      List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp⟩, rfl⟩
    have := List.le_sum_of_mem hmem
    unfold Problem.Instance.toDB
    rw [hall f hf] at this
    omega

theorem toDB_ge {D : Problem.Instance} {v : ℕ} (hall : ∀ f ∈ D, f.ann = v) (r : ℕ)
    (t : List ℕ) (h : D.toDB r t ≠ 0) : v ≤ D.toDB r t := by
  obtain ⟨f, hf, rfl, rfl⟩ := Problem.toDB_ne_zero h
  have hmem : f.ann ∈ (List.filter (fun g : Problem.Fact => decide (g.rel = f.rel ∧
      g.args = f.args)) D).map Problem.Fact.ann :=
    List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp⟩, rfl⟩
  have := List.le_sum_of_mem hmem
  rw [hall f hf] at this
  exact this

variable [Nonempty A] [Finite A]

theorem correct (hc : P.ε < c) :
    DetReachable A ↔ (Spec.wellFormed P ⊓ Spec.problem P) ((interp P tc c).MapRel A) := by
  classical
  have : Finite (Tag P c) := inferInstance
  have : Finite ((interp P tc c).MapRel A) := RelFOInterpretation.mapRel_finite _ _
  obtain ⟨a0⟩ := ‹Nonempty A›
  have : Nonempty ((interp P tc c).MapRel A) := ⟨posN P tc c .vtx a0⟩
  obtain ⟨m0, hm0⟩ := exists_min_A (A := A)
  have hW := wf_interp (P := P) (tc := tc) (c := c) (A := A)
  rw [DecisionProblem.min_holds]
  have hwf : Spec.wellFormed P ((interp P tc c).MapRel A) := (Spec.realize_wfSentence P).mpr hW
  obtain ⟨D, ⟨e⟩, hprob⟩ := decode P hW
  have hWD := wf_of_equiv P e hW
  have hs := shaped_of_wf hWD
  have hwfD := wellFormed_of_wf hWD
  rw [hprob, Problem.IsYes]
  simp only [hwf, hwfD, true_and]
  -- the facts of `D`
  have hfacts : ∀ f ∈ D, ∃ x : (interp P tc c).MapRel A, ∃ j ka kb,
      x.1.1 = .fact j ka kb ∧ f = Problem.Fact.mk (P.q.atom j).rel
        (tc.tup (vals hs e m0) j (ka.toNode (x.1.2 0), kb.toNode (x.1.2 1)))
        (2 ^ Spec.width D - 1) := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    have hcard := Spec.card_of_shaped P hs
    let x := e.symm (⟨i, by omega⟩ : Fin (Spec.card P D))
    have hex : (e x : ℕ) = i := by simp [x]
    have hxf : Spec.IsFact (q := P) x := by rw [isFact_iff hs e, hex]; exact hi
    rw [isFact_iff'] at hxf
    obtain ⟨j, ka, kb, hxt⟩ := isPos_zero hxf
    obtain ⟨_, hD⟩ := read hs e m0 hm0 x j ka kb hxt
    refine ⟨x, j, ka, kb, hxt, ?_⟩
    rw [← hD]
    simp only [hex]
  have hW1 : 1 ≤ Spec.width D := Spec.one_le_width D
  have hall : ∀ f ∈ D, f.ann = 2 ^ Spec.width D - 1 := by
    intro f hf
    obtain ⟨x, j, ka, kb, _, rfl⟩ := hfacts f hf
    rfl
  have hv0 : 2 ^ Spec.width D - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ Spec.width D := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ Spec.width D := Nat.pow_le_pow_right (by norm_num) hW1
    omega
  -- the support of the database
  have hsupp : ∀ r t, D.toDB r t ≠ 0 ↔ ∃ j e', tc.Allowed (Gadget.R0 SGEdge SGSource SGTarget)
      (Gadget.S0 SGEdge SGTarget) j e' ∧ (P.q.atom j).rel = r ∧ tc.tup (vals hs e m0) j e' = t := by
    intro r t
    rw [toDB_ne_zero_iff' hv0 hall]
    constructor
    · rintro ⟨f, hf, rfl, rfl⟩
      obtain ⟨x, j, ka, kb, hxt, rfl⟩ := hfacts f hf
      have hd := x.2
      change (domF P tc c x.1.1).Realize x.1.2 at hd
      rw [hxt, dom_fact] at hd
      obtain ⟨_, _, _, hRF, hSG⟩ := hd
      refine ⟨j, _, ⟨hRF, fun hjG => hSG ?_ hjG⟩, rfl, rfl⟩
      rw [hjG]; exact tc.F_ne_G.symm
    · rintro ⟨j, ⟨a', b'⟩, ⟨hRF, hSG⟩, rfl, rfl⟩
      let pa : Gadget.Node A := if depA P tc j then a' else .top
      let pb : Gadget.Node A := if depB P tc j then b' else .top
      have hcan : ∀ n : Gadget.Node A, (nodeKind m0 n).1 = .top → ∀ a, (nodeKind m0 n).2 ≤ a := by
        intro n hn a
        cases n with
        | top => exact hm0 a
        | _ => simp [nodeKind] at hn
      have hF : depA P tc tc.F ∧ depB P tc tc.F := by
        obtain ⟨z, hz, hnz⟩ := tc.exists_keyF_not_Gp
        exact ⟨⟨z, Problem.Query.mem_vars_of_key hz, hnz⟩, tc.exists_varF_not_Fp⟩
      have hG : depA P tc tc.G ∧ depB P tc tc.G := by
        obtain ⟨z, hz, hnz⟩ := tc.exists_keyG_not_Fp
        exact ⟨tc.exists_varG_not_Gp, ⟨z, Problem.Query.mem_vars_of_key hz, hnz⟩⟩
      let x : (interp P tc c).MapRel A :=
        ⟨(.fact j (nodeKind m0 pa).1 (nodeKind m0 pb).1, ![(nodeKind m0 pa).2, (nodeKind m0 pb).2]),
          by
            rw [dom_eq]
            dsimp only
            rw [dom_fact]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, toNode_nodeKind]
            refine ⟨hcan pa, hcan pb, ⟨?_, ?_⟩, ?_, ?_⟩
            · by_cases h : depA P tc j
              · exact .inl h
              · right; simp only [pa, if_neg h]; rfl
            · by_cases h : depB P tc j
              · exact .inl h
              · right; simp only [pb, if_neg h]; rfl
            · intro hj
              subst hj
              simp only [pa, pb, if_pos hF.1, if_pos hF.2]
              exact hRF rfl
            · intro _ hj
              subst hj
              simp only [pa, pb, if_pos hG.1, if_pos hG.2]
              exact hSG rfl⟩
      obtain ⟨hlt, hD⟩ := read hs e m0 hm0 x j _ _ rfl
      refine ⟨_, List.getElem_mem hlt, ?_, ?_⟩
      · rw [hD]
      · rw [hD]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, toNode_nodeKind]
        unfold Problem.TwoCycle.tup
        apply List.map_inj_left.mpr
        intro z hz
        apply Problem.TwoCycle.mu_congr
        · by_cases h : depA P tc j
          · right; simp only [pa, if_pos h]
          · left
            by_contra hn
            exact h ⟨z, hz, hn⟩
        · by_cases h : depB P tc j
          · right; simp only [pb, if_pos h]
          · left
            by_contra hn
            exact h ⟨z, hz, hn⟩
  -- the bound on the annotations
  have hcW : c ≤ Spec.width D := by
    have hcard := Spec.card_of_shaped P hs
    let f : Fin c → Fin (Spec.width D) := fun i =>
      ⟨(e (posPad P tc c i m0) : ℕ) - D.length, by
        have h1 := lt_card hs e (posPad P tc c i m0)
        omega⟩
    have hf : Function.Injective f := by
      intro i i' h
      have h' : (e (posPad P tc c i m0) : ℕ) - D.length =
          (e (posPad P tc c i' m0) : ℕ) - D.length := congrArg Fin.val h
      have h1 := posPad_notFact (P := P) (tc := tc) i m0
      have h2 := posPad_notFact (P := P) (tc := tc) i' m0
      rw [isFact_iff hs e] at h1 h2
      have : posPad P tc c i m0 = posPad P tc c i' m0 := by
        apply e.injective; apply Fin.ext; omega
      have := congrArg (fun y => y.1.1) this
      simp only [posPad] at this
      injection this
    have := Fintype.card_le_of_injective f hf
    simpa using this
  have hN : P.ε < ((2 ^ Spec.width D - 1 : ℕ) : ℝ) := by
    have h1 : Spec.width D < 2 ^ Spec.width D := Nat.lt_two_pow_self
    have h2 : c ≤ 2 ^ Spec.width D - 1 := by omega
    have h3 : (c : ℝ) ≤ ((2 ^ Spec.width D - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  rw [Problem.solver_eq_zero_iff P D hwfD _ hN (toDB_ge hall) (Fin.pos tc.F)]
  rw [Problem.core SGEdge SGSource SGTarget P.selfJoinFree tc (vals hs e m0) D.toDB hsupp]
  exact Iff.rfl

end Proof
