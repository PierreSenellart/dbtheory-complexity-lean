import Proof.Positive

/-!
# If PCP has no solution, EqSat does not terminate on the E-graph of `k(ε, ε)`
-/

set_option linter.unusedSimpArgs false

namespace Proof

open Problem Cslib.PostCorrespondence

variable {P : List Dom}

/-- Reachable `k`-configurations. -/
def ReachK (P : List Dom) (t : Pat) : Prop :=
  ∃ I : List ℕ, (∀ j ∈ I, j < P.length) ∧ t = kTerm P I

/-- Reachable `r`-configurations: the index sequence `I = Pf ++ J` was chosen, the bottoms of
`Pf` were already matched against the tops of `I`, and `w` remains. -/
def ReachR (P : List Dom) (t : Pat) : Prop :=
  ∃ (I Pf J : List ℕ) (w : List Bool), I ≠ [] ∧ (∀ j ∈ I, j < P.length) ∧ I = Pf ++ J ∧
    tp P I = bt P Pf ++ w ∧ t = .app 2 [idxP J, wordP w epsP]

/-- Reachable configurations with at most `D` nodes. -/
def KD (P : List Dom) (D : ℕ) (t : Pat) : Prop := (ReachK P t ∨ ReachR P t) ∧ t.nodes ≤ D

/-- The invariant relation: identity on `goal`/`k`/`r`-free terms, and one class `K`. -/
def InvRel (n : ℕ) (K : Pat → Prop) (a b : Pat) : Prop := (a = b ∧ Free n a) ∨ (K a ∧ K b)

/-- The shape of the members of a class. -/
def Shape (n : ℕ) (K : Pat → Prop) : Prop :=
  ∀ t, K t → ∃ f a b, (f = 1 ∨ f = 2) ∧ Free n a ∧ Free n b ∧ t = .app f [a, b]

theorem shape_KD (D : ℕ) : Shape P.length (KD P D) := by
  rintro t ⟨⟨I, hI, rfl⟩ | ⟨I, Pf, J, w, -, hI, rfl, -, rfl⟩, -⟩
  · exact ⟨1, _, _, Or.inl rfl, free_idxP hI, free_wordP free_epsP, rfl⟩
  · refine ⟨2, _, _, Or.inr rfl, free_idxP ?_, free_wordP free_epsP, rfl⟩
    intro j hj
    exact hI j (List.mem_append_right _ hj)

section Inv

variable {n : ℕ} {K : Pat → Prop} (hK : Shape n K)
include hK

theorem not_free_of_K {t : Pat} (h : K t) : ¬ Free n t := by
  obtain ⟨f, a, b, hf, -, -, rfl⟩ := hK t h
  intro hfree
  have := hfree.root
  omega

theorem invRel_args {f : ℕ} {ss : List Pat} (h : InvRel n K (.app f ss) (.app f ss)) :
    ∀ t ∈ ss, Free n t := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h.args
  · obtain ⟨f', a, b, -, ha, hb, he⟩ := hK _ h
    simp only [Pat.app.injEq] at he
    rw [he.2]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact ha
    · exact hb

theorem isPCR_invRel : IsPCR (sigOf n) (InvRel n K) where
  symm a b h := by
    rcases h with ⟨rfl, h⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨hb, ha⟩
  trans a b c h₁ h₂ := by
    rcases h₁ with ⟨rfl, h⟩ | ⟨ha, hb⟩
    · exact h₂
    · rcases h₂ with ⟨rfl, -⟩ | ⟨-, hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩
  supp_ground t h := by
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.groundWF
    · obtain ⟨f, a, b, hf, ha, hb, rfl⟩ := hK t h
      refine .app _ _ (by simp only [sigOf_length]; omega)
        (by rw [sigOf_getElem]; simp [arity, hf]) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl)
      · exact ha.groundWF
      · exact hb.groundWF
  congr f ss ts hlen hargs h := by
    have hfree := invRel_args hK h
    have : ss = ts := by
      refine List.ext_getElem hlen fun i h₁ h₂ => ?_
      rcases hargs i h₁ h₂ with ⟨he, -⟩ | ⟨hk, -⟩
      · exact he
      · exact absurd (hfree _ (List.getElem_mem h₁)) (not_free_of_K hK hk)
    rw [← this]
    exact h
  reach f ss h s hs := Or.inl ⟨rfl, invRel_args hK h s hs⟩

end Inv

theorem invRel_mono {n : ℕ} {K K' : Pat → Prop} (h : ∀ t, K t → K' t) {a b : Pat}
    (hab : InvRel n K a b) : InvRel n K' a b := by
  rcases hab with h' | ⟨ha, hb⟩
  · exact Or.inl h'
  · exact Or.inr ⟨h a ha, h b hb⟩

theorem K_of_invRel_root {n : ℕ} {K : Pat → Prop} {f : ℕ} {ts : List Pat} (hf : f < 3)
    (h : InvRel n K (.app f ts) (.app f ts)) : K (.app f ts) := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · have := h.root
    omega
  · exact h

/-- The constant of the reduction. -/
def cst (P : List Dom) : ℕ := 3 + (tops P).length

theorem top_length_le {d : Dom} (hd : d ∈ P) : d.top.length ≤ (tops P).length := by
  induction P with
  | nil => simp at hd
  | cons e P ih =>
    simp only [List.mem_cons] at hd
    simp only [tops_cons, List.length_append]
    rcases hd with rfl | hd
    · omega
    · have := ih hd
      omega

theorem kTerm_ne_app2 {J : List ℕ} {a b : Pat} : kTerm P J ≠ .app 2 [a, b] := by
  simp [kTerm]

theorem kTerm_eq {J : List ℕ} {a b : Pat} (h : kTerm P J = .app 1 [a, b]) :
    a = idxP J ∧ b = wordP (tp P J) epsP := by
  simp only [kTerm, Pat.app.injEq, List.cons.injEq, and_true, true_and] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem rule_step (hsol : ¬ Solvable P) (D : ℕ) {r : Rule} (hr : r ∈ rulesOf P) {s : ℕ → Pat}
    (hl : InvRel P.length (KD P D) (r.lhs.subst s) (r.lhs.subst s)) :
    KD P (D + cst P) (r.lhs.subst s) ∧ KD P (D + cst P) (r.rhs.subst s) := by
  rcases mem_rulesOf.mp hr with ⟨j, hj, rfl | rfl | rfl⟩ | rfl | rfl | rfl | ⟨f, hf, rfl⟩
  · -- r1
    simp only [r1, Pat.subst_app, List.map_cons, List.map_nil, Pat.subst_var,
      subst_wordP] at hl ⊢
    generalize s 0 = a at hl ⊢
    generalize s 1 = b at hl ⊢
    have hk := K_of_invRel_root (by omega) hl
    simp only [KD, ReachK, ReachR] at hk
    obtain ⟨hreach, hn⟩ := hk
    rcases hreach with ⟨I, hI, hIe⟩ | ⟨I, Pf, J, w, -, -, -, -, he⟩
    · obtain ⟨rfl, rfl⟩ := kTerm_eq hIe.symm
      refine ⟨⟨Or.inl ⟨I, hI, hIe⟩, by omega⟩, ⟨Or.inl ⟨j :: I, ?_, ?_⟩, ?_⟩⟩
      · intro j' hj'
        rcases List.mem_cons.mp hj' with rfl | hj'
        · exact hj
        · exact hI j' hj'
      · simp [kTerm, wordP_append]
      · have := top_length_le (dom_mem hj)
        simp only [Pat.nodes_app, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          nodes_wordP, nodes_idxP] at hn ⊢
        simp only [cst]
        omega
    · simp at he
  · -- r2
    simp only [r2, Pat.subst_app, List.map_cons, List.map_nil, Pat.subst_var] at hl ⊢
    generalize s 0 = a at hl ⊢
    generalize s 1 = b at hl ⊢
    have hk := K_of_invRel_root (by omega) hl
    simp only [KD, ReachK, ReachR] at hk
    obtain ⟨hreach, hn⟩ := hk
    rcases hreach with ⟨I, hI, hIe⟩ | ⟨I, Pf, J, w, -, -, -, -, he⟩
    · obtain ⟨h1, rfl⟩ := kTerm_eq hIe.symm
      obtain ⟨I', rfl, rfl⟩ := idxP_eq_app h1.symm
      refine ⟨⟨Or.inl ⟨_, hI, hIe⟩, by omega⟩,
        ⟨Or.inr ⟨j :: I', [], j :: I', _, by simp, hI, rfl, by simp, rfl⟩, ?_⟩⟩
      simp only [Pat.nodes_app, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        nodes_wordP, nodes_idxP] at hn ⊢
      simp only [cst]
      omega
    · simp at he
  · -- r3
    simp only [r3, Pat.subst_app, List.map_cons, List.map_nil, Pat.subst_var,
      subst_wordP] at hl ⊢
    generalize s 0 = a at hl ⊢
    generalize s 2 = b at hl ⊢
    have hk := K_of_invRel_root (by omega) hl
    simp only [KD, ReachK, ReachR] at hk
    obtain ⟨hreach, hn⟩ := hk
    rcases hreach with ⟨I, hI, hIe⟩ | ⟨I, Pf, J, w, hne, hI, hIJ, hw, he⟩
    · exact absurd hIe.symm kTerm_ne_app2
    · simp only [Pat.app.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨J', rfl, rfl⟩ := idxP_eq_app he.1.symm
      obtain ⟨w', rfl, rfl⟩ := wordP_eps_eq_wordP he.2.symm
      refine ⟨⟨Or.inr ⟨I, Pf, j :: J', _, hne, hI, hIJ, hw, by rw [he.1, he.2]⟩, by omega⟩,
        ⟨Or.inr ⟨I, Pf ++ [j], J', w', hne, hI, by simp [hIJ], ?_, rfl⟩, ?_⟩⟩
      · rw [hw, bt_append]
        simp
      · simp only [Pat.nodes_app, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          nodes_wordP, nodes_idxP] at hn ⊢
        simp only [cst]
        omega
  · -- r4
    simp only [r4, Pat.subst_app, List.map_cons, List.map_nil, subst_epsP] at hl ⊢
    have hk := K_of_invRel_root (by omega) hl
    simp only [KD, ReachK, ReachR] at hk
    obtain ⟨hreach, -⟩ := hk
    rcases hreach with ⟨I, hI, hIe⟩ | ⟨I, Pf, J, w, hne, hI, hIJ, hw, he⟩
    · exact absurd hIe.symm kTerm_ne_app2
    · simp only [Pat.app.injEq, List.cons.injEq, and_true, true_and] at he
      have hJ := idxP_eq_eps he.1.symm
      have hw' := wordP_eq_eps he.2.symm
      subst hJ hw'
      simp only [List.append_nil] at hIJ hw
      subst hIJ
      exact absurd ((solvable_iff P).mpr ⟨_, hne, hI, hw⟩) hsol
  · -- rst1
    simp only [rst1, Pat.subst_app, List.map_cons, List.map_nil, Pat.subst_var,
      subst_epsP] at hl ⊢
    obtain ⟨hK, hn⟩ := K_of_invRel_root (by omega) hl
    exact ⟨⟨hK, by omega⟩, ⟨Or.inl ⟨[], by simp, rfl⟩, by simp [cst]; omega⟩⟩
  · -- rst2
    simp only [rst2, Pat.subst_app, List.map_cons, List.map_nil, Pat.subst_var,
      subst_epsP] at hl ⊢
    obtain ⟨hK, hn⟩ := K_of_invRel_root (by omega) hl
    exact ⟨⟨hK, by omega⟩, ⟨Or.inl ⟨[], by simp, rfl⟩, by simp [cst]; omega⟩⟩
  · -- rgoal
    simp only [rgoal, subst_goalP] at hl
    have := K_of_invRel_root (f := 0) (ts := []) (by omega) (by simpa [goalP] using hl)
    obtain ⟨f', a, b, -, -, -, he⟩ := shape_KD D _ this
    simp at he

theorem ico_invRel (hsol : ¬ Solvable P) (D : ℕ) :
    ∀ a b, ico (sigOf P.length) (rulesOf P) (InvRel P.length (KD P D)) a b →
      InvRel P.length (KD P (D + cst P)) a b := by
  refine ico_le (isPCR_invRel (shape_KD _)) (fun a b h => invRel_mono ?_ h) ?_
  · rintro t ⟨h, hn⟩
    exact ⟨h, by omega⟩
  · intro r hr s _ hl
    obtain ⟨h1, h2⟩ := rule_step hsol D hr hl
    exact Or.inr ⟨h1, h2⟩

/-! ## The E-graph of `k(ε, ε)` -/

/-- The E-graph with classes `0 = {ε}` and `1 = {k(ε, ε)}`. -/
abbrev G0 : FinAutomaton := ⟨2, [(3, [], 0), (1, [0, 0], 1)]⟩

theorem accepts_G0 {t : Pat} {q : Fin G0.numStates} (h : G0.Accepts t q) :
    (t = epsP ∧ q = 0) ∨ (t = .app 1 [epsP, epsP] ∧ q = 1) := by
  induction h with
  | step f ts qs q hτ hlen hargs ih =>
    simp only [G0, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hτ
    rcases hτ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left
      simp only [List.length_nil, List.length_eq_zero_iff] at hlen
      subst hlen
      exact ⟨rfl, rfl⟩
    · right
      simp only [List.length_cons, List.length_nil] at hlen
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
      have ha := ih 0 (by simp) (by simp)
      have hb := ih 1 (by simp) (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
      rcases ha with ⟨rfl, -⟩ | ⟨-, h⟩
      · rcases hb with ⟨rfl, -⟩ | ⟨-, h⟩
        · exact ⟨rfl, rfl⟩
        · exact absurd h (by decide)
      · exact absurd h (by decide)

theorem G0_accepts_eps : G0.Accepts epsP 0 :=
  .step 3 [] [] 0 (by simp [G0]) rfl (fun i h => absurd h (by simp))

theorem G0_accepts_k : G0.Accepts (.app 1 [epsP, epsP]) 1 :=
  .step 1 [epsP, epsP] [0, 0] 1 (by simp [G0]) rfl (by
    intro i h₁ h₂
    simp only [List.length_cons, List.length_nil] at h₁
    interval_cases i <;> exact G0_accepts_eps)

theorem G0_isEGraph (n : ℕ) : G0.IsEGraph (sigOf n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    obtain rfl | rfl : τ = (3, [], 0) ∨ τ = (1, [0, 0], 1) := by simpa [G0] using hτ
    · refine ⟨by simp, ?_⟩
      rw [getElem!_pos (sigOf n) 3 (by simp), sigOf_getElem]
      simp [arity]
    · refine ⟨by simp, ?_⟩
      rw [getElem!_pos (sigOf n) 1 (by simp), sigOf_getElem]
      simp [arity]
  · intro t q₁ q₂ h₁ h₂
    rcases accepts_G0 h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases accepts_G0 h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
    all_goals first | rfl | simp [epsP] at h
  · intro q
    fin_cases q
    · exact ⟨_, G0_accepts_eps⟩
    · exact ⟨_, G0_accepts_k⟩

theorem icoIter_G0_le (hsol : ¬ Solvable P) :
    ∀ m a b, icoIter (sigOf P.length) (rulesOf P) G0 m a b →
      InvRel P.length (KD P (3 + cst P * m)) a b := by
  intro m
  induction m with
  | zero =>
    rintro a b ⟨q, ha, hb⟩
    rcases accepts_G0 ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases accepts_G0 hb with ⟨rfl, h⟩ | ⟨rfl, h⟩
    all_goals try exact absurd h (by decide)
    · exact Or.inl ⟨rfl, free_epsP⟩
    · have hk : KD P (3 + cst P * 0) (.app 1 [epsP, epsP]) :=
        ⟨Or.inl ⟨[], by simp, rfl⟩, by simp⟩
      exact Or.inr ⟨hk, hk⟩
  | succ m ih =>
    intro a b h
    have := ico_invRel hsol _ a b (ico_mono ih a b h)
    rwa [show 3 + cst P * m + cst P = 3 + cst P * (m + 1) by ring] at this

theorem negative (hne : P ≠ []) (hsol : ¬ Solvable P) :
    ¬ EqSatTerminates (sigOf P.length) (rulesOf P) G0 := by
  rintro ⟨N, hN⟩
  have hO := (G0_isEGraph P.length).1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  set m := 3 + cst P * N + N with hm
  have hk0 : icoIter (sigOf P.length) (rulesOf P) G0 0 (.app 1 [epsP, epsP])
      (.app 1 [epsP, epsP]) := ⟨1, G0_accepts_k, G0_accepts_k⟩
  have h1 := k_chain hO hk0 (List.replicate m 0) (by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact hpos)
  simp only [Nat.zero_add, List.length_replicate] at h1
  rw [icoIter_eq_of_succ_eq hN m (by omega)] at h1
  have h2 := K_of_invRel_root (by omega) (icoIter_G0_le hsol N _ _ h1)
  have h3 := h2.2
  simp only [kTerm, Pat.nodes_app, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    nodes_wordP, nodes_idxP, List.length_replicate] at h3
  omega

end Proof
