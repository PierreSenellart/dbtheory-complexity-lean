import Proof.HardG
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Hardness, part 4: the reduction from `Π₂SAT` and its correctness
-/

namespace Problem.Hard

open Cslib.Logic.PL Cslib.Complexity

/-- The universal variables that are not rebound existentially, without repetitions. -/
def xc (X Y : List ℕ) : List ℕ :=
  (X.filter (fun x => !Y.contains x)).eraseDupsBy (fun a b => decide (a = b))

lemma mem_xc {X Y : List ℕ} {x : ℕ} : x ∈ xc X Y ↔ x ∈ X ∧ x ∉ Y := by
  simp [xc, List.mem_eraseDupsBy_eq]

lemma nodup_xc (X Y : List ℕ) : (xc X Y).Nodup := List.nodup_eraseDupsBy_eq _

def pBase (T : List Tok) (Xc : List ℕ) : List RA :=
  gadget T ++ Xc.map tAtom ++ Xc.map fAtom

def nBase (T : List Tok) (Xc : List ℕ) : List (List RA) :=
  n0 T Xc :: ((gadget T).map (fun g => (pBase T Xc).filter (fun a => decide (a.1 ≠ g.1))) ++
    Xc.map (fun x => (pBase T Xc).filter (fun a => decide (a.1 ≠ 4 * x + 1 ∧ a.1 ≠ 4 * x + 2))))

def dBound (T : List Tok) (Xc : List ℕ) : ℕ := T.length + 1 + Xc.length

/-- A fixed no-instance: the candidate has an answer variable. -/
def noInst : Instance := ⟨⟨[], []⟩, [], [], ⟨[0], []⟩⟩

lemma not_isYes_noInst : ¬IsYes noInst := by
  rintro ⟨-, ⟨⟨h, -⟩, -⟩, -⟩
  simp [noInst, IsCQ] at h

noncomputable def red (a : PrenexQBF) : Instance :=
  if a.WellFormed 2 then
    buildInst (pBase a.matrix.tokens (xc (a.blocks.getD 0 []) (a.blocks.getD 1 [])))
      (nBase a.matrix.tokens (xc (a.blocks.getD 0 []) (a.blocks.getD 1 [])))
      (dBound a.matrix.tokens (xc (a.blocks.getD 0 []) (a.blocks.getD 1 [])))
  else noInst

/-! ### Shape of the base examples -/

section
variable {T : List Tok} {Xc : List ℕ}

lemma mem_gadget {a : RA} :
    a ∈ gadget T ↔ (∃ t k, T[k]? = some t ∧ a = gAtom T (t, k)) ∨ a = topAtom := by
  simp only [gadget, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro (⟨⟨t, k⟩, h, rfl⟩ | rfl)
    · rw [List.mem_zipIdx_iff_getElem?] at h
      exact .inl ⟨t, k, by simpa using h, rfl⟩
    · exact .inr rfl
  · rintro (⟨t, k, h, rfl⟩ | rfl)
    · exact .inl ⟨(t, k), by rw [List.mem_zipIdx_iff_getElem?]; simpa using h, rfl⟩
    · exact .inr rfl

lemma mem_pBase {a : RA} :
    a ∈ pBase T Xc ↔ a ∈ gadget T ∨ (∃ x ∈ Xc, a = tAtom x) ∨ (∃ x ∈ Xc, a = fAtom x) := by
  simp only [pBase, List.mem_append, List.mem_map]
  constructor
  · rintro ((h | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact .inl h
    · exact .inr (.inl ⟨x, hx, rfl⟩)
    · exact .inr (.inr ⟨x, hx, rfl⟩)
  · rintro (h | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨x, hx, rfl⟩)
    · exact .inr ⟨x, hx, rfl⟩

lemma gadget_rel {a : RA} (ha : a ∈ gadget T) : a.1 % 4 = 0 := by
  rcases mem_gadget.1 ha with ⟨t, k, -, rfl⟩ | rfl
  · simp [gAtom] <;> omega
  · rfl

lemma gadget_rel_inj {a b : RA} (ha : a ∈ gadget T) (hb : b ∈ gadget T) (h : a.1 = b.1) :
    a = b := by
  rcases mem_gadget.1 ha with ⟨t, k, hk, rfl⟩ | rfl <;>
    rcases mem_gadget.1 hb with ⟨t', k', hk', rfl⟩ | rfl
  · simp only [gAtom] at h
    have : k = k' := by omega
    subst this
    rw [hk] at hk'
    cases hk'
    rfl
  · simp [gAtom, topAtom] at h
  · simp [gAtom, topAtom] at h
  · rfl

lemma pBase_rel_inj {a b : RA} (ha : a ∈ pBase T Xc) (hb : b ∈ pBase T Xc) (h : a.1 = b.1) :
    a = b := by
  rcases mem_pBase.1 ha with ha | ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;>
    rcases mem_pBase.1 hb with hb | ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩
  · exact gadget_rel_inj ha hb h
  · have := gadget_rel ha; simp [tAtom] at h; omega
  · have := gadget_rel ha; simp [fAtom] at h; omega
  · have := gadget_rel hb; simp [tAtom] at h; omega
  · simp [tAtom] at h; subst h; rfl
  · simp [tAtom, fAtom] at h; omega
  · have := gadget_rel hb; simp [fAtom] at h; omega
  · simp [tAtom, fAtom] at h; omega
  · simp [fAtom] at h; subst h; rfl

lemma pBase_rel_mod {a : RA} (ha : a ∈ pBase T Xc) : a.1 % 4 ≠ 3 := by
  rcases mem_pBase.1 ha with ha | ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
  · have := gadget_rel ha; omega
  · simp [tAtom] <;> omega
  · simp [fAtom] <;> omega

lemma pBase_zero {a : RA} (ha : a ∈ pBase T Xc) : 0 ∉ a.2 := by
  rcases mem_pBase.1 ha with ha | ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
  · rcases mem_gadget.1 ha with ⟨⟨kd, v⟩, k, -, rfl⟩ | rfl
    · simp only [gAtom, List.mem_cons, not_or]
      refine ⟨by omega, ?_⟩
      cases kd <;> simp [kArgs] <;> omega
    · simp [topAtom]
  · simp [tAtom]
  · simp [fAtom]

lemma nBase_rel_mod {N : List RA} (hN : N ∈ nBase T Xc) {a : RA} (ha : a ∈ N) : a.1 % 4 ≠ 3 := by
  simp only [nBase, List.mem_cons, List.mem_append, List.mem_map] at hN
  rcases hN with rfl | ⟨g, -, rfl⟩ | ⟨x, -, rfl⟩
  · obtain ⟨r, l⟩ := a
    rcases mem_n0.1 ha with h | ⟨rfl, -⟩ | ⟨x, -, rfl, -⟩ | ⟨x, -, rfl, -⟩
    · have := n0Gates_rel h; omega
    · omega
    · omega
    · omega
  · exact pBase_rel_mod (List.mem_filter.1 ha).1
  · exact pBase_rel_mod (List.mem_filter.1 ha).1

lemma gadget_nodup : (gadget T).Nodup := by
  refine List.Nodup.of_map Prod.fst ?_
  simp only [gadget, List.map_append, List.map_map, List.map_singleton]
  rw [List.nodup_append]
  refine ⟨?_, List.nodup_singleton _, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro i j hij
    simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply, gAtom,
      List.getElem_zipIdx] at hij
    exact Fin.ext (by omega)
  · intro x hx y hy
    simp only [List.mem_map, Function.comp_apply, gAtom] at hx
    obtain ⟨_, _, rfl⟩ := hx
    simp [topAtom] at hy
    omega

lemma card_gadget : ((gadget T).map toAtom).toFinset.card = T.length + 1 := by
  rw [List.toFinset_card_of_nodup (gadget_nodup.map toAtom_injective)]
  simp [gadget]

end

/-! ### Homomorphisms into the base examples -/

lemma homTo_of_subset {S : Finset Atom} {N : List RA}
    (h : ∀ α ∈ S, ∃ a ∈ N, α = toAtom a) : HomTo (S, []) ((N.map toAtom).toFinset, []) := by
  refine ⟨fun x => x, rfl, fun α hα => ?_⟩
  rw [Atom.rename_id']
  obtain ⟨a, ha, rfl⟩ := h α hα
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨a, ha, rfl⟩

lemma rename_toAtom (h : ℕ → ℕ) (a : RA) : (toAtom a).rename h = toAtom (a.1, a.2.map h) := rfl

lemma mem_toFinset_toAtom {N : List RA} {a : RA} :
    toAtom a ∈ (N.map toAtom).toFinset ↔ a ∈ N := by
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨b, hb, e⟩ => toAtom_injective e ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-! ### The gadget equivalence -/

theorem gadget_iff (φ : QBF ℕ) (X Y : List ℕ) (hq : φ.QuantifierFree)
    (hfv : φ.freeVars ⊆ (X ++ Y).toFinset) :
    (∃ S : Finset Atom, S ⊆ ((pBase φ.tokens (xc X Y)).map toAtom).toFinset ∧
      S.card ≤ dBound φ.tokens (xc X Y) ∧ ∀ N ∈ nBase φ.tokens (xc X Y),
        ¬HomTo (S, []) ((N.map toAtom).toFinset, [])) ↔
      ∃ τ : ℕ → Bool, (∀ v ∉ X, τ v = false) ∧
        ∀ τ' : ℕ → Bool, (∀ v ∉ Y, τ' v = τ v) → φ.eval τ' = false := by
  classical
  set T := φ.tokens with hTdef
  set Xc := xc X Y with hXc
  have hT0 : T.drop 0 = φ.tokens ++ [] := by simp [hTdef]
  constructor
  · rintro ⟨S, hSP, hSd, hSN⟩
    have hSmem : ∀ α ∈ S, ∃ a ∈ pBase T Xc, α = toAtom a := fun α hα => by
      have := hSP hα
      simp only [List.mem_toFinset, List.mem_map] at this
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a, ha, rfl⟩
    -- every gadget atom is in `S`
    have hG : ∀ g ∈ gadget T, toAtom g ∈ S := by
      intro g hg
      by_contra hgS
      apply hSN _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hg)))
      apply homTo_of_subset
      intro α hα
      obtain ⟨a, ha, rfl⟩ := hSmem α hα
      refine ⟨a, List.mem_filter.2 ⟨ha, decide_eq_true fun e => hgS ?_⟩, rfl⟩
      rw [pBase_rel_inj ha (mem_pBase.2 (.inl hg)) e] at hα
      exact hα
    -- every universal variable is chosen
    have hX : ∀ x ∈ Xc, toAtom (tAtom x) ∈ S ∨ toAtom (fAtom x) ∈ S := by
      intro x hx
      by_contra hxS
      push Not at hxS
      apply hSN _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hx)))
      apply homTo_of_subset
      intro α hα
      obtain ⟨a, ha, rfl⟩ := hSmem α hα
      refine ⟨a, List.mem_filter.2 ⟨ha, decide_eq_true ⟨fun e => hxS.1 ?_, fun e => hxS.2 ?_⟩⟩, rfl⟩
      · rw [pBase_rel_inj ha (mem_pBase.2 (.inr (.inl ⟨x, hx, rfl⟩))) (by simp [tAtom, e])] at hα
        exact hα
      · rw [pBase_rel_inj ha (mem_pBase.2 (.inr (.inr ⟨x, hx, rfl⟩))) (by simp [fAtom, e])] at hα
        exact hα
    -- no universal variable is chosen twice, by counting
    have hone : ∀ x ∈ Xc, ¬(toAtom (tAtom x) ∈ S ∧ toAtom (fAtom x) ∈ S) := by
      rintro x₀ hx₀ ⟨ht, hf⟩
      set G := ((gadget T).map toAtom).toFinset
      set A := Xc.toFinset.filter (fun x => toAtom (tAtom x) ∈ S)
      set B := Xc.toFinset.filter (fun x => toAtom (fAtom x) ∈ S)
      have hAB : A ∪ B = Xc.toFinset := by
        ext x
        simp only [A, B, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
        · intro h; rcases hX x h with h' | h'
          · exact .inl ⟨h, h'⟩
          · exact .inr ⟨h, h'⟩
      have hx₀AB : x₀ ∈ A ∩ B := by
        simp only [A, B, Finset.mem_inter, Finset.mem_filter, List.mem_toFinset]
        exact ⟨⟨hx₀, ht⟩, ⟨hx₀, hf⟩⟩
      have hcardAB : Xc.length + 1 ≤ A.card + B.card := by
        rw [← Finset.card_union_add_card_inter, hAB,
          List.toFinset_card_of_nodup (by rw [hXc]; exact nodup_xc X Y)]
        have := Finset.card_pos.2 ⟨x₀, hx₀AB⟩
        omega
      have hinjT : Function.Injective (fun x => toAtom (tAtom x)) := fun x y e => by
        have := congrArg Atom.rel e; simp [tAtom] at this; exact this
      have hinjF : Function.Injective (fun x => toAtom (fAtom x)) := fun x y e => by
        have := congrArg Atom.rel e; simp [fAtom] at this; exact this
      have hsub : G ∪ A.image (fun x => toAtom (tAtom x)) ∪ B.image (fun x => toAtom (fAtom x))
          ⊆ S := by
        intro α hα
        simp only [Finset.mem_union, Finset.mem_image, G, List.mem_toFinset, List.mem_map] at hα
        rcases hα with (⟨g, hg, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
        · exact hG g hg
        · exact (Finset.mem_filter.1 hx).2
        · exact (Finset.mem_filter.1 hx).2
      have hdisj1 : Disjoint G (A.image (fun x => toAtom (tAtom x))) := by
        rw [Finset.disjoint_left]
        intro α hα hα'
        simp only [G, List.mem_toFinset, List.mem_map, Finset.mem_image] at hα hα'
        obtain ⟨g, hg, rfl⟩ := hα
        obtain ⟨x, -, e⟩ := hα'
        have := congrArg Atom.rel e
        have := gadget_rel hg
        simp [tAtom] at *; omega
      have hdisj2 : Disjoint (G ∪ A.image (fun x => toAtom (tAtom x)))
          (B.image (fun x => toAtom (fAtom x))) := by
        rw [Finset.disjoint_left]
        intro α hα hα'
        simp only [G, Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image] at hα hα'
        obtain ⟨y, -, rfl⟩ := hα'
        rcases hα with ⟨g, hg, e⟩ | ⟨x, -, e⟩
        · have := congrArg Atom.rel e
          have := gadget_rel hg
          simp [fAtom] at *; omega
        · have := congrArg Atom.rel e
          simp [tAtom, fAtom] at this; omega
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_image_of_injective _ hinjT, Finset.card_image_of_injective _ hinjF,
        card_gadget] at this
      simp only [dBound] at hSd
      omega
    -- the assignment of the universal variables
    refine ⟨fun v => decide (v ∈ Xc ∧ toAtom (tAtom v) ∈ S), fun v hv => ?_, fun τ' hτ' => ?_⟩
    · simp only [decide_eq_false_iff_not, not_and]
      intro hv'; exact absurd (mem_xc.1 hv').1 hv
    · by_contra hφ
      have hφ' : φ.eval τ' = true := by simpa using hφ
      apply hSN _ List.mem_cons_self
      refine ⟨evalHom τ' T, rfl, fun α hα => ?_⟩
      obtain ⟨a, ha, rfl⟩ := hSmem α hα
      rw [rename_toAtom, mem_toFinset_toAtom]
      rcases mem_pBase.1 ha with hg | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rcases mem_gadget.1 hg with ⟨t, k, hk, rfl⟩ | rfl
        · have hkT : k < T.length := (List.getElem?_eq_some_iff.1 hk).1
          have := evalHom_good (σ := τ') φ 0 [] hT0 hq k (Nat.zero_le _) (by simpa using hkT) t hk
          simp only [gAtom, List.map_cons]
          exact mem_n0_gate.2 ⟨t, hk, this⟩
        · simp only [topAtom, List.map_cons, List.map_nil]
          rw [show (3 : ℕ) = 2 * 0 + 3 from rfl, evalHom_node, subVal_eq hT0 hq, hφ']
          exact mem_n0_top.2 rfl
      · simp only [tAtom, List.map_cons, List.map_nil, evalHom_var]
        rw [hτ' x (mem_xc.1 hx).2]
        have : toAtom (tAtom x) ∈ S := by
          simpa using hα
        simp only [hx, this, and_self, decide_true, Bool.toNat_true]
        exact (mem_n0_t hx).2 rfl
      · simp only [fAtom, List.map_cons, List.map_nil, evalHom_var]
        rw [hτ' x (mem_xc.1 hx).2]
        have hf : toAtom (fAtom x) ∈ S := by simpa using hα
        have ht : toAtom (tAtom x) ∉ S := fun ht => hone x hx ⟨ht, hf⟩
        simp only [ht, and_false, decide_false, Bool.toNat_false]
        exact (mem_n0_f hx).2 rfl
  · rintro ⟨τ, hτX, hτ⟩
    let choice : List RA := Xc.map (fun x => if τ x then tAtom x else fAtom x)
    refine ⟨((gadget T ++ choice).map toAtom).toFinset, ?_, ?_, ?_⟩
    · intro α hα
      simp only [List.mem_toFinset, List.mem_map, List.mem_append, choice] at hα ⊢
      obtain ⟨a, ha | ⟨x, hx, rfl⟩, rfl⟩ := hα
      · exact ⟨a, mem_pBase.2 (.inl ha), rfl⟩
      · refine ⟨_, mem_pBase.2 ?_, rfl⟩
        split_ifs
        · exact .inr (.inl ⟨x, hx, rfl⟩)
        · exact .inr (.inr ⟨x, hx, rfl⟩)
    · refine (List.toFinset_card_le _).trans ?_
      simp [gadget, choice, dBound]; omega
    · have hSmem : ∀ a, toAtom a ∈ ((gadget T ++ choice).map toAtom).toFinset ↔
          a ∈ gadget T ++ choice := fun a => mem_toFinset_toAtom
      rintro N hN ⟨g, -, hg⟩
      simp only [nBase, List.mem_cons, List.mem_append, List.mem_map] at hN
      rcases hN with rfl | ⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩
      · -- the truth-table example: `g` evaluates the formula
        have hmapped : ∀ a ∈ gadget T ++ choice, (a.1, a.2.map g) ∈ n0 T Xc := fun a ha => by
          have := hg (toAtom a) ((hSmem a).2 ha)
          rwa [rename_toAtom, mem_toFinset_toAtom] at this
        have hgood : ∀ k, 0 ≤ k → k < 0 + T.length → Good T g k := by
          intro k _ hk t ht
          have := hmapped (gAtom T (t, k)) (List.mem_append_left _
            (mem_gadget.2 (.inl ⟨t, k, ht, rfl⟩)))
          simp only [gAtom, List.map_cons] at this
          obtain ⟨t', ht', hl⟩ := mem_n0_gate.1 this
          rw [ht] at ht'
          cases ht'
          exact hl
        have hval := good_val φ 0 [] hT0 hq hgood
        have htop := hmapped topAtom (List.mem_append_left _ (mem_gadget.2 (.inr rfl)))
        simp only [topAtom, List.map_cons, List.map_nil] at htop
        rw [mem_n0_top] at htop
        simp only [List.cons.injEq, and_true] at htop
        rw [htop] at hval
        set σ : ℕ → Bool := fun v => decide (g (2 * v + 2) = 1)
        have hσ : φ.eval σ = true := by
          cases h : φ.eval σ
          · rw [h] at hval; simp at hval
          · rfl
        let τ' : ℕ → Bool := fun v => if v ∈ Y then σ v else τ v
        have := hτ τ' (fun v hv => by simp [τ', hv])
        rw [QBF.eval_congr (τ := σ) (fun w hw => ?_)] at this
        · rw [hσ] at this; exact absurd this (by simp)
        · by_cases hwY : w ∈ Y
          · simp [τ', hwY]
          · have hwX : w ∈ X := by
              have := hfv hw
              simp only [List.mem_toFinset, List.mem_append] at this
              exact this.resolve_right hwY
            have hwXc : w ∈ Xc := mem_xc.2 ⟨hwX, hwY⟩
            simp only [τ', hwY, if_false]
            have hch := hmapped (if τ w then tAtom w else fAtom w)
              (List.mem_append_right _ (List.mem_map_of_mem hwXc))
            cases hτw : τ w
            · simp only [hτw, Bool.false_eq_true, if_false, fAtom, List.map_cons,
                List.map_nil] at hch
              rw [mem_n0_f hwXc] at hch
              simp only [List.cons.injEq, and_true] at hch
              simp [σ, hch]
            · simp only [hτw, if_true, tAtom, List.map_cons, List.map_nil] at hch
              rw [mem_n0_t hwXc] at hch
              simp only [List.cons.injEq, and_true] at hch
              simp [σ, hch]
      · -- a gadget atom is missing
        have := hg (toAtom b) ((hSmem b).2 (List.mem_append_left _ hb))
        rw [rename_toAtom, mem_toFinset_toAtom, List.mem_filter] at this
        simp at this
      · -- a universal variable is missing
        have hmem : (if τ x then tAtom x else fAtom x) ∈ gadget T ++ choice :=
          List.mem_append_right _ (List.mem_map_of_mem hx)
        have := hg _ ((hSmem _).2 hmem)
        rw [rename_toAtom, mem_toFinset_toAtom, List.mem_filter] at this
        split_ifs at this <;> simp [tAtom, fAtom] at this

/-! ### Correctness of the reduction -/

theorem mem_PiSAT_iff (a : PrenexQBF) : a ∈ PrenexQBF.PiSAT 2 ↔ IsYes (red a) := by
  unfold red
  by_cases hwf : a.WellFormed 2
  · rw [ite_cond_eq_true _ _ (eq_true hwf)]
    obtain ⟨hlen, hq, hfv⟩ := hwf
    obtain ⟨X, Y, hXY⟩ : ∃ X Y, a.blocks = [X, Y] := by
      match h : a.blocks, hlen with
      | [X, Y], _ => exact ⟨X, Y, rfl⟩
    have hX : a.blocks.getD 0 [] = X := by simp [hXY]
    have hY : a.blocks.getD 1 [] = Y := by simp [hXY]
    rw [hX, hY, buildInst_isYes_iff (fun _ h => pBase_rel_mod h) (fun _ hN _ h => nBase_rel_mod hN h)
      (fun _ h => pBase_zero h) (by simp [nBase]),
      gadget_iff a.matrix X Y hq (by simpa [hXY] using hfv)]
    simp only [PrenexQBF.PiSAT, Set.mem_ofPred_eq, PrenexQBF.formula, hXY]
    rw [and_iff_right ⟨hlen, hq, hfv⟩]
    simp only [QBF.blocks, QBF.eval_alls_eq_true_iff, QBF.eval_exs_eq_true_iff]
    constructor
    · rintro h ⟨τ, hτX, hτ⟩
      obtain ⟨τ', hτ', hφ⟩ := h τ hτX
      rw [hτ τ' hτ'] at hφ
      exact absurd hφ (by simp)
    · intro h τ hτX
      by_contra hcon
      push Not at hcon
      exact h ⟨τ, hτX, fun τ' hτ' => by simpa using hcon τ' hτ'⟩
  · rw [ite_cond_eq_false _ _ (eq_false hwf)]
    simp only [PrenexQBF.PiSAT, Set.mem_ofPred_eq, hwf, false_and, false_iff]
    exact not_isYes_noInst

end Problem.Hard
