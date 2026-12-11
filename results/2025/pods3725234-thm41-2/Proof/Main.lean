import Proof.Correct

/-!
# The reduction `VertexCover ≤ᶠᵒ[≤] wellFormed q ⊓ problem q`
-/

set_option linter.unusedSectionVars false

namespace ProofRed

open FirstOrder Language Structure DescriptiveComplexity Spec ProofKnn

open Classical

variable {q : Problem.Param} {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The budget is `|K| + 1`: the marked vertices and `D₁`. -/
theorem card_budget [Finite A] [Nonempty A] :
    Nat.card {p : M q A // IsBudget q p} = {a : A | MGMarked a}.ncard + 1 := by
  obtain ⟨mn, hmn⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
  let f : Option {a : A // MGMarked a} → {p : M q A // IsBudget q p} := fun o => match o with
    | none => ⟨pt q .d1 mn mn, (isBudget_iff (q := q) _).mpr (by simp [budS, Mn2, IsMn, hmn])⟩
    | some a => ⟨pt q .vx a.1 a.1, (isBudget_iff (q := q) _).mpr (by simp [budS, a.2])⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | a) (_ | b) e <;> have e' := congrArg Subtype.val e <;>
        simp [f, pt_inj] at e' <;> simp [Subtype.ext_iff, e']
    · rintro ⟨⟨t, w⟩, hp⟩
      have hp' := (isBudget_iff (q := q) _).mp hp
      cases t <;> simp only [budS] at hp'
      case vx =>
        refine ⟨some ⟨w 0, hp'.2⟩, Subtype.ext ?_⟩
        exact (pt_inj.mpr ⟨rfl, rfl, hp'.1⟩).trans (pt_eta (q := q) (A := A) ((Tg.vx, w) : M q A)).symm
      case d1 =>
        refine ⟨none, Subtype.ext ?_⟩
        have := mn2_eq ⟨hmn, hmn⟩ hp'
        exact (pt_inj.mpr ⟨rfl, this.1, this.2⟩).trans (pt_eta (q := q) (A := A) ((Tg.d1, w) : M q A)).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Finite.card_option]
  rfl

/-- There are at least `k` examples. -/
theorem k_le_card [Finite A] [Nonempty A] : q.val ≤ Nat.card (EE q A) := by
  obtain ⟨mn, hmn⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
  let f : Fin (mq q) ⊕ Fin (mq q) → EE q A := fun s => match s with
    | .inl h => mkN (.dneg h) mn mn (by simp [negS, Mn2, IsMn, hmn])
    | .inr h => ⟨pt q (.dposL h) mn mn, (isEx_iff (q := q) _).mpr (by simp [posS, Mn2, IsMn, hmn])⟩
  have hf : Function.Injective f := by
    rintro (h | h) (h' | h') e <;> have e' := congrArg (fun e : EE q A => e.1.1) e <;>
      simp [f, mkN] at e' <;> simp [e']
  have : Fintype (EE q A) := Fintype.ofFinite _
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_fin, mq] at this
  have := Nat.lt_succ_iff.mpr (Nat.div_mul_le_self q.val 2)
  rw [Nat.card_eq_fintype_card]
  omega

/-- The input vector is `0`. -/
theorem x_false (x₀ : M q A) (hx₀ : IsQuery q x₀) (i : CC q A) :
    decide (IsBit q x₀ i.1) = false := by
  have h1 := (isQuery_iff (q := q) _).mp hx₀
  rw [decide_eq_false_iff_not]
  intro h
  have h2 := ((isBit_iff (q := q) _ _).mp h).1
  generalize x₀.1 = t at h1 h2
  cases t <;> simp [qryS, negS, posS] at h1 h2

/-- A vertex component. -/
theorem vx_eq (i : CC q A) (h : i.1.1 = .vx) : i = mkC .vx (i.1.2 0) (i.1.2 0) (by simp [coordS]) := by
  obtain ⟨⟨t, w⟩, hi⟩ := i
  have := (isCoord_iff (q := q) _).mp hi
  change t = .vx at h
  subst h
  apply Subtype.ext
  exact (pt_eta (q := q) _).trans (pt_inj.mpr ⟨rfl, rfl, by simpa [coordS] using this.symm⟩)

/-- A dummy vertex component. -/
theorem d_eq (i : CC q A) (t : Tg (mq q)) (ht : t = .d1 ∨ t = .d2) (h : i.1.1 = t) (mn : A)
    (hmn : Mn2 mn mn) : i = mkC t mn mn (by rcases ht with rfl | rfl <;> simpa [coordS]) := by
  obtain ⟨⟨t', w⟩, hi⟩ := i
  have := (isCoord_iff (q := q) _).mp hi
  change t' = t at h
  subst h
  apply Subtype.ext
  have hw : Mn2 (w 0) (w 1) := by rcases ht with rfl | rfl <;> simpa [coordS] using this
  exact (pt_eta (q := q) _).trans (pt_inj.mpr ⟨rfl, (mn2_eq hw hmn).1, (mn2_eq hw hmn).2⟩)

theorem cover_edge {C : A → Prop}
    (hcov : ∀ x y : A, x ≠ y → MGAdj x y → C x ∨ C y) (u v : A) (h : EdgeOK u v) : C u ∨ C v := by
  rcases h.2 with h' | h'
  · exact hcov u v (ne_of_lt h.1) h'
  · exact (hcov v u (ne_of_gt h.1) h').symm

/-- The problem holds on the interpreted structure exactly when the graph has a small vertex
cover. -/
theorem gyes_iff [Finite A] [Nonempty A] (x₀ : M q A) (hx₀ : IsQuery q x₀) :
    GYes q.val (valE q A) (posE q A) (fun i => decide (IsBit q x₀ i.1))
      (Nat.card {p : M q A // IsBudget q p}) ↔ CoverOn (MGAdj (A := A)) (MGMarked (A := A)) := by
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨mn, hmn⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
  have hmn2 : Mn2 mn mn := ⟨hmn, hmn⟩
  have hx : GKnn q.val (valE q A) (posE q A) (fun i => decide (IsBit q x₀ i.1)) :=
    knn_guard (fun _ => True) (fun _ _ _ => Or.inl trivial) _ (fun i _ => x_false x₀ hx₀ i)
  let dC : CC q A := mkC .d1 mn mn (by simpa [coordS] using hmn2)
  let vC : A → CC q A := fun a => mkC .vx a a (by simp [coordS])
  have vC_inj : Function.Injective vC := fun a b e => by
    have := congrArg (fun i : CC q A => i.1.2 0) e
    simpa [vC, mkC] using this
  have dC_notin : ∀ s : Finset A, dC ∉ s.image vC := by
    intro s hs
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hs
    have := congrArg (fun i : CC q A => i.1.1) ha
    simp [vC, dC, mkC] at this
  rw [card_budget]
  constructor
  · rintro ⟨-, -, -, X, hX, hsuf⟩
    -- every edge is covered by the vertex components of `X`
    have hedge : ∀ u v, EdgeOK u v → vC u ∈ X ∨ vC v ∈ X := by
      intro u v huv
      by_contra hn
      push Not at hn
      let z : CC q A → Bool := fun i => decide (i.1.1 = .vx ∧ (i.1.2 0 = u ∨ i.1.2 0 = v))
      refine not_knn_edge u v huv z (fun _ => rfl) ((hsuf z fun i hi => ?_).mpr hx)
      refine (?_ : z i = false).trans (x_false x₀ hx₀ i).symm
      simp only [z, decide_eq_false_iff_not]
      rintro ⟨ht, hu | hu⟩
      · rw [vx_eq i ht, hu] at hi
        exact hn.1 hi
      · rw [vx_eq i ht, hu] at hi
        exact hn.2 hi
    -- the dummy edge is covered
    have hd : ∃ i ∈ X, i.1.1 = .d1 ∨ i.1.1 = .d2 := by
      by_contra hn
      push Not at hn
      let z : CC q A → Bool := fun i => decide (i.1.1 = .d1 ∨ i.1.1 = .d2)
      refine not_knn_dummy z (fun _ => rfl) ((hsuf z fun i hi => ?_).mpr hx)
      refine (?_ : z i = false).trans (x_false x₀ hx₀ i).symm
      simp only [z, decide_eq_false_iff_not]
      exact fun h => by rcases h with h | h <;> [exact (hn i hi).1 h; exact (hn i hi).2 h]
    obtain ⟨d, hdX, hdt⟩ := hd
    refine ⟨fun a => vC a ∈ X, fun x y hxy hadj => ?_, ?_⟩
    · rcases lt_or_gt_of_ne hxy with h | h
      · exact hedge x y ⟨h, Or.inl hadj⟩
      · exact (hedge y x ⟨h, Or.inr hadj⟩).symm
    · have hsub : insert d ((Finset.univ.filter fun a => vC a ∈ X).image vC) ⊆ X := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hdX
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
          exact (Finset.mem_filter.mp ha).2
      have hdn : d ∉ (Finset.univ.filter fun a => vC a ∈ X).image vC := by
        intro hs
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hs
        have := congrArg (fun i : CC q A => i.1.1) ha
        simp only [vC, mkC, pt_fst] at this
        rw [← this] at hdt
        simp at hdt
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hdn, Finset.card_image_of_injective _ vC_inj] at this
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      omega
  · rintro ⟨C, hcov, hcard⟩
    have hcov' := cover_edge hcov
    refine ⟨Nat.card_pos_iff.mpr ⟨⟨dC⟩, inferInstance⟩, k_le_card, Nat.succ_pos _,
      insert dC ((Finset.univ.filter C).image vC), ?_, fun y hy => ?_⟩
    · rw [Finset.card_insert_of_notMem (dC_notin _), Finset.card_image_of_injective _ vC_inj]
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at hcard
      omega
    · refine iff_of_true (knn_guard C hcov' y fun i hi => ?_) hx
      refine (hy i ?_).trans (x_false x₀ hx₀ i)
      rcases hi with ⟨ht, hC⟩ | ht
      · rw [vx_eq i ht]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using hC))
      · rw [d_eq i .d1 (Or.inl rfl) ht mn hmn2]
        exact Finset.mem_insert_self _ _

/-- Correctness of the reduction. -/
theorem correct [Finite A] [Nonempty A] :
    VertexCover A ↔ (Spec.wellFormed q ⊓ Spec.problem q) ((interp q).Map A) := by
  have hfin : Finite (M q A) := inferInstance
  change HasSmallVertexCover A ↔ Spec.wellFormed q (M q A) ∧ Spec.Holds q (M q A)
  rw [Spec.wellFormed_iff]
  obtain ⟨mn, hmn⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
  constructor
  · rintro ⟨-, h⟩
    have hq : IsQuery q (pt q .qry mn mn : M q A) :=
      (isQuery_iff (q := q) (A := A) (pt q .qry mn mn)).mpr ⟨hmn, hmn⟩
    exact ⟨wf, hfin, pt q .qry mn mn, hq, (gyes_iff _ hq).mpr h⟩
  · rintro ⟨-, -, x₀, hx₀, h⟩
    exact ⟨inferInstance, (gyes_iff x₀ hx₀).mp h⟩

end ProofRed

open DescriptiveComplexity

/-- **Vertex Cover ordered-FO-reduces to `k`-Minimum Sufficient Reason({0,1}, D_H)** on
well-formed structures, for every odd `k`. -/
noncomputable def vertexCover_ordered_fo_reduction_msr (q : Problem.Param) :
    VertexCover ≤ᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := ProofRed.Tg (ProofRed.mq q)
  dim := 2
  toInterpretation := ProofRed.interp q
  correct _ _ _ _ _ := ProofRed.correct
