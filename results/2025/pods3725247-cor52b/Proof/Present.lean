import Proof.Decode

/-!
# The sorted presentation of the interpreted structure and the instance it reads
-/

namespace Proof

open Problem Classical FirstOrder Language Structure DescriptiveComplexity.SatOcc
open DescriptiveComplexity (RelFOInterpretation FinPresentation)

variable (P : Param) (A : Type) [Language.sat.Structure A] [LinearOrder A] [Finite A]
  [Nonempty A]

/-- The presentation along the order. -/
noncomputable def pres : FinPresentation (Spec.L P) :=
  ⟨NN P A, fun R x => decide (RelMap R (eo P A ∘ x))⟩

theorem pres_relBool {n : ℕ} (R : (Spec.L P).Relations n) (x : Fin n → Fin (NN P A)) :
    (pres P A).relBool R x = decide (RelMap R (eo P A ∘ x)) := rfl

theorem sorted_pres : Spec.Sorted P (pres P A) := by
  show ∀ a b : Fin (NN P A), decide (RelMap (Spec.sLe P) (eo P A ∘ ![a, b])) = true ↔ a ≤ b
  intro a b
  rw [Spec.comp_vec2, decide_eq_true_iff, relMap_le]
  exact (eo P A).le_iff_le

/-- The interpreted structure is isomorphic to its presentation. -/
noncomputable def isoPres : XM P A ≃[Spec.L P] Fin (pres P A).card where
  toEquiv := (eo P A).symm.toEquiv
  map_fun' := fun {_} f _ => isEmptyElim f
  map_rel' := fun {n} R x => by
    change decide (RelMap R (eo P A ∘ fun i => (eo P A).symm (x i))) = true ↔ RelMap R x
    rw [decide_eq_true_iff]
    have : (eo P A ∘ fun i => (eo P A).symm (x i)) = x := by
      funext i; simp
    rw [this]

/-! ### The facts of the presentation -/

/-- The encoding of a value: the bit at the position of its value element. -/
noncomputable def enc (v : Val A) : ℕ := 2 ^ ((eo P A).symm (valElem v) : ℕ)

theorem enc_injective : Function.Injective (enc P A) := by
  intro v v' h
  unfold enc at h
  have h1 := Nat.pow_right_injective (le_refl 2) h
  exact valElem_injective ((eo P A).symm.injective (Fin.ext h1))

/-- The annotation of real facts. -/
noncomputable def annB : ℕ := 2 ^ NN P A - 1

/-- The fact represented by an element. -/
noncomputable def content (x : XM P A) : ℕ × List ℕ × ℕ :=
  match x.1.1 with
  | .cnt i => (P.q[cF P].rel, List.replicate P.q[cF P].args.length (2 ^ (i : ℕ)), 0)
  | .fct h k => (P.q[h].rel, P.q[h].args.map fun u => enc P A (projV (pat P u) (decode k x.1.2)),
      annB P A)
  | .val _ => (0, [], 0)

variable {P A}

theorem cnt_rel_eq (j : Fin (NN P A)) (R : ℕ) (hR : R ≤ NC P) :
    Spec.cnt (fun k => decide (∃ i, (eo P A k).1.1 = .cnt i ∧ (i : ℕ) < R)) = R := by
  have : (fun k : Fin (NN P A) => decide (∃ i, (eo P A k).1.1 = .cnt i ∧ (i : ℕ) < R)) =
      fun k : Fin (NN P A) => decide ((k : ℕ) < R) := by
    funext k
    congr 1
    apply propext
    constructor
    · rintro ⟨i, hi, hiR⟩
      rw [(eo_tag_cnt_iff k i).mp hi]; exact hiR
    · intro hk
      refine ⟨⟨k, lt_of_lt_of_le hk hR⟩, (eo_tag_cnt_iff k _).mpr rfl, hk⟩
  rw [this]
  exact Spec.cnt_lt (le_trans hR NC_le_NN)

theorem relOf_le (t : TagP P) : relOf P t ≤ NC P := by
  cases t with
  | cnt _ => exact (rel_lt_NC P _).le
  | fct h _ => exact (rel_lt_NC P h).le
  | val _ => exact Nat.zero_le _

theorem arOf_le (t : TagP P) : arOf P t ≤ NC P := by
  cases t with
  | cnt _ => exact (ar_le_NC P _).le
  | fct h _ => exact (ar_le_NC P h).le
  | val _ => exact Nat.zero_le _

theorem symm_cElem (i : Fin (NC P)) :
    (eo P A).symm (cElem i) = ⟨i, lt_of_lt_of_le i.isLt NC_le_NN⟩ := by
  rw [OrderIso.symm_apply_eq, eo_cnt i i.isLt]

theorem readFact_eq (j : Fin (NN P A)) (hj : IsFactTag P (eo P A j).1.1) :
    Spec.readFact P (pres P A) j = content P A (eo P A j) := by
  unfold Spec.readFact
  simp only [pres, Spec.comp_vec2, comp_vec3]
  simp only [relMap_rel, relMap_arg, relMap_annBit]
  rw [cnt_rel_eq j _ (relOf_le _), cnt_rel_eq j _ (arOf_le _)]
  generalize hx : eo P A j = x at hj ⊢
  obtain ⟨⟨t, w⟩, hxd⟩ := x
  cases t with
  | cnt i =>
    have hxe : (⟨(Tag.cnt i, w), hxd⟩ : XM P A) = cElem i := eq_cElem rfl
    simp only [content, relOf, arOf]
    refine Prod.ext rfl (Prod.ext ?_ (num_eq_zero_of _ fun p => decide_eq_false id))
    simp only
    apply List.ext_getElem (by simp)
    intro n hn _
    simp only [List.length_map, List.length_range] at hn
    have hnN : n < NN P A := lt_of_lt_of_le (lt_of_lt_of_le hn (ar_le_NC P _).le) NC_le_NN
    simp only [List.getElem_map, List.getElem_range, hnN, ↓reduceDIte, List.getElem_replicate]
    have hnC : n < NC P := lt_of_lt_of_le hn (ar_le_NC P _).le
    have he : eo P A ⟨n, hnN⟩ = cElem ⟨n, hnC⟩ := eo_cnt n hnC
    rw [he, hxe]
    have : (fun p : Fin (NN P A) => decide (RelMap (Spec.sArgBit P)
        ![cElem i, cElem ⟨n, hnC⟩, eo P A p])) = fun p => decide (p = (eo P A).symm (cElem i)) := by
      funext p
      apply decide_eq_decide.mpr
      rw [argBit_cnt i ⟨n, hnC⟩ hn, OrderIso.eq_symm_apply]
    rw [this, num_single, symm_cElem]
  | fct h k =>
    simp only [content, relOf, arOf]
    refine Prod.ext rfl (Prod.ext ?_ (num_eq_all_of _ fun p => decide_eq_true trivial))
    simp only
    apply List.ext_getElem (by simp)
    intro n hn _
    simp only [List.length_map, List.length_range] at hn
    have hnN : n < NN P A := lt_of_lt_of_le (lt_of_lt_of_le hn (ar_le_NC P _).le) NC_le_NN
    simp only [List.getElem_map, List.getElem_range, hnN, ↓reduceDIte]
    have hnC : n < NC P := lt_of_lt_of_le hn (ar_le_NC P _).le
    have he : eo P A ⟨n, hnN⟩ = cElem ⟨n, hnC⟩ := eo_cnt n hnC
    rw [he]
    have : (fun p : Fin (NN P A) => decide (RelMap (Spec.sArgBit P)
        ![⟨(Tag.fct h k, w), hxd⟩, cElem ⟨n, hnC⟩, eo P A p])) =
        fun p => decide (p = (eo P A).symm
          (valElem (projV (pat P (P.q[h].args[n])) (decode k w)))) := by
      funext p
      apply decide_eq_decide.mpr
      rw [argBit_fct (x := ⟨(Tag.fct h k, w), hxd⟩) rfl ⟨n, hnC⟩ hn, OrderIso.eq_symm_apply]
    rw [this, num_single]
    rfl
  | val k => exact absurd hj id

theorem cnt_fact_eq :
    Spec.cnt (fun j => (pres P A).relBool (n := 1) Spec.Sym.fact ![j]) = mF P A := by
  change Spec.cnt (fun j => decide (RelMap (Spec.sFact P) (eo P A ∘ ![j]))) = _
  simp only [comp_vec1, relMap_fact]
  unfold Spec.cnt
  simp only [decide_eq_true_eq]
  exact card_filter_equiv (eo P A).toEquiv (fun x : XM P A => IsFactTag P x.1.1)

theorem readNat_facts : (Spec.readNat P (pres P A)).facts =
    (List.range (mF P A)).map fun j =>
      if h : j < NN P A then content P A (eo P A ⟨j, h⟩) else (0, [], 0) := by
  unfold Spec.readNat
  simp only [cnt_fact_eq]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  have hjN : j < NN P A := by
    have : mF P A ≤ NN P A := by
      unfold mF NN
      exact (Finset.card_le_univ _).trans (by simp)
    omega
  change (if h : j < NN P A then _ else _) = _
  simp only [hjN, ↓reduceDIte]
  exact readFact_eq _ ((isFact_eo_iff _).mpr hj)

theorem mem_facts (f : ℕ × List ℕ × ℕ) :
    f ∈ (Spec.readNat P (pres P A)).facts ↔ ∃ x : XM P A, IsFactTag P x.1.1 ∧ f = content P A x := by
  rw [readNat_facts, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.mem_range] at hj
    have hjN : j < NN P A := by
      have : mF P A ≤ NN P A := by
        unfold mF NN
        exact (Finset.card_le_univ _).trans (by simp)
      omega
    simp only [hjN, ↓reduceDIte]
    exact ⟨_, (isFact_eo_iff ⟨j, hjN⟩).mpr hj, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hj := (isFact_eo_iff ((eo P A).symm x)).mp (by simpa using hx)
    refine ⟨_, List.mem_range.mpr hj, ?_⟩
    simp

end Proof
