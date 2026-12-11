import Proof.Core

/-!
# Ranks in the order `lt`, and the canonical presentation

On a well-formed finite structure, `rank` numbers the elements along `lt`; `elemAt` is its
inverse. The structure is presented on `Fin n` through `rank` (`presA`), and every list of
the program read off that presentation is the `rank`-image of a list of elements sorted
along `lt` (`ordList`).
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A]

/-- The rank of an element: the number of elements before it. -/
noncomputable def rank (a : A) : ℕ := (Finset.univ.filter (fun b => Lt b a)).card

variable (A) in
/-- The number of elements. -/
noncomputable abbrev nA : ℕ := Fintype.card A

section
variable (hw : WF A)
include hw

theorem rank_lt_card (a : A) : rank a < nA A := by
  unfold rank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨a, Finset.mem_univ _, ?_⟩
  simp [hw.irrefl a]

theorem rank_lt_rank {a b : A} (h : Lt a b) : rank a < rank b := by
  unfold rank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨a, ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hw.trans c a b hc h
  · simpa using h
  · simp [hw.irrefl a]

theorem rank_inj {a b : A} (h : rank a = rank b) : a = b := by
  rcases hw.total a b with h1 | h1 | h1
  · exact h1
  · exact absurd h (rank_lt_rank hw h1).ne
  · exact absurd h (rank_lt_rank hw h1).ne'

theorem lt_iff_rank {a b : A} : Lt a b ↔ rank a < rank b := by
  refine ⟨rank_lt_rank hw, fun h => ?_⟩
  rcases hw.total a b with h1 | h1 | h1
  · subst h1; exact absurd h (lt_irrefl _)
  · exact h1
  · exact absurd (rank_lt_rank hw h1) (by omega)

theorem rank_surj {i : ℕ} (hi : i < nA A) : ∃ a : A, rank a = i := by
  by_contra hne
  push Not at hne
  have himg : (Finset.univ.image (rank (A := A))) ⊆ (Finset.range (nA A)).erase i := by
    intro j hj
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
    obtain ⟨a, rfl⟩ := hj
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨hne a, rank_lt_card hw a⟩
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ (fun a b h => rank_inj hw h), Finset.card_univ,
    Finset.card_erase_of_mem (by simpa using hi), Finset.card_range] at hc
  simp only [nA] at hc hi
  omega

end

variable [Nonempty A]

/-- The element of rank `i` (an arbitrary element if there is none). -/
noncomputable def elemAt (i : ℕ) : A :=
  if h : ∃ a : A, rank a = i then h.choose else Classical.arbitrary A

theorem rank_elemAt (hw : WF A) {i : ℕ} (hi : i < nA A) : rank (elemAt (A := A) i) = i := by
  have h := rank_surj hw hi
  rw [elemAt, dite_eq_left h]
  exact h.choose_spec

theorem elemAt_rank (hw : WF A) (a : A) : elemAt (rank a) = a := by
  apply rank_inj hw
  exact rank_elemAt hw (rank_lt_card hw a)

/-- All elements, in the order `lt`. -/
noncomputable def allList : List A := (List.range (nA A)).map elemAt

/-- The elements satisfying `P`, in the order `lt`. -/
noncomputable def ordList (P : A → Prop) : List A := allList.filter (fun a => decide (P a))

/-- The canonical presentation: elements are numbered by rank. -/
noncomputable def presA (A : Type) [Language.fcProgram.Structure A] [Fintype A] [Nonempty A] :
    FinPresentation Language.fcProgram :=
  ⟨nA A, fun {_} R x => decide (RelMap R fun j => elemAt (A := A) (x j))⟩

/-- The rank map, as an isomorphism onto the canonical presentation. -/
noncomputable def rankIso (hw : WF A) : A ≃[Language.fcProgram] Fin (presA A).card where
  toFun a := ⟨rank a, rank_lt_card hw a⟩
  invFun i := elemAt i.1
  left_inv a := elemAt_rank hw a
  right_inv i := Fin.ext (rank_elemAt hw i.2)
  map_fun' f := isEmptyElim f
  map_rel' {n} R x := by
    change (decide (RelMap R fun j => elemAt (rank (x j)))) = true ↔ RelMap R x
    simp only [elemAt_rank hw, decide_eq_true_eq]

end FCProof

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

section Lists

variable (hw : WF A)
include hw

theorem map_rank_allList : (allList (A := A)).map rank = List.range (nA A) := by
  rw [allList, List.map_map]
  conv_rhs => rw [← List.map_id (List.range (nA A))]
  refine List.map_congr_left fun i hi => ?_
  exact rank_elemAt hw (List.mem_range.mp hi)

theorem mem_allList (a : A) : a ∈ allList (A := A) := by
  rw [allList, List.mem_map]
  exact ⟨rank a, List.mem_range.mpr (rank_lt_card hw a), elemAt_rank hw a⟩

theorem mem_ordList {P : A → Prop} {a : A} : a ∈ ordList P ↔ P a := by
  simp [ordList, mem_allList hw a]

theorem pairwise_allList : (allList (A := A)).Pairwise Lt := by
  have h : (List.range (nA A)).Pairwise (· < ·) := List.pairwise_lt_range
  rw [← map_rank_allList hw, List.pairwise_map] at h
  exact h.imp fun h => (lt_iff_rank hw).mpr h

theorem pairwise_ordList (P : A → Prop) : (ordList P).Pairwise Lt :=
  (pairwise_allList hw).filter _

theorem nodup_ordList (P : A → Prop) : (ordList P).Nodup :=
  (pairwise_ordList hw P).imp fun {a b} h => by rintro rfl; exact hw.irrefl a h

/-- `els` on the canonical numbering. -/
theorem els_eq (P : A → Prop) (p : ℕ → Bool) (hp : ∀ i < nA A, p i = decide (P (elemAt i))) :
    Spec.els (nA A) p = (ordList P).map rank := by
  rw [Spec.els, ordList, allList, List.filter_map, List.map_map]
  have : List.map (rank ∘ elemAt (A := A))
      (List.filter ((fun a => decide (P a)) ∘ elemAt) (List.range (nA A))) =
      List.filter ((fun a => decide (P a)) ∘ elemAt) (List.range (nA A)) := by
    conv_rhs => rw [← List.map_id (List.filter _ _)]
    refine List.map_congr_left fun i hi => ?_
    exact rank_elemAt hw (List.mem_range.mp (List.mem_of_mem_filter hi))
  rw [this]
  refine List.filter_congr fun i hi => ?_
  rw [hp i (List.mem_range.mp hi)]
  rfl

end Lists

/-- The first element satisfying `P` (in the order `lt`); `elemAt 0` if there is none. -/
noncomputable def theF (P : A → Prop) : A := (ordList P).headD (elemAt 0)

/-- The number of elements satisfying `P`. -/
noncomputable def cntA (P : A → Prop) : ℕ := (ordList P).length

section Lists2

variable (hw : WF A)
include hw

theorem first_eq (P : A → Prop) (p : ℕ → Bool) (hp : ∀ i < nA A, p i = decide (P (elemAt i))) :
    Spec.first (nA A) p = rank (theF P) := by
  rw [Spec.first, els_eq hw P p hp, theF]
  cases h : ordList P with
  | nil =>
    simp only [List.map_nil, List.headD_nil]
    exact (rank_elemAt hw (Fintype.card_pos)).symm
  | cons a l => simp

theorem cnt_eq (P : A → Prop) (p : ℕ → Bool) (hp : ∀ i < nA A, p i = decide (P (elemAt i))) :
    Spec.cnt (nA A) p = cntA P := by
  rw [Spec.cnt, els_eq hw P p hp, List.length_map, cntA]

theorem theF_unique {P : A → Prop} {x : A} (hx : P x) (hu : ∀ y, P y → y = x) :
    theF P = x := by
  have : Std.Antisymm (Lt (A := A)) :=
    ⟨fun a b h1 h2 => absurd (hw.trans _ _ _ h1 h2) (hw.irrefl a)⟩
  have : Std.Irrefl (Lt (A := A)) := ⟨hw.irrefl⟩
  have : ordList P = [x] := by
    apply List.Pairwise.eq_of_mem_iff (r := Lt) (pairwise_ordList hw P) (List.pairwise_singleton _ _)
    intro y
    rw [mem_ordList hw, List.mem_singleton]
    exact ⟨hu y, fun h => h ▸ hx⟩
  rw [theF, this]
  rfl

theorem theF_spec {P : A → Prop} (h : ∃ x, P x) : P (theF P) := by
  obtain ⟨x, hx⟩ := h
  have hne : ordList P ≠ [] := by
    intro h0
    have := (mem_ordList hw (P := P) (a := x)).mpr hx
    rw [h0] at this
    simp at this
  rw [theF]
  cases h : ordList P with
  | nil => exact absurd h hne
  | cons a l =>
    have : a ∈ ordList P := by rw [h]; exact List.mem_cons_self
    exact (mem_ordList hw).mp this

theorem ordList_eq_nil {P : A → Prop} : ordList P = [] ↔ ∀ a, ¬ P a := by
  constructor
  · intro h a ha
    have := (mem_ordList hw (P := P) (a := a)).mpr ha
    rw [h] at this
    simp at this
  · intro h
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    exact h a ((mem_ordList hw).mp ha)

end Lists2

end FCProof

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

/-- The table read by the decoder on the canonical presentation. -/
noncomputable def tA (A : Type) [Language.fcProgram.Structure A] [Fintype A] [Nonempty A] :
    Spec.Table := fun {_} R xs =>
  if ∀ i, xs i < nA A then
    decide (@RelMap Language.fcProgram A _ _ R fun j => elemAt (A := A) (xs j))
  else false

section Pres

variable (hw : WF A) {q : Problem.Param}
include hw

theorem ltP_presA (i j : Fin (presA A).card) :
    Spec.ltP (q := q) (presA A) i j = decide (i < j) := by
  change decide (RelMap fcpLt fun k => elemAt (A := A) ((![i, j] : Fin 2 → Fin _) k)) = _
  have : (fun k => elemAt (A := A) ((![i, j] : Fin 2 → Fin (presA A).card) k)) =
      ![elemAt i, elemAt j] := by
    funext k; fin_cases k <;> rfl
  rw [this]
  change decide (Lt (elemAt (A := A) i) (elemAt j)) = _
  rw [decide_eq_decide, lt_iff_rank hw, rank_elemAt hw i.2, rank_elemAt hw j.2]
  exact Fin.lt_def.symm

theorem isOrd_presA : Spec.isOrd (q := q) (presA A) = true := by
  simp only [Spec.isOrd, ltP_presA hw, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨fun i => lt_irrefl i, fun i j k h1 h2 => h1.trans h2⟩, fun i j => ?_⟩
  rcases lt_trichotomy i j with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem rankP_presA (i : Fin (presA A).card) : Spec.rankP (q := q) (presA A) i = i := by
  simp only [Spec.rankP, ltP_presA hw, decide_eq_true_eq]
  have : (Finset.univ.filter fun j : Fin (presA A).card => j < i) = Finset.Iio i := by
    ext j; simp
  rw [this, Fin.card_Iio]

theorem unrankP_presA (m : ℕ) :
    Spec.unrankP (q := q) (presA A) m = if h : m < nA A then some ⟨m, h⟩ else none := by
  split
  · next h =>
    exact (Spec.unrankP_eq_some (isOrd_presA hw) m ⟨m, h⟩).mpr (rankP_presA hw _)
  · next h =>
    cases hs : Spec.unrankP (q := q) (presA A) m with
    | none => rfl
    | some i =>
      have := (Spec.unrankP_eq_some (isOrd_presA hw) m i).mp hs
      rw [rankP_presA hw] at this
      exact absurd (this ▸ i.2) h

theorem canonT_presA {k : ℕ} (R : fcProgramRel k) (xs : Fin k → ℕ) :
    Spec.canonT (q := q) (presA A) R xs = tA A R xs := by
  rw [Spec.canonT_def, tA]
  by_cases h : ∀ i, xs i < nA A
  · have h' : ∀ i, (Spec.unrankP (q := q) (presA A) (xs i)).isSome := fun i => by
      rw [unrankP_presA hw, dite_eq_left (h i)]; rfl
    rw [dite_eq_left h', ite_eq_left h]
    have : (fun i => (Spec.unrankP (q := q) (presA A) (xs i)).get (h' i)) =
        fun i => (⟨xs i, h i⟩ : Fin (presA A).card) := by
      funext i
      simp only [unrankP_presA hw, dite_eq_left (h i), Option.get_some]
    rw [this]
    rfl
  · have h' : ¬ ∀ i, (Spec.unrankP (q := q) (presA A) (xs i)).isSome := fun h' => h fun i => by
      have := h' i
      rw [unrankP_presA hw] at this
      split at this
      · assumption
      · exact absurd this (by simp)
    rw [dite_eq_right h', ite_eq_right h]

theorem read_presA : Spec.read (q := q) (presA A) = Spec.readN (nA A) (tA A) := by
  rw [Spec.read, ite_eq_left (isOrd_presA hw)]
  have : @Spec.canonT q (presA A) = @tA A _ _ _ := by
    funext k R xs
    exact canonT_presA hw R xs
  rw [this]
  rfl

theorem problem_iff : Spec.problem q A ↔ Problem.IsYes q (Spec.readN (nA A) (tA A)) := by
  rw [← read_presA hw]
  constructor
  · rintro ⟨S, e, h⟩
    rwa [Spec.read_iso ((rankIso hw).comp e.symm)] at h
  · intro h
    exact ⟨presA A, rankIso hw, h⟩

end Pres

end FCProof
