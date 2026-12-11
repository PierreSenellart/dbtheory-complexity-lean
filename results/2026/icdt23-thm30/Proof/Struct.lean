import Proof.Cert
import Spec
import Mathlib.Combinatorics.Colex

/-!
# Well-formed structures as presentations

On a finite well-formed structure, the elements present the query read off the structure
(`Spec.readQuery`): handles are the elements, argument indices are the positions, with their
rank. The first-order atoms of the vocabulary then express exactly the notions used by the
criterion: `argAt` is the validity of a slot, `argVar` that its term is a variable, comparing
`argVar` and the `argBit`s compares the terms, comparing `predBit` and `argAt` compares the
predicates and arities.
-/

open FirstOrder Language Structure

namespace Spec

variable {A : Type} [Language.negQuery.Structure A] [Fintype A]

/-- The table of the structure. -/
noncomputable abbrev tbl (A : Type) [Language.negQuery.Structure A] : RelTable A := structTable A

theorem tbl_eq {n : ℕ} (R : Language.negQuery.Relations n) (x : Fin n → A) :
    tbl A R x = true ↔ RelMap R x := by
  classical
  simp only [tbl, structTable, decide_eq_true_eq]

theorem tbl_eq_false {n : ℕ} (R : Language.negQuery.Relations n) (x : Fin n → A) :
    tbl A R x = false ↔ ¬RelMap R x := by
  rw [← tbl_eq, Bool.not_eq_true]

theorem mem_positions {p : A} : p ∈ positions (tbl A) ↔ IsPosition p := by
  simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and, tbl_eq_false, IsPosition,
    IsPos, IsNeg]

open Classical in
theorem rank_eq (p : A) :
    rank (tbl A) p = (Finset.univ.filter fun p' => IsPosition p' ∧ Before p' p).card := by
  unfold rank positions
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro p' _
  simp only [tbl_eq_false, tbl_eq, IsPosition, IsPos, IsNeg, Before]

variable (hwf : WellFormedStr A)
include hwf

theorem before_pos {p p' : A} (h : Before p p') : IsPosition p ∧ IsPosition p' := hwf.2.1 p p' h

theorem rank_lt_of_before {p p' : A} (h : Before p p') : rank (tbl A) p < rank (tbl A) p' := by
  rw [rank_eq, rank_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(before_pos hwf h).1, h⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ => hwf.2.2.1 p
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, hwf.2.2.2.1 q p p' ⟨hq.2, h⟩⟩

theorem rank_inj {p p' : A} (hp : IsPosition p) (hp' : IsPosition p')
    (h : rank (tbl A) p = rank (tbl A) p') : p = p' := by
  rcases hwf.2.2.2.2.1 p p' ⟨hp, hp'⟩ with h' | h' | h'
  · have := rank_lt_of_before hwf h'; omega
  · exact h'
  · have := rank_lt_of_before hwf h'; omega

theorem rank_lt_card {p : A} (hp : IsPosition p) :
    rank (tbl A) p < (positions (tbl A)).card := by
  rw [rank_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, mem_positions.mpr hp, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun _ => hwf.2.2.1 p
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact mem_positions.mpr hq.1

theorem rank_surj {i : ℕ} (hi : i < (positions (tbl A)).card) :
    ∃ p, IsPosition p ∧ rank (tbl A) p = i := by
  classical
  have hsub : (positions (tbl A)).image (rank (tbl A)) ⊆ Finset.range (positions (tbl A)).card := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (rank_lt_card hwf (mem_positions.mp hp))
  have hcard : ((positions (tbl A)).image (rank (tbl A))).card = (positions (tbl A)).card := by
    apply Finset.card_image_of_injOn
    intro p hp p' hp' h
    exact rank_inj hwf (mem_positions.mp hp) (mem_positions.mp hp') h
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have : i ∈ (positions (tbl A)).image (rank (tbl A)) := by
    rw [heq]; exact Finset.mem_range.mpr hi
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp this
  exact ⟨p, mem_positions.mp hp, rfl⟩

open Classical in
theorem readArity_eq (x : A) :
    readArity (tbl A) x = (Finset.univ.filter fun p => ArgAt x p).card := by
  unfold readArity
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_positions, tbl_eq]
  exact ⟨fun h => h.2, fun h => ⟨(hwf.2.2.2.2.2.2.1 x p h).2, h⟩⟩

theorem argAt_iff (x p : A) : ArgAt x p ↔ IsPosition p ∧ rank (tbl A) p < readArity (tbl A) x := by
  classical
  rw [readArity_eq hwf]
  set S := Finset.univ.filter fun p => ArgAt x p
  have hS : ∀ q, q ∈ S ↔ ArgAt x q := fun q => by simp [S]
  constructor
  · intro h
    have hp := (hwf.2.2.2.2.2.2.1 x p h).2
    refine ⟨hp, ?_⟩
    rw [rank_eq]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨p, (hS p).mpr h, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ => hwf.2.2.1 p
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact (hS q).mpr (hwf.2.2.2.2.2.2.2.2.2.1 x p q ⟨h, hq.2⟩)
  · rintro ⟨hp, hlt⟩
    by_contra hn
    have hsub : S ⊆ Finset.univ.filter fun p' => IsPosition p' ∧ Before p' p := by
      intro q hq
      have hq' := (hS q).mp hq
      have hqp := (hwf.2.2.2.2.2.2.1 x q hq').2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hqp, ?_⟩
      rcases hwf.2.2.2.2.1 q p ⟨hqp, hp⟩ with h' | h' | h'
      · exact h'
      · exact absurd (h' ▸ hq') hn
      · exact absurd (hwf.2.2.2.2.2.2.2.2.2.1 x q p ⟨hq', h'⟩) hn
    have := Finset.card_le_card hsub
    rw [← rank_eq] at this
    omega

theorem readArity_le (x : A) : readArity (tbl A) x ≤ (positions (tbl A)).card := by
  unfold readArity
  exact Finset.card_filter_le _ _

/-! ### Binary names -/

omit hwf in
theorem readNum_eq_sum (f : A → Bool) :
    readNum (tbl A) f = ∑ p ∈ (positions (tbl A)).filter (fun p => f p = true), 2 ^ rank (tbl A) p :=
  rfl

theorem readNum_eq_iff (f g : A → Bool) :
    readNum (tbl A) f = readNum (tbl A) g ↔ ∀ p, IsPosition p → f p = g p := by
  classical
  constructor
  · intro h p hp
    have himg : ∀ h : A → Bool, readNum (tbl A) h =
        ∑ i ∈ ((positions (tbl A)).filter (fun p => h p = true)).image (rank (tbl A)), 2 ^ i := by
      intro h
      rw [readNum_eq_sum, Finset.sum_image]
      intro a ha b hb he
      exact rank_inj hwf (mem_positions.mp (Finset.mem_filter.mp ha).1)
        (mem_positions.mp (Finset.mem_filter.mp hb).1) he
    rw [himg f, himg g] at h
    have hs := Finset.geomSum_injective (le_refl 2) h
    have key : ∀ h : A → Bool, h p = true ↔
        rank (tbl A) p ∈ ((positions (tbl A)).filter (fun p => h p = true)).image (rank (tbl A)) := by
      intro h
      constructor
      · intro hh
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_positions.mpr hp, hh⟩)
      · intro hm
        obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hm
        rw [← rank_inj hwf (mem_positions.mp (Finset.mem_filter.mp hq).1) hp he]
        exact (Finset.mem_filter.mp hq).2
    have hfg : f p = true ↔ g p = true := by rw [key f, key g, hs]
    exact Bool.eq_iff_iff.mpr hfg
  · intro h
    unfold readNum
    congr 1
    ext p
    simp only [Finset.mem_filter, mem_positions]
    constructor
    · rintro ⟨hp, hf⟩; exact ⟨hp, (h p hp) ▸ hf⟩
    · rintro ⟨hp, hg⟩; exact ⟨hp, (h p hp).symm ▸ hg⟩

omit hwf in
theorem readNum_false : readNum (tbl A) (fun _ => false) = 0 := by
  simp [readNum]

/-- The term at a position, read from its flags. -/
noncomputable def termAt (x p : A) : Problem.Term := by
  classical
  exact if ArgVar x p then .var (readNum (tbl A) fun b => decide (ArgBit x p b))
    else .const (readNum (tbl A) fun b => decide (ArgBit x p b))

omit hwf in
theorem termAt_eq_iff (x p x' p' : A) (hwf : WellFormedStr A) :
    termAt x p = termAt x' p' ↔
      (ArgVar x p ↔ ArgVar x' p') ∧ ∀ b, (ArgBit x p b ↔ ArgBit x' p' b) := by
  classical
  have hbits : (readNum (tbl A) fun b => decide (ArgBit x p b)) =
      (readNum (tbl A) fun b => decide (ArgBit x' p' b)) ↔ ∀ b, (ArgBit x p b ↔ ArgBit x' p' b) := by
    rw [readNum_eq_iff hwf]
    constructor
    · intro h b
      by_cases hb : IsPosition b
      · have := h b hb; simpa using this
      · exact ⟨fun h' => absurd (hwf.2.2.2.2.2.2.2.2.1 x p b h').2 hb,
          fun h' => absurd (hwf.2.2.2.2.2.2.2.2.1 x' p' b h').2 hb⟩
    · intro h b _; exact decide_eq_decide.mpr (h b)
  unfold termAt
  by_cases h1 : ArgVar x p <;> by_cases h2 : ArgVar x' p' <;> simp [h1, h2, hbits]

/-! ### The presentation -/

omit hwf in
theorem readAtom_length (x : A) : (readAtom (tbl A) x).args.length = readArity (tbl A) x := by
  simp [readAtom]

/-- The index of an element: its rank if it is a position, out of range otherwise. -/
noncomputable def idxOf (p : A) : ℕ := by
  classical
  exact if IsPosition p then rank (tbl A) p else Fintype.card A

omit hwf in
theorem idxOf_pos {p : A} (hp : IsPosition p) : idxOf p = rank (tbl A) p := by
  classical
  simp [idxOf, hp]

/-- The presentation of the query read off a well-formed structure. -/
noncomputable def pres : Problem.Pres A A where
  atm := readAtom (tbl A)
  isP := IsPos
  isN := IsNeg
  pj := IsPosition
  idx := idxOf
  idx_inj := fun j j' hj hj' h => rank_inj hwf hj hj' (by rwa [idxOf_pos hj, idxOf_pos hj'] at h)
  idx_surj := fun x i hi => by
    rw [readAtom_length] at hi
    obtain ⟨p, hp, he⟩ := rank_surj hwf (lt_of_lt_of_le hi (readArity_le hwf x))
    exact ⟨p, hp, by rw [idxOf_pos hp, he]⟩

theorem pres_atm : (pres hwf).atm = readAtom (tbl A) := rfl

theorem pres_query : (pres hwf).query = readQuery (tbl A) := by
  classical
  have h1 : ∀ a, a ∈ (pres hwf).query.pos ↔ a ∈ (readQuery (tbl A)).pos := by
    intro a
    rw [Problem.Pres.mem_pos]
    simp only [readQuery, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, tbl_eq]
    rfl
  have h2 : ∀ a, a ∈ (pres hwf).query.neg ↔ a ∈ (readQuery (tbl A)).neg := by
    intro a
    rw [Problem.Pres.mem_neg]
    simp only [readQuery, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, tbl_eq]
    rfl
  calc (pres hwf).query = ⟨(pres hwf).query.pos, (pres hwf).query.neg⟩ := rfl
    _ = ⟨(readQuery (tbl A)).pos, (readQuery (tbl A)).neg⟩ := by
      rw [Finset.ext h1, Finset.ext h2]
    _ = readQuery (tbl A) := rfl

theorem pres_valid (x p : A) : (pres hwf).valid x p ↔ ArgAt x p := by
  rw [argAt_iff hwf]
  simp only [Problem.Pres.valid, pres, readAtom_length]
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [idxOf_pos hp] at h⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [idxOf_pos hp]⟩

theorem pres_tm (x p : A) : (pres hwf).tm x p = termAt x p := by
  classical
  by_cases h : ArgAt x p
  · have hv := (pres_valid hwf x p).mpr h
    rw [(pres hwf).tm_eq hv]
    have hp := hv.1
    change (readAtom (tbl A) x).args[idxOf p]'_ = _
    simp only [readAtom, List.getElem_map, List.getElem_range]
    rw [idxOf_pos hp]
    unfold readTerm termAt
    have hex : ∀ (Q : A → Prop), (∃ p' ∈ positions (tbl A), rank (tbl A) p' = rank (tbl A) p ∧ Q p') ↔
        Q p := by
      intro Q
      constructor
      · rintro ⟨p', hp', he, hq⟩
        rwa [← rank_inj hwf (mem_positions.mp hp') hp he]
      · intro hq; exact ⟨p, mem_positions.mpr hp, rfl, hq⟩
    simp only [tbl_eq]
    have e1 := hex (fun p' => RelMap nqArgVar ![x, p'])
    have e2 : ∀ b, (∃ p' ∈ positions (tbl A), rank (tbl A) p' = rank (tbl A) p ∧
        RelMap nqArgBit ![x, p', b]) ↔ ArgBit x p b :=
      fun b => hex (fun p' => RelMap nqArgBit ![x, p', b])
    simp only [e1, e2]
    rfl
  · have hnv : ¬(pres hwf).valid x p := fun hv => h ((pres_valid hwf x p).mp hv)
    have hout : ¬idxOf p < (readAtom (tbl A) x).args.length := by
      intro hlt
      by_cases hp : IsPosition p
      · exact hnv ⟨hp, hlt⟩
      · simp only [idxOf, hp, if_false, readAtom_length] at hlt
        have := readArity_le hwf x
        have : (positions (tbl A)).card ≤ Fintype.card A := Finset.card_le_univ _
        omega
    have h1 : (pres hwf).tm x p = .const 0 := by
      simp only [Problem.Pres.tm, pres]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    have h2 : ¬ArgVar x p := fun hv => h (hwf.2.2.2.2.2.2.2.1 x p hv)
    have h3 : (readNum (tbl A) fun b => decide (ArgBit x p b)) = 0 := by
      rw [← readNum_false (A := A)]
      congr 1
      funext b
      simp only [decide_eq_false_iff_not]
      exact fun hb => h (hwf.2.2.2.2.2.2.2.2.1 x p b hb).1
    rw [h1]
    unfold termAt
    simp [h2, h3]

theorem pres_isVar (x p : A) : ((pres hwf).tm x p).IsVar ↔ ArgVar x p := by
  classical
  rw [pres_tm]
  unfold termAt
  by_cases h : ArgVar x p <;> simp [h, Problem.Term.IsVar]

theorem pres_tm_eq (x p x' p' : A) :
    (pres hwf).tm x p = (pres hwf).tm x' p' ↔
      (ArgVar x p ↔ ArgVar x' p') ∧ ∀ b, (ArgBit x p b ↔ ArgBit x' p' b) := by
  rw [pres_tm, pres_tm, termAt_eq_iff x p x' p' hwf]

theorem pres_SPA (x x' : A) :
    (pres hwf).SPA x x' ↔ (∀ p, PredBit x p ↔ PredBit x' p) ∧ (∀ p, ArgAt x p ↔ ArgAt x' p) := by
  classical
  simp only [Problem.Pres.SPA, pres, readAtom_length]
  apply and_congr
  · change readNum (tbl A) _ = readNum (tbl A) _ ↔ _
    rw [readNum_eq_iff hwf]
    constructor
    · intro h p
      by_cases hp : IsPosition p
      · have := h p hp
        rw [Bool.eq_iff_iff, tbl_eq, tbl_eq] at this
        exact this
      · exact ⟨fun h' => absurd (hwf.2.2.2.2.2.1 x p h').2 hp,
          fun h' => absurd (hwf.2.2.2.2.2.1 x' p h').2 hp⟩
    · intro h p _
      rw [Bool.eq_iff_iff, tbl_eq, tbl_eq]
      exact h p
  · constructor
    · intro h p
      rw [argAt_iff hwf, argAt_iff hwf, h]
    · intro h
      rw [readArity_eq hwf, readArity_eq hwf]
      congr 1
      apply Finset.filter_congr
      intro p _
      exact h p

theorem pres_inj {x x' : A} (hpol : (IsPos x ∧ IsPos x') ∨ (IsNeg x ∧ IsNeg x'))
    (h : (pres hwf).atm x = (pres hwf).atm x') : x = x' := by
  apply hwf.2.2.2.2.2.2.2.2.2.2.1 x x'
  refine ⟨hpol, fun p => ?_⟩
  have hspa : (pres hwf).SPA x x' := ⟨by rw [h], by rw [h]⟩
  rw [pres_SPA hwf] at hspa
  have htm : (pres hwf).tm x p = (pres hwf).tm x' p := by
    simp only [Problem.Pres.tm, h]
  rw [pres_tm_eq hwf] at htm
  exact ⟨hspa.1 p, hspa.2 p, htm.1, htm.2⟩

end Spec
