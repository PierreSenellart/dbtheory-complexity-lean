import Proof.Core

/-!
# Reading well-formed structures

For a finite structure satisfying `Spec.WFProp`: ranks of indices, values of numbers, and
the lists and atoms the relations represent.
-/

namespace Read

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

open Classical

variable {A : Type} [L.Structure A]

/-- Atom-like elements, in the order of the well-formedness clauses. -/
def Atm (a : A) : Prop := QAtom a ∨ CAtom a ∨ Fct a

section Clauses

variable (hW : WFProp A)
include hW

theorem c01 : ∀ a : A, Idx a ∨ Num a ∨ QAtom a ∨ CAtom a ∨ Ex a ∨ Fct a := hW.1
theorem c02 : ∀ a : A, (Idx a → ¬Num a ∧ ¬QAtom a ∧ ¬CAtom a ∧ ¬Ex a ∧ ¬Fct a) ∧
    (Num a → ¬QAtom a ∧ ¬CAtom a ∧ ¬Ex a ∧ ¬Fct a) ∧ (QAtom a → ¬CAtom a ∧ ¬Ex a ∧ ¬Fct a) ∧
    (CAtom a → ¬Ex a ∧ ¬Fct a) ∧ (Ex a → ¬Fct a) := hW.2.1
theorem c03 : ∀ i j : A, Lt i j → Idx i ∧ Idx j := hW.2.2.1
theorem c04 : ∀ i : A, ¬Lt i i := hW.2.2.2.1
theorem c05 : ∀ i j k : A, Lt i j → Lt j k → Lt i k := hW.2.2.2.2.1
theorem c06 : ∀ i j : A, Idx i → Idx j → Lt i j ∨ i = j ∨ Lt j i := hW.2.2.2.2.2.1
theorem c07 : ∀ n i : A, Bit n i → Num n ∧ Idx i := hW.2.2.2.2.2.2.1
theorem c08 : ∀ n n' : A, Num n → Num n' → (∀ i : A, Idx i → (Bit n i ↔ Bit n' i)) → n = n' :=
  hW.2.2.2.2.2.2.2.1
theorem c09 : ∀ a n : A, Rel a n → (QAtom a ∨ CAtom a ∨ Fct a) ∧ Num n := hW.2.2.2.2.2.2.2.2.1
theorem c10 : ∀ a n n' : A, Rel a n → Rel a n' → n = n' := hW.2.2.2.2.2.2.2.2.2.1
theorem c11 : ∀ a : A, QAtom a ∨ CAtom a ∨ Fct a → ∃ n : A, Rel a n := hW.2.2.2.2.2.2.2.2.2.2.1
theorem c12 : ∀ i n : A, QHead i n → Idx i ∧ Num n := hW.2.2.2.2.2.2.2.2.2.2.2.1
theorem c13 : ∀ i n n' : A, QHead i n → QHead i n' → n = n' := hW.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c14 : ∀ i n j : A, QHead i n → Lt j i → ∃ n' : A, QHead j n' :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c15 : ∀ i n : A, CHead i n → Idx i ∧ Num n := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c16 : ∀ i n n' : A, CHead i n → CHead i n' → n = n' :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c17 : ∀ i n j : A, CHead i n → Lt j i → ∃ n' : A, CHead j n' :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c18 : ∀ a i n : A, Arg a i n → (QAtom a ∨ CAtom a ∨ Fct a) ∧ Idx i ∧ Num n :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c19 : ∀ a i n n' : A, Arg a i n → Arg a i n' → n = n' :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c20 : ∀ a i n j : A, Arg a i n → Lt j i → ∃ n' : A, Arg a j n' :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c21 : ∀ e i n : A, Tup e i n → Ex e ∧ Idx i ∧ Num n :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c22 : ∀ e i n n' : A, Tup e i n → Tup e i n' → n = n' :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c23 : ∀ e i n j : A, Tup e i n → Lt j i → ∃ n' : A, Tup e j n' :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c24 : ∀ f e : A, FactOf f e → Fct f ∧ Ex e :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c25 : ∀ f e e' : A, FactOf f e → FactOf f e' → e = e' :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c26 : ∀ f : A, Fct f → ∃ e : A, FactOf f e :=
  hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end Clauses

/-! ### List relations -/

/-- A relation from indices to numbers that is functional and downward closed. -/
def ListRel (R : A → A → Prop) : Prop :=
  (∀ i n, R i n → Idx i ∧ Num n) ∧ (∀ i n n', R i n → R i n' → n = n') ∧
    ∀ i n j, R i n → Lt j i → ∃ n', R j n'

section Lists

variable (hW : WFProp A)
include hW

theorem listRel_qhead : ListRel (QHead (A := A)) := ⟨c12 hW, c13 hW, c14 hW⟩
theorem listRel_chead : ListRel (CHead (A := A)) := ⟨c15 hW, c16 hW, c17 hW⟩
theorem listRel_arg (a : A) : ListRel (Arg a) :=
  ⟨fun i n h => (c18 hW a i n h).2, c19 hW a, c20 hW a⟩
theorem listRel_tup (e : A) : ListRel (Tup e) :=
  ⟨fun i n h => (c21 hW e i n h).2, c22 hW e, c23 hW e⟩

end Lists

/-! ### Ranks -/

theorem card_eq_ncard (P : A → Prop) : Nat.card {j // P j} = Set.ncard {j | P j} :=
  Nat.card_coe_set_eq _

theorem rank_eq (i : A) : rank i = Set.ncard {j | Idx j ∧ Lt j i} := card_eq_ncard _

variable [Finite A]

section Ranks

variable (hW : WFProp A)
include hW

theorem rank_lt {i j : A} (h : Lt i j) : rank i < rank j := by
  rw [rank_eq, rank_eq]
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  rw [Set.ssubset_def]
  refine ⟨fun k hk => ⟨hk.1, c05 hW _ _ _ hk.2 h⟩, fun hsub => ?_⟩
  have : i ∈ {j_1 | Idx j_1 ∧ Lt j_1 j} := ⟨(c03 hW i j h).1, h⟩
  exact c04 hW i (hsub this).2

theorem rank_inj {i j : A} (hi : Idx i) (hj : Idx j) (h : rank i = rank j) : i = j := by
  rcases c06 hW i j hi hj with h1 | h1 | h1
  · exact absurd h (rank_lt hW h1).ne
  · exact h1
  · exact absurd h (rank_lt hW h1).ne'

theorem rank_lt_card (i : A) : rank i < Nat.card A := by
  rw [rank_eq, ← Set.ncard_univ]
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  rw [Set.ssubset_def]
  exact ⟨fun _ _ => trivial, fun hsub => c04 hW i (hsub (Set.mem_univ i)).2⟩

/-- In a downward-closed set of indices, membership is a bound on the rank. -/
theorem downset_iff (S : A → Prop) (hS : ∀ i, S i → Idx i) (hd : ∀ i j, S i → Lt j i → S j)
    {i : A} (hi : Idx i) : S i ↔ rank i < Set.ncard {k | S k} := by
  constructor
  · intro h
    rw [rank_eq]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    rw [Set.ssubset_def]
    exact ⟨fun k hk => hd i k h hk.2, fun hsub => c04 hW i (hsub h).2⟩
  · intro h
    by_contra hn
    have : Set.ncard {k | S k} ≤ rank i := by
      rw [rank_eq]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro k hk
      refine ⟨hS k hk, ?_⟩
      rcases c06 hW k i (hS k hk) hi with h1 | h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hk) hn
      · exact absurd (hd k i hk h1) hn
    omega

/-- Every rank below the size of a downward-closed set of indices is attained in it. -/
theorem downset_surj (S : A → Prop) (hS : ∀ i, S i → Idx i) (hd : ∀ i j, S i → Lt j i → S j)
    {r : ℕ} (hr : r < Set.ncard {k | S k}) : ∃ i, S i ∧ rank i = r := by
  by_contra hn
  push Not at hn
  have h1 : Set.ncard {k | S k} ≤ Set.ncard (((Finset.range (Set.ncard {k | S k})).erase r :
      Finset ℕ) : Set ℕ) := by
    apply Set.ncard_le_ncard_of_injOn rank _ _ (Set.toFinite _)
    · intro k hk
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_diff, Set.mem_Iio,
        Set.mem_singleton_iff]
      exact ⟨(downset_iff hW S hS hd (hS k hk)).mp hk, hn k hk⟩
    · intro a ha b hb hab
      exact rank_inj hW (hS a ha) (hS b hb) hab
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (by simpa using hr),
    Finset.card_range] at h1
  omega

end Ranks

/-! ### Values of numbers -/

/-- The value of a number element: its bits read along the ranks of the indices. -/
def numVal (n : A) : ℕ :=
  ofBits ((List.range (Nat.card A)).map fun r => decide (∃ i, Idx i ∧ rank i = r ∧ Bit n i))

section Values

variable (hW : WFProp A)
include hW

theorem numIs_numVal {n : A} (hn : Num n) : NumIs n (numVal n) := by
  refine ⟨hn, fun i hi => ?_, fun b hb => ?_⟩
  · rw [numVal, testBit_ofBits]
    rw [List.getD_eq_getElem _ _ (by simpa using rank_lt_card hW i)]
    simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨i, hi, rfl, h⟩
    · rintro ⟨j, hj, hr, hb⟩
      rwa [rank_inj hW hj hi hr] at hb
  · rw [numVal, testBit_ofBits] at hb
    by_cases hlt : b < Nat.card A
    · rw [List.getD_eq_getElem _ _ (by simpa using hlt)] at hb
      simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq] at hb
      obtain ⟨i, hi, hr, -⟩ := hb
      exact ⟨i, hi, hr⟩
    · rw [List.getD_eq_default _ _ (by simpa using hlt)] at hb
      exact absurd hb (by simp)

theorem numIs_inj {n n' : A} {m : ℕ} (h : NumIs n m) (h' : NumIs n' m) : n = n' :=
  c08 hW n n' h.1 h'.1 fun i hi => (h.2.1 i hi).trans (h'.2.1 i hi).symm

theorem numIs_iff {n : A} (hn : Num n) {m : ℕ} : NumIs n m ↔ m = numVal n :=
  ⟨fun h => numIs_unique h (numIs_numVal hW hn), fun h => h ▸ numIs_numVal hW hn⟩

theorem numVal_inj {n n' : A} (hn : Num n) (hn' : Num n') (h : numVal n = numVal n') : n = n' :=
  numIs_inj hW (numIs_numVal hW hn) (h ▸ numIs_numVal hW hn')

end Values

/-- The number element of a given value, if any (and `d` otherwise). -/
def numOf (d : A) (m : ℕ) : A :=
  if h : ∃ n : A, Num n ∧ numVal n = m then Classical.choose h else d

theorem numOf_spec (hW : WFProp A) {d n : A} (hn : Num n) : numOf d (numVal n) = n := by
  have h : ∃ n' : A, Num n' ∧ numVal n' = numVal n := ⟨n, hn, rfl⟩
  rw [numOf, dif_pos h]
  exact numVal_inj hW (Classical.choose_spec h).1 hn (Classical.choose_spec h).2

theorem numOf_of_numIs (hW : WFProp A) {d n : A} {m : ℕ} (h : NumIs n m) : numOf d m = n := by
  rw [(numIs_iff hW h.1).mp h]
  exact numOf_spec hW h.1

/-! ### Lists -/

section ListLemmas

variable (hW : WFProp A)
include hW

theorem listIs_mem_iff {R : A → A → Prop} {l : List ℕ} (hl : ListIs R l) {i : A} (hi : Idx i) :
    (∃ n, R i n) ↔ rank i < l.length := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨-, m, hm, -⟩ := hl.1 i n hn
    exact (List.getElem?_eq_some_iff.mp hm).1
  · intro h
    obtain ⟨i', n, hi', hr, hR⟩ := hl.2 _ h
    rw [rank_inj hW hi' hi hr] at hR
    exact ⟨n, hR⟩

theorem listIs_get {R : A → A → Prop} {l : List ℕ} (hl : ListIs R l) {i n : A} (h : R i n) :
    ∃ hr : rank i < l.length, NumIs n l[rank i] := by
  obtain ⟨-, m, hm, hn⟩ := hl.1 i n h
  obtain ⟨hr, hm'⟩ := List.getElem?_eq_some_iff.mp hm
  exact ⟨hr, hm' ▸ hn⟩

theorem listIs_val {R : A → A → Prop} {l : List ℕ} (hl : ListIs R l) {i n : A} (h : R i n) :
    ∃ hr : rank i < l.length, l[rank i] = numVal n := by
  obtain ⟨hr, hn⟩ := listIs_get hW hl h
  exact ⟨hr, (numIs_iff hW hn.1).mp hn⟩

/-- Two lists read along the same positions have the same length. -/
theorem length_eq_of_listIs {R R' : A → A → Prop} {l l' : List ℕ} (hl : ListIs R l)
    (hl' : ListIs R' l') (h : ∀ i, Idx i → ((∃ n, R i n) ↔ ∃ n, R' i n)) :
    l.length = l'.length := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨i, n, hi, hr, hR⟩ := hl'.2 _ hlt
    have := (listIs_mem_iff hW hl hi).mp ((h i hi).mpr ⟨n, hR⟩)
    omega
  · obtain ⟨i, n, hi, hr, hR⟩ := hl.2 _ hlt
    have := (listIs_mem_iff hW hl' hi).mp ((h i hi).mp ⟨n, hR⟩)
    omega

theorem listIs_positions {R R' : A → A → Prop} {l l' : List ℕ} (hl : ListIs R l)
    (hl' : ListIs R' l') (h : l.length = l'.length) (i : A) :
    (∃ n, R i n) ↔ ∃ n, R' i n := by
  by_cases hi : Idx i
  · rw [listIs_mem_iff hW hl hi, listIs_mem_iff hW hl' hi, h]
  · constructor
    · rintro ⟨n, hn⟩; exact absurd (hl.1 i n hn).1 hi
    · rintro ⟨n, hn⟩; exact absurd (hl'.1 i n hn).1 hi

/-- The list a list relation represents. -/
def listOf (R : A → A → Prop) : List ℕ :=
  (List.range (Set.ncard {i | ∃ n, R i n})).map fun r =>
    if h : ∃ n i, Idx i ∧ rank i = r ∧ R i n then numVal (Classical.choose h) else 0

omit hW in
theorem listIs_listOf {R : A → A → Prop} (hW : WFProp A) (hR : ListRel R) :
    ListIs R (listOf R) := by
  have hS : ∀ i, (∃ n, R i n) → Idx i := fun i ⟨n, hn⟩ => (hR.1 i n hn).1
  have hd : ∀ i j, (∃ n, R i n) → Lt j i → ∃ n, R j n := fun i j ⟨n, hn⟩ hj => hR.2.2 i n j hn hj
  refine ⟨fun i n h => ⟨(hR.1 i n h).1, ?_⟩, fun j hj => ?_⟩
  · have hi := (hR.1 i n h).1
    have hr := (downset_iff hW _ hS hd hi).mp ⟨n, h⟩
    refine ⟨_, List.getElem?_eq_getElem (by simpa [listOf] using hr), ?_⟩
    simp only [listOf, List.getElem_map, List.getElem_range]
    have hex : ∃ n i', Idx i' ∧ rank i' = rank i ∧ R i' n := ⟨n, i, hi, rfl, h⟩
    rw [dif_pos hex]
    obtain ⟨i', hi', hr', hR'⟩ := Classical.choose_spec hex
    rw [rank_inj hW hi' hi hr'] at hR'
    rw [hR.2.1 i _ _ hR' h]
    exact numIs_numVal hW (hR.1 i n h).2
  · simp only [listOf, List.length_map, List.length_range] at hj
    obtain ⟨i, ⟨n, hn⟩, hr⟩ := downset_surj hW _ hS hd hj
    exact ⟨i, n, hS i ⟨n, hn⟩, hr, hn⟩

/-- The atom an atom-like element represents. -/
def atomOf (a : A) : Atom :=
  ⟨if h : ∃ n, Rel a n then numVal (Classical.choose h) else 0, listOf (Arg a)⟩

omit hW in
theorem atomIs_atomOf (hW : WFProp A) {a : A} (ha : Atm a) : AtomIs a (atomOf a) := by
  obtain ⟨n, hn⟩ := c11 hW a ha
  refine ⟨⟨n, hn⟩, fun n' hn' => ?_, listIs_listOf hW (listRel_arg hW a)⟩
  have hex : ∃ n, Rel a n := ⟨n, hn⟩
  simp only [atomOf, dif_pos hex]
  rw [c10 hW a _ _ (Classical.choose_spec hex) hn']
  exact numIs_numVal hW (c09 hW a n' hn').2

theorem atm_of_atomIs {a : A} {α : Atom} (h : AtomIs a α) : Atm a := by
  obtain ⟨n, hn⟩ := h.1
  exact (c09 hW a n hn).1

theorem atomIs_iff {a : A} {α : Atom} (h : AtomIs a α) {β : Atom} : AtomIs a β ↔ β = α :=
  ⟨fun h' => atomIs_unique h' h, fun h' => h' ▸ h⟩

/-- Relation symbols of atoms compared through the elements. -/
theorem rel_eq_iff {a b : A} {α β : Atom} (ha : AtomIs a α) (hb : AtomIs b β) :
    (∀ n, Rel a n ↔ Rel b n) ↔ α.rel = β.rel := by
  obtain ⟨n, hn⟩ := ha.1
  obtain ⟨n', hn'⟩ := hb.1
  constructor
  · intro h
    exact numIs_unique (ha.2.1 n hn) (hb.2.1 n ((h n).mp hn))
  · intro h k
    have e : n = n' := numIs_inj hW (ha.2.1 n hn) (h ▸ hb.2.1 n' hn')
    subst e
    constructor
    · intro hk; rw [c10 hW a _ _ hk hn]; exact hn'
    · intro hk; rw [c10 hW b _ _ hk hn']; exact hn

theorem arity_eq_iff {a b : A} {α β : Atom} (ha : AtomIs a α) (hb : AtomIs b β) :
    (∀ i, (∃ n, Arg a i n) ↔ ∃ n, Arg b i n) ↔ α.args.length = β.args.length :=
  ⟨fun h => length_eq_of_listIs hW ha.2.2 hb.2.2 fun i _ => h i,
    fun h i => listIs_positions hW ha.2.2 hb.2.2 h i⟩

end ListLemmas

end

end Read
