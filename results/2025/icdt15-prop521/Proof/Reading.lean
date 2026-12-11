import Spec

/-!
# Reading a well-formed structure

On a well-formed structure, the positions are ranked injectively, the number written by an
element has binary digit `1` exactly at the ranks of its `bit` positions, so that distinct
variables (resp. relation symbols) write distinct numbers, and the list written by a
relation is the list of the names of its entries, in the order of the positions.
-/

set_option linter.unusedSectionVars false

open FirstOrder Language Structure Spec Problem

namespace Proof

/-- Binary digits of a sum of distinct powers of two. -/
theorem testBit_sum_pow (c : ℕ → Prop) [DecidablePred c] :
    ∀ (N m : ℕ), (∑ r ∈ Finset.range N, if c r then 2 ^ r else 0).testBit m = true ↔
      m < N ∧ c m := by
  have hlt : ∀ N, (∑ r ∈ Finset.range N, if c r then 2 ^ r else 0) < 2 ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      split_ifs <;> omega
  intro N
  induction N with
  | zero => intro m; simp
  | succ N ih =>
    intro m
    rw [Finset.sum_range_succ]
    by_cases hc : c N
    · rw [ite_eq_left hc, add_comm]
      rcases lt_trichotomy m N with hm | rfl | hm
      · rw [Nat.testBit_two_pow_add_gt hm, ih]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨_, h2⟩; exact ⟨hm, h2⟩
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt (hlt m)]
        simp [hc]
      · have : 2 ^ N + (∑ r ∈ Finset.range N, if c r then 2 ^ r else 0) < 2 ^ m := by
          have := hlt N
          have h2 : 2 ^ (N + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          rw [pow_succ] at h2
          omega
        rw [Nat.testBit_eq_false_of_lt this]
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro h; omega
    · rw [ite_eq_right hc, add_zero, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact h
        · subst h; exact absurd h2 hc

section Reading

variable {A : Type} [Spec.L.Structure A] [Fintype A]
  [∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A), Decidable (RelMap R x)]

/-! ### Ranks -/

section Ranks

variable (ho : WFOrder A)
include ho

theorem lt_pos {x y : A} (h : Lt x y) : IsPos x ∧ IsPos y := ho.1 x y h

theorem lt_irrefl' (x : A) : ¬Lt x x := ho.2.1 x

theorem lt_trans' {x y z : A} (h1 : Lt x y) (h2 : Lt y z) : Lt x z := ho.2.2.1 x y z h1 h2

theorem lt_total' {x y : A} (hx : IsPos x) (hy : IsPos y) : x = y ∨ Lt x y ∨ Lt y x :=
  ho.2.2.2 x y hx hy

theorem rank_lt_rank {j j' : A} (h : Lt j j') : rank j < rank j' := by
  unfold rank
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, lt_trans' ho hx.2 h⟩
  · intro hsub
    have : j ∈ Finset.univ.filter fun j'' : A => IsPos j'' ∧ Lt j'' j' := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(lt_pos ho h).1, h⟩
    have := hsub this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact lt_irrefl' ho j this.2

theorem rank_inj {j j' : A} (hj : IsPos j) (hj' : IsPos j') (h : rank j = rank j') : j = j' := by
  rcases lt_total' ho hj hj' with h' | h' | h'
  · exact h'
  · exact absurd h (ne_of_lt (rank_lt_rank ho h'))
  · exact absurd h (ne_of_gt (rank_lt_rank ho h'))

theorem lt_iff_rank {j j' : A} (hj : IsPos j) (hj' : IsPos j') : Lt j j' ↔ rank j < rank j' := by
  refine ⟨rank_lt_rank ho, fun h => ?_⟩
  rcases lt_total' ho hj hj' with h' | h' | h'
  · subst h'; exact absurd h (lt_irrefl _)
  · exact h'
  · exact absurd h (not_lt.2 (le_of_lt (rank_lt_rank ho h')))

theorem rank_lt_numPos {j : A} (hj : IsPos j) : rank j < numPos A := by
  unfold rank numPos
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  · intro hsub
    have : j ∈ Finset.univ.filter fun j'' : A => IsPos j'' := by simpa using hj
    have := hsub this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact lt_irrefl' ho j this.2

theorem rank_surj {r : ℕ} (hr : r < numPos A) : ∃ j : A, IsPos j ∧ rank j = r := by
  have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.univ.filter fun j : A => IsPos j)
    (t := Finset.range (numPos A)) (fun j _ => rank j)
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simpa using rank_lt_numPos ho hj)
    (fun j₁ j₂ h₁ h₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact rank_inj ho h₁ h₂ h)
    (by simp [numPos]) r (by simpa using hr)
  obtain ⟨j, hj, hr⟩ := this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, hj, hr.symm⟩

end Ranks

/-! ### Names -/

theorem testBit_nameOf (x : A) (r : ℕ) :
    (nameOf x).testBit r = true ↔ r < numPos A ∧ ∃ j : A, IsPos j ∧ Bit x j ∧ rank j = r := by
  unfold nameOf
  exact testBit_sum_pow (fun r => ∃ j : A, IsPos j ∧ Bit x j ∧ rank j = r) _ r

theorem bit_iff_of_nameOf_eq (ho : WFOrder A) (hb : WFBits A) {x y : A}
    (h : nameOf x = nameOf y) (j : A) : Bit x j ↔ Bit y j := by
  have key : ∀ x y : A, nameOf x = nameOf y → Bit x j → Bit y j := by
    intro x y h hx
    have hj := (hb x j hx).2
    have := (testBit_nameOf x (rank j)).2 ⟨rank_lt_numPos ho hj, j, hj, hx, rfl⟩
    rw [h, testBit_nameOf] at this
    obtain ⟨-, j', hj', hy, hr⟩ := this
    rwa [rank_inj ho hj' hj hr] at hy
  exact ⟨key x y h, key y x h.symm⟩

theorem nameOf_inj_var (hwf : WF A) {x y : A} (hx : IsVar x) (hy : IsVar y)
    (h : nameOf x = nameOf y) : x = y :=
  hwf.2.2.2.2.2.2.2.1 x y hx hy (bit_iff_of_nameOf_eq hwf.2.1 hwf.2.2.1 h)

theorem nameOf_inj_rel (hwf : WF A) {x y : A} (hx : IsRel x) (hy : IsRel y)
    (h : nameOf x = nameOf y) : x = y :=
  hwf.2.2.2.2.2.2.2.2 x y hx hy (bit_iff_of_nameOf_eq hwf.2.1 hwf.2.2.1 h)

/-! ### Lists -/

/-- A relation `H j v` writes a list: it relates positions to variables, is functional and
prefix-closed. -/
structure IsList (H : A → A → Prop) : Prop where
  dom : ∀ j v, H j v → IsPos j ∧ IsVar v
  func : ∀ j v w, H j v → H j w → v = w
  pre : ∀ j j' v, H j v → Lt j' j → ∃ w, H j' w

theorem isList_of_wfList {R : Spec.L.Relations 2} (h : WFList A R) :
    IsList (fun j v : A => RelMap R ![j, v]) :=
  ⟨h.1, h.2.1, h.2.2⟩

theorem isList_arg (h : WFArgs A) (a : A) : IsList (fun j v : A => Arg a j v) :=
  ⟨fun j v hv => ⟨(h.1 a j v hv).2.1, (h.1 a j v hv).2.2⟩, fun j v w => h.2.1 a j v w,
    fun j j' v => h.2.2 a j j' v⟩

section Lists

variable (ho : WFOrder A) {H : A → A → Prop} [DecidableRel H] (hH : IsList H)
include ho hH

theorem exists_iff_rank_lt {j : A} (hj : IsPos j) : (∃ v, H j v) ↔ rank j < listLen H := by
  unfold rank listLen
  constructor
  · rintro ⟨v, hv⟩
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, hH.pre j x v hv hx.2⟩
    · intro hsub
      have : j ∈ Finset.univ.filter fun j' : A => IsPos j' ∧ ∃ v, H j' v := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj, v, hv⟩
      have := hsub this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact lt_irrefl' ho j this.2
  · intro hlt
    by_contra hne
    refine absurd hlt (not_lt.2 (Finset.card_le_card ?_))
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨hpe, w, hw⟩ := he
    refine ⟨hpe, ?_⟩
    rcases lt_total' ho hpe hj with h | h | h
    · subst h; exact absurd ⟨w, hw⟩ hne
    · exact h
    · exact absurd (hH.pre e j w hw h) hne

theorem listLen_le_numPos : listLen H ≤ numPos A := by
  unfold listLen numPos
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.1

omit hH in
theorem entry_exists_aux {r : ℕ} (hH : IsList H) (hr : r < listLen H) :
    ∃ v j, IsPos j ∧ H j v ∧ rank j = r := by
  obtain ⟨j, hj, rfl⟩ := rank_surj ho (lt_of_lt_of_le hr (listLen_le_numPos ho hH))
  obtain ⟨v, hv⟩ := (exists_iff_rank_lt ho hH hj).2 hr
  exact ⟨v, j, hj, hv, rfl⟩

end Lists

variable [Nonempty A]

/-- The element at rank `r` of the list written by `H`. -/
noncomputable def entryE (H : A → A → Prop) (r : ℕ) : A :=
  Classical.epsilon fun v => ∃ j, IsPos j ∧ H j v ∧ rank j = r

/-- The list of elements written by `H`. -/
noncomputable def elist (H : A → A → Prop) [DecidableRel H] : List A :=
  (List.range (listLen H)).map (entryE H)

section Lists2

variable (ho : WFOrder A) {H : A → A → Prop} [DecidableRel H] (hH : IsList H)
include ho hH

theorem entryE_spec {r : ℕ} (hr : r < listLen H) :
    ∃ j, IsPos j ∧ H j (entryE H r) ∧ rank j = r := by
  obtain ⟨v, hv⟩ := entry_exists_aux ho hH hr
  exact Classical.epsilon_spec (p := fun v => ∃ j, IsPos j ∧ H j v ∧ rank j = r) ⟨v, hv⟩

theorem eq_entryE {j v : A} (hv : H j v) : v = entryE H (rank j) := by
  have hj := (hH.dom j v hv).1
  obtain ⟨j', hj', hv', hr⟩ := entryE_spec ho hH ((exists_iff_rank_lt ho hH hj).1 ⟨v, hv⟩)
  rw [rank_inj ho hj' hj hr] at hv'
  exact hH.func j v _ hv hv'

theorem rank_lt_listLen {j v : A} (hv : H j v) : rank j < listLen H :=
  (exists_iff_rank_lt ho hH (hH.dom j v hv).1).1 ⟨v, hv⟩

theorem entry_eq {r : ℕ} (hr : r < listLen H) : entry H r = nameOf (entryE H r) := by
  unfold entry
  have : (Finset.univ.filter fun v : A => ∃ j, IsPos j ∧ H j v ∧ rank j = r) =
      {entryE H r} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨j, -, hv, rfl⟩
      exact eq_entryE ho hH hv
    · rintro rfl
      exact entryE_spec ho hH hr
  rw [this, Finset.image_singleton]
  simp [minOr]

theorem readList_eq : readList H = (elist H).map nameOf := by
  unfold readList elist
  rw [List.map_map]
  exact List.map_congr_left fun r hr => entry_eq ho hH (List.mem_range.1 hr)

theorem length_elist : (elist H).length = listLen H := by simp [elist]

theorem mem_elist {v : A} : v ∈ elist H ↔ ∃ j, H j v := by
  unfold elist
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨j, -, hj, -⟩ := entryE_spec ho hH hr
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨rank j, rank_lt_listLen ho hH hj, (eq_entryE ho hH hj).symm⟩

theorem isVar_of_mem_elist {v : A} (h : v ∈ elist H) : IsVar v := by
  obtain ⟨j, hj⟩ := (mem_elist ho hH).1 h
  exact (hH.dom j v hj).2

end Lists2

theorem listLen_eq_iff (ho : WFOrder A) {H₁ H₂ : A → A → Prop} [DecidableRel H₁]
    [DecidableRel H₂] (h₁ : IsList H₁) (h₂ : IsList H₂) :
    listLen H₁ = listLen H₂ ↔ ∀ j, (∃ v, H₁ j v) ↔ (∃ w, H₂ j w) := by
  constructor
  · intro h j
    by_cases hj : IsPos j
    · rw [exists_iff_rank_lt ho h₁ hj, exists_iff_rank_lt ho h₂ hj, h]
    · constructor
      · rintro ⟨v, hv⟩; exact absurd (h₁.dom j v hv).1 hj
      · rintro ⟨v, hv⟩; exact absurd (h₂.dom j v hv).1 hj
  · intro h
    unfold listLen
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h j]

theorem elist_map_eq_iff (ho : WFOrder A) {H₁ H₂ : A → A → Prop} [DecidableRel H₁]
    [DecidableRel H₂] (h₁ : IsList H₁) (h₂ : IsList H₂) {β : Type} (f g : A → β) :
    (elist H₁).map f = (elist H₂).map g ↔
      (∀ j, (∃ v, H₁ j v) ↔ (∃ w, H₂ j w)) ∧ ∀ j v w, H₁ j v → H₂ j w → f v = g w := by
  constructor
  · intro h
    have hlen : listLen H₁ = listLen H₂ := by
      have := congrArg List.length h
      simp only [List.length_map, length_elist ho h₁, length_elist ho h₂] at this
      exact this
    refine ⟨(listLen_eq_iff ho h₁ h₂).1 hlen, fun j v w hv hw => ?_⟩
    have hr₁ := rank_lt_listLen ho h₁ hv
    have hr₂ := rank_lt_listLen ho h₂ hw
    rw [eq_entryE ho h₁ hv, eq_entryE ho h₂ hw]
    have := congrArg (fun l => l[rank j]?) h
    simp only [elist, List.getElem?_map, List.getElem?_range hr₁, List.getElem?_range hr₂,
      Option.map_some, Option.some.injEq] at this
    exact this
  · rintro ⟨hlen, hpt⟩
    have hlen' := (listLen_eq_iff ho h₁ h₂).2 hlen
    refine List.ext_getElem (by simp [length_elist ho h₁, length_elist ho h₂, hlen']) ?_
    intro r hr _
    simp only [List.getElem_map, elist, List.getElem_range]
    have hr' : r < listLen H₁ := by simpa [elist] using hr
    obtain ⟨j, hj, hv, rfl⟩ := entryE_spec ho h₁ hr'
    obtain ⟨w, hw⟩ := (hlen j).1 ⟨_, hv⟩
    rw [← eq_entryE ho h₂ hw]
    exact hpt j _ w hv hw

/-! ### Relation symbols of atoms -/

/-- The relation symbol element of an atom. -/
noncomputable def relE (a : A) : A := Classical.epsilon fun r => AtomRel a r

theorem relE_spec (h : WFAtomRel A) {a : A} (ha : AtomL a ∨ AtomR a) : AtomRel a (relE a) := by
  obtain ⟨r, hr⟩ := h.2.1 a ha
  exact Classical.epsilon_spec (p := fun r => AtomRel a r) ⟨r, hr⟩

theorem eq_relE (h : WFAtomRel A) {a r : A} (hr : AtomRel a r) : r = relE a :=
  h.2.2 a r _ hr (relE_spec h (h.1 a r hr).1)

theorem relName_eq (h : WFAtomRel A) {a : A} (ha : AtomL a ∨ AtomR a) :
    relName a = nameOf (relE a) := by
  unfold relName
  have : (Finset.univ.filter fun r : A => AtomRel a r) = {relE a} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨eq_relE h, fun hr => hr ▸ relE_spec h ha⟩
  rw [this, Finset.image_singleton]
  simp [minOr]

theorem readAtom_eq (hwf : WF A) {a : A} (ha : AtomL a ∨ AtomR a) :
    readAtom a = ⟨nameOf (relE a), (elist fun j v => Arg a j v).map nameOf⟩ := by
  unfold readAtom
  rw [relName_eq hwf.2.2.2.2.2.1 ha, readList_eq hwf.2.1 (isList_arg hwf.2.2.2.2.2.2.1 a)]

end Reading

end Proof
