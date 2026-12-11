import Spec
import Proof.Semantics

/-!
# Reading a well-formed structure

On a finite well-formed structure, the reader of `Spec` computes ranks of
positions, names of elements, atoms and tuples in the expected way. This file
describes them in terms of the relations of the structure.
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure Spec Problem

section Shorthands

variable {A : Type} [Spec.L.Structure A]

def SPos (a : A) : Prop := RelMap cgIsPos ![a]
def SQry (a : A) : Prop := RelMap cgQuery ![a]
def SPosEx (a : A) : Prop := RelMap cgPosEx ![a]
def SNegEx (a : A) : Prop := RelMap cgNegEx ![a]
def SLt (a b : A) : Prop := RelMap cgLt ![a, b]
def SBit (x p : A) : Prop := RelMap cgBit ![x, p]
def SSym (f s : A) : Prop := RelMap cgSym ![f, s]
def SFactOf (f e : A) : Prop := RelMap cgFactOf ![f, e]
def SArg (f p x : A) : Prop := RelMap cgArg ![f, p, x]
def STup (e p x : A) : Prop := RelMap cgTup ![e, p, x]

theorem classRel_true {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A) :
    classRel A R x = true ↔ RelMap R x := by
  unfold classRel; simp

end Shorthands

section WF

variable {A : Type} [Spec.L.Structure A]

/-- The consequences of well-formedness, named. -/
structure WF (A : Type) [Spec.L.Structure A] : Prop where
  lt_pos : ∀ x y : A, SLt x y → SPos x ∧ SPos y
  lt_irrefl : ∀ x : A, ¬ SLt x x
  lt_trans : ∀ x y z : A, SLt x y → SLt y z → SLt x z
  lt_total : ∀ x y : A, SPos x → SPos y → x = y ∨ SLt x y ∨ SLt y x
  bit_pos : ∀ x p : A, SBit x p → SPos p
  sym_fun : ∀ f s t : A, SSym f s → SSym f t → s = t
  sym_ex : ∀ f e : A, SFactOf f e → ∃ s, SSym f s
  arg_pos : ∀ f p x : A, SArg f p x → SPos p
  arg_fun : ∀ f p x y : A, SArg f p x → SArg f p y → x = y
  arg_init : ∀ f p x q : A, SArg f p x → SLt q p → ∃ y, SArg f q y
  tup_pos : ∀ e p x : A, STup e p x → SPos p
  tup_fun : ∀ e p x y : A, STup e p x → STup e p y → x = y
  tup_init : ∀ e p x q : A, STup e p x → SLt q p → ∃ y, STup e q y
  qry_ex : ∃ e : A, SQry e ∧ ∀ d, SQry d → d = e
  marks : ∀ e : A, ¬ (SQry e ∧ SPosEx e) ∧ ¬ (SQry e ∧ SNegEx e) ∧ ¬ (SPosEx e ∧ SNegEx e)

theorem wf_of_wellFormed (h : Spec.wellFormed A) : WF A := by
  have h' : WFProp A := realize_wfSentence.mp h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h'
  exact ⟨h1, h2, fun x y z a b => h3 x y z ⟨a, b⟩, fun x y a b => h4 x y ⟨a, b⟩, h5,
    fun f s t a b => h6 f s t ⟨a, b⟩, h7, h8, fun f p x y a b => h9 f p x y ⟨a, b⟩,
    fun f p x q a b => h10 f p x q ⟨a, b⟩, h11, fun e p x y a b => h12 e p x y ⟨a, b⟩,
    fun e p x q a b => h13 e p x q ⟨a, b⟩, h14, h15⟩

theorem wellFormed_iff_WFProp : Spec.wellFormed A ↔ WFProp A := realize_wfSentence

end WF

section Ranks

open Classical

variable {A : Type} [Spec.L.Structure A] [Fintype A]

variable (A) in
/-- All the elements, as a multiset. -/
abbrev UA : Multiset A := (Finset.univ : Finset A).val

/-- The rank of an element: the number of elements below it. -/
noncomputable def rk (p : A) : ℕ := rank (classRel A) (UA A) p

theorem rk_eq (p : A) : rk p = (Finset.univ.filter fun y => SLt y p).card := by
  unfold rk rank
  rw [Finset.card_def, Finset.filter_val]
  congr 1

variable (hw : WF A)
include hw

theorem rk_lt {p q : A} (h : SLt p q) : rk p < rk q := by
  rw [rk_eq, rk_eq]
  apply Finset.card_lt_card
  refine ⟨fun y hy => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hw.lt_trans _ _ _ hy h
  · have : p ∈ Finset.univ.filter fun y => SLt y p := hsub (by simpa using h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hw.lt_irrefl p this

theorem rk_inj {p q : A} (hp : SPos p) (hq : SPos q) (h : rk p = rk q) : p = q := by
  rcases hw.lt_total p q hp hq with h' | h' | h'
  · exact h'
  · exact absurd h (rk_lt hw h').ne
  · exact absurd h (rk_lt hw h').ne'

end Ranks

section Names

open Classical

variable {A : Type} [Spec.L.Structure A] [Fintype A]

/-- The name of an element. -/
noncomputable def nm (x : A) : ℕ := nameOf (classRel A) (UA A) x

theorem nm_eq (x : A) : nm x = ∑ p ∈ Finset.univ.filter (fun p => SBit x p), 2 ^ rk p := by
  unfold nm nameOf
  rw [Finset.sum_eq_multiset_sum, Finset.filter_val]
  congr 2

/-- The ranks of the bits of an element. -/
noncomputable def bitRanks (x : A) : Finset ℕ :=
  (Finset.univ.filter (fun p => SBit x p)).image rk

variable (hw : WF A)
include hw

theorem nm_eq_sum (x : A) : nm x = ∑ k ∈ bitRanks x, 2 ^ k := by
  rw [nm_eq, bitRanks, Finset.sum_image]
  intro p hp q hq h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
  exact rk_inj hw (hw.bit_pos _ _ hp) (hw.bit_pos _ _ hq) h

theorem nm_eq_iff (x y : A) : nm x = nm y ↔ ∀ p, SBit x p ↔ SBit y p := by
  constructor
  · intro h
    have hb : bitRanks x = bitRanks y := by
      rw [nm_eq_sum hw, nm_eq_sum hw] at h
      rw [← Finset.toFinset_bitIndices_sum_two_pow (bitRanks x), h,
        Finset.toFinset_bitIndices_sum_two_pow]
    have key : ∀ x y : A, bitRanks x = bitRanks y → ∀ p, SBit x p → SBit y p := by
      intro x y hb p hp
      have : rk p ∈ bitRanks y := by
        rw [← hb]; exact Finset.mem_image.mpr ⟨p, by simpa using hp, rfl⟩
      obtain ⟨p', hp', he⟩ := Finset.mem_image.mp this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      rwa [rk_inj hw (hw.bit_pos _ _ hp') (hw.bit_pos _ _ hp) he] at hp'
    exact fun p => ⟨key x y hb p, key y x hb.symm p⟩
  · intro h
    rw [nm_eq, nm_eq]
    congr 1
    ext p
    simp [h p]

end Names

section Sums

open Classical

variable {A : Type} [Fintype A]

theorem sum_filter_unique (P : A → Prop) (g : A → ℕ) {x : A} (hx : P x)
    (hu : ∀ y, P y → y = x) : ∑ y ∈ Finset.univ.filter P, g y = g x := by
  have : Finset.univ.filter P = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu y, fun h => h ▸ hx⟩
  rw [this, Finset.sum_singleton]

end Sums



section TRead

open Classical

variable {A : Type} [Spec.L.Structure A] [Fintype A]

/-- The name at position `p` of a tuple given by `T` (`0` if none). -/
noncomputable def tN (T : A → A → Prop) (p : A) : ℕ := ∑ x ∈ Finset.univ.filter (T p), nm x

/-- The positions used by a tuple given by `T`. -/
noncomputable def tS (T : A → A → Prop) : Finset A := Finset.univ.filter fun p => ∃ x, T p x

/-- A well-behaved tuple: entries at positions, at most one per position, on an
initial segment. -/
structure GoodT (T : A → A → Prop) : Prop where
  pos : ∀ p x, T p x → SPos p
  fn : ∀ p x y, T p x → T p y → x = y
  init : ∀ p x q, T p x → SLt q p → ∃ y, T q y

theorem tN_eq {T : A → A → Prop} (hT : GoodT T) {p x : A} (h : T p x) : tN T p = nm x :=
  sum_filter_unique _ _ h fun y hy => hT.fn p y x hy h

theorem tN_of_not {T : A → A → Prop} {p : A} (h : p ∉ tS T) : tN T p = 0 := by
  unfold tN
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact absurd (by simpa [tS] using ⟨x, hx⟩) h

theorem mem_tS {T : A → A → Prop} {p : A} : p ∈ tS T ↔ ∃ x, T p x := by simp [tS]

variable (hw : WF A)
include hw

theorem rk_lt_card {T : A → A → Prop} (hT : GoodT T) {p : A} (hp : p ∈ tS T) :
    rk p < (tS T).card := by
  rw [rk_eq]
  apply Finset.card_lt_card
  refine ⟨fun y hy => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨x, hx⟩ := mem_tS.mp hp
    exact mem_tS.mpr (hT.init p x y hx hy)
  · have := hsub hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hw.lt_irrefl p this

theorem exists_rk {T : A → A → Prop} (hT : GoodT T) {k : ℕ} (hk : k < (tS T).card) :
    ∃ p ∈ tS T, rk p = k := by
  have hsub : (tS T).image rk ⊆ Finset.range (tS T).card := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (rk_lt_card hw hT hp)
  have hinj : Set.InjOn rk (tS T : Set A) := by
    intro p hp q hq h
    obtain ⟨x, hx⟩ := mem_tS.mp hp
    obtain ⟨y, hy⟩ := mem_tS.mp hq
    exact rk_inj hw (hT.pos _ _ hx) (hT.pos _ _ hy) h
  have heq : (tS T).image rk = Finset.range (tS T).card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj]; simp)
  have : k ∈ (tS T).image rk := by rw [heq]; exact Finset.mem_range.mpr hk
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp this
  exact ⟨p, hp, rfl⟩

omit hw in
theorem tLen_eq (Tb : A → A → Bool) (T : A → A → Prop) (hTb : ∀ p x, Tb p x = true ↔ T p x) :
    tLen (UA A) Tb = (tS T).card := by
  unfold tLen tS
  rw [Finset.card_def, Finset.filter_val]
  congr 2
  funext p
  simp [mAny_iff, hTb]

theorem tAt_eq (Tb : A → A → Bool) (T : A → A → Prop) (hTb : ∀ p x, Tb p x = true ↔ T p x)
    (hT : GoodT T) {p : A} (hp : p ∈ tS T) : tAt (classRel A) (UA A) Tb (rk p) = tN T p := by
  unfold tAt tN
  rw [Finset.sum_eq_multiset_sum, Finset.filter_val]
  congr 2
  · apply Multiset.filter_congr
    intro x _
    simp only [mAny_iff, Finset.mem_val, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq, hTb]
    constructor
    · rintro ⟨p', hr, hx⟩
      obtain ⟨y, hy⟩ := mem_tS.mp hp
      have := rk_inj hw (hT.pos _ _ hx) (hT.pos _ _ hy) hr
      rwa [this] at hx
    · intro hx
      exact ⟨p, rfl, hx⟩

omit hw in
theorem tRead_length (Tb : A → A → Bool) (T : A → A → Prop)
    (hTb : ∀ p x, Tb p x = true ↔ T p x) :
    (tRead (classRel A) (UA A) Tb).length = (tS T).card := by
  simp [tRead, tLen_eq Tb T hTb]

include hw in
theorem tRead_get (Tb : A → A → Bool) (T : A → A → Prop) (hTb : ∀ p x, Tb p x = true ↔ T p x)
    (hT : GoodT T) {p : A} (hp : p ∈ tS T) :
    (tRead (classRel A) (UA A) Tb)[rk p]? = some (tN T p) := by
  have h1 := rk_lt_card hw hT hp
  simp only [tRead, tLen_eq Tb T hTb, List.getElem?_map, List.getElem?_range h1, Option.map_some]
  rw [tAt_eq hw Tb T hTb hT hp]

end TRead


section TReadEq

open Classical

variable {A : Type} [Spec.L.Structure A] [Fintype A] (hw : WF A)
include hw

theorem tS_eq_of_card {T T' : A → A → Prop} (hT : GoodT T) (hT' : GoodT T')
    (h : (tS T).card = (tS T').card) : tS T = tS T' := by
  have key : ∀ {T T' : A → A → Prop}, GoodT T → GoodT T' → (tS T).card = (tS T').card →
      tS T ⊆ tS T' := by
    intro T T' hT hT' h p hp
    by_contra hp'
    have hlt : tS T' ⊆ (tS T).erase p := by
      intro q hq
      refine Finset.mem_erase.mpr ⟨fun hqp => hp' (hqp ▸ hq), ?_⟩
      obtain ⟨x, hx⟩ := mem_tS.mp hp
      obtain ⟨y, hy⟩ := mem_tS.mp hq
      rcases hw.lt_total q p (hT'.pos _ _ hy) (hT.pos _ _ hx) with h1 | h1 | h1
      · exact absurd (h1 ▸ hq) hp'
      · exact mem_tS.mpr (hT.init p x q hx h1)
      · exact absurd (mem_tS.mpr (hT'.init q y p hy h1)) hp'
    have := Finset.card_le_card hlt
    rw [Finset.card_erase_of_mem hp] at this
    have hpos : 0 < (tS T).card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  exact Finset.Subset.antisymm (key hT hT' h) (key hT' hT h.symm)

theorem tRead_eq_iff (Tb : A → A → Bool) (T : A → A → Prop) (hTb : ∀ p x, Tb p x = true ↔ T p x)
    (hT : GoodT T) (l : List ℕ) :
    tRead (classRel A) (UA A) Tb = l ↔
      (tS T).card = l.length ∧ ∀ p ∈ tS T, l[rk p]? = some (tN T p) := by
  constructor
  · rintro rfl
    exact ⟨(tRead_length Tb T hTb).symm, fun p hp => tRead_get hw Tb T hTb hT hp⟩
  · rintro ⟨hl, hget⟩
    apply List.ext_getElem?
    intro k
    by_cases hk : k < (tS T).card
    · obtain ⟨p, hp, rfl⟩ := exists_rk hw hT hk
      rw [tRead_get hw Tb T hTb hT hp, hget p hp]
    · rw [List.getElem?_eq_none (by rw [tRead_length Tb T hTb]; omega),
        List.getElem?_eq_none (by omega)]

theorem tRead_eq_tRead_iff (Tb Tb' : A → A → Bool) (T T' : A → A → Prop)
    (hTb : ∀ p x, Tb p x = true ↔ T p x) (hTb' : ∀ p x, Tb' p x = true ↔ T' p x)
    (hT : GoodT T) (hT' : GoodT T') :
    tRead (classRel A) (UA A) Tb = tRead (classRel A) (UA A) Tb' ↔
      tS T = tS T' ∧ ∀ p ∈ tS T, tN T p = tN T' p := by
  rw [tRead_eq_iff hw Tb T hTb hT, tRead_length Tb' T' hTb']
  constructor
  · rintro ⟨hl, hget⟩
    have hS := tS_eq_of_card hw hT hT' hl
    refine ⟨hS, fun p hp => ?_⟩
    have := hget p hp
    rw [tRead_get hw Tb' T' hTb' hT' (hS ▸ hp)] at this
    exact (Option.some.inj this).symm
  · rintro ⟨hS, hN⟩
    refine ⟨by rw [hS], fun p hp => ?_⟩
    rw [tRead_get hw Tb' T' hTb' hT' (hS ▸ hp), hN p hp]

end TReadEq

end Gen
