import Proof.Corridor

/-!
# The automata of the query, as read on the instance

The shape automaton with its digit conditions stated with the order of the instance (as the
first-order interpretation states them), the one-letter automata of the markers, and their
agreement with `shapeNFA` when the digits are listed in increasing order.
-/

namespace VM

variable {A : Type} (S : TSys A)

/-- `d` is the least digit. -/
def FirstDig (d : A) : Prop := S.dig d ∧ ∀ y, S.dig y → S.le d y

/-- `d` is the greatest digit. -/
def LastDig (d : A) : Prop := S.dig d ∧ ∀ y, S.dig y → S.le y d

/-- `d'` is the next digit after `d`. -/
def ConsecDig (d d' : A) : Prop :=
  S.dig d ∧ S.dig d' ∧ d ≠ d' ∧ S.le d d' ∧ ∀ y, S.dig y → S.le d y → S.le y d' → y = d ∨ y = d'

/-- There is no digit. -/
def NoDig : Prop := ∀ y, ¬S.dig y

/-- Transitions of the shape automaton, read on the instance. -/
inductive KStep' : KS A → Letter A → KS A → Prop
  | start : KStep' .k0 .start .kB
  | bitB {d : A} {β : Bool} : FirstDig S d → KStep' .kB (.bit d β) (.kD d)
  | bitT {d : A} {β : Bool} : FirstDig S d → KStep' .kT (.bit d β) (.kD d)
  | tileB {t : A} : NoDig S → S.tile t → KStep' .kB (.tile t) .kT
  | tileT {t : A} : NoDig S → S.tile t → KStep' .kT (.tile t) .kT
  | bitD {d d' : A} {β : Bool} : ConsecDig S d d' → KStep' (.kD d) (.bit d' β) (.kD d')
  | tileD {d t : A} : LastDig S d → S.tile t → KStep' (.kD d) (.tile t) .kT
  | sep : KStep' .kT .sep .kB
  | fin : KStep' .kT .fin .kF

/-- The shape automaton, read on the instance. -/
def shapeNFA' : NFA (Letter A) (KS A) where
  step s l := {s' | KStep' S s l s'}
  start := {.k0}
  accept := {.kF}

/-- The automaton of a single letter. -/
def oneNFA (c : Letter A) : NFA (Letter A) Bool where
  step s l := {s' | s = false ∧ l = c ∧ s' = true}
  start := {false}
  accept := {true}

theorem oneNFA_accepts (c : Letter A) {w : List (Letter A)} : w ∈ (oneNFA c).accepts ↔ w = [c] := by
  rw [accepts_iff_run]
  constructor
  · rintro ⟨s0, h0, sF, hF, hr⟩
    rw [Set.mem_singleton_iff.mp h0, Set.mem_singleton_iff.mp hF] at hr
    cases w with
    | nil => rw [Run.nil_iff] at hr; cases hr
    | cons l w =>
      obtain ⟨s1, ⟨-, rfl, rfl⟩, hr⟩ := Run.cons_iff.mp hr
      cases w with
      | nil => rfl
      | cons l' w =>
        obtain ⟨s2, ⟨h, -, -⟩, -⟩ := Run.cons_iff.mp hr
        cases h
  · rintro rfl
    exact ⟨false, rfl, true, rfl, Run.single ⟨rfl, rfl, rfl⟩⟩

/-! ## Agreement with the digit list -/

variable {S} {ds : List A} (hnd : ds.Nodup) (hsort : SortedBy S.le ds)
  (hdig : ∀ y, S.dig y ↔ y ∈ ds) (hlin : DescriptiveComplexity.IsLinOrd S.le)
include hnd hsort hdig hlin

theorem idx_lt_of_le {i j : ℕ} (hi : i < ds.length) (hj : j < ds.length)
    (h : S.le ds[i] ds[j]) : i ≤ j := by
  by_contra hc
  exact (hsort j i hj hi (by omega)).2 h

theorem head_iff (d : A) : ds.head? = some d ↔ FirstDig S d := by
  constructor
  · intro h
    obtain ⟨rest, rfl⟩ : ∃ rest, ds = d :: rest := by
      cases ds with
      | nil => cases h
      | cons d0 rest => simp at h; exact ⟨rest, by rw [h]⟩
    refine ⟨(hdig d).mpr (List.mem_cons_self ..), fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hdig y).mp hy)
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hlin.1 _
    · exact (hsort 0 i (by simp) hi hpos).1
  · rintro ⟨hd, hmin⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hdig d).mp hd)
    have h0 : 0 < ds.length := by omega
    have := idx_lt_of_le hnd hsort hdig hlin hi h0 (hmin _ ((hdig _).mpr (List.getElem_mem _)))
    have : i = 0 := by omega
    subst this
    cases ds with
    | nil => simp at hi
    | cons d0 rest => rfl

theorem last_iff (d : A) : ds.getLast? = some d ↔ LastDig S d := by
  constructor
  · intro h
    have hne : ds ≠ [] := by rintro rfl; cases h
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at h
    subst h
    refine ⟨(hdig _).mpr (List.getElem_mem _), fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hdig y).mp hy)
    rcases Nat.lt_or_ge i (ds.length - 1) with hlt | hge
    · exact (hsort i _ hi (by omega) hlt).1
    · have : i = ds.length - 1 := by omega
      subst this; exact hlin.1 _
  · rintro ⟨hd, hmax⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hdig d).mp hd)
    have hne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
    have := idx_lt_of_le hnd hsort hdig hlin (by omega) hi
      (hmax ds[ds.length - 1] ((hdig _).mpr (List.getElem_mem _)))
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    congr 2; omega

theorem consec_iff (d d' : A) : Consec ds d d' ↔ ConsecDig S d d' := by
  constructor
  · rintro ⟨i, h1, h2⟩
    have hi1 : i + 1 < ds.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
    rw [List.getElem?_eq_getElem (by omega)] at h1
    rw [List.getElem?_eq_getElem hi1] at h2
    cases h1; cases h2
    refine ⟨(hdig _).mpr (List.getElem_mem _), (hdig _).mpr (List.getElem_mem _), fun h => ?_,
      (hsort i (i + 1) (by omega) hi1 (by omega)).1, fun y hy h3 h4 => ?_⟩
    · have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((hdig y).mp hy)
      have e1 := idx_lt_of_le hnd hsort hdig hlin (by omega) hm h3
      have e2 := idx_lt_of_le hnd hsort hdig hlin hm hi1 h4
      rcases Nat.lt_or_ge i m with h5 | h5
      · right; congr 1; omega
      · left; congr 1; omega
  · rintro ⟨hd, hd', hne, hle, hbet⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hdig d).mp hd)
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem ((hdig d').mp hd')
    have hii := idx_lt_of_le hnd hsort hdig hlin hi hi' hle
    have hne' : i ≠ i' := fun h => hne (by subst h; rfl)
    have : i' = i + 1 := by
      by_contra hc
      have hlt : i + 1 < i' := by omega
      rcases hbet ds[i + 1] ((hdig _).mpr (List.getElem_mem _))
          (hsort i (i + 1) hi (by omega) (by omega)).1
          (hsort (i + 1) i' (by omega) hi' hlt).1 with h | h
      · have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    subst this
    exact ⟨i, by simp [hi], by simp [hi']⟩

theorem nil_iff : ds = [] ↔ NoDig S := by
  constructor
  · rintro rfl y hy; exact (List.not_mem_nil ((hdig y).mp hy))
  · intro h
    cases ds with
    | nil => rfl
    | cons d rest => exact absurd ((hdig d).mpr (List.mem_cons_self ..)) (h d)

theorem kstep_iff (s : KS A) (l : Letter A) (s' : KS A) :
    KStep' S s l s' ↔ KStep ds S.tile s l s' := by
  constructor
  · intro h
    cases h with
    | start => exact KStep.start
    | bitB hd => exact KStep.bitB ((head_iff hnd hsort hdig hlin _).mpr hd)
    | bitT hd => exact KStep.bitT ((head_iff hnd hsort hdig hlin _).mpr hd)
    | tileB hn ht => exact KStep.tileB ((nil_iff hnd hsort hdig hlin).mpr hn) ht
    | tileT hn ht => exact KStep.tileT ((nil_iff hnd hsort hdig hlin).mpr hn) ht
    | bitD hc => exact KStep.bitD ((consec_iff hnd hsort hdig hlin _ _).mpr hc)
    | tileD hl ht => exact KStep.tileD ((last_iff hnd hsort hdig hlin _).mpr hl) ht
    | sep => exact KStep.sep
    | fin => exact KStep.fin
  · intro h
    cases h with
    | start => exact KStep'.start
    | bitB hd => exact KStep'.bitB ((head_iff hnd hsort hdig hlin _).mp hd)
    | bitT hd => exact KStep'.bitT ((head_iff hnd hsort hdig hlin _).mp hd)
    | tileB hn ht => exact KStep'.tileB ((nil_iff hnd hsort hdig hlin).mp hn) ht
    | tileT hn ht => exact KStep'.tileT ((nil_iff hnd hsort hdig hlin).mp hn) ht
    | bitD hc => exact KStep'.bitD ((consec_iff hnd hsort hdig hlin _ _).mp hc)
    | tileD hl ht => exact KStep'.tileD ((last_iff hnd hsort hdig hlin _).mp hl) ht
    | sep => exact KStep'.sep
    | fin => exact KStep'.fin

theorem shapeNFA'_eq : shapeNFA' S = shapeNFA ds S.tile := by
  unfold shapeNFA' shapeNFA
  congr 1
  funext s l
  ext s'
  exact kstep_iff hnd hsort hdig hlin s l s'

end VM
