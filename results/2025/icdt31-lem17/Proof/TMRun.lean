import Proof.TM
import Mathlib

/-! # The (stuttering) run of a deterministic machine, and its rows of labels -/

namespace Proof

open DescriptiveComplexity

namespace TMP

noncomputable section

open Classical

variable {A : Type} {M : TMData A}

theorem exists_posL [Finite A] (hlin : IsLinOrd M.Le) :
    ∃ l : List A, l.Nodup ∧ (∀ p, p ∈ l ↔ M.Posn p) ∧ l.Pairwise M.Le := by
  classical
  haveI := Fintype.ofFinite A
  haveI : IsTrans A M.Le := ⟨hlin.2.1⟩
  haveI : Std.Antisymm M.Le := ⟨hlin.2.2.1⟩
  haveI : Std.Total M.Le := ⟨hlin.2.2.2⟩
  exact ⟨(Finset.univ.filter M.Posn).sort M.Le, Finset.sort_nodup _ _,
    fun p => by simp [Finset.mem_sort], Finset.pairwise_sort _ _⟩

variable (M) in
/-- The data fixed once for all: the positions sorted along the tape, and the
initial configuration. -/
structure Ctx where
  posL : List A
  nodup : posL.Nodup
  mem : ∀ p, p ∈ posL ↔ M.Posn p
  sorted : posL.Pairwise M.Le
  c0 : Config A
  init : M.IsInit c0

namespace Ctx

variable (C : Ctx M)

theorem lt_of_le_ne (hlin : IsLinOrd M.Le) {i j : ℕ} (hi : i < C.posL.length)
    (hj : j < C.posL.length) (hle : M.Le C.posL[i] C.posL[j]) (hne : C.posL[i] ≠ C.posL[j]) :
    i < j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact h
  · exact absurd rfl hne
  · have := List.pairwise_iff_getElem.mp C.sorted j i hj hi h
    exact absurd (hlin.2.2.1 _ _ hle this) hne

theorem getElem_inj {i j : ℕ} (hi : i < C.posL.length) (hj : j < C.posL.length)
    (h : C.posL[i] = C.posL[j]) : i = j :=
  (C.nodup.getElem_inj_iff).mp h

theorem exists_idx {p : A} (hp : M.Posn p) : ∃ i, ∃ h : i < C.posL.length, C.posL[i] = p :=
  List.mem_iff_getElem.mp ((C.mem p).mpr hp)

theorem posn_get (i : ℕ) (h : i < C.posL.length) : M.Posn C.posL[i] :=
  (C.mem _).mp (List.getElem_mem h)

theorem succPos_iff (hlin : IsLinOrd M.Le) (p q : A) :
    SuccPos M.Le M.Posn p q ↔
      ∃ i, ∃ h : i + 1 < C.posL.length, C.posL[i] = p ∧ C.posL[i + 1] = q := by
  constructor
  · rintro ⟨hp, hq, hle, hne, hbt⟩
    obtain ⟨i, hi, rfl⟩ := C.exists_idx hp
    obtain ⟨j, hj, rfl⟩ := C.exists_idx hq
    have hij := C.lt_of_le_ne hlin hi hj hle hne
    by_contra hcon
    have hj' : i + 1 < j := by
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact h
      · exact absurd ⟨i, by omega, rfl, by congr 1; omega⟩ hcon
    have h1 := List.pairwise_iff_getElem.mp C.sorted i (i + 1) hi (by omega) (by omega)
    have h2 := List.pairwise_iff_getElem.mp C.sorted (i + 1) j (by omega) hj hj'
    rcases hbt _ (C.posn_get (i + 1) (by omega)) h1 h2 with h | h
    · have := C.getElem_inj (by omega) hi h; omega
    · have := C.getElem_inj (by omega) hj h; omega
  · rintro ⟨i, h, rfl, rfl⟩
    refine ⟨C.posn_get _ _, C.posn_get _ _,
      List.pairwise_iff_getElem.mp C.sorted i (i + 1) (by omega) h (by omega),
      fun e => by have := C.getElem_inj (by omega) h e; omega, fun r hr h1 h2 => ?_⟩
    obtain ⟨k, hk, rfl⟩ := C.exists_idx hr
    by_cases e1 : C.posL[i] = C.posL[k]
    · exact Or.inl e1.symm
    by_cases e2 : C.posL[k] = C.posL[i + 1]
    · exact Or.inr e2
    have := C.lt_of_le_ne hlin (by omega) hk h1 e1
    have := C.lt_of_le_ne hlin hk h h2 e2
    omega

theorem minPos_iff (hlin : IsLinOrd M.Le) (p : A) :
    MinPos M.Le M.Posn p ↔ ∃ h : 0 < C.posL.length, C.posL[0] = p := by
  constructor
  · rintro ⟨hp, hmin⟩
    obtain ⟨i, hi, rfl⟩ := C.exists_idx hp
    refine ⟨by omega, ?_⟩
    by_contra hne
    have := C.lt_of_le_ne hlin hi (show 0 < C.posL.length by omega)
      (hmin _ (C.posn_get 0 (by omega))) (Ne.symm hne)
    omega
  · rintro ⟨h, rfl⟩
    refine ⟨C.posn_get 0 h, fun q hq => ?_⟩
    obtain ⟨k, hk, rfl⟩ := C.exists_idx hq
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hlin.1 _
    · exact List.pairwise_iff_getElem.mp C.sorted 0 k h hk hk0

/-! ### Labels of configurations -/

def labOf (c : Config A) (p : A) : Lab A :=
  if c.head = p then .c1 (c.tape p) c.state else .c0 (c.tape p)

/-- The `r`-th label of the row of a configuration: two separators, then the cells. -/
def rowLab (c : Config A) (r : ℕ) : Lab A :=
  if r < 2 then .sep else
    match C.posL[r - 2]? with
    | some p => labOf c p
    | none => .sep

theorem rowLab_cell (c : Config A) (i : ℕ) (h : i < C.posL.length) :
    C.rowLab c (i + 2) = labOf c C.posL[i] := by
  simp [rowLab, List.getElem?_eq_getElem h]

theorem rowLab_out (c : Config A) (i : ℕ) (h : C.posL.length ≤ i) :
    C.rowLab c (i + 2) = .sep := by
  simp [rowLab, List.getElem?_eq_none h]

theorem rowLab_small (c : Config A) (r : ℕ) (h : r < 2) : C.rowLab c r = .sep := by
  simp [rowLab, h]

end Ctx

/-! ### Steps -/

noncomputable def nxt (M : TMData A) (c : Config A) : Config A :=
  open Classical in if h : ∃ c', M.Step c c' then Classical.choose h else c

theorem mkStepR {c : Config A} {q' w h' : A} (hm : MvR M c.state (c.tape c.head) q' w)
    (hs : SuccPos M.Le M.Posn c.head h') :
    M.Step c ⟨q', h', Function.update c.tape c.head w⟩ := by
  obtain ⟨τ, ht, hsrc, hrd, hd, hw, hR⟩ := hm
  exact ⟨τ, ht, hsrc, hrd, hd, by simpa using hw,
    fun p hp => by simp [Function.update_of_ne hp], Or.inl ⟨hR, hs⟩⟩

theorem mkStepL {c : Config A} {q' w h' : A} (hm : MvL M c.state (c.tape c.head) q' w)
    (hs : SuccPos M.Le M.Posn h' c.head) :
    M.Step c ⟨q', h', Function.update c.tape c.head w⟩ := by
  obtain ⟨τ, ht, hsrc, hrd, hd, hw, hR⟩ := hm
  exact ⟨τ, ht, hsrc, hrd, hd, by simpa using hw,
    fun p hp => by simp [Function.update_of_ne hp], Or.inr ⟨hR, hs⟩⟩

end

end TMP

end Proof
