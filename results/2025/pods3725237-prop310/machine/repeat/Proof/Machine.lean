import Mathlib
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Encoding configurations of a multi-tape machine by letters

A configuration of a machine with `k` work tapes is encoded, within a window of `M` cells, by a
sequence of letters: the letter of cell `i` records the contents of cells `i - 1`, `i` and `i + 1`
(work-tape symbols and heads, the input track and the input head) and the global information
(state, symbols under the heads, output so far, and whether this is the initial configuration).
Cell `i` holds work-tape position `i - o` and input position `i`.

The local rule `newMid` computes the content of a cell after a step from the letter of the cell;
`localRule` proves it correct.
-/

open Turing

namespace Proof

/-- The input track. -/
inductive Trk | out | lend | rend | sym (b : Bool)
  deriving DecidableEq, Fintype

/-- The symbol read on the input track. -/
def Trk.val : Trk → Option Bool
  | .sym b => some b
  | _ => none

/-- The content of a cell. -/
@[ext] structure Content (k : ℕ) where
  syms : Fin k → Option Bool
  heads : Fin k → Bool
  trk : Trk
  inHead : Bool
  deriving DecidableEq, Fintype

/-- A letter. -/
@[ext] structure Letter (k : ℕ) (St : Type) where
  left : Option (Content k)
  mid : Content k
  right : Option (Content k)
  state : Option St
  reads : Fin k → Option Bool
  readIn : Option Bool
  out : Option Bool
  init : Bool
  deriving DecidableEq

/-- Letters as tuples. -/
def Letter.equiv (k : ℕ) (St : Type) : Letter k St ≃
    Option (Content k) × Content k × Option (Content k) × Option St × (Fin k → Option Bool) ×
      Option Bool × Option Bool × Bool where
  toFun l := (l.left, l.mid, l.right, l.state, l.reads, l.readIn, l.out, l.init)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (k : ℕ) (St : Type) [Fintype St] [DecidableEq St] :
    Fintype (Letter k St) :=
  Fintype.ofEquiv _ (Letter.equiv k St).symm

section Defs

variable {k : ℕ} {St : Type}

/-- Head of tape `j` in an optional neighbour. -/
def hd (c : Option (Content k)) (j : Fin k) : Bool :=
  match c with
  | none => false
  | some c => c.heads j

/-- Input head in an optional neighbour. -/
def ih (c : Option (Content k)) : Bool :=
  match c with
  | none => false
  | some c => c.inHead

/-- Input track of an optional neighbour. -/
def tk (c : Option (Content k)) : Trk :=
  match c with
  | none => .out
  | some c => c.trk

/-- The content of the cell of a letter after the action `a`. -/
def newMid (l : Letter k St) (a : Action k Bool St) : Content k where
  syms j := if l.mid.heads j then
      (match (a.workTapes j).1 with
        | none => l.mid.syms j
        | some s => s)
    else l.mid.syms j
  heads j := (hd l.left j && decide ((a.workTapes j).2 = .pos)) ||
    (l.mid.heads j && decide ((a.workTapes j).2 = .zero)) ||
    (hd l.right j && decide ((a.workTapes j).2 = .neg))
  trk := l.mid.trk
  inHead := (ih l.left && decide (a.inputTape = .pos) && decide (tk l.left ≠ .rend)) ||
    (l.mid.inHead && (decide (a.inputTape = .zero) ||
      (decide (a.inputTape = .neg) && decide (l.mid.trk = .lend)) ||
      (decide (a.inputTape = .pos) && decide (l.mid.trk = .rend)))) ||
    (ih l.right && decide (a.inputTape = .neg) && decide (tk l.right ≠ .lend))

/-- A step from the cell of the letter is impossible: a head leaves the window, or a second output
symbol is written. -/
def Err (l : Letter k St) (a : Action k Bool St) : Prop :=
  (∃ j, l.mid.heads j = true ∧ (((a.workTapes j).2 = .neg ∧ l.left = none) ∨
    ((a.workTapes j).2 = .pos ∧ l.right = none))) ∨
  (l.out.isSome ∧ a.output.isSome)

/-- The output after the action. -/
def newOut (l : Letter k St) (a : Action k Bool St) : Option Bool :=
  match a.output with
  | none => l.out
  | some b => some b

/-- Vertical consistency: `l'` is the letter of the same cell one step after `l`. -/
def VC (tm : MultiTapeTM k Bool St) (l l' : Letter k St) : Prop :=
  ∃ q, l.state = some q ∧ ¬ Err l (tm.tr q l.readIn l.reads) ∧
    l'.mid = newMid l (tm.tr q l.readIn l.reads) ∧ l'.state = (tm.tr q l.readIn l.reads).state ∧
    l'.out = newOut l (tm.tr q l.readIn l.reads)

/-- The input track of cell `i` on input `x`. -/
def trkOf (x : List Bool) (i : ℕ) : Trk :=
  if i = 0 then .lend else if i ≤ x.length then .sym (x.getD (i - 1) false)
  else if i = x.length + 1 then .rend else .out

variable {x : List Bool}

/-- The content of cell `i` of a configuration (work-tape origin at cell `o`). -/
def contentOf (o : ℕ) (C : Cfg k Bool St x) (i : ℕ) : Content k where
  syms j := C.workTapes j ((i : ℤ) - o)
  heads j := decide (C.workTapePos j = (i : ℤ) - o)
  trk := trkOf x i
  inHead := decide (C.inputPos.val = i)

/-- The letter of cell `i` of a configuration, in a window of `M` cells. -/
def letterOf (o M : ℕ) (C : Cfg k Bool St x) (fl : Bool) (i : ℕ) : Letter k St where
  left := if i = 0 then none else some (contentOf o C (i - 1))
  mid := contentOf o C i
  right := if i + 1 = M then none else some (contentOf o C (i + 1))
  state := C.state
  reads := C.workTapeSymbols
  readIn := C.inputSymbol
  out := C.output.head?
  init := fl

/-- The work heads are within the window. -/
def InWin (o M : ℕ) (C : Cfg k Bool St x) : Prop :=
  ∀ j, 0 ≤ C.workTapePos j + o ∧ C.workTapePos j + o < M

end Defs

section Lemmas

variable {k : ℕ} {St : Type} {x : List Bool}

lemma trkOf_eq_lend (i : ℕ) : trkOf x i = .lend ↔ i = 0 := by
  unfold trkOf; split_ifs <;> simp_all

lemma trkOf_eq_rend (i : ℕ) : trkOf x i = .rend ↔ i = x.length + 1 := by
  unfold trkOf; split_ifs <;> simp_all <;> omega

lemma trkOf_val_inputSymbol (C : Cfg k Bool St x) :
    (trkOf x C.inputPos.val).val = C.inputSymbol := by
  have hp := C.inputPos.isLt
  by_cases h0 : C.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0)]
    simp [trkOf, h0, Trk.val]
  by_cases h1 : C.inputPos.val = x.length + 1
  · rw [inputSymbol_eq_none_of_boundary (Or.inr h1)]
    simp [trkOf, h1, Trk.val]
  · have h2 : C.inputPos.val - 1 < x.length := by omega
    rw [inputSymbolInner (C.inputPos.val - 1) (by omega) h2]
    simp only [trkOf, h0, if_false, show C.inputPos.val ≤ x.length by omega, if_true, Trk.val]
    rw [List.getD_eq_getElem _ _ h2]

/-- `moveInputPos` as natural numbers. -/
lemma moveInputPos_val {n : ℕ} (p : Fin (n + 2)) (d : SignType) :
    (moveInputPos p d).val = match d with
      | .zero => p.val
      | .pos => min (n + 1) (p.val + 1)
      | .neg => p.val - 1 := by
  have h := val_moveInputPos_eq p d
  have hp := p.isLt
  rcases d with _ | _ | _ <;> simp [SignType.cast] at h ⊢ <;> omega

variable {o M : ℕ} (tm : MultiTapeTM k Bool St)

/-- Error in some cell of a configuration. -/
lemma exists_err_iff (C : Cfg k Bool St x) (fl : Bool) (hwin : InWin o M C) (hM : 0 < M)
    (a : Action k Bool St) :
    (∃ i < M, Err (letterOf o M C fl i) a) ↔
      (∃ j, (C.workTapePos j + o = 0 ∧ (a.workTapes j).2 = .neg) ∨
        (C.workTapePos j + o + 1 = M ∧ (a.workTapes j).2 = .pos)) ∨
      (C.output ≠ [] ∧ a.output.isSome) := by
  constructor
  · rintro ⟨i, hi, (⟨j, hj, h⟩ | ⟨h1, h2⟩)⟩
    · simp only [letterOf, contentOf, decide_eq_true_eq] at hj
      left; refine ⟨j, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [letterOf, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h2
        subst h2; exact ⟨by omega, h1⟩
      · right; simp only [letterOf, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h2
        exact ⟨by omega, h1⟩
    · right
      refine ⟨fun h => ?_, h2⟩
      simp [letterOf, h] at h1
  · rintro (⟨j, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨h1, h2⟩)
    · refine ⟨0, by have := hwin j; omega, Or.inl ⟨j, ?_, Or.inl ⟨h2, by simp [letterOf]⟩⟩⟩
      simp [letterOf, contentOf]; omega
    · refine ⟨(C.workTapePos j + o).toNat, by have := hwin j; omega, Or.inl ⟨j, ?_,
        Or.inr ⟨h2, ?_⟩⟩⟩
      · simp [letterOf, contentOf]; have := hwin j; omega
      · simp only [letterOf, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
        have := hwin j; omega
    · refine ⟨0, hM, Or.inr ⟨?_, h2⟩⟩
      · simp [letterOf]
        cases h : C.output with
        | nil => exact absurd h h1
        | cons b l => simp

omit tm in
lemma hd_left (C : Cfg k Bool St x) (fl : Bool) (i : ℕ) (j : Fin k) :
    hd (letterOf o M C fl i).left j = (decide (i ≠ 0) && decide (C.workTapePos j = (i : ℤ) - 1 - o)) := by
  by_cases hi : i = 0
  · simp [letterOf, hd, hi]
  · simp only [letterOf, hi, if_false, hd, contentOf]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi)]
    simp [hi]

omit tm in
lemma hd_right (C : Cfg k Bool St x) (fl : Bool) (i : ℕ) (j : Fin k) :
    hd (letterOf o M C fl i).right j =
      (decide (i + 1 ≠ M) && decide (C.workTapePos j = (i : ℤ) + 1 - o)) := by
  by_cases hi : i + 1 = M
  · simp [letterOf, hd, hi]
  · simp only [letterOf, hi, if_false, hd, contentOf]
    push_cast
    simp [hi]

omit tm in
lemma ih_left (C : Cfg k Bool St x) (fl : Bool) (i : ℕ) :
    ih (letterOf o M C fl i).left = (decide (i ≠ 0) && decide (C.inputPos.val + 1 = i)) := by
  by_cases hi : i = 0
  · simp [letterOf, ih, hi]
  · simp only [letterOf, hi, if_false, ih, contentOf]
    simp [hi]; omega

omit tm in
lemma ih_right (C : Cfg k Bool St x) (fl : Bool) (i : ℕ) :
    ih (letterOf o M C fl i).right = (decide (i + 1 ≠ M) && decide (C.inputPos.val = i + 1)) := by
  by_cases hi : i + 1 = M
  · simp [letterOf, ih, hi]
  · simp only [letterOf, hi, if_false, ih, contentOf]
    simp [hi]

omit tm in
lemma tk_left (C : Cfg k Bool St x) (fl : Bool) (i : ℕ) (hi : i ≠ 0) :
    tk (letterOf o M C fl i).left = trkOf x (i - 1) := by
  simp [letterOf, tk, hi, contentOf]

omit tm in
lemma tk_right (C : Cfg k Bool St x) (fl : Bool) (i : ℕ) (hi : i + 1 ≠ M) :
    tk (letterOf o M C fl i).right = trkOf x (i + 1) := by
  simp [letterOf, tk, hi, contentOf]

/-- **Correctness of the local rule.** -/
theorem newMid_letterOf (C : Cfg k Bool St x) (fl : Bool) {q : St} (hq : C.state = some q)
    (hwin : InWin o M C) (hn : x.length + 2 < M) {i : ℕ} (hi : i < M) :
    newMid (letterOf o M C fl i) (tm.tr q C.inputSymbol C.workTapeSymbols) =
      contentOf o (tm.step C) i := by
  set a := tm.tr q C.inputSymbol C.workTapeSymbols with ha
  ext j
  · -- symbols
    simp only [newMid, letterOf, contentOf, decide_eq_true_eq]
    rw [MultiTapeTM.step_workTapes_of_state hq]
    rw [← ha]
    rcases hw : (a.workTapes j).1 with _ | s
    · simp
    · by_cases hp : C.workTapePos j = (i : ℤ) - o
      · simp [hp]
      · simp only [hp, if_false]
        rw [Function.update_of_ne (Ne.symm hp)]
  · -- heads
    have e1 : (newMid (letterOf o M C fl i) a).heads j =
        ((hd (letterOf o M C fl i).left j && decide ((a.workTapes j).2 = .pos)) ||
        (decide (C.workTapePos j = (i : ℤ) - o) && decide ((a.workTapes j).2 = .zero)) ||
        (hd (letterOf o M C fl i).right j && decide ((a.workTapes j).2 = .neg))) := rfl
    have e2 : (contentOf o (tm.step C) i).heads j =
        decide (C.workTapePos j + ((a.workTapes j).2 : ℤ) = (i : ℤ) - o) := by
      simp only [contentOf]
      rw [MultiTapeTM.step_workTapePos_of_state hq, ← ha]
    rw [e1, e2, hd_left, hd_right]
    have hw := hwin j
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
    rcases hmv : (a.workTapes j).2 with _ | _ | _ <;>
      simp [SignType.cast] <;> omega
  · -- input track
    rfl
  · -- input head
    have e1 : (newMid (letterOf o M C fl i) a).inHead =
        ((ih (letterOf o M C fl i).left && decide (a.inputTape = .pos) &&
          decide (tk (letterOf o M C fl i).left ≠ .rend)) ||
        (decide (C.inputPos.val = i) && (decide (a.inputTape = .zero) ||
          (decide (a.inputTape = .neg) && decide (trkOf x i = .lend)) ||
          (decide (a.inputTape = .pos) && decide (trkOf x i = .rend)))) ||
        (ih (letterOf o M C fl i).right && decide (a.inputTape = .neg) &&
          decide (tk (letterOf o M C fl i).right ≠ .lend))) := rfl
    have e2 : (contentOf o (tm.step C) i).inHead =
        decide ((moveInputPos C.inputPos a.inputTape).val = i) := by
      simp only [contentOf]
      rw [MultiTapeTM.step_inputPos_of_state hq, ← ha]
    rw [e1, e2, ih_left, ih_right, moveInputPos_val]
    have hp := C.inputPos.isLt
    have hl : ∀ i', trkOf x i' = .lend ↔ i' = 0 := trkOf_eq_lend
    have hr : ∀ i', trkOf x i' = .rend ↔ i' = x.length + 1 := trkOf_eq_rend
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
    generalize C.inputPos.val = p at hp ⊢
    by_cases hi0 : i = 0
    · subst hi0
      have hM1 : (0 : ℕ) + 1 ≠ M := by omega
      rw [tk_right C fl 0 hM1]
      rcases hd' : a.inputTape with _ | _ | _ <;> simp [hl, hr] <;> omega
    · rw [tk_left C fl i hi0]
      by_cases hiM : i + 1 = M
      · have hn' : i ≠ x.length + 1 := by omega
        rcases hd' : a.inputTape with _ | _ | _ <;> simp [hl, hr, hi0, hiM] <;> omega
      · rw [tk_right C fl i hiM]
        rcases hd' : a.inputTape with _ | _ | _ <;> simp [hl, hr, hi0, hiM] <;> omega

omit tm in
lemma inWin_step_iff (C : Cfg k Bool St x) (hwin : InWin o M C) (a : Action k Bool St) :
    InWin o M (a.apply C) ↔ ¬ ∃ j, (C.workTapePos j + o = 0 ∧ (a.workTapes j).2 = .neg) ∨
        (C.workTapePos j + o + 1 = M ∧ (a.workTapes j).2 = .pos) := by
  simp only [InWin, Action.apply_workTapePos, not_exists, not_or, not_and]
  constructor
  · intro h j
    have h3 := h j; have h4 := hwin j
    constructor
    · intro h1 h2; rw [h2] at h3; simp [SignType.cast] at h3; omega
    · intro h1 h2; rw [h2] at h3; simp [SignType.cast] at h3; omega
  · intro h j
    have h1 := h j; have h2 := hwin j
    rcases hmv : (a.workTapes j).2 with _ | _ | _ <;> simp [hmv, SignType.cast] at h1 ⊢ <;> omega

/-- The output after a step. -/
lemma step_output (C : Cfg k Bool St x) {q : St} (hq : C.state = some q) :
    (tm.step C).output = C.output ++ (tm.tr q C.inputSymbol C.workTapeSymbols).output.toList := by
  rw [MultiTapeTM.step_of_state hq]; rfl

lemma step_state (C : Cfg k Bool St x) {q : St} (hq : C.state = some q) :
    (tm.step C).state = (tm.tr q C.inputSymbol C.workTapeSymbols).state := by
  rw [MultiTapeTM.step_of_state hq]; rfl

/-- Vertical consistency of the letters of a real step. -/
theorem vc_letterOf (C : Cfg k Bool St x) (fl fl' : Bool) {q : St} (hq : C.state = some q)
    (hwin : InWin o M C) (hwin' : InWin o M (tm.step C)) (hn : x.length + 2 < M)
    (hout : C.output = [] ∨ (tm.tr q C.inputSymbol C.workTapeSymbols).output = none)
    {i : ℕ} (hi : i < M) :
    VC tm (letterOf o M C fl i) (letterOf o M (tm.step C) fl' i) := by
  refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
  · intro herr
    have h := (exists_err_iff C fl hwin (by omega) _).mp ⟨i, hi, herr⟩
    rw [MultiTapeTM.step_of_state hq, inWin_step_iff C hwin] at hwin'
    rcases h with h | ⟨h1, h2⟩
    · exact hwin' h
    · rcases hout with h3 | h3
      · exact h1 h3
      · simp [letterOf, h3] at h2
  · exact (newMid_letterOf tm C fl hq hwin hn hi).symm
  · simp only [letterOf]; exact step_state tm C hq
  · simp only [letterOf, newOut]
    rw [step_output tm C hq]
    rcases hout with h | h
    · rw [h]; cases (tm.tr q C.inputSymbol C.workTapeSymbols).output <;> simp
    · rw [h]; simp

/-- Soundness of vertical consistency. -/
theorem of_vc (C : Cfg k Bool St x) (fl : Bool) (hwin : InWin o M C) (hn : x.length + 2 < M)
    (l' : ℕ → Letter k St) (hvc : ∀ i < M, VC tm (letterOf o M C fl i) (l' i)) :
    ∃ q, C.state = some q ∧ InWin o M (tm.step C) ∧
      (C.output = [] ∨ (tm.tr q C.inputSymbol C.workTapeSymbols).output = none) ∧
      ∀ i < M, (l' i).mid = contentOf o (tm.step C) i ∧ (l' i).state = (tm.step C).state ∧
        (l' i).out = (tm.step C).output.head? := by
  obtain ⟨q, hq, -⟩ := hvc 0 (by omega)
  simp only [letterOf] at hq
  have hnoerr : ∀ i < M, ¬ Err (letterOf o M C fl i) (tm.tr q C.inputSymbol C.workTapeSymbols) := by
    intro i hi
    obtain ⟨q', hq', h, -⟩ := hvc i hi
    simp only [letterOf] at hq' h
    rw [hq] at hq'; cases hq'; exact h
  have hex := (exists_err_iff C fl hwin (by omega) (tm.tr q C.inputSymbol C.workTapeSymbols)).not.mp
    (fun ⟨i, hi, h⟩ => hnoerr i hi h)
  simp only [not_or] at hex
  have hwin' : InWin o M (tm.step C) := by
    rw [MultiTapeTM.step_of_state hq, inWin_step_iff C hwin]; exact hex.1
  have hout : C.output = [] ∨ (tm.tr q C.inputSymbol C.workTapeSymbols).output = none := by
    by_cases h : C.output = []
    · exact Or.inl h
    · right; have := hex.2; simp only [not_and] at this
      simpa using this h
  refine ⟨q, hq, hwin', hout, fun i hi => ?_⟩
  obtain ⟨q', hq', -, hmid, hst, hout'⟩ := hvc i hi
  simp only [letterOf] at hq' hmid hst hout'
  rw [hq] at hq'; cases hq'
  have hvc' := vc_letterOf tm C fl false hq hwin hwin' hn hout hi
  obtain ⟨q'', hq'', -, hmid', hst', hout''⟩ := hvc'
  simp only [letterOf] at hq'' hmid' hst' hout''
  rw [hq] at hq''; cases hq''
  exact ⟨hmid.trans hmid'.symm, hst.trans hst'.symm, hout'.trans hout''.symm⟩

end Lemmas

/-! ## Sanity and horizontal consistency -/

section Horizontal

variable {k : ℕ} {St : Type}

/-- The global information of a letter. -/
def glob (l : Letter k St) : Option St × (Fin k → Option Bool) × Option Bool × Option Bool :=
  (l.state, l.reads, l.readIn, l.out)

/-- Local sanity of a letter. -/
def Sane (q0 : St) (l : Letter k St) : Prop :=
  (∀ j, l.mid.heads j = true → l.mid.syms j = l.reads j) ∧
  (l.mid.inHead = true → l.readIn = l.mid.trk.val) ∧
  ((l.mid.trk = .rend ∨ l.mid.trk = .out) → ∀ c, l.right = some c → c.trk = .out) ∧
  (l.mid.trk = .out → l.mid.inHead = false) ∧
  (l.init = true → l.state = some q0 ∧ l.out = none ∧ ∀ j, l.mid.syms j = none)

/-- Horizontal consistency of consecutive letters; `z` says that the second one starts a new
configuration. -/
def HC (z : Bool) (l l' : Letter k St) : Prop :=
  if z then l.right = none ∧ l'.left = none ∧ l'.init = false
  else l.right = some l'.mid ∧ l'.left = some l.mid ∧ glob l = glob l' ∧ l.init = l'.init

variable {x : List Bool} {o M : ℕ}

lemma hc_letterOf (C : Cfg k Bool St x) (fl : Bool) {i : ℕ} (hi : i + 1 < M) :
    HC false (letterOf o M C fl i) (letterOf o M C fl (i + 1)) := by
  simp [HC, letterOf, show i + 1 ≠ M by omega, glob]

lemma hc_letterOf_last (C C' : Cfg k Bool St x) (fl : Bool) (hM : 0 < M) :
    HC true (letterOf o M C fl (M - 1)) (letterOf o M C' false 0) := by
  simp [HC, letterOf, show M - 1 + 1 = M by omega]

lemma sane_letterOf (q0 : St) (C : Cfg k Bool St x) (fl : Bool) (i : ℕ)
    (hinit : fl = true → C.state = some q0 ∧ C.output = [] ∧ ∀ j z, C.workTapes j z = none) :
    Sane q0 (letterOf o M C fl i) := by
  have hp := C.inputPos.isLt
  refine ⟨fun j hj => ?_, fun h => ?_, fun h c hc => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [letterOf, contentOf, decide_eq_true_eq] at hj ⊢
    simp [Cfg.workTapeSymbols, hj]
  · simp only [letterOf, contentOf, decide_eq_true_eq] at h ⊢
    rw [← h, trkOf_val_inputSymbol]
  · simp only [letterOf, contentOf] at h hc
    split_ifs at hc with h1
    cases hc
    simp only
    unfold trkOf at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> omega
  · simp only [letterOf, contentOf] at h ⊢
    unfold trkOf at h
    split_ifs at h <;> simp_all <;> omega
  · obtain ⟨h1, h2, h3⟩ := hinit h
    refine ⟨h1, by simp [letterOf, h2], fun j => ?_⟩
    simp [letterOf, contentOf, h3]

/-- Letters with the right middle contents, consistent and sane, are the letters of the
configuration. -/
theorem eq_letterOf (q0 : St) (C : Cfg k Bool St x) (fl : Bool) (hwin : InWin o M C)
    (hn : x.length + 2 < M) (l : ℕ → Letter k St) (hsane : ∀ i < M, Sane q0 (l i))
    (hhc : ∀ i, i + 1 < M → HC false (l i) (l (i + 1)))
    (hl0 : (l 0).left = none) (hlM : (l (M - 1)).right = none)
    (hmid : ∀ i < M, (l i).mid = contentOf o C i) (hst : (l 0).state = C.state)
    (hout : (l 0).out = C.output.head?) (hfl : (l 0).init = fl) :
    ∀ i < M, l i = letterOf o M C fl i := by
  -- global information is constant
  have hglob : ∀ i < M, glob (l i) = glob (l 0) ∧ (l i).init = (l 0).init := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      have h := hhc i hi
      simp only [HC, if_false] at h
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨h.2.2.1.symm.trans h1, h.2.2.2.symm.trans h2⟩
  have hreads : ∀ i < M, (l i).reads = C.workTapeSymbols := by
    intro i hi
    funext j
    have hw := hwin j
    set i0 := (C.workTapePos j + o).toNat
    have hi0 : i0 < M := by omega
    have hh : (l i0).mid.heads j = true := by
      rw [hmid i0 hi0]; simp only [contentOf, decide_eq_true_eq]; omega
    have := (hsane i0 hi0).1 j hh
    rw [hmid i0 hi0] at this
    simp only [contentOf] at this
    have e1 : ((i0 : ℕ) : ℤ) - o = C.workTapePos j := by omega
    rw [e1] at this
    have g1 := congrArg (fun g => g.2.1) (hglob i hi).1
    have g2 := congrArg (fun g => g.2.1) (hglob i0 hi0).1
    simp only [glob] at g1 g2
    rw [g1, ← g2, ← this]
    rfl
  have hreadIn : ∀ i < M, (l i).readIn = C.inputSymbol := by
    intro i hi
    have hp := C.inputPos.isLt
    set i1 := C.inputPos.val
    have hi1 : i1 < M := by omega
    have hh : (l i1).mid.inHead = true := by rw [hmid i1 hi1]; simp [contentOf, i1]
    have := (hsane i1 hi1).2.1 hh
    rw [hmid i1 hi1] at this
    simp only [contentOf] at this
    rw [trkOf_val_inputSymbol] at this
    have g1 := congrArg (fun g => g.2.2.1) (hglob i hi).1
    have g2 := congrArg (fun g => g.2.2.1) (hglob i1 hi1).1
    simp only [glob] at g1 g2
    rw [g1, ← g2, this]
  intro i hi
  have hg := hglob i hi
  simp only [glob, Prod.mk.injEq] at hg
  ext1
  · -- left
    simp only [letterOf]
    split_ifs with h0
    · subst h0; exact hl0
    · have h := hhc (i - 1) (by omega)
      simp only [HC, if_false, show i - 1 + 1 = i by omega] at h
      rw [h.2.1, hmid (i - 1) (by omega)]
  · simp only [letterOf]; exact hmid i hi
  · simp only [letterOf]
    split_ifs with h0
    · rw [show i = M - 1 by omega]; exact hlM
    · have h := hhc i (by omega)
      simp only [HC, if_false] at h
      rw [h.1, hmid (i + 1) (by omega)]
  · simp only [letterOf]; rw [hg.1.1, hst]
  · simp only [letterOf]; exact hreads i hi
  · simp only [letterOf]; exact hreadIn i hi
  · simp only [letterOf]; rw [hg.1.2.2.2, hout]
  · simp only [letterOf]; rw [hg.2, hfl]

end Horizontal

end Proof
