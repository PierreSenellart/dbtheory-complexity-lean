import Proof.Iff

/-!
# The full-ded written with operations computable in polynomial time

`instOf tm x m` is `theDed tm x m` (`instOf_eq`), written so that each piece is a list built by
`List.range`, `List.map` and `List.flatMap` from the input, with the bits of numbers read from
`Nat.bits` and the codes of the initial columns given by a function of finitely many bits.
-/

namespace Proof

open Problem Turing

theorem bits_getD_eq (z i : ℕ) : (if z.bits.getD i false then 1 else 0) = bit z i := by
  have h := testBit_eq_bit z i
  rw [Nat.testBit_eq_inth, ← List.getD_default_eq_getI] at h
  have : z.bits.getD i default = z.bits.getD i false := rfl
  rw [this] at h
  rw [h]
  have := bit_le_one z i
  by_cases hb : bit z i = 1 <;> simp [hb] <;> omega

/-- Bit `i` of `z` as a constant term. -/
def bitT (z i : ℕ) : Term := .const (if z.bits.getD i false then 1 else 0)

theorem bitT_eq (z i : ℕ) : bitT z i = .const (bit z i) := by
  rw [bitT, bits_getD_eq]

section Layout

variable (k : ℕ)

/-- The term `cT` written for computation. -/
def cT' (s c0 i : ℕ) : Term := if i = 0 then .const c0 else .var (S k * (i + 1) + s)

theorem cT'_eq (s c0 i : ℕ) : cT' k s c0 i = cT k s c0 i := by
  unfold cT' cT vv; rfl

/-- The atoms for bit `i`, written for computation. -/
def perBit' (B i : ℕ) : List Atom :=
  [⟨pINC, [.var (S k * (i + 1) + 0), cT' k 9 1 i, .var (S k * (i + 1) + 6), cT' k 9 1 (i + 1)]⟩,
   ⟨pINC, [.var (S k * (i + 1) + 2), cT' k 10 1 i, .var (S k * (i + 1) + 1), cT' k 10 1 (i + 1)]⟩,
   ⟨pINC, [.var (S k * (i + 1) + 1), cT' k 11 1 i, .var (S k * (i + 1) + 3), cT' k 11 1 (i + 1)]⟩,
   ⟨pBIT, [.var (S k * (i + 1) + 5)]⟩,
   ⟨pGT, [.var (S k * (i + 1) + 5), bitT B i, cT' k 12 0 i, cT' k 12 0 (i + 1)]⟩,
   ⟨pTB, [.var 0, .var (S k * (i + 1) + 6), .var (S k * (i + 1) + 7)]⟩,
   ⟨pZB, [.var 0, .var (S k * (i + 1) + 1), .var (S k * (i + 1) + 5),
     .var (S k * (i + 1) + 8)]⟩]

theorem perBit'_eq (B i : ℕ) : perBit' k B i = perBit k B i := by
  simp only [perBit', perBit, cT'_eq, bitT_eq]
  rfl

/-- The vector variable of slot `s`, written for computation. -/
def vecT' (s m : ℕ) : List Term := (List.range m).map fun i => .var (S k * (i + 1) + s)

theorem vecT'_eq (s m : ℕ) : vecT' k s m = vecT k s m := rfl

/-- A column atom, written for computation. -/
def colA' (m ts zs v : ℕ) : Atom := ⟨pCOL, vecT' k ts m ++ vecT' k zs m ++ [.var v]⟩

theorem colA'_eq (m ts zs v : ℕ) : colA' k m ts zs v = colA k m ts zs v := rfl

/-- The left-hand side, written for computation. -/
def lhsAtoms' (m B : ℕ) : List Atom :=
  [colA' k m 0 2 3, colA' k m 0 1 4, colA' k m 0 3 5, colA' k m 0 4 6] ++
  (List.finRange k).map (fun j => colA' k m 0 (13 + j.val) (7 + j.val)) ++
  [updA k, ⟨pFIN, [.var 0, .var 1, .var 4, cT' k 12 0 m, .var 2]⟩, ⟨pCO, [.var 0, cT' k 9 1 m]⟩] ++
  (List.range m).flatMap (perBit' k B)

theorem lhsAtoms'_eq (m B : ℕ) : lhsAtoms' k m B = lhsAtoms k m B := by
  simp only [lhsAtoms', lhsAtoms, colA'_eq, cT'_eq]
  congr 1
  apply List.flatMap_congr
  intro i _
  exact perBit'_eq k B i

end Layout

section Machine

variable {k : ℕ} {State : Type} [Fintype State]

/-- The finitely many bits that determine an initial column `z ≤ B`. -/
def initTag (x : List Bool) (z : ℕ) : Bool × Bool × Bool × Bool × Bool :=
  (decide (z ≠ 0 ∧ z ≤ x.length), x.getD (z - 1) false, decide (z = 0), decide (z = x.length + 1),
    decide (z = 1))

/-- The code of an initial column from its tag. -/
noncomputable def initCode (q₀ : State) (t : Bool × Bool × Bool × Bool × Bool) : ℕ :=
  code (⟨if t.1 then some t.2.1 else none, t.2.2.1, t.2.2.2.1, t.2.2.2.2, fun _ => none,
    fun _ => t.2.2.1, some q₀, .empty⟩ : ColVal k State)

/-- The atom of the initial column `z`. -/
noncomputable def initAtom (q₀ : State) (x : List Bool) (m z : ℕ) : Atom :=
  ⟨pCOL, List.replicate m (.const 0) ++ (List.range m).map (bitT z) ++
    [.const (initCode (k := k) q₀ (initTag x z))]⟩

/-- The accepting atom. -/
def accA (k : ℕ) (State : Type) [Fintype State] (m : ℕ) : Atom :=
  ⟨pCOL, List.replicate (m + m) (.const 0) ++ [.const (accCode k State)]⟩

/-- The full-ded, written for computation. -/
noncomputable def instOf (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ) : Instance :=
  ⟨(constTab tm).map GAtom.toAtom ++ (List.range (x.length + 4)).map (initAtom (k := k) tm.q₀ x m) ++
    lhsAtoms' k m (x.length + 3), [colA' k m 7 8 2, accA k State m]⟩

theorem bitsL_zero (m : ℕ) : bitsL m 0 = List.replicate m 0 := by
  rw [List.eq_replicate_iff]
  simp [bitsL, bit_zero_left]

theorem initAtom_eq (tm : MultiTapeTM k Bool State) {x : List Bool} {m z : ℕ}
    (hF : Fit tm x m) (hz : z ≤ bnd x) :
    initAtom (k := k) tm.q₀ x m z = GAtom.toAtom (trueFact tm x m 0 z) := by
  have hH := hF.bnd_lt
  unfold bnd at hz hH
  simp only [initAtom, trueFact, colFact, GAtom.toAtom, List.map_append, bitsL_zero,
    List.map_replicate, Atom.mk.injEq, true_and]
  congr 1
  · congr 1
    simp only [bitsL, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [bitT_eq]
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, Term.const.injEq, and_true]
    unfold initCode
    congr 1
    ext
    · simp only [initTag, colOf, inputAt]
      by_cases h0 : z = 0
      · simp [h0]
      · by_cases h1 : z ≤ x.length
        · simp [h0, h1, List.getElem?_eq_getElem (show z - 1 < x.length by omega),
            List.getD_eq_getElem?_getD]
        · simp [h0, h1, List.getElem?_eq_none (show x.length ≤ z - 1 by omega)]
    · simp [initTag, colOf]
    · simp [initTag, colOf]
    · simp [initTag, colOf, run_zero, MultiTapeNTM.initCfg, Cfg.init]
      omega
    · simp [colOf, run_zero, MultiTapeNTM.initCfg, Cfg.init]
    · simp only [initTag, colOf, run_zero, MultiTapeNTM.initCfg, Cfg.init]
      unfold posOf
      split_ifs <;> simp <;> omega
    · simp [colOf, run_zero, MultiTapeNTM.initCfg, Cfg.init]
    · simp [colOf, run_zero, MultiTapeNTM.initCfg, Cfg.init, OutV.ofList]

theorem instOf_eq (tm : MultiTapeTM k Bool State) {x : List Bool} {m : ℕ} (hF : Fit tm x m) :
    instOf tm x m = theDed tm x m := by
  simp only [instOf, theDed, ded, DB, initCols, List.map_append, List.map_map, lhsAtoms'_eq,
    colA'_eq, Instance.mk.injEq, List.append_assoc]
  refine ⟨?_, ?_⟩
  · congr 1
    simp only [bnd]
    congr 1
    apply List.map_congr_left
    intro z hz
    exact initAtom_eq tm hF (by simp at hz; unfold bnd; omega)
  · simp only [headAtom, List.cons.injEq, true_and, and_true]
    simp only [accA, accAtom, colFact, GAtom.toAtom, bitsL_zero, List.map_append,
      List.map_replicate, List.map_cons, List.map_nil, ← List.replicate_add]

end Machine

end Proof
