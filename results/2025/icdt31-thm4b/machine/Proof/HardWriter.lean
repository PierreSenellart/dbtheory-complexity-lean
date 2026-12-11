import Proof.HardSem
import Spec
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output

/-!
# The reduction from `STCON` is computed in logarithmic space

A counter program writes the encoding of `hardInst I` from the encoding of `I`.
-/

namespace Proof

open Problem Cslib.Complexity Turing.MultiTapeTM

/-! ### The encoding of the instance, explicitly -/

/-- Doubling: every bit `b` becomes `true, b`. -/
def dbl (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

@[simp] theorem dbl_nil : dbl [] = [] := rfl

theorem dbl_append (l l' : List Bool) : dbl (l ++ l') = dbl l ++ dbl l' := by
  simp [dbl]

theorem dbl_cons (b : Bool) (l : List Bool) : dbl (b :: l) = true :: b :: dbl l := by
  simp [dbl]

theorem dbl_replicate (k : ℕ) : dbl (List.replicate k true) = List.replicate (2 * k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, dbl_cons, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp [List.replicate_succ]

theorem frame_eq (w : List Bool) : frame w = dbl w ++ [false] := rfl

/-- The constant parts. -/
def c0 : List Bool := [true, true, false, true, true, false]
def cE : List Bool := [false, true, false, true, true, false]
def K1 : List Bool := dbl (dbl (dbl [false])) ++ dbl (dbl [false]) ++ dbl [false]
def L0 : List Bool := [true, false, false] ++ dbl (dbl (dbl c0))
def LE : List Bool := dbl (dbl (dbl cE))
def LF : List Bool := dbl (dbl (dbl [false]))

/-- The bits written for the arc slice `(a, b)`. -/
def arcBits (I : STCONInstance) (a b : ℕ) : List Bool :=
  if arcN I a b then LE ++ List.replicate (16 * a) true ++ LF ++ List.replicate (16 * b) true ++ K1
  else [true, false]

/-- The bits written. -/
def outBits (I : STCONInstance) : List Bool :=
  L0 ++ List.replicate (16 * I.t) true ++ K1 ++
    ((List.range I.n).flatMap fun a => (List.range I.n).flatMap fun b => arcBits I a b) ++
    [false] ++ List.replicate (4 * I.s) true ++ [true, false, false, false]

theorem sliceCodes_singleton (g : GroundAtom) : Spec.sliceCodes {g} = [Spec.encAtom g] := by
  simp [Spec.sliceCodes]

theorem encSlice_singleton (g : GroundAtom) : Spec.encSlice {g} = frame (Spec.encAtom g) := by
  show encList encBits (Spec.sliceCodes {g}) = _
  rw [sliceCodes_singleton, encList_cons, encList_nil]; simp

theorem encSlice_empty : Spec.encSlice ∅ = [] := by
  simp [Spec.encSlice, Spec.sliceCodes, encList_nil]

theorem bits_two : (2 : ℕ).bits = [false, true] := by decide

theorem bits_one : (1 : ℕ).bits = [true] := by decide

theorem encAtom_t (t : ℕ) : Spec.encAtom (tAtom t) =
    c0 ++ dbl (List.replicate t true) ++ [false] := by
  simp [Spec.encAtom, Spec.atomFields, encPair_apply, encList_cons, encList_nil, encNat_apply,
    tAtom, Trel, obj_bits, bits_one, frame_eq, c0, dbl]

theorem encAtom_e (a b : ℕ) : Spec.encAtom (eAtom a b) =
    cE ++ dbl (List.replicate a true) ++ [false] ++ dbl (List.replicate b true) ++ [false] := by
  simp [Spec.encAtom, Spec.atomFields, encPair_apply, encList_cons, encList_nil, encNat_apply,
    eAtom, Erel, obj_bits, bits_two, frame_eq, cE, dbl]

theorem dbl_flatMap {α : Type} (l : List α) (f : α → List Bool) :
    dbl (l.flatMap f) = l.flatMap fun x => dbl (f x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, dbl_append, ih]

theorem slice0_bits (t : ℕ) : dbl (frame (Spec.encSlice {tAtom t})) =
    dbl (dbl (dbl c0)) ++ List.replicate (16 * t) true ++ K1 := by
  rw [encSlice_singleton, encAtom_t]
  simp only [frame_eq, dbl_append, dbl_replicate, K1, List.append_assoc]
  ring_nf

theorem arcSlice_bits (I : STCONInstance) (a b : ℕ) :
    dbl (frame (Spec.encSlice (if arcN I a b then {eAtom a b} else ∅))) = arcBits I a b := by
  unfold arcBits
  split_ifs
  · rw [encSlice_singleton, encAtom_e]
    simp only [frame_eq, dbl_append, dbl_replicate, K1, LE, LF, List.append_assoc]
    ring_nf
  · rw [encSlice_empty]; rfl

theorem enc_hardInst (I : STCONInstance) : Spec.enc (hardInst I) = outBits I := by
  simp only [Spec.enc, Function.Embedding.coeFn_mk, encPair_apply, Spec.instFields, hardInst,
    encList_cons, encList_nil, encIntBin_apply, encNat_apply, obj_bits]
  have hA : (encList Spec.encSlice) (arcSlices I) =
      (arcSlices I).flatMap fun S => frame (Spec.encSlice S) := rfl
  have hrows : dbl ((arcSlices I).flatMap fun S => frame (Spec.encSlice S)) =
      (List.range I.n).flatMap fun a => (List.range I.n).flatMap fun b => arcBits I a b := by
    rw [dbl_flatMap, arcSlices, List.flatMap_assoc]
    refine List.flatMap_congr fun a _ => ?_
    rw [List.flatMap_map]
    exact List.flatMap_congr fun b _ => arcSlice_bits I a b
  rw [hA, frame_eq (frame _ ++ _), dbl_append, slice0_bits, hrows]
  simp only [outBits, L0, frame_eq, dbl_append, dbl_replicate, List.append_assoc]
  simp [dbl, List.replicate_succ]
  ring

/-! ### Code blocks -/

section Blocks

open Turing Turing.CounterProgram Turing.CounterProgram.Instr Turing.CounterProgram.Expr

/-- Emit the bits of `l`, then continue at `exit`. -/
def emitsCode (b : ℕ) : List Bool → ℕ → List Instr
  | [], _ => []
  | [x], exit => [emit x exit]
  | x :: y :: l, exit => emit x (b + 1) :: emitsCode (b + 1) (y :: l) exit

theorem length_emitsCode (b : ℕ) (l : List Bool) (exit : ℕ) :
    (emitsCode b l exit).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => simp [emitsCode, ih]

variable {P : CounterProgram} {w : List Bool} {B : ℕ}

theorem reachesOut_emitsCode {b : ℕ} {l : List Bool} {exit : ℕ} (hl : l ≠ [])
    (hP : P.CodeAt b (emitsCode b l exit)) {regs : List ℕ} (hB : ∀ r ∈ regs, r ≤ B) :
    P.ReachesOut w (P.Active B) (b, regs) (exit, regs) l := by
  induction l generalizing b with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [emitsCode, codeAt_cons] at hP
      exact ReachesOut.emit hP.1 hB (ReachesOut.refl _)
    | cons y l =>
      simp only [emitsCode, codeAt_cons] at hP
      exact ReachesOut.emit hP.1 hB (ih (by simp) hP.2)

/-- Emit `k` ones for each unit of register `r`, counting down in register `c`. -/
def runCode (b r c k exit : ℕ) : List Instr :=
  [assign c (reg r) (b + 1), lt (const 0) (reg c) (b + 2) exit] ++
    emitsCode (b + 2) (List.replicate k true) (b + 2 + k) ++
    [assign c (sub (reg c) (const 1)) (b + 1)]

theorem length_runCode (b r c k exit : ℕ) : (runCode b r c k exit).length = k + 3 := by
  simp [runCode, length_emitsCode]

theorem reachesOut_runCode {b r c k exit : ℕ} (hk : 0 < k) (hP : P.CodeAt b (runCode b r c k exit))
    {regs : List ℕ} (hc : c < regs.length) (hB : ∀ x ∈ regs, x ≤ B) :
    P.ReachesOut w (P.Active B) (b, regs) (exit, regs.set c 0)
      (List.replicate (k * regs.getD r 0) true) := by
  simp only [runCode, codeAt_append, codeAt_cons, List.length_append, List.length_cons,
    List.length_nil, length_emitsCode, List.length_replicate] at hP
  obtain ⟨⟨⟨h0, h1, -⟩, h2⟩, h3, -⟩ := hP
  rw [show b + (0 + 1 + 1) = b + 2 by omega] at h2
  rw [show b + (0 + 1 + 1 + k) = b + 2 + k by omega] at h3
  have hrB : regs.getD r 0 ≤ B := by
    rcases lt_or_ge r regs.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact hB _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; exact Nat.zero_le _
  have loop : ∀ m (regs' : List ℕ), regs'.getD c 0 = m → c < regs'.length →
      (∀ x ∈ regs', x ≤ B) →
      P.ReachesOut w (P.Active B) (b + 1, regs') (exit, regs'.set c 0)
        (List.replicate (k * m) true) := by
    intro m
    induction m with
    | zero =>
      intro regs' hm hlen hB'
      refine ReachesOut.lt h1 hB' ?_
      simp only [eval_const, eval_reg, hm, lt_irrefl, ↓reduceIte, Nat.mul_zero,
        List.replicate_zero]
      have hself : regs'.set c (regs'.getD c 0) = regs' := by
        rw [List.getD_eq_getElem _ _ hlen]; exact List.set_getElem_self hlen
      rw [← hm, hself]
      exact ReachesOut.refl _
    | succ m ih =>
      intro regs' hm hlen hB'
      refine ReachesOut.lt h1 hB' ?_
      simp only [eval_const, eval_reg, hm, Nat.zero_lt_succ, ↓reduceIte]
      have hmB : m + 1 ≤ B := by
        rw [← hm, List.getD_eq_getElem _ _ hlen]; exact hB' _ (List.getElem_mem hlen)
      have hrest := ih (regs'.set c m) (by simp [hlen]) (by simpa using hlen)
        (List.forall_mem_set_of_forall_mem hB' (by omega))
      rw [List.set_set] at hrest
      rw [show k * (m + 1) = k + k * m by ring, List.replicate_add]
      refine (reachesOut_emitsCode (by simp; omega) h2 hB').trans
        (ReachesOut.assign h3 hB' ?_)
      simp only [eval_sub, eval_reg, eval_const, hm, Nat.add_sub_cancel]
      exact hrest
  refine ReachesOut.assign h0 hB ?_
  simp only [eval_reg]
  have := loop (regs.getD r 0) (regs.set c (regs.getD r 0)) (List.getD_set_self hc)
    (by simpa using hc) (List.forall_mem_set_of_forall_mem hB hrB)
  rwa [List.set_set] at this

end Blocks

/-! ### The writer -/

section Writer

open Turing Turing.CounterProgram Turing.CounterProgram.Instr Turing.CounterProgram.Expr
open Cslib.Complexity.STCONInstance

/-- The writer of the encoding of `hardInst I`. Registers: `n`, `s`, `t`, row, column,
scratch. -/
def hWriter : CounterProgram where
  code := List.flatten [
    headerCode 0,
    emitsCode 6 L0 57,
    runCode 57 2 5 16 76,
    emitsCode 76 K1 90,
    forCode 90 3 (reg 0) 93 207,
    forCode 93 4 (reg 0) 96 92,
    [read (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3))
      (add (mul (reg 3) (reg 0)) (reg 4))) 97 205 205],
    emitsCode 97 LE 145,
    runCode 145 3 5 16 164,
    emitsCode 164 LF 172,
    runCode 172 4 5 16 191,
    emitsCode 191 K1 95,
    emitsCode 205 [true, false] 95,
    emitsCode 207 [false] 208,
    runCode 208 1 5 4 215,
    emitsCode 215 [true, false, false, false] 219,
    [halt []]]
  registers := 6

theorem hW_code (b : ℕ) (l : List Instr) (h : l <+: hWriter.code.drop b) : hWriter.CodeAt b l :=
  codeAt_of_prefix h

variable (I : STCONInstance) {B : ℕ}

private theorem bnd6 {a₀ a₁ a₂ a₃ a₄ a₅ : ℕ} (h₀ : a₀ ≤ B) (h₁ : a₁ ≤ B) (h₂ : a₂ ≤ B)
    (h₃ : a₃ ≤ B) (h₄ : a₄ ≤ B) (h₅ : a₅ ≤ B) : ∀ x ∈ [a₀, a₁, a₂, a₃, a₄, a₅], x ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem hW_entry (hB : I.n ≤ B) {u v : ℕ} (hu : u < I.n) (hv : v < I.n) :
    hWriter.ReachesOut I.encode (hWriter.Active B)
      (96, [I.n, I.s, I.t, u, v, 0]) (95, [I.n, I.s, I.t, u, v, 0]) (arcBits I u v) := by
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hb : ∀ z ∈ [I.n, (I.s : ℕ), (I.t : ℕ), u, v, 0], z ≤ B :=
    bnd6 hB (by omega) (by omega) (hu.le.trans hB) (hv.le.trans hB) (Nat.zero_le _)
  refine ReachesOut.read (show hWriter.instr 96 = _ from rfl) hb ?_
  simp only [eval_add, eval_mul, eval_reg, eval_const, List.getD_cons_zero,
    List.getD_cons_succ, I.getElem?_encode_matrix hu hv]
  have harc : arcN I u v = I.adj ⟨u, hu⟩ ⟨v, hv⟩ := by simp [arcN, hu, hv]
  unfold arcBits
  rw [← harc]
  cases arcN I u v
  · simp only [readLabel]
    exact reachesOut_emitsCode (by simp) (hW_code 205 _ ⟨_, rfl⟩) hb
  · simp only [readLabel, ↓reduceIte]
    have h1 := reachesOut_emitsCode (w := I.encode) (l := LE) (exit := 145) (by decide)
      (hW_code 97 _ ⟨_, rfl⟩) hb
    have h2 := reachesOut_runCode (w := I.encode) (b := 145) (r := 3) (c := 5) (k := 16)
      (exit := 164) (by omega) (hW_code 145 _ ⟨_, rfl⟩) (regs := [I.n, I.s, I.t, u, v, 0])
      (by simp) hb
    have h3 := reachesOut_emitsCode (w := I.encode) (l := LF) (exit := 172) (by decide)
      (hW_code 164 _ ⟨_, rfl⟩) hb
    have h4 := reachesOut_runCode (w := I.encode) (b := 172) (r := 4) (c := 5) (k := 16)
      (exit := 191) (by omega) (hW_code 172 _ ⟨_, rfl⟩) (regs := [I.n, I.s, I.t, u, v, 0])
      (by simp) hb
    have h5 := reachesOut_emitsCode (w := I.encode) (l := K1) (exit := 95) (by decide)
      (hW_code 191 _ ⟨_, rfl⟩) hb
    simp only [List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ,
      List.getD_cons_zero] at h2 h4
    exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).of_eq (by simp [List.append_assoc])

theorem hW_rows (hB : I.n ≤ B) :
    ∃ x ≤ I.n, hWriter.ReachesOut I.encode (hWriter.Active B)
      (90, [I.n, I.s, I.t, 0, 0, 0]) (207, [I.n, I.s, I.t, I.n, x, 0])
      ((List.range I.n).flatMap fun a => (List.range I.n).flatMap fun b => arcBits I a b) := by
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hreg : ∀ {u v y : ℕ}, u ≤ I.n → v ≤ I.n → y ≤ I.n →
      ∀ z ∈ [I.n, (I.s : ℕ), (I.t : ℕ), u, v, y], z ≤ B := fun hu hv hy =>
    bnd6 hB (by omega) (by omega) (hu.trans hB) (hv.trans hB) (hy.trans hB)
  have hcode₁ : hWriter.CodeAt 90 (forCode 90 3 (reg 0) 93 207) := hW_code 90 _ ⟨_, rfl⟩
  have hcode₂ : hWriter.CodeAt 93 (forCode 93 4 (reg 0) 96 92) := hW_code 93 _ ⟨_, rfl⟩
  obtain ⟨regs, hreach, x, rfl, -, hx⟩ := reachesOut_forCode (w := I.encode) (N := I.n)
    (o := fun u => (List.range I.n).flatMap fun v => arcBits I u v) hcode₁
    (fun u regs => ∃ x, regs = [I.n, I.s, I.t, u, x, 0] ∧ u ≤ I.n ∧ x ≤ I.n) hB
    (by
      rintro u regs ⟨x, rfl, hu, hx⟩
      exact ⟨rfl, rfl, by simp, hreg hu hx (Nat.zero_le _)⟩)
    (by
      rintro u hu regs ⟨x, rfl, -, hx⟩
      obtain ⟨regs', hreach, rfl, -⟩ := reachesOut_forCode (w := I.encode) (N := I.n)
        (o := fun v => arcBits I u v) hcode₂
        (fun v regs => regs = [I.n, I.s, I.t, u, v, 0] ∧ v ≤ I.n) hB
        (by
          rintro v regs ⟨rfl, hv⟩
          exact ⟨rfl, rfl, by simp, hreg hu.le hv (Nat.zero_le _)⟩)
        (by
          rintro v hv regs ⟨rfl, -⟩
          exact ⟨_, hW_entry I hB hu hv, rfl, hreg hu.le hv.le (Nat.zero_le _), by simp,
            by omega⟩)
        [I.n, I.s, I.t, u, x, 0]
        (hreg hu.le hx (Nat.zero_le _)) ⟨by simp, by omega⟩
      exact ⟨_, hreach, rfl, hreg hu.le le_rfl (Nat.zero_le _), I.n, by simp, by omega, le_rfl⟩)
    [I.n, I.s, I.t, 0, 0, 0]
    (hreg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) ⟨0, by simp, by omega, by omega⟩
  exact ⟨x, hx, hreach⟩

/-- **The reduction is computed in logarithmic space.** -/
theorem computableInLogSpace_hardInst : ComputableInLogSpace hardInst encSTCON Spec.enc := by
  refine hWriter.computableInLogSpace_of_reachesOut 1 fun I => ?_
  simp only [encSTCON_apply, pow_one]
  have hlen := I.length_encode
  have hB : I.n ≤ I.encode.length + 1 := by omega
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hb : ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), 0, 0, 0], x ≤ I.encode.length + 1 :=
    bnd6 hB (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have h0 := I.reachesOut_headerCode (P := hWriter) (hW_code 0 _ ⟨_, rfl⟩) hB
    (rest := [0, 0, 0]) (by simp)
  have h1 := reachesOut_emitsCode (w := I.encode) (l := L0) (exit := 57) (by decide)
    (hW_code 6 _ ⟨_, rfl⟩) hb
  have h2 := reachesOut_runCode (w := I.encode) (b := 57) (r := 2) (c := 5) (k := 16)
    (exit := 76) (by omega) (hW_code 57 _ ⟨_, rfl⟩) (regs := [I.n, I.s, I.t, 0, 0, 0])
    (by simp) hb
  have h3 := reachesOut_emitsCode (w := I.encode) (l := K1) (exit := 90) (by decide)
    (hW_code 76 _ ⟨_, rfl⟩) hb
  simp only [List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ,
    List.getD_cons_zero] at h2
  obtain ⟨x, hx, hrows⟩ := hW_rows I hB
  have hb' : ∀ z ∈ [I.n, (I.s : ℕ), (I.t : ℕ), I.n, x, 0], z ≤ I.encode.length + 1 :=
    bnd6 hB (by omega) (by omega) hB (by omega) (Nat.zero_le _)
  have h4 := reachesOut_emitsCode (w := I.encode) (l := [false]) (exit := 208) (by decide)
    (hW_code 207 _ ⟨_, rfl⟩) hb'
  have h5 := reachesOut_runCode (w := I.encode) (b := 208) (r := 1) (c := 5) (k := 4)
    (exit := 215) (by omega) (hW_code 208 _ ⟨_, rfl⟩) (regs := [I.n, I.s, I.t, I.n, x, 0])
    (by simp) hb'
  have h6 := reachesOut_emitsCode (w := I.encode) (l := [true, false, false, false]) (exit := 219)
    (by decide) (hW_code 215 _ ⟨_, rfl⟩) hb'
  simp only [List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ,
    List.getD_cons_zero] at h5
  refine ⟨(219, [I.n, I.s, I.t, I.n, x, 0]), _, [],
    h0.trans (h1.trans (h2.trans (h3.trans (hrows.trans (h4.trans (h5.trans h6)))))), rfl, ?_, hb'⟩
  rw [enc_hardInst]
  simp [outBits, List.append_assoc]

end Writer

end Proof
