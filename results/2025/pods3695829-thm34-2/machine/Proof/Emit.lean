import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Emission blocks for counter programs

Blocks emitting framed words: fixed bits (each doubled as inside a frame), runs of `true`
(framed unary numbers, doubled), and framed concatenations of these.
-/

namespace WM.Emit
open Turing Turing.CounterProgram Turing.CounterProgram.Instr Turing.CounterProgram.Expr
open Turing.MultiTapeTM

/-- Each bit `c` written as `true, c`, as inside a frame. -/
def dbl (l : List Bool) : List Bool := l.flatMap fun c => [true, c]

theorem frame_eq_dbl (l : List Bool) : frame l = dbl l ++ [false] := rfl

@[simp] theorem dbl_nil : dbl [] = [] := rfl
@[simp] theorem dbl_cons (c : Bool) (l : List Bool) : dbl (c :: l) = true :: c :: dbl l := rfl
@[simp] theorem dbl_append (l l' : List Bool) : dbl (l ++ l') = dbl l ++ dbl l' := by
  simp [dbl]

/-- Emit `dbl l`. -/
def emitCode (b : ℕ) : List Bool → List Instr
  | [] => []
  | c :: l => [emit true (b + 1), emit c (b + 2)] ++ emitCode (b + 2) l

theorem length_emitCode (b : ℕ) (l : List Bool) : (emitCode b l).length = 2 * l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => simp [emitCode, ih]; omega

variable {P : CounterProgram} {w : List Bool} {B : ℕ}

theorem reachesOut_emitCode {b : ℕ} {l : List Bool} (hP : P.CodeAt b (emitCode b l))
    {regs : List ℕ} (hB : ∀ r ∈ regs, r ≤ B) :
    P.ReachesOut w (P.Active B) (b, regs) (b + 2 * l.length, regs) (dbl l) := by
  induction l generalizing b with
  | nil => exact ReachesOut.refl _
  | cons c l ih =>
    simp only [emitCode, List.cons_append, List.nil_append, codeAt_cons] at hP
    obtain ⟨h0, h1, hrest⟩ := hP
    rw [show b + 1 + 1 = b + 2 by omega] at hrest
    have := ih hrest
    rw [show b + 2 + 2 * l.length = b + 2 * (c :: l).length by simp; omega] at this
    exact ReachesOut.emit h0 hB (ReachesOut.emit h1 hB this)

/-- Emit `dbl (frame (replicate m true))` where `m` is the value of `e`, counting in register
`u`. -/
def onesCode (b u : ℕ) (e : Expr) : List Instr :=
  forCode b u e (b + 3) (b + 7) ++
    [emit true (b + 4), emit true (b + 5), emit true (b + 6), emit true (b + 2),
     emit true (b + 8), emit false (b + 9)]

theorem length_onesCode (b u : ℕ) (e : Expr) : (onesCode b u e).length = 9 := rfl

theorem reachesOut_onesCode {b u : ℕ} {e : Expr} (hP : P.CodeAt b (onesCode b u e))
    {regs : List ℕ} (hu : u < regs.length) (he : ∀ x, e.eval (regs.set u x) = e.eval regs)
    (heB : e.eval regs ≤ B) (hB : ∀ r ∈ regs, r ≤ B) :
    P.ReachesOut w (P.Active B) (b, regs) (b + 9, regs.set u (e.eval regs))
      (dbl (frame (List.replicate (e.eval regs) true))) := by
  have hc := hP
  simp only [onesCode, codeAt_append] at hc
  obtain ⟨hfor, hrest⟩ := hc
  have hi : ∀ i (h : i < 6), P.instr (b + 3 + i) = _ := fun i h => by
    have := hrest i (by simpa [forCode] using h)
    simpa [forCode, Nat.add_assoc] using this
  set N := e.eval regs
  have hset : ∀ x ≤ N, ∀ r ∈ regs.set u x, r ≤ B := fun x hx =>
    List.forall_mem_set_of_forall_mem hB (hx.trans heB)
  obtain ⟨regs', hr, hinv⟩ := reachesOut_forCode (w := w) (B := B) (N := N) hfor
    (fun k r => r = regs.set u k ∧ k ≤ N) (fun _ => [true, true, true, true]) heB
    (fun k r ⟨hr, hk⟩ => by
      subst hr
      exact ⟨by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hu],
        by rw [he], by simpa using hu, hset k hk⟩)
    (fun k hk r ⟨hr, _⟩ => by
      subst hr
      refine ⟨regs.set u k, ?_, by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hu],
        hset k hk.le, by simp, hk⟩
      have h0 := hi 0 (by omega); have h1 := hi 1 (by omega); have h2 := hi 2 (by omega)
      have h3 := hi 3 (by omega)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      exact ReachesOut.emit h0 (hset k hk.le) (ReachesOut.emit (by simpa using h1) (hset k hk.le)
        (ReachesOut.emit (by simpa using h2) (hset k hk.le)
          (ReachesOut.emit (by simpa using h3) (hset k hk.le) (ReachesOut.refl _)))))
    regs hB ⟨rfl, Nat.zero_le _⟩
  obtain ⟨rfl, -⟩ := hinv
  have h4 := hi 4 (by omega); have h5 := hi 5 (by omega)
  refine (hr.trans (ReachesOut.emit (by simpa [Nat.add_assoc] using h4) (hset N le_rfl)
    (ReachesOut.emit (by simpa [Nat.add_assoc] using h5) (hset N le_rfl)
      (ReachesOut.refl _)))).of_eq ?_
  simp only [frame_eq_dbl, dbl_append, dbl_cons, dbl_nil]
  congr 1
  induction N with
  | zero => rfl
  | succ m ih => simp [List.range_succ, List.replicate_succ', dbl, ih]

/-- Emit the arguments: `onesCode` for each expression. -/
def argsCode (b u : ℕ) : List Expr → List Instr
  | [] => []
  | e :: es => onesCode b u e ++ argsCode (b + 9) u es

theorem length_argsCode (b u : ℕ) (es : List Expr) : (argsCode b u es).length = 9 * es.length := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih => simp [argsCode, length_onesCode, ih]; omega

/-- The bits of a framed unary argument list. -/
def argBits (regs : List ℕ) (es : List Expr) : List Bool :=
  es.flatMap fun e => frame (List.replicate (e.eval regs) true)

theorem reachesOut_argsCode {b u : ℕ} {es : List Expr} (hP : P.CodeAt b (argsCode b u es))
    {regs : List ℕ} (hu : u < regs.length) (he : ∀ e ∈ es, ∀ x, e.eval (regs.set u x) = e.eval regs)
    (heB : ∀ e ∈ es, e.eval regs ≤ B) (hB : ∀ r ∈ regs, r ≤ B) :
    ∃ x ≤ B, P.ReachesOut w (P.Active B) (b, regs) (b + 9 * es.length,
      if es = [] then regs else regs.set u x) (dbl (argBits regs es)) := by
  induction es generalizing b regs with
  | nil => exact ⟨0, Nat.zero_le _, by simpa [argBits] using ReachesOut.refl _⟩
  | cons e es ih =>
    simp only [argsCode, codeAt_append, length_onesCode] at hP
    have h1 := reachesOut_onesCode (w := w) hP.1 hu (he e (by simp)) (heB e (by simp)) hB
    have hset : ∀ r ∈ regs.set u (e.eval regs), r ≤ B :=
      List.forall_mem_set_of_forall_mem hB (heB e (by simp))
    have hu' : u < (regs.set u (e.eval regs)).length := by simpa using hu
    have he' : ∀ e' ∈ es, ∀ x, e'.eval ((regs.set u (e.eval regs)).set u x) =
        e'.eval (regs.set u (e.eval regs)) := fun e' he'' x => by
      rw [List.set_set, he e' (by simp [he'']), he e' (by simp [he''])]
    have hev : ∀ e' ∈ es, e'.eval (regs.set u (e.eval regs)) = e'.eval regs :=
      fun e' he'' => he e' (by simp [he'']) _
    obtain ⟨x, hx, h2⟩ := ih hP.2 hu' he' (fun e' h => (hev e' h).symm ▸ heB e' (by simp [h]))
      hset
    refine ⟨if es = [] then e.eval regs else x, by split_ifs; exacts [heB e (by simp), hx], ?_⟩
    have h12 := h1.trans h2
    rw [show b + 9 + 9 * es.length = b + 9 * (e :: es).length by simp; omega] at h12
    convert h12 using 2
    · by_cases hes : es = [] <;> simp [hes, List.set_set]
    · simp only [argBits, List.flatMap_cons, dbl_append]
      congr 2
      exact List.flatMap_congr fun e' h => by rw [hev e' h]

/-- Emit `frame (pre ++ argBits regs es)`, ending at `exit`. -/
def factCode (b u : ℕ) (pre : List Bool) (es : List Expr) (exit : ℕ) : List Instr :=
  emitCode b pre ++ argsCode (b + 2 * pre.length) u es ++ [emit false exit]

theorem length_factCode (b u : ℕ) (pre : List Bool) (es : List Expr) (exit : ℕ) :
    (factCode b u pre es exit).length = 2 * pre.length + 9 * es.length + 1 := by
  simp [factCode, length_emitCode, length_argsCode]; omega

theorem reachesOut_factCode {b u exit : ℕ} {pre : List Bool} {es : List Expr}
    (hP : P.CodeAt b (factCode b u pre es exit))
    {regs : List ℕ} (hu : u < regs.length) (he : ∀ e ∈ es, ∀ x, e.eval (regs.set u x) = e.eval regs)
    (heB : ∀ e ∈ es, e.eval regs ≤ B) (hB : ∀ r ∈ regs, r ≤ B) :
    ∃ x ≤ B, P.ReachesOut w (P.Active B) (b, regs) (exit,
      if es = [] then regs else regs.set u x) (frame (pre ++ argBits regs es)) := by
  simp only [factCode, codeAt_append] at hP
  obtain ⟨⟨h1, h2⟩, h3⟩ := hP
  rw [List.length_append, length_emitCode, length_argsCode] at h3
  rw [length_emitCode] at h2
  obtain ⟨x, hx, hr2⟩ := reachesOut_argsCode (w := w) h2 hu he heB hB
  have hfin : P.instr (b + 2 * pre.length + 9 * es.length) = emit false exit := by
    simpa [Nat.add_assoc] using h3 0 (by simp)
  have hregsB : ∀ r ∈ (if es = [] then regs else regs.set u x), r ≤ B := by
    split_ifs
    · exact hB
    · exact List.forall_mem_set_of_forall_mem hB hx
  refine ⟨x, hx, ((reachesOut_emitCode h1 hB).trans (hr2.trans
    (ReachesOut.emit hfin hregsB (ReachesOut.refl _)))).of_eq ?_⟩
  simp [frame_eq_dbl]

end WM.Emit
