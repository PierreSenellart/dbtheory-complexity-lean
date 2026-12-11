import Spec
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output

/-!
# Writing an encoded word as a word structure, in logarithmic space

The word structure of a word `w`, padded by `c` positions, has the universe `Fin (|w| + c)` and
one unary relation `Bit`, true at the positions `i < |w|` with `w[i] = true`.
-/

namespace Proof

open FirstOrder Language Cslib.Logic Turing Turing.CounterProgram Turing.MultiTapeTM

/-- The relation symbols of word structures: one unary symbol. -/
inductive WRel : ℕ → Type
  | bit : WRel 1
  deriving DecidableEq

/-- The language of word structures. -/
def wordLang : Language := ⟨fun _ => Empty, WRel⟩

instance : wordLang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The vocabulary of word structures. -/
def wordVocab : Vocabulary wordLang where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨1, WRel.bit⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨_, r⟩ => by cases r; rfl }

/-- The word structure of `w`, padded by `c` positions. -/
def wordStruct (c : ℕ) (w : List Bool) : EncodedStructure :=
  (w.length + c, [w ++ List.replicate c false])

open Instr Expr

/-- The writer program. -/
def writerProgram (c : ℕ) : CounterProgram where
  code := List.flatten [
    [read (reg 0) 1 1 4,
     emit true 2,
     emit true 3,
     assign 0 (add (reg 0) (const 1)) 0],
    forCode 4 1 (const c) 7 9,
    [emit true 8, emit true 6, emit false 10],
    forCode 10 2 (reg 0) 13 17,
    [emit true 14, read (reg 2) 15 16 16, emit true 12, emit false 12],
    forCode 17 3 (const c) 20 22,
    [emit true 21, emit false 19, emit false 23, halt ([] : List Bool)]
    ]
  registers := 4

private theorem bnd4 {B a₀ a₁ a₂ a₃ : ℕ} (h₀ : a₀ ≤ B) (h₁ : a₁ ≤ B) (h₂ : a₂ ≤ B)
    (h₃ : a₃ ≤ B) : ∀ x ∈ [a₀, a₁, a₂, a₃], x ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem flatMap_range_const {α : Type*} (l : List α) (n : ℕ) :
    (List.range n).flatMap (fun _ => l) = (List.replicate n l).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; simp

theorem flatMap_replicate {α β : Type*} (a : α) (f : α → List β) (n : ℕ) :
    (List.replicate n a).flatMap f = (List.replicate n (f a)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem flatMap_range_getD (w : List Bool) :
    (List.range w.length).flatMap (fun k => [true, w[k]?.getD false]) =
      w.flatMap (fun b => [true, b]) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
      List.flatMap_append]
    congr 1
    · rw [← ih]
      refine List.flatMap_congr fun k hk => ?_
      rw [List.mem_range] at hk
      rw [List.getElem?_append_left hk]
    · simp

theorem writer_run (c : ℕ) (w : List Bool) {B : ℕ} (hB : w.length + c + 1 ≤ B) :
    ∃ regs, (writerProgram c).ReachesOut w ((writerProgram c).Active B) (writerProgram c).init
      (23, regs) (encStructure (wordStruct c w)) ∧ ∀ r ∈ regs, r ≤ B := by
  set P := writerProgram c
  -- first loop
  have loop1 : ∀ i ≤ w.length, P.ReachesOut w (P.Active B) (0, [i, 0, 0, 0])
      (4, [w.length, 0, 0, 0]) (List.flatten (List.replicate (w.length - i) [true, true])) := by
    intro i hi
    induction h : w.length - i generalizing i with
    | zero =>
      obtain rfl : i = w.length := by omega
      refine ReachesOut.read (show P.instr 0 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      simp only [eval_reg, List.getD_cons_zero, List.getElem?_eq_none (le_refl _), readLabel]
      exact ReachesOut.refl _
    | succ m ih =>
      have hlt : i < w.length := by omega
      refine ReachesOut.read (show P.instr 0 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      simp only [eval_reg, List.getD_cons_zero, List.getElem?_eq_getElem hlt]
      have hl : readLabel 1 1 4 (some w[i]) = 1 := by cases w[i] <;> rfl
      rw [hl]
      refine ReachesOut.emit (show P.instr 1 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      refine ReachesOut.emit (show P.instr 2 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      refine ReachesOut.assign (show P.instr 3 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      simp only [eval_add, eval_reg, eval_const, List.getD_cons_zero, List.set_cons_zero]
      have := ih (i + 1) (by omega) (by omega)
      simpa [List.replicate_succ] using this
  have h1 := loop1 0 (Nat.zero_le _)
  -- second loop: c pairs `true true`
  obtain ⟨regs₂, h2, hinv₂⟩ := reachesOut_forCode (P := P) (w := w) (B := B) (b := 4) (u := 1)
    (N := c) (bound := const c) (body := 7) (exit := 9) (codeAt_of_prefix ⟨_, rfl⟩)
    (fun k regs => regs = [w.length, k, 0, 0] ∧ k ≤ c) (fun _ => [true, true]) (by omega)
    (fun k regs h => by
      obtain ⟨rfl, hk⟩ := h
      exact ⟨rfl, rfl, by simp, bnd4 (by omega) (by omega) (by omega) (by omega)⟩)
    (fun k hk regs h => by
      obtain ⟨rfl, -⟩ := h
      refine ⟨[w.length, k, 0, 0], ?_, rfl, bnd4 (by omega) (by omega) (by omega) (by omega),
        by simp, by omega⟩
      refine ReachesOut.emit (show P.instr 7 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      refine ReachesOut.emit (show P.instr 8 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      exact ReachesOut.refl _)
    [w.length, 0, 0, 0] (bnd4 (by omega) (by omega) (by omega) (by omega)) ⟨by simp, by omega⟩
  obtain ⟨rfl, -⟩ := hinv₂
  have h3 : P.ReachesOut w (P.Active B) (9, [w.length, c, 0, 0]) (10, [w.length, c, 0, 0])
      [false] := ReachesOut.emit (show P.instr 9 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) (ReachesOut.refl _)
  -- third loop: the bits
  obtain ⟨regs₄, h4, hinv₄⟩ := reachesOut_forCode (P := P) (w := w) (B := B) (b := 10) (u := 2)
    (N := w.length) (bound := reg 0) (body := 13) (exit := 17) (codeAt_of_prefix ⟨_, rfl⟩)
    (fun k regs => regs = [w.length, c, k, 0] ∧ k ≤ w.length) (fun k => [true, w[k]?.getD false])
    (by omega)
    (fun k regs h => by
      obtain ⟨rfl, hk⟩ := h
      exact ⟨rfl, rfl, by simp, bnd4 (by omega) (by omega) (by omega) (by omega)⟩)
    (fun k hk regs h => by
      obtain ⟨rfl, -⟩ := h
      refine ⟨[w.length, c, k, 0], ?_, rfl, bnd4 (by omega) (by omega) (by omega) (by omega),
        by simp, by omega⟩
      refine ReachesOut.emit (show P.instr 13 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      refine ReachesOut.read (show P.instr 14 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, List.getElem?_eq_getElem hk,
        Option.getD_some]
      cases w[k]
      · exact ReachesOut.emit (show P.instr 16 = _ from rfl)
          (bnd4 (by omega) (by omega) (by omega) (by omega)) (ReachesOut.refl _)
      · exact ReachesOut.emit (show P.instr 15 = _ from rfl)
          (bnd4 (by omega) (by omega) (by omega) (by omega)) (ReachesOut.refl _))
    [w.length, c, 0, 0] (bnd4 (by omega) (by omega) (by omega) (by omega)) ⟨by simp, by omega⟩
  obtain ⟨rfl, -⟩ := hinv₄
  -- fourth loop: c pairs `true false`
  obtain ⟨regs₅, h5, hinv₅⟩ := reachesOut_forCode (P := P) (w := w) (B := B) (b := 17) (u := 3)
    (N := c) (bound := const c) (body := 20) (exit := 22) (codeAt_of_prefix ⟨_, rfl⟩)
    (fun k regs => regs = [w.length, c, w.length, k] ∧ k ≤ c) (fun _ => [true, false]) (by omega)
    (fun k regs h => by
      obtain ⟨rfl, hk⟩ := h
      exact ⟨rfl, rfl, by simp, bnd4 (by omega) (by omega) (by omega) (by omega)⟩)
    (fun k hk regs h => by
      obtain ⟨rfl, -⟩ := h
      refine ⟨[w.length, c, w.length, k], ?_, rfl,
        bnd4 (by omega) (by omega) (by omega) (by omega), by simp, by omega⟩
      refine ReachesOut.emit (show P.instr 20 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      refine ReachesOut.emit (show P.instr 21 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) ?_
      exact ReachesOut.refl _)
    [w.length, c, w.length, 0] (bnd4 (by omega) (by omega) (by omega) (by omega))
    ⟨by simp, by omega⟩
  obtain ⟨rfl, -⟩ := hinv₅
  have h6 : P.ReachesOut w (P.Active B) (22, [w.length, c, w.length, c])
      (23, [w.length, c, w.length, c]) [false] := ReachesOut.emit (show P.instr 22 = _ from rfl)
        (bnd4 (by omega) (by omega) (by omega) (by omega)) (ReachesOut.refl _)
  refine ⟨[w.length, c, w.length, c], ?_, bnd4 (by omega) (by omega) (by omega) (by omega)⟩
  have hall := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
  have hinit : P.init = (0, [0, 0, 0, 0]) := rfl
  rw [hinit]
  refine hall.of_eq ?_
  simp only [wordStruct, Cslib.Logic.encStructure, encPair, Function.Embedding.coeFn_mk,
    encUnary_apply, encList, encBits, Function.Embedding.refl_apply, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Function.comp_apply, frame, Nat.sub_zero,
    flatMap_range_const, flatMap_range_getD, List.replicate_add, List.flatMap_append,
    flatMap_replicate]
  rw [List.flatten_append]
  simp

/-- **Word structures are written in logarithmic space.** -/
theorem computableInLogSpace_wordStruct (c : ℕ) {α : Type} (enc : α ↪ List Bool)
    (hne : ∀ a, enc a ≠ []) :
    ComputableInLogSpace (fun a => wordStruct c (enc a)) enc Cslib.Logic.encStructure := by
  refine (writerProgram c).computableInLogSpace_of_reachesOut (c + 1) fun a => ?_
  set n := (enc a).length
  have hn : 1 ≤ n := List.length_pos_of_ne_nil (hne a)
  have hB : n + c + 1 ≤ (n + 1) ^ (c + 1) := by
    have h1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    have h2 : 2 ^ c ≤ (n + 1) ^ c := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ]
    nlinarith
  obtain ⟨regs, h, hregs⟩ := writer_run c (enc a) hB
  exact ⟨(23, regs), _, [], h, rfl, by simp, hregs⟩

end Proof
