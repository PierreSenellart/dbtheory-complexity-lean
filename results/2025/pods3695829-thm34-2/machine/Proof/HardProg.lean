import Proof.HardSem
import Proof.Emit
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import Spec

/-!
# The hardness reduction is computed in logarithmic space: the writer program
-/

namespace WM.Hard
open Turing Turing.CounterProgram Turing.CounterProgram.Instr Turing.CounterProgram.Expr
open Turing.MultiTapeTM Cslib.Complexity Problem WM.Emit

theorem encNat_ones (a : ℕ) : encNat (ones a) = List.replicate a true := by
  rw [encNat_apply]
  induction a with
  | zero => simp [ones]
  | succ a ih =>
    have : ones (a + 1) = Nat.bit true (ones a) := by
      simp only [ones, Nat.bit, cond_true, pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    rw [this, Nat.bits_append_bit _ _ (fun _ => rfl), ih, List.replicate_succ]

def preOf (P : Pred) : List Bool := frame (encNat P.name) ++ frame (encNat P.arity)

theorem encFact_eq (f : Fact) :
    Spec.encFact f = preOf f.pred ++ f.args.flatMap fun c => frame (encNat c) := by
  simp only [Spec.encFact, preOf, List.append_assoc]; rfl

def preMat : List Bool := [false, true, true, true, true, false]
def preNxt : List Bool := [true, true, false, true, false, true, false, true, true, false]
def preInfo : List Bool := [true, true, true, true, false, true, true, true, false, true, true, false]

theorem preOf_mat : preOf pMat = preMat := by decide
theorem preOf_nxt : preOf pNxt = preNxt := by decide
theorem preOf_info : preOf pInfo = preInfo := by decide

/-- Registers: `0 = n`, `1 = s`, `2 = t`, `3 = k` (the fact index), `4` (unary counter), `5` (the
adjacency bit). -/
def eN : Expr := reg 0
def eK : Expr := reg 3
def eP : Expr := sub eK (mul eN eN)

def esMat : List Expr := [div eK eN, mod eK eN, reg 5]
def esNxt : List Expr := [div eP eN, mod eP eN, div (add eP (const 1)) eN, mod (add eP (const 1)) eN]
def esInfo : List Expr := [reg 1, reg 2, const 0, sub eN (const 1), const 1]

/-- The writer of the database of the reduction. -/
def writer : CounterProgram where
  code := List.flatten [
    Cslib.Complexity.STCONInstance.headerCode 0,
    forCode 6 3 (mul (const 2) (mul eN eN)) 9 181,
    [lt eK (mul eN eN) 11 10,
     lt eK (sub (mul (const 2) (mul eN eN)) (const 1)) 54 111,
     read (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) eK) 12 13 13,
     assign 5 (const 1) 14,
     assign 5 (const 0) 14],
    factCode 14 4 preMat esMat 8,
    factCode 54 4 preNxt esNxt 8,
    factCode 111 4 preInfo esInfo 8,
    [halt []]]
  registers := 6

/-- The emitted word: the framed codes of the facts in index order. -/
def G (I : STCONInstance) : List Bool :=
  (List.range (2 * (I.n * I.n))).flatMap fun k => frame (Spec.encFact (factOf I k))

theorem argBits_eq (regs : List ℕ) (es : List Expr) (args : List ℕ)
    (h : es.map (fun e => e.eval regs) = args) :
    argBits regs es = (args.map ones).flatMap fun c => frame (encNat c) := by
  subst h
  unfold argBits
  rw [List.map_map, List.flatMap_map]
  refine List.flatMap_congr fun e _ => ?_
  simp only [Function.comp, encNat_ones]

theorem writer_out (I : STCONInstance) :
    ∃ regs, writer.ReachesOut I.encode (writer.Active ((I.encode.length + 1) ^ 3)) writer.init
      (181, regs) (G I) ∧ ∀ r ∈ regs, r ≤ (I.encode.length + 1) ^ 3 := by
  set w := I.encode
  set B := (w.length + 1) ^ 3
  have hnw : I.n ≤ w.length := I.n_le_length_encode
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hn := I.n_pos
  have hB1 : w.length + 1 ≤ B := by
    calc w.length + 1 = (w.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hNB : 2 * (I.n * I.n) ≤ B := by
    have : 2 * (I.n * I.n) ≤ (w.length + 1) * (w.length + 1) * (w.length + 1) := by
      have h1 : I.n * I.n ≤ w.length * w.length := Nat.mul_le_mul hnw hnw
      nlinarith
    simpa [B, pow_succ] using this
  have hnB : I.n ≤ B := by omega
  -- the header
  have hheader := I.reachesOut_headerCode (P := writer) (b := 0) (codeAt_of_prefix ⟨_, rfl⟩) hnB
    (rest := [0, 0, 0]) (by simp)
  -- the loop
  have hfor : writer.CodeAt 6 (forCode 6 3 (mul (const 2) (mul eN eN)) 9 181) :=
    codeAt_of_prefix ⟨_, rfl⟩
  let Inv : ℕ → List ℕ → Prop := fun k r =>
    ∃ x y, r = [I.n, I.s, I.t, k, x, y] ∧ x ≤ B ∧ y ≤ B ∧ k ≤ 2 * (I.n * I.n)
  have hregB : ∀ {k x y : ℕ}, k ≤ B → x ≤ B → y ≤ B → ∀ r ∈ [I.n, (I.s : ℕ), I.t, k, x, y],
      r ≤ B := by
    intro k x y hk hx hy r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  obtain ⟨regs, hloop, hinv⟩ := reachesOut_forCode (w := w) (B := B) (N := 2 * (I.n * I.n)) hfor
    Inv (fun k => frame (Spec.encFact (factOf I k))) hNB
    (fun k r ⟨x, y, hr, hx, hy, hk⟩ => by
      subst hr
      exact ⟨rfl, by simp [eN], by simp, hregB (hk.trans hNB) hx hy⟩)
    (fun k hk r ⟨x, y, hr, hx, hy, _⟩ => by
      subst hr
      have hkB : k ≤ B := by omega
      have hu : 4 < [I.n, (I.s : ℕ), I.t, k, x, y].length := by simp
      by_cases hk1 : k < I.n * I.n
      · -- a `Mat` fact
        have hkn : k / I.n < I.n := lt_n_of_lt_nn I hk1
        have hkm : k % I.n < I.n := Nat.mod_lt _ hn
        have hbit : w[I.n + I.s + I.t + 3 + k]? = some (adjB I (k / I.n) (k % I.n)) := by
          have := I.getElem?_encode_matrix hkn hkm
          rw [Nat.div_add_mod'] at this
          rw [this]; simp [adjB, hkn, hkm]
        set bb := adjB I (k / I.n) (k % I.n)
        have hcode : writer.CodeAt 14 (factCode 14 4 preMat esMat 8) := codeAt_of_prefix ⟨_, rfl⟩
        obtain ⟨x', hx', hout⟩ := reachesOut_factCode (w := w) (B := B)
          (regs := [I.n, (I.s : ℕ), I.t, k, x, bb.toNat]) hcode (by simp)
          (fun e he z => by simp [esMat, eK, eN] at he; rcases he with rfl | rfl | rfl <;> rfl)
          (fun e he => by
            simp [esMat, eK, eN] at he
            rcases he with rfl | rfl | rfl <;> simp
            · exact (Nat.div_le_self _ _).trans hkB
            · exact (Nat.mod_le _ _).trans hkB
            · cases bb <;> simp <;> omega)
          (hregB hkB hx (by cases bb <;> simp <;> omega))
        refine ⟨[I.n, (I.s : ℕ), I.t, k, x', bb.toNat], ?_, rfl,
          hregB hkB hx' (by cases bb <;> simp <;> omega),
          ⟨x', bb.toNat, by simp, hx', by cases bb <;> simp <;> omega, by omega⟩⟩
        refine ReachesOut.lt (show writer.instr 9 = _ from rfl) (hregB hkB hx hy) ?_
        simp only [eK, eN, eval_reg, eval_mul, List.getD_cons_succ, List.getD_cons_zero, hk1,
          ↓reduceIte]
        refine ReachesOut.read (show writer.instr 11 = _ from rfl) (hregB hkB hx hy) ?_
        simp only [eval_add, eval_reg, eval_const, List.getD_cons_succ, List.getD_cons_zero, eK]
        rw [hbit]
        have hstep : writer.ReachesOut w (writer.Active B)
            (readLabel 12 13 13 (some bb), [I.n, ↑I.s, ↑I.t, k, x, y])
            (14, [I.n, ↑I.s, ↑I.t, k, x, bb.toNat]) [] := by
          cases hb : bb
          · exact ReachesOut.assign (show writer.instr 13 = _ from rfl) (hregB hkB hx hy)
              (by simpa using ReachesOut.refl _)
          · exact ReachesOut.assign (show writer.instr 12 = _ from rfl) (hregB hkB hx hy)
              (by simpa using ReachesOut.refl _)
        refine (hstep.trans hout).of_eq ?_
        simp only [List.nil_append, esMat, List.cons_ne_nil, ↓reduceIte, List.set_cons_succ,
          List.set_cons_zero]
        congr 1
        rw [factOf, if_pos hk1, encFact_eq]
        simp only [matF, preOf_mat]
        congr 1
        rw [argBits_eq _ _ [k / I.n, k % I.n, bb.toNat] (by simp [eK, eN])]
        rfl
      · by_cases hk2 : k < 2 * (I.n * I.n) - 1
        · -- a `Nxt` fact
          have hcode : writer.CodeAt 54 (factCode 54 4 preNxt esNxt 8) :=
            codeAt_of_prefix ⟨_, rfl⟩
          have hpB : k - I.n * I.n + 1 ≤ B := by omega
          obtain ⟨x', hx', hout⟩ := reachesOut_factCode (w := w) (B := B)
            (regs := [I.n, (I.s : ℕ), I.t, k, x, y]) hcode (by simp)
            (fun e he z => by
              simp [esNxt, eP, eK, eN] at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
            (fun e he => by
              simp [esNxt, eP, eK, eN] at he
              rcases he with rfl | rfl | rfl | rfl <;> simp
              · exact (Nat.div_le_self _ _).trans (by omega)
              · exact (Nat.mod_le _ _).trans (by omega)
              · exact (Nat.div_le_self _ _).trans (by omega)
              · exact (Nat.mod_le _ _).trans (by omega))
            (hregB hkB hx hy)
          refine ⟨[I.n, (I.s : ℕ), I.t, k, x', y], ?_, rfl, hregB hkB hx' hy,
            ⟨x', y, by simp, hx', hy, by omega⟩⟩
          refine ReachesOut.lt (show writer.instr 9 = _ from rfl) (hregB hkB hx hy) ?_
          simp only [eK, eN, eval_reg, eval_mul, List.getD_cons_succ, List.getD_cons_zero, hk1,
            ↓reduceIte]
          refine ReachesOut.lt (show writer.instr 10 = _ from rfl) (hregB hkB hx hy) ?_
          simp only [eK, eN, eval_reg, eval_mul, eval_sub, eval_const, List.getD_cons_succ,
            List.getD_cons_zero, hk2, ↓reduceIte]
          refine hout.of_eq ?_
          rw [factOf, if_neg hk1, if_pos hk2, encFact_eq]
          simp only [nxtF, preOf_nxt]
          congr 2
          rw [argBits_eq _ _ [(k - I.n * I.n) / I.n, (k - I.n * I.n) % I.n,
            (k - I.n * I.n + 1) / I.n, (k - I.n * I.n + 1) % I.n] (by simp [esNxt, eP, eK, eN])]
          rfl
        · -- the `Info` fact
          have hcode : writer.CodeAt 111 (factCode 111 4 preInfo esInfo 8) :=
            codeAt_of_prefix ⟨_, rfl⟩
          obtain ⟨x', hx', hout⟩ := reachesOut_factCode (w := w) (B := B)
            (regs := [I.n, (I.s : ℕ), I.t, k, x, y]) hcode (by simp)
            (fun e he z => by
              simp [esInfo, eN] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl)
            (fun e he => by
              simp [esInfo, eN] at he
              rcases he with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
            (hregB hkB hx hy)
          refine ⟨[I.n, (I.s : ℕ), I.t, k, x', y], ?_, rfl, hregB hkB hx' hy,
            ⟨x', y, by simp, hx', hy, by omega⟩⟩
          refine ReachesOut.lt (show writer.instr 9 = _ from rfl) (hregB hkB hx hy) ?_
          simp only [eK, eN, eval_reg, eval_mul, List.getD_cons_succ, List.getD_cons_zero, hk1,
            ↓reduceIte]
          refine ReachesOut.lt (show writer.instr 10 = _ from rfl) (hregB hkB hx hy) ?_
          simp only [eK, eN, eval_reg, eval_mul, eval_sub, eval_const, List.getD_cons_succ,
            List.getD_cons_zero, hk2, ↓reduceIte]
          refine hout.of_eq ?_
          rw [factOf, if_neg hk1, if_neg hk2, encFact_eq]
          simp only [infoF, preOf_info]
          congr 2
          rw [argBits_eq _ _ [I.s, I.t, 0, I.n - 1, 1] (by simp [esInfo, eN])]
          rfl)
    _ (hregB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) ⟨0, 0, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨x, y, rfl, hx, hy, -⟩ := hinv
  exact ⟨_, (hheader.trans hloop).of_eq (by simp [G]), hregB hNB hx hy⟩

end WM.Hard
