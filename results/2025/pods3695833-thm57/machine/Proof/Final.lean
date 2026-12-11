import Proof.ComputeCorrect
import Proof.Wrap
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer
import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Efficient computability of `δ`, and the main theorem
-/

open Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

namespace Thm57

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- The function computed by the inner machine. -/
def F (S : Finset ℕ) : List ℕ := G (S.sort (· ≤ ·))

theorem F_polyTime : ComputableInPolyTime F Spec.encFinsetNat (encList encNat) := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := G_polyTime
  exact ⟨t, s, ht, hs, k, St, hfin, tm, fun S => by
    have := htm (S.sort (· ≤ ·))
    rw [Spec.encFinsetNat_apply]
    exact this⟩

/-- Words over `Option Bool` of a list of numbers: binary digits, each followed by `none`. -/
def optWord (l : List ℕ) : List (Option Bool) :=
  (l.map fun e => (Nat.bits e).map some ++ [none]).flatten

theorem optWord_tau (l : List ℕ) : (optWord l).flatMap Wrap.tau = encList encNat l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [optWord, List.map_cons, List.flatten_cons, List.flatMap_append] at ih ⊢
    rw [ih]
    simp only [encList, Function.Embedding.coeFn_mk, List.flatMap_cons, Function.comp_apply,
      encNat_apply, frame]
    congr 1
    simp only [List.flatMap_map, List.flatMap_cons, List.flatMap_nil, Wrap.tau]
    rfl

theorem setWord_eq (S : Finset ℕ) : Problem.setWord S = optWord (S.sort (· ≤ ·)) := rfl

theorem length_optWord_le (l : List ℕ) : (optWord l).length ≤ (encList encNat l).length := by
  rw [← optWord_tau]
  induction (optWord l) with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    cases y <;> simp only [Wrap.tau, List.length_cons, List.length_nil] <;> omega

theorem natOfBits_bits (n : ℕ) : Problem.natOfBits (Nat.bits n) = n := by
  have h : ∀ l : List Bool, Problem.natOfBits l = ofBits l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      have e1 : Problem.natOfBits (b :: l) = 2 * Problem.natOfBits l + (if b then 1 else 0) := rfl
      have e2 : ofBits (b :: l) = Nat.bit b (ofBits l) := rfl
      rw [e1, e2, ih]
      cases b <;> simp [Nat.bit_val]
  rw [h]; exact Decoder.nat.decode_enc n

theorem outputItems_two (n d : ℕ) :
    Problem.outputItems (optWord [n, d]) = [Nat.bits n, Nat.bits d] := by
  have hn : none ∉ (Nat.bits n).map some := by simp
  have hd : none ∉ (Nat.bits d).map some := by simp
  unfold Problem.outputItems optWord
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.singleton_append]
  rw [List.splitOn_append_cons_self_of_not_mem hn, List.splitOn_append_cons_self_of_not_mem hd]
  simp [List.reduceOption]

theorem δ_efficient : Problem.IsEfficientlyComputable δ := by
  obtain ⟨hT, hfin⟩ := F_polyTime.exists_tm2ComputableInPolyTime
  set T := hT.tm
  let M : TM2ComputableAux (Option Bool) (Option Bool) :=
    ⟨Wrap.W T hT.inputAlphabet hT.outputAlphabet, Equiv.refl _, Equiv.refl _⟩
  obtain ⟨C, hC⟩ := TM2.stepTotal_stack_bound T.m
  refine ⟨M, 9 * Polynomial.X + 4 + Polynomial.C (2 * C + 1) * hT.time.comp (2 * Polynomial.X), fun S hS => ?_⟩
  obtain ⟨n, d, hG, hd, hδ⟩ := G_correct hS
  refine ⟨optWord [n, d], ?_, Nat.bits n, Nat.bits d, ?_, by rw [natOfBits_bits]; exact hd,
    by rw [natOfBits_bits, natOfBits_bits]; exact hδ⟩
  swap
  · show Problem.outputItems ((optWord [n, d]).map id) = _
    rw [List.map_id]; exact outputItems_two n d
  -- the run
  have hin : (Problem.setWord S).flatMap Wrap.tau = Spec.encFinsetNat S := by
    rw [setWord_eq, optWord_tau, Spec.encFinsetNat_apply]
  have hout : (optWord [n, d]).flatMap Wrap.tau = encList encNat (F S) := by
    rw [optWord_tau, F, hG]
  have hrun := hT.outputsFun S
  simp only [Equiv.invFun_as_coe] at hrun
  rw [← hin, ← hout] at hrun
  have hW := Wrap.W_outputs hT.inputAlphabet hT.outputAlphabet (Problem.setWord S)
    (optWord [n, d]) _ hrun
  have hmap : (List.map (⇑M.inputAlphabet.symm) (Problem.setWord S) : List (M.tm.Γ M.tm.k₀)) =
      Problem.setWord S := List.map_id _
  rw [hmap]
  refine ⟨⟨hW.toEvalsTo, le_trans hW.steps_le_m ?_⟩⟩
  -- the time bound
  set w := Problem.setWord S
  have hlw : (w.flatMap Wrap.tau).length ≤ 2 * w.length := by
    clear hW hrun hout hin
    induction w with
    | nil => simp
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      cases y <;> simp only [Wrap.tau, List.length_cons, List.length_nil] <;> omega
  have hm : hT.time.eval (w.flatMap Wrap.tau).length ≤ hT.time.eval (2 * w.length) :=
    Polynomial.eval_mono hT.time hlw
  -- the output length is bounded by the running time
  have hstk := TM2.iterate_stepTotal_stack_le T hC
    ((w.flatMap Wrap.tau).map hT.inputAlphabet.symm) (hT.time.eval (w.flatMap Wrap.tau).length) T.k₁
  rw [TM2.iterate_stepTotal_of_evals T _ _ _ hrun] at hstk
  simp only [haltList, dite_true, List.length_map] at hstk
  have ho : ((optWord [n, d]).flatMap Wrap.tau).length ≤
      2 * w.length + C * hT.time.eval (2 * w.length) := by
    have : C * hT.time.eval (w.flatMap Wrap.tau).length ≤ C * hT.time.eval (2 * w.length) :=
      Nat.mul_le_mul_left _ hm
    simp only [eq_mpr_eq_cast, cast_eq, List.length_map] at hstk
    omega
  have hys : (optWord [n, d]).length ≤ ((optWord [n, d]).flatMap Wrap.tau).length := by
    rw [hout, F, hG]; exact length_optWord_le _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_comp, Polynomial.eval_natCast, Polynomial.eval_one, Polynomial.eval_C]
  nlinarith [hm, hlw, ho, hys]

end Thm57
