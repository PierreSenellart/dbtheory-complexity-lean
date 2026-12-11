import Proof.TMBasic

/-! The ultrametric and the machine computing it. -/

namespace ProofDist
open Turing ProofTM

/-- Length of the longest common prefix. -/
def lcpLen : List Bool → List Bool → ℕ
  | x :: xs, y :: ys => if x = y then lcpLen xs ys + 1 else 0
  | _, _ => 0

/-- The ultrametric: `0` on equal words, otherwise `4^{-ℓ}` where `ℓ` is the length of the
longest common suffix. -/
def u (a b : List Bool) : ℚ≥0 :=
  if a = b then 0 else ((4 : ℚ≥0) ^ lcpLen a.reverse b.reverse)⁻¹

inductive DK | inp | a | b | out
  deriving DecidableEq

instance : Fintype DK := ⟨{.inp, .a, .b, .out}, by intro x; cases x <;> simp⟩

inductive DL | la | lb | cmp | clean
  deriving DecidableEq

instance : Fintype DL := ⟨{.la, .lb, .cmp, .clean}, by intro x; cases x <;> simp⟩

abbrev DS := Option (Option Bool) × Option (Option Bool)

open Turing.TM2.Stmt in
def distM : DL → Turing.TM2.Stmt (fun _ : DK => Option Bool) DL DS
  | .la => pop .inp (fun _ x => (x, none)) <|
      branch (fun s => s.1.join.isSome)
        (push .a (fun s => s.1.join) (goto fun _ => .la))
        (goto fun _ => .lb)
  | .lb => pop .inp (fun _ x => (x, none)) <|
      branch (fun s => s.1.join.isSome)
        (push .b (fun s => s.1.join) (goto fun _ => .lb))
        (push .out (fun _ => none) <| push .out (fun _ => some true) <| goto fun _ => .cmp)
  | .cmp => pop .a (fun _ x => (x, none)) <| pop .b (fun s y => (s.1, y)) <|
      branch (fun s => s.1.isNone && s.2.isNone)
        (push .out (fun _ => none) <| load (fun _ => (none, none)) halt)
        (branch (fun s => s.1.isSome && s.1 == s.2)
          (push .out (fun _ => some false) <| push .out (fun _ => some false) <|
            goto fun _ => .cmp)
          (goto fun _ => .clean))
  | .clean => pop .a (fun _ x => (x, none)) <| pop .b (fun s y => (s.1, y)) <|
      branch (fun s => s.1.isNone && s.2.isNone)
        (push .out (fun _ => none) <| push .out (fun _ => some true) <|
          load (fun _ => (none, none)) halt)
        (goto fun _ => .clean)

def stk (i a b o : List (Option Bool)) : DK → List (Option Bool)
  | .inp => i | .a => a | .b => b | .out => o

@[simp] theorem stk_update_inp (i a b o l) :
    Function.update (stk i a b o) DK.inp l = stk l a b o := by funext k; cases k <;> rfl
@[simp] theorem stk_update_a (i a b o l) :
    Function.update (stk i a b o) DK.a l = stk i l b o := by funext k; cases k <;> rfl
@[simp] theorem stk_update_b (i a b o l) :
    Function.update (stk i a b o) DK.b l = stk i a l o := by funext k; cases k <;> rfl
@[simp] theorem stk_update_out (i a b o l) :
    Function.update (stk i a b o) DK.out l = stk i a b l := by funext k; cases k <;> rfl

abbrev Cfg := TM2.Cfg (fun _ : DK => Option Bool) DL DS

theorem run_la (xs : List Bool) (i a b o : List (Option Bool)) (v : DS) :
    ∃ v', run distM (xs.length + 1) ⟨some .la, v, stk (xs.map some ++ none :: i) a b o⟩ =
      some ⟨some .lb, v', stk i (xs.reverse.map some ++ a) b o⟩ := by
  induction xs generalizing a v with
  | nil =>
    refine ⟨(some none, none), run_one_of_step ?_⟩
    simp [TM2.step, distM, TM2.stepAux, stk]
  | cons x xs ih =>
    obtain ⟨v', h⟩ := ih (some x :: a) (some (some x), none)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp
    · simp [TM2.step, distM, TM2.stepAux, stk]

theorem run_lb (xs : List Bool) (a b o : List (Option Bool)) (v : DS) :
    ∃ v', run distM (xs.length + 1) ⟨some .lb, v, stk (xs.map some) a b o⟩ =
      some ⟨some .cmp, v', stk [] a (xs.reverse.map some ++ b) (some true :: none :: o)⟩ := by
  induction xs generalizing b v with
  | nil =>
    refine ⟨(none, none), run_one_of_step ?_⟩
    simp [TM2.step, distM, TM2.stepAux, stk]
  | cons x xs ih =>
    obtain ⟨v', h⟩ := ih (some x :: b) (some (some x), none)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp
    · simp [TM2.step, distM, TM2.stepAux, stk]

theorem run_clean (xs ys : List Bool) (o : List (Option Bool)) (v : DS) :
    run distM (max xs.length ys.length + 1)
        ⟨some .clean, v, stk [] (xs.map some) (ys.map some) o⟩ =
      some ⟨none, (none, none), stk [] [] [] (some true :: none :: o)⟩ := by
  induction xs generalizing ys v with
  | nil =>
    induction ys generalizing v with
    | nil =>
      apply run_one_of_step
      simp [TM2.step, distM, TM2.stepAux, stk]
    | cons y ys ih =>
      rw [run_succ_of_step (c' := ⟨some .clean, (none, some (some y)), stk [] [] (ys.map some) o⟩)]
      · simpa using ih _
      · simp [TM2.step, distM, TM2.stepAux, stk]
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [run_succ_of_step (c' := ⟨some .clean, (some (some x), none), stk [] (xs.map some) [] o⟩)]
      · simpa using ih [] _
      · simp [TM2.step, distM, TM2.stepAux, stk]
    | cons y ys =>
      rw [run_succ_of_step (c' := ⟨some .clean, (some (some x), some (some y)),
        stk [] (xs.map some) (ys.map some) o⟩)]
      · simpa [Nat.succ_max_succ] using ih ys _
      · simp [TM2.step, distM, TM2.stepAux, stk]

/-- The comparison phase. -/
theorem run_cmp (xs ys : List Bool) (o : List (Option Bool)) (v : DS) :
    ∃ T ≤ xs.length + ys.length + 2,
      run distM T ⟨some .cmp, v, stk [] (xs.map some) (ys.map some) o⟩ =
        some ⟨none, (none, none), stk [] [] []
          ((if xs = ys then [none] else [some true, none]) ++
            List.replicate (2 * lcpLen xs ys) (some false) ++ o)⟩ := by
  induction xs generalizing ys o v with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨1, by simp, run_one_of_step ?_⟩
      simp [TM2.step, distM, TM2.stepAux, stk, lcpLen]
    | cons y ys =>
      refine ⟨max 0 ys.length + 1 + 1, by simp <;> omega, ?_⟩
      rw [run_succ_of_step (c' := ⟨some .clean, (none, some (some y)), stk [] [] (ys.map some) o⟩)]
      · simpa [lcpLen] using run_clean [] ys o _
      · simp [TM2.step, distM, TM2.stepAux, stk]
  | cons x xs ih =>
    cases ys with
    | nil =>
      refine ⟨max xs.length 0 + 1 + 1, by simp <;> omega, ?_⟩
      rw [run_succ_of_step (c' := ⟨some .clean, (some (some x), none), stk [] (xs.map some) [] o⟩)]
      · simpa [lcpLen] using run_clean xs [] o _
      · simp [TM2.step, distM, TM2.stepAux, stk]
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨T, hT, h⟩ := ih ys (some false :: some false :: o) (some (some x), some (some x))
        refine ⟨T + 1, by simp <;> omega, ?_⟩
        rw [run_succ_of_step (c' := ⟨some .cmp, (some (some x), some (some x)),
          stk [] (xs.map some) (ys.map some) (some false :: some false :: o)⟩), h]
        · have e : List.replicate (2 * (lcpLen xs ys + 1)) (some false) ++ o =
              List.replicate (2 * lcpLen xs ys) (some false) ++ some false :: some false :: o := by
            rw [show 2 * (lcpLen xs ys + 1) = 2 * lcpLen xs ys + 2 by ring, List.replicate_add]
            simp
          simp [lcpLen, List.append_assoc, e]
        · simp [TM2.step, distM, TM2.stepAux, stk]
      · refine ⟨max xs.length ys.length + 1 + 1, by simp <;> omega, ?_⟩
        rw [run_succ_of_step (c' := ⟨some .clean, (some (some x), some (some y)),
          stk [] (xs.map some) (ys.map some) o⟩)]
        · simpa [lcpLen, hxy] using run_clean xs ys o _
        · simp [TM2.step, distM, TM2.stepAux, stk, hxy]


abbrev distTM : FinTM2 where
  K := DK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := DL
  main := .la
  σ := DS
  initialState := (none, none)
  m := distM

abbrev Dist : TM2ComputableAux (Option Bool) (Option Bool) where
  tm := distTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem initList_Dist (x : List (Option Bool)) :
    initList Dist.tm (x.map Dist.inputAlphabet.symm) =
      (⟨some DL.la, ((none, none) : DS), stk x [] [] []⟩ : TM2.Cfg Dist.tm.Γ Dist.tm.Λ Dist.tm.σ) := by
  rw [map_eq_self_of (⇑Dist.inputAlphabet.symm) (fun _ => rfl) x]
  simp only [initList]
  congr 1
  funext k; cases k <;> rfl

theorem haltList_Dist (x : List (Option Bool)) :
    haltList Dist.tm x =
      (⟨none, ((none, none) : DS), stk [] [] [] x⟩ : TM2.Cfg Dist.tm.Γ Dist.tm.Λ Dist.tm.σ) := by
  simp only [haltList]
  congr 1
  funext k; cases k <;> rfl

theorem natOfBits_pow4 (L : ℕ) :
    Problem.natOfBits (List.replicate (2 * L) false ++ [true]) = 4 ^ L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring]
    simp only [List.replicate_succ, List.cons_append, Problem.natOfBits, List.foldr_cons] at *
    rw [ih]; simp; ring

theorem lcpLen_self (x : List Bool) : lcpLen x x = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [lcpLen, ih]

theorem dist_polyTime : Problem.IsPolyTimeComputableOn Set.univ u := by
  refine ⟨Dist, 2 * Polynomial.X + 4, fun a _ b _ => ?_⟩
  obtain ⟨v1, h1⟩ := run_la a (b.map some) [] [] [] (none, none)
  obtain ⟨v2, h2⟩ := run_lb b (a.reverse.map some) [] [] v1
  obtain ⟨T, hT, h3⟩ := run_cmp a.reverse b.reverse [some true, none] v2
  have hrun := run_trans (run_trans h1 (by simpa using h2)) h3
  set L := lcpLen a.reverse b.reverse
  by_cases hab : a = b
  · subst hab
    refine ⟨[none] ++ List.replicate (2 * L) (some false) ++ [some true, none], ?_, [],
      List.replicate (2 * L) false ++ [true], ?_, ?_, ?_⟩
    · refine outputsInTime_of_run' (T := a.length + 1 + (a.length + 1) + T) _ _
        (initList_Dist _) (haltList_Dist _) ?_ ?_
      · have key : run distM (a.length + 1 + (a.length + 1) + T)
            ⟨some .la, (none, none), stk (Problem.pairWord a a) [] [] []⟩ =
            some ⟨none, (none, none), stk [] [] []
              ([none] ++ List.replicate (2 * L) (some false) ++ [some true, none])⟩ := by
          simpa [Problem.pairWord] using hrun
        exact key
      · simp at hT ⊢; omega
    · have := outputItems_two [] (List.replicate (2 * L) false ++ [true])
      rw [map_eq_self_of (⇑Dist.outputAlphabet) (fun _ => rfl)]
      simpa [List.map_replicate] using this
    · rw [natOfBits_pow4]; positivity
    · simp [u, Problem.natOfBits]
  · have hr : a.reverse ≠ b.reverse := fun h => hab (List.reverse_injective h)
    refine ⟨[some true, none] ++ List.replicate (2 * L) (some false) ++ [some true, none], ?_,
      [true], List.replicate (2 * L) false ++ [true], ?_, ?_, ?_⟩
    · refine outputsInTime_of_run' (T := a.length + 1 + (b.length + 1) + T) _ _
        (initList_Dist _) (haltList_Dist _) ?_ ?_
      · have key : run distM (a.length + 1 + (b.length + 1) + T)
            ⟨some .la, (none, none), stk (Problem.pairWord a b) [] [] []⟩ =
            some ⟨none, (none, none), stk [] [] []
              ([some true, none] ++ List.replicate (2 * L) (some false) ++ [some true, none])⟩ := by
          simpa [Problem.pairWord, hr] using hrun
        exact key
      · simp at hT ⊢; omega
    · have := outputItems_two [true] (List.replicate (2 * L) false ++ [true])
      rw [map_eq_self_of (⇑Dist.outputAlphabet) (fun _ => rfl)]
      simpa [List.map_replicate] using this
    · rw [natOfBits_pow4]; positivity
    · rw [natOfBits_pow4]
      simp [u, hab, Problem.natOfBits, L]

end ProofDist
