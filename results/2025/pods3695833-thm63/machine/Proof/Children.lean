import Proof.TMBasic
import Proof.Syms

/-! # The `Children` machine -/

namespace ProofChildren
open Turing ProofTM ProofSyms

inductive CK | inp | out | a | b | c
  deriving DecidableEq

instance : Fintype CK := ⟨{.inp, .out, .a, .b, .c}, by intro x; cases x <;> simp⟩

inductive CL | discard | dispatch | pass0 | move | pass1 | scan | check | split | out1 | out2
  deriving DecidableEq

instance : Fintype CL := ⟨{.discard, .dispatch, .pass0, .move, .pass1, .scan, .check, .split,
  .out1, .out2}, by intro x; cases x <;> simp⟩

instance : Fintype TS := ⟨{.start, .copy, .skip}, by intro x; cases x <;> simp⟩

abbrev OB := Option (Option Bool)
abbrev CS := OB × OB × OB × TS

def symOf (s : CS) : Sym :=
  decode3 (s.1.join.getD false) (s.2.1.join.getD false) (s.2.2.1.join.getD false)

def outBits (b : Bool) (s : CS) : List (Option Bool) :=
  (encSyms (tstep b s.2.2.2 (symOf s)).1).map some

def nextQ (b : Bool) (s : CS) : TS := (tstep b s.2.2.2 (symOf s)).2

abbrev Stmt := TM2.Stmt (fun _ : CK => Option Bool) CL CS

open TM2.Stmt

def read3 (k : CK) (q : Stmt) : Stmt :=
  pop k (fun s x => (x, s.2)) <| pop k (fun s x => (s.1, x, s.2.2)) <|
    pop k (fun s x => (s.1, s.2.1, x, s.2.2.2)) q

def childM : CL → Stmt
  | .discard => pop .inp (fun s x => (x, s.2)) <|
      branch (fun s => s.1.join.isSome) (goto fun _ => .discard) (goto fun _ => .dispatch)
  | .dispatch => peek .inp (fun s x => (x, s.2)) <|
      branch (fun s => decide (s.1 = some (some false)))
        (load (fun s => (s.1, s.2.1, s.2.2.1, .start)) <| goto fun _ => .pass0)
        (goto fun _ => .scan)
  | .pass0 => read3 .inp <|
      branch (fun s => s.1.join.isNone)
        (push .out (fun _ => none) <| goto fun _ => .move)
        (push .a (fun s => s.1.join) <| push .a (fun s => s.2.1.join) <|
          push .a (fun s => s.2.2.1.join) <| pushFrom .out (outBits false) 0 6 <|
          load (fun s => (s.1, s.2.1, s.2.2.1, nextQ false s)) <| goto fun _ => .pass0)
  | .move => pop .a (fun s x => (x, s.2)) <|
      branch (fun s => s.1.isNone)
        (load (fun s => (s.1, s.2.1, s.2.2.1, .start)) <| goto fun _ => .pass1)
        (push .b (fun s => s.1.join) <| goto fun _ => .move)
  | .pass1 => read3 .b <|
      branch (fun s => s.1.join.isNone)
        (push .out (fun _ => none) halt)
        (pushFrom .out (outBits true) 0 6 <|
          load (fun s => (s.1, s.2.1, s.2.2.1, nextQ true s)) <| goto fun _ => .pass1)
  | .scan => read3 .inp <|
      branch (fun s => s.1.join.isNone) halt
        (push .a (fun s => s.1.join) <| push .a (fun s => s.2.1.join) <|
          push .a (fun s => s.2.2.1.join) <|
          branch (fun s => decide (symOf s = .eor)) halt
            (branch (fun s => decide (symOf s = .eoh)) (goto fun _ => .check)
              (goto fun _ => .scan)))
  | .check => peek .inp (fun s x => (x, s.2)) <|
      branch (fun s => s.1.isNone) (goto fun _ => .split) halt
  | .split => pop .a (fun s x => (x, s.2)) <|
      branch (fun s => s.1.isNone) (goto fun _ => .out1)
        (push .b (fun s => s.1.join) <| push .c (fun s => s.1.join) <| goto fun _ => .split)
  | .out1 => pop .b (fun s x => (x, s.2)) <|
      branch (fun s => s.1.isNone)
        (pushFrom .out (fun _ => (scode (.mark false)).map some ++ [none]) 0 4 <|
          goto fun _ => .out2)
        (push .out (fun s => s.1.join) <| goto fun _ => .out1)
  | .out2 => pop .c (fun s x => (x, s.2)) <|
      branch (fun s => s.1.isNone)
        (pushFrom .out (fun _ => (scode (.mark true)).map some ++ [none]) 0 4 halt)
        (push .out (fun s => s.1.join) <| goto fun _ => .out2)

def cstk (i o a b c : List (Option Bool)) : CK → List (Option Bool)
  | .inp => i | .out => o | .a => a | .b => b | .c => c

@[simp] theorem cstk_update_inp (i o a b c l) :
    Function.update (cstk i o a b c) CK.inp l = cstk l o a b c := by funext k; cases k <;> rfl
@[simp] theorem cstk_update_out (i o a b c l) :
    Function.update (cstk i o a b c) CK.out l = cstk i l a b c := by funext k; cases k <;> rfl
@[simp] theorem cstk_update_a (i o a b c l) :
    Function.update (cstk i o a b c) CK.a l = cstk i o l b c := by funext k; cases k <;> rfl
@[simp] theorem cstk_update_b (i o a b c l) :
    Function.update (cstk i o a b c) CK.b l = cstk i o a l c := by funext k; cases k <;> rfl
@[simp] theorem cstk_update_c (i o a b c l) :
    Function.update (cstk i o a b c) CK.c l = cstk i o a b l := by funext k; cases k <;> rfl
@[simp] theorem cstk_inp (i o a b c) : cstk i o a b c CK.inp = i := rfl
@[simp] theorem cstk_out (i o a b c) : cstk i o a b c CK.out = o := rfl
@[simp] theorem cstk_a (i o a b c) : cstk i o a b c CK.a = a := rfl
@[simp] theorem cstk_b (i o a b c) : cstk i o a b c CK.b = b := rfl
@[simp] theorem cstk_c (i o a b c) : cstk i o a b c CK.c = c := rfl

abbrev Cfg := TM2.Cfg (fun _ : CK => Option Bool) CL CS

theorem run_discard (I : List Bool) (rest o a b c : List (Option Bool)) (v : CS) :
    run childM (I.length + 1) ⟨some .discard, v, cstk (I.map some ++ none :: rest) o a b c⟩ =
      some ⟨some .dispatch, (some none, v.2), cstk rest o a b c⟩ := by
  induction I generalizing v with
  | nil => exact run_one_of_step (by simp [TM2.step, childM, TM2.stepAux])
  | cons x I ih =>
    rw [List.length_cons, run_succ_of_step (c' := ⟨some .discard, (some (some x), v.2),
      cstk (I.map some ++ none :: rest) o a b c⟩), ih]
    simp [TM2.step, childM, TM2.stepAux]

theorem run_pass0 (syms : List Sym) (o a b c : List (Option Bool)) (v : CS) :
    ∃ v', run childM (syms.length + 1)
        ⟨some .pass0, v, cstk ((encSyms syms).map some) o a b c⟩ =
      some ⟨some .move, v', cstk [] (none :: ((encSyms (trans false v.2.2.2 syms)).map some).reverse
        ++ o) (((encSyms syms).map some).reverse ++ a) b c⟩ := by
  induction syms generalizing o a v with
  | nil =>
    exact ⟨_, run_one_of_step (by simp [TM2.step, childM, TM2.stepAux, read3]; rfl)⟩
  | cons sym rest ih =>
    obtain ⟨x1, x2, x3, hc, hd⟩ := code_decode sym
    set q := v.2.2.2
    obtain ⟨v', h⟩ := ih (((encSyms (tstep false q sym).1).map some).reverse ++ o)
      (some x3 :: some x2 :: some x1 :: a) (some (some x1), some (some x2), some (some x3),
        (tstep false q sym).2)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · congr 3
      · simp [trans_cons, q]
      · simp [hc]
    · simp only [encSyms_cons, hc, TM2.step, childM, read3, TM2.stepAux, List.cons_append,
        List.map_cons, List.head?_cons, List.tail_cons, cstk_inp, cstk_update_inp,
        Option.join, Option.isNone_some, cond_false]
      rw [stepAux_pushFrom _ _ _ _ _ _ _ (by simp [outBits]; exact
        (Nat.mul_le_mul_left 3 (length_tstep_le _ _ _)).trans (by norm_num))]
      simp [TM2.stepAux, outBits, nextQ, symOf, hd, q]

theorem run_move (l : List Bool) (o b c : List (Option Bool)) (v : CS) :
    ∃ v' : CS, v'.2.2.2 = .start ∧ run childM (l.length + 1)
        ⟨some .move, v, cstk [] o (l.map some) b c⟩ =
      some ⟨some .pass1, v', cstk [] o [] ((l.map some).reverse ++ b) c⟩ := by
  induction l generalizing b v with
  | nil =>
    exact ⟨_, rfl, run_one_of_step (by simp [TM2.step, childM, TM2.stepAux]; rfl)⟩
  | cons x l ih =>
    obtain ⟨v', hv', h⟩ := ih (some x :: b) (some (some x), v.2)
    refine ⟨v', hv', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp
    · simp [TM2.step, childM, TM2.stepAux]

theorem run_pass1 (syms : List Sym) (o a c : List (Option Bool)) (v : CS) :
    ∃ v', run childM (syms.length + 1)
        ⟨some .pass1, v, cstk [] o a ((encSyms syms).map some) c⟩ =
      some ⟨none, v', cstk [] (none :: ((encSyms (trans true v.2.2.2 syms)).map some).reverse
        ++ o) a [] c⟩ := by
  induction syms generalizing o v with
  | nil =>
    exact ⟨_, run_one_of_step (by simp [TM2.step, childM, TM2.stepAux, read3]; rfl)⟩
  | cons sym rest ih =>
    obtain ⟨x1, x2, x3, hc, hd⟩ := code_decode sym
    set q := v.2.2.2
    obtain ⟨v', h⟩ := ih (((encSyms (tstep true q sym).1).map some).reverse ++ o)
      (some (some x1), some (some x2), some (some x3), (tstep true q sym).2)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · congr 3
      simp [trans_cons, q]
    · simp only [encSyms_cons, hc, TM2.step, childM, read3, TM2.stepAux, List.cons_append,
        List.map_cons, List.head?_cons, List.tail_cons, cstk_b, cstk_update_b,
        Option.join, Option.isNone_some, cond_false]
      rw [stepAux_pushFrom _ _ _ _ _ _ _ (by simp [outBits]; exact
        (Nat.mul_le_mul_left 3 (length_tstep_le _ _ _)).trans (by norm_num))]
      simp [TM2.stepAux, outBits, nextQ, symOf, hd, q]

theorem run_scan (ms : List Bool) (rest : List Sym) (o a b c : List (Option Bool)) (v : CS) :
    ∃ v', run childM (ms.length + 1)
        ⟨some .scan, v, cstk ((encSyms (ms.map .mark ++ .eoh :: rest)).map some) o a b c⟩ =
      some ⟨some .check, v', cstk ((encSyms rest).map some) o
        (((encSyms (ms.map .mark ++ [.eoh])).map some).reverse ++ a) b c⟩ := by
  induction ms generalizing a v with
  | nil =>
    refine ⟨(some (some true), some (some true), some (some true), v.2.2.2),
      run_one_of_step ?_⟩
    simp [TM2.step, childM, TM2.stepAux, read3, ProofSyms.scode, symOf, decode3]
  | cons m ms ih =>
    obtain ⟨v', h⟩ := ih (((ProofSyms.scode (.mark m)).map some).reverse ++ a)
      (some (some true), some (some false), some (some m), v.2.2.2)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp
    · cases m <;> simp [TM2.step, childM, TM2.stepAux, read3, ProofSyms.scode, symOf, decode3]

theorem run_scan_eor (ms : List Bool) (rest : List Sym) (o a b c : List (Option Bool)) (v : CS) :
    ∃ i a' v', run childM (ms.length + 1)
        ⟨some .scan, v, cstk ((encSyms (ms.map .mark ++ .eor :: rest)).map some) o a b c⟩ =
      some ⟨none, v', cstk i o a' b c⟩ := by
  induction ms generalizing a v with
  | nil =>
    refine ⟨(encSyms rest).map some, [some false, some true, some true] ++ a,
      (some (some true), some (some true), some (some false), v.2.2.2), run_one_of_step ?_⟩
    simp [TM2.step, childM, TM2.stepAux, read3, ProofSyms.scode, symOf, decode3]
  | cons m ms ih =>
    obtain ⟨i, a', v', h⟩ := ih (((ProofSyms.scode (.mark m)).map some).reverse ++ a)
      (some (some true), some (some false), some (some m), v.2.2.2)
    refine ⟨i, a', v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    cases m <;> simp [TM2.step, childM, TM2.stepAux, read3, ProofSyms.scode, symOf, decode3]

theorem run_check_nil (o a b c : List (Option Bool)) (v : CS) :
    run childM 1 ⟨some .check, v, cstk [] o a b c⟩ =
      some ⟨some .split, (none, v.2), cstk [] o a b c⟩ :=
  run_one_of_step (by simp [TM2.step, childM, TM2.stepAux])

theorem run_check_cons (x : Option Bool) (i o a b c : List (Option Bool)) (v : CS) :
    run childM 1 ⟨some .check, v, cstk (x :: i) o a b c⟩ =
      some ⟨none, (some x, v.2), cstk (x :: i) o a b c⟩ :=
  run_one_of_step (by simp [TM2.step, childM, TM2.stepAux])

theorem run_split (l : List Bool) (o b c : List (Option Bool)) (v : CS) :
    ∃ v', run childM (l.length + 1) ⟨some .split, v, cstk [] o (l.map some) b c⟩ =
      some ⟨some .out1, v', cstk [] o [] ((l.map some).reverse ++ b) ((l.map some).reverse ++ c)⟩ := by
  induction l generalizing b c v with
  | nil => exact ⟨_, run_one_of_step (by simp [TM2.step, childM, TM2.stepAux]; rfl)⟩
  | cons x l ih =>
    obtain ⟨v', h⟩ := ih (some x :: b) (some x :: c) (some (some x), v.2)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp
    · simp [TM2.step, childM, TM2.stepAux]

theorem run_out1 (l : List Bool) (o c : List (Option Bool)) (v : CS) :
    ∃ v', run childM (l.length + 1) ⟨some .out1, v, cstk [] o [] (l.map some) c⟩ =
      some ⟨some .out2, v', cstk [] (((ProofSyms.scode (.mark false)).map some ++ [none]).reverse ++
        (l.map some).reverse ++ o) [] [] c⟩ := by
  induction l generalizing o v with
  | nil =>
    refine ⟨(none, v.2), run_one_of_step ?_⟩
    simp only [TM2.step, childM, TM2.stepAux, cstk_b, List.map_nil, List.head?_nil,
      List.tail_nil, cstk_update_b, Option.isNone_none, cond_true]
    rw [stepAux_pushFrom _ _ _ _ _ _ _ (by simp [ProofSyms.scode])]
    simp [TM2.stepAux]
  | cons x l ih =>
    obtain ⟨v', h⟩ := ih (some x :: o) (some (some x), v.2)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp
    · simp [TM2.step, childM, TM2.stepAux]

theorem run_out2 (l : List Bool) (o : List (Option Bool)) (v : CS) :
    ∃ v', run childM (l.length + 1) ⟨some .out2, v, cstk [] o [] [] (l.map some)⟩ =
      some ⟨none, v', cstk [] (((ProofSyms.scode (.mark true)).map some ++ [none]).reverse ++
        (l.map some).reverse ++ o) [] [] []⟩ := by
  induction l generalizing o v with
  | nil =>
    refine ⟨(none, v.2), run_one_of_step ?_⟩
    simp only [TM2.step, childM, TM2.stepAux, cstk_c, List.map_nil, List.head?_nil,
      List.tail_nil, cstk_update_c, Option.isNone_none, cond_true]
    rw [stepAux_pushFrom _ _ _ _ _ _ _ (by simp [ProofSyms.scode])]
    simp [TM2.stepAux]
  | cons x l ih =>
    obtain ⟨v', h⟩ := ih (some x :: o) (some (some x), v.2)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp
    · simp [TM2.step, childM, TM2.stepAux]

abbrev childTM : FinTM2 where
  K := CK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := CL
  main := .discard
  σ := CS
  initialState := (none, none, none, .start)
  m := childM

abbrev Children : TM2ComputableAux (Option Bool) (Option Bool) where
  tm := childTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem initList_Children (x : List (Option Bool)) :
    initList Children.tm (x.map Children.inputAlphabet.symm) =
      (⟨some CL.discard, ((none, none, none, .start) : CS), cstk x [] [] [] []⟩ :
        TM2.Cfg Children.tm.Γ Children.tm.Λ Children.tm.σ) := by
  rw [map_eq_self_of (⇑Children.inputAlphabet.symm) (fun _ => rfl) x]
  simp only [initList]
  congr 1
  funext k; cases k <;> rfl

theorem childM_onlyPushes (l : CL) : OnlyPushes CK.out (childM l) := by
  cases l <;> simp only [childM, read3, OnlyPushes, ne_eq, reduceCtorEq, not_false_eq_true,
    true_and, and_true, and_self]
  all_goals first
    | exact onlyPushes_pushFrom _ _ _ _ _ _ trivial
    | exact ⟨onlyPushes_pushFrom _ _ _ _ _ _ trivial, trivial⟩
    | exact ⟨trivial, onlyPushes_pushFrom _ _ _ _ _ _ trivial⟩
    | trivial

theorem code_ent_head (e : Ent) (l : List Bool) : ∃ l', ProofSyms.scode (.ent e) ++ l = false :: l' := by
  cases e <;> exact ⟨_, rfl⟩

theorem run_dispatch_ent (e : Ent) (rest : List Sym) (v : CS) :
    run childM 1 ⟨some .dispatch, v, cstk ((encSyms (.ent e :: rest)).map some) [] [] [] []⟩ =
      some ⟨some .pass0, (some (some false), v.2.1, v.2.2.1, .start),
        cstk ((encSyms (.ent e :: rest)).map some) [] [] [] []⟩ := by
  apply run_one_of_step
  obtain ⟨l', hl⟩ := code_ent_head e (encSyms rest)
  simp only [encSyms_cons, hl]
  simp [TM2.step, childM, TM2.stepAux]

theorem run_dispatch_hdr (ms : List Bool) (rest : List Sym) (v : CS) :
    run childM 1 ⟨some .dispatch, v,
        cstk ((encSyms (ms.map .mark ++ .eoh :: rest)).map some) [] [] [] []⟩ =
      some ⟨some .scan, (some (some true), v.2),
        cstk ((encSyms (ms.map .mark ++ .eoh :: rest)).map some) [] [] [] []⟩ := by
  apply run_one_of_step
  cases ms with
  | nil => simp [TM2.step, childM, TM2.stepAux, ProofSyms.scode]
  | cons m ms => cases m <;> simp [TM2.step, childM, TM2.stepAux, ProofSyms.scode]

/-- Internal balls: the machine outputs the two successor states. -/
theorem children_internal (I : List Bool) (e : Ent) (rest : List Sym) :
    ∃ T c, run childM T ⟨some CL.discard, ((none, none, none, .start) : CS),
        cstk (Problem.pairWord I (encSyms (.ent e :: rest))) [] [] [] []⟩ = some c ∧
      c.l = none ∧ T ≤ I.length + 5 * (rest.length + 1) + 5 ∧
      (c.stk CK.out).reverse =
        (passBits false (encSyms (.ent e :: rest))).map some ++ none ::
          ((passBits true (encSyms (.ent e :: rest))).map some ++ [none]) := by
  set syms : List Sym := .ent e :: rest with hsyms
  have h1 := run_discard I ((encSyms syms).map some) [] [] [] [] (none, none, none, .start)
  have h2 := run_dispatch_ent e rest (some none, none, none, .start)
  obtain ⟨v3, h3⟩ := run_pass0 syms [] [] [] [] (some (some false), none, none, .start)
  obtain ⟨v4, hv4, h4⟩ := run_move (encSyms syms).reverse
    (none :: ((encSyms (trans false .start syms)).map some).reverse ++ []) [] [] v3
  obtain ⟨v5, h5⟩ := run_pass1 syms
    (none :: ((encSyms (trans false .start syms)).map some).reverse ++ []) [] [] v4
  have h3' : run childM (syms.length + 1)
      ⟨some .pass0, (some (some false), none, none, .start), cstk ((encSyms syms).map some) [] [] [] []⟩ =
      some ⟨some .move, v3, cstk [] (none :: ((encSyms (trans false .start syms)).map some).reverse
        ++ []) (((encSyms syms).reverse).map some) [] []⟩ := by
    simpa [List.map_reverse] using h3
  have h4' : run childM ((encSyms syms).reverse.length + 1)
      ⟨some .move, v3, cstk [] (none :: ((encSyms (trans false .start syms)).map some).reverse
        ++ []) (((encSyms syms).reverse).map some) [] []⟩ =
      some ⟨some .pass1, v4, cstk [] (none :: ((encSyms (trans false .start syms)).map some).reverse
        ++ []) [] ((encSyms syms).map some) []⟩ := by
    simpa [List.map_reverse] using h4
  rw [hv4] at h5
  have hrun := run_trans (run_trans (run_trans (run_trans h1 h2) h3') h4') h5
  refine ⟨_, _, hrun, rfl, ?_, ?_⟩
  · simp [hsyms]; omega
  · simp [passBits, List.map_reverse]

/-- Balls at depth `n`: after the header row, nothing (two leaf children) or something (none). -/
theorem children_hdr (I : List Bool) (ms : List Bool) (rest : List Sym) :
    ∃ T c, run childM T ⟨some CL.discard, ((none, none, none, .start) : CS),
        cstk (Problem.pairWord I (encSyms (ms.map .mark ++ .eoh :: rest))) [] [] [] []⟩ = some c ∧
      c.l = none ∧ T ≤ I.length + 10 * (ms.length + 1) + 10 ∧
      (c.stk CK.out).reverse =
        if rest = [] then
          (encSyms (ms.map .mark ++ [.eoh, .mark false])).map some ++ none ::
            ((encSyms (ms.map .mark ++ [.eoh, .mark true])).map some ++ [none])
        else [] := by
  set syms : List Sym := ms.map .mark ++ .eoh :: rest with hsyms
  set hdr : List Bool := encSyms (ms.map .mark ++ [.eoh]) with hhdr
  have h1 := run_discard I ((encSyms syms).map some) [] [] [] [] (none, none, none, .start)
  have h2 := run_dispatch_hdr ms rest (some none, none, none, .start)
  obtain ⟨v3, h3⟩ := run_scan ms rest [] [] [] [] (some (some true), none, none, .start)
  have h12 := run_trans (run_trans h1 h2) h3
  rcases List.eq_nil_or_concat rest with hr | ⟨L, y, hr⟩
  · subst hr
    have h4 := run_check_nil [] ((hdr.map some).reverse ++ []) [] [] v3
    obtain ⟨v5, h5⟩ := run_split hdr.reverse [] [] [] (none, v3.2)
    obtain ⟨v6, h6⟩ := run_out1 hdr [] (hdr.map some) v5
    obtain ⟨v7, h7⟩ := run_out2 hdr (((ProofSyms.scode (.mark false)).map some ++ [none]).reverse ++
        (hdr.map some).reverse ++ []) v6
    have h4' : run childM 1 ⟨some .check, v3, cstk ((encSyms []).map some) []
        (((encSyms (ms.map .mark ++ [.eoh])).map some).reverse ++ []) [] []⟩ =
        some ⟨some .split, (none, v3.2), cstk [] [] (hdr.reverse.map some) [] []⟩ := by
      simpa [hhdr, List.map_reverse] using h4
    have h5' : run childM (hdr.reverse.length + 1) ⟨some .split, (none, v3.2), cstk [] []
        (hdr.reverse.map some) [] []⟩ =
        some ⟨some .out1, v5, cstk [] [] [] (hdr.map some) (hdr.map some)⟩ := by
      simpa [List.map_reverse] using h5
    have hrun := run_trans (run_trans (run_trans (run_trans h12 h4') h5') h6) h7
    refine ⟨_, _, hrun, rfl, ?_, ?_⟩
    · simp [hhdr]; omega
    · simp [hhdr, List.map_reverse, encSyms]
  · rw [List.concat_eq_append] at hr
    have hne : rest ≠ [] := by rw [hr]; simp
    rw [hr]
    have h4 := run_check_cons (some ((encSyms (L ++ [y])).head?.getD false))
      ((encSyms (L ++ [y])).map some).tail []
      ((hdr.map some).reverse ++ []) [] [] v3
    have hcons : (encSyms (L ++ [y])).map some = some ((encSyms (L ++ [y])).head?.getD false) ::
        ((encSyms (L ++ [y])).map some).tail := by
      obtain ⟨x1, x2, x3, hc, -⟩ := code_decode y
      cases L with
      | nil => simp [hc]
      | cons z L =>
        obtain ⟨z1, z2, z3, hz, -⟩ := code_decode z
        simp [hz]
    rw [← hcons] at h4
    have h4' : run childM 1 ⟨some .check, v3, cstk ((encSyms (L ++ [y])).map some) []
        (((encSyms (ms.map .mark ++ [.eoh])).map some).reverse ++ []) [] []⟩ =
        some ⟨none, _, cstk ((encSyms (L ++ [y])).map some) [] ((hdr.map some).reverse ++ []) [] []⟩ :=
      h4
    rw [hr] at h12
    have hrun := run_trans h12 h4'
    refine ⟨_, _, hrun, rfl, ?_, ?_⟩
    · simp; omega
    · simp [hne]

theorem runAt_Children (x : List (Option Bool)) (t : ℕ) :
    Problem.runAt Children.tm (x.map Children.inputAlphabet.symm) t =
      run childM t ⟨some CL.discard, ((none, none, none, .start) : CS), cstk x [] [] [] []⟩ :=
  congrArg (run childM t) (initList_Children x)

theorem itemsAt_Children (c : Cfg) :
    Problem.itemsAt Children c = Problem.outputItems (c.stk CK.out).reverse :=
  congrArg Problem.outputItems (map_eq_self_of _ (fun _ => rfl) _)

end ProofChildren
