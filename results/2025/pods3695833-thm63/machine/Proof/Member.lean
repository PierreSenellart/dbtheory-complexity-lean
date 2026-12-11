import Proof.TMBasic
import Proof.Syms

/-! # The `Member` and `Root` machines -/

namespace ProofMember
open Turing ProofTM ProofSyms

inductive MK | inp | aux | out
  deriving DecidableEq

instance : Fintype MK := ⟨{.inp, .aux, .out}, by intro x; cases x <;> simp⟩

inductive ML | discard | row | pad | rest
  deriving DecidableEq

instance : Fintype ML := ⟨{.discard, .row, .pad, .rest}, by intro x; cases x <;> simp⟩

instance : Fintype Ent := ⟨{.P, .N, .Z, .T}, by intro x; cases x <;> simp⟩

instance : Fintype Sym := ⟨{.ent .P, .ent .N, .ent .Z, .ent .T, .mark false, .mark true, .eor, .eoh},
  by intro x; rcases x with (_ | _ | _ | _) | (_ | _) | _ | _ <;> simp⟩

@[reducible] def MΓ : MK → Type
  | .out => Bool
  | _ => Option Bool

instance : Fintype (MΓ .inp) := inferInstanceAs (Fintype (Option Bool))

abbrev OB := Option (Option Bool)
abbrev MS := OB × OB × OB × Sym

def symOf (s : MS) : Sym :=
  decode3 (s.1.join.getD false) (s.2.1.join.getD false) (s.2.2.1.join.getD false)

def initS : MS := (none, none, none, .eoh)

abbrev Stmt := TM2.Stmt MΓ ML MS

open TM2.Stmt

def read3 (q : Stmt) : Stmt :=
  pop (Γ := MΓ) MK.inp (fun s x => (x, s.2)) <| pop (Γ := MΓ) MK.inp (fun s x => (s.1, x, s.2.2)) <|
    pop (Γ := MΓ) MK.inp (fun s x => (s.1, s.2.1, x, s.2.2.2)) q

def memM : ML → Stmt
  | .discard => pop (Γ := MΓ) MK.inp (fun s x => (x, s.2)) <|
      branch (fun s => s.1.join.isSome) (goto fun _ => .discard) (goto fun _ => .row)
  | .row => read3 <|
      branch (fun s => s.1.join.isNone) (goto fun _ => .pad)
        (branch (fun s => isEnt (symOf s))
          (push (Γ := MΓ) MK.aux (fun _ => some false) <| goto fun _ => .row)
          (branch (fun s => isMark (symOf s))
            (push (Γ := MΓ) MK.out (fun s => markBit (symOf s)) <| goto fun _ => .row)
            (load (fun s => (s.1, s.2.1, s.2.2.1, symOf s)) <| goto fun _ => .pad)))
  | .pad => pop (Γ := MΓ) MK.aux (fun s x => (x, s.2)) <|
      branch (fun s => s.1.isNone) (goto fun _ => .rest)
        (push (Γ := MΓ) MK.out (fun _ => false) <| goto fun _ => .pad)
  | .rest => read3 <|
      branch (fun s => s.1.join.isNone)
        (push (Γ := MΓ) MK.out (fun s => decide (s.2.2.2 = .mark true)) <|
          load (fun _ => initS) halt)
        (load (fun s => (s.1, s.2.1, s.2.2.1, symOf s)) <| goto fun _ => .rest)

def mstk (i a : List (Option Bool)) (o : List Bool) : ∀ k, List (MΓ k)
  | .inp => i | .aux => a | .out => o

@[simp] theorem mstk_update_inp (i a o l) :
    Function.update (mstk i a o) MK.inp l = mstk l a o := by funext k; cases k <;> rfl
@[simp] theorem mstk_update_aux (i a o l) :
    Function.update (mstk i a o) MK.aux l = mstk i l o := by funext k; cases k <;> rfl
@[simp] theorem mstk_update_out (i a o l) :
    Function.update (mstk i a o) MK.out l = mstk i a l := by funext k; cases k <;> rfl
@[simp] theorem mstk_inp (i a o) : mstk i a o MK.inp = i := rfl
@[simp] theorem mstk_aux (i a o) : mstk i a o MK.aux = a := rfl
@[simp] theorem mstk_out (i a o) : mstk i a o MK.out = o := rfl

theorem run_discard (I : List Bool) (rest a : List (Option Bool)) (o : List Bool) (v : MS) :
    run memM (I.length + 1) ⟨some .discard, v, mstk (I.map some ++ none :: rest) a o⟩ =
      some ⟨some .row, (some none, v.2), mstk rest a o⟩ := by
  induction I generalizing v with
  | nil => exact run_one_of_step (by simp [TM2.step, memM, TM2.stepAux])
  | cons x I ih =>
    rw [List.length_cons, run_succ_of_step (c' := ⟨some .discard, (some (some x), v.2),
      mstk (I.map some ++ none :: rest) a o⟩), ih]
    simp [TM2.step, memM, TM2.stepAux]

theorem run_row_ents (es : List Ent) (rest : List Sym) (a : List (Option Bool)) (o : List Bool)
    (v : MS) : ∃ v', run memM es.length ⟨some .row, v, mstk ((encSyms (es.map .ent ++ rest)).map some) a o⟩ =
      some ⟨some .row, v', mstk ((encSyms rest).map some) (List.replicate es.length (some false) ++ a) o⟩ := by
  induction es generalizing a v with
  | nil => exact ⟨v, by simp⟩
  | cons e es ih =>
    obtain ⟨x1, x2, x3, hc, hd⟩ := code_decode (.ent e)
    obtain ⟨v', h⟩ := ih (some false :: a) (some (some x1), some (some x2), some (some x3), v.2.2.2)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp [List.replicate_succ']
    · simp only [List.map_cons, List.cons_append, encSyms_cons, hc]
      simp [TM2.step, memM, TM2.stepAux, read3, symOf, hd, isEnt]

theorem run_row_marks (ms : List Bool) (rest : List Sym) (a : List (Option Bool)) (o : List Bool)
    (v : MS) : ∃ v', run memM ms.length ⟨some .row, v, mstk ((encSyms (ms.map .mark ++ rest)).map some) a o⟩ =
      some ⟨some .row, v', mstk ((encSyms rest).map some) a (ms.reverse ++ o)⟩ := by
  induction ms generalizing o v with
  | nil => exact ⟨v, by simp⟩
  | cons m ms ih =>
    obtain ⟨x1, x2, x3, hc, hd⟩ := code_decode (.mark m)
    obtain ⟨v', h⟩ := ih (m :: o) (some (some x1), some (some x2), some (some x3), v.2.2.2)
    refine ⟨v', ?_⟩
    rw [List.length_cons, run_succ_of_step, h]
    · simp
    · simp only [List.map_cons, List.cons_append, encSyms_cons, hc]
      simp [TM2.step, memM, TM2.stepAux, read3, symOf, hd, isEnt, isMark, markBit]

theorem run_row_term (t : Sym) (ht : isTerm t = true) (rest : List Sym) (a : List (Option Bool))
    (o : List Bool) (v : MS) : ∃ x1 x2 x3,
    run memM 1 ⟨some .row, v, mstk ((encSyms (t :: rest)).map some) a o⟩ =
      some ⟨some .pad, (x1, x2, x3, t), mstk ((encSyms rest).map some) a o⟩ := by
  obtain ⟨x1, x2, x3, hc, hd⟩ := code_decode t
  refine ⟨some (some x1), some (some x2), some (some x3), run_one_of_step ?_⟩
  simp only [encSyms_cons, hc]
  have h1 : isEnt t = false := by cases t <;> simp_all [isTerm, isEnt]
  have h2 : isMark t = false := by cases t <;> simp_all [isTerm, isMark]
  simp [TM2.step, memM, TM2.stepAux, read3, symOf, hd, h1, h2]

theorem run_pad (i : List (Option Bool)) (k : ℕ) (o : List Bool) (v : MS) :
    run memM (k + 1) ⟨some .pad, v, mstk i (List.replicate k (some false)) o⟩ =
      some ⟨some .rest, (none, v.2), mstk i [] (List.replicate k false ++ o)⟩ := by
  induction k generalizing o v with
  | zero => exact run_one_of_step (by simp [TM2.step, memM, TM2.stepAux])
  | succ k ih =>
    rw [run_succ_of_step (c' := ⟨some .pad, (some (some false), v.2),
      mstk i (List.replicate k (some false)) (false :: o)⟩), ih]
    · simp [List.replicate_succ']
    · simp [TM2.step, memM, TM2.stepAux, List.replicate_succ]

theorem run_rest (syms : List Sym) (o : List Bool) (v : MS) :
    run memM (syms.length + 1) ⟨some .rest, v, mstk ((encSyms syms).map some) [] o⟩ =
      some ⟨none, initS, mstk [] [] (decide (syms.getLastD v.2.2.2 = .mark true) :: o)⟩ := by
  induction syms generalizing v with
  | nil => exact run_one_of_step (by simp [TM2.step, memM, TM2.stepAux, read3])
  | cons s syms ih =>
    obtain ⟨x1, x2, x3, hc, hd⟩ := code_decode s
    rw [List.length_cons, run_succ_of_step (c' := ⟨some .rest, (some (some x1), some (some x2),
      some (some x3), s), mstk ((encSyms syms).map some) [] o⟩), ih]
    · cases syms with
      | nil => simp
      | cons y ys => simp [List.getLast?_cons]
    · simp only [encSyms_cons, hc]
      simp [TM2.step, memM, TM2.stepAux, read3, symOf, hd]

abbrev memTM : FinTM2 where
  K := MK
  k₀ := .inp
  k₁ := .out
  Γ := MΓ
  Λ := ML
  main := .discard
  σ := MS
  initialState := initS
  m := memM

abbrev Member : TM2ComputableAux (Option Bool) Bool where
  tm := memTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem initList_Member (x : List (Option Bool)) :
    initList Member.tm (x.map Member.inputAlphabet.symm) =
      (⟨some ML.discard, initS, mstk x [] []⟩ : TM2.Cfg Member.tm.Γ Member.tm.Λ Member.tm.σ) := by
  rw [map_eq_self_of (⇑Member.inputAlphabet.symm) (fun _ => rfl) x]
  simp only [initList]
  congr 1
  funext k; cases k <;> rfl

theorem haltList_Member (x : List Bool) :
    haltList Member.tm x =
      (⟨none, initS, mstk [] [] x⟩ : TM2.Cfg Member.tm.Γ Member.tm.Λ Member.tm.σ) := by
  simp only [haltList]
  congr 1
  funext k; cases k <;> rfl

/-- `Member` on a state word whose first row is `es`, `ms`, `t`. -/
theorem member_run (I : List Bool) (es : List Ent) (ms : List Bool) (t : Sym) (ht : isTerm t = true)
    (rest : List Sym) :
    ∃ out : List (Member.tm.Γ Member.tm.k₁),
      Nonempty (TM2OutputsInTime Member.tm
        ((Problem.pairWord I (encSyms (es.map .ent ++ ms.map .mark ++ t :: rest))).map
          Member.inputAlphabet.symm) (some out)
        (I.length + 2 * es.length + ms.length + rest.length + 5)) ∧
      out.map Member.outputAlphabet =
        (ms ++ List.replicate es.length false ++ [decide (rest.getLastD t = .mark true)]).reverse := by
  have h1 := run_discard I ((encSyms (es.map .ent ++ ms.map .mark ++ t :: rest)).map some) [] []
    initS
  obtain ⟨v2, h2⟩ := run_row_ents es (ms.map .mark ++ t :: rest) [] [] (some none, initS.2)
  simp only [List.append_nil] at h2
  obtain ⟨v3, h3⟩ := run_row_marks ms (t :: rest) (List.replicate es.length (some false)) [] v2
  simp only [List.append_nil] at h3
  obtain ⟨x1, x2, x3, h4⟩ := run_row_term t ht rest (List.replicate es.length (some false))
    ms.reverse v3
  have h5 := run_pad ((encSyms rest).map some) es.length ms.reverse (x1, x2, x3, t)
  have h6 := run_rest rest (List.replicate es.length false ++ ms.reverse) (none, x2, x3, t)
  have h1' : run memM (I.length + 1) ⟨some .discard, initS,
      mstk ((Problem.pairWord I (encSyms (es.map .ent ++ ms.map .mark ++ t :: rest)))) [] []⟩ =
      some ⟨some .row, (some none, initS.2),
        mstk ((encSyms (es.map .ent ++ (ms.map .mark ++ t :: rest))).map some) [] []⟩ := by
    simpa [Problem.pairWord] using h1
  have hrun := run_trans (run_trans (run_trans (run_trans (run_trans h1' h2) h3) h4) h5) h6
  refine ⟨decide (rest.getLastD t = .mark true) :: (List.replicate es.length false ++
    ms.reverse), outputsInTime_of_run' _ _ (initList_Member _) (haltList_Member _) hrun ?_, ?_⟩
  · omega
  · simp

/-- The `Root` machine: the identity (halts immediately; the input is the output). -/
abbrev rootTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => TM2.Stmt.halt

abbrev Root : TM2ComputableAux Bool Bool where
  tm := rootTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem root_run (I : List Bool) :
    Nonempty (TM2OutputsInTime Root.tm (I.map Root.inputAlphabet.symm) (some I) 1) :=
  ⟨⟨⟨1, by
    rw [map_eq_self_of (⇑Root.inputAlphabet.symm) (fun _ => rfl) I]
    rfl⟩, le_rfl⟩⟩

theorem root_out (I : List Bool) : I.map Root.outputAlphabet = I :=
  map_eq_self_of _ (fun _ => rfl) I

end ProofMember
