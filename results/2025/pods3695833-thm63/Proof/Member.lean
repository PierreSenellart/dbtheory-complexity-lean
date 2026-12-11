import Proof.TMBase
import Proof.Stacks
import Proof.Schema

/-!
# The machine Member

On `(I, id)`, Member moves `I` to a work stack (reversed, so that the trailer
`false :: true^(n-1)` comes first), outputs the letters of `id` (so that the output, read as
an element, ends with `id.reverse`) while counting them on a second work stack, and then adds
`n + 1 - |id|` letters `false`, which gives the element `(id ++ 0^(n+1-|id|)).reverse` of the
ball `id`. Finally it empties its work stacks.
-/

namespace Proof

open Turing Problem

/-- Stacks of Member. -/
inductive MK | k0 | out | a | c
  deriving DecidableEq

instance : Fintype MK := ⟨⟨{.k0, .out, .a, .c}, by simp⟩, fun x => by cases x <;> simp⟩

/-- The output stack holds `Bool`, the others `Option Bool`. -/
abbrev MΓ : MK → Type
  | .out => Bool
  | .k0 => Option Bool
  | .a => Option Bool
  | .c => Option Bool

instance : Fintype (MΓ .k0) := inferInstanceAs (Fintype (Option Bool))

/-- The contents of the stacks of Member. -/
def stkM (s0 : List (Option Bool)) (so : List Bool) (sa sc : List (Option Bool)) :
    ∀ k : MK, List (MΓ k)
  | .k0 => s0 | .out => so | .a => sa | .c => sc

section
variable (s0 sa sc : List (Option Bool)) (so : List Bool)
@[simp] theorem stkM_k0 : stkM s0 so sa sc .k0 = s0 := rfl
@[simp] theorem stkM_out : stkM s0 so sa sc .out = so := rfl
@[simp] theorem stkM_a : stkM s0 so sa sc .a = sa := rfl
@[simp] theorem stkM_c : stkM s0 so sa sc .c = sc := rfl
@[simp] theorem updM_k0 (x : List (Option Bool)) :
    Function.update (stkM s0 so sa sc) MK.k0 x = stkM x so sa sc := by
  funext k; cases k <;> rfl
@[simp] theorem updM_out (x : List Bool) :
    Function.update (stkM s0 so sa sc) MK.out x = stkM s0 x sa sc := by
  funext k; cases k <;> rfl
@[simp] theorem updM_a (x : List (Option Bool)) :
    Function.update (stkM s0 so sa sc) MK.a x = stkM s0 so x sc := by
  funext k; cases k <;> rfl
@[simp] theorem updM_c (x : List (Option Bool)) :
    Function.update (stkM s0 so sa sc) MK.c x = stkM s0 so sa x := by
  funext k; cases k <;> rfl
end

/-- Labels of Member. -/
inductive ML | m1 | m2 | m3 | mc
  deriving DecidableEq

instance : Fintype ML := ⟨⟨{.m1, .m2, .m3, .mc}, by simp⟩, fun x => by cases x <;> simp⟩

/-- The single register of Member. -/
abbrev MS := Option (Option Bool)

open TM2.Stmt

/-- One unit of the count `n + 1`: decrement the counter of `id` if it is positive, and
otherwise output a letter `false`. -/
def mUnit (q : TM2.Stmt MΓ ML MS) : TM2.Stmt MΓ ML MS :=
  pop (Γ := MΓ) .a (fun _ x => x) (branch (fun s => s.isNone) (push (Γ := MΓ) .out (fun _ => false) q) q)

/-- The program of Member. -/
def memberProg : ML → TM2.Stmt MΓ ML MS
  | .m1 => pop (Γ := MΓ) .k0 (fun _ x => x)
      (branch isBit (push (Γ := MΓ) .c (fun s => s.getD none) (goto fun _ => .m1))
        (goto fun _ => .m2))
  | .m2 => pop (Γ := MΓ) .k0 (fun _ x => x)
      (branch isBit
        (push (Γ := MΓ) .out (fun s => (s.getD none).getD false)
          (push (Γ := MΓ) .a (fun s => s.getD none) (goto fun _ => .m2)))
        (goto fun _ => .m3))
  | .m3 => pop (Γ := MΓ) .c (fun _ x => x)
      (branch (fun s => decide (s = some (some true))) (mUnit (goto fun _ => .m3))
        (branch (fun s => decide (s = some (some false))) (mUnit (mUnit (goto fun _ => .mc)))
          (goto fun _ => .mc)))
  | .mc => pop (Γ := MΓ) .c (fun _ x => x)
      (branch (fun s => s.isNone)
        (pop (Γ := MΓ) .a (fun _ x => x) (branch (fun s => s.isNone) halt (goto fun _ => .mc)))
        (goto fun _ => .mc))

/-- The machine Member. -/
def memberTM : FinTM2 where
  K := MK
  k₀ := .k0
  k₁ := .out
  Γ := MΓ
  Λ := ML
  main := .m1
  σ := MS
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := memberProg

/-- Member, with its alphabets. -/
def Member : TM2ComputableAux (Option Bool) Bool where
  tm := memberTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl Bool

theorem m1_run (I : List Bool) (rest sa sc : List (Option Bool)) (so : List Bool) (v : MS) :
    Runs memberProg ⟨some .m1, v, stkM (I.map some ++ none :: rest) so sa sc⟩
      ⟨some .m2, some none, stkM rest so sa (I.reverse.map some ++ sc)⟩ (I.length + 1) := by
  induction I generalizing sc v with
  | nil => exact Runs.single (by simp [memberProg, TM2.step, TM2.stepAux])
  | cons x I ih =>
    refine Runs.step ?_ ((ih (some x :: sc) (some (some x))).cast (by simp) (by simp))
    simp [memberProg, TM2.step, TM2.stepAux]

theorem m2_run (id : List Bool) (sa sc : List (Option Bool)) (so : List Bool) (v : MS) :
    Runs memberProg ⟨some .m2, v, stkM (id.map some) so sa sc⟩
      ⟨some .m3, none, stkM [] (id.reverse ++ so) (id.reverse.map some ++ sa) sc⟩
      (id.length + 1) := by
  induction id generalizing so sa v with
  | nil => exact Runs.single (by simp [memberProg, TM2.step, TM2.stepAux])
  | cons x id ih =>
    refine Runs.step ?_ ((ih (some x :: sa) (x :: so) (some (some x))).cast (by simp) (by simp))
    simp [memberProg, TM2.step, TM2.stepAux]

theorem mUnit_step (q : TM2.Stmt MΓ ML MS) (v : MS) (s0 sa sc : List (Option Bool))
    (so : List Bool) :
    ∃ v', TM2.stepAux (mUnit q) v (stkM s0 so sa sc) =
      TM2.stepAux q v' (stkM s0 (List.replicate (1 - sa.length) false ++ so) sa.tail sc) := by
  cases sa with
  | nil => exact ⟨none, by simp [mUnit, TM2.stepAux]⟩
  | cons y sa => exact ⟨some y, by simp [mUnit, TM2.stepAux]⟩

theorem m3_run (t : ℕ) (rest sa : List (Option Bool)) (so : List Bool) (v : MS) :
    ∃ v', Runs memberProg
      ⟨some .m3, v, stkM [] so sa (List.replicate t (some true) ++ some false :: rest)⟩
      ⟨some .mc, v', stkM [] (List.replicate ((t - sa.length) + (2 - (sa.length - t))) false ++
          so) (sa.drop (t + 2)) rest⟩ (t + 1) := by
  induction t generalizing sa so v with
  | zero =>
    obtain ⟨v1, h1⟩ := mUnit_step (mUnit (TM2.Stmt.goto fun _ => .mc)) (some (some false)) []
      sa rest so
    obtain ⟨v2, h2⟩ := mUnit_step (TM2.Stmt.goto fun _ => .mc) v1 [] sa.tail rest
      (List.replicate (1 - sa.length) false ++ so)
    refine ⟨v2, Runs.single ?_⟩
    simp only [List.replicate_zero, List.nil_append, TM2.step, memberProg, TM2.stepAux,
      stkM_c, List.head?_cons, List.tail_cons, updM_c, decide_true, cond_false, cond_true,
      reduceCtorEq, decide_false]
    rw [h1, h2]
    simp only [Bool.false_eq_true, decide_false, cond_false, TM2.stepAux, Option.some.injEq]
    congr 2
    · rw [← List.append_assoc, ← List.replicate_add]
      congr 2
      simp only [List.length_tail]
      omega
    · rcases sa with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  | succ t ih =>
    obtain ⟨v1, h1⟩ := mUnit_step (TM2.Stmt.goto fun _ => .m3) (some (some true)) [] sa
      (List.replicate t (some true) ++ some false :: rest) so
    obtain ⟨v', h⟩ := ih sa.tail (List.replicate (1 - sa.length) false ++ so) v1
    refine ⟨v', Runs.step ?_ (h.cast ?_ rfl)⟩
    · simp only [List.replicate_succ, List.cons_append, TM2.step, memberProg, TM2.stepAux,
        stkM_c, List.head?_cons, List.tail_cons, updM_c, decide_true, cond_true]
      rw [h1]
      rfl
    · congr 2
      · rw [← List.append_assoc, ← List.replicate_add]
        congr 2
        simp only [List.length_tail]
        omega
      · rw [List.drop_tail]

theorem mc_run (p q : List (Option Bool)) (so : List Bool) (v : MS) :
    Runs memberProg ⟨some .mc, v, stkM [] so q p⟩ ⟨none, none, stkM [] so [] []⟩
      (p.length + q.length + 1) := by
  induction p generalizing v with
  | nil =>
    induction q generalizing v with
    | nil => exact Runs.single (by simp [memberProg, TM2.step, TM2.stepAux])
    | cons y q ih =>
      refine Runs.step ?_ (ih (some y) |>.cast rfl (by simp <;> omega))
      simp [memberProg, TM2.step, TM2.stepAux]
  | cons x p ih =>
    refine Runs.step ?_ ((ih (some x)).cast rfl (by simp <;> omega))
    simp [memberProg, TM2.step, TM2.stepAux]

/-- The run of Member on a valid formula and an ID of length at most `n + 1`. -/
theorem member_runs {n : ℕ} {cls : List Clause} (hv : Valid n cls) (id : List Bool)
    (hid : id.length ≤ n + 1) :
    ∃ T, T ≤ 4 * (encode n cls).length + 10 ∧
      Runs memberProg ⟨some .m1, none, stkM ((encode n cls).map some ++ none :: id.map some)
          [] [] []⟩
        ⟨none, none, stkM [] (List.replicate (n + 1 - id.length) false ++ id.reverse) [] []⟩
        T := by
  have hc : (encode n cls).reverse.map some =
      List.replicate (n - 1) (some true) ++ some false :: (flat cls).reverse.map some := by
    rw [encode_reverse]; simp
  have h1 := m1_run (encode n cls) (id.map some) [] [] [] none
  have h2 := m2_run id [] ((encode n cls).reverse.map some) [] (some none)
  simp only [List.append_nil] at h1 h2
  rw [hc] at h1 h2
  obtain ⟨v3, h3⟩ := m3_run (n - 1) ((flat cls).reverse.map some)
    (id.reverse.map some) id.reverse none
  have h4 := mc_run ((flat cls).reverse.map some) ((id.reverse.map some).drop (n - 1 + 2))
    (List.replicate ((n - 1 - (id.reverse.map some).length) +
      (2 - ((id.reverse.map some).length - (n - 1)))) false ++ id.reverse) v3
  have hrun := ((h1.trans h2).trans h3).trans h4
  have hlen : (encode n cls).length = (flat cls).length + n := by
    simp [encode]; have := hv.1; omega
  refine ⟨_, ?_, hrun.cast ?_ rfl⟩
  · simp only [List.length_map, List.length_reverse, List.length_drop, hlen]
    omega
  · simp only [List.length_map, List.length_reverse]
    congr 3
    congr 1
    have := hv.1
    omega

theorem member_spec {n : ℕ} {cls : List Clause} (hv : Valid n cls) (id : List Bool)
    (hid : id.length ≤ n + 1) :
    ∃ out : List (Member.tm.Γ Member.tm.k₁),
      Nonempty (TM2OutputsInTime Member.tm
        ((pairWord (encode n cls) id).map Member.inputAlphabet.symm) (some out)
        (4 * (encode n cls).length + 10)) ∧
      out.map Member.outputAlphabet = List.replicate (n + 1 - id.length) false ++ id.reverse := by
  obtain ⟨T, hT, hrun⟩ := member_runs hv id hid
  refine ⟨(List.replicate (n + 1 - id.length) false ++ id.reverse :), ⟨⟨⟨T, ?_⟩, hT⟩⟩,
    List.map_id _⟩
  have hi : initList Member.tm ((pairWord (encode n cls) id).map Member.inputAlphabet.symm) =
      (⟨some .m1, none, stkM ((encode n cls).map some ++ none :: id.map some) [] [] []⟩ :
        TM2.Cfg MΓ ML MS) := by
    refine initList_eq _ _ _ rfl rfl ?_ ?_
    · simp [Member, pairWord]; rfl
    · intro k hk; cases k <;> first | rfl | exact absurd rfl hk
  have hh : haltList Member.tm (List.replicate (n + 1 - id.length) false ++ id.reverse) =
      (⟨none, none, stkM [] (List.replicate (n + 1 - id.length) false ++ id.reverse) [] []⟩ :
        TM2.Cfg MΓ ML MS) := by
    refine haltList_eq _ _ _ rfl rfl rfl ?_
    intro k hk; cases k <;> first | rfl | exact absurd rfl hk
  show Runs memberProg _ _ T
  rw [hi, hh]
  exact hrun

end Proof
