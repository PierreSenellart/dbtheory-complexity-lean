import Proof.Stacks
import Proof.Schema

/-!
# The machine Children

On `(I, id)` with `I` the word of a CNF formula `φ` with `n` variables:

* `s1` moves `I` to the stack `c`, reversed, so that the trailer `false :: true^(n-1)` comes
  first;
* `s2` outputs the letters of `id` (without an end marker), copies them to the stack `a`,
  and compares `|id|` with `n` using the trailer;
* if `|id| < n`, the children are `id ++ [false]` and `id ++ [true]`, output by `o1`–`o3`;
* if `|id| = n`, `chk`, `e` and `r` evaluate `φ` on the assignment `id`, clause by clause
  (two passes per clause, one for the negative and one for the positive occurrences,
  restoring the assignment from `b` to `a` after each pass); if `id` is a model, its two
  children `id ++ [false]` and `id ++ [true]` are output, and otherwise nothing is;
* if `|id| > n`, nothing is output.

The output stack is never popped, and the machine always halts within a number of steps
linear in `|I|`, which gives the polynomial delay.
-/

namespace Proof

open Turing Problem

/-- Labels of Children. -/
inductive CL | s1 | s2 | chk | e | r | o1 | o2 | o3
  deriving DecidableEq

instance : Fintype CL :=
  ⟨⟨{.s1, .s2, .chk, .e, .r, .o1, .o2, .o3}, by simp⟩, fun x => by cases x <;> simp⟩

/-- States of Children: two registers, the satisfaction flag of the current clause and the
polarity of the current pass. -/
structure CS where
  r1 : Option (Option Bool)
  r2 : Option (Option Bool)
  sat : Bool
  pol : Bool
  deriving DecidableEq, Fintype

/-- The literal read in the current pass is true. -/
def lit (s : CS) : Bool :=
  match s.r1, s.r2 with
  | some (some x), some (some y) => y && (if s.pol then x else !x)
  | _, _ => false

@[simp] theorem lit_bits (x y a p : Bool) :
    lit ⟨some (some x), some (some y), a, p⟩ = (y && if p then x else !x) := rfl

open TM2.Stmt

/-- The program of Children. -/
def chProg : CL → TM2.Stmt Γ5 CL CS
  | .s1 => pop .k0 (fun s x => {s with r1 := x})
      (branch (fun s => isBit s.r1) (push .c (fun s => s.r1.getD none) (goto fun _ => .s1))
        (goto fun _ => .s2))
  | .s2 => pop .k0 (fun s x => {s with r1 := x})
      (branch (fun s => isBit s.r1)
        (pop .c (fun s x => {s with r2 := x})
          (branch (fun s => decide (s.r2 = some (some true)))
            (push .out (fun s => s.r1.getD none) (push .a (fun s => s.r1.getD none)
              (goto fun _ => .s2)))
            (branch (fun s => decide (s.r2 = some (some false)))
              (push .out (fun s => s.r1.getD none) (push .a (fun s => s.r1.getD none)
                (pop .k0 (fun s x => {s with r1 := x})
                  (branch (fun s => s.r1.isNone) (goto fun _ => .chk) halt))))
              halt)))
        (goto fun _ => .o1))
  | .chk => peek .c (fun s x => {s with r2 := x})
      (branch (fun s => s.r2.isNone) (goto fun _ => .o1)
        (load (fun s => {s with sat := false, pol := false}) (goto fun _ => .e)))
  | .e => pop .a (fun s x => {s with r1 := x})
      (branch (fun s => s.r1.isNone) (goto fun _ => .r)
        (pop .c (fun s x => {s with r2 := x})
          (push .b (fun s => s.r1.getD none)
            (load (fun s => {s with sat := s.sat || lit s}) (goto fun _ => .e)))))
  | .r => pop .b (fun s x => {s with r1 := x})
      (branch (fun s => s.r1.isNone)
        (branch (fun s => s.pol) (branch (fun s => s.sat) (goto fun _ => .chk) halt)
          (load (fun s => {s with pol := true}) (goto fun _ => .e)))
        (push .a (fun s => s.r1.getD none) (goto fun _ => .r)))
  | .o1 => push .out (fun _ => some false) (push .out (fun _ => none) (goto fun _ => .o2))
  | .o2 => pop .a (fun s x => {s with r1 := x})
      (branch (fun s => s.r1.isNone) (goto fun _ => .o3)
        (push .b (fun s => s.r1.getD none) (goto fun _ => .o2)))
  | .o3 => pop .b (fun s x => {s with r1 := x})
      (branch (fun s => s.r1.isNone)
        (push .out (fun _ => some true) (push .out (fun _ => none) halt))
        (push .out (fun s => s.r1.getD none) (goto fun _ => .o3)))

/-- The machine Children. -/
def chTM : FinTM2 where
  K := K5
  k₀ := .k0
  k₁ := .out
  Γ := Γ5
  Λ := CL
  main := .s1
  σ := CS
  initialState := ⟨none, none, false, false⟩
  m := chProg

/-- Children, with its alphabets. -/
def Children : TM2ComputableAux (Option Bool) (Option Bool) where
  tm := chTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

/-- A configuration of Children. -/
abbrev ccfg (l : Option CL) (v : CS) (s0 so sa sb sc : List (Option Bool)) :
    TM2.Cfg Γ5 CL CS :=
  ⟨l, v, stk5 s0 so sa sb sc⟩

/-! ### Reading the input -/

theorem s1_run (I : List Bool) (rest so sa sb sc : List (Option Bool)) (v : CS) :
    Runs chProg (ccfg (some .s1) v (I.map some ++ none :: rest) so sa sb sc)
      (ccfg (some .s2) {v with r1 := some none} rest so sa sb (I.reverse.map some ++ sc))
      (I.length + 1) := by
  induction I generalizing sc v with
  | nil => exact Runs.single (by simp [chProg, TM2.step, TM2.stepAux])
  | cons x I ih =>
    refine Runs.step ?_ ((ih (some x :: sc) {v with r1 := some (some x)}).cast (by simp)
      (by simp))
    simp [chProg, TM2.step, TM2.stepAux]

theorem s2_run (pre rest : List Bool) (t : ℕ) (ht : pre.length ≤ t) (C so sa sb : List (Option Bool))
    (v : CS) :
    ∃ v', Runs chProg
      (ccfg (some .s2) v ((pre ++ rest).map some) so sa sb
        (List.replicate t (some true) ++ C))
      (ccfg (some .s2) v' (rest.map some) (pre.reverse.map some ++ so)
        (pre.reverse.map some ++ sa) sb (List.replicate (t - pre.length) (some true) ++ C))
      pre.length := by
  induction pre generalizing t so sa v with
  | nil => exact ⟨v, by simpa using Runs.refl⟩
  | cons x pre ih =>
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp at ht; omega⟩
    obtain ⟨v', h⟩ := ih t (by simp at ht; omega) (some x :: so) (some x :: sa)
      {v with r1 := some (some x), r2 := some (some true)}
    refine ⟨v', Runs.step ?_ (h.cast (by simp) (by simp))⟩
    simp [chProg, TM2.step, TM2.stepAux, List.replicate_succ]

theorem s2_lt (so sa sb sc : List (Option Bool)) (v : CS) :
    Runs chProg (ccfg (some .s2) v [] so sa sb sc)
      (ccfg (some .o1) {v with r1 := none} [] so sa sb sc) 1 :=
  Runs.single (by simp [chProg, TM2.step, TM2.stepAux])

theorem s2_eq (x : Bool) (so sa sb C : List (Option Bool)) (v : CS) :
    Runs chProg (ccfg (some .s2) v [some x] so sa sb (some false :: C))
      (ccfg (some .chk) {v with r1 := none, r2 := some (some false)} [] (some x :: so)
        (some x :: sa) sb C) 1 :=
  Runs.single (by simp [chProg, TM2.step, TM2.stepAux])

theorem s2_gt (x y : Bool) (rest so sa sb C : List (Option Bool)) (v : CS) :
    Runs chProg (ccfg (some .s2) v (some x :: some y :: rest) so sa sb (some false :: C))
      (ccfg none {v with r1 := some (some y), r2 := some (some false)} rest (some x :: so)
        (some x :: sa) sb C) 1 :=
  Runs.single (by simp [chProg, TM2.step, TM2.stepAux])

/-! ### Evaluation -/

/-- Some literal read in a pass of polarity `pol` over the occurrences `ys` and the
assignment `xs` is true. -/
def anyLit (pol : Bool) (ys xs : List Bool) : Bool :=
  (List.zipWith (fun y x => y && (if pol then x else !x)) ys xs).any id

theorem e_pass (xs ys : List Bool) (h : ys.length = xs.length) (C so sb : List (Option Bool))
    (v : CS) :
    ∃ v', v'.sat = (v.sat || anyLit v.pol ys xs) ∧ v'.pol = v.pol ∧
      Runs chProg (ccfg (some .e) v [] so (xs.map some) sb (ys.map some ++ C))
        (ccfg (some .r) v' [] so [] (xs.reverse.map some ++ sb) C) (xs.length + 1) := by
  induction xs generalizing ys sb v with
  | nil =>
    rw [List.length_eq_zero_iff.mp h]
    exact ⟨{v with r1 := none}, by simp [anyLit], rfl,
      Runs.single (by simp [chProg, TM2.step, TM2.stepAux])⟩
  | cons x xs ih =>
    obtain ⟨y, ys, rfl⟩ : ∃ y ys', ys = y :: ys' := by
      cases ys with
      | nil => simp at h
      | cons y ys => exact ⟨y, ys, rfl⟩
    simp only [List.length_cons, add_left_inj] at h
    obtain ⟨v', h1, h2, hr⟩ := ih ys h (some x :: sb)
      ⟨some (some x), some (some y), v.sat || (y && if v.pol then x else !x), v.pol⟩
    refine ⟨v', ?_, h2, Runs.step ?_ (hr.cast (by simp) (by simp))⟩
    · rw [h1]
      simp only [lit, anyLit, List.zipWith_cons_cons, List.any_cons, id, Bool.or_assoc]
    · simp [chProg, TM2.step, TM2.stepAux]

theorem r_pour (ws : List Bool) (so sa C : List (Option Bool)) (v : CS) :
    ∃ v', v'.sat = v.sat ∧ v'.pol = v.pol ∧
      Runs chProg (ccfg (some .r) v [] so sa (ws.map some) C)
        (ccfg (some .r) v' [] so (ws.reverse.map some ++ sa) [] C) ws.length := by
  induction ws generalizing sa v with
  | nil => exact ⟨v, rfl, rfl, by simpa using Runs.refl⟩
  | cons w ws ih =>
    obtain ⟨v', h1, h2, hr⟩ := ih (some w :: sa) {v with r1 := some (some w)}
    refine ⟨v', h1, h2, Runs.step ?_ (hr.cast (by simp) (by simp))⟩
    simp [chProg, TM2.step, TM2.stepAux]

theorem r_end_neg (so sa C : List (Option Bool)) (v : CS) (hp : v.pol = false) :
    Runs chProg (ccfg (some .r) v [] so sa [] C)
      (ccfg (some .e) {v with r1 := none, pol := true} [] so sa [] C) 1 :=
  Runs.single (by simp [chProg, TM2.step, TM2.stepAux, hp])

theorem r_end_pos (so sa C : List (Option Bool)) (v : CS) (hp : v.pol = true) :
    Runs chProg (ccfg (some .r) v [] so sa [] C)
      (ccfg (if v.sat then some .chk else none) {v with r1 := none} [] so sa [] C) 1 := by
  apply Runs.single
  cases h : v.sat <;> simp [chProg, TM2.step, TM2.stepAux, hp, h]

/-- The value computed for a clause, given as its reversed negative and positive
occurrences. -/
def clauseVal (c2r c1r xs : List Bool) : Bool := anyLit false c2r xs || anyLit true c1r xs

theorem clause_run (xs c2r c1r : List Bool) (h2 : c2r.length = xs.length)
    (h1 : c1r.length = xs.length) (hn : 1 ≤ xs.length) (C so : List (Option Bool)) (v : CS) :
    ∃ v', Runs chProg (ccfg (some .chk) v [] so (xs.map some) [] (c2r.map some ++ c1r.map some ++ C))
      (ccfg (if clauseVal c2r c1r xs then some .chk else none) v' [] so (xs.map some) [] C)
      (4 * xs.length + 5) := by
  obtain ⟨y, c2', rfl⟩ : ∃ y c2', c2r = y :: c2' := by
    cases c2r with
    | nil => simp at h2; omega
    | cons y c2' => exact ⟨y, c2', rfl⟩
  have hchk : Runs chProg (ccfg (some .chk) v [] so (xs.map some) []
        ((y :: c2').map some ++ c1r.map some ++ C))
      (ccfg (some .e) {v with r2 := some (some y), sat := false, pol := false} [] so
        (xs.map some) [] ((y :: c2').map some ++ (c1r.map some ++ C))) 1 :=
    Runs.single (by simp [chProg, TM2.step, TM2.stepAux])
  obtain ⟨va, ha1, ha2, ha⟩ := e_pass xs (y :: c2') h2 (c1r.map some ++ C) so []
    {v with r2 := some (some y), sat := false, pol := false}
  obtain ⟨vb, hb1, hb2, hb⟩ := r_pour xs.reverse so [] (c1r.map some ++ C) va
  simp only [List.append_nil, List.reverse_reverse] at ha hb
  have hc := r_end_neg so (xs.map some) (c1r.map some ++ C) vb (by rw [hb2, ha2])
  obtain ⟨vd, hd1, hd2, hd⟩ := e_pass xs c1r h1 C so [] {vb with r1 := none, pol := true}
  obtain ⟨ve, he1, he2, he⟩ := r_pour xs.reverse so [] C vd
  simp only [List.append_nil, List.reverse_reverse] at hd he
  have hf := r_end_pos so (xs.map some) C ve (by rw [he2, hd2])
  have hsat : ve.sat = clauseVal (y :: c2') c1r xs := by
    rw [he1, hd1]
    simp [clauseVal, hb1, ha1]
  rw [hsat] at hf
  refine ⟨_, ((((((hchk.trans ha).trans hb).trans hc).trans hd).trans he).trans hf).of_eq ?_⟩
  simp only [List.length_reverse]
  ring

/-- All clauses (given in processing order, as pairs of reversed occurrence words) are
satisfied. -/
def allVal (L : List (List Bool × List Bool)) (xs : List Bool) : Bool :=
  L.all (fun p => clauseVal p.1 p.2 xs)

/-- The stack of the clauses, in processing order. -/
def clauseStack (L : List (List Bool × List Bool)) : List (Option Bool) :=
  L.flatMap (fun p => p.1.map some ++ p.2.map some)

theorem eval_run (xs : List Bool) (hn : 1 ≤ xs.length) (L : List (List Bool × List Bool))
    (hL : ∀ p ∈ L, p.1.length = xs.length ∧ p.2.length = xs.length) (so : List (Option Bool))
    (v : CS) :
    ∃ v' C' T, T ≤ L.length * (4 * xs.length + 5) + 1 ∧
      Runs chProg (ccfg (some .chk) v [] so (xs.map some) [] (clauseStack L))
        (ccfg (if allVal L xs then some .o1 else none) v' [] so (xs.map some) [] C') T := by
  induction L generalizing v with
  | nil =>
    refine ⟨{v with r2 := none}, [], 1, by simp, Runs.single ?_⟩
    simp [chProg, TM2.step, TM2.stepAux, clauseStack, allVal]
  | cons p L ih =>
    have hp := hL p (by simp)
    obtain ⟨v1, h1⟩ := clause_run xs p.1 p.2 hp.1 hp.2 hn (clauseStack L) so v
    have hst : clauseStack (p :: L) = p.1.map some ++ p.2.map some ++ clauseStack L := by
      simp [clauseStack]
    by_cases hc : clauseVal p.1 p.2 xs
    · rw [if_pos hc] at h1
      obtain ⟨v', C', T, hT, h⟩ := ih (fun q hq => hL q (by simp [hq])) v1
      refine ⟨v', C', _, ?_, (h1.trans h).cast ?_ rfl⟩
      · simp only [List.length_cons]; nlinarith
      · simp only [allVal, List.all_cons, hc, Bool.true_and]
        rfl
    · rw [if_neg hc] at h1
      refine ⟨v1, clauseStack L, _, ?_, h1.cast ?_ rfl⟩
      · simp only [List.length_cons]; nlinarith
      · simp only [allVal, List.all_cons, Bool.not_eq_true] at hc ⊢
        simp [hc]

/-! ### Output -/

theorem o2_run (xs : List Bool) (so sb sc : List (Option Bool)) (v : CS) :
    ∃ v', Runs chProg (ccfg (some .o2) v [] so (xs.map some) sb sc)
      (ccfg (some .o3) v' [] so [] (xs.reverse.map some ++ sb) sc) (xs.length + 1) := by
  induction xs generalizing sb v with
  | nil => exact ⟨{v with r1 := none}, Runs.single (by simp [chProg, TM2.step, TM2.stepAux])⟩
  | cons x xs ih =>
    obtain ⟨v', h⟩ := ih (some x :: sb) {v with r1 := some (some x)}
    refine ⟨v', Runs.step ?_ (h.cast (by simp) (by simp))⟩
    simp [chProg, TM2.step, TM2.stepAux]

theorem o3_run (xs : List Bool) (so sc : List (Option Bool)) (v : CS) :
    ∃ v', Runs chProg (ccfg (some .o3) v [] so [] (xs.map some) sc)
      (ccfg none v' [] (none :: some true :: xs.reverse.map some ++ so) [] [] sc)
      (xs.length + 1) := by
  induction xs generalizing so v with
  | nil => exact ⟨{v with r1 := none}, Runs.single (by simp [chProg, TM2.step, TM2.stepAux])⟩
  | cons x xs ih =>
    obtain ⟨v', h⟩ := ih (some x :: so) {v with r1 := some (some x)}
    refine ⟨v', Runs.step ?_ (h.cast (by simp) (by simp))⟩
    simp [chProg, TM2.step, TM2.stepAux]

theorem out_run (xs : List Bool) (so sc : List (Option Bool)) (v : CS) :
    ∃ v', Runs chProg (ccfg (some .o1) v [] so (xs.map some) [] sc)
      (ccfg none v' [] (none :: some true :: xs.map some ++ none :: some false :: so) [] [] sc)
      (2 * xs.length + 3) := by
  have h1 : Runs chProg (ccfg (some .o1) v [] so (xs.map some) [] sc)
      (ccfg (some .o2) v [] (none :: some false :: so) (xs.map some) [] sc) 1 :=
    Runs.single (by simp [chProg, TM2.step, TM2.stepAux])
  obtain ⟨v2, h2⟩ := o2_run xs (none :: some false :: so) [] sc v
  obtain ⟨v3, h3⟩ := o3_run xs.reverse (none :: some false :: so) sc v2
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
  exact ⟨v3, ((h1.trans h2).trans h3).of_eq (by ring)⟩

/-! ### The whole run -/

/-- The clauses in processing order. -/
def procOrder (cls : List Clause) : List (List Bool × List Bool) :=
  cls.reverse.map (fun c => (c.2.reverse, c.1.reverse))

theorem clauseStack_procOrder (cls : List Clause) :
    clauseStack (procOrder cls) = (flat cls).reverse.map some := by
  induction cls with
  | nil => rfl
  | cons c cls ih =>
    simp only [procOrder, clauseStack, flat, List.reverse_cons, List.map_append,
      List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_cons, List.reverse_append] at ih ⊢
    rw [ih]

theorem all_congr' {l : List Clause} {f g : Clause → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun x hx => by rw [h x hx]

theorem allVal_procOrder {n : ℕ} {cls : List Clause} (hv : Valid n cls) {α : List Bool}
    (hα : α.length = n) : allVal (procOrder cls) α.reverse = modelB cls α := by
  simp only [allVal, procOrder, List.all_map, List.all_reverse, modelB]
  apply all_congr'
  intro c hc
  have h := hv.2 c hc
  simp only [Function.comp, clauseVal, anyLit, clauseSat]
  rw [← List.reverse_zipWith (by rw [h.2, hα]), ← List.reverse_zipWith (by rw [h.1, hα]),
    List.any_reverse, List.any_reverse, Bool.or_comm]
  simp

theorem flat_length {n : ℕ} {cls : List Clause} (hv : Valid n cls) :
    (flat cls).length = 2 * n * cls.length := by
  have : ∀ l : List Clause, (∀ c ∈ l, c.1.length = n ∧ c.2.length = n) →
      (flat l).length = 2 * n * l.length := by
    intro l hl
    induction l with
    | nil => simp [flat]
    | cons c l ih =>
      have h := hl c (by simp)
      have := ih (fun x hx => hl x (by simp [hx]))
      simp only [flat, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
      rw [this, h.1, h.2]; ring
  exact this cls hv.2

/-- The initial configuration of Children. -/
abbrev chInit (I id : List Bool) : TM2.Cfg Γ5 CL CS :=
  ccfg (some .s1) ⟨none, none, false, false⟩ (I.map some ++ none :: id.map some) [] [] [] []

/-- The run of Children on a valid formula and an ID of length at most `n + 1`. -/
theorem children_run {n : ℕ} {cls : List Clause} (hv : Valid n cls) (id : List Bool)
    (hid : id.length ≤ n + 1) :
    ∃ T v so sa sb sc, T ≤ 20 * (encode n cls).length + 20 ∧
      Runs chProg (chInit (encode n cls) id) (ccfg none v [] so sa sb sc) T ∧
      outputItems so.reverse = childrenOut n cls id := by
  have hn := hv.1
  have hC : (encode n cls).reverse.map some =
      List.replicate (n - 1) (some true) ++ some false :: clauseStack (procOrder cls) := by
    rw [encode_reverse, clauseStack_procOrder]; simp
  have hlen : (encode n cls).length = 2 * n * cls.length + n := by
    simp [encode, flat_length hv]; omega
  have hpo : (procOrder cls).length = cls.length := by simp [procOrder]
  have h1 := s1_run (encode n cls) (id.map some) [] [] [] [] ⟨none, none, false, false⟩
  simp only [List.append_nil] at h1
  rw [hC] at h1
  have hout : ∀ xs : List Bool, outputItems
      (none :: some true :: xs.reverse.map some ++ none :: some false :: xs.reverse.map some).reverse
        = [xs ++ [false], xs ++ [true]] := by
    intro xs
    have := outputItems_two (xs ++ [false]) (xs ++ [true])
    simpa using this
  rcases Nat.lt_or_ge id.length n with hlt | hge
  · -- `|id| < n`: two children, no evaluation
    obtain ⟨v2, h2⟩ := s2_run id [] (n - 1) (by omega) (some false :: clauseStack (procOrder cls))
      [] [] [] {(⟨none, none, false, false⟩ : CS) with r1 := some none}
    simp only [List.append_nil] at h2
    have h3 := s2_lt (id.reverse.map some) (id.reverse.map some) []
      (List.replicate (n - 1 - id.length) (some true) ++ some false :: clauseStack (procOrder cls))
      v2
    obtain ⟨v4, h4⟩ := out_run id.reverse (id.reverse.map some)
      (List.replicate (n - 1 - id.length) (some true) ++ some false :: clauseStack (procOrder cls))
      {v2 with r1 := none}
    simp only [List.map_nil] at h2
    refine ⟨_, _, _, _, _, _, ?_, ((h1.trans h2).trans h3).trans h4, ?_⟩
    · simp only [List.length_reverse]; omega
    · rw [hout, childrenOut, if_pos (Or.inl hlt)]
  · obtain ⟨pre, rest, hpr, hpl⟩ : ∃ pre rest, id = pre ++ rest ∧ pre.length = n - 1 :=
      ⟨id.take (n - 1), id.drop (n - 1), (List.take_append_drop _ _).symm,
        by simp; omega⟩
    obtain ⟨v2, h2⟩ := s2_run pre rest (n - 1) (by omega)
      (some false :: clauseStack (procOrder cls)) [] [] []
      {(⟨none, none, false, false⟩ : CS) with r1 := some none}
    rw [← hpr, hpl, Nat.sub_self, List.replicate_zero, List.nil_append] at h2
    simp only [List.append_nil] at h2
    have hrl : rest.length = id.length - (n - 1) := by
      rw [hpr, List.length_append, hpl]; omega
    match rest, hrl with
    | [x], hrl =>
      -- `|id| = n`: evaluation
      have hidl : id.length = n := by simp at hrl; omega
      have h3 := s2_eq x (pre.reverse.map some) (pre.reverse.map some) []
        (clauseStack (procOrder cls)) v2
      have hrev : some x :: pre.reverse.map some = id.reverse.map some := by
        rw [hpr]; simp
      rw [hrev] at h3
      obtain ⟨v4, C', T4, hT4, h4⟩ := eval_run id.reverse (by simp; omega) (procOrder cls)
        (by
          intro p hp
          simp only [procOrder, List.mem_map, List.mem_reverse] at hp
          obtain ⟨c, hc, rfl⟩ := hp
          have := hv.2 c hc
          simp [this.1, this.2, hidl])
        (id.reverse.map some) _
      rw [allVal_procOrder hv hidl] at h4
      by_cases hm : modelB cls id
      · rw [if_pos hm] at h4
        obtain ⟨v5, h5⟩ := out_run id.reverse (id.reverse.map some) C' v4
        refine ⟨_, _, _, _, _, _, ?_, (((h1.trans h2).trans h3).trans h4).trans h5, ?_⟩
        · rw [hlen]
          have : cls.length * (4 * n + 5) ≤ 5 * (2 * n * cls.length + n) := by nlinarith
          rw [hpo, List.length_reverse, hidl] at hT4
          simp only [List.length_reverse, hidl]
          omega
        · rw [hout, childrenOut, if_pos (Or.inr ⟨hidl, hm⟩)]
      · rw [if_neg hm] at h4
        refine ⟨_, _, _, _, _, _, ?_, ((h1.trans h2).trans h3).trans h4, ?_⟩
        · rw [hlen]
          have : cls.length * (4 * n + 5) ≤ 5 * (2 * n * cls.length + n) := by nlinarith
          rw [hpo, List.length_reverse, hidl] at hT4
          omega
        · rw [childrenOut, if_neg (fun h => h.elim (fun h => by omega) (fun h => hm h.2)),
            ← List.map_reverse, List.reverse_reverse, outputItems_noNone]
    | [x, y], hrl =>
      -- `|id| = n + 1`: a single element, no children
      have h3 := s2_gt x y [] (pre.reverse.map some) (pre.reverse.map some) []
        (clauseStack (procOrder cls)) v2
      refine ⟨_, _, _, _, _, _, ?_, ((h1.trans h2).trans h3), ?_⟩
      · omega
      · have : some x :: pre.reverse.map some = ((pre ++ [x]).reverse).map some := by simp
        rw [this, childrenOut, if_neg (by simp at hrl; omega), ← List.map_reverse,
          List.reverse_reverse, outputItems_noNone]
    | [], hrl => simp at hrl; omega
    | _ :: _ :: _ :: _, hrl => simp at hrl; omega

end Proof
