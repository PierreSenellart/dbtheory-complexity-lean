import Proof.Stacks
import Proof.Ultra

/-!
# The machine Dist, computing the ultrametric

On the word of the pair `(a, b)`, Dist moves `a` and then `b` to two work stacks (reversing
them), compares them letter by letter, which computes `l = lcp a.reverse b.reverse`, and
outputs the numerator `1` (or `0` when `a = b`) and the denominator `4 ^ l` written in binary,
least significant digit first.
-/

namespace Proof

open Turing Problem

/-- Labels of Dist. -/
inductive DL | d1 | d2 | d3 | dc
  deriving DecidableEq

instance : Fintype DL := ⟨⟨{.d1, .d2, .d3, .dc}, by simp⟩, fun x => by cases x <;> simp⟩

/-- States of Dist: two registers. -/
abbrev DS := Option (Option Bool) × Option (Option Bool)

/-- Both registers are empty. -/
def bothNone (s : DS) : Bool := s.1.isNone && s.2.isNone

/-- Both registers hold the same letter. -/
def sameBit (s : DS) : Bool := isBit s.1 && decide (s.1 = s.2)

open TM2.Stmt in
/-- The program of Dist. -/
def distProg : DL → TM2.Stmt Γ5 DL DS
  | .d1 => pop .k0 (fun s x => (x, s.2))
      (branch (fun s => isBit s.1) (push .a (fun s => s.1.getD none) (goto fun _ => .d1))
        (goto fun _ => .d2))
  | .d2 => pop .k0 (fun s x => (x, s.2))
      (branch (fun s => isBit s.1) (push .b (fun s => s.1.getD none) (goto fun _ => .d2))
        (push .out (fun _ => none) (push .out (fun _ => some true) (goto fun _ => .d3))))
  | .d3 => pop .a (fun s x => (x, s.2)) (pop .b (fun s y => (s.1, y))
      (branch bothNone (push .out (fun _ => none) (goto fun _ => .dc))
        (branch sameBit
          (push .out (fun _ => some false) (push .out (fun _ => some false) (goto fun _ => .d3)))
          (push .out (fun _ => none) (push .out (fun _ => some true) (goto fun _ => .dc))))))
  | .dc => pop .a (fun s x => (x, s.2)) (pop .b (fun s y => (s.1, y))
      (branch bothNone halt (goto fun _ => .dc)))

/-- The machine Dist. -/
def distTM : FinTM2 where
  K := K5
  k₀ := .k0
  k₁ := .out
  Γ := Γ5
  Λ := DL
  main := .d1
  σ := DS
  initialState := (none, none)
  m := distProg

/-- Dist, with its alphabets. -/
def Dist : TM2ComputableAux (Option Bool) (Option Bool) where
  tm := distTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem d1_run (a : List Bool) (rest so sa : List (Option Bool)) (v : DS) :
    Runs distProg ⟨some .d1, v, stk5 (a.map some ++ none :: rest) so sa [] []⟩
      ⟨some .d2, (some none, v.2), stk5 rest so (a.reverse.map some ++ sa) [] []⟩
      (a.length + 1) := by
  induction a generalizing sa v with
  | nil => exact Runs.single (by simp [distProg, TM2.step, TM2.stepAux])
  | cons x a ih =>
    refine Runs.step ?_ ((ih (some x :: sa) (some (some x), v.2)).cast (by simp) (by simp))
    simp [distProg, TM2.step, TM2.stepAux]

theorem d2_run (b : List Bool) (so sa sb : List (Option Bool)) (v : DS) :
    Runs distProg ⟨some .d2, v, stk5 (b.map some) so sa sb []⟩
      ⟨some .d3, (none, v.2), stk5 [] (some true :: none :: so) sa (b.reverse.map some ++ sb) []⟩
      (b.length + 1) := by
  induction b generalizing sb v with
  | nil => exact Runs.single (by simp [distProg, TM2.step, TM2.stepAux])
  | cons x b ih =>
    refine Runs.step ?_ ((ih (some x :: sb) (some (some x), v.2)).cast (by simp) (by simp))
    simp [distProg, TM2.step, TM2.stepAux]

theorem d3_run (x y : List Bool) (so : List (Option Bool)) (v : DS) :
    ∃ v', Runs distProg ⟨some .d3, v, stk5 [] so (x.map some) (y.map some) []⟩
      ⟨some .dc, v', stk5 [] ((if x = y then [none] else [some true, none]) ++
          List.replicate (2 * lcp x y) (some false) ++ so)
        ((x.drop (lcp x y + 1)).map some) ((y.drop (lcp x y + 1)).map some) []⟩
      (lcp x y + 1) := by
  induction x generalizing y so v with
  | nil =>
    cases y with
    | nil =>
      exact ⟨(none, none), Runs.single (by simp [distProg, TM2.step, TM2.stepAux, bothNone])⟩
    | cons b y =>
      exact ⟨(none, some (some b)),
        Runs.single (by simp [distProg, TM2.step, TM2.stepAux, bothNone, sameBit])⟩
  | cons a x ih =>
    cases y with
    | nil =>
      exact ⟨(some (some a), none),
        Runs.single (by simp [distProg, TM2.step, TM2.stepAux, bothNone, sameBit])⟩
    | cons b y =>
      by_cases hab : a = b
      · subst hab
        obtain ⟨v', h⟩ := ih y (some false :: some false :: so) (some (some a), some (some a))
        have e1 : (if x = y then [none] else [some true, none]) ++
              List.replicate (2 * lcp x y) (some false) ++ some false :: some false :: so =
              (if a :: x = a :: y then [none] else [some true, none]) ++
              List.replicate (2 * lcp (a :: x) (a :: y)) (some false) ++ so := by
            rw [lcp_cons, if_pos rfl, show 2 * (lcp x y + 1) = 2 * lcp x y + 1 + 1 by ring]
            simp [List.replicate_succ']
        have e2 : lcp (a :: x) (a :: y) = lcp x y + 1 := by rw [lcp_cons, if_pos rfl]
        refine ⟨v', Runs.step ?_ (h.cast (by rw [e1, e2]; simp) (by rw [e2]))⟩
        simp [distProg, TM2.step, TM2.stepAux, bothNone, sameBit]
      · refine ⟨(some (some a), some (some b)),
          Runs.of_eq (Runs.single ?_) (by rw [lcp_cons, if_neg hab])⟩
        have hne : a :: x ≠ b :: y := fun h => hab (List.cons.inj h).1
        simp [distProg, TM2.step, TM2.stepAux, bothNone, sameBit, lcp_cons, hab, hne]

theorem dc_run_nil (q : List (Option Bool)) (so : List (Option Bool)) (v : DS) :
    Runs distProg ⟨some .dc, v, stk5 [] so [] q []⟩ ⟨none, (none, none), stk5 [] so [] [] []⟩
      (q.length + 1) := by
  induction q generalizing v with
  | nil => exact Runs.single (by simp [distProg, TM2.step, TM2.stepAux, bothNone])
  | cons y q ih =>
    refine Runs.of_eq (Runs.step ?_ (ih (none, some y))) (by simp)
    simp [distProg, TM2.step, TM2.stepAux, bothNone]

theorem dc_run (p q : List (Option Bool)) (so : List (Option Bool)) (v : DS) :
    Runs distProg ⟨some .dc, v, stk5 [] so p q []⟩ ⟨none, (none, none), stk5 [] so [] [] []⟩
      (max p.length q.length + 1) := by
  induction p generalizing q v with
  | nil => simpa using dc_run_nil q so v
  | cons x p ih =>
    refine Runs.of_eq (Runs.step ?_ (ih q.tail (some x, q.head?))) ?_
    · cases q <;> simp [distProg, TM2.step, TM2.stepAux, bothNone]
    · cases q <;> simp [Nat.succ_max_succ]

/-- The output of Dist on `(a, b)`. -/
def distOut (a b : List Bool) : List (Option Bool) :=
  (if a.reverse = b.reverse then [none] else [some true, none]) ++
    List.replicate (2 * lcp a.reverse b.reverse) (some false) ++ [some true, none]

theorem dist_runs (a b : List Bool) :
    ∃ T, T ≤ 3 * (a.length + b.length) + 4 ∧
      Runs distProg ⟨some .d1, (none, none), stk5 (a.map some ++ none :: b.map some) [] [] [] []⟩
        ⟨none, (none, none), stk5 [] (distOut a b) [] [] []⟩ T := by
  obtain ⟨v', h3⟩ := d3_run a.reverse b.reverse [some true, none] (none, none)
  have h1 := d1_run a (b.map some) [] [] (none, none)
  have h2 := d2_run b [] (a.reverse.map some) [] (some none, none)
  have h4 := dc_run ((a.reverse.drop (lcp a.reverse b.reverse + 1)).map some)
    ((b.reverse.drop (lcp a.reverse b.reverse + 1)).map some) (distOut a b) v'
  simp only [List.append_nil] at h1 h2
  refine ⟨_, ?_, ((h1.trans h2).trans h3).trans h4⟩
  simp only [List.length_map, List.length_drop, List.length_reverse]
  have := lcp_le_length_left a.reverse b.reverse
  simp only [List.length_reverse] at this
  omega

theorem dist_spec (a b : List Bool) :
    ∃ out : List (Dist.tm.Γ Dist.tm.k₁),
      Nonempty (TM2OutputsInTime Dist.tm ((pairWord a b).map Dist.inputAlphabet.symm)
        (some out) (3 * (a.length + b.length) + 4)) ∧
      ∃ n d : List Bool, outputItems (out.map Dist.outputAlphabet) = [n, d] ∧
        natOfBits d ≠ 0 ∧ uD a b = (natOfBits n : ℚ≥0) / (natOfBits d : ℚ≥0) := by
  obtain ⟨T, hT, hrun⟩ := dist_runs a b
  refine ⟨distOut a b, ⟨⟨⟨T, ?_⟩, hT⟩⟩, ?_⟩
  · have hi : initList Dist.tm ((pairWord a b).map Dist.inputAlphabet.symm) =
        (⟨some .d1, (none, none), stk5 (a.map some ++ none :: b.map some) [] [] [] []⟩ :
          TM2.Cfg Γ5 DL DS) := by
      refine initList_eq _ _ _ rfl rfl ?_ ?_
      · simp [Dist, pairWord]; rfl
      · intro k hk; cases k <;> first | rfl | exact absurd rfl hk
    have hh : haltList Dist.tm (distOut a b) =
        (⟨none, (none, none), stk5 [] (distOut a b) [] [] []⟩ : TM2.Cfg Γ5 DL DS) := by
      refine haltList_eq _ _ _ rfl rfl rfl ?_
      intro k hk; cases k <;> first | rfl | exact absurd rfl hk
    show Runs distProg _ _ T
    rw [hi, hh]
    exact hrun
  · have hl : (distOut a b).map Dist.outputAlphabet = distOut a b := List.map_id _
    rw [hl]
    by_cases hxy : a.reverse = b.reverse
    · have hab : a = b := List.reverse_injective hxy
      refine ⟨[], List.replicate (2 * lcp a.reverse b.reverse) false ++ [true], ?_, ?_, ?_⟩
      · rw [distOut, if_pos hxy]
        have := outputItems_two [] (List.replicate (2 * lcp a.reverse b.reverse) false ++ [true])
        simpa using this
      · rw [natOfBits_pow4]; positivity
      · simp [uD, hab, natOfBits]
    · have hab : a ≠ b := fun h => hxy (by rw [h])
      refine ⟨[true], List.replicate (2 * lcp a.reverse b.reverse) false ++ [true], ?_, ?_, ?_⟩
      · rw [distOut, if_neg hxy]
        have := outputItems_two [true]
          (List.replicate (2 * lcp a.reverse b.reverse) false ++ [true])
        simpa using this
      · rw [natOfBits_pow4]; positivity
      · rw [natOfBits_pow4]
        simp [uD, hab, natOfBits]

end Proof
