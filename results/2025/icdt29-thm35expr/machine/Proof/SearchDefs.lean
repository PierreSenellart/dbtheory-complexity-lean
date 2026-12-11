import Proof.Checks
import Proof.Reach

/-!
# The top-down search for linear FC-Datalog

This is the algorithm of Lemmas 3.8 and 3.13 of the paper, organized as a reachability question
on states of polynomial size, which Savitch's algorithm decides in polynomial space. A state is

* a stack of goals `(R, t)`, each a relation symbol and a tuple of factors of `w`;
* the substitution of the last rule applied, as an association list from variables to words;
* the index of the last rule applied and the position of the goal pushed last.

A step pops the top goal `(R, t)`, chooses a rule `ρ` with head `R` (its index is recorded in the
target state) and a substitution `θ` of factors of `w` (recorded in the target state), checks the
head and the pattern equations, and pushes the relation atoms of the body, with the atom at the
recorded position moved to the bottom. When the program is linear, choosing for that position
the atom that is mutually recursive with the head bounds the stack by a polynomial: the goals
pushed on top are of a strictly smaller rank.
-/

open Turing.MultiTapeTM Problem

namespace Proof.Search

/-- Goals. -/
abbrev Goal := ℕ × List (List ℕ)

/-- States: stack, substitution, rule index, pivot. -/
abbrev St := List Goal × (List (ℕ × List ℕ) × (ℕ × ℕ))

abbrev encGoal : Goal ↪ List Bool := encPair encNat (encList (encList encNat))

abbrev encSt : St ↪ List Bool :=
  encPair (encList encGoal) (encPair (encList (encPair encNat (encList encNat)))
    (encPair encUnary encUnary))

/-- The decoder of states. -/
def decSt : Decoder encSt :=
  Decoder.pair (Decoder.list (Decoder.pair Decoder.nat (Decoder.list (Decoder.list Decoder.nat))))
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat (Decoder.list Decoder.nat)))
      (Decoder.pair Decoder.unary Decoder.unary))

/-- The factors of `w`, with repetitions. -/
def factors (w : List ℕ) : List (List ℕ) := w.tails.flatMap List.inits

theorem mem_factors {w v : List ℕ} : v ∈ factors w ↔ v <:+: w := by
  simp only [factors, List.mem_flatMap, List.mem_tails, List.mem_inits]
  rw [List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨t, h1, h2⟩; exact ⟨t, h2, h1⟩
  · rintro ⟨t, h1, h2⟩; exact ⟨t, h2, h1⟩

variable (w : List ℕ)

/-- The substitution of an association list, given the universe variable: the first entry for
a variable, or `ε`. -/
def thetaF (c : ℕ × List (ℕ × List ℕ)) (y : ℕ) : List ℕ :=
  if y = c.1 then w else ((c.2.find? fun p => p.1 == y).map Prod.snd).getD []

/-- The image of a pattern. -/
def applyC (c : ℕ × List (ℕ × List ℕ)) (α : List Sym) : List ℕ :=
  α.flatMap fun s => ((Spec.symToSum s).getLeft?.map fun a => [a]).getD [] ++
    ((Spec.symToSum s).getRight?.map fun x => thetaF w c x).getD []

/-- The goal of a relation atom. -/
def goalOf (c : ℕ × List (ℕ × List ℕ)) (φ : Atom) : Goal :=
  (((relC φ).getD (0, [])).1, ((relC φ).getD (0, [])).2.map fun y => thetaF w c y)

/-- The goals of the relation atoms of a body. -/
def bodyGoals (c : ℕ × List (ℕ × List ℕ)) (body : List Atom) : List Goal :=
  (body.filter fun φ => (relC φ).isSome).map fun φ => goalOf w c φ

/-- Whether a pattern equation holds (or the atom is a relation atom). -/
def eqOK (c : ℕ × List (ℕ × List ℕ)) (φ : Atom) : Bool :=
  ((eqC φ).map fun p => thetaF w c p.1 == applyC w c p.2).getD true

/-- Move the element at position `j` to the end. -/
def arrange {α : Type} (L : List α) (j : ℕ) : List α := L.take j ++ L.drop (j + 1) ++ (L.drop j).take 1

/-- Whether all the words of an association list are factors of `w`. -/
def valsOK (A : List (ℕ × List ℕ)) : Bool := A.all fun p => (factors w).contains p.2

/-- The test of a step from the goal `g` above `rest` to the state `t` by the rule `ρ`. -/
def ruleStep (u : ℕ) (g : Goal) (rest : List Goal) (t : St) (ρ : Rule) : Bool :=
  decide (g = (ρ.headRel, ρ.headArgs.map fun y => thetaF w (u, t.2.1) y)) && valsOK w t.2.1 &&
    (ρ.body.all fun φ => eqOK w (u, t.2.1) φ) &&
    decide (t.1 = arrange (bodyGoals w (u, t.2.1) ρ.body) t.2.2.2 ++ rest)

/-- The final state. -/
def finalSt : St := ([], [], 0, 0)

/-- The initial state. -/
def initSt (P : Program) : St := ([(P.ans, [])], [], 0, 0)

/-- **The step relation.** -/
def step (P : Program) (s t : St) : Bool :=
  if s.1.isEmpty then decide (t = finalSt) else
    ((P.rules.drop t.2.2.1).take 1).any fun ρ =>
      ruleStep w P.univVar (s.1.headD default) s.1.tail t ρ

end Proof.Search
