import Problem

/-!
# The reduction of Theorem 25 / Corollary 26 maps both kinds of instances to no-instances

Full tgd `t : R(x,y) ∧ S(x) → S(y)` and database `D = {S(0), R(0,1), R(1,2)}`.
The chase of `⟨t, D⟩` is `D ∪ {S(1), S(2)}`. `S(2)` needs two chase steps, so `t` and `D`
satisfy the assumption that the paper takes from Proposition 31.

The paper maps `(t, D, a)` to the query `q₂ :- D ∧ R(x,y) ∧ S(x) ∧ ¬S(y) ∧ ¬a`, whose
dependency version is `D ∧ R(x,y) ∧ S(x) → S(y) ∨ a`.

* `a = S(2)`: `⟨t, D⟩ ⊨ a` (a yes-instance of fact entailment), but `q₂ ∉ CQ¬_HT`
  (`not_yes_entailed`).
* `a = S(3)`: `⟨t, D⟩ ⊭ a` (a no-instance), and `q₂ ∉ CQ¬_HT` (`not_yes_not_entailed`).

So the image of the reduction is a no-instance whatever the answer to the fact-entailment
instance. Predicate names: `S = 0` (unary) and `R = 1` (binary). Variables: `x = 0`, `y = 1`.
-/

namespace Counterexample

open Problem

def c (n : ℕ) : Term := .const n
def x : Term := .var 0
def y : Term := .var 1
def S (t : Term) : Atom := ⟨0, [t]⟩
def R (t u : Term) : Atom := ⟨1, [t, u]⟩

/-- The database `D`, as ground atoms of a query. -/
def D : List Atom := [S (c 0), R (c 0) (c 1), R (c 1) (c 2)]

/-- The query produced by the reduction of the paper on `(t, D, S(k))`. -/
def q₂ (k : ℕ) : Query := ⟨D ++ [R x y, S x], [S y, S (c k)]⟩

/-! ## A general lemma: a query with an atom both positive and negated is not a contradiction
query image unless the lists share an atom. -/

theorem no_contradiction (q : Query) (h : ∀ a ∈ q.pos, a ∉ q.neg) :
    ¬ ∃ p n : ℕ, Hom (contradictionQuery p n) q := by
  rintro ⟨p, n, σ, h1, h2⟩
  simp only [contradictionQuery, List.mem_singleton, forall_eq] at h1 h2
  exact h _ h1 h2

/-! ## `a = S(2)`: a yes-instance of fact entailment -/

/-- The witness query `q₁ :- D ∧ ¬S(2)`. -/
def q₁ : Query := ⟨D, [S (c 2)]⟩

theorem q₁_safe : q₁.Safe := by
  intro b hb v hv
  simp [q₁, S, c] at hb
  subst hb
  simp [Atom.vars] at hv

theorem contained : Contained q₁ (q₂ 2) := by
  rintro M ⟨σ, hpos, hneg⟩
  simp [q₁, D, S, R, c, Atom.ground, Term.ground] at hpos hneg
  obtain ⟨h0, h01, h12⟩ := hpos
  by_cases h1 : (⟨0, [.const 1]⟩ : GroundAtom) ∈ M
  · -- x ↦ 1, y ↦ 2
    refine ⟨fun v => if v = 0 then .const 1 else .const 2, ?_, ?_⟩ <;>
      simp [q₂, D, S, R, c, x, y, Atom.ground, Term.ground, *]
  · -- x ↦ 0, y ↦ 1
    refine ⟨fun v => if v = 0 then .const 0 else .const 1, ?_, ?_⟩ <;>
      simp [q₂, D, S, R, c, x, y, Atom.ground, Term.ground, *]

theorem not_hom : ¬ Hom (q₂ 2) q₁ := by
  rintro ⟨σ, hpos, hneg⟩
  simp [q₂, q₁, D, S, R, c, x, y, Atom.subst, Term.subst] at hpos hneg
  rcases hpos with ⟨⟨-, h⟩ | ⟨h, -⟩, h0⟩ <;> simp_all

theorem not_yes_entailed : ¬ IsYes (q₂ 2) := by
  rintro ⟨-, h⟩
  rcases (h q₁ q₁_safe).1 contained with h' | h'
  · exact not_hom h'
  · exact no_contradiction q₁ (by decide) h'

/-! ## `a = S(3)`: a no-instance of fact entailment -/

/-- The witness query `q₁' :- D ∧ ¬S(2) ∧ ¬S(3)`. -/
def q₁' : Query := ⟨D, [S (c 2), S (c 3)]⟩

theorem q₁'_safe : q₁'.Safe := by
  intro b hb v hv
  simp [q₁', S, c] at hb
  rcases hb with rfl | rfl <;> simp [Atom.vars] at hv

theorem contained' : Contained q₁' (q₂ 3) := by
  rintro M ⟨σ, hpos, hneg⟩
  simp [q₁', D, S, R, c, Atom.ground, Term.ground] at hpos hneg
  obtain ⟨h0, h01, h12⟩ := hpos
  by_cases h1 : (⟨0, [.const 1]⟩ : GroundAtom) ∈ M
  · refine ⟨fun v => if v = 0 then .const 1 else .const 2, ?_, ?_⟩ <;>
      simp [q₂, D, S, R, c, x, y, Atom.ground, Term.ground, *]
  · refine ⟨fun v => if v = 0 then .const 0 else .const 1, ?_, ?_⟩ <;>
      simp [q₂, D, S, R, c, x, y, Atom.ground, Term.ground, *]

theorem not_hom' : ¬ Hom (q₂ 3) q₁' := by
  rintro ⟨σ, hpos, hneg⟩
  simp [q₂, q₁', D, S, R, c, x, y, Atom.subst, Term.subst] at hpos hneg
  rcases hpos with ⟨⟨-, h⟩ | ⟨h, -⟩, h0⟩ <;> simp_all

theorem not_yes_not_entailed : ¬ IsYes (q₂ 3) := by
  rintro ⟨-, h⟩
  rcases (h q₁' q₁'_safe).1 contained' with h' | h'
  · exact not_hom' h'
  · exact no_contradiction q₁' (by decide) h'

end Counterexample

#print axioms Counterexample.not_yes_entailed
#print axioms Counterexample.not_yes_not_entailed
