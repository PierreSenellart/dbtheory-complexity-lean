import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.SecondOrder
import DescriptiveComplexity.Hierarchy
import Proof.Priv

/-!
# Hyperflows: an intermediate NP problem

An instance carries a linear order `ord` of its universe, bit positions `posn`, and a
directed multi-hypergraph given by hyperedges `e` with a source (`src e v`), *ports* `p`
attached to hyperedges (`pe p e`) and pointing either to a node (`pt p v`) or to a fact
(`lf p f`), and *root ports* (`one p`). A fact `f` carries a number in binary (`bit f b`).

The question is whether there are multiplicities `n` (below `2 ^ #positions`) such that the
root ports have multiplicity `1`, each port the multiplicity of its hyperedge, the
multiplicities of the hyperedges out of a node add up to those of the ports into it
(conservation), those of the ports into a fact add up to the number of the fact, and every
node with a used outgoing hyperedge is reached, through a used port, from a root port or
from a node that comes earlier in some strict order (reachability). This is the
characterization of Lemma 5.1/5.2 of the paper, in its form for a whole ground hypergraph.

The problem is defined by an existential second-order sentence (`Proof.HF`), so it is in NP by
definition (`Proof.hf_mem_NP`); `Proof.hf_iff` gives its meaning.
-/

set_option linter.unusedSectionVars false

namespace FirstOrder

namespace Language

/-- The vocabulary of hyperflow instances. -/
fo_language hflow with hf where
  /-- A linear order of the universe. -/
  ord : 2
  /-- Bit positions. -/
  posn : 1
  /-- `bit f b`: the number of the fact `f` has bit `1` at the position `b`. -/
  bit : 2
  /-- Root ports. -/
  one : 1
  /-- `src e v`: the hyperedge `e` has source `v`. -/
  src : 2
  /-- `pe p e`: the port `p` belongs to the hyperedge `e`. -/
  pe : 2
  /-- `pt p v`: the port `p` points to the node `v`. -/
  pt : 2
  /-- `lf p f`: the port `p` points to the fact `f`. -/
  lf : 2

end Language

end FirstOrder

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

section Shorthands

variable {A : Type} [Language.hflow.Structure A]

fo_predicates Language.hflow hf

end Shorthands

/-- The existential block: multiplicities `N`, the strict order `Prec`, and the running
totals and carries of three families of walks. -/
fo_block hfBlock over Language.hflow hf into hfSOLang with hs where
  /-- `N x b`: the multiplicity of `x` has bit `1` at `b`. -/
  n : 2
  /-- A strict order witnessing reachability. -/
  prec : 2
  /-- Running totals of the outgoing hyperedges of a node. -/
  sa : 3
  /-- Their carries. -/
  ca : 3
  /-- Running totals of the incoming ports of a node. -/
  sb : 3
  /-- Their carries. -/
  cb : 3
  /-- Running totals of the ports into a fact. -/
  sc : 3
  /-- Their carries. -/
  cc : 3

section Builders

variable {α : Type}

def hOrdF (x y : α) : hfSOLang.Formula α := Relations.formula₂ hsOrdSym (Term.var x) (Term.var y)
def hPosnF (x : α) : hfSOLang.Formula α := Relations.formula₁ hsPosnSym (Term.var x)
def hBitF (x y : α) : hfSOLang.Formula α := Relations.formula₂ hsBitSym (Term.var x) (Term.var y)
def hOneF (x : α) : hfSOLang.Formula α := Relations.formula₁ hsOneSym (Term.var x)
def hSrcF (x y : α) : hfSOLang.Formula α := Relations.formula₂ hsSrcSym (Term.var x) (Term.var y)
def hPeF (x y : α) : hfSOLang.Formula α := Relations.formula₂ hsPeSym (Term.var x) (Term.var y)
def hPtF (x y : α) : hfSOLang.Formula α := Relations.formula₂ hsPtSym (Term.var x) (Term.var y)
def hLfF (x y : α) : hfSOLang.Formula α := Relations.formula₂ hsLfSym (Term.var x) (Term.var y)
def hEqF (x y : α) : hfSOLang.Formula α := Term.equal (Term.var x) (Term.var y)
def hNF (x y : α) : hfSOLang.Formula α := Relations.formula₂ hsNSym (Term.var x) (Term.var y)
def hPrecF (x y : α) : hfSOLang.Formula α :=
  Relations.formula₂ hsPrecSym (Term.var x) (Term.var y)
/-- A ternary guessed relation, as a formula. -/
def h3F (R : hfSOLang.Relations 3) (x y z : α) : hfSOLang.Formula α :=
  R.formula ![Term.var x, Term.var y, Term.var z]

/-- The exclusive or of three formulas. -/
def hXor3F (x y z : hfSOLang.Formula α) : hfSOLang.Formula α := x.iff (y.iff z)
/-- The majority of three formulas. -/
def hMaj3F (x y z : hfSOLang.Formula α) : hfSOLang.Formula α := (x ⊓ y) ⊔ ((x ⊓ z) ⊔ (y ⊓ z))

noncomputable def hMinItemF (i : α) : hfSOLang.Formula α := fo%[i] ∀ y, hOrdF⟨i, y⟩
noncomputable def hMaxItemF (i : α) : hfSOLang.Formula α := fo%[i] ∀ y, hOrdF⟨y, i⟩
noncomputable def hSuccItemF (i j : α) : hfSOLang.Formula α :=
  fo%[i, j] hOrdF⟨i, j⟩ ∧ ¬ hEqF⟨i, j⟩ ∧ ∀ y, hOrdF⟨i, y⟩ → hOrdF⟨y, j⟩ → hEqF⟨y, i⟩ ∨ hEqF⟨y, j⟩
noncomputable def hMinPosnF (p : α) : hfSOLang.Formula α :=
  fo%[p] hPosnF⟨p⟩ ∧ ∀ q, hPosnF⟨q⟩ → hOrdF⟨p, q⟩
noncomputable def hMaxPosnF (p : α) : hfSOLang.Formula α :=
  fo%[p] hPosnF⟨p⟩ ∧ ∀ q, hPosnF⟨q⟩ → hOrdF⟨q, p⟩
noncomputable def hSuccPosnF (p q : α) : hfSOLang.Formula α :=
  fo%[p, q] hPosnF⟨p⟩ ∧ hPosnF⟨q⟩ ∧ hOrdF⟨p, q⟩ ∧ ¬ hEqF⟨p, q⟩ ∧
    ∀ r, hPosnF⟨r⟩ → hOrdF⟨p, r⟩ → hOrdF⟨r, q⟩ → hEqF⟨r, p⟩ ∨ hEqF⟨r, q⟩
/-- `x` has a nonzero multiplicity. -/
noncomputable def hUsedF (x : α) : hfSOLang.Formula α := fo%[x] ∃ b, hPosnF⟨b⟩ ∧ hNF⟨x, b⟩

end Builders

/-- The relation selecting the summands of a walk: `S v x`, for the three kinds of walks. -/
inductive WalkKind
  | out
  | inn
  | fact

/-- The selecting relation of a walk, as a formula. -/
def hSelF {α : Type} : WalkKind → α → α → hfSOLang.Formula α
  | .out, v, x => hSrcF x v
  | .inn, v, x => hPtF x v
  | .fact, v, x => hLfF x v

/-- The running-total symbol of a walk. -/
def psSym : WalkKind → hfSOLang.Relations 3
  | .out => hsSaSym
  | .inn => hsSbSym
  | .fact => hsScSym

/-- The carry symbol of a walk. -/
def cySym : WalkKind → hfSOLang.Relations 3
  | .out => hsCaSym
  | .inn => hsCbSym
  | .fact => hsCcSym

/-- The contribution of `x` to the walk of `v` at `b`. -/
def hAddF {α : Type} (k : WalkKind) (v x b : α) : hfSOLang.Formula α := hSelF k v x ⊓ hNF x b

/-- The five clauses of the walks of kind `k`. -/
noncomputable def walkClauses (k : WalkKind) : hfSOLang.Sentence :=
  (fo% ∀ v i b, hMinItemF⟨i⟩ ∧ hPosnF⟨b⟩ → ((h3F (psSym k))⟨v, i, b⟩ ↔ (hAddF k)⟨v, i, b⟩)) ⊓
  ((fo% ∀ v i j b, hSuccItemF⟨i, j⟩ ∧ hPosnF⟨b⟩ →
      ((h3F (psSym k))⟨v, j, b⟩ ↔
        hXor3F⦃(h3F (psSym k))⟨v, i, b⟩, (hAddF k)⟨v, j, b⟩, (h3F (cySym k))⟨v, j, b⟩⦄)) ⊓
  ((fo% ∀ v i j b c, hSuccItemF⟨i, j⟩ ∧ hSuccPosnF⟨b, c⟩ →
      ((h3F (cySym k))⟨v, j, c⟩ ↔
        hMaj3F⦃(h3F (psSym k))⟨v, i, b⟩, (hAddF k)⟨v, j, b⟩, (h3F (cySym k))⟨v, j, b⟩⦄)) ⊓
  ((fo% ∀ v i j b, hSuccItemF⟨i, j⟩ ∧ hMinPosnF⟨b⟩ → ¬ (h3F (cySym k))⟨v, j, b⟩) ⊓
  (fo% ∀ v i j b, hSuccItemF⟨i, j⟩ ∧ hMaxPosnF⟨b⟩ →
      ¬ hMaj3F⦃(h3F (psSym k))⟨v, i, b⟩, (hAddF k)⟨v, j, b⟩, (h3F (cySym k))⟨v, j, b⟩⦄))))

/-- The other clauses of the kernel. -/
noncomputable def baseClauses : hfSOLang.Sentence :=
  (fo% ∀ x, hOrdF⟨x, x⟩) ⊓
  ((fo% ∀ x y z, hOrdF⟨x, y⟩ ∧ hOrdF⟨y, z⟩ → hOrdF⟨x, z⟩) ⊓
  ((fo% ∀ x y, hOrdF⟨x, y⟩ ∧ hOrdF⟨y, x⟩ → hEqF⟨x, y⟩) ⊓
  ((fo% ∀ x y, hOrdF⟨x, y⟩ ∨ hOrdF⟨y, x⟩) ⊓
  ((fo% ∃ p, hOneF⟨p⟩) ⊓
  ((fo% ∃ b, hPosnF⟨b⟩) ⊓
  ((fo% ∀ p b, hOneF⟨p⟩ ∧ hPosnF⟨b⟩ → (hNF⟨p, b⟩ ↔ hMinPosnF⟨b⟩)) ⊓
  ((fo% ∀ p e b, hPeF⟨p, e⟩ ∧ hPosnF⟨b⟩ → (hNF⟨p, b⟩ ↔ hNF⟨e, b⟩)) ⊓
  ((fo% ∀ v m b, hMaxItemF⟨m⟩ ∧ hPosnF⟨b⟩ →
      ((h3F hsSaSym)⟨v, m, b⟩ ↔ (h3F hsSbSym)⟨v, m, b⟩)) ⊓
  ((fo% ∀ f m b, hMaxItemF⟨m⟩ ∧ hPosnF⟨b⟩ → ((h3F hsScSym)⟨f, m, b⟩ ↔ hBitF⟨f, b⟩)) ⊓
  ((fo% ∀ x y z, hPrecF⟨x, y⟩ ∧ hPrecF⟨y, z⟩ → hPrecF⟨x, z⟩) ⊓
  ((fo% ∀ x, ¬ hPrecF⟨x, x⟩) ⊓
  (fo% ∀ v e, hSrcF⟨e, v⟩ ∧ hUsedF⟨e⟩ → ∃ p, hPtF⟨p, v⟩ ∧ hUsedF⟨p⟩ ∧
      (hOneF⟨p⟩ ∨ ∃ e' u, hPeF⟨p, e'⟩ ∧ hSrcF⟨e', u⟩ ∧ hPrecF⟨u, v⟩)))))))))))))

/-- The kernel of the existential second-order sentence. -/
noncomputable def hfKernel : hfSOLang.Sentence :=
  baseClauses ⊓ (walkClauses .out ⊓ (walkClauses .inn ⊓ walkClauses .fact))

/-- **The hyperflow problem**, defined by its existential second-order sentence. -/
def HF : DecisionProblem Language.hflow where
  Holds := fun A _ => SORealize Language.hflow A [hfBlock] hfKernel true
  iso_invariant := fun e => sorealize_iso e [hfBlock] hfKernel true

/-- The hyperflow problem is in NP. -/
theorem hf_mem_NP : HF ∈ NP := ⟨[hfBlock], rfl, hfKernel, fun _ _ _ _ => Iff.rfl⟩

end Proof
