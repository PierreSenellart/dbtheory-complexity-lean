import Mathlib

/-!
# All-E-graph-instance termination of equality saturation

Decision problem of Theorem 33 of Suciu, Wang, Zhang, "Semantic foundations of
equality saturation":

* Instance: a term rewriting system `R` (over a finite signature `Σ`).
* Question: does EqSat terminate with `R` and `G` for all E-graphs `G`?
-/

namespace Problem

/-! ## Signatures, patterns and terms (Sec. 2.1) -/

/-- A signature: the function symbols are `0, 1, …, arities.length - 1`, and symbol `f`
has arity `arities[f]`. -/
abbrev Signature := List ℕ

/-- Patterns `T(Σ, V)`: variables are natural numbers, function symbols are natural numbers
(indices into the signature). Ground terms `T(Σ)` are the patterns without variables. -/
inductive Pat where
  | var : ℕ → Pat
  | app : ℕ → List Pat → Pat


namespace Pat

/-- `p` is a pattern over the signature `sig`: every symbol belongs to `sig` and is applied to
as many arguments as its arity. -/
inductive WF (sig : Signature) : Pat → Prop
  | var (x : ℕ) : WF sig (var x)
  | app (f : ℕ) (ps : List Pat) (hf : f < sig.length) (hlen : ps.length = sig[f])
      (hps : ∀ p ∈ ps, WF sig p) : WF sig (app f ps)

/-- `t` is a ground term over the signature `sig`, i.e. `t ∈ T(sig)`. -/
inductive GroundWF (sig : Signature) : Pat → Prop
  | app (f : ℕ) (ts : List Pat) (hf : f < sig.length) (hlen : ts.length = sig[f])
      (hts : ∀ t ∈ ts, GroundWF sig t) : GroundWF sig (app f ts)

/-- The variable `x` occurs in the pattern `p`, i.e. `x ∈ Var(p)`. -/
inductive Occurs (x : ℕ) : Pat → Prop
  | var : Occurs x (var x)
  | app (f : ℕ) (ps : List Pat) (p : Pat) (hp : p ∈ ps) (h : Occurs x p) :
      Occurs x (app f ps)

/-- Application of a substitution: `subst s u` is `u[s]`. -/
def subst (s : ℕ → Pat) : Pat → Pat
  | var x => s x
  | app f ps => app f (ps.attach.map fun ⟨p, _⟩ => subst s p)

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def binLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of a pattern: one per node, plus the binary length of the symbol or variable
index stored at that node. -/
def size : Pat → ℕ
  | var x => 1 + binLen x
  | app f ps => 1 + binLen f + (ps.attach.map fun ⟨p, _⟩ => size p).sum

end Pat

/-- A rewrite rule `lhs → rhs`. -/
structure Rule where
  lhs : Pat
  rhs : Pat


/-- A rewrite rule over `sig`: both sides are patterns over `sig` and
`Var(rhs) ⊆ Var(lhs)`. -/
def Rule.WF (sig : Signature) (r : Rule) : Prop :=
  r.lhs.WF sig ∧ r.rhs.WF sig ∧ ∀ x, r.rhs.Occurs x → r.lhs.Occurs x

/-! ## E-graphs (Sec. 3.1) -/

/-- A finite tree automaton over a signature, without final states: its states are
`0, …, numStates - 1` and each transition `(f, [q₁, …, qₖ], q)` stands for
`f(q₁, …, qₖ) → q`. -/
structure FinAutomaton where
  numStates : ℕ
  trans : List (ℕ × List (Fin numStates) × Fin numStates)

namespace FinAutomaton

variable (A : FinAutomaton)

/-- The transitions of `A` use symbols of `sig` with the right number of arguments. -/
def OverSig (sig : Signature) : Prop :=
  ∀ τ ∈ A.trans, τ.1 < sig.length ∧ τ.2.1.length = sig[τ.1]!

/-- `Accepts t q` means `t →*_A q` for a ground term `t`. -/
inductive Accepts : Pat → Fin A.numStates → Prop
  | step (f : ℕ) (ts : List Pat) (qs : List (Fin A.numStates)) (q : Fin A.numStates)
      (hτ : (f, qs, q) ∈ A.trans) (hlen : ts.length = qs.length)
      (hargs : ∀ i (h₁ : i < ts.length) (h₂ : i < qs.length), Accepts ts[i] qs[i]) :
      Accepts (.app f ts) q

/-- Deterministic: `t →*_A q₁` and `t →*_A q₂` imply `q₁ = q₂`. -/
def Deterministic : Prop :=
  ∀ t q₁ q₂, A.Accepts t q₁ → A.Accepts t q₂ → q₁ = q₂

/-- Reachable: every state accepts some ground term. -/
def Reachable : Prop :=
  ∀ q, ∃ t, A.Accepts t q

/-- Definition 3: a (finite) E-graph over `sig` is a deterministic and reachable tree
automaton over `sig`. -/
def IsEGraph (sig : Signature) : Prop :=
  A.OverSig sig ∧ A.Deterministic ∧ A.Reachable

/-- The partial congruence `≈_G` induced by an E-graph (Definition 5):
`t₁ ≈_G t₂` iff some E-class accepts both. -/
def pcr (t₁ t₂ : Pat) : Prop :=
  ∃ q, A.Accepts t₁ q ∧ A.Accepts t₂ q

end FinAutomaton

/-! ## Partial congruence relations (Sec. 3.1)

By Definition 5 and Theorem 6, an E-graph is determined up to isomorphism by its semantics,
a partial congruence relation (PCR) on `T(Σ)`, and, by Lemmas 2, 10 and 12, the order `⊑`
on E-graphs is inclusion of their PCRs. The E-graphs computed by equality saturation are
represented below by their PCRs. -/

/-- A partial congruence relation on `T(Σ)`: a symmetric, transitive, congruent and
reachable relation whose support consists of ground terms over `sig`. -/
structure IsPCR (sig : Signature) (P : Pat → Pat → Prop) : Prop where
  symm : ∀ s t, P s t → P t s
  trans : ∀ s t u, P s t → P t u → P s u
  supp_ground : ∀ t, P t t → t.GroundWF sig
  congr : ∀ f (ss ts : List Pat), ss.length = ts.length →
    (∀ i (h₁ : i < ss.length) (h₂ : i < ts.length), P ss[i] ts[i]) →
    P (.app f ss) (.app f ss) → P (.app f ss) (.app f ts)
  reach : ∀ f (ss : List Pat), P (.app f ss) (.app f ss) → ∀ s ∈ ss, P s s

/-- The smallest PCR on `T(Σ)` containing the relation `S`. This is the semantics of the
congruence closure `CC(A)` (Lemma 15) of an automaton `A` whose "accepted by a common
state" relation is `S`. -/
def pcrClosure (sig : Signature) (S : Pat → Pat → Prop) (s t : Pat) : Prop :=
  ∀ P, IsPCR sig P → (∀ a b, S a b → P a b) → P s t

/-! ## Equality saturation (Sec. 3.3) -/

/-- The immediate consequence operator `ICO_R = CC ∘ T_R`, acting on the PCR `P` of the
current E-graph `G`. Each E-match of a rule `lhs → rhs` (a substitution `σ` from variables to
E-classes with `lhs[σ] →*_G c`) is given by ground terms `s x` represented by the E-classes
`σ x`, so that `lhs[s]` is represented by `c`; inserting `rhs[σ]` into `c` and rebuilding
yields the smallest PCR containing `P` and all pairs `(lhs[s], rhs[s])`. -/
def ico (sig : Signature) (R : List Rule) (P : Pat → Pat → Prop) : Pat → Pat → Prop :=
  pcrClosure sig fun a b =>
    P a b ∨ ∃ r ∈ R, ∃ s : ℕ → Pat, (∀ x, (s x).GroundWF sig) ∧
      P (r.lhs.subst s) (r.lhs.subst s) ∧ a = r.lhs.subst s ∧ b = r.rhs.subst s

/-- The PCR of the E-graph `ICO_R^(n)(G)`. -/
def icoIter (sig : Signature) (R : List Rule) (G : FinAutomaton) : ℕ → Pat → Pat → Prop
  | 0 => G.pcr
  | n + 1 => ico sig R (icoIter sig R G n)

/-- EqSat terminates with `R` and `G`: the sequence `G, ICO_R(G), ICO_R²(G), …` reaches a
fixpoint (up to isomorphism of E-graphs, i.e. equality of PCRs) after finitely many steps. -/
def EqSatTerminates (sig : Signature) (R : List Rule) (G : FinAutomaton) : Prop :=
  ∃ n, icoIter sig R G (n + 1) = icoIter sig R G n

/-! ## The decision problem -/

/-- An instance: a term rewriting system `rules`, over the finite signature `sig`. -/
structure Instance where
  sig : Signature
  rules : List Rule


/-- Size: binary length of every arity of the signature, plus the sizes of both sides of
every rule. -/
def size (I : Instance) : ℕ :=
  (I.sig.map Pat.binLen).sum + (I.rules.map fun r => r.lhs.size + r.rhs.size).sum

/-- Yes-instances: every rule is a rewrite rule over the signature, and EqSat terminates with
`R` and `G` for every (finite) E-graph `G` over the signature. -/
def IsYes (I : Instance) : Prop :=
  (∀ r ∈ I.rules, r.WF I.sig) ∧
  ∀ G : FinAutomaton, G.IsEGraph I.sig → EqSatTerminates I.sig I.rules G

end Problem
