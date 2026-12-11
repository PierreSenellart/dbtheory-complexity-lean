import Mathlib

/-!
# Edit distance between conjunctive queries: the bound problem

Input: two CQs `q₁(x₁,…,x_k)` and `q₂(y₁,…,y_k)` and a natural number `n`.
Question: is `edit-dist(q₁, q₂) ≤ n`?

Following ten Cate, Kolaitis and Lutz ("Query repairs"), Section 2 and
Definition 5.4:

  `edit-dist(q₁, q₂) = min_ρ |core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`

where `ρ` ranges over bijective variable renamings with `ρ(yᵢ) = xᵢ`,
`e_q` is the canonical example of `q`, `core(e)` is the core of the data
example `e`, and `⊕` is the symmetric difference of sets of facts.

Relation symbols and variables are both named by natural numbers.
-/

namespace Problem

/-- A fact / atom `R(a₁,…,a_m)`: a relation symbol (a natural number) together
with its argument tuple. In a CQ the arguments are variables (no constants). -/
abbrev Fact := ℕ × List ℕ

/-- A conjunctive query `q(x₁,…,x_k) :- α₁,…,α_m`: the sequence of answer
variables and the list of body atoms. -/
structure CQ where
  answerVars : List ℕ
  body : List Fact
  deriving DecidableEq, Repr

/-- An instance of the problem: the two queries `q₁`, `q₂` and the bound `n`. -/
structure Instance where
  q1 : CQ
  q2 : CQ
  bound : ℕ
  deriving DecidableEq, Repr

/-! ## Size -/

/-- Length of the binary representation of a natural number (`0` has length 1). -/
def numSize (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Size of an atom: its relation symbol and each of its arguments, written in
binary, plus one for the atom itself. -/
def factSize (f : Fact) : ℕ := 1 + numSize f.1 + (f.2.map numSize).sum

/-- Size of a CQ: the answer variables and the atoms of the body. -/
def cqSize (q : CQ) : ℕ :=
  1 + (q.answerVars.map numSize).sum + (q.body.map factSize).sum

/-- Size of an instance: the sizes of both queries plus the binary length of `n`. -/
def size (x : Instance) : ℕ := cqSize x.q1 + cqSize x.q2 + numSize x.bound

/-! ## Data examples, homomorphisms, cores -/

/-- A database instance: a finite set of facts. -/
abbrev DBInstance := Finset Fact

/-- The active domain `adom(I)`: all values used in facts of `I`. -/
def adom (I : DBInstance) : Finset ℕ := I.biUnion (fun f => f.2.toFinset)

/-- Image of a database instance under a map on values. -/
def mapInst (h : ℕ → ℕ) (I : DBInstance) : DBInstance :=
  I.image (fun f => (f.1, f.2.map h))

/-- `h` is a homomorphism of data examples `(I, a) → (J, b)`: it preserves all
facts and sends the distinguished tuple `a` to `b`. -/
def IsHom (h : ℕ → ℕ) (I : DBInstance) (a : List ℕ) (J : DBInstance) (b : List ℕ) :
    Prop :=
  (∀ f ∈ I, (f.1, f.2.map h) ∈ J) ∧ a.map h = b

/-- `(I, a) → (J, b)`: there is a homomorphism of data examples. -/
def HomTo (I : DBInstance) (a : List ℕ) (J : DBInstance) (b : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, IsHom h I a J b

/-- The data example `(I, a)` is a core: every homomorphism `(I, a) → (I, a)`
is surjective (onto `adom(I)`). -/
def IsCoreExample (I : DBInstance) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom h I a I a → ∀ v ∈ adom I, ∃ u ∈ adom I, h u = v

/-- `C` is (the instance of) a core of the data example `(I, a)`: `C ⊆ I`,
`(C, a)` is a core, and `(I, a)` and `(C, a)` are homomorphically equivalent. -/
def IsCoreOf (C I : DBInstance) (a : List ℕ) : Prop :=
  C ⊆ I ∧ IsCoreExample C a ∧ HomTo I a C a ∧ HomTo C a I a

/-- The database instance `I_q` of the canonical example `e_q = (I_q, x)`
of a CQ `q(x)`: the set of atoms of `q`, read as facts over the variables. -/
def canonInst (q : CQ) : DBInstance := q.body.toFinset

/-! ## Edit distance -/

/-- `edit-dist(q₁, q₂) ≤ n` (Definition 5.4): for cores `C₁` of `e_{q₁}` and
`C₂` of `e_{q₂}`, there is a bijective variable renaming `ρ` with
`ρ(yᵢ) = xᵢ` for all `i` such that `|C₁ ⊕ ρ(C₂)| ≤ n`. -/
def EditDistLe (q₁ q₂ : CQ) (n : ℕ) : Prop :=
  ∃ C₁ C₂ : DBInstance, ∃ ρ : Equiv.Perm ℕ,
    IsCoreOf C₁ (canonInst q₁) q₁.answerVars ∧
    IsCoreOf C₂ (canonInst q₂) q₂.answerVars ∧
    q₂.answerVars.map ρ = q₁.answerVars ∧
    (symmDiff C₁ (mapInst ρ C₂)).card ≤ n

/-! ## Well-formedness of the input -/

/-- Safety: every answer variable occurs in some atom of the body. -/
def Safe (q : CQ) : Prop :=
  ∀ x ∈ q.answerVars, ∃ f ∈ q.body, x ∈ f.2

/-- The CQ is well formed for Section 5: it is safe and its sequence of answer
variables is repetition-free. -/
def WellFormedCQ (q : CQ) : Prop :=
  Safe q ∧ q.answerVars.Nodup

/-- Both queries are over a common schema: every relation symbol is used with a
single arity throughout `q₁` and `q₂`. -/
def CommonSchema (q₁ q₂ : CQ) : Prop :=
  ∀ f ∈ q₁.body ++ q₂.body, ∀ g ∈ q₁.body ++ q₂.body,
    f.1 = g.1 → f.2.length = g.2.length

/-- The input is well formed: `q₁` and `q₂` are well-formed CQs over a common
schema and of the same arity `k`. -/
def WellFormed (x : Instance) : Prop :=
  WellFormedCQ x.q1 ∧ WellFormedCQ x.q2 ∧ CommonSchema x.q1 x.q2 ∧
    x.q1.answerVars.length = x.q2.answerVars.length

/-- Yes-instances: well-formed inputs `(q₁, q₂, n)` with `edit-dist(q₁, q₂) ≤ n`. -/
def IsYes (x : Instance) : Prop :=
  WellFormed x ∧ EditDistLe x.q1 x.q2 x.bound

end Problem
