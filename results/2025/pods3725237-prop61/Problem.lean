import Mathlib

/-!
# Containment of Boolean CRPQs of the form `x –K→ y ⫅? ⋀_{j ∈ ⟦1,p⟧} x –L_j→ y`

The family of decision problems of Proposition 6.1 of
"Minimizing Conjunctive Regular Path Queries" (Figueira, Morvan, Romero):
for a fixed finite alphabet `𝔸`, decide, given regular languages `K, L_1, …, L_p` over `𝔸`
(each described by an NFA), satisfying

  (1) none of `K, L_1, …, L_p` is empty or contains the empty word `ε`, and
  (2) there is no `i` with `𝔸* L_i 𝔸* = 𝔸* (⋂_j L_j) 𝔸*`,

whether the Boolean CRPQ `γ₁() = x –K→ y` is contained in the Boolean CRPQ
`γ₂() = ⋀_{j ∈ ⟦1,p⟧} x –L_j→ y`.
-/

namespace Problem

/-! ## The fixed part: the alphabet -/

/-- The fixed part of the input: the finite alphabet `𝔸`, given by its number of letters `k`;
the letters are `0, …, k-1`, i.e. the alphabet is `Fin k`. -/
abbrev Param : Type := ℕ

/-- The alphabet `𝔸` described by a parameter value. -/
abbrev Alphabet (k : Param) : Type := Fin k

/-! ## The measured part: NFAs for the languages `K, L_1, …, L_p` -/

/-- A nondeterministic finite automaton given as concrete data: states are the natural numbers
`0, …, numStates - 1`, letters are natural numbers (indices into the alphabet), a transition
`(p, a, q)` goes from state `p` to state `q` reading letter `a`. -/
structure NFAData where
  numStates : ℕ
  transitions : List (ℕ × ℕ × ℕ)
  initial : List ℕ
  final : List ℕ
  deriving DecidableEq, Repr

/-- An instance: the NFA describing `K` and the list of NFAs describing `L_1, …, L_p`
(so `p` is the length of the list). -/
structure Instance where
  K : NFAData
  Ls : List NFAData
  deriving DecidableEq, Repr

/-! ## Size -/

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an NFA: one unit plus the binary length of the number of states, plus, for every
transition, the binary lengths of its two states and its letter, plus the binary lengths of the
initial and of the final states. -/
def NFAData.size (A : NFAData) : ℕ :=
  1 + bitLength A.numStates
    + (A.transitions.map fun t => bitLength t.1 + bitLength t.2.1 + bitLength t.2.2).sum
    + (A.initial.map bitLength).sum
    + (A.final.map bitLength).sum

/-- Size of an instance: the sum of the sizes of the NFAs for `K, L_1, …, L_p`, plus one. -/
def size (I : Instance) : ℕ :=
  1 + I.K.size + (I.Ls.map NFAData.size).sum

/-! ## Semantics of the NFAs -/

/-- An NFA is well formed over the alphabet with `k` letters if every state it mentions is
smaller than its number of states and every letter it mentions is smaller than `k`. -/
def NFAData.WellFormed (k : Param) (A : NFAData) : Prop :=
  (∀ t ∈ A.transitions, t.1 < A.numStates ∧ t.2.1 < k ∧ t.2.2 < A.numStates) ∧
  (∀ q ∈ A.initial, q < A.numStates) ∧
  (∀ q ∈ A.final, q < A.numStates)

/-- The NFA (in the sense of Mathlib) over the alphabet `Fin k`, with states `ℕ`,
described by the data. -/
def NFAData.toNFA (k : Param) (A : NFAData) : NFA (Alphabet k) ℕ where
  step p a := {q | (p, a.val, q) ∈ A.transitions}
  start := {q | q ∈ A.initial}
  accept := {q | q ∈ A.final}

/-- The regular language over `𝔸 = Fin k` recognized by the NFA described by the data. -/
def NFAData.lang (k : Param) (A : NFAData) : Language (Alphabet k) :=
  (A.toNFA k).accepts

/-! ## Graph databases, Boolean CRPQs, and containment -/

/-- A (finite) graph database over the alphabet `𝔸 = Fin k`: nodes `Fin n`, and a finite set of
labelled edges `E(G) ⊆ V(G) × 𝔸 × V(G)`. -/
structure GraphDB (k : Param) where
  n : ℕ
  edges : Finset (Fin n × Alphabet k × Fin n)

/-- `G.PathLabel u w v`: there is a directed path from `u` to `v` in `G` labelled by the word `w`
(the empty path, from `u` to `u`, is labelled by `ε`). -/
def GraphDB.PathLabel {k : Param} (G : GraphDB k) : Fin G.n → List (Alphabet k) → Fin G.n → Prop
  | u, [], v => u = v
  | u, a :: w, v => ∃ u', (u, a, u') ∈ G.edges ∧ G.PathLabel u' w v

/-- A CRPQ atom `x –L→ y` over variables `Fin m`. -/
structure Atom (k : Param) (m : ℕ) where
  src : Fin m
  lang : Language (Alphabet k)
  tgt : Fin m

/-- A Boolean CRPQ over the alphabet `Fin k`, with variables `Fin m` (all existentially
quantified, no output variable) and a finite conjunction of atoms. -/
structure BoolCRPQ (k : Param) where
  m : ℕ
  atoms : List (Atom k m)

/-- A graph database `G` satisfies a Boolean CRPQ `γ` if there is a mapping `f` from the
variables of `γ` to the nodes of `G` such that for every atom `x –L→ y` there is a path from
`f x` to `f y` labelled by a word of `L`. -/
def BoolCRPQ.Satisfies {k : Param} (γ : BoolCRPQ k) (G : GraphDB k) : Prop :=
  ∃ f : Fin γ.m → Fin G.n, ∀ α ∈ γ.atoms, ∃ w ∈ α.lang, G.PathLabel (f α.src) w (f α.tgt)

/-- Containment `γ ⫅ γ'` of Boolean CRPQs: every graph database satisfying `γ` satisfies `γ'`. -/
def BoolCRPQ.Contained {k : Param} (γ γ' : BoolCRPQ k) : Prop :=
  ∀ G : GraphDB k, γ.Satisfies G → γ'.Satisfies G

/-- The two variables `x` and `y` of the queries of the instance. -/
def varX : Fin 2 := 0
/-- The two variables `x` and `y` of the queries of the instance. -/
def varY : Fin 2 := 1

/-- `γ₁() = x –K→ y`. -/
def Instance.gamma1 (k : Param) (I : Instance) : BoolCRPQ k where
  m := 2
  atoms := [⟨varX, I.K.lang k, varY⟩]

/-- `γ₂() = ⋀_{j ∈ ⟦1,p⟧} x –L_j→ y`. -/
def Instance.gamma2 (k : Param) (I : Instance) : BoolCRPQ k where
  m := 2
  atoms := I.Ls.map fun A => ⟨varX, A.lang k, varY⟩

/-! ## The conditions restricting the instances -/

/-- The language `𝔸* L 𝔸*` of words having a factor in `L`. -/
def factorClosure {k : Param} (L : Language (Alphabet k)) : Language (Alphabet k) :=
  {w | ∃ u x v, x ∈ L ∧ w = u ++ x ++ v}

/-- The intersection `⋂_{j ∈ ⟦1,p⟧} L_j` of the languages of the list
(the full language `𝔸*` if the list is empty). -/
def interLangs (k : Param) (Ls : List NFAData) : Language (Alphabet k) :=
  {w | ∀ A ∈ Ls, w ∈ A.lang k}

/-- Condition (1): the language is nonempty and does not contain `ε`. -/
def NonemptyNoEps {k : Param} (L : Language (Alphabet k)) : Prop :=
  (∃ w, w ∈ L) ∧ [] ∉ L

/-- The restrictions of the paper on the instances: every NFA is well formed over `𝔸`,
(1) no language among `K` or the `L_i`'s is empty or contains `ε`, and
(2) there is no `i` such that `𝔸* L_i 𝔸* = 𝔸* (⋂_j L_j) 𝔸*`. -/
def Instance.Valid (k : Param) (I : Instance) : Prop :=
  I.K.WellFormed k ∧ (∀ A ∈ I.Ls, A.WellFormed k) ∧
  NonemptyNoEps (I.K.lang k) ∧ (∀ A ∈ I.Ls, NonemptyNoEps (A.lang k)) ∧
  ¬ ∃ A ∈ I.Ls, factorClosure (A.lang k) = factorClosure (interLangs k I.Ls)

/-! ## The decision problem -/

/-- Yes-instances over the fixed alphabet `Fin k`: the instance satisfies the restrictions of
Proposition 6.1 and `γ₁() = x –K→ y` is contained in `γ₂() = ⋀_j x –L_j→ y`. -/
def IsYes (k : Param) (I : Instance) : Prop :=
  I.Valid k ∧ (I.gamma1 k).Contained (I.gamma2 k)

end Problem
