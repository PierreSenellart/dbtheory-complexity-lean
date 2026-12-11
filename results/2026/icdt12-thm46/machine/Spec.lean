import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# The bounded missing answer repair problem `MA^PJ_bound`: encoding and main statement

An encoding `Spec.enc` of the inputs `⟨Q, I, a, k⟩` of `MA^PJ_bound` (`Problem.Instance`) as bit
strings, built from the library's standard encodings: numbers in binary (`encNat`), lists as the
concatenation of their framed elements (`encList`), and tuples as framed components
(`encPair`, through `enc_structure`). Its length is linear in `Problem.size` and conversely
(`Spec.enc_length_le`, `Spec.size_le_enc`).

`MainStatement` is Theorem 4.6, item 1 of Comer and Tannen, *The Complexity of Finding Missing
Answer Repairs*: for every schema `Σ` containing a unary and a binary relation symbol,
`MA^PJ_bound` over `Σ` is in NP, and for some such schema it is NP-hard.
-/

open Turing.MultiTapeTM

namespace Spec

/-- Facts and atoms `R(t₁, …, tₖ)`: the framed binary index of `R`, followed by the list of the
terms `t₁, …, tₖ`, each in binary and framed. -/
def encFact : (ℕ × List ℕ) ↪ List Bool := encPair encNat (encList encNat)

/-- Queries `ans(head) :- body`: the framed encoding of the head (a list of binary variables),
followed by the encoding of the body (a list of atoms, encoded by `encFact`). -/
enc_structure encQuery : Problem.Query where
  head : (encList encNat), body : (encList encFact)

/-- Inputs `⟨Q, I, a, k⟩`: the framed encodings of the query, of the database (a list of facts,
encoded by `encFact`) and of the tuple (a list of binary constants), followed by the bound `k` in
binary. -/
enc_structure encInstance : Problem.Instance where
  query : encQuery, db : (encList encFact), tuple : (encList encNat), bound : encNat

/-- The encoding of the inputs of `MA^PJ_bound` as bit strings: `encInstance`. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ### Length of the encoding and size of the input -/

private theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private theorem size_le_bitLength (n : ℕ) : n.size ≤ Problem.bitLength n :=
  le_max_right _ _

private theorem bitLength_le (n : ℕ) : Problem.bitLength n ≤ n.size + 1 := by
  unfold Problem.bitLength; omega

private theorem one_le_bitLength (n : ℕ) : 1 ≤ Problem.bitLength n :=
  le_max_left _ _

private theorem natList_le (l : List ℕ) :
    (encList encNat l).length ≤ 2 * Problem.natListSize l ∧
      Problem.natListSize l ≤ 2 * (encList encNat l).length + 1 := by
  induction l with
  | nil => simp [Problem.natListSize]
  | cons n l ih =>
    have h1 := size_le_bitLength n
    have h2 := bitLength_le n
    simp only [Problem.natListSize, List.map_cons, List.sum_cons, encList_cons, List.length_append,
      length_frame, length_encNat] at ih ⊢
    omega

private theorem fact_le (p : ℕ × List ℕ) :
    (encFact p).length ≤ 2 * Problem.pairSize p ∧
      Problem.pairSize p ≤ 2 * (encFact p).length + 1 := by
  have h1 := size_le_bitLength p.1
  have h2 := bitLength_le p.1
  have h3 := natList_le p.2
  simp only [encFact, length_encPair, length_encNat, Problem.pairSize]
  omega

private theorem factList_le (l : List (ℕ × List ℕ)) :
    (encList encFact l).length ≤ 5 * Problem.pairListSize l ∧
      Problem.pairListSize l ≤ (encList encFact l).length + 1 := by
  induction l with
  | nil => simp [Problem.pairListSize]
  | cons p l ih =>
    have h := fact_le p
    have h' : 1 ≤ Problem.pairSize p := by unfold Problem.pairSize; omega
    simp only [Problem.pairListSize, List.map_cons, List.sum_cons, encList_cons,
      List.length_append, length_frame] at ih ⊢
    omega

private theorem one_le_natListSize (l : List ℕ) : 1 ≤ Problem.natListSize l := by
  unfold Problem.natListSize; omega

private theorem query_le (q : Problem.Query) :
    (encQuery q).length ≤ 5 * Problem.querySize q ∧
      Problem.querySize q ≤ (encQuery q).length + 1 := by
  have h1 := natList_le q.head
  have h2 := factList_le q.body
  have h3 := one_le_natListSize q.head
  simp only [encQuery_apply, encQueryFields, length_encPair, Problem.querySize]
  omega

/-- The encoded length is at most linear in the size of the input. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨10, 1, fun i => ?_⟩
  have h1 := query_le i.query
  have h2 := factList_le i.db
  have h3 := natList_le i.tuple
  have h4 := size_le_bitLength i.bound
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, length_encNat,
    Problem.size, pow_one]
  omega

/-- The size of the input is at most linear in its encoded length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨4, 1, fun i => ?_⟩
  have h1 := query_le i.query
  have h2 := factList_le i.db
  have h3 := natList_le i.tuple
  have h4 := bitLength_le i.bound
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, length_encNat,
    Problem.size, pow_one]
  omega

end Spec

open Cslib.Complexity in
/-- Theorem 4.6, item 1 (Comer and Tannen): for every EDB schema `Σ` containing a unary and a
binary relation symbol, `MA^PJ_bound` over `Σ` is in NP, and for some such `Σ` it is NP-hard, with
respect to the encoding `Spec.enc` of its inputs. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NP Spec.enc) ∧
  (∃ q, NPHard Spec.enc {i | Problem.IsYes q i})
