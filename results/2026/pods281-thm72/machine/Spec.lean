import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 7.2: `CQNext[Σ, V]` is NP-hard for `V ∈ {V_elem, V^w_elem, V_{Q,D}}`

Instances `(D, Q, S, th)` of `Problem.Instance` are encoded as bit strings, field by field:

* a natural number (data value, relation name, variable) in binary, `encNat`;
* a list with `encList`, which frames every element;
* a tuple `R(a₁, …, a_k)` and an atom `R(x₁, …, x_k)` as the pair of the binary relation name
  and the list of binary values or variables;
* a CQ as the pair of its head list and its list of body atoms;
* the threshold with `encRat`, the pair of the binary signed numerator and binary denominator;
* an instance as the tuple of its database, its query, its set `S` and its threshold.

The encoded length and `Problem.size` are linearly related in both directions.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Tuples `R(a₁, …, a_k)`: the binary relation name, then the list of binary data values. -/
enc_structure encFact : Problem.Fact where rel : encNat, vals : (encList encNat)

/-- Atoms `R(x₁, …, x_k)`: the binary relation name, then the list of binary variables. -/
enc_structure encAtom : Problem.Atom where rel : encNat, vars : (encList encNat)

/-- CQs: the list of binary head variables, then the list of encoded body atoms. -/
enc_structure encCQ : Problem.CQ where head : (encList encNat), body : (encList encAtom)

/-- Instances `(D, Q, S, th)`: the list of encoded tuples of `D`, the encoded query, the list
of the answers of `S` (each a list of binary values), and the rational threshold. -/
enc_structure encInstance : Problem.Instance where
  db : (encList encFact), query : encCQ, S : (encList (encList encNat)), threshold : encRat

/-- The encoding of the instances of `CQNext[Σ, V]` as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ## Length of the encoding -/

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [encNat_apply, Nat.size_eq_bits_len]

theorem size_le_bits (n : ℕ) : n.size ≤ Problem.bits n := le_max_right _ _

theorem bits_le_size (n : ℕ) : Problem.bits n ≤ n.size + 1 := by
  unfold Problem.bits; omega

/-- Encoded length of a list of numbers, in terms of `listSize`. -/
theorem length_encList_encNat_le (l : List ℕ) :
    (encList encNat l).length ≤ 3 * Problem.listSize l := by
  rw [length_encList]
  unfold Problem.listSize
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, length_encNat] at ih ⊢
    have := size_le_bits a
    have : 1 ≤ Problem.bits a := le_max_left _ _
    omega

theorem listSize_le_length_encList_encNat (l : List ℕ) :
    Problem.listSize l ≤ (encList encNat l).length + 1 := by
  rw [length_encList]
  unfold Problem.listSize
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, length_encNat] at ih ⊢
    have := bits_le_size a
    omega

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * f.rel.size + 1 + (encList encNat f.vals).length := by
  rw [encFact_apply, encFactFields, length_encPair, length_encNat]

theorem length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * a.rel.size + 1 + (encList encNat a.vars).length := by
  rw [encAtom_apply, encAtomFields, length_encPair, length_encNat]

theorem length_encCQ (q : Problem.CQ) :
    (encCQ q).length = 2 * (encList encNat q.head).length + 1 + (encList encAtom q.body).length := by
  rw [encCQ_apply, encCQFields, length_encPair]

theorem length_encInstance (i : Problem.Instance) :
    (encInstance i).length = 2 * (encList encFact i.db).length + 1 +
      (2 * (encCQ i.query).length + 1 +
        (2 * (encList (encList encNat) i.S).length + 1 + (encRat i.threshold).length)) := by
  simp only [encInstance_apply, encInstanceFields, length_encPair]

/-- Linear upper bound on an encoded list from an elementwise bound. -/
theorem length_encList_le_of {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (k : ℕ)
    (h : ∀ a, 2 * (e a).length + 1 ≤ k * s a) (l : List α) :
    (encList e l).length ≤ k * (l.map s).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := h a
    nlinarith

/-- Linear lower bound on an encoded list from an elementwise bound. -/
theorem le_length_encList_of {α : Type} (e : α ↪ List Bool) (s : α → ℕ)
    (h : ∀ a, s a ≤ 2 * (e a).length + 1) (l : List α) :
    (l.map s).sum ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := h a
    omega

theorem length_encRat_le' (r : ℚ) :
    (encRat r).length ≤ 3 * (Problem.bits r.num.natAbs + Problem.bits r.den + 1) := by
  rw [length_encRat]
  have := size_le_bits r.num.natAbs
  have := size_le_bits r.den
  omega

theorem le_length_encRat (r : ℚ) :
    Problem.bits r.num.natAbs + Problem.bits r.den + 1 ≤ (encRat r).length := by
  rw [length_encRat]
  have := bits_le_size r.num.natAbs
  have := bits_le_size r.den
  omega

theorem length_enc_le_size (i : Problem.Instance) : (enc i).length ≤ 20 * (Problem.size i + 1) := by
  have hdb := length_encList_le_of encFact
    (fun f : Problem.Fact => 1 + Problem.bits f.rel + Problem.listSize f.vals) 6 (fun f => by
      rw [length_encFact]
      have := size_le_bits f.rel
      have := length_encList_encNat_le f.vals
      omega) i.db
  have hbody := length_encList_le_of encAtom
    (fun a : Problem.Atom => 1 + Problem.bits a.rel + Problem.listSize a.vars) 6 (fun a => by
      rw [length_encAtom]
      have := size_le_bits a.rel
      have := length_encList_encNat_le a.vars
      omega) i.query.body
  have hS := length_encList_le_of (encList encNat) Problem.listSize 7 (fun l => by
      have := length_encList_encNat_le l
      have : 1 ≤ Problem.listSize l := by unfold Problem.listSize; omega
      omega) i.S
  have hhead := length_encList_encNat_le i.query.head
  have hth := length_encRat_le' i.threshold
  have hq := length_encCQ i.query
  have hi := length_encInstance i
  unfold enc
  unfold Problem.size
  omega

theorem size_le_length_enc (i : Problem.Instance) : Problem.size i ≤ 2 * ((enc i).length + 1) := by
  have hdb := le_length_encList_of encFact
    (fun f : Problem.Fact => 1 + Problem.bits f.rel + Problem.listSize f.vals) (fun f => by
      rw [length_encFact]
      have := bits_le_size f.rel
      have := listSize_le_length_encList_encNat f.vals
      omega) i.db
  have hbody := le_length_encList_of encAtom
    (fun a : Problem.Atom => 1 + Problem.bits a.rel + Problem.listSize a.vars) (fun a => by
      rw [length_encAtom]
      have := bits_le_size a.rel
      have := listSize_le_length_encList_encNat a.vars
      omega) i.query.body
  have hS := le_length_encList_of (encList encNat) Problem.listSize (fun l => by
      have := listSize_le_length_encList_encNat l
      omega) i.S
  have hhead := listSize_le_length_encList_encNat i.query.head
  have hth := le_length_encRat i.threshold
  have hq := length_encCQ i.query
  have hi := length_encInstance i
  unfold enc
  unfold Problem.size
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨20, 1, fun i => by simpa using length_enc_le_size i⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨2, 1, fun i => by simpa using size_le_length_enc i⟩

end Spec

/-- Theorem 7.2: for each of the three kinds of volume assignment `V ∈ {V_elem, V^w_elem,
V_{Q,D}}`, there is a schema `Σ` and a volume assignment `V` of that kind such that the decision
version of `CQNext[Σ, V]`, restricted to ACQs and `S = ∅`, is NP-hard under polynomial-time
many-one reductions, for the encoding `Spec.enc` of its instances. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
