import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

/-!
# Statement of Theorem 6.3 (second sentence): `eval-#^fms_ACQ` is #P-hard

This file fixes a binary encoding `Spec.enc` of the instances `(q, k, D)` of
`eval-#^fms_ACQ` (`Problem.Instance`) and states, with the library's notion of #P-hardness
under metric reductions (`Cslib.Complexity.SharpPMetricHard`), that `Problem.count` is
#P-hard. Answers are natural numbers encoded in binary (`Turing.MultiTapeTM.encNat`).

The encoding is built from the library's encoding combinators:

* a natural number (a variable, constant or relation name, or `k`) is encoded in binary,
  least significant bit first (`encNat`);
* a term is a tag bit (`false` for a variable, `true` for a constant) followed by the binary
  encoding of its index (`encSum encNat encNat`);
* an atom `R(t₁, …, tₙ)` is the pair of `R` and the list of its terms; a fact `R(c₁, …, cₙ)`
  is the pair of `R` and the list of its constants (`encPair`, `encList`);
* a query is the list of its atoms, in the given order (`encList`);
* a database is the list of the encodings of its facts, sorted in lexicographic order on bit
  strings (so that it does not depend on any representation of the finite set), each one framed;
* an instance is the triple `(q, (k, D))` (`encPair`).

Both length bounds `enc_length_le` and `size_le_enc` are linear.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ## Equivalences with tuples -/

/-- A term as a sum: variables on the left, constants on the right. -/
def termEquiv : Term ≃ ℕ ⊕ ℕ where
  toFun
    | .var x => .inl x
    | .const c => .inr c
  invFun
    | .inl x => .var x
    | .inr c => .const c
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

/-- An atom as the pair of its relation name and its list of terms. -/
def atomEquiv : Atom ≃ ℕ × List Term where
  toFun a := (a.rel, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A fact as the pair of its relation name and its list of constants. -/
def factEquiv : Fact ≃ ℕ × List ℕ where
  toFun f := (f.rel, f.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An instance as the triple `(q, (k, D))`. -/
def instanceEquiv : Instance ≃ CQ × (ℕ × Database) where
  toFun i := (i.query, (i.k, i.db))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## The encoding -/

/-- A term: tag bit `false` (variable) or `true` (constant), then the index in binary. -/
def encTerm : Term ↪ List Bool := encOfEquiv termEquiv (encSum encNat encNat)

/-- An atom: its relation name in binary, framed, then its framed terms. -/
def encAtom : Atom ↪ List Bool := encOfEquiv atomEquiv (encPair encNat (encList encTerm))

/-- A fact: its relation name in binary, framed, then its framed constants in binary. -/
def encFact : Fact ↪ List Bool := encOfEquiv factEquiv (encPair encNat (encList encNat))

/-- A query: the concatenation of its framed atoms, in the order of the list. -/
def encCQ : CQ ↪ List Bool := encList encAtom

/-- The encodings of the facts of a database, sorted lexicographically. -/
def factCodes (D : Database) : List (List Bool) := (D.val.map encFact).sort (· ≤ ·)

lemma factCodes_injective : Function.Injective factCodes := by
  intro D D' h
  have h' : D.val.map encFact = D'.val.map encFact := by
    rw [← Multiset.sort_eq (D.val.map encFact) (· ≤ ·),
      ← Multiset.sort_eq (D'.val.map encFact) (· ≤ ·)]
    exact congrArg _ h
  exact Finset.val_injective (Multiset.map_injective encFact.injective h')

/-- A database: the concatenation of the framed encodings of its facts, in lexicographic order
of these encodings. -/
def encDatabase : Database ↪ List Bool :=
  ⟨fun D => encList encBits (factCodes D), fun _ _ h =>
    factCodes_injective ((encList encBits).injective h)⟩

/-- **The encoding of the instances**: the framed query, then the framed number `k` in binary,
then the database. -/
def enc : Instance ↪ List Bool :=
  encOfEquiv instanceEquiv (encPair encCQ (encPair encNat encDatabase))

/-! ## Lengths of the encodings -/

lemma length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, length_frame, ih]

lemma length_encTerm_le (t : Term) : (encTerm t).length ≤ Term.size t := by
  cases t <;> simp [encTerm, termEquiv, Term.size, Nat.size_eq_bits_len, numSize] <;> omega

lemma size_le_length_encTerm (t : Term) : Term.size t ≤ (encTerm t).length + 1 := by
  cases t <;> simp [encTerm, termEquiv, Term.size, Nat.size_eq_bits_len, numSize] <;> omega

lemma two_le_termSize (t : Term) : 2 ≤ Term.size t := by
  cases t <;> simp [Term.size, numSize] <;> omega

lemma one_le_numSize (n : ℕ) : 1 ≤ numSize n := le_max_left _ _

lemma size_le_numSize (n : ℕ) : n.size ≤ numSize n := le_max_right _ _

lemma numSize_le_size (n : ℕ) : numSize n ≤ n.size + 1 := by
  unfold numSize; omega

lemma length_encAtom (a : Atom) : (encAtom a).length =
    2 * a.rel.size + 1 + (a.args.map fun t => 2 * (encTerm t).length + 1).sum := by
  simp [encAtom, atomEquiv, Nat.size_eq_bits_len, length_encList]

lemma length_encFact (f : Fact) : (encFact f).length =
    2 * f.rel.size + 1 + (f.args.map fun c => 2 * c.size + 1).sum := by
  simp [encFact, factEquiv, Nat.size_eq_bits_len, length_encList]

lemma length_encDatabase (D : Database) :
    (encDatabase D).length = ∑ f ∈ D, (2 * (encFact f).length + 1) := by
  change (encList encBits (factCodes D)).length = _
  rw [length_encList]
  have h := congrArg (fun m : Multiset (List Bool) => (m.map
      fun c => 2 * (encBits c).length + 1).sum) (Multiset.sort_eq (D.val.map encFact) (· ≤ ·))
  simp only [Multiset.map_coe, Multiset.sum_coe, Multiset.map_map] at h
  rw [factCodes, h]
  rfl

lemma length_enc (i : Instance) : (enc i).length =
    2 * (encCQ i.query).length + 1 + (2 * i.k.size + 1 + (encDatabase i.db).length) := by
  simp [enc, instanceEquiv, Nat.size_eq_bits_len]

/-! ## Upper bound on the length of the encoding -/

lemma length_encAtom_le (a : Atom) : (encAtom a).length ≤ 3 * Atom.size a := by
  rw [length_encAtom, Atom.size, Nat.mul_add, ← List.sum_map_mul_left]
  have h1 := size_le_numSize a.rel
  have h2 := one_le_numSize a.rel
  have h3 : (a.args.map fun t => 2 * (encTerm t).length + 1).sum ≤
      (a.args.map fun t => 3 * Term.size t).sum :=
    List.sum_le_sum fun t _ => by
      have := length_encTerm_le t; have := two_le_termSize t; omega
  omega

lemma one_le_atomSize (a : Atom) : 1 ≤ Atom.size a := by
  have := one_le_numSize a.rel; unfold Atom.size; omega

lemma length_encFact_le (f : Fact) : (encFact f).length ≤ 3 * Fact.size f := by
  rw [length_encFact, Fact.size, Nat.mul_add, ← List.sum_map_mul_left]
  have h1 := size_le_numSize f.rel
  have h2 := one_le_numSize f.rel
  have h3 : (f.args.map fun c => 2 * c.size + 1).sum ≤
      (f.args.map fun c => 3 * numSize c).sum :=
    List.sum_le_sum fun c _ => by
      have := size_le_numSize c; have := one_le_numSize c; omega
  omega

lemma one_le_factSize (f : Fact) : 1 ≤ Fact.size f := by
  have := one_le_numSize f.rel; unfold Fact.size; omega

lemma length_encCQ_le (q : CQ) : (encCQ q).length ≤ 7 * (q.map Atom.size).sum := by
  rw [encCQ, length_encList, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun a _ => by
    have := length_encAtom_le a; have := one_le_atomSize a; omega

lemma length_encDatabase_le (D : Database) :
    (encDatabase D).length ≤ 7 * ∑ f ∈ D, f.size := by
  rw [length_encDatabase, Finset.mul_sum]
  exact Finset.sum_le_sum fun f _ => by
    have := length_encFact_le f; have := one_le_factSize f; omega

/-- The encoding has length linear in the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨16, 1, fun i => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have := length_encCQ_le i.query
  have := length_encDatabase_le i.db
  have := size_le_numSize i.k
  have := one_le_numSize i.k
  omega

/-! ## Lower bound on the length of the encoding -/

lemma atomSize_le (a : Atom) : Atom.size a ≤ (encAtom a).length := by
  rw [length_encAtom, Atom.size]
  have h1 := numSize_le_size a.rel
  have h3 : (a.args.map Term.size).sum ≤
      (a.args.map fun t => 2 * (encTerm t).length + 1).sum :=
    List.sum_le_sum fun t _ => by have := size_le_length_encTerm t; omega
  omega

lemma factSize_le (f : Fact) : Fact.size f ≤ (encFact f).length := by
  rw [length_encFact, Fact.size]
  have h1 := numSize_le_size f.rel
  have h3 : (f.args.map numSize).sum ≤ (f.args.map fun c => 2 * c.size + 1).sum :=
    List.sum_le_sum fun c _ => by have := numSize_le_size c; omega
  omega

lemma cqSize_le (q : CQ) : (q.map Atom.size).sum ≤ (encCQ q).length := by
  rw [encCQ, length_encList]
  exact List.sum_le_sum fun a _ => by have := atomSize_le a; omega

lemma dbSize_le (D : Database) : ∑ f ∈ D, f.size ≤ (encDatabase D).length := by
  rw [length_encDatabase]
  exact Finset.sum_le_sum fun f _ => by have := factSize_le f; omega

/-- The size of an instance is at most the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one, one_mul, Problem.size]
  have := cqSize_le i.query
  have := dbSize_le i.db
  have := numSize_le_size i.k
  omega

end Spec

/-- **Theorem 6.3, second sentence** (Bienvenu, Figueira, Lafourcade, PODS 2025):
`eval-#^fms_ACQ`, with the query part of the input, is #P-hard. Instances are encoded by
`Spec.enc` and answers in binary; hardness is under metric (one-query polynomial-time)
reductions. -/
def MainStatement : Prop :=
  Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat Problem.count
