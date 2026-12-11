import Problem
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Corollary 6.4: evaluation of PGQext is NL-complete (data complexity)

Instances `(D, ā)` of `Problem` are encoded as bit strings with the framed encodings of the
library (`Turing.MultiTapeTM.frame`, `encList`, `encPair`):

* a domain element `n : ℕ` by its binary digits, least significant first (`encNat`);
* a tuple by `encList encNat`, the concatenation of its framed entries;
* a relation `R : Finset (List ℕ)` by the list of its tuples in increasing lexicographic order
  (`Finset.sort`), encoded with `encList encTuple`;
* a database by `encList encRel`, its relations in schema order;
* an instance by `encPair encDb encTuple`: the framed database followed by the candidate tuple.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of a tuple of domain elements: the concatenation of the framed binary encodings of
its entries. -/
def encTuple : List ℕ ↪ List Bool := encList encNat

/-- The tuples of a relation, listed in increasing lexicographic order. -/
def relList (R : Finset (List ℕ)) : List (List ℕ) := R.sort (· ≤ ·)

lemma relList_injective : Function.Injective relList := fun R R' h => by
  rw [← Finset.sort_toFinset R (· ≤ ·), ← Finset.sort_toFinset R' (· ≤ ·)]
  exact congrArg List.toFinset h

/-- Encoding of a relation: its tuples in increasing lexicographic order, each tuple framed. -/
def encRel : Finset (List ℕ) ↪ List Bool :=
  ⟨fun R => encList encTuple (relList R), (encList encTuple).injective.comp relList_injective⟩

/-- Encoding of a database: its relations in order, each relation framed. -/
def encDb : List (Finset (List ℕ)) ↪ List Bool := encList encRel

/-- The equivalence between instances and pairs (database, candidate tuple). -/
def toPair : Problem.Instance ≃ List (Finset (List ℕ)) × List ℕ where
  toFun x := (x.db, x.tuple)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encoding of an instance `(D, ā)`: the framed encoding of the database `D` followed by the
encoding of the candidate tuple `ā`. -/
def enc : Problem.Instance ↪ List Bool :=
  toPair.toEmbedding.trans (encPair encDb encTuple)

/-! ### Length bounds -/

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, length_frame]

lemma bits_length_le (n : ℕ) : n.bits.length ≤ Problem.bitLength n := by
  rw [Nat.size_eq_bits_len, Problem.bitLength, Nat.size_le]
  exact Nat.lt_log2_self

lemma bitLength_le (n : ℕ) : Problem.bitLength n ≤ n.bits.length + 1 := by
  rw [Nat.size_eq_bits_len, Problem.bitLength]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn.ne'
    have h2 : n < 2 ^ n.size := Nat.lt_size_self n
    have : n.log2 < n.size := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by omega)
    omega

lemma sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) ih

lemma encTuple_le (t : List ℕ) : (encTuple t).length ≤ 3 * Problem.tupleSize t := by
  rw [encTuple, length_encList, Problem.tupleSize]
  have : (t.map fun a => 2 * (encNat a).length + 1).sum ≤
      (t.map fun a => 3 * Problem.bitLength a).sum :=
    sum_map_le _ _ _ fun a => by
      have := bits_length_le a
      have : 1 ≤ Problem.bitLength a := Nat.le_add_left 1 _
      simp only [encNat_apply]; omega
  rw [List.sum_map_mul_left] at this
  omega

lemma tupleSize_le (t : List ℕ) : Problem.tupleSize t ≤ (encTuple t).length + 1 := by
  rw [encTuple, length_encList, Problem.tupleSize]
  have : (t.map Problem.bitLength).sum ≤ (t.map fun a => 2 * (encNat a).length + 1).sum :=
    sum_map_le _ _ _ fun a => by have := bitLength_le a; simp only [encNat_apply]; omega
  omega

/-- Size of a relation as counted in `Problem.size`. -/
def relSize (R : Finset (List ℕ)) : ℕ := 1 + ∑ t ∈ R, Problem.tupleSize t

lemma sum_relList (R : Finset (List ℕ)) (f : List ℕ → ℕ) :
    ((relList R).map f).sum = ∑ t ∈ R, f t := by
  conv_rhs => rw [← Finset.sort_toFinset R (· ≤ ·)]
  rw [List.sum_toFinset _ (Finset.sort_nodup R _)]
  rfl

lemma encRel_le (R : Finset (List ℕ)) : (encRel R).length ≤ 7 * relSize R := by
  change (encList encTuple (relList R)).length ≤ _
  rw [length_encList, sum_relList, relSize, Nat.mul_add, Finset.mul_sum]
  have : ∑ t ∈ R, (2 * (encTuple t).length + 1) ≤ ∑ t ∈ R, 7 * Problem.tupleSize t :=
    Finset.sum_le_sum fun t _ => by
      have := encTuple_le t
      have : 1 ≤ Problem.tupleSize t := by simp [Problem.tupleSize]
      omega
  omega

lemma relSize_le (R : Finset (List ℕ)) : relSize R ≤ (encRel R).length + 1 := by
  change _ ≤ (encList encTuple (relList R)).length + 1
  rw [length_encList, sum_relList, relSize]
  have : ∑ t ∈ R, Problem.tupleSize t ≤ ∑ t ∈ R, (2 * (encTuple t).length + 1) :=
    Finset.sum_le_sum fun t _ => by have := tupleSize_le t; omega
  omega

lemma encDb_le (D : List (Finset (List ℕ))) :
    (encDb D).length ≤ 15 * (D.map relSize).sum := by
  rw [encDb, length_encList, ← List.sum_map_mul_left]
  exact sum_map_le _ _ _ fun R => by
    have := encRel_le R
    have : 1 ≤ relSize R := Nat.le_add_right 1 _
    omega

lemma dbSize_le (D : List (Finset (List ℕ))) :
    (D.map relSize).sum ≤ (encDb D).length := by
  rw [encDb, length_encList]
  exact sum_map_le _ _ _ fun R => by have := relSize_le R; omega

lemma size_eq (i : Problem.Instance) :
    Problem.size i = (i.db.map relSize).sum + Problem.tupleSize i.tuple := rfl

lemma length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encDb i.db).length + 1 + (encTuple i.tuple).length := by
  change (encPair encDb encTuple (i.db, i.tuple)).length = _
  exact length_encPair _

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨31, 1, fun i => ?_⟩
  rw [length_enc, size_eq, pow_one]
  have := encDb_le i.db
  have := encTuple_le i.tuple
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, size_eq, pow_one]
  have := dbSize_le i.db
  have := tupleSize_le i.tuple
  omega

end Spec

-- Corollary 6.4 (data complexity): for every fixed well-formed PGQext query over a schema,
-- evaluation is in `NL`; for some fixed query, it is `NL`-hard under logspace many-one
-- reductions.
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NL Spec.enc) ∧
  (∃ q, LogSpaceHard NL Spec.enc {i | Problem.IsYes q i})
