import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive

/-!
# Statement of Proposition 7.6: `RES_set(ab|bc|ca)` is NP-hard

Instances `(D, k)` of `Problem.Instance` are encoded as bit strings by `Spec.enc`:

* a letter is encoded by the tag of its constructor (`Spec.encLetter`):
  `a ↦ 0`, `b ↦ 10`, `c ↦ 11`;
* a fact `(v, x, v')` is the triple of its tail `v` and head `v'` in binary (`encNat`,
  least significant bit first) and its label `x`, as the framed tuple
  `encPair encNat (encPair encLetter encNat)` (`Spec.encFact`);
* a database `D` is the list of its facts in increasing lexicographic order of
  `(tail, label, head)`, with `a < b < c` (`Spec.sortedFacts`), encoded with `encList encFact`
  (`Spec.encDatabase`);
* an instance is the framed pair of its database and of `k` in binary (`Spec.enc`).

`MainStatement` states that the set of yes-instances is NP-hard under polynomial-time many-one
reductions with respect to this encoding.
-/

open Turing.MultiTapeTM

namespace Spec

open Problem

/-- Letters encoded by the tag of their constructor: `a ↦ [false]`, `b ↦ [true, false]`,
`c ↦ [true, true]`. -/
enc_inductive encLetter : Problem.Letter where
  | a
  | b
  | c

/-- A fact `(v, x, v')` encoded as the framed triple of its tail in binary, its label and its head
in binary. -/
def encFact : Fact ↪ List Bool := encPair encNat (encPair encLetter encNat)

/-- Index of a letter in the order `a < b < c`. -/
def letterIndex : Letter → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

theorem letterIndex_injective : Function.Injective letterIndex := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- The order `a < b < c` on letters, used to list the facts of a database. -/
instance letterLinearOrder : LinearOrder Letter :=
  LinearOrder.lift' letterIndex letterIndex_injective

/-- The sort key of a fact `(v, x, v')`: the triple itself, compared lexicographically. -/
def factKey (e : Fact) : ℕ ×ₗ Letter ×ₗ ℕ := toLex (e.1, toLex e.2)

/-- The fact with a given sort key. -/
def factOfKey (p : ℕ ×ₗ Letter ×ₗ ℕ) : Fact := ((ofLex p).1, ofLex (ofLex p).2)

theorem factOfKey_factKey (e : Fact) : factOfKey (factKey e) = e := rfl

/-- The facts of `D` listed once each, in increasing lexicographic order of
`(tail, label, head)` with `a < b < c`. -/
def sortedFacts (D : Database) : List Fact :=
  ((D.image factKey).sort (· ≤ ·)).map factOfKey

theorem mem_sortedFacts {D : Database} {e : Fact} : e ∈ sortedFacts D ↔ e ∈ D := by
  simp only [sortedFacts, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
    rwa [factOfKey_factKey]
  · intro he
    exact ⟨_, ⟨e, he, rfl⟩, factOfKey_factKey e⟩

theorem nodup_sortedFacts (D : Database) : (sortedFacts D).Nodup := by
  refine (Finset.sort_nodup _ _).map_on ?_
  intro p hp q hq h
  simp only [Finset.mem_sort, Finset.mem_image] at hp hq
  obtain ⟨e, -, rfl⟩ := hp
  obtain ⟨e', -, rfl⟩ := hq
  rw [factOfKey_factKey, factOfKey_factKey] at h
  rw [h]

theorem toFinset_sortedFacts (D : Database) : (sortedFacts D).toFinset = D := by
  ext e
  simp [mem_sortedFacts]

/-- A database encoded as the list of its facts in canonical order (`sortedFacts`), each
fact encoded by `encFact` and framed. -/
def encDatabase : Database ↪ List Bool :=
  ⟨fun D => encList encFact (sortedFacts D), fun D D' h => by
    rw [← toFinset_sortedFacts D, ← toFinset_sortedFacts D', (encList encFact).injective h]⟩

@[simp]
theorem encDatabase_apply (D : Database) : encDatabase D = encList encFact (sortedFacts D) := rfl

/-- An instance `(D, k)` encoded as the framed encoding of `D` (`encDatabase`) followed by `k` in
binary. -/
enc_structure enc : Problem.Instance where
  db : encDatabase,
  k : encNat

/-! ## Size bounds -/

theorem length_encLetter (x : Letter) : (encLetter x).length ≤ 2 := by
  cases x <;> decide

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem size_le_bitLength (n : ℕ) : n.size ≤ bitLength n := by
  rw [bitLength, Nat.size_le]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem bitLength_le_size (n : ℕ) : bitLength n ≤ n.size + 1 := by
  rw [bitLength]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nat.log 2 n < n.size := Nat.lt_size.2 (Nat.pow_log_le_self 2 hn.ne')
    omega

theorem length_encFact (e : Fact) :
    (encFact e).length = 2 * e.1.size + 1 + (2 * (encLetter e.2.1).length + 1 + e.2.2.size) := by
  rw [encFact, length_encPair, length_encPair, length_encNat, length_encNat]

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (∑ e ∈ i.db, (2 * (encFact e).length + 1)) + 1 + i.k.size := by
  rw [enc_apply]
  simp only [encFields, length_encPair, length_encNat]
  congr 3
  rw [encDatabase_apply, length_encList]
  rw [← List.sum_toFinset _ (nodup_sortedFacts _), toFinset_sortedFacts]

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨26, 1, fun i => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hk := size_le_bitLength i.k
  have hsum : ∑ e ∈ i.db, (2 * (encFact e).length + 1) ≤
      ∑ e ∈ i.db, 13 * (bitLength e.1 + 1 + bitLength e.2.2) := by
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := size_le_bitLength e.1
    have h2 := size_le_bitLength e.2.2
    have h3 := length_encLetter e.2.1
    rw [length_encFact]
    omega
  rw [← Finset.mul_sum] at hsum
  nlinarith

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one, one_mul, Problem.size]
  have hk := bitLength_le_size i.k
  have hsum : ∑ e ∈ i.db, (bitLength e.1 + 1 + bitLength e.2.2) ≤
      ∑ e ∈ i.db, (2 * (encFact e).length + 1) := by
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := bitLength_le_size e.1
    have h2 := bitLength_le_size e.2.2
    rw [length_encFact]
    omega
  omega

end Spec

/-- **Proposition 7.6** (Proposition 7.5 of the full version): the resilience problem
`RES_set(ab|bc|ca)` is NP-hard, i.e., every problem in NP reduces in polynomial time to the set of
yes-instances `(D, k)` with `RES_set(Q_{ab|bc|ca}, D) ≤ k`, encoded by `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
