import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-!
# Statement: `RES_set(abcd|be|ef)` is NP-hard

An instance `(D, k)` is encoded as the pair (`encPair`) of
* the list of the facts of `D`, each fact `(u, x, v)` written as the triple of natural numbers
  `(u, letterIndex x, v)`, sorted in increasing lexicographic order, encoded by
  `encList encNat3` (every triple framed, its components in binary);
* the budget `k` in binary (`encNat`).

`MainStatement` is Proposition 7.8 of the paper (Proposition 7.12 of the full version), first
language: every problem in `NP` reduces in polynomial time to `RES_set(abcd|be|ef)` under this
encoding.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-- The index of a letter of `Σ = {a, b, c, d, e, f}`, from `0` to `5`. -/
def letterIndex : Letter → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3
  | .e => 4
  | .f => 5

theorem letterIndex_injective : Function.Injective letterIndex := by
  intro x y h; cases x <;> cases y <;> simp_all [letterIndex]

theorem letterIndex_le (x : Letter) : letterIndex x ≤ 5 := by
  cases x <;> simp [letterIndex]

/-- A fact `(u, x, v)` as the triple `(u, letterIndex x, v)`, ordered lexicographically. -/
def factKey (t : Fact) : ℕ ×ₗ ℕ ×ₗ ℕ := toLex (t.1, toLex (letterIndex t.2.1, t.2.2))

/-- Forgets the lexicographic order of a triple. -/
def keyTriple (p : ℕ ×ₗ ℕ ×ₗ ℕ) : ℕ × ℕ × ℕ := ((ofLex p).1, ofLex (ofLex p).2)

/-- A fact as a triple of natural numbers `(u, letterIndex x, v)`. -/
def factTriple (t : Fact) : ℕ × ℕ × ℕ := (t.1, letterIndex t.2.1, t.2.2)

theorem factTriple_injective : Function.Injective factTriple := by
  rintro ⟨u, x, v⟩ ⟨u', x', v'⟩ h
  simp only [factTriple, Prod.mk.injEq] at h
  obtain ⟨rfl, hx, rfl⟩ := h
  rw [letterIndex_injective hx]

/-- The facts of a database as triples `(u, letterIndex x, v)`, in increasing lexicographic
order. -/
def factList (D : Database) : List (ℕ × ℕ × ℕ) :=
  ((D.val.map factKey).sort).map keyTriple

theorem coe_factList (D : Database) :
    (factList D : Multiset (ℕ × ℕ × ℕ)) = D.val.map factTriple := by
  rw [factList, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  rfl

theorem factList_injective : Function.Injective factList := by
  intro D D' h
  have h' := congrArg (fun l : List (ℕ × ℕ × ℕ) => (l : Multiset (ℕ × ℕ × ℕ))) h
  simp only [coe_factList] at h'
  exact Finset.val_inj.mp (Multiset.map_injective factTriple_injective h')

/-- The encoding of an instance `(D, k)`: the sorted list of the facts of `D` as triples of
binary numbers (`encList encNat3`), paired (`encPair`) with `k` in binary (`encNat`). -/
def enc : Problem.Instance ↪ List Bool where
  toFun I := encPair (encList encNat3) encNat (factList I.db, I.k)
  inj' := by
    intro I J h
    have h' := (encPair (encList encNat3) encNat).injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hD, hk⟩ := h'
    cases I; cases J
    simp only [Problem.Instance.mk.injEq]
    exact ⟨factList_injective hD, hk⟩

/-! ### Length of the encoding -/

/-- Length of the framed encoding of the triple of a fact. -/
def factLen (t : Fact) : ℕ := 2 * (encNat3 (factTriple t)).length + 1

theorem length_encList_factList (D : Database) :
    (encList encNat3 (factList D)).length = ∑ t ∈ D, factLen t := by
  have hl : ∀ l : List (ℕ × ℕ × ℕ),
      (encList encNat3 l).length = (l.map fun p => 2 * (encNat3 p).length + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => simp [ih, length_frame]
  rw [hl, Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, coe_factList,
    Multiset.map_map]
  rfl

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (∑ t ∈ I.db, factLen t) + 1 + (Nat.bits I.k).length := by
  change (encPair (encList encNat3) encNat (factList I.db, I.k)).length = _
  rw [length_encPair, length_encList_factList]
  rfl

theorem factLen_eq (t : Fact) :
    factLen t = 4 * Nat.size t.1 + 4 * Nat.size (letterIndex t.2.1) + 2 * Nat.size t.2.2 + 5 := by
  simp only [factLen, encPair_apply, encNat_apply, factTriple, List.length_append, length_frame,
    Nat.size_eq_bits_len]
  ring

theorem size_letterIndex_le (x : Letter) : Nat.size (letterIndex x) ≤ 3 := by
  cases x <;> decide

theorem size_le_bitLength (n : ℕ) : Nat.size n ≤ bitLength n := le_max_right _ _

theorem bitLength_le_size (n : ℕ) : bitLength n ≤ Nat.size n + 1 := by
  unfold bitLength; omega

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨35, 1, fun I => ?_⟩
  have hsum : ∑ t ∈ I.db, factLen t ≤
      ∑ t ∈ I.db, 17 * (bitLength t.1 + 1 + bitLength t.2.2) := by
    apply Finset.sum_le_sum
    intro t _
    rw [factLen_eq]
    have := size_letterIndex_le t.2.1
    have := size_le_bitLength t.1
    have := size_le_bitLength t.2.2
    omega
  rw [← Finset.mul_sum] at hsum
  have hk : (Nat.bits I.k).length ≤ bitLength I.k := by
    rw [Nat.size_eq_bits_len]; exact size_le_bitLength _
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  have hsum : ∑ t ∈ I.db, (bitLength t.1 + 1 + bitLength t.2.2) ≤ ∑ t ∈ I.db, factLen t := by
    apply Finset.sum_le_sum
    intro t _
    rw [factLen_eq]
    have := bitLength_le_size t.1
    have := bitLength_le_size t.2.2
    omega
  have hk : bitLength I.k ≤ (Nat.bits I.k).length + 1 := by
    rw [Nat.size_eq_bits_len]; exact bitLength_le_size _
  rw [length_enc, pow_one, one_mul]
  unfold Problem.size
  omega

end Spec

/-- Proposition 7.8 of the paper, first language: `RES_set(abcd|be|ef)` is NP-hard, i.e. every
problem in `NP`, with any encoding of its instances, reduces in polynomial time to the
yes-instances of `RES_set(abcd|be|ef)` under the encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
