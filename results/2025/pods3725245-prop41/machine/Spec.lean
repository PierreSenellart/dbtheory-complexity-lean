import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Proposition 4.1: `RES_set(aa)` is NP-hard

An instance `(D, k)` of `RES_set(aa)` is encoded as a bit string by
`encPair (encList (encPair encNat encNat)) encNat`, applied to the pair
(list of the facts of `D` as (tail, head) node pairs, in increasing lexicographic
order; `k`). Node identifiers and `k` are written in binary (`encNat`), pairs and
lists use the library's framed encodings (`encPair`, `encList`). The label of a fact
is not written, since the alphabet `{a}` has a single letter.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A fact `(u, a, v)` as the pair `(u, v)` in the lexicographic order on `ℕ × ℕ`
(the label is always `a`). -/
def factKey : Problem.Fact ↪ ℕ ×ₗ ℕ :=
  ⟨fun f => toLex (f.1, f.2.2), fun f g h => by
    obtain ⟨u, ⟨⟩, v⟩ := f
    obtain ⟨u', ⟨⟩, v'⟩ := g
    simp only [toLex_inj, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl⟩

/-- The facts of a database, as (tail, head) pairs listed in increasing lexicographic
order. -/
def sortedFacts (D : Problem.Database) : List (ℕ × ℕ) :=
  ((D.map factKey).sort (· ≤ ·)).map ofLex

/-- The data written for an instance: its sorted fact list and its bound `k`. -/
def toData (I : Problem.Instance) : List (ℕ × ℕ) × ℕ :=
  (sortedFacts I.facts, I.k)

theorem sortedFacts_injective : Function.Injective sortedFacts := by
  intro D D' h
  have h' : (D.map factKey).sort (· ≤ ·) = (D'.map factKey).sort (· ≤ ·) :=
    List.map_injective_iff.mpr ofLex.injective h
  have h'' : D.map factKey = D'.map factKey := by
    rw [← Finset.sort_toFinset (D.map factKey) (r := (· ≤ ·)),
      ← Finset.sort_toFinset (D'.map factKey) (r := (· ≤ ·)), h']
  exact Finset.map_injective factKey h''

theorem toData_injective : Function.Injective toData := by
  rintro ⟨D, k⟩ ⟨D', k'⟩ h
  simp only [toData, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  rw [sortedFacts_injective h1]

/-- The encoding of instances of `RES_set(aa)`: the sorted list of facts, each as a
pair of binary node identifiers, paired with `k` in binary. -/
def enc : Problem.Instance ↪ List Bool :=
  (⟨toData, toData_injective⟩ : Problem.Instance ↪ List (ℕ × ℕ) × ℕ).trans
    (encPair (encList (encPair encNat encNat)) encNat)

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem sum_sortedFacts (D : Problem.Database) (g : ℕ × ℕ → ℕ) :
    ((sortedFacts D).map g).sum = D.sum fun f => g (f.1, f.2.2) := by
  rw [sortedFacts, List.map_map]
  have : ((((D.map factKey).sort (· ≤ ·)).map (g ∘ ofLex)).sum)
      = (D.map factKey).sum (g ∘ ofLex) := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq (D.map factKey) (r := (· ≤ ·)),
      Multiset.map_coe, Multiset.sum_coe]
  rw [this, Finset.sum_map]
  rfl

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (I.facts.sum fun f => 4 * Nat.size f.1 + 2 * Nat.size f.2.2 + 3) + 1 +
        Nat.size I.k := by
  change (encPair (encList (encPair encNat encNat)) encNat (toData I)).length = _
  rw [length_encPair, length_encList]
  simp only [toData, length_encPair, length_encNat]
  rw [sum_sortedFacts]
  congr 3
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨8, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have : (I.facts.sum fun f => 4 * Nat.size f.1 + 2 * Nat.size f.2.2 + 3) ≤
      4 * I.facts.sum fun f => 1 + Nat.size f.1 + Nat.size f.2.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => by omega
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have : (I.facts.sum fun f => 1 + Nat.size f.1 + Nat.size f.2.2) ≤
      I.facts.sum fun f => 4 * Nat.size f.1 + 2 * Nat.size f.2.2 + 3 :=
    Finset.sum_le_sum fun f _ => by omega
  omega

end Spec

/-- Proposition 4.1: `RES_set(aa)` is NP-hard, i.e. every problem in NP, under any
encoding of its instances, reduces in polynomial time to `RES_set(aa)` under the
encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
