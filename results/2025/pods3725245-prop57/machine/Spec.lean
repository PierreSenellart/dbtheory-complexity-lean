import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-!
# Statement of Proposition 5.7 (hardness part)

An instance `(D, k)` of `RES_set(L)` is encoded as a bit string by listing the facts of `D` in
lexicographic order of `(v, a, v')`, each fact being the triple of the binary encodings of its
components, followed by the binary encoding of `k`. The encoding uses the library's standard
building blocks `encNat` (little-endian binary), `encPair` and `encList` (self-delimiting frames).
`MainStatement` states that, for every fixed language `L` with a neutral letter such that
`reduce(L)` is not local, `RES_set(L)` is NP-hard under polynomial-time many-one reductions with
respect to this encoding.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The key under which facts are sorted: the triple `(v, a, v')` in lexicographic order. -/
def lexKey : ℕ × ℕ × ℕ ↪ Lex (ℕ × Lex (ℕ × ℕ)) :=
  ⟨fun f => toLex (f.1, toLex f.2), fun f g h => by
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2⟩

/-- The fact corresponding to a sort key (inverse of `lexKey`). -/
def unLex (x : Lex (ℕ × Lex (ℕ × ℕ))) : ℕ × ℕ × ℕ := ((ofLex x).1, ofLex (ofLex x).2)

lemma unLex_lexKey (f : ℕ × ℕ × ℕ) : unLex (lexKey f) = f := rfl

lemma unLex_injective : Function.Injective unLex := by
  intro x y h
  simp only [unLex, Prod.mk.injEq] at h
  apply ofLex_inj.mp
  exact Prod.ext h.1 (ofLex_inj.mp h.2)

/-- The facts of a database, listed without repetition in increasing lexicographic order of
`(v, a, v')`. -/
def factList (D : Problem.Database) : List (ℕ × ℕ × ℕ) :=
  ((D.map lexKey).sort (· ≤ ·)).map unLex

lemma mem_factList (D : Problem.Database) (f : ℕ × ℕ × ℕ) : f ∈ factList D ↔ f ∈ D := by
  simp only [factList, List.mem_map, Finset.mem_sort, Finset.mem_map]
  constructor
  · rintro ⟨x, ⟨g, hg, rfl⟩, rfl⟩
    rwa [unLex_lexKey]
  · intro hf
    exact ⟨lexKey f, ⟨f, hf, rfl⟩, unLex_lexKey f⟩

lemma nodup_factList (D : Problem.Database) : (factList D).Nodup :=
  (Finset.sort_nodup _ _).map unLex_injective

lemma toFinset_factList (D : Problem.Database) : (factList D).toFinset = D := by
  ext f
  simp [mem_factList]

/-- The encoding of instances: the framed list of the facts of `D` in lexicographic order, each
fact `(v, a, v')` encoded by `encNat3` (the three numbers in binary, the first two framed),
followed by `k` in binary (`encNat`). -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encPair (encList encNat3) encNat (factList I.db, I.k), fun I J h => by
    have h' := (encPair (encList encNat3) encNat).injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    have hdb : I.db = J.db := by
      rw [← toFinset_factList I.db, ← toFinset_factList J.db, h1]
    cases I; cases J
    simp_all⟩

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map (fun x => 2 * (e x).length + 1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame, ih]

/-- Length of the encoding of one fact. -/
def factLen (f : ℕ × ℕ × ℕ) : ℕ :=
  2 * (2 * Nat.size f.1 + 1 + 2 * Nat.size f.2.1 + 1 + Nat.size f.2.2) + 1

lemma length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (∑ f ∈ I.db, factLen f) + 1 + Nat.size I.k := by
  have hsum : (∑ f ∈ I.db, factLen f) = ((factList I.db).map factLen).sum := by
    conv_lhs => rw [← toFinset_factList I.db]
    exact List.sum_toFinset _ (nodup_factList I.db)
  rw [hsum]
  change (encPair (encList encNat3) encNat (factList I.db, I.k)).length = _
  rw [length_encPair, length_encList]
  simp only [encNat_apply, Nat.size_eq_bits_len, encNat3, length_encPair]
  congr 4
  apply List.map_congr_left
  intro x _
  unfold factLen
  omega

lemma size_le_bitLength (x : ℕ) : Nat.size x ≤ Problem.bitLength x := le_max_right _ _

lemma bitLength_le (x : ℕ) : Problem.bitLength x ≤ Nat.size x + 1 := by
  unfold Problem.bitLength; omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨11, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 : (∑ f ∈ I.db, factLen f) ≤
      ∑ f ∈ I.db, 5 * (1 + Problem.bitLength f.1 + Problem.bitLength f.2.1 +
        Problem.bitLength f.2.2) := by
    apply Finset.sum_le_sum
    intro f _
    have := size_le_bitLength f.1
    have := size_le_bitLength f.2.1
    have := size_le_bitLength f.2.2
    unfold factLen; omega
  rw [← Finset.mul_sum] at h1
  have := size_le_bitLength I.k
  generalize (∑ f ∈ I.db, factLen f) = A at *
  generalize (∑ f ∈ I.db, (1 + Problem.bitLength f.1 + Problem.bitLength f.2.1 +
    Problem.bitLength f.2.2)) = B at *
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, one_mul]
  unfold Problem.size
  have h1 : (∑ f ∈ I.db, (1 + Problem.bitLength f.1 + Problem.bitLength f.2.1 +
        Problem.bitLength f.2.2)) ≤ ∑ f ∈ I.db, factLen f := by
    apply Finset.sum_le_sum
    intro f _
    have := bitLength_le f.1
    have := bitLength_le f.2.1
    have := bitLength_le f.2.2
    unfold factLen; omega
  have := bitLength_le I.k
  omega

end Spec

/-- **Proposition 5.7 (hardness part)** of "Resilience for Regular Path Queries: Towards a
Complexity Classification" (PODS 2025): for every language `L` with a neutral letter such that
`reduce(L)` is not local, `RES_set(L)` is NP-hard, under polynomial-time many-one reductions with
respect to the encoding `Spec.enc` of its instances. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
