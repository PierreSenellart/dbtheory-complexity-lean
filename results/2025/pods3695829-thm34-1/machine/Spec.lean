import Problem
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Bit-string encoding of the instances of `WhyMinimal_PT[Q]`

The instances `(D, t̄, D')` of `Problem.Instance` are encoded as bit strings with the library's
standard encodings:

* a natural number by its binary digits, least significant first (`encNat`);
* a fact `R(c₁, …, cₙ)` (with `R` of name `r` and arity `m`) as the framed triple
  `(r, m, [c₁, …, cₙ])`, i.e. `encPair encNat (encPair encNat (encList encNat))`;
* a finite set of facts as the list of the codes of its facts, listed in increasing
  lexicographic order of these codes (the canonical listing of a finite set), each code framed
  (`encList encBits`);
* an instance as the framed triple `(D, t̄, D')`, with `t̄` encoded by `encList encNat`.

Then `MainStatement` states Theorem 3.4(1) of the paper with respect to this encoding.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The fields `(name, arity, constants)` of a fact. -/
def factFields (f : Problem.Fact) : ℕ × ℕ × List ℕ := (f.pred.name, f.pred.arity, f.args)

theorem factFields_injective : Function.Injective factFields := by
  rintro ⟨⟨n, a⟩, l⟩ ⟨⟨n', a'⟩, l'⟩ h
  simp only [factFields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Encoding of a fact: the framed name, the framed arity, then the list of its constants,
each framed; all numbers in binary. -/
def encFact : Problem.Fact ↪ List Bool :=
  ⟨fun f => encPair encNat (encPair encNat (encList encNat)) (factFields f),
    fun _ _ h => factFields_injective ((encPair encNat (encPair encNat (encList encNat))).injective h)⟩

/-- The canonical listing of a finite set of facts: the codes of its facts, in increasing
lexicographic order. -/
def factWords (s : Finset Problem.Fact) : List (List Bool) :=
  (s.map encFact).sort (· ≤ ·)

theorem factWords_injective : Function.Injective factWords := by
  intro s t h
  have h' : s.map encFact = t.map encFact := by
    rw [← Finset.sort_toFinset (s.map encFact) (· ≤ ·),
      ← Finset.sort_toFinset (t.map encFact) (· ≤ ·)]
    exact congrArg List.toFinset h
  exact Finset.map_injective encFact h'

/-- Encoding of a finite set of facts: its canonical listing, each code framed. -/
def encFactSet : Finset Problem.Fact ↪ List Bool :=
  ⟨fun s => encList encBits (factWords s),
    fun _ _ h => factWords_injective ((encList encBits).injective h)⟩

/-- The fields `(D, t̄, D')` of an instance. -/
def instFields (i : Problem.Instance) : Finset Problem.Fact × List ℕ × Finset Problem.Fact :=
  (i.db, i.tuple, i.sub)

theorem instFields_injective : Function.Injective instFields := by
  rintro ⟨d, t, s⟩ ⟨d', t', s'⟩ h
  simp only [instFields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Encoding of an instance `(D, t̄, D')`: the framed code of `D`, the framed code of `t̄`
(its constants in binary, each framed), then the code of `D'`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encPair encFactSet (encPair (encList encNat) encFactSet) (instFields i),
    fun _ _ h =>
      instFields_injective ((encPair encFactSet (encPair (encList encNat) encFactSet)).injective h)⟩


/-! ### Length of the encoding versus `Problem.size` -/

theorem length_encNat_le_bitLength (n : ℕ) : (encNat n).length ≤ Problem.bitLength n :=
  length_encNat_le_log2 le_rfl

theorem bitLength_le_length_encNat (n : ℕ) : Problem.bitLength n ≤ (encNat n).length + 1 := by
  unfold Problem.bitLength
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nat.log2 n < (encNat n).length := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.lt_size]
      exact Nat.log2_self_le hn.ne'
    omega

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * (encNat f.pred.name).length + 1 +
      (2 * (encNat f.pred.arity).length + 1) +
      (f.args.map fun a => 2 * (encNat a).length + 1).sum := by
  simp only [encFact, Function.Embedding.coeFn_mk, factFields, length_encPair, length_encList]
  omega

theorem length_encFact_le (f : Problem.Fact) : (encFact f).length ≤ 3 * Problem.factSize f := by
  rw [length_encFact]
  unfold Problem.factSize
  have h1 := length_encNat_le_bitLength f.pred.name
  have h2 := length_encNat_le_bitLength f.pred.arity
  have h3 : (f.args.map fun a => 2 * (encNat a).length + 1).sum ≤
      3 * (f.args.map Problem.bitLength).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro a _
    have := length_encNat_le_bitLength a
    have : 1 ≤ Problem.bitLength a := Nat.le_add_left 1 _
    omega
  omega

theorem factSize_le_length_encFact (f : Problem.Fact) :
    Problem.factSize f ≤ (encFact f).length + 1 := by
  rw [length_encFact]
  unfold Problem.factSize
  have h1 := bitLength_le_length_encNat f.pred.name
  have h2 := bitLength_le_length_encNat f.pred.arity
  have h3 : (f.args.map Problem.bitLength).sum ≤
      (f.args.map fun a => 2 * (encNat a).length + 1).sum := by
    apply List.sum_le_sum
    intro a _
    have := bitLength_le_length_encNat a
    omega
  omega

theorem length_encFactSet (s : Finset Problem.Fact) :
    (encFactSet s).length = ∑ f ∈ s, (2 * (encFact f).length + 1) := by
  simp only [encFactSet, Function.Embedding.coeFn_mk, length_encList, encBits_apply, factWords]
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, Finset.sum_map]

theorem length_encFactSet_le (s : Finset Problem.Fact) :
    (encFactSet s).length ≤ 7 * s.sum Problem.factSize := by
  rw [length_encFactSet, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  have := length_encFact_le f
  have : 1 ≤ Problem.factSize f := by unfold Problem.factSize; omega
  omega

theorem sum_factSize_le_length_encFactSet (s : Finset Problem.Fact) :
    s.sum Problem.factSize ≤ (encFactSet s).length := by
  rw [length_encFactSet]
  apply Finset.sum_le_sum
  intro f _
  have := factSize_le_length_encFact f
  omega

theorem length_encTuple_le (t : List ℕ) :
    (encList encNat t).length ≤ 2 * (t.map fun c => 1 + Problem.bitLength c).sum := by
  rw [length_encList, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro a _
  have := length_encNat_le_bitLength a
  omega

theorem sum_tuple_le_length_encTuple (t : List ℕ) :
    (t.map fun c => 1 + Problem.bitLength c).sum ≤ 2 * (encList encNat t).length := by
  rw [length_encList, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro a _
  have := bitLength_le_length_encNat a
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encFactSet i.db).length + 1 +
      (2 * (encList encNat i.tuple).length + 1 + (encFactSet i.sub).length) := by
  simp only [enc, Function.Embedding.coeFn_mk, instFields, length_encPair]

/-- The encoding is at most linearly longer than `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 := length_encFactSet_le i.db
  have h2 := length_encFactSet_le i.sub
  have h3 := length_encTuple_le i.tuple
  omega

/-- `Problem.size` is at most linear in the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 := sum_factSize_le_length_encFactSet i.db
  have h2 := sum_factSize_le_length_encFactSet i.sub
  have h3 := sum_tuple_le_length_encTuple i.tuple
  omega

end Spec

open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ P Spec.enc) ∧
  (∀ c, ∃ q, Problem.caseOf q = c ∧ LogSpaceHard P Spec.enc {i | Problem.IsYes q i})
