import Problem
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Statement of Theorem 3.4 (2): `WhyMinimal_PT[LDat]` is NL-complete in data complexity

The instances `(D, t̄, D')` of `Problem` are encoded as bit strings with the library's
self-delimiting combinators:

* a natural number by its binary digits, least significant first (`encNat`);
* a fact `R(c₁, …, cₙ)` with `R = name/arity` as the framed name, followed by the framed arity,
  followed by the list of its framed constants (`encPair`, `encList`);
* a finite set of facts as the list of the encodings of its facts, sorted in the lexicographic
  order of bit strings, each encoding framed (`encList encBits`);
* an instance as the framed database, followed by the framed list of the constants of the tuple,
  followed by the candidate set.

`MainStatement` states membership in `NL` for every value of the fixed part (the class of proof
trees and the linear Datalog query) and, for each class of proof trees, `NL`-hardness under
logspace many-one reductions for some linear Datalog query.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of a fact `R(c₁, …, cₙ)` with `R = name/arity`: the framed binary name, the framed
binary arity, then the framed binary constants in order. -/
def encFact : Problem.Fact ↪ List Bool :=
  ⟨fun f => encPair encNat (encPair encNat (encList encNat)) (f.pred.name, f.pred.arity, f.args),
    fun f g h => by
      have h' := (encPair encNat (encPair encNat (encList encNat))).injective h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨⟨fn, fa⟩, fs⟩ := f
      obtain ⟨⟨gn, ga⟩, gs⟩ := g
      simp_all⟩

/-- The canonical list of a finite set of facts: the encodings of its facts, sorted in the
lexicographic order of bit strings. -/
def factCodes (s : Finset Problem.Fact) : List (List Bool) :=
  (s.val.map encFact).sort (· ≤ ·)

theorem factCodes_coe (s : Finset Problem.Fact) :
    ((factCodes s : List (List Bool)) : Multiset (List Bool)) = s.val.map encFact :=
  Multiset.sort_eq _ _

theorem factCodes_injective : Function.Injective factCodes := by
  intro s t h
  have h' : s.val.map encFact = t.val.map encFact := by
    rw [← factCodes_coe, ← factCodes_coe, h]
  exact Finset.val_injective (Multiset.map_injective encFact.injective h')

/-- Encoding of a finite set of facts: the sorted list of the encodings of its facts, each
framed. -/
def encFactSet : Finset Problem.Fact ↪ List Bool :=
  ⟨fun s => encList encBits (factCodes s), fun _ _ h =>
    factCodes_injective ((encList encBits).injective h)⟩

/-- Encoding of an instance `(D, t̄, D')`: the framed encoding of `D`, the framed list of the
binary constants of `t̄`, then the encoding of `D'`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encPair encFactSet (encPair (encList encNat) encFactSet)
      (i.database, i.tuple, i.candidate),
    fun i j h => by
      have h' := (encPair encFactSet (encPair (encList encNat) encFactSet)).injective h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨d, t, c⟩ := i
      obtain ⟨d', t', c'⟩ := j
      simp_all⟩

/-! ### Size bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_encNat_le_binLen (n : ℕ) : (encNat n).length ≤ Problem.binLen n := by
  unfold Problem.binLen
  exact length_encNat_le_log2 le_rfl

theorem binLen_le_length_encNat (n : ℕ) : Problem.binLen n ≤ (encNat n).length + 1 := by
  unfold Problem.binLen
  rw [length_encNat]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : n < 2 ^ n.size := Nat.lt_size_self n
    have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn.ne'
    have : Nat.log2 n < n.size := by
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hc
      omega
    omega

theorem one_le_binLen (n : ℕ) : 1 ≤ Problem.binLen n := by
  unfold Problem.binLen; omega

theorem length_encList_encNat (l : List ℕ) :
    (encList encNat l).length = (l.map fun n => 2 * (encNat n).length + 1).sum :=
  length_encList encNat l

theorem length_encList_encNat_le (l : List ℕ) :
    (encList encNat l).length ≤ 3 * (l.map Problem.binLen).sum := by
  rw [length_encList_encNat]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := length_encNat_le_binLen a
    have := one_le_binLen a
    omega

theorem sum_binLen_le_length_encList (l : List ℕ) :
    (l.map Problem.binLen).sum ≤ (encList encNat l).length := by
  rw [length_encList_encNat]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := binLen_le_length_encNat a
    omega

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * (encNat f.pred.name).length + 1 +
      (2 * (encNat f.pred.arity).length + 1 + (encList encNat f.args).length) := by
  simp [encFact]

theorem length_encFact_le (f : Problem.Fact) :
    2 * (encFact f).length + 1 ≤ 9 * Problem.factSize f := by
  rw [length_encFact]
  unfold Problem.factSize
  have := length_encNat_le_binLen f.pred.name
  have := length_encNat_le_binLen f.pred.arity
  have := length_encList_encNat_le f.args
  omega

theorem factSize_le_length_encFact (f : Problem.Fact) :
    Problem.factSize f ≤ 2 * (encFact f).length + 1 := by
  rw [length_encFact]
  unfold Problem.factSize
  have := binLen_le_length_encNat f.pred.name
  have := binLen_le_length_encNat f.pred.arity
  have := sum_binLen_le_length_encList f.args
  omega

theorem length_encFactSet (s : Finset Problem.Fact) :
    (encFactSet s).length = s.sum fun f => 2 * (encFact f).length + 1 := by
  change (encList encBits (factCodes s)).length = _
  rw [length_encList]
  simp only [encBits_apply]
  have h := congrArg (fun m : Multiset (List Bool) => (m.map fun a => 2 * a.length + 1).sum)
    (factCodes_coe s)
  simp only [Multiset.map_coe, Multiset.sum_coe, Multiset.map_map] at h
  rw [h]
  rfl

theorem length_encFactSet_le (s : Finset Problem.Fact) :
    (encFactSet s).length ≤ 9 * s.sum Problem.factSize := by
  rw [length_encFactSet, Finset.mul_sum]
  exact Finset.sum_le_sum fun f _ => length_encFact_le f

theorem sum_factSize_le_length_encFactSet (s : Finset Problem.Fact) :
    s.sum Problem.factSize ≤ (encFactSet s).length := by
  rw [length_encFactSet]
  exact Finset.sum_le_sum fun f _ => factSize_le_length_encFact f

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encFactSet i.database).length + 1 +
      (2 * (encList encNat i.tuple).length + 1 + (encFactSet i.candidate).length) := by
  change (encPair encFactSet (encPair (encList encNat) encFactSet)
    (i.database, i.tuple, i.candidate)).length = _
  rw [length_encPair, length_encPair]

/-- The encoding is at most linear in the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨18, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have := length_encFactSet_le i.database
  have := length_encFactSet_le i.candidate
  have := length_encList_encNat_le i.tuple
  omega

/-- The size of the instance is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have := sum_factSize_le_length_encFactSet i.database
  have := sum_factSize_le_length_encFactSet i.candidate
  have := sum_binLen_le_length_encList i.tuple
  omega

end Spec

open Cslib.Complexity in
/-- Theorem 3.4 (2): for every class `PT ∈ {ALL, NR, UN}` of proof trees and every linear Datalog
query `Q`, `WhyMinimal_PT[Q]` is in `NL`; and for every class `PT` there is a linear Datalog query
`Q` for which `WhyMinimal_PT[Q]` is `NL`-hard under logspace many-one reductions. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NL Spec.enc) ∧
  (∀ c, ∃ q, Problem.caseOf q = c ∧ LogSpaceHard NL Spec.enc {i | Problem.IsYes q i})
