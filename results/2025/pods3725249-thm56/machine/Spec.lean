import Problem
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Reduction.ManyOne

/-!
# Statement of Theorem 5.6 (#P-hard case) of Bienvenu, Figueira, Lafourcade (PODS 2025)

Encodings of the instances of `SVC_q^w` (`Problem.Instance`) and of the problem of counting
minimal supports (`Problem.MSInstance`) as bit strings, their polynomial relation to the input
sizes of Problem.lean, and the statement `MainStatement`.

* A natural number is written in binary, least significant bit first (`Turing.MultiTapeTM.encNat`).
* A fact `(R, a, b)` is written `encPair encNat (encPair encNat encNat) (R, (a, b))`: the framed
  binary code of `R`, then the framed binary code of `a`, then the binary code of `b`.
* A finite set of facts is written as the list of the codes of its facts, in increasing
  lexicographic order of the codes, each code framed (`encList encBits`).
* An instance `(Dn, Dx, α)` is written `encPair encSet (encPair encSet encFact) (Dn, (Dx, α))`.
* A database (`MSInstance`) is written as a finite set of facts.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Code of a fact `(R, a, b)`: framed binary code of `R`, framed binary code of `a`, binary code
of `b`. -/
def encFact : Problem.Fact ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- The codes of the facts of a finite set, in increasing lexicographic order. -/
def codeList (s : Finset Problem.Fact) : List (List Bool) :=
  (s.map encFact).sort (· ≤ ·)

lemma codeList_injective : Function.Injective codeList := by
  intro s t h
  have h' : ((s.map encFact).sort (· ≤ ·) : Multiset (List Bool)) =
      ((t.map encFact).sort (· ≤ ·) : Multiset (List Bool)) := by
    simp only [codeList] at h; rw [h]
  rw [Finset.sort_eq, Finset.sort_eq] at h'
  exact Finset.map_injective encFact (Finset.val_injective h')

/-- Code of a finite set of facts: the framed codes of its facts, in increasing lexicographic
order of the codes. -/
def encSet : Finset Problem.Fact ↪ List Bool :=
  ⟨fun s => encList encBits (codeList s),
    fun _ _ h => codeList_injective ((encList encBits).injective h)⟩

/-- Code of an instance `(Dn, Dx, α)`: framed code of `Dn`, framed code of `Dx`, code of `α`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encPair encSet (encPair encSet encFact) (I.endo, (I.exo, I.fact)),
    fun I J h => by
      have h' := (encPair encSet (encPair encSet encFact)).injective h
      cases I; cases J
      simp only [Prod.mk.injEq] at h'
      obtain ⟨h1, h2, h3⟩ := h'
      subst h1 h2 h3; rfl⟩

/-- Code of a database: its code as a finite set of facts. -/
def encMS : Problem.MSInstance ↪ List Bool := encSet

/-! ### Lengths -/

lemma length_encNat (m : ℕ) : (encNat m).length = Nat.size m := by
  simp [Nat.size_eq_bits_len]

lemma length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * Nat.size f.1 + 1 + (2 * Nat.size f.2.1 + 1 + Nat.size f.2.2) := by
  simp only [encFact, length_encPair, length_encNat]

lemma bitLen_bounds (m : ℕ) : Nat.size m ≤ Problem.bitLen m ∧ Problem.bitLen m ≤ Nat.size m + 1 ∧
    1 ≤ Problem.bitLen m := by
  unfold Problem.bitLen; omega

lemma encFact_le (f : Problem.Fact) : (encFact f).length ≤ 3 * Problem.factSize f := by
  rw [length_encFact]
  have h1 := bitLen_bounds f.1
  have h2 := bitLen_bounds f.2.1
  have h3 := bitLen_bounds f.2.2
  simp only [Problem.factSize, Problem.Fact.rel, Problem.Fact.src, Problem.Fact.tgt]
  omega

lemma factSize_le (f : Problem.Fact) : Problem.factSize f ≤ (encFact f).length + 3 := by
  rw [length_encFact]
  have h1 := bitLen_bounds f.1
  have h2 := bitLen_bounds f.2.1
  have h3 := bitLen_bounds f.2.2
  simp only [Problem.factSize, Problem.Fact.rel, Problem.Fact.src, Problem.Fact.tgt]
  omega

lemma three_le_factSize (f : Problem.Fact) : 3 ≤ Problem.factSize f := by
  have h1 := bitLen_bounds f.1
  have h2 := bitLen_bounds f.2.1
  have h3 := bitLen_bounds f.2.2
  simp only [Problem.factSize, Problem.Fact.rel, Problem.Fact.src, Problem.Fact.tgt]
  omega

lemma length_encList_bits (l : List (List Bool)) :
    (encList encBits l).length = (l.map fun c => 2 * c.length + 1).sum := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih, length_frame]

lemma length_encSet (s : Finset Problem.Fact) :
    (encSet s).length = ∑ f ∈ s, (2 * (encFact f).length + 1) := by
  change (encList encBits (codeList s)).length = _
  rw [length_encList_bits, codeList,
    ((Finset.sort_perm_toList (s.map encFact) (· ≤ ·)).map _).sum_eq, Finset.sum_map_toList,
    Finset.sum_map]

lemma encSet_le (s : Finset Problem.Fact) :
    (encSet s).length ≤ 7 * ∑ f ∈ s, Problem.factSize f := by
  rw [length_encSet, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have := encFact_le f
  have := three_le_factSize f
  omega

lemma le_encSet (s : Finset Problem.Fact) :
    ∑ f ∈ s, Problem.factSize f ≤ 3 * (encSet s).length := by
  rw [length_encSet, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have := factSize_le f
  omega

lemma length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (encSet I.endo).length + 1 +
      (2 * (encSet I.exo).length + 1 + (encFact I.fact).length) := by
  change (encPair encSet (encPair encSet encFact) (I.endo, (I.exo, I.fact))).length = _
  rw [length_encPair, length_encPair]

/-! ### Polynomial bounds -/

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨16, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 := encSet_le I.endo
  have h2 := encSet_le I.exo
  have h3 := encFact_le I.fact
  simp only [Problem.size]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 := le_encSet I.endo
  have h2 := le_encSet I.exo
  have h3 := factSize_le I.fact
  simp only [Problem.size]
  omega

theorem encMS_length_le :
    ∃ c d : ℕ, ∀ i, (encMS i).length ≤ c * (Problem.msSize i + 1) ^ d := by
  refine ⟨7, 1, fun D => ?_⟩
  have := encSet_le D
  simp only [encMS, Problem.msSize, pow_one]
  omega

theorem msSize_le_encMS :
    ∃ c d : ℕ, ∀ i, Problem.msSize i ≤ c * ((encMS i).length + 1) ^ d := by
  refine ⟨3, 1, fun D => ?_⟩
  have := le_encSet D
  simp only [encMS, Problem.msSize, pow_one]
  omega

end Spec

/-- Theorem 5.6 (#P-hard case): for every weight function `w` and regular path query
`q = L(c, d)` with `L` infinite and not both `ε ∈ L` and `c = d`, if counting the minimal
supports of `q` is computable in polynomial time with an oracle for the bits of `SVC_q^w`, then
`SVC_q^w` is `#P`-hard under polynomial-time Turing reductions (oracle for its bits). -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.ComputableInPolyTimeWithOracle
      (Cslib.Complexity.bitGraph Spec.enc (Problem.count q)) (Problem.msCount q)
      Spec.encMS Turing.MultiTapeTM.encNat →
    Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP (Problem.count q)
