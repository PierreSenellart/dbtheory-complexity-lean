import Problem
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary

/-!
# Statement of Theorem 5.1 (2) of Standke and Kimelfeld (PODS 2025)

* `Spec.encFact`: a fact `R(a₁, …, aₖ)` is encoded as the pair of the relation name `R` in binary
  (`encNat`) and of the list of its constants, each in binary sign-magnitude form
  (`encIntBin`), with the library's framed pair and list encodings.
* `Spec.sortedFacts`: a finite set of facts is listed in increasing lexicographic order of the
  codes of its facts.
* `Spec.enc`: an instance `(Dⁿ, Dˣ, f)` is encoded as the triple of the list of the endogenous
  facts, of the list of the exogenous facts, and of the fact `f`.
* `MainStatement`: for every case `(Q, α)`, some value of the fixed part with this case (i.e.,
  some schema and some localized, polynomial-time computable value function `τ`) has a
  Shapley-value problem that is `#P`-hard under polynomial-time Turing reductions, the oracle
  answering the bits of the code of the Shapley value on instances encoded by `Spec.enc`.
-/

open Turing.MultiTapeTM

namespace Spec

/-- Code of a fact `R(a₁, …, aₖ)`: the relation name `R` in binary, framed, followed by the
list of the constants `aᵢ`, each framed, in binary sign-magnitude form. -/
def encFact : Problem.Fact ↪ List Bool := encPair encNat (encList encIntBin)

/-- The order on facts used to list a finite set of facts: lexicographic order of their codes. -/
def FactLE (x y : Problem.Fact) : Prop := encFact x ≤ encFact y

instance : DecidableRel FactLE := fun x y =>
  inferInstanceAs (Decidable (encFact x ≤ encFact y))

instance : IsTrans Problem.Fact FactLE := ⟨fun _ _ _ h₁ h₂ => le_trans (α := List Bool) h₁ h₂⟩

instance : Std.Antisymm FactLE := ⟨fun _ _ h₁ h₂ => encFact.injective (le_antisymm h₁ h₂)⟩

instance : Std.Total FactLE := ⟨fun x y => le_total (encFact x) (encFact y)⟩

/-- The facts of a finite set, listed in increasing order of their codes. -/
def sortedFacts (s : Finset Problem.Fact) : List Problem.Fact := s.sort FactLE

theorem sortedFacts_injective : Function.Injective sortedFacts := fun s t h => by
  rw [← Finset.sort_toFinset s FactLE, ← Finset.sort_toFinset t FactLE]
  exact congrArg List.toFinset h

/-- Encoding of the instances: the triple of the list of the endogenous facts, of the list of
the exogenous facts (both in increasing order of their codes), and of the fact `f`, with the
library's framed pair and list encodings:
`frame (encList encFact Dⁿ) ++ frame (encList encFact Dˣ) ++ encFact f`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encPair (encList encFact) (encPair (encList encFact) encFact)
      (sortedFacts I.endo, sortedFacts I.exo, I.fact),
    fun I J h => by
      have h' := (encPair (encList encFact) (encPair (encList encFact) encFact)).injective h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨h₁, h₂, h₃⟩ := h'
      cases I; cases J
      simp only [Problem.Instance.mk.injEq]
      exact ⟨sortedFacts_injective h₁, sortedFacts_injective h₂, h₃⟩⟩

/-! ## Length of the encoding and size of the instance -/

theorem size_eq_log_add_one {n : ℕ} (hn : 0 < n) : n.size = Nat.log 2 n + 1 := by
  apply le_antisymm
  · exact Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) n)
  · exact Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))

theorem bitLen_le (n : ℕ) : Problem.bitLen n ≤ n.size + 1 := by
  unfold Problem.bitLen
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := size_eq_log_add_one hn
    omega

theorem size_le_bitLen (n : ℕ) : n.size ≤ Problem.bitLen n := by
  unfold Problem.bitLen
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := size_eq_log_add_one hn
    omega

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * f.1.size + 1 + (f.2.map fun a => 2 * (a.natAbs.size + 1) + 1).sum := by
  obtain ⟨R, l⟩ := f
  simp only [encFact, length_encPair, encNat_apply, ← Nat.size_eq_bits_len]
  congr 1
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, length_encIntBin, ih,
      List.map_cons, List.sum_cons, Nat.size_eq_bits_len]

theorem length_encFact_le (f : Problem.Fact) : (encFact f).length ≤ 3 * Problem.factSize f := by
  rw [length_encFact]
  unfold Problem.factSize
  have hR := size_le_bitLen f.1
  have : (f.2.map fun a => 2 * (a.natAbs.size + 1) + 1).sum ≤
      3 * (f.2.map fun a => Problem.bitLen a.natAbs + 1).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro a _
    have := size_le_bitLen a.natAbs
    omega
  omega

theorem factSize_le (f : Problem.Fact) : Problem.factSize f ≤ (encFact f).length + 1 := by
  rw [length_encFact]
  unfold Problem.factSize
  have hR := bitLen_le f.1
  have : (f.2.map fun a => Problem.bitLen a.natAbs + 1).sum ≤
      (f.2.map fun a => 2 * (a.natAbs.size + 1) + 1).sum := by
    apply List.sum_le_sum
    intro a _
    have := bitLen_le a.natAbs
    omega
  omega

theorem length_encList_encFact (l : List Problem.Fact) :
    (encList encFact l).length = (l.map fun f => 2 * (encFact f).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem sum_sortedFacts (s : Finset Problem.Fact) (g : Problem.Fact → ℕ) :
    ((sortedFacts s).map g).sum = ∑ x ∈ s, g x := by
  unfold sortedFacts
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq s FactLE, Multiset.map_coe, Multiset.sum_coe]

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (∑ x ∈ I.endo, (2 * (encFact x).length + 1)) + 1 +
      (2 * (∑ x ∈ I.exo, (2 * (encFact x).length + 1)) + 1 + (encFact I.fact).length) := by
  change (encPair (encList encFact) (encPair (encList encFact) encFact)
    (sortedFacts I.endo, sortedFacts I.exo, I.fact)).length = _
  simp only [length_encPair, length_encList_encFact, sum_sortedFacts]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨16, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h₁ : ∑ x ∈ I.endo, (2 * (encFact x).length + 1) ≤ 7 * I.endo.sum Problem.factSize := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      have := length_encFact_le x
      have : 1 ≤ Problem.factSize x := by unfold Problem.factSize; omega
      omega
  have h₂ : ∑ x ∈ I.exo, (2 * (encFact x).length + 1) ≤ 7 * I.exo.sum Problem.factSize := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      have := length_encFact_le x
      have : 1 ≤ Problem.factSize x := by unfold Problem.factSize; omega
      omega
  have h₃ := length_encFact_le I.fact
  have : 1 ≤ Problem.factSize I.fact := by unfold Problem.factSize; omega
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, one_mul]
  unfold Problem.size
  have h₁ : I.endo.sum Problem.factSize ≤ ∑ x ∈ I.endo, (2 * (encFact x).length + 1) :=
    Finset.sum_le_sum fun x _ => by have := factSize_le x; omega
  have h₂ : I.exo.sum Problem.factSize ≤ ∑ x ∈ I.exo, (2 * (encFact x).length + 1) :=
    Finset.sum_le_sum fun x _ => by have := factSize_le x; omega
  have h₃ := factSize_le I.fact
  omega

end Spec

/-- Theorem 5.1 (2): for every self-join-free CQ `Q` that is not q-hierarchical and every
`α ∈ {Avg} ∪ {Qnt_q | q ∈ (0, 1) ∩ ℚ}`, there is a value of the fixed part with case `(Q, α)`
(a schema and a localized value function `τ`, computable in polynomial time) such that every
`#P` function, under any encoding of its instances, is computable in polynomial time with an
oracle that answers the bits of the code `Problem.count` of `Shapley(f, α ∘ τ ∘ Q)[D]` on
instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP (Problem.count q)
