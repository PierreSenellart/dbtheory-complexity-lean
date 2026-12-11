import Problem
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Theorem 4.1 (2) of Standke and Kimelfeld

The instances of `Problem` (`Dⁿ`, `Dˣ`, `f`) are written as bit strings by `Spec.enc`,
built from the library's encodings `encNat` (binary, least significant digit first),
`encList` (concatenation of framed items) and `encPair` (framed first component followed by
the second component). A set of facts is written as the list of the codes of its facts in
increasing lexicographic order, so that each set has exactly one code.

`MainStatement` states that, for every case `(Q, α)`, some value of the fixed part (schema,
`Q`, `α`, and a localized, polynomial-time computable `τ`) of that case has a counting
function `Problem.count` that is `#P`-hard under polynomial-time Turing reductions, i.e.
every `#P` function is computable in polynomial time with an oracle for the bits of
`Problem.count`.
-/

open Turing.MultiTapeTM

namespace Spec

/-- A fact `R(a₁, …, aₖ)` as the pair `(R, [a₁, …, aₖ])`. -/
def factEquiv : Problem.Fact ≃ ℕ × List ℕ where
  toFun f := (f.rel, f.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The code of a fact `R(a₁, …, aₖ)`: the framed binary word of `R` followed by the framed
binary words of `a₁, …, aₖ`. -/
def encFact : Problem.Fact ↪ List Bool :=
  encOfEquiv factEquiv (encPair encNat (encList encNat))

/-- The codes of the facts of a set, in increasing lexicographic order. -/
def sortedCodes (s : Finset Problem.Fact) : List (List Bool) :=
  (s.map encFact).sort (· ≤ ·)

lemma sortedCodes_injective : Function.Injective sortedCodes := by
  intro s t h
  have h' : (s.map encFact) = (t.map encFact) := by
    have hs := Finset.sort_toFinset (s.map encFact) (· ≤ ·)
    have ht := Finset.sort_toFinset (t.map encFact) (· ≤ ·)
    unfold sortedCodes at h
    rw [← hs, ← ht, h]
  exact Finset.map_injective encFact h'

/-- The code of a set of facts: the concatenation of the framed codes of its facts, in
increasing lexicographic order of the codes. -/
def encFactSet : Finset Problem.Fact ↪ List Bool :=
  ⟨fun s => encList encBits (sortedCodes s),
    fun _ _ h => sortedCodes_injective ((encList encBits).injective h)⟩

/-- An instance as the triple `(Dⁿ, (Dˣ, f))`. -/
def instanceEquiv : Problem.Instance ≃ Finset Problem.Fact × (Finset Problem.Fact × Problem.Fact)
    where
  toFun I := (I.endo, (I.exo, I.fact))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The code of an instance: the framed code of `Dⁿ`, then the framed code of `Dˣ`, then the
code of `f`. -/
def enc : Problem.Instance ↪ List Bool :=
  encOfEquiv instanceEquiv (encPair encFactSet (encPair encFactSet encFact))

/-! ## Length bounds -/

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [length_frame, ih]

lemma length_encPair' {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β) :
    (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 1 + (e₂ p.2).length := by
  simp [length_frame]

lemma size_le_binLen (n : ℕ) : n.size ≤ Problem.binLen n := by
  unfold Problem.binLen
  exact Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) n)

lemma binLen_le_size (n : ℕ) : Problem.binLen n ≤ n.size + 1 := by
  unfold Problem.binLen
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.log_lt_of_lt_pow (b := 2) hn.ne' (Nat.lt_size_self n)
    omega

lemma one_le_binLen (n : ℕ) : 1 ≤ Problem.binLen n := by
  unfold Problem.binLen; omega

lemma length_encFact (f : Problem.Fact) :
    (encFact f).length =
      2 * f.rel.size + 1 + (f.args.map fun a => 2 * a.size + 1).sum := by
  simp [encFact, factEquiv, length_encList, Nat.size_eq_bits_len]

lemma length_encFact_le (f : Problem.Fact) :
    (encFact f).length ≤ 3 * Problem.factSize f := by
  rw [length_encFact]
  unfold Problem.factSize
  have h1 : (f.args.map fun a => 2 * a.size + 1).sum ≤
      (f.args.map fun a => 3 * Problem.binLen a).sum := by
    apply List.sum_le_sum
    intro a _
    have := size_le_binLen a
    have := one_le_binLen a
    omega
  have h2 : (f.args.map fun a => 3 * Problem.binLen a).sum =
      3 * (f.args.map Problem.binLen).sum := by
    rw [List.sum_map_mul_left]
  have := size_le_binLen f.rel
  omega

lemma factSize_le (f : Problem.Fact) :
    Problem.factSize f ≤ (encFact f).length + 1 := by
  rw [length_encFact]
  unfold Problem.factSize
  have h1 : (f.args.map Problem.binLen).sum ≤
      (f.args.map fun a => 2 * a.size + 1).sum := by
    apply List.sum_le_sum
    intro a _
    have := binLen_le_size a
    omega
  have := binLen_le_size f.rel
  omega

lemma length_encFactSet (s : Finset Problem.Fact) :
    (encFactSet s).length = (s.val.map fun f => 2 * (encFact f).length + 1).sum := by
  change (encList encBits (sortedCodes s)).length = _
  rw [length_encList]
  have : ((sortedCodes s : List (List Bool)) : Multiset (List Bool)) = (s.map encFact).val :=
    Finset.sort_eq _ _
  rw [← Multiset.sum_coe, ← Multiset.map_coe, this, Finset.map_val, Multiset.map_map]
  rfl

lemma length_encFactSet_le (s : Finset Problem.Fact) :
    (encFactSet s).length ≤ 7 * (s.val.map Problem.factSize).sum := by
  rw [length_encFactSet, ← Multiset.sum_map_mul_left]
  apply Multiset.sum_map_le_sum_map
  intro f _
  have := length_encFact_le f
  have : 1 ≤ Problem.factSize f := by unfold Problem.factSize; omega
  omega

lemma sum_factSize_le (s : Finset Problem.Fact) :
    (s.val.map Problem.factSize).sum ≤ (encFactSet s).length := by
  rw [length_encFactSet]
  apply Multiset.sum_map_le_sum_map
  intro f _
  have := factSize_le f
  omega

lemma length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encFactSet i.endo).length + 1 +
      (2 * (encFactSet i.exo).length + 1 + (encFact i.fact).length) := by
  simp only [enc, encOfEquiv_apply, length_encPair']
  rfl

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨16, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have := length_encFactSet_le i.endo
  have := length_encFactSet_le i.exo
  have := length_encFact_le i.fact
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have := sum_factSize_le i.endo
  have := sum_factSize_le i.exo
  have := factSize_le i.fact
  omega

end Spec

/-- **Theorem 4.1 (2)** of Standke and Kimelfeld: for every CQ `Q` without self-joins that is
not all-hierarchical and every `α ∈ {Min, Max, CDist}`, there is a localized value function
`τ` (computable in polynomial time, over some schema) such that computing
`Shapley(f, α ∘ τ ∘ Q)[D]`, given `D = Dⁿ ∪ Dˣ` and `f`, is `#P`-hard under polynomial-time
Turing reductions: every function in `#P` (under any encoding of its instances) is computable
in polynomial time with an oracle answering the bits of `Problem.count q` on instances
written by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP (Problem.count q)
