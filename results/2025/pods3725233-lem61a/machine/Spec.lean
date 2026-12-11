import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Bit-string encoding of the instances of `Problem`, and the statement of Lemma 6.1

Instances of `Problem.Instance` are encoded with the library's word encodings
(`Turing.MultiTapeTM.encNat`, `encPair`, `encList`):

* a natural number is written in binary, least significant bit first (`encNat`);
* a finite set of variables is the list of its elements in increasing order, each element
  framed (`encFinset`);
* a degree constraint `(X, Y)` is the pair of the encodings of `X` and `Y` (`encDC`);
* an entry `num / den` of `δ̂` is the pair of the binary encodings of `num` and `den`
  (`encEntry`);
* an instance is the triple `(n, DC, δ̂)`, with `DC` and `δ̂` encoded as lists (`enc`).

`MainStatement` is Lemma 6.1, first sentence, of Im, Moseley, Ngo, Pruhs: the set of
yes-instances `Problem.IsYes` is `NP`-complete for this encoding.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The elements of a finite set of naturals, in increasing order. -/
def finsetToList (s : Finset ℕ) : List ℕ := s.sort (· ≤ ·)

lemma finsetToList_injective : Function.Injective finsetToList := by
  intro s t h
  rw [← Finset.sort_toFinset s (· ≤ ·), ← Finset.sort_toFinset t (· ≤ ·)]
  exact congrArg List.toFinset h

/-- A finite set of variables, encoded as the list of its elements in increasing order, each
element in binary (`encList encNat`). -/
def encFinset : Finset ℕ ↪ List Bool :=
  ⟨fun s => encList encNat (finsetToList s),
    fun _ _ h => finsetToList_injective ((encList encNat).injective h)⟩

/-- A degree constraint `(X, Y)` as the pair of the encodings of `X` and `Y`. -/
def encDC : Problem.DegreeConstraint ↪ List Bool :=
  ⟨fun c => encPair encFinset encFinset (c.X, c.Y), fun c d h => by
    have h' := (encPair encFinset encFinset).injective h
    simp only [Prod.mk.injEq] at h'
    cases c; cases d
    simp_all⟩

/-- An entry `num / den` of `δ̂`, as the pair of the binary encodings of `num` and `den`. -/
def encEntry : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- The encoding of the triple `(n, DC, δ̂)` of the fields of an instance. -/
def encFields : ℕ × List Problem.DegreeConstraint × List (ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair (encList encDC) (encList encEntry))

/-- The encoding of an instance: the encoding `encFields` of the triple `(n, dc, delta)`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encFields (I.n, I.dc, I.delta), fun I J h => by
    have h' := encFields.injective h
    simp only [Prod.mk.injEq] at h'
    cases I; cases J
    simp_all⟩

/-! ### Lengths -/

lemma length_encNat (a : ℕ) : (encNat a).length = Nat.size a := by
  simp [Nat.size_eq_bits_len]

lemma length_encList {α : Type*} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih => simp [encList_cons, length_frame, ih]

lemma length_encFinset (s : Finset ℕ) :
    (encFinset s).length = ∑ x ∈ s, (2 * Nat.size x + 1) := by
  change (encList encNat (finsetToList s)).length = _
  rw [length_encList]
  conv_rhs => rw [← Finset.sort_toFinset s (· ≤ ·)]
  rw [List.sum_toFinset _ (Finset.sort_nodup s (· ≤ ·))]
  simp [finsetToList, Nat.size_eq_bits_len]

lemma length_encDC (c : Problem.DegreeConstraint) :
    (encDC c).length = 2 * (encFinset c.X).length + 1 + (encFinset c.Y).length := by
  change (encPair encFinset encFinset (c.X, c.Y)).length = _
  rw [length_encPair]

lemma length_encEntry (p : ℕ × ℕ) :
    (encEntry p).length = 2 * Nat.size p.1 + 1 + Nat.size p.2 := by
  simp only [encEntry, length_encPair, length_encNat]

lemma length_enc (I : Problem.Instance) :
    (enc I).length = 2 * Nat.size I.n + 1 +
      (2 * (I.dc.map fun c => 2 * (encDC c).length + 1).sum + 1 +
        (I.delta.map fun p => 2 * (encEntry p).length + 1).sum) := by
  change (encFields (I.n, I.dc, I.delta)).length = _
  simp only [encFields, length_encPair, length_encNat, length_encList]

/-! ### Comparison with `Problem.size` -/

lemma size_le_bitLength (a : ℕ) : Nat.size a ≤ Problem.bitLength a := le_max_right _ _

lemma bitLength_le_size (a : ℕ) : Problem.bitLength a ≤ Nat.size a + 1 := by
  unfold Problem.bitLength; omega

lemma encFinset_le (s : Finset ℕ) : (encFinset s).length ≤ 2 * Problem.finsetSize s := by
  rw [length_encFinset, Problem.finsetSize, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have := size_le_bitLength x
  omega

lemma finsetSize_le (s : Finset ℕ) : Problem.finsetSize s ≤ 2 * (encFinset s).length := by
  rw [length_encFinset, Problem.finsetSize, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have := bitLength_le_size x
  omega

lemma list_sum_le {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) ih

lemma list_sum_mul {α : Type*} (l : List α) (f : α → ℕ) (k : ℕ) :
    (l.map fun a => k * f a).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨16, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hdc := list_sum_le I.dc (fun c => 2 * (encDC c).length + 1)
    (fun c => 8 * (Problem.finsetSize c.X + Problem.finsetSize c.Y + 1)) fun c => by
      rw [length_encDC]
      have := encFinset_le c.X
      have := encFinset_le c.Y
      omega
  have hdelta := list_sum_le I.delta (fun p => 2 * (encEntry p).length + 1)
    (fun p => 4 * (Problem.bitLength p.1 + Problem.bitLength p.2 + 1)) fun p => by
      rw [length_encEntry]
      have := size_le_bitLength p.1
      have := size_le_bitLength p.2
      omega
  rw [list_sum_mul] at hdc hdelta
  have := size_le_bitLength I.n
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hdc := list_sum_le I.dc
    (fun c => Problem.finsetSize c.X + Problem.finsetSize c.Y + 1)
    (fun c => 2 * (encDC c).length + 1) fun c => by
      rw [length_encDC]
      have := finsetSize_le c.X
      have := finsetSize_le c.Y
      omega
  have hdelta := list_sum_le I.delta
    (fun p => Problem.bitLength p.1 + Problem.bitLength p.2 + 1)
    (fun p => 2 * (encEntry p).length + 1) fun p => by
      rw [length_encEntry]
      have := bitLength_le_size p.1
      have := bitLength_le_size p.2
      omega
  have := bitLength_le_size I.n
  omega

end Spec

/-- Lemma 6.1, first sentence: deciding, for a set `DC` of degree constraints and a vector
`δ̂`, whether `δ̂ ∉ Δ(DC)` is `NP`-complete, for the encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
