import Problem
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of the inputs of the datalog^○◇ answering problem

An input `I : Problem.Instance` (a temporal database given by its first timestamp and its
slices, a tuple of objects and a timestamp) is encoded as a bit string with the library's
framed encodings:

* natural numbers (relation symbols, objects) in binary, least significant bit first
  (`Turing.MultiTapeTM.encNat`);
* integers (the timestamps `l` and `ℓ`) as a sign bit followed by the binary magnitude
  (`Turing.MultiTapeTM.encIntBin`);
* lists as the concatenation of their framed elements (`Turing.MultiTapeTM.encList`);
* pairs as the framed first component followed by the second (`Turing.MultiTapeTM.encPair`).

A ground atom `R(d₁, …, dₘ)` is the pair `(R, [d₁, …, dₘ])`, a slice is a list of ground
atoms, and the input is the right-nested tuple `(l, (slices, (tuple, ℓ)))`.
-/

open Turing.MultiTapeTM

namespace Spec

/-- A ground atom `R(d₁, …, dₘ)` encoded as the pair of `R` in binary and the list of the
`dᵢ` in binary. -/
def encAtom : Problem.GroundAtom ↪ List Bool :=
  ⟨fun a => encPair encNat (encList encNat) (a.rel, a.args), fun a b h => by
    have h' := (encPair encNat (encList encNat)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]⟩

theorem encAtom_apply (a : Problem.GroundAtom) :
    encAtom a = encPair encNat (encList encNat) (a.rel, a.args) := rfl

/-- The components `(l, (slices, (tuple, ℓ)))` of an input, as a right-nested tuple. -/
def toTuple (I : Problem.Instance) :
    ℤ × List (List Problem.GroundAtom) × List ℕ × ℤ :=
  (I.start, I.slices, I.tuple, I.time)

/-- The encoding of the tuple of components of an input. -/
def encTuple : ℤ × List (List Problem.GroundAtom) × List ℕ × ℤ ↪ List Bool :=
  encPair encIntBin (encPair (encList (encList encAtom)) (encPair (encList encNat) encIntBin))

/-- The encoding of an input: the first timestamp `l`, then the list of slices (each a list of
ground atoms), then the tuple of objects, then the timestamp `ℓ`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encTuple (toTuple I), fun I J h => by
    have h' := encTuple.injective h
    cases I; cases J
    simp only [toTuple, Prod.mk.injEq] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    subst h1 h2 h3 h4
    rfl⟩

theorem enc_apply (I : Problem.Instance) : enc I = encTuple (toTuple I) := rfl

/-! ## Length bounds -/

section Bounds

/-- Termwise comparison of sums with an affine bound. -/
private lemma sum_map_le {α : Type*} (l : List α) (f g : α → ℕ) (c k : ℕ)
    (h : ∀ a ∈ l, f a ≤ c * g a + k) :
    (l.map f).sum ≤ c * (l.map g).sum + k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

private lemma length_le_sum {α : Type*} (l : List α) (f : α → ℕ) (hf : ∀ a, 1 ≤ f a) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := hf a
    omega

private lemma natBits_le (n : ℕ) : Problem.natBits n ≤ (encNat n).length + 1 := by
  simp only [Problem.natBits, encNat_apply, ← Nat.size_eq_bits_len]
  omega

private lemma len_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.natBits n := by
  simp only [Problem.natBits, encNat_apply, ← Nat.size_eq_bits_len]
  omega

private lemma intBits_eq (z : ℤ) : (encIntBin z).length ≤ Problem.intBits z ∧
    Problem.intBits z ≤ (encIntBin z).length + 1 := by
  rw [length_encIntBin]
  simp only [Problem.intBits, Problem.natBits]
  omega

private lemma len_encList (l : List α) (e : α ↪ List Bool) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum :=
  length_encList e l

private lemma len_encAtom (a : Problem.GroundAtom) :
    (encAtom a).length = 2 * (encNat a.rel).length + 1 +
      (a.args.map fun d => 2 * (encNat d).length + 1).sum := by
  rw [encAtom_apply, length_encPair, len_encList]

private lemma len_enc (I : Problem.Instance) :
    (enc I).length = 2 * (encIntBin I.start).length + 1 +
      (2 * (encList (encList encAtom) I.slices).length + 1 +
        (2 * (encList encNat I.tuple).length + 1 + (encIntBin I.time).length)) := by
  rw [enc_apply, encTuple, length_encPair, length_encPair, length_encPair]
  rfl

private lemma encAtom_le (a : Problem.GroundAtom) :
    (encAtom a).length ≤ 2 * Problem.atomSize a := by
  rw [len_encAtom]
  have h1 := len_encNat_le a.rel
  have h2 := sum_map_le a.args (fun d => 2 * (encNat d).length + 1)
    (fun d => 1 + Problem.natBits d) 2 0 (fun d _ => by have := len_encNat_le d; omega)
  simp only [Problem.atomSize]
  omega

private lemma atomSize_le (a : Problem.GroundAtom) :
    Problem.atomSize a ≤ 2 * (encAtom a).length := by
  rw [len_encAtom]
  have h1 := natBits_le a.rel
  have h2 := sum_map_le a.args (fun d => 1 + Problem.natBits d)
    (fun d => 2 * (encNat d).length + 1) 2 0 (fun d _ => by have := natBits_le d; omega)
  simp only [Problem.atomSize]
  omega

private lemma encSlice_le (s : List Problem.GroundAtom) :
    (encList encAtom s).length ≤ 5 * (1 + (s.map Problem.atomSize).sum) := by
  rw [len_encList]
  have h1 := sum_map_le s (fun a => 2 * (encAtom a).length + 1) Problem.atomSize 4 1
    (fun a _ => by have := encAtom_le a; omega)
  have h2 := length_le_sum s Problem.atomSize (fun a => by simp [Problem.atomSize]; omega)
  omega

private lemma slice_le_encSlice (s : List Problem.GroundAtom) :
    1 + (s.map Problem.atomSize).sum ≤ 1 + (encList encAtom s).length := by
  rw [len_encList]
  have h1 := sum_map_le s Problem.atomSize (fun a => 2 * (encAtom a).length + 1) 1 0
    (fun a _ => by have := atomSize_le a; omega)
  omega

private lemma encSlices_le (l : List (List Problem.GroundAtom)) :
    (encList (encList encAtom) l).length ≤
      11 * (l.map fun s => 1 + (s.map Problem.atomSize).sum).sum := by
  rw [len_encList]
  have h1 := sum_map_le l (fun s => 2 * (encList encAtom s).length + 1)
    (fun s => 1 + (s.map Problem.atomSize).sum) 10 1
    (fun s _ => by have := encSlice_le s; omega)
  have h2 := length_le_sum l (fun s => 1 + (s.map Problem.atomSize).sum) (fun s => by omega)
  omega

private lemma slices_le_encSlices (l : List (List Problem.GroundAtom)) :
    (l.map fun s => 1 + (s.map Problem.atomSize).sum).sum ≤
      (encList (encList encAtom) l).length := by
  rw [len_encList]
  have h1 := sum_map_le l (fun s => 1 + (s.map Problem.atomSize).sum)
    (fun s => 2 * (encList encAtom s).length + 1) 1 0
    (fun s _ => by have := slice_le_encSlice s; omega)
  omega

private lemma encTupleList_le (l : List ℕ) :
    (encList encNat l).length ≤ 2 * (l.map fun d => 1 + Problem.natBits d).sum := by
  rw [len_encList]
  have h1 := sum_map_le l (fun d => 2 * (encNat d).length + 1)
    (fun d => 1 + Problem.natBits d) 2 0 (fun d _ => by have := len_encNat_le d; omega)
  omega

private lemma tupleList_le_enc (l : List ℕ) :
    (l.map fun d => 1 + Problem.natBits d).sum ≤ 2 * (encList encNat l).length := by
  rw [len_encList]
  have h1 := sum_map_le l (fun d => 1 + Problem.natBits d)
    (fun d => 2 * (encNat d).length + 1) 2 0 (fun d _ => by have := natBits_le d; omega)
  omega

end Bounds

/-- The encoding is at most linearly longer than the size of the input. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨23, 1, fun I => ?_⟩
  rw [len_enc, pow_one]
  have h1 := intBits_eq I.start
  have h2 := intBits_eq I.time
  have h3 := encSlices_le I.slices
  have h4 := encTupleList_le I.tuple
  simp only [Problem.size]
  omega

/-- The size of an input is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun I => ?_⟩
  rw [len_enc, pow_one]
  have h1 := intBits_eq I.start
  have h2 := intBits_eq I.time
  have h3 := slices_le_encSlices I.slices
  have h4 := tupleList_le_enc I.tuple
  simp only [Problem.size]
  omega

end Spec

open Cslib.Complexity in
/-- Theorem 4, first claim, for queries that need not be linear, in data complexity: for every
fixed datalog^○◇ query `(π, G)` the answering problem is in `PSPACE`, and for some fixed query it
is `PSPACE`-hard under polynomial-time reductions, both with respect to the encoding
`Spec.enc` of the inputs. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ PSPACE Spec.enc) ∧
  (∃ q, PSPACEHard Spec.enc {i | Problem.IsYes q i})
