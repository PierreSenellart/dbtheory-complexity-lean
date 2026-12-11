import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 3.6, item 3: `WhyMultiplicity_NR[LDat]` is NP-complete

Encoding of the instances of `Problem.Instance` as bit strings, built from the library's
encodings `encNat` (binary, least significant bit first), `encList` (concatenation of framed
elements) and `encPair` (framed first component followed by the second component).

* A fact `R(c₁, …, cₘ)` is the pair `(R, [c₁, …, cₘ])`, encoded by
  `encPair encNat (encList encNat)`.
* A finite set is encoded as the list of its elements sorted by the lexicographic order of
  their encodings, encoded by `encList`.
* A bag entry `(α, k)` is encoded by `encPair encFact encNat` (`k` in binary).
* An instance `(D, t̄, bag)` is the triple `(D, (t̄, bag))`, encoded by
  `encPair (encFinset encFact) (encPair (encList encNat) (encFinset encEntry))`.
-/

open Turing.MultiTapeTM

namespace Spec

/-! ## Finite sets, through the order of their encodings -/

/-- Compare two values by the lexicographic order of their encodings. -/
def keyLE {α : Type} (e : α ↪ List Bool) (a b : α) : Prop := e a ≤ e b

instance {α : Type} (e : α ↪ List Bool) : DecidableRel (keyLE e) :=
  fun a b => inferInstanceAs (Decidable (e a ≤ e b))

instance {α : Type} (e : α ↪ List Bool) : IsTrans α (keyLE e) :=
  ⟨fun _ _ _ h₁ h₂ => le_trans (α := List Bool) h₁ h₂⟩

instance {α : Type} (e : α ↪ List Bool) : Std.Antisymm (keyLE e) :=
  ⟨fun _ _ h₁ h₂ => e.injective (le_antisymm (α := List Bool) h₁ h₂)⟩

instance {α : Type} (e : α ↪ List Bool) : Std.Total (keyLE e) :=
  ⟨fun a b => le_total (α := List Bool) (e a) (e b)⟩

/-- A finite set encoded as the list of its elements, sorted by their encodings. -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList e (s.sort (keyLE e)), fun s t h => by
    have h' : s.sort (keyLE e) = t.sort (keyLE e) := (encList e).injective h
    apply Finset.eq_of_veq
    rw [← Finset.sort_eq s (keyLE e), ← Finset.sort_eq t (keyLE e), h']⟩

theorem length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = (s.val.map fun a => 2 * (e a).length + 1).sum := by
  change (encList e (s.sort (keyLE e))).length = _
  rw [length_encList]
  conv_rhs => rw [← Finset.sort_eq s (keyLE e)]
  rw [Multiset.map_coe, Multiset.sum_coe]

/-! ## Facts, bag entries and instances -/

/-- A fact `R(c̄)`, encoded as the pair of its predicate name and of its list of constants. -/
def encFact : Problem.Fact ↪ List Bool :=
  ⟨fun f => encPair encNat (encList encNat) (f.pred, f.args), fun f g h => by
    have := (encPair encNat (encList encNat)).injective h
    cases f; cases g
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl⟩

/-- A pair `(α, k)` of the bag: the fact, then the multiplicity in binary. -/
def encEntry : Problem.Fact × ℕ ↪ List Bool := encPair encFact encNat

/-- The encoding of the three components `(D, (t̄, bag))` of an instance. -/
abbrev encTriple : Finset Problem.Fact × List ℕ × Finset (Problem.Fact × ℕ) ↪ List Bool :=
  encPair (encFinset encFact) (encPair (encList encNat) (encFinset encEntry))

/-- The encoding of instances: the encoded triple `(D, (t̄, bag))`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encTriple (i.db, i.tuple, i.bag), fun i j h => by
    have := encTriple.injective h
    cases i; cases j
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl⟩

/-! ## Size bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem size_le_numSize (n : ℕ) : n.size ≤ Problem.numSize n := le_max_right _ _

theorem numSize_le_size (n : ℕ) : Problem.numSize n ≤ n.size + 1 := by
  unfold Problem.numSize; omega

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * f.pred.size + 1 + (f.args.map fun a => 2 * a.size + 1).sum := by
  change (encPair encNat (encList encNat) (f.pred, f.args)).length = _
  rw [length_encPair, length_encList, length_encNat]
  simp only [length_encNat]

theorem listSum_le {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum (fun a _ => h a)

theorem msSum_le {β : Type} {s : Multiset β} {f g : β → ℕ} (h : ∀ a, f a ≤ g a) :
    (s.map f).sum ≤ (s.map g).sum := Multiset.sum_map_le_sum_map _ _ (fun a _ => h a)

theorem length_encFact_le (f : Problem.Fact) : (encFact f).length ≤ 3 * Problem.factSize f := by
  rw [length_encFact]
  unfold Problem.factSize
  have h1 := size_le_numSize f.pred
  have h2 : (f.args.map fun a => 2 * a.size + 1).sum ≤
      (f.args.map fun a => 3 * Problem.numSize a).sum :=
    listSum_le fun a => by have := size_le_numSize a; unfold Problem.numSize at *; omega
  rw [List.sum_map_mul_left] at h2
  omega

theorem factSize_le_length_encFact (f : Problem.Fact) :
    Problem.factSize f ≤ (encFact f).length + 1 := by
  rw [length_encFact]
  unfold Problem.factSize
  have h1 := numSize_le_size f.pred
  have h2 : (f.args.map Problem.numSize).sum ≤ (f.args.map fun a => 2 * a.size + 1).sum :=
    listSum_le fun a => by have := numSize_le_size a; omega
  omega

theorem length_encEntry (p : Problem.Fact × ℕ) :
    (encEntry p).length = 2 * (encFact p.1).length + 1 + p.2.size := by
  change (encPair encFact encNat p).length = _
  rw [length_encPair, length_encNat]

theorem length_enc (i : Problem.Instance) :
    (enc i).length =
      2 * (i.db.val.map fun f => 2 * (encFact f).length + 1).sum + 1 +
        (2 * (i.tuple.map fun a => 2 * a.size + 1).sum + 1 +
          (i.bag.val.map fun p => 2 * (encEntry p).length + 1).sum) := by
  change (encTriple (i.db, i.tuple, i.bag)).length = _
  rw [length_encPair, length_encFinset, length_encPair, length_encList, length_encFinset]
  simp only [length_encNat]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨20, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 : (i.db.val.map fun f => 2 * (encFact f).length + 1).sum ≤
      (i.db.val.map fun f => 7 * Problem.factSize f).sum :=
    msSum_le fun f => by
      have := length_encFact_le f
      have : 1 ≤ Problem.factSize f := by unfold Problem.factSize; omega
      omega
  have h2 : (i.tuple.map fun a => 2 * a.size + 1).sum ≤
      (i.tuple.map fun a => 3 * Problem.numSize a).sum :=
    listSum_le fun a => by have := size_le_numSize a; unfold Problem.numSize at *; omega
  have h3 : (i.bag.val.map fun p => 2 * (encEntry p).length + 1).sum ≤
      (i.bag.val.map fun p => 15 * (Problem.factSize p.1 + Problem.numSize p.2)).sum :=
    msSum_le fun p => by
      rw [length_encEntry]
      have := length_encFact_le p.1
      have := size_le_numSize p.2
      have : 1 ≤ Problem.factSize p.1 := by unfold Problem.factSize; omega
      omega
  rw [Multiset.sum_map_mul_left] at h1 h3
  rw [List.sum_map_mul_left] at h2
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one, one_mul]
  unfold Problem.size
  have h1 : (i.db.val.map Problem.factSize).sum ≤
      (i.db.val.map fun f => 2 * (encFact f).length + 1).sum :=
    msSum_le fun f => by have := factSize_le_length_encFact f; omega
  have h2 : (i.tuple.map Problem.numSize).sum ≤ (i.tuple.map fun a => 2 * a.size + 1).sum :=
    listSum_le fun a => by have := numSize_le_size a; omega
  have h3 : (i.bag.val.map fun p => Problem.factSize p.1 + Problem.numSize p.2).sum ≤
      (i.bag.val.map fun p => 2 * (encEntry p).length + 1).sum :=
    msSum_le fun p => by
      rw [length_encEntry]
      have := factSize_le_length_encFact p.1
      have := numSize_le_size p.2
      omega
  omega

end Spec

/-! ## The statement

Theorem 3.6, item 3: for every linear Datalog query `Q`, `WhyMultiplicity_NR[Q]` is in NP,
and for some linear Datalog query `Q` it is NP-hard (data complexity), with respect to the
encoding `Spec.enc` of the instances. -/

open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NP Spec.enc) ∧
  (∃ q, NPHard Spec.enc {i | Problem.IsYes q i})
