import Problem
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Theorem 3.6, item 4, of Calautti, Livshits, Pieris, Schneider (PODS 2024)

For each `C ∈ {Dat, LDat}`, `WhyMultiplicity_UN[C]` is NP-complete in data complexity.

The instances of `Problem` are encoded as bit strings with the library's standard encodings:
natural numbers in binary (`encNat`, least significant bit first), lists as the concatenation
of their framed elements (`encList`), pairs as the framed first component followed by the
second (`encPair`). A finite set is encoded as the list of the codes of its elements, sorted
lexicographically, so that the encoding does not depend on any enumeration order.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## The encoding -/

/-- A fact `R(c₁, …, cₙ)`: the pair of its predicate name, in binary, and the list of its
constants, each in binary. -/
def encFact : Problem.Fact ↪ List Bool :=
  ⟨fun f => encPair encNat (encList encNat) (f.pred, f.args), by
    intro f g h
    have h' := (encPair encNat (encList encNat)).injective h
    cases f; cases g
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rfl⟩

/-- The codes of the elements of a finite set, sorted in the lexicographic order of bit
strings (`false < true`, a proper prefix before its extensions). -/
def sortedCodes {α : Type} (e : α ↪ List Bool) (s : Finset α) : List (List Bool) :=
  (s.map e).sort (· ≤ ·)

/-- A finite set: the list of the codes of its elements, in lexicographic order, each code
framed. -/
def encFinset {α : Type} (e : α ↪ List Bool) : Finset α ↪ List Bool :=
  ⟨fun s => encList encBits (sortedCodes e s), by
    intro s t h
    have h1 : sortedCodes e s = sortedCodes e t := (encList encBits).injective h
    have h2 : s.map e = t.map e := by
      rw [← Finset.sort_toFinset (s.map e) (· ≤ ·), ← Finset.sort_toFinset (t.map e) (· ≤ ·)]
      exact congrArg List.toFinset h1
    exact Finset.map_injective e h2⟩

/-- The components of an instance as a triple: database, tuple, bag. -/
def toTriple (i : Problem.Instance) :
    Finset Problem.Fact × List ℕ × Finset (Problem.Fact × ℕ) :=
  (i.db, i.tuple, i.bag)

lemma toTriple_injective : Function.Injective toTriple := by
  intro i j h
  cases i; cases j
  simp only [toTriple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of the triple: the database (a set of facts), then the tuple (a list of
constants in binary), then the bag (a set of pairs of a fact and a multiplicity in binary). -/
def encTriple : Finset Problem.Fact × List ℕ × Finset (Problem.Fact × ℕ) ↪ List Bool :=
  encPair (encFinset encFact) (encPair (encList encNat) (encFinset (encPair encFact encNat)))

/-- The encoding of instances `(D, t̄, (D', μ))` of `WhyMultiplicity_UN[Q]` as bit strings. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encTriple (toTriple i), fun _ _ h => toTriple_injective (encTriple.injective h)⟩

/-! ## Length of the encoding -/

lemma length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

lemma length_encPair' {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β) :
    (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 1 + (e₂ p.2).length := by
  simp

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma length_encFinset {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    (encFinset e s).length = s.sum fun a => 2 * (e a).length + 1 := by
  change (encList encBits (sortedCodes e s)).length = _
  rw [length_encList, sortedCodes,
    ((Finset.sort_perm_toList (s.map e) (· ≤ ·)).map _).sum_eq, Finset.sum_map_toList,
    Finset.sum_map]
  rfl

lemma length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * f.pred.size + 1 + (f.args.map fun c => 2 * c.size + 1).sum := by
  change (encPair encNat (encList encNat) (f.pred, f.args)).length = _
  rw [length_encPair', length_encList]
  simp [Nat.size_eq_bits_len]

lemma list_sum_le {l : List ℕ} {f g : ℕ → ℕ} (k : ℕ) (h : ∀ x, f x ≤ k * g x) :
    (l.map f).sum ≤ k * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; nlinarith

lemma finset_sum_le {α : Type} {s : Finset α} {f g : α → ℕ} (k : ℕ) (h : ∀ x, f x ≤ k * g x) :
    s.sum f ≤ k * s.sum g := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => h x

lemma size_le_binLen (n : ℕ) : n.size ≤ Problem.binLen n := by
  unfold Problem.binLen; omega

lemma binLen_le_size (n : ℕ) : Problem.binLen n ≤ n.size + 1 := by
  unfold Problem.binLen; omega

lemma one_le_factSize (f : Problem.Fact) : 1 ≤ f.size := by
  unfold Problem.Fact.size; omega

lemma encFact_le (f : Problem.Fact) : (encFact f).length ≤ 2 * f.size := by
  rw [length_encFact]
  unfold Problem.Fact.size
  have h1 := size_le_binLen f.pred
  have h2 : (f.args.map fun c => 2 * c.size + 1).sum ≤
      2 * (f.args.map fun c => 1 + Problem.binLen c).sum :=
    list_sum_le 2 fun c => by have := size_le_binLen c; omega
  omega

lemma factSize_le (f : Problem.Fact) : f.size ≤ 2 * (encFact f).length := by
  rw [length_encFact]
  unfold Problem.Fact.size
  have h1 := binLen_le_size f.pred
  have h2 : (f.args.map fun c => 1 + Problem.binLen c).sum ≤
      2 * (f.args.map fun c => 2 * c.size + 1).sum :=
    list_sum_le 2 fun c => by have := binLen_le_size c; omega
  omega

lemma length_enc (i : Problem.Instance) :
    (enc i).length =
      2 * (i.db.sum fun f => 2 * (encFact f).length + 1) + 1 +
      (2 * (i.tuple.map fun c => 2 * c.size + 1).sum + 1 +
        i.bag.sum fun p => 2 * (2 * (encFact p.1).length + 1 + p.2.size) + 1) := by
  change (encTriple (toTriple i)).length = _
  simp only [encTriple, length_encPair', length_encFinset, length_encList, length_encNat,
    toTriple]

/-- The encoding is at most linearly longer than `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨10, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have hdb : (i.db.sum fun f => 2 * (encFact f).length + 1) ≤ 5 * i.db.sum fun f => f.size :=
    finset_sum_le 5 fun f => by have := encFact_le f; have := one_le_factSize f; omega
  have ht : (i.tuple.map fun c => 2 * c.size + 1).sum ≤
      2 * (i.tuple.map fun c => 1 + Problem.binLen c).sum :=
    list_sum_le 2 fun c => by have := size_le_binLen c; omega
  have hb : (i.bag.sum fun p => 2 * (2 * (encFact p.1).length + 1 + p.2.size) + 1) ≤
      9 * i.bag.sum fun p => 1 + p.1.size + Problem.binLen p.2 :=
    finset_sum_le 9 fun p => by
      have := encFact_le p.1; have := size_le_binLen p.2; omega
  omega

/-- `Problem.size` is at most linearly larger than the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have hdb : (i.db.sum fun f => f.size) ≤ 1 * i.db.sum fun f => 2 * (encFact f).length + 1 :=
    finset_sum_le 1 fun f => by have := factSize_le f; omega
  have ht : (i.tuple.map fun c => 1 + Problem.binLen c).sum ≤
      2 * (i.tuple.map fun c => 2 * c.size + 1).sum :=
    list_sum_le 2 fun c => by have := binLen_le_size c; omega
  have hb : (i.bag.sum fun p => 1 + p.1.size + Problem.binLen p.2) ≤
      1 * i.bag.sum fun p => 2 * (2 * (encFact p.1).length + 1 + p.2.size) + 1 :=
    finset_sum_le 1 fun p => by
      have := factSize_le p.1; have := binLen_le_size p.2; omega
  omega

end Spec

/- Theorem 3.6, item 4: for every class `C ∈ {Dat, LDat}` and every Datalog query `Q` from
`C`, `WhyMultiplicity_UN[Q]` is in NP, and for each class `C` some query `Q` from `C` makes
`WhyMultiplicity_UN[Q]` NP-hard under polynomial-time many-one reductions. -/
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NP Spec.enc) ∧
  (∀ c, ∃ q, Problem.caseOf q = c ∧ NPHard Spec.enc {i | Problem.IsYes q i})
