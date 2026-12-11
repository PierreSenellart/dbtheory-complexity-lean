import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Statement of Proposition 7.8 (second language): `RES_set(abcd|bef)` is NP-hard

The instances `Problem.Instance` of `RES_set(abcd|bef)` are encoded as bit strings by
`Spec.enc`, built from the library's framed encodings (`Turing.MultiTapeTM.encNat`,
`Turing.MultiTapeTM.encPair`, `Turing.MultiTapeTM.encList`):

* a letter is a fixed 3-bit code (`Spec.encLetter`);
* a fact `(v, x, v')` is the pair `(v, (x, v'))`, node identifiers in binary (`Spec.encFact`);
* a database is the list of its facts in increasing order of `Spec.factKey`, each fact framed
  (`Spec.encDb`);
* an instance `(D, k)` is the pair `(D, k)`, with `k` in binary.

`Spec.enc_length_le` and `Spec.size_le_enc` show that the encoding length and `Problem.size` are
polynomially (in fact linearly) related. `MainStatement` is the NP-hardness claim.
-/

namespace Spec

open Problem Turing.MultiTapeTM

/-- The 3-bit code of a letter of `Σ = {a, b, c, d, e, f}`. -/
def letterBits : Letter → List Bool
  | .a => [false, false, false]
  | .b => [false, false, true]
  | .c => [false, true, false]
  | .d => [false, true, true]
  | .e => [true, false, false]
  | .f => [true, false, true]

/-- Letters encoded by their 3-bit codes. -/
def encLetter : Letter ↪ List Bool :=
  ⟨letterBits, fun x y h => by cases x <;> cases y <;> simp_all [letterBits]⟩

/-- Every letter code has length `3`. -/
theorem length_encLetter (x : Letter) : (encLetter x).length = 3 := by
  cases x <;> rfl

/-- The index of a letter, `a ↦ 0, …, f ↦ 5`. -/
def letterIdx : Letter → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3
  | .e => 4
  | .f => 5

theorem letterIdx_injective : Function.Injective letterIdx := by
  intro x y h; cases x <;> cases y <;> simp_all [letterIdx]

/-- A fact `(v, x, v')` encoded as the pair `(v, (x, v'))`: framed binary `v`, then the framed
letter code, then binary `v'`. -/
def encFact : Fact ↪ List Bool := encPair encNat (encPair encLetter encNat)

/-- The sorting key of a fact `(v, x, v')`: the Cantor-style pairing
`Nat.pair v (Nat.pair (letterIdx x) v')`. It is injective. -/
def factKey (t : Fact) : ℕ := Nat.pair t.1 (Nat.pair (letterIdx t.2.1) t.2.2)

theorem factKey_injective : Function.Injective factKey := by
  rintro ⟨v, x, w⟩ ⟨v', x', w'⟩ h
  simp only [factKey, Nat.pair_eq_pair] at h
  obtain ⟨rfl, hx, rfl⟩ := h
  rw [letterIdx_injective hx]

/-- The order on facts used to list a database: comparison of `factKey`. -/
def FactLE (s t : Fact) : Prop := factKey s ≤ factKey t

instance : DecidableRel FactLE := fun s t => inferInstanceAs (Decidable (factKey s ≤ factKey t))

instance : IsTrans Fact FactLE := ⟨fun _ _ _ h₁ h₂ => le_trans (α := ℕ) h₁ h₂⟩

instance : Std.Antisymm FactLE :=
  ⟨fun _ _ h₁ h₂ => factKey_injective (le_antisymm (α := ℕ) h₁ h₂)⟩

instance : Std.Total FactLE := ⟨fun s t => le_total (factKey s) (factKey t)⟩

/-- The facts of a database, listed without repetition in increasing `factKey` order. -/
def dbList (D : Database) : List Fact := D.sort FactLE

/-- A database encoded as the concatenation of its framed facts, in increasing `factKey` order. -/
def encDb : Database ↪ List Bool :=
  ⟨fun D => encList encFact (dbList D), fun D D' h => by
    have h' : dbList D = dbList D' := (encList encFact).injective h
    rw [← Finset.sort_toFinset D FactLE, ← Finset.sort_toFinset D' FactLE]
    exact congrArg List.toFinset h'⟩

/-- An instance `(D, k)` encoded as the framed database encoding followed by binary `k`
(`encPair encDb encNat` applied to `(D, k)`). -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encPair encDb encNat (i.db, i.k), fun i j h => by
    have h' := (encPair encDb encNat).injective h
    cases i; cases j
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rfl⟩

/-! ### Length lemmas -/

theorem enc_apply (i : Problem.Instance) : enc i = encPair encDb encNat (i.db, i.k) := rfl

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem length_encFact (t : Fact) :
    (encFact t).length = 2 * t.1.size + 1 + (2 * 3 + 1 + t.2.2.size) := by
  simp only [encFact, length_encPair, length_encLetter, length_encNat]

theorem length_encList_eq {α : Type*} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, length_frame, ih]

theorem length_encDb (D : Database) :
    (encDb D).length = ∑ t ∈ D, (2 * (encFact t).length + 1) := by
  change (encList encFact (dbList D)).length = _
  rw [length_encList_eq, dbList, ← List.sum_toFinset _ (Finset.sort_nodup D FactLE),
    Finset.sort_toFinset]

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (∑ t ∈ i.db, (2 * (encFact t).length + 1)) + 1 + i.k.size := by
  rw [enc_apply, length_encPair, length_encDb, length_encNat]

theorem size_le_binLen (n : ℕ) : n.size ≤ binLen n := le_max_right _ _

theorem binLen_le_size (n : ℕ) : binLen n ≤ n.size + 1 := by
  unfold binLen; omega

theorem one_le_binLen (n : ℕ) : 1 ≤ binLen n := le_max_left _ _

/-- The encoding length is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨19, 1, fun i => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hfact : ∀ t ∈ i.db, 2 * (encFact t).length + 1 ≤ 9 * (factSize t + 1) := by
    intro t _
    rw [length_encFact, factSize]
    have h1 := size_le_binLen t.1
    have h2 := size_le_binLen t.2.2
    have h3 := one_le_binLen t.1
    have h4 := one_le_binLen t.2.2
    omega
  have hsum := Finset.sum_le_sum hfact
  rw [← Finset.mul_sum] at hsum
  have hk := size_le_binLen i.k
  omega

/-- `Problem.size` is at most linear in the encoding length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one, one_mul, Problem.size]
  have hfact : ∀ t ∈ i.db, factSize t + 1 ≤ 2 * (encFact t).length + 1 := by
    intro t _
    rw [length_encFact, factSize]
    have h1 := binLen_le_size t.1
    have h2 := binLen_le_size t.2.2
    omega
  have hsum := Finset.sum_le_sum hfact
  have hk := binLen_le_size i.k
  omega

end Spec

/-- Proposition 7.8 (second language) of the paper: `RES_set(abcd|bef)` is NP-hard, i.e. every
problem in `NP`, with any encoding of its instances, reduces in polynomial time to the set of
yes-instances of `RES_set(abcd|bef)` under the encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
