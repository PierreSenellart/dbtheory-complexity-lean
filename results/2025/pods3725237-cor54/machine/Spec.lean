import Problem
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-!
# Statement of Corollary 5.4: minimization of UCRPQs is ExpSpace-complete

Instances of `Problem` are encoded as bit strings with the library's standard encoding
combinators: `encNat` (little-endian binary), `encPair` (framed first component followed by the
second) and `encList` (concatenation of framed elements). Every structure is encoded as the tuple
of its fields, and the alphabet `Finset ℕ` as the increasing list of its letters.

The encoding length and `Problem.size` are linearly related (`enc_length_le`, `size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ## The encoding -/

/-- A transition `(p, a, q)` is encoded as a triple of binary numbers. -/
def encTrans : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- An NFA as the tuple `(numStates, initial, final, trans)`. -/
def nfaTuple : NFA ↪ ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ) :=
  ⟨fun A => (A.numStates, A.initial, A.final, A.trans), by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl⟩

/-- Encoding of an NFA: its number of states, list of initial states, list of final states and
list of transitions. -/
def encNFA : NFA ↪ List Bool :=
  nfaTuple.trans
    (encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encList encTrans))))

/-- An atom as the tuple `(src, lang, tgt)`. -/
def atomTuple : Atom ↪ ℕ × NFA × ℕ :=
  ⟨fun a => (a.src, a.lang, a.tgt), by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl⟩

/-- Encoding of an atom: source variable, NFA, target variable. -/
def encAtom : Atom ↪ List Bool :=
  atomTuple.trans (encPair encNat (encPair encNFA encNat))

/-- A CRPQ as the pair `(outputs, atoms)`. -/
def crpqTuple : CRPQ ↪ List ℕ × List Atom :=
  ⟨fun γ => (γ.outputs, γ.atoms), by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl⟩

/-- Encoding of a CRPQ: list of output variables, list of atoms. -/
def encCRPQ : CRPQ ↪ List Bool :=
  crpqTuple.trans (encPair (encList encNat) (encList encAtom))

/-- A UCRPQ as the pair `(arity, disjuncts)`. -/
def ucrpqTuple : UCRPQ ↪ ℕ × List CRPQ :=
  ⟨fun Γ => (Γ.arity, Γ.disjuncts), by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl⟩

/-- Encoding of a UCRPQ: arity, list of disjuncts. -/
def encUCRPQ : UCRPQ ↪ List Bool :=
  ucrpqTuple.trans (encPair encNat (encList encCRPQ))

/-- An instance as the tuple `(letters of the alphabet in increasing order, query, k)`. -/
def instanceTuple : Instance ↪ List ℕ × UCRPQ × ℕ :=
  ⟨fun I => (I.alphabet.sort (· ≤ ·), I.query, I.k), by
    rintro ⟨A, _, _⟩ ⟨B, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hAB, rfl, rfl⟩ := h
    have : A = B := by
      rw [← Finset.sort_toFinset A (· ≤ ·), ← Finset.sort_toFinset B (· ≤ ·), hAB]
    subst this
    rfl⟩

/-- **The encoding of instances**: the alphabet as the increasing list of its letters, then the
UCRPQ, then `k` in binary. -/
def enc : Instance ↪ List Bool :=
  instanceTuple.trans (encPair (encList encNat) (encPair encUCRPQ encNat))

/-! ## Length bounds -/

section Bounds

variable {α : Type*}

theorem length_encList (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun x => 2 * (e x).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, length_frame]

theorem length_encList_le (e : α ↪ List Bool) (s : α → ℕ) (K : ℕ)
    (h : ∀ x, (e x).length ≤ K * s x) (h1 : ∀ x, 1 ≤ s x) (l : List α) :
    (encList e l).length ≤ (2 * K + 1) * (l.map s).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := h a
    have := h1 a
    nlinarith

theorem sum_le_length_encList (e : α ↪ List Bool) (s : α → ℕ)
    (h : ∀ x, s x ≤ 2 * (e x).length + 1) (l : List α) :
    (l.map s).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := h a
    omega

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ 1 * binLen n := by
  rw [length_encNat, binLen]; omega

theorem binLen_le (n : ℕ) : binLen n ≤ 2 * (encNat n).length + 1 := by
  rw [length_encNat, binLen]; omega

theorem one_le_binLen (n : ℕ) : 1 ≤ binLen n := le_max_right _ _

/-- Size of a transition, as counted in `NFA.size`. -/
def transSize (t : ℕ × ℕ × ℕ) : ℕ := binLen t.1 + binLen t.2.1 + binLen t.2.2

theorem length_encTrans_le (t : ℕ × ℕ × ℕ) : (encTrans t).length ≤ 3 * transSize t := by
  have h1 := length_encNat_le t.1
  have h2 := length_encNat_le t.2.1
  have h3 := length_encNat_le t.2.2
  have := one_le_binLen t.1
  have := one_le_binLen t.2.1
  have := one_le_binLen t.2.2
  simp only [encTrans, length_encPair, transSize]
  omega

theorem transSize_le (t : ℕ × ℕ × ℕ) : transSize t ≤ 2 * (encTrans t).length + 1 := by
  have h1 := binLen_le t.1
  have h2 := binLen_le t.2.1
  have h3 := binLen_le t.2.2
  simp only [encTrans, length_encPair, transSize]
  omega

theorem one_le_transSize (t : ℕ × ℕ × ℕ) : 1 ≤ transSize t := by
  have := one_le_binLen t.1; simp only [transSize]; omega

theorem length_encNFA (A : NFA) : (encNFA A).length =
    2 * (encNat A.numStates).length + 1 + (2 * (encList encNat A.initial).length + 1 +
      (2 * (encList encNat A.final).length + 1 + (encList encTrans A.trans).length)) := by
  simp only [encNFA, Function.Embedding.trans_apply, length_encPair]
  rfl

theorem length_encNFA_le (A : NFA) : (encNFA A).length ≤ 9 * A.size := by
  have h0 := length_encNat_le A.numStates
  have h0' := one_le_binLen A.numStates
  have h1 := length_encList_le encNat binLen 1 length_encNat_le one_le_binLen A.initial
  have h2 := length_encList_le encNat binLen 1 length_encNat_le one_le_binLen A.final
  have h3 := length_encList_le encTrans transSize 3 length_encTrans_le one_le_transSize A.trans
  rw [length_encNFA, NFA.size]
  unfold transSize at h3
  omega

theorem nfaSize_le (A : NFA) : A.size ≤ 2 * (encNFA A).length + 1 := by
  have h0 := binLen_le A.numStates
  have h1 := sum_le_length_encList encNat binLen binLen_le A.initial
  have h2 := sum_le_length_encList encNat binLen binLen_le A.final
  have h3 := sum_le_length_encList encTrans transSize transSize_le A.trans
  rw [length_encNFA, NFA.size]
  unfold transSize at h3
  omega

/-- Size of an atom, as counted in `CRPQ.size`. -/
def atomSize (a : Atom) : ℕ := binLen a.src + a.lang.size + binLen a.tgt

theorem length_encAtom (a : Atom) : (encAtom a).length =
    2 * (encNat a.src).length + 1 + (2 * (encNFA a.lang).length + 1 + (encNat a.tgt).length) := by
  simp only [encAtom, Function.Embedding.trans_apply, length_encPair]
  rfl

theorem length_encAtom_le (a : Atom) : (encAtom a).length ≤ 20 * atomSize a := by
  have h0 := length_encNat_le a.src
  have h0' := one_le_binLen a.src
  have h1 := length_encNFA_le a.lang
  have h2 := length_encNat_le a.tgt
  rw [length_encAtom, atomSize]
  omega

theorem atomSize_le (a : Atom) : atomSize a ≤ 2 * (encAtom a).length + 1 := by
  have h0 := binLen_le a.src
  have h1 := nfaSize_le a.lang
  have h2 := binLen_le a.tgt
  rw [length_encAtom, atomSize]
  omega

theorem one_le_atomSize (a : Atom) : 1 ≤ atomSize a := by
  have := one_le_binLen a.src; simp only [atomSize]; omega

theorem length_encCRPQ (γ : CRPQ) : (encCRPQ γ).length =
    2 * (encList encNat γ.outputs).length + 1 + (encList encAtom γ.atoms).length := by
  simp only [encCRPQ, Function.Embedding.trans_apply, length_encPair]
  rfl

theorem length_encCRPQ_le (γ : CRPQ) : (encCRPQ γ).length ≤ 41 * γ.size := by
  have h1 := length_encList_le encNat binLen 1 length_encNat_le one_le_binLen γ.outputs
  have h2 := length_encList_le encAtom atomSize 20 length_encAtom_le one_le_atomSize γ.atoms
  rw [length_encCRPQ, CRPQ.size]
  unfold atomSize at h2
  omega

theorem crpqSize_le (γ : CRPQ) : γ.size ≤ 2 * (encCRPQ γ).length + 1 := by
  have h1 := sum_le_length_encList encNat binLen binLen_le γ.outputs
  have h2 := sum_le_length_encList encAtom atomSize atomSize_le γ.atoms
  rw [length_encCRPQ, CRPQ.size]
  unfold atomSize at h2
  omega

theorem one_le_crpqSize (γ : CRPQ) : 1 ≤ γ.size := by
  simp only [CRPQ.size]; omega

theorem length_encUCRPQ (Γ : UCRPQ) : (encUCRPQ Γ).length =
    2 * (encNat Γ.arity).length + 1 + (encList encCRPQ Γ.disjuncts).length := by
  simp only [encUCRPQ, Function.Embedding.trans_apply, length_encPair]
  rfl

theorem length_encUCRPQ_le (Γ : UCRPQ) : (encUCRPQ Γ).length ≤ 83 * Γ.size := by
  have h0 := length_encNat_le Γ.arity
  have h0' := one_le_binLen Γ.arity
  have h1 := length_encList_le encCRPQ CRPQ.size 41 length_encCRPQ_le one_le_crpqSize Γ.disjuncts
  rw [length_encUCRPQ, UCRPQ.size]
  omega

theorem ucrpqSize_le (Γ : UCRPQ) : Γ.size ≤ 2 * (encUCRPQ Γ).length + 1 := by
  have h0 := binLen_le Γ.arity
  have h1 := sum_le_length_encList encCRPQ CRPQ.size crpqSize_le Γ.disjuncts
  rw [length_encUCRPQ, UCRPQ.size]
  omega

theorem sum_alphabet (s : Finset ℕ) :
    (∑ a ∈ s, binLen a) = ((s.sort (· ≤ ·)).map binLen).sum := by
  conv_lhs => rw [← Finset.sort_toFinset s (· ≤ ·)]
  exact List.sum_toFinset _ (Finset.sort_nodup s (· ≤ ·))

theorem length_enc (I : Instance) : (enc I).length =
    2 * (encList encNat (I.alphabet.sort (· ≤ ·))).length + 1 +
      (2 * (encUCRPQ I.query).length + 1 + (encNat I.k).length) := by
  simp only [enc, Function.Embedding.trans_apply, length_encPair]
  rfl

theorem length_enc_le (I : Instance) : (enc I).length ≤ 167 * Problem.size I := by
  have h1 := length_encList_le encNat binLen 1 length_encNat_le one_le_binLen
    (I.alphabet.sort (· ≤ ·))
  have h2 := length_encUCRPQ_le I.query
  have h3 := length_encNat_le I.k
  have h3' := one_le_binLen I.k
  rw [length_enc, Problem.size, sum_alphabet]
  omega

theorem size_le_length_enc (I : Instance) : Problem.size I ≤ 2 * (enc I).length + 1 := by
  have h1 := sum_le_length_encList encNat binLen binLen_le (I.alphabet.sort (· ≤ ·))
  have h2 := ucrpqSize_le I.query
  have h3 := binLen_le I.k
  rw [length_enc, Problem.size, sum_alphabet]
  omega

end Bounds

/-- The encoding length is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨167, 1, fun i => by have := length_enc_le i; rw [pow_one]; omega⟩

/-- `Problem.size` is at most linear in the encoding length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨2, 1, fun i => by have := size_le_length_enc i; rw [pow_one]; omega⟩

end Spec

/-- **Corollary 5.4**: the minimization problem for UCRPQs (is a given UCRPQ over `𝔸`
equivalent to a UCRPQ over `𝔸` whose every CRPQ has at most `k` atoms?) is ExpSpace-complete
under polynomial-time many-one reductions, for the encoding `Spec.enc`. -/
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes i}
