import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool

/-!
# The statement of Theorem 5.11: #ADORNMENTS is #P-hard

An instance `(Π, q)` of #ADORNMENTS is encoded as a bit string with the library's standard
building blocks: `encNat` (binary digits, least significant first) for natural numbers,
`encBool` for a tag bit, `encPair` (framed first component followed by the second) for pairs,
and `encList` (concatenation of framed elements) for lists.

* a term is the pair `(tag, index)` with tag `false` for a variable and `true` for a constant;
* an atom is the pair `(pred, args)`;
* a rule is the pair `(head, body)`;
* an instance is the pair `(program, query)`.

The encoding length and `Problem.size` are within a constant factor of each other.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A term as a tagged number: `false` for a variable, `true` for a constant. -/
def termToPair : Problem.Term → Bool × ℕ
  | .var v => (false, v)
  | .const c => (true, c)

theorem termToPair_injective : Function.Injective termToPair := by
  intro a b h
  cases a <;> cases b <;> simp_all [termToPair]

/-- Encoding of a term: its tag bit (framed) followed by the binary digits of its index. -/
def encTerm : Problem.Term ↪ List Bool :=
  ⟨fun t => encPair encBool encNat (termToPair t),
    fun _ _ h => termToPair_injective ((encPair encBool encNat).injective h)⟩

/-- Encoding of an atom: its framed predicate symbol followed by its list of terms. -/
def encAtom : Problem.Atom ↪ List Bool :=
  ⟨fun a => encPair encNat (encList encTerm) (a.pred, a.args), fun a b h => by
    have := (encPair encNat (encList encTerm)).injective h
    cases a; cases b; simp_all⟩

/-- Encoding of a rule: its framed head atom followed by its list of body atoms. -/
def encRule : Problem.Rule ↪ List Bool :=
  ⟨fun r => encPair encAtom (encList encAtom) (r.head, r.body), fun a b h => by
    have := (encPair encAtom (encList encAtom)).injective h
    cases a; cases b; simp_all⟩

/-- Encoding of an instance `(Π, q)`: the framed list of rules of `Π` followed by the binary
digits of `q`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encPair (encList encRule) encNat (i.program, i.query), fun a b h => by
    have := (encPair (encList encRule) encNat).injective h
    cases a; cases b; simp_all⟩

/-! ## Length bounds -/

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem size_le_log2 (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 := by
  exact Nat.size_le.mpr Nat.lt_log2_self

theorem log2_le_size (n : ℕ) : Nat.log2 n ≤ Nat.size n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.log2_zero]
  · exact (Nat.lt_size.mpr (Nat.log2_self_le hn.ne')).le

theorem length_encList_le_of {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (K : ℕ)
    (h : ∀ x, 2 * (e x).length + 1 ≤ K * s x) (l : List α) :
    (encList e l).length ≤ K * (l.map s).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := h a
    nlinarith

theorem sum_le_length_encList_of {α : Type} (e : α ↪ List Bool) (s : α → ℕ)
    (h : ∀ x, s x ≤ (e x).length + 1) (l : List α) :
    (l.map s).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := h a
    omega

theorem length_encTerm (t : Problem.Term) :
    (encTerm t).length = 3 + Nat.size (termToPair t).2 := by
  simp [encTerm, encBool_apply, Nat.size_eq_bits_len]
  omega

theorem size_term (t : Problem.Term) :
    t.size = 2 + Nat.log2 (termToPair t).2 := by
  cases t <;> simp [Problem.Term.size, Problem.bitLength, termToPair] <;> omega

theorem encTerm_upper (t : Problem.Term) : 2 * (encTerm t).length + 1 ≤ 5 * t.size := by
  rw [length_encTerm, size_term]
  have := size_le_log2 (termToPair t).2
  omega

theorem encTerm_lower (t : Problem.Term) : t.size ≤ (encTerm t).length + 1 := by
  rw [length_encTerm, size_term]
  have := log2_le_size (termToPair t).2
  omega

theorem length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * Nat.size a.pred + 1 + (encList encTerm a.args).length := by
  simp [encAtom, Nat.size_eq_bits_len]

theorem encAtom_upper (a : Problem.Atom) : 2 * (encAtom a).length + 1 ≤ 11 * a.size := by
  rw [length_encAtom]
  have h1 := length_encList_le_of encTerm Problem.Term.size 5 encTerm_upper a.args
  have h2 := size_le_log2 a.pred
  simp only [Problem.Atom.size, Problem.bitLength]
  omega

theorem encAtom_lower (a : Problem.Atom) : a.size ≤ (encAtom a).length + 1 := by
  rw [length_encAtom]
  have h1 := sum_le_length_encList_of encTerm Problem.Term.size encTerm_lower a.args
  have h2 := log2_le_size a.pred
  simp only [Problem.Atom.size, Problem.bitLength]
  omega

theorem length_encRule (r : Problem.Rule) :
    (encRule r).length = 2 * (encAtom r.head).length + 1 + (encList encAtom r.body).length := by
  simp [encRule]

theorem encRule_upper (r : Problem.Rule) : 2 * (encRule r).length + 1 ≤ 23 * r.size := by
  rw [length_encRule]
  have h1 := length_encList_le_of encAtom Problem.Atom.size 11 encAtom_upper r.body
  have h2 := encAtom_upper r.head
  simp only [Problem.Rule.size]
  omega

theorem encRule_lower (r : Problem.Rule) : r.size ≤ (encRule r).length + 1 := by
  rw [length_encRule]
  have h1 := sum_le_length_encList_of encAtom Problem.Atom.size encAtom_lower r.body
  have h2 := encAtom_lower r.head
  simp only [Problem.Rule.size]
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encList encRule i.program).length + 1 + Nat.size i.query := by
  simp [enc, Nat.size_eq_bits_len]

/-- The encoding is at most linearly longer than the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨46, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have h1 := length_encList_le_of encRule Problem.Rule.size 23 encRule_upper i.program
  have h2 := size_le_log2 i.query
  simp only [Problem.size, Problem.bitLength]
  omega

/-- The size of the instance is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have h1 := sum_le_length_encList_of encRule Problem.Rule.size encRule_lower i.program
  have h2 := log2_le_size i.query
  simp only [Problem.size, Problem.bitLength]
  omega

end Spec

/-- **Theorem 5.11.** #ADORNMENTS is #P-hard (under metric, i.e. one-query, reductions), for the
encoding `Spec.enc` of its instances and the binary encoding of its values. -/
def MainStatement : Prop :=
  Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat Problem.count
