import Problem
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Corollary 6.4 (`SVC^w_ACQ` is `#P`-hard for every reversible `w`)

Bit-string encodings of the instances of `Problem.count w` (`SVC^w_ACQ`) and of
`Problem.msCount w` (counting minimal supports), built from the library's combinators
`encNat` (binary, least significant bit first), `encSum` (one tag bit), `encPair` (framed first
component followed by the second) and `encList` (concatenation of framed elements), with linear
bounds in both directions between the length of the code and the size of the instance.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## Encodings of terms, atoms and facts -/

/-- A term as a tagged natural number: `inl x` for the variable `x`, `inr c` for the
constant `c`. -/
def termToSum : Problem.Term → ℕ ⊕ ℕ
  | Problem.Term.var x => Sum.inl x
  | Problem.Term.const c => Sum.inr c

theorem termToSum_injective : Function.Injective termToSum := by
  intro s t h
  cases s <;> cases t <;> simp_all [termToSum]

/-- Encoding of a term: a tag bit (`false` for a variable, `true` for a constant) followed by
the binary name. -/
def encTerm : Problem.Term ↪ List Bool :=
  (⟨termToSum, termToSum_injective⟩ : Problem.Term ↪ ℕ ⊕ ℕ).trans (encSum encNat encNat)

/-- Encoding of an atom: the pair (relation name in binary, list of encoded terms). -/
def encAtom : Problem.Atom ↪ List Bool :=
  (⟨fun a => (a.rel, a.args), fun a b h => by
      cases a; cases b; simp_all⟩ : Problem.Atom ↪ ℕ × List Problem.Term).trans
    (encPair encNat (encList encTerm))

/-- Encoding of a fact: the pair (relation name in binary, list of constants in binary). -/
def encFact : Problem.Fact ↪ List Bool :=
  (⟨fun f => (f.rel, f.args), fun a b h => by
      cases a; cases b; simp_all⟩ : Problem.Fact ↪ ℕ × List ℕ).trans
    (encPair encNat (encList encNat))

/-! ## Encodings of the instances -/

/-- Encoding of an instance of `SVC^w_ACQ`: the nested pair
`(query, (endo, (exo, fact)))`, with the query and the two lists of facts encoded by `encList`. -/
def enc : Problem.Instance ↪ List Bool :=
  (⟨fun I => (I.query, (I.endo, (I.exo, I.fact))), fun a b h => by
      cases a; cases b; simp_all⟩ :
      Problem.Instance ↪ Problem.CQ × (List Problem.Fact × (List Problem.Fact × Problem.Fact))).trans
    (encPair (encList encAtom) (encPair (encList encFact) (encPair (encList encFact) encFact)))

/-- Encoding of an instance of `eval-#ms_ACQ`: the pair `(query, db)`. -/
def encMS : Problem.MSInstance ↪ List Bool :=
  (⟨fun J => (J.query, J.db), fun a b h => by
      cases a; cases b; simp_all⟩ : Problem.MSInstance ↪ Problem.CQ × List Problem.Fact).trans
    (encPair (encList encAtom) (encList encFact))

/-! ## Length bounds -/

section Bounds

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem bitLength_eq (n : ℕ) : Problem.bitLength n = max n.size 1 := rfl

/-- Upper bound on the length of an encoded list by a per-element weight. -/
theorem length_encList_le {α : Type} (e : α ↪ List Bool) (f : α → ℕ) (k : ℕ)
    (h : ∀ a, 2 * (e a).length + 1 ≤ k * f a) (l : List α) :
    (encList e l).length ≤ k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := h a
    rw [Nat.mul_add]
    omega

/-- Lower bound on the length of an encoded list by a per-element weight. -/
theorem le_length_encList {α : Type} (e : α ↪ List Bool) (f : α → ℕ)
    (h : ∀ a, f a ≤ 2 * (e a).length + 1) (l : List α) :
    (l.map f).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := h a
    omega

theorem length_encTerm (t : Problem.Term) :
    (encTerm t).length =
      (match t with
        | Problem.Term.var x => x.size
        | Problem.Term.const c => c.size) + 1 := by
  cases t <;> simp [encTerm, termToSum, Function.Embedding.trans_apply, Nat.size_eq_bits_len]

theorem encTerm_upper (t : Problem.Term) : 2 * (encTerm t).length + 1 ≤ 3 * Problem.Term.size t := by
  rw [length_encTerm]
  cases t <;> simp only [Problem.Term.size, bitLength_eq] <;> omega

theorem encTerm_lower (t : Problem.Term) : Problem.Term.size t ≤ 2 * (encTerm t).length + 1 := by
  rw [length_encTerm]
  cases t <;> simp only [Problem.Term.size, bitLength_eq] <;> omega

theorem encAtom_apply (a : Problem.Atom) :
    encAtom a = encPair encNat (encList encTerm) (a.rel, a.args) := rfl

theorem length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * a.rel.size + 1 + (encList encTerm a.args).length := by
  simp [encAtom_apply, Nat.size_eq_bits_len]

theorem encAtom_upper (a : Problem.Atom) : 2 * (encAtom a).length + 1 ≤ 7 * Problem.Atom.size a := by
  rw [length_encAtom]
  have := length_encList_le encTerm Problem.Term.size 3 encTerm_upper a.args
  simp only [Problem.Atom.size, bitLength_eq]
  omega

theorem encAtom_lower (a : Problem.Atom) : Problem.Atom.size a ≤ 2 * (encAtom a).length + 1 := by
  rw [length_encAtom]
  have := le_length_encList encTerm Problem.Term.size encTerm_lower a.args
  simp only [Problem.Atom.size, bitLength_eq]
  omega

theorem encFact_apply (f : Problem.Fact) :
    encFact f = encPair encNat (encList encNat) (f.rel, f.args) := rfl

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length = 2 * f.rel.size + 1 + (encList encNat f.args).length := by
  simp [encFact_apply, Nat.size_eq_bits_len]

theorem encNat_upper (n : ℕ) : 2 * (encNat n).length + 1 ≤ 3 * Problem.bitLength n := by
  rw [length_encNat, bitLength_eq]; omega

theorem encNat_lower (n : ℕ) : Problem.bitLength n ≤ 2 * (encNat n).length + 1 := by
  rw [length_encNat, bitLength_eq]; omega

theorem encFact_upper (f : Problem.Fact) : (encFact f).length ≤ 3 * Problem.Fact.size f := by
  rw [length_encFact]
  have := length_encList_le encNat Problem.bitLength 3 encNat_upper f.args
  simp only [Problem.Fact.size, bitLength_eq]
  omega

theorem encFact_upper' (f : Problem.Fact) :
    2 * (encFact f).length + 1 ≤ 7 * Problem.Fact.size f := by
  have := encFact_upper f
  have : 1 ≤ Problem.Fact.size f := by simp only [Problem.Fact.size]; omega
  omega

theorem encFact_lower (f : Problem.Fact) : Problem.Fact.size f ≤ (encFact f).length + 1 := by
  rw [length_encFact]
  have := le_length_encList encNat Problem.bitLength encNat_lower f.args
  simp only [Problem.Fact.size, bitLength_eq]
  omega

theorem encFact_lower' (f : Problem.Fact) : Problem.Fact.size f ≤ 2 * (encFact f).length + 1 := by
  have := encFact_lower f
  omega

theorem enc_apply (I : Problem.Instance) :
    enc I = encPair (encList encAtom)
      (encPair (encList encFact) (encPair (encList encFact) encFact))
      (I.query, (I.endo, (I.exo, I.fact))) := rfl

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (encList encAtom I.query).length + 1 +
        (2 * (encList encFact I.endo).length + 1 +
          (2 * (encList encFact I.exo).length + 1 + (encFact I.fact).length)) := by
  simp [enc_apply]

theorem encMS_apply (J : Problem.MSInstance) :
    encMS J = encPair (encList encAtom) (encList encFact) (J.query, J.db) := rfl

theorem length_encMS (J : Problem.MSInstance) :
    (encMS J).length =
      2 * (encList encAtom J.query).length + 1 + (encList encFact J.db).length := by
  simp [encMS_apply]

end Bounds

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 := length_encList_le encAtom Problem.Atom.size 7 encAtom_upper I.query
  have h2 := length_encList_le encFact Problem.Fact.size 7 encFact_upper' I.endo
  have h3 := length_encList_le encFact Problem.Fact.size 7 encFact_upper' I.exo
  have h4 := encFact_upper I.fact
  simp only [Problem.size]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  have h1 := le_length_encList encAtom Problem.Atom.size encAtom_lower I.query
  have h2 := le_length_encList encFact Problem.Fact.size encFact_lower' I.endo
  have h3 := le_length_encList encFact Problem.Fact.size encFact_lower' I.exo
  have h4 := encFact_lower I.fact
  simp only [Problem.size]
  omega

theorem encMS_length_le :
    ∃ c d : ℕ, ∀ i, (encMS i).length ≤ c * (Problem.msSize i + 1) ^ d := by
  refine ⟨14, 1, fun J => ?_⟩
  rw [length_encMS, pow_one]
  have h1 := length_encList_le encAtom Problem.Atom.size 7 encAtom_upper J.query
  have h2 := length_encList_le encFact Problem.Fact.size 7 encFact_upper' J.db
  simp only [Problem.msSize]
  omega

theorem msSize_le_encMS :
    ∃ c d : ℕ, ∀ i, Problem.msSize i ≤ c * ((encMS i).length + 1) ^ d := by
  refine ⟨1, 1, fun J => ?_⟩
  rw [length_encMS, pow_one]
  have h1 := le_length_encList encAtom Problem.Atom.size encAtom_lower J.query
  have h2 := le_length_encList encFact Problem.Fact.size encFact_lower' J.db
  simp only [Problem.msSize]
  omega

end Spec

/-- Corollary 6.4: for every weight function `q`, if counting the minimal supports
(`Problem.msCount q`) is computable in polynomial time with an oracle for the bits of
`Problem.count q` (reversibility of `q`), then every `#P` function is computable in polynomial
time with an oracle for the bits of `Problem.count q`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.ComputableInPolyTimeWithOracle
      (Cslib.Complexity.bitGraph Spec.enc (Problem.count q)) (Problem.msCount q)
      Spec.encMS Turing.MultiTapeTM.encNat →
    Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP (Problem.count q)
