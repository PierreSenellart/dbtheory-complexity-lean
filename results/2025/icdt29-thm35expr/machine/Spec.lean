import Problem
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Bit-string encoding of linear FC-Datalog programs, and the main statement

`Spec.enc` encodes an FC-Datalog program (`Problem.Instance`) as a bit string, by composing the
library's standard encodings:

* natural numbers: `Turing.MultiTapeTM.encNat` (little-endian binary digits, `Nat.bits`);
* pairs: `Turing.MultiTapeTM.encPair` (framed first component, then the second component);
* lists: `Turing.MultiTapeTM.encList` (concatenation of the framed elements);
* binary sums: `Turing.MultiTapeTM.encSum` (one tag bit, then the payload).

Each syntactic type of `Problem` is first sent injectively to a type built from `ℕ`, `×`,
`List` and `⊕`, which is then encoded with these combinators:

* `Sym`     ↦ `ℕ ⊕ ℕ` (terminal / variable);
* `Atom`    ↦ `(ℕ × List Sym) ⊕ (ℕ × List ℕ)` (pattern equation / relation atom);
* `Rule`    ↦ `ℕ × (List ℕ × List Atom)` (head symbol, head variables, body);
* `Program` ↦ `ℕ × (List (ℕ × ℕ) × (ℕ × List Rule))` (universe variable, declared relations
  with arities, `Ans`, rules).

The encoding length and `Problem.size` are within constant factors of each other
(`Spec.enc_length_le`, `Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## Encodings of the components -/

/-- A pattern symbol as a sum: `inl a` for a terminal `a`, `inr x` for a variable `x`. -/
def symToSum : Problem.Sym → ℕ ⊕ ℕ
  | .term a => .inl a
  | .var x => .inr x

theorem symToSum_injective : Function.Injective symToSum := by
  intro s t h; cases s <;> cases t <;> simp_all [symToSum]

/-- Encoding of a pattern symbol: a tag bit (`false` terminal, `true` variable) followed by the
binary digits of its index. -/
def encSym : Problem.Sym ↪ List Bool :=
  (⟨symToSum, symToSum_injective⟩ : Problem.Sym ↪ ℕ ⊕ ℕ).trans (encSum encNat encNat)

/-- An atom as a sum: `inl (x, α)` for `x ≐ α`, `inr (R, ys)` for `R(ys)`. -/
def atomToSum : Problem.Atom → (ℕ × List Problem.Sym) ⊕ (ℕ × List ℕ)
  | .eq x α => .inl (x, α)
  | .rel R ys => .inr (R, ys)

theorem atomToSum_injective : Function.Injective atomToSum := by
  intro s t h; cases s <;> cases t <;> simp_all [atomToSum]

/-- Encoding of an atom: a tag bit (`false` pattern equation, `true` relation atom), then the
pair (variable, pattern) or (relation symbol, argument variables). -/
def encAtom : Problem.Atom ↪ List Bool :=
  (⟨atomToSum, atomToSum_injective⟩ : Problem.Atom ↪ _).trans
    (encSum (encPair encNat (encList encSym)) (encPair encNat (encList encNat)))

/-- A rule as the triple (head relation symbol, head arguments, body). -/
def ruleToTuple (ρ : Problem.Rule) : ℕ × (List ℕ × List Problem.Atom) :=
  (ρ.headRel, ρ.headArgs, ρ.body)

theorem ruleToTuple_injective : Function.Injective ruleToTuple := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; simp_all [ruleToTuple]

/-- Encoding of a rule: its head relation symbol, its head variables and its body. -/
def encRule : Problem.Rule ↪ List Bool :=
  (⟨ruleToTuple, ruleToTuple_injective⟩ : Problem.Rule ↪ _).trans
    (encPair encNat (encPair (encList encNat) (encList encAtom)))

/-- A program as the tuple (universe variable, declared relations, `Ans`, rules). -/
def programToTuple (P : Problem.Program) : ℕ × (List (ℕ × ℕ) × (ℕ × List Problem.Rule)) :=
  (P.univVar, P.relations, P.ans, P.rules)

theorem programToTuple_injective : Function.Injective programToTuple := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; simp_all [programToTuple]

/-- **The encoding of instances.** A program is encoded as its universe variable, its list of
declared (relation symbol, arity) pairs, its output symbol `Ans`, and its list of rules. -/
def enc : Problem.Instance ↪ List Bool :=
  (⟨programToTuple, programToTuple_injective⟩ : Problem.Program ↪ _).trans
    (encPair encNat (encPair (encList (encPair encNat encNat)) (encPair encNat (encList encRule))))

/-! ## Length computations -/

theorem length_encList' {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame, ih]

theorem sum_map_le_mul {α : Type} (l : List α) (f g : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ l, f a ≤ c * g a) : (l.map f).sum ≤ c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    omega

theorem sum_map_le {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  simpa using sum_map_le_mul l f g 1 (by simpa using h)

theorem bits_length_le_numSize (n : ℕ) : n.bits.length ≤ Problem.numSize n := by
  rw [Nat.size_eq_bits_len]; exact le_max_right _ _

theorem numSize_le_bits_length (n : ℕ) : Problem.numSize n ≤ n.bits.length + 1 := by
  rw [Nat.size_eq_bits_len, Problem.numSize]; omega

theorem one_le_numSize (n : ℕ) : 1 ≤ Problem.numSize n := le_max_left _ _

theorem encSym_length (s : Problem.Sym) :
    (encSym s).length ≤ s.size ∧ s.size ≤ (encSym s).length + 1 := by
  cases s with
  | term a =>
    have := bits_length_le_numSize a; have := numSize_le_bits_length a
    simp [encSym, symToSum, Problem.Sym.size]; omega
  | var x =>
    have := bits_length_le_numSize x; have := numSize_le_bits_length x
    simp [encSym, symToSum, Problem.Sym.size]; omega

theorem encList_nat_length (l : List ℕ) :
    (encList encNat l).length ≤ 3 * (l.map Problem.numSize).sum ∧
      (l.map Problem.numSize).sum ≤ (encList encNat l).length := by
  rw [length_encList']
  refine ⟨sum_map_le_mul _ _ _ _ fun a _ => ?_, sum_map_le _ _ _ fun a _ => ?_⟩
  · have := bits_length_le_numSize a; have := one_le_numSize a; simp; omega
  · have := numSize_le_bits_length a; simp; omega

theorem encAtom_length (φ : Problem.Atom) :
    (encAtom φ).length ≤ 3 * φ.size ∧ φ.size ≤ (encAtom φ).length := by
  cases φ with
  | eq x α =>
    have h1 := bits_length_le_numSize x; have h2 := numSize_le_bits_length x
    have h3 : (encList encSym α).length ≤ 3 * (α.map Problem.Sym.size).sum := by
      rw [length_encList']
      exact sum_map_le_mul _ _ _ _ fun s _ => by
        have := (encSym_length s).1
        have : 1 ≤ s.size := by cases s <;> simp [Problem.Sym.size]
        omega
    have h4 : (α.map Problem.Sym.size).sum ≤ (encList encSym α).length := by
      rw [length_encList']
      exact sum_map_le _ _ _ fun s _ => by have := (encSym_length s).2; omega
    simp only [encAtom, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, atomToSum,
      encSum_inl, List.length_cons, length_encPair, encNat_apply, Problem.Atom.size]
    omega
  | rel R ys =>
    have h1 := bits_length_le_numSize R; have h2 := numSize_le_bits_length R
    have h3 := encList_nat_length ys
    simp only [encAtom, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, atomToSum,
      encSum_inr, List.length_cons, length_encPair, encNat_apply, Problem.Atom.size]
    omega

theorem encRule_length (ρ : Problem.Rule) :
    (encRule ρ).length ≤ 7 * ρ.size ∧ ρ.size ≤ (encRule ρ).length := by
  obtain ⟨h, args, body⟩ := ρ
  have h1 := bits_length_le_numSize h; have h2 := numSize_le_bits_length h
  have h3 := encList_nat_length args
  have h4 : (encList encAtom body).length ≤ 7 * (body.map Problem.Atom.size).sum := by
    rw [length_encList']
    exact sum_map_le_mul _ _ _ _ fun φ _ => by
      have := (encAtom_length φ).1
      have : 1 ≤ φ.size := by cases φ <;> simp only [Problem.Atom.size] <;> omega
      omega
  have h5 : (body.map Problem.Atom.size).sum ≤ (encList encAtom body).length := by
    rw [length_encList']
    exact sum_map_le _ _ _ fun φ _ => by have := (encAtom_length φ).2; omega
  simp only [encRule, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, ruleToTuple,
    length_encPair, encNat_apply, Problem.Rule.size]
  omega

theorem enc_length (P : Problem.Instance) :
    (enc P).length ≤ 15 * Problem.size P ∧ Problem.size P ≤ (enc P).length := by
  obtain ⟨u, rels, ans, rules⟩ := P
  have h1 := bits_length_le_numSize u; have h2 := numSize_le_bits_length u
  have h1' := bits_length_le_numSize ans; have h2' := numSize_le_bits_length ans
  have h3 : (encList (encPair encNat encNat) rels).length ≤
      7 * (rels.map fun p => Problem.numSize p.1 + Problem.numSize p.2).sum := by
    rw [length_encList']
    exact sum_map_le_mul _ _ _ _ fun p _ => by
      have := bits_length_le_numSize p.1; have := bits_length_le_numSize p.2
      have := one_le_numSize p.1; have := one_le_numSize p.2
      simp only [length_encPair, encNat_apply]; omega
  have h4 : (rels.map fun p => Problem.numSize p.1 + Problem.numSize p.2).sum ≤
      (encList (encPair encNat encNat) rels).length := by
    rw [length_encList']
    exact sum_map_le _ _ _ fun p _ => by
      have := numSize_le_bits_length p.1; have := numSize_le_bits_length p.2
      simp only [length_encPair, encNat_apply]; omega
  have h5 : (encList encRule rules).length ≤ 15 * (rules.map Problem.Rule.size).sum := by
    rw [length_encList']
    exact sum_map_le_mul _ _ _ _ fun ρ _ => by
      have := (encRule_length ρ).1
      have : 1 ≤ ρ.size := by simp only [Problem.Rule.size]; omega
      omega
  have h6 : (rules.map Problem.Rule.size).sum ≤ (encList encRule rules).length := by
    rw [length_encList']
    exact sum_map_le _ _ _ fun ρ _ => by have := (encRule_length ρ).2; omega
  simp only [enc, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, programToTuple,
    length_encPair, encNat_apply, Problem.size]
  omega

/-! ## Polynomial equivalence of the encoding length and `Problem.size` -/

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨15, 1, fun i => by have := (enc_length i).1; simp; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := (enc_length i).2; simp; omega⟩

end Spec

/-! ## Main statement

Theorem 3.5 (expression complexity): for every fixed word `w` (over a fixed alphabet), deciding
whether a given program `P` is a linear Boolean FC-Datalog program with `w ∈ L(P)` is in
`PSPACE`, and for some fixed word it is `PSPACE`-hard under polynomial-time reductions; programs
are encoded by `Spec.enc`. -/

open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ PSPACE Spec.enc) ∧
  (∃ q, PSPACEHard Spec.enc {i | Problem.IsYes q i})
