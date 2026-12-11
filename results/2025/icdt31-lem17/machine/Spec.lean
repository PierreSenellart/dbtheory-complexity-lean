import Problem
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of boundedness instances as bit strings

Instances `(π, G)` of `Problem` are encoded with the library's standard combinators:

* a natural number (relation symbol, variable, goal) by its little-endian binary digits
  (`Turing.MultiTapeTM.encNat`);
* an atom `R(Z₁, …, Zₘ)` as the pair `(R, [Z₁, …, Zₘ])`, encoded by
  `encPair encNat (encList encNat)`;
* a rule `C(X) ← R₁(U₁) ∧ ⋯ ∧ Rₛ(Uₛ)` as the pair `(head, [body atoms])`, encoded by
  `encPair encAtom (encList encAtom)`;
* an instance as the pair `(rules, goal)`, encoded by `encPair (encList encRule) encNat`.

`encPair` frames its first component and `encList` frames every element, so each level is
injective. The encoded length is within a constant factor of `Problem.size`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- An atom as the pair of its relation symbol and its argument list. -/
def atomTuple : Problem.Atom ↪ ℕ × List ℕ :=
  ⟨fun a => (a.pred, a.args), by
    rintro ⟨p, l⟩ ⟨p', l'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl⟩

/-- A rule as the pair of its head atom and its list of body atoms. -/
def ruleTuple : Problem.Rule ↪ Problem.Atom × List Problem.Atom :=
  ⟨fun r => (r.head, r.body), by
    rintro ⟨h, b⟩ ⟨h', b'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl⟩

/-- An instance as the pair of its list of rules and its goal predicate. -/
def instanceTuple : Problem.Instance ↪ List Problem.Rule × ℕ :=
  ⟨fun i => (i.rules, i.goal), by
    rintro ⟨r, g⟩ ⟨r', g'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl⟩

/-- Encoding of an atom: its relation symbol in binary, followed by the list of its
arguments in binary. -/
def encAtom : Problem.Atom ↪ List Bool :=
  atomTuple.trans (encPair encNat (encList encNat))

/-- Encoding of a rule: its head atom, followed by the list of its body atoms. -/
def encRule : Problem.Rule ↪ List Bool :=
  ruleTuple.trans (encPair encAtom (encList encAtom))

/-- Encoding of an instance `(π, G)`: the list of the rules of `π`, followed by the goal
predicate `G` in binary. -/
def enc : Problem.Instance ↪ List Bool :=
  instanceTuple.trans (encPair (encList encRule) encNat)

/-! ## Length bounds -/

lemma length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

lemma one_le_bits (n : ℕ) : 1 ≤ Problem.bits n := le_max_left _ _

lemma length_encNat_le_bits (n : ℕ) : (encNat n).length ≤ Problem.bits n := by
  rw [length_encNat]; exact le_max_right _ _

lemma bits_le_length_encNat (n : ℕ) : Problem.bits n ≤ (encNat n).length + 1 := by
  rw [length_encNat]; unfold Problem.bits; omega

/-- A generic bound on the length of a list encoding from per-element bounds. -/
lemma length_encList_le {α : Type} (e : α ↪ List Bool) (f : α → ℕ) (k : ℕ)
    (hf : ∀ a, 1 ≤ f a) (he : ∀ a, (e a).length ≤ k * f a) (l : List α) :
    (encList e l).length ≤ (2 * k + 1) * (l.map f).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := he a
    have h2 := hf a
    rw [Nat.mul_add]
    have : 2 * (e a).length + 1 ≤ (2 * k + 1) * f a := by nlinarith
    omega

/-- A generic lower bound on the length of a list encoding from per-element bounds. -/
lemma le_length_encList {α : Type} (e : α ↪ List Bool) (f : α → ℕ)
    (he : ∀ a, f a ≤ (e a).length + 1) (l : List α) :
    (l.map f).sum ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := he a
    omega

lemma one_le_atomSize (a : Problem.Atom) : 1 ≤ Problem.atomSize a := by
  have := one_le_bits a.pred
  unfold Problem.atomSize; omega

lemma one_le_ruleSize (r : Problem.Rule) : 1 ≤ Problem.ruleSize r := by
  have := one_le_atomSize r.head
  unfold Problem.ruleSize; omega

lemma length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * (encNat a.pred).length + 1 + (encList encNat a.args).length := by
  simp only [encAtom, Function.Embedding.trans_apply, length_encPair]; rfl

lemma length_encRule (r : Problem.Rule) :
    (encRule r).length = 2 * (encAtom r.head).length + 1 + (encList encAtom r.body).length := by
  simp only [encRule, Function.Embedding.trans_apply, length_encPair]; rfl

lemma length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encList encRule i.rules).length + 1 + (encNat i.goal).length := by
  simp only [enc, Function.Embedding.trans_apply, length_encPair]; rfl

lemma length_encAtom_le (a : Problem.Atom) : (encAtom a).length ≤ 3 * Problem.atomSize a := by
  rw [length_encAtom]
  have h1 := length_encNat_le_bits a.pred
  have h2 := length_encList_le encNat Problem.bits 1 one_le_bits
    (fun n => by have := length_encNat_le_bits n; omega) a.args
  unfold Problem.atomSize
  have := one_le_bits a.pred
  omega

lemma atomSize_le_length_encAtom (a : Problem.Atom) :
    Problem.atomSize a ≤ (encAtom a).length := by
  rw [length_encAtom]
  have h1 := bits_le_length_encNat a.pred
  have h2 := le_length_encList encNat Problem.bits bits_le_length_encNat a.args
  unfold Problem.atomSize
  omega

lemma length_encRule_le (r : Problem.Rule) : (encRule r).length ≤ 7 * Problem.ruleSize r := by
  rw [length_encRule]
  have h1 := length_encAtom_le r.head
  have h2 := length_encList_le encAtom Problem.atomSize 3 one_le_atomSize
    length_encAtom_le r.body
  have := one_le_atomSize r.head
  unfold Problem.ruleSize
  omega

lemma ruleSize_le_length_encRule (r : Problem.Rule) :
    Problem.ruleSize r ≤ (encRule r).length := by
  rw [length_encRule]
  have h1 := atomSize_le_length_encAtom r.head
  have h2 := le_length_encList encAtom Problem.atomSize
    (fun a => by have := atomSize_le_length_encAtom a; omega) r.body
  unfold Problem.ruleSize
  omega

/-- The encoding is at most linearly longer than the instance size. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨30, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have h1 := length_encList_le encRule Problem.ruleSize 7 one_le_ruleSize
    length_encRule_le i.rules
  have h2 := length_encNat_le_bits i.goal
  unfold Problem.size
  omega

/-- The instance size is at most the length of the encoding plus one. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have h1 := le_length_encList encRule Problem.ruleSize
    (fun r => by have := ruleSize_le_length_encRule r; omega) i.rules
  have h2 := bits_le_length_encNat i.goal
  unfold Problem.size
  omega

end Spec

/-- **Lemma 17.** Deciding boundedness of connected linear monadic queries in plain datalog
is `PSPACE`-hard: every problem in `PSPACE` reduces in polynomial time to the set of
yes-instances of `Problem`, under the encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.PSPACEHard Spec.enc {i | Problem.IsYes i}
