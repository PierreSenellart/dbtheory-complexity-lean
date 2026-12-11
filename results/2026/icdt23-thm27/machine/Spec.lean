import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

/-!
# Theorem 27 of Oriol (ICDT 2026): deciding `CQ¹¬_HT` membership is NP-hard

This file fixes a bit-string encoding `Spec.enc` of the instances of `Problem` (boolean queries
with negated atoms), proves that its length is polynomially related to `Problem.size`, and states
the theorem as `MainStatement`.

The encoding is assembled from the standard encodings of the library
(`Turing.MultiTapeTM`):

* a term is a tagged sum (`encSum`) of two natural numbers in binary (`encNat`): tag bit `false`
  for a variable, `true` for a constant;
* an atom is the pair (`encPair`) of its predicate name in binary and the framed list
  (`encList`) of its argument terms;
* a query is the pair (`encPair`) of the framed list of its positive atoms and the framed list
  of its negated atoms.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-- Query terms as a sum: variables on the left, constants on the right. -/
def qtermEquiv : QTerm ≃ ℕ ⊕ ℕ where
  toFun
    | .var v => .inl v
    | .cst c => .inr c
  invFun
    | .inl v => .var v
    | .inr c => .cst c
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

/-- Atoms as pairs of a predicate name and an argument list. -/
def atomEquiv : Atom QTerm ≃ ℕ × List QTerm where
  toFun a := (a.pred, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Queries as pairs of the list of positive atoms and the list of negated atoms. -/
def queryEquiv : Query ≃ List (Atom QTerm) × List (Atom QTerm) where
  toFun q := (q.pos, q.neg)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encoding of a term: a tag bit (`false` for a variable, `true` for a constant) followed by the
binary digits of its name, least significant first. -/
def encQTerm : QTerm ↪ List Bool :=
  qtermEquiv.toEmbedding.trans (encSum encNat encNat)

/-- Encoding of an atom: the framed binary predicate name, followed by the concatenation of the
framed encodings of its arguments. -/
def encAtom : Atom QTerm ↪ List Bool :=
  atomEquiv.toEmbedding.trans (encPair encNat (encList encQTerm))

/-- Encoding of a query: the framed concatenation of the framed encodings of its positive atoms,
followed by the concatenation of the framed encodings of its negated atoms. -/
def encQuery : Query ↪ List Bool :=
  queryEquiv.toEmbedding.trans (encPair (encList encAtom) (encList encAtom))

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encQuery

theorem length_encQTerm (t : QTerm) : (encQTerm t).length = t.size := by
  cases t <;>
    simp [encQTerm, qtermEquiv, QTerm.size, encNat_apply, Nat.size_eq_bits_len, Nat.add_comm]

theorem one_le_size_qterm (t : QTerm) : 1 ≤ t.size := by
  cases t <;> simp [QTerm.size]

theorem length_encAtom (a : Atom QTerm) :
    (encAtom a).length =
      2 * Nat.size a.pred + 1 + (a.args.map fun t => 2 * t.size + 1).sum := by
  simp only [encAtom, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, atomEquiv,
    Equiv.coe_fn_mk, length_encPair, encNat_apply, ← Nat.size_eq_bits_len, length_encList,
    length_encQTerm]

theorem length_encQuery (q : Query) :
    (encQuery q).length =
      2 * (q.pos.map fun a => 2 * (encAtom a).length + 1).sum + 1 +
        (q.neg.map fun a => 2 * (encAtom a).length + 1).sum := by
  simp only [encQuery, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, queryEquiv,
    Equiv.coe_fn_mk, length_encPair, length_encList]

theorem sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sum_map_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem length_encAtom_le (a : Atom QTerm) : (encAtom a).length ≤ 3 * a.size := by
  rw [length_encAtom, Atom.size]
  have h := sum_map_le_sum_map a.args (fun t => 2 * t.size + 1) (fun t => 3 * t.size)
    (fun t _ => by have := one_le_size_qterm t; omega)
  rw [sum_map_mul] at h
  omega

theorem size_le_length_encAtom (a : Atom QTerm) : a.size ≤ (encAtom a).length := by
  rw [length_encAtom, Atom.size]
  have h := sum_map_le_sum_map a.args QTerm.size (fun t => 2 * t.size + 1)
    (fun t _ => by omega)
  omega

theorem size_eq (q : Query) :
    Problem.size q = 1 + (q.pos.map Atom.size).sum + (q.neg.map Atom.size).sum := rfl

theorem enc_apply (i : Problem.Instance) : enc i = encQuery i := rfl

theorem length_encQuery_le_size (q : Query) : (encQuery q).length ≤ 21 * Problem.size q := by
  rw [length_encQuery, size_eq]
  have hp := sum_map_le_sum_map (Query.pos q) (fun a => 2 * (encAtom a).length + 1)
    (fun a => 7 * a.size) (fun a _ => by
      have := length_encAtom_le a; have : 1 ≤ a.size := by simp only [Atom.size]; omega
      omega)
  have hn := sum_map_le_sum_map (Query.neg q) (fun a => 2 * (encAtom a).length + 1)
    (fun a => 7 * a.size) (fun a _ => by
      have := length_encAtom_le a; have : 1 ≤ a.size := by simp only [Atom.size]; omega
      omega)
  rw [sum_map_mul] at hp hn
  omega

theorem size_le_length_encQuery (q : Query) : Problem.size q ≤ (encQuery q).length := by
  rw [length_encQuery, size_eq]
  have hp := sum_map_le_sum_map (Query.pos q) Atom.size
    (fun a => 2 * (encAtom a).length + 1) (fun a _ => by
      have := size_le_length_encAtom a; omega)
  have hn := sum_map_le_sum_map (Query.neg q) Atom.size
    (fun a => 2 * (encAtom a).length + 1) (fun a _ => by
      have := size_le_length_encAtom a; omega)
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨21, 1, fun i => by have := length_encQuery_le_size i; rw [enc_apply]; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := size_le_length_encQuery i; rw [enc_apply]; rw [pow_one]; omega⟩

end Spec

/-- Theorem 27: deciding membership in `CQ¹¬_HT` (whether a query of `CQ¹¬` satisfies the
Homomorphism Theorem, Definition 4) is NP-hard, for the instance encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
