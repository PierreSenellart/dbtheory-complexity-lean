import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of instances of the CRPQ minimization problem

`Spec.enc` encodes an instance `(A, γ, k)` of `Problem.Instance` as a bit string, field by field,
with the library's framed tuple and list encodings:

* counts that `Problem.size` measures in unary (the number of letters of the alphabet and the
  number of states of an NFA) are encoded in unary (`encUnary`);
* every other number (variables, states and letters inside lists, the bound `k`) is encoded in
  binary (`encNat`);
* lists are encoded with `encList`, pairs and records with `encPair` / `enc_structure`.

The encoded length and `Problem.size` are polynomially (in fact linearly) related, in both
directions (`Spec.enc_length_le`, `Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of an NFA: number of states in unary, then the lists of initial and final states in
binary, then the list of transitions `(p, a, q)`, each component in binary. -/
enc_structure encNFA : Problem.NFA where
  numStates : encUnary,
  initial : (encList encNat),
  final : (encList encNat),
  trans : (encList (encPair encNat (encPair encNat encNat)))

/-- Encoding of an atom: source variable in binary, NFA, target variable in binary. -/
enc_structure encAtom : Problem.Atom where
  src : encNat,
  lang : encNFA,
  tgt : encNat

/-- Encoding of a CRPQ: list of output variables in binary, then list of atoms. -/
enc_structure encCRPQ : Problem.CRPQ where
  outputs : (encList encNat),
  atoms : (encList encAtom)

/-- Encoding of an instance: number of letters in unary, the query, and the bound `k` in
binary. -/
enc_structure encInstance : Problem.Instance where
  numLetters : encUnary,
  query : encCRPQ,
  k : encNat

/-- The encoding of instances of the CRPQ minimization problem as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-- `encNat n` has at most `binLen n` bits. -/
theorem size_le_binLen (n : ℕ) : n.size ≤ Problem.binLen n :=
  Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)

/-- `binLen n` exceeds the number of bits of `encNat n` by at most one. -/
theorem binLen_le_size (n : ℕ) : Problem.binLen n ≤ n.size + 1 := by
  unfold Problem.binLen
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.log_lt_of_lt_pow (b := 2) hn.ne' (Nat.lt_size_self n)
    omega

/-- `binLen n` is positive. -/
theorem one_le_binLen (n : ℕ) : 1 ≤ Problem.binLen n := by
  unfold Problem.binLen; omega

/-- Pointwise comparison of sums of mapped lists. -/
theorem sum_map_le {α : Type*} {l : List α} {f g : α → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Pointwise comparison of sums of mapped lists, with a constant factor. -/
theorem sum_map_le_mul {α : Type*} {l : List α} {f g : α → ℕ} (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c * g x) : (l.map f).sum ≤ c * (l.map g).sum := by
  rw [← List.sum_map_mul_left]; exact sum_map_le h

/-- The encoded length of an NFA is linear in its size. -/
theorem encNFA_length_le (M : Problem.NFA) : (encNFA M).length ≤ 9 * M.size + 3 := by
  simp only [encNFA_apply, encNFAFields, length_encPair, length_encList, encUnary_apply,
    List.length_replicate, encNat_apply, Nat.size_eq_bits_len, Problem.NFA.size]
  have hi := sum_map_le_mul (l := M.initial) (f := fun a => 2 * a.size + 1) (g := Problem.binLen) 3
    fun x _ => by have := size_le_binLen x; have := one_le_binLen x; omega
  have hf := sum_map_le_mul (l := M.final) (f := fun a => 2 * a.size + 1) (g := Problem.binLen) 3
    fun x _ => by have := size_le_binLen x; have := one_le_binLen x; omega
  have ht := sum_map_le_mul (l := M.trans)
    (f := fun a => 2 * (2 * a.1.size + 1 + (2 * a.2.1.size + 1 + a.2.2.size)) + 1)
    (g := fun t => Problem.binLen t.1 + Problem.binLen t.2.1 + Problem.binLen t.2.2) 9
    fun x _ => by
      have := size_le_binLen x.1; have := one_le_binLen x.1
      have := size_le_binLen x.2.1; have := one_le_binLen x.2.1
      have := size_le_binLen x.2.2; have := one_le_binLen x.2.2
      omega
  omega

/-- The size of an NFA is at most its encoded length. -/
theorem size_le_encNFA_length (M : Problem.NFA) : M.size ≤ (encNFA M).length := by
  simp only [encNFA_apply, encNFAFields, length_encPair, length_encList, encUnary_apply,
    List.length_replicate, encNat_apply, Nat.size_eq_bits_len, Problem.NFA.size]
  have hi := sum_map_le (l := M.initial) (g := fun a => 2 * a.size + 1) (f := Problem.binLen)
    fun x _ => by have := binLen_le_size x; omega
  have hf := sum_map_le (l := M.final) (g := fun a => 2 * a.size + 1) (f := Problem.binLen)
    fun x _ => by have := binLen_le_size x; omega
  have ht := sum_map_le (l := M.trans)
    (g := fun a => 2 * (2 * a.1.size + 1 + (2 * a.2.1.size + 1 + a.2.2.size)) + 1)
    (f := fun t => Problem.binLen t.1 + Problem.binLen t.2.1 + Problem.binLen t.2.2)
    fun x _ => by
      have := binLen_le_size x.1; have := binLen_le_size x.2.1; have := binLen_le_size x.2.2
      omega
  omega

/-- The framed encoded length of an atom is linear in its size. -/
theorem encAtom_length_le (a : Problem.Atom) :
    2 * (encAtom a).length + 1 ≤ 44 * (Problem.binLen a.src + a.lang.size + Problem.binLen a.tgt) := by
  simp only [encAtom_apply, encAtomFields, length_encPair, encNat_apply, Nat.size_eq_bits_len]
  have := encNFA_length_le a.lang
  have := size_le_binLen a.src; have := one_le_binLen a.src
  have := size_le_binLen a.tgt; have := one_le_binLen a.tgt
  omega

/-- The size of an atom is at most its framed encoded length. -/
theorem size_le_encAtom_length (a : Problem.Atom) :
    Problem.binLen a.src + a.lang.size + Problem.binLen a.tgt ≤ 2 * (encAtom a).length + 1 := by
  simp only [encAtom_apply, encAtomFields, length_encPair, encNat_apply, Nat.size_eq_bits_len]
  have := size_le_encNFA_length a.lang
  have := binLen_le_size a.src; have := binLen_le_size a.tgt
  omega

/-- The encoded length of a CRPQ is linear in its size. -/
theorem encCRPQ_length_le (q : Problem.CRPQ) : (encCRPQ q).length ≤ 44 * q.size := by
  simp only [encCRPQ_apply, encCRPQFields, length_encPair, length_encList, encNat_apply,
    Nat.size_eq_bits_len, Problem.CRPQ.size]
  have ho := sum_map_le_mul (l := q.outputs) (f := fun a => 2 * a.size + 1) (g := Problem.binLen) 3
    fun x _ => by have := size_le_binLen x; have := one_le_binLen x; omega
  have ha := sum_map_le_mul (l := q.atoms) (f := fun a => 2 * (encAtom a).length + 1)
    (g := fun at_ => Problem.binLen at_.src + at_.lang.size + Problem.binLen at_.tgt) 44
    fun x _ => encAtom_length_le x
  omega

/-- The size of a CRPQ is at most its encoded length plus one. -/
theorem size_le_encCRPQ_length (q : Problem.CRPQ) : q.size ≤ (encCRPQ q).length + 1 := by
  simp only [encCRPQ_apply, encCRPQFields, length_encPair, length_encList, encNat_apply,
    Nat.size_eq_bits_len, Problem.CRPQ.size]
  have ho := sum_map_le (l := q.outputs) (g := fun a => 2 * a.size + 1) (f := Problem.binLen)
    fun x _ => by have := binLen_le_size x; omega
  have ha := sum_map_le (l := q.atoms) (g := fun a => 2 * (encAtom a).length + 1)
    (f := fun at_ => Problem.binLen at_.src + at_.lang.size + Problem.binLen at_.tgt)
    fun x _ => size_le_encAtom_length x
  omega

/-- The encoded length of an instance is polynomial (linear) in its size. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨90, 1, fun i => ?_⟩
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, encUnary_apply,
    List.length_replicate, encNat_apply, Nat.size_eq_bits_len, Problem.size, pow_one]
  have := encCRPQ_length_le i.query
  have := size_le_binLen i.k
  omega

/-- The size of an instance is polynomial (linear) in its encoded length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, encUnary_apply,
    List.length_replicate, encNat_apply, Nat.size_eq_bits_len, Problem.size, pow_one]
  have := size_le_encCRPQ_length i.query
  have := binLen_le_size i.k
  omega


end Spec

/-- Theorem 6.2 (first sentence) of Figueira, Morvan, Romero, *Minimizing Conjunctive Regular
Path Queries*: the minimization problem for CRPQs is `EXPSPACE`-hard under polynomial-time
many-one reductions, for the encoding `Spec.enc` of its instances. -/
def MainStatement : Prop := Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes i}
