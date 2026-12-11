import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Statement of Lemma 9: satisfiability of CCQ= is coNP-complete

Gottlob, Manna, Pieris, Ricioppo, ICDT 2026, Lemma 9: "Deciding whether a query from CCQ= is
satisfiable is coNP-complete."

Instances (`Problem.Instance`) are encoded as bit strings with the library's standard
encodings: natural numbers in binary (`encNat`, little-endian `Nat.bits`), a term as a tag bit
(`false` for a constant, `true` for a variable) followed by its name (`encSum`), pairs as the
framed first component followed by the second (`encPair`), and lists as the concatenation of
their framed elements (`encList`). An atom is the pair (relation name, list of argument terms);
an instance is the nested tuple of its six fields, in declaration order.

`MainStatement` says that the set of yes-instances is coNP-complete under polynomial-time
many-one reductions, with respect to this encoding.
-/

namespace Spec

open Turing.MultiTapeTM

/-- A term as an element of `ℕ ⊕ ℕ`: constants on the left, variables on the right. -/
def termToSum : Problem.Term → ℕ ⊕ ℕ
  | .const c => .inl c
  | .var v => .inr v

theorem termToSum_injective : Function.Injective termToSum := by
  intro s t h
  cases s <;> cases t <;> simp_all [termToSum]

/-- Encoding of a term: tag bit (`false` = constant, `true` = variable), then the binary name. -/
def encTerm : Problem.Term ↪ List Bool :=
  ⟨fun t => encSum encNat encNat (termToSum t),
    fun _ _ h => termToSum_injective ((encSum encNat encNat).injective h)⟩

/-- Encoding of a pair of terms (an equality or inequality). -/
def encTermPair : Problem.Term × Problem.Term ↪ List Bool := encPair encTerm encTerm

/-- An atom as the pair (relation name, argument list). -/
def atomToPair (a : Problem.Atom) : ℕ × List Problem.Term := (a.pred, a.args)

theorem atomToPair_injective : Function.Injective atomToPair := by
  rintro ⟨p, l⟩ ⟨p', l'⟩ h
  simp_all [atomToPair]

/-- Encoding of an atom: the framed binary relation name, then the encoded list of arguments. -/
def encAtom : Problem.Atom ↪ List Bool :=
  ⟨fun a => encPair encNat (encList encTerm) (atomToPair a),
    fun _ _ h => atomToPair_injective ((encPair encNat (encList encTerm)).injective h)⟩

/-- The tuple of the six fields of an instance. -/
abbrev Fields :=
  List (ℕ × ℕ) × List ℕ × List Problem.Atom × List (Problem.Term × Problem.Term) ×
    List (Problem.Term × Problem.Term) × List (List Problem.Atom)

/-- An instance as the tuple of its fields, in declaration order. -/
def toFields (q : Problem.Instance) : Fields :=
  (q.schema, q.answer, q.posAtoms, q.eqs, q.neqs, q.negConj)

theorem toFields_injective : Function.Injective toFields := by
  rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ h
  simp_all [toFields]

/-- Encoding of the tuple of fields. -/
def encFields : Fields ↪ List Bool :=
  encPair (encList (encPair encNat encNat))
    (encPair (encList encNat)
      (encPair (encList encAtom)
        (encPair (encList encTermPair)
          (encPair (encList encTermPair) (encList (encList encAtom))))))

/-- Encoding of an instance: the encoding of the tuple of its fields. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun q => encFields (toFields q), fun _ _ h => toFields_injective (encFields.injective h)⟩

/-! ### Length bounds -/

theorem length_encList' {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_le_mul {α : Type} (l : List α) (f g : α → ℕ) (K : ℕ)
    (h : ∀ a ∈ l, f a ≤ K * g a) : (l.map f).sum ≤ K * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

theorem encList_upper {α : Type} (e : α ↪ List Bool) (S : α → ℕ) (U : ℕ) (l : List α)
    (h : ∀ a ∈ l, 2 * (e a).length + 1 ≤ U * S a) :
    (encList e l).length ≤ U * (l.map S).sum := by
  rw [length_encList']; exact sum_le_mul _ _ _ _ h

theorem encList_lower {α : Type} (e : α ↪ List Bool) (S : α → ℕ) (V : ℕ) (l : List α)
    (h : ∀ a ∈ l, S a ≤ V * (2 * (e a).length + 1)) :
    (l.map S).sum ≤ V * (encList e l).length := by
  rw [length_encList']; exact sum_le_mul _ _ _ _ h

theorem bits_length (n : ℕ) : n.bits.length = Nat.size n := Nat.size_eq_bits_len n

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := bits_length n

theorem size_le_numSize (n : ℕ) : Nat.size n ≤ Problem.numSize n := by
  unfold Problem.numSize
  rw [Nat.size_le]
  exact Nat.lt_log2_self

theorem numSize_le_size (n : ℕ) : Problem.numSize n ≤ Nat.size n + 1 := by
  unfold Problem.numSize
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hn)
    have h2 := Nat.lt_size_self n
    have : Nat.log2 n < Nat.size n := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by omega)
    omega

theorem one_le_numSize (n : ℕ) : 1 ≤ Problem.numSize n := by
  unfold Problem.numSize; omega

theorem length_encTerm (t : Problem.Term) :
    (encTerm t).length = 1 + Nat.size (match t with | .const c => c | .var v => v) := by
  cases t <;> simp [encTerm, termToSum, bits_length] <;> omega

theorem term_upper (t : Problem.Term) :
    2 * (encTerm t).length + 1 ≤ 3 * Problem.termSize t := by
  cases t with
  | const c =>
    have := size_le_numSize c; have := one_le_numSize c
    simp only [length_encTerm, Problem.termSize]; omega
  | var v =>
    have := size_le_numSize v; have := one_le_numSize v
    simp only [length_encTerm, Problem.termSize]; omega

theorem term_lower (t : Problem.Term) :
    Problem.termSize t ≤ 1 * (2 * (encTerm t).length + 1) := by
  cases t with
  | const c =>
    have := numSize_le_size c
    simp only [length_encTerm, Problem.termSize]; omega
  | var v =>
    have := numSize_le_size v
    simp only [length_encTerm, Problem.termSize]; omega

theorem length_encAtom (a : Problem.Atom) :
    (encAtom a).length = 2 * Nat.size a.pred + 1 + (encList encTerm a.args).length := by
  simp [encAtom, atomToPair, bits_length]

theorem atom_upper (a : Problem.Atom) :
    2 * (encAtom a).length + 1 ≤ 6 * Problem.atomSize a := by
  have h1 := encList_upper encTerm Problem.termSize 3 a.args (fun t _ => term_upper t)
  have h2 := size_le_numSize a.pred
  rw [length_encAtom]; unfold Problem.atomSize; omega

theorem atom_lower (a : Problem.Atom) :
    Problem.atomSize a ≤ 1 * (2 * (encAtom a).length + 1) := by
  have h1 := encList_lower encTerm Problem.termSize 1 a.args (fun t _ => term_lower t)
  have h2 := numSize_le_size a.pred
  rw [length_encAtom]; unfold Problem.atomSize; omega

theorem length_encTermPair (e : Problem.Term × Problem.Term) :
    (encTermPair e).length = 2 * (encTerm e.1).length + 1 + (encTerm e.2).length := by
  simp [encTermPair]

theorem pair_upper (e : Problem.Term × Problem.Term) :
    2 * (encTermPair e).length + 1 ≤ 6 * Problem.pairSize e := by
  have := term_upper e.1; have := term_upper e.2
  rw [length_encTermPair]; unfold Problem.pairSize; omega

theorem pair_lower (e : Problem.Term × Problem.Term) :
    Problem.pairSize e ≤ 1 * (2 * (encTermPair e).length + 1) := by
  have := term_lower e.1; have := term_lower e.2
  rw [length_encTermPair]; unfold Problem.pairSize; omega

theorem schema_upper (p : ℕ × ℕ) :
    2 * (encPair encNat encNat p).length + 1 ≤ 4 * (1 + Problem.numSize p.1 + Problem.numSize p.2) := by
  have := size_le_numSize p.1; have := size_le_numSize p.2
  simp only [length_encPair, length_encNat]; omega

theorem schema_lower (p : ℕ × ℕ) :
    1 + Problem.numSize p.1 + Problem.numSize p.2 ≤ 1 * (2 * (encPair encNat encNat p).length + 1) := by
  have := numSize_le_size p.1; have := numSize_le_size p.2
  simp only [length_encPair, length_encNat]; omega

theorem nat_upper (v : ℕ) : 2 * (encNat v).length + 1 ≤ 2 * (1 + Problem.numSize v) := by
  have := size_le_numSize v
  simp only [length_encNat]; omega

theorem nat_lower (v : ℕ) : 1 + Problem.numSize v ≤ 2 * (2 * (encNat v).length + 1) := by
  have := numSize_le_size v
  simp only [length_encNat]; omega

theorem conj_upper (B : List Problem.Atom) :
    2 * (encList encAtom B).length + 1 ≤ 12 * (1 + (B.map Problem.atomSize).sum) := by
  have := encList_upper encAtom Problem.atomSize 6 B (fun a _ => atom_upper a)
  omega

theorem conj_lower (B : List Problem.Atom) :
    1 + (B.map Problem.atomSize).sum ≤ 1 * (2 * (encList encAtom B).length + 1) := by
  have := encList_lower encAtom Problem.atomSize 1 B (fun a _ => atom_lower a)
  omega

theorem length_enc (q : Problem.Instance) :
    (enc q).length =
      2 * (encList (encPair encNat encNat) q.schema).length + 1 +
      (2 * (encList encNat q.answer).length + 1 +
      (2 * (encList encAtom q.posAtoms).length + 1 +
      (2 * (encList encTermPair q.eqs).length + 1 +
      (2 * (encList encTermPair q.neqs).length + 1 +
      (encList (encList encAtom) q.negConj).length)))) := by
  simp only [enc, encFields, toFields, Function.Embedding.coeFn_mk, length_encPair]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨25, 1, fun q => ?_⟩
  have h1 := encList_upper _ _ 4 q.schema (fun p _ => schema_upper p)
  have h2 := encList_upper _ _ 2 q.answer (fun v _ => nat_upper v)
  have h3 := encList_upper _ _ 6 q.posAtoms (fun a _ => atom_upper a)
  have h4 := encList_upper _ _ 6 q.eqs (fun e _ => pair_upper e)
  have h5 := encList_upper _ _ 6 q.neqs (fun e _ => pair_upper e)
  have h6 := encList_upper _ _ 12 q.negConj (fun B _ => conj_upper B)
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun q => ?_⟩
  have h1 := encList_lower _ _ 1 q.schema (fun p _ => schema_lower p)
  have h2 := encList_lower _ _ 2 q.answer (fun v _ => nat_lower v)
  have h3 := encList_lower _ _ 1 q.posAtoms (fun a _ => atom_lower a)
  have h4 := encList_lower _ _ 1 q.eqs (fun e _ => pair_lower e)
  have h5 := encList_lower _ _ 1 q.neqs (fun e _ => pair_lower e)
  have h6 := encList_lower _ _ 1 q.negConj (fun B _ => conj_lower B)
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

end Spec

/-- Lemma 9 (Gottlob, Manna, Pieris, Ricioppo, ICDT 2026): deciding whether a query from CCQ=
is satisfiable is coNP-complete, for instances encoded by `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.coNPComplete Spec.enc {i | Problem.IsYes i}
