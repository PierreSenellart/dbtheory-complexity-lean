import Problem
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# ⪯^edit-dist-repair-existence is coNExpTime-complete

The instances of `Problem` (annotated CQs `(q, E)`) are encoded as bit strings with the
library's standard combinators: natural numbers in binary (`encNat`, little-endian `Nat.bits`),
lists as the concatenation of their framed elements (`encList`), and records as right-nested
framed tuples of their fields (`encPair`). See `Spec.NOTES.md`.

`MainStatement` says that the set of yes-instances is complete, under polynomial-time
many-one reductions, for the class of problems whose complement is in `NEXP`, i.e. for
coNExpTime (ten Cate, Kolaitis, Lutz, "Query Repairs", Theorem 5.15(2), first sentence).
-/

namespace Spec

open Turing.MultiTapeTM

/-- An atom `R(a₁, …, aₙ)` is encoded as the pair `(R, [a₁, …, aₙ])`: the framed binary word of
`R`, followed by the list of the binary words of the arguments, each framed. -/
def encAtom : Problem.Atom ↪ List Bool :=
  ⟨fun a => encPair encNat (encList encNat) (a.rel, a.args), fun a b h => by
    have := (encPair encNat (encList encNat)).injective h
    cases a; cases b; simp_all⟩

/-- A CQ is encoded as the pair (answer variables, body): the framed list of the binary words
of the answer variables, followed by the list of the encoded atoms of the body. -/
def encCQ : Problem.CQ ↪ List Bool :=
  ⟨fun q => encPair (encList encNat) (encList encAtom) (q.head, q.body), fun a b h => by
    have := (encPair (encList encNat) (encList encAtom)).injective h
    cases a; cases b; simp_all⟩

/-- A data example `(I, a)` is encoded as the pair (facts, tuple): the framed list of the
encoded facts, followed by the list of the binary words of the values of the tuple. -/
def encDataExample : Problem.DataExample ↪ List Bool :=
  ⟨fun e => encPair (encList encAtom) (encList encNat) (e.facts, e.tuple), fun a b h => by
    have := (encPair (encList encAtom) (encList encNat)).injective h
    cases a; cases b; simp_all⟩

/-- An annotated CQ `(q, E⁺, E⁻)` is encoded as the right-nested triple: the framed encoding
of `q`, then the framed list of the encoded positive examples, then the list of the encoded
negative examples. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encPair encCQ (encPair (encList encDataExample) (encList encDataExample))
      (i.query, (i.pos, i.neg)), fun a b h => by
    have := (encPair encCQ (encPair (encList encDataExample) (encList encDataExample))).injective h
    cases a; cases b; simp_all⟩

/-! ### Length bounds -/

theorem size_le_bits (n : ℕ) : n.size ≤ Problem.bits n := by
  unfold Problem.bits
  rw [Nat.size_le]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem bits_le_size (n : ℕ) : Problem.bits n ≤ n.size + 1 := by
  unfold Problem.bits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.log_lt_of_lt_pow (b := 2) hn.ne' (Nat.lt_size_self n)
    omega

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem one_le_bits (n : ℕ) : 1 ≤ Problem.bits n := by
  unfold Problem.bits; omega

theorem length_encList_le {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (K : ℕ) (l : List α)
    (h : ∀ x ∈ l, (e x).length ≤ K * s x) (h1 : ∀ x ∈ l, 1 ≤ s x) :
    (encList e l).length ≤ (2 * K + 1) * (l.map s).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ha1 := h1 a (by simp)
    have := ih (fun x hx => h x (by simp [hx])) (fun x hx => h1 x (by simp [hx]))
    nlinarith

theorem sum_le_length_encList {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (l : List α)
    (h : ∀ x ∈ l, s x ≤ (e x).length + 1) :
    (l.map s).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

theorem nats_bounds (l : List ℕ) :
    (l.map Problem.bits).sum ≤ (encList encNat l).length ∧
      (encList encNat l).length ≤ 3 * (l.map Problem.bits).sum := by
  refine ⟨sum_le_length_encList _ _ _ fun x _ => ?_, length_encList_le _ _ 1 _
    (fun x _ => ?_) (fun x _ => one_le_bits x)⟩
  · rw [length_encNat]; exact bits_le_size x
  · rw [length_encNat]; have := size_le_bits x; omega

theorem one_le_atom_size (a : Problem.Atom) : 1 ≤ a.size := by
  unfold Problem.Atom.size; have := one_le_bits a.rel; omega

theorem atom_bounds (a : Problem.Atom) :
    a.size ≤ (encAtom a).length ∧ (encAtom a).length ≤ 3 * a.size := by
  have h1 := size_le_bits a.rel
  have h2 := bits_le_size a.rel
  have h3 := nats_bounds a.args
  have h4 := one_le_bits a.rel
  have : (encAtom a).length = 2 * a.rel.size + 1 + (encList encNat a.args).length := by
    simp [encAtom, length_frame, Nat.size_eq_bits_len]
  unfold Problem.Atom.size
  omega

theorem atoms_bounds (l : List Problem.Atom) :
    (l.map Problem.Atom.size).sum ≤ (encList encAtom l).length ∧
      (encList encAtom l).length ≤ 7 * (l.map Problem.Atom.size).sum := by
  refine ⟨sum_le_length_encList _ _ _ fun x _ => ?_, length_encList_le _ _ 3 _
    (fun x _ => (atom_bounds x).2) (fun x _ => one_le_atom_size x)⟩
  have := (atom_bounds x).1; omega

theorem cq_bounds (q : Problem.CQ) :
    q.size ≤ (encCQ q).length ∧ (encCQ q).length ≤ 7 * q.size := by
  have h1 := nats_bounds q.head
  have h2 := atoms_bounds q.body
  have : (encCQ q).length =
      2 * (encList encNat q.head).length + 1 + (encList encAtom q.body).length := by
    simp [encCQ, length_frame]
  unfold Problem.CQ.size
  omega

theorem dataExample_bounds (e : Problem.DataExample) :
    e.size ≤ (encDataExample e).length ∧ (encDataExample e).length ≤ 14 * e.size := by
  have h1 := atoms_bounds e.facts
  have h2 := nats_bounds e.tuple
  have : (encDataExample e).length =
      2 * (encList encAtom e.facts).length + 1 + (encList encNat e.tuple).length := by
    simp [encDataExample, length_frame]
  unfold Problem.DataExample.size
  omega

theorem dataExamples_bounds (l : List Problem.DataExample) :
    (l.map Problem.DataExample.size).sum ≤ (encList encDataExample l).length ∧
      (encList encDataExample l).length ≤ 29 * (l.map Problem.DataExample.size).sum := by
  refine ⟨sum_le_length_encList _ _ _ fun x _ => ?_, length_encList_le _ _ 14 _
    (fun x _ => (dataExample_bounds x).2) (fun x _ => ?_)⟩
  · have := (dataExample_bounds x).1; omega
  · unfold Problem.DataExample.size; omega

theorem instance_bounds (i : Problem.Instance) :
    Problem.size i ≤ (enc i).length ∧ (enc i).length ≤ 58 * Problem.size i := by
  have h1 := cq_bounds i.query
  have h2 := dataExamples_bounds i.pos
  have h3 := dataExamples_bounds i.neg
  have : (enc i).length = 2 * (encCQ i.query).length + 1 +
      (2 * (encList encDataExample i.pos).length + 1 + (encList encDataExample i.neg).length) := by
    simp [enc, length_frame]
  unfold Problem.size
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨58, 1, fun i => by have := (instance_bounds i).2; simp only [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := (instance_bounds i).1; simp only [pow_one]; omega⟩

end Spec

/-- Theorem 5.15(2), first sentence: ⪯^edit-dist-repair-existence is coNExpTime-complete, i.e.
its yes-instances form a problem whose complement is in `NEXP`, and every problem whose
complement is in `NEXP`, under any encoding of its instances, reduces to it in polynomial time. -/
def MainStatement : Prop := Cslib.Complexity.PolyTimeComplete (fun enc => {A | Aᶜ ∈ Cslib.Complexity.NEXP enc}) Spec.enc {i | Problem.IsYes i}
