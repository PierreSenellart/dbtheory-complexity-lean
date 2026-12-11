import Problem
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement: combined complexity of linear FC-Datalog model checking is PSPACE-complete

`Spec.enc` encodes an instance `(P, w)` of `Problem` as a bit string, built from the library's
binary natural-number encoding `Turing.MultiTapeTM.encNat` (little-endian binary digits), framed
pairs `Turing.MultiTapeTM.encPair` and framed lists `Turing.MultiTapeTM.encList`. Every number of
the instance is written in binary, and every compound object as the framed tuple of its
components:

* a symbol of a pattern is one tag bit (`false` for a terminal, `true` for a variable) followed by
  the binary code of the terminal or variable;
* an atom is one tag bit (`false` for a pattern equation `x ≐ α`, `true` for a relation atom
  `R(y⃗)`) followed by the framed pair `(x, α)`, resp. `(R, y⃗)`;
* a rule is the framed triple `(headRel, headArgs, body)`;
* a program is the framed quadruple `(univ, relations, ans, rules)`, a declared relation being the
  framed pair `(R, ar(R))`;
* an instance is the framed pair `(program, word)`, the word being the list of its letters.

`Spec.enc_length_le` and `Spec.size_le_enc` show that the length of the encoding and
`Problem.size` are linearly related.

`MainStatement` states Theorem 3.5 (combined complexity) of the paper: model checking of linear
Boolean FC-Datalog programs, with both the program and the word as input, is `PSPACE`-complete
under polynomial-time many-one reductions.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ## The encoding -/

/-- Bits of a pattern symbol: a tag bit (`false` = terminal, `true` = variable) followed by the
binary code of the terminal or variable. -/
def symBits : Sym → List Bool
  | .term a => false :: encNat a
  | .var x => true :: encNat x

/-- Encoding of pattern symbols. -/
def encSym : Sym ↪ List Bool :=
  ⟨symBits, by
    intro s t h
    cases s <;> cases t <;> simp only [symBits, List.cons.injEq, Bool.false_eq_true,
      false_and, reduceCtorEq, true_and, Sym.term.injEq, Sym.var.injEq] at h ⊢ <;>
      exact encNat.injective h⟩

/-- Bits of an atom: a tag bit (`false` = pattern equation, `true` = relation atom) followed by the
framed pair `(x, α)` of a pattern equation `x ≐ α`, resp. `(R, y⃗)` of a relation atom
`R(y⃗)`. -/
def atomBits : Atom → List Bool
  | .eq x α => false :: encPair encNat (encList encSym) (x, α)
  | .rel R ys => true :: encPair encNat (encList encNat) (R, ys)

/-- Encoding of atoms. -/
def encAtom : Atom ↪ List Bool :=
  ⟨atomBits, by
    intro s t h
    cases s <;> cases t <;> simp only [atomBits, List.cons.injEq, Bool.false_eq_true,
      false_and, reduceCtorEq, true_and, Atom.eq.injEq, Atom.rel.injEq] at h ⊢ <;>
      simpa using (encPair _ _).injective h⟩

/-- Encoding of rules: the framed triple `(headRel, headArgs, body)`. -/
def encRule : Rule ↪ List Bool :=
  ⟨fun r => encPair encNat (encPair (encList encNat) (encList encAtom))
      (r.headRel, r.headArgs, r.body), by
    intro r r' h
    have := (encPair _ _).injective h
    cases r; cases r'
    simp_all⟩

/-- Encoding of programs: the framed quadruple `(univ, relations, ans, rules)`, each declared
relation being the framed pair `(R, ar(R))`. -/
def encProgram : Program ↪ List Bool :=
  ⟨fun P => encPair encNat (encPair (encList (encPair encNat encNat))
      (encPair encNat (encList encRule))) (P.univ, P.relations, P.ans, P.rules), by
    intro P P' h
    have := (encPair _ _).injective h
    cases P; cases P'
    simp_all⟩

/-- Encoding of instances: the framed pair `(program, word)`, the word being the list of the
binary codes of its letters. -/
def enc : Instance ↪ List Bool :=
  ⟨fun I => encPair encProgram (encList encNat) (I.program, I.word), by
    intro I I' h
    have := (encPair _ _).injective h
    cases I; cases I'
    simp_all⟩

/-! ## Length bounds -/

theorem encSym_apply (s : Sym) : encSym s = symBits s := rfl

theorem encAtom_apply (a : Atom) : encAtom a = atomBits a := rfl

theorem encRule_apply (r : Rule) : encRule r =
    encPair encNat (encPair (encList encNat) (encList encAtom)) (r.headRel, r.headArgs, r.body) :=
  rfl

theorem encProgram_apply (P : Program) : encProgram P =
    encPair encNat (encPair (encList (encPair encNat encNat))
      (encPair encNat (encList encRule))) (P.univ, P.relations, P.ans, P.rules) := rfl

theorem enc_apply (I : Instance) : enc I = encPair encProgram (encList encNat) (I.program, I.word) :=
  rfl

theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ numSize n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, numSize]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem numSize_le_length_encNat (n : ℕ) : numSize n ≤ (encNat n).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, numSize]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.log_lt_of_lt_pow (b := 2) hn.ne' (Nat.lt_size_self n)
    omega

theorem one_le_numSize (n : ℕ) : 1 ≤ numSize n := by
  simp [numSize]

/-- Upper bound on the length of an encoded list. -/
theorem length_encList_le {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (K : ℕ) (l : List α)
    (h : ∀ a ∈ l, (e a).length + 1 ≤ K * s a) :
    (encList e l).length ≤ 2 * K * (l.map s).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    nlinarith

/-- Lower bound on the length of an encoded list. -/
theorem sum_le_length_encList {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (l : List α)
    (h : ∀ a ∈ l, s a ≤ 2 * (e a).length + 1) :
    (l.map s).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    omega

theorem length_encSym (s : Sym) :
    (encSym s).length = 1 + (match s with | .term a => encNat a | .var x => encNat x).length := by
  cases s <;> simp [encSym_apply, symBits, Nat.add_comm]

theorem length_encSym_le (s : Sym) : (encSym s).length + 1 ≤ 2 * s.size := by
  cases s with
  | term a =>
    have := length_encNat_le a; have := one_le_numSize a
    simp only [length_encSym, Sym.size]; omega
  | var x =>
    have := length_encNat_le x; have := one_le_numSize x
    simp only [length_encSym, Sym.size]; omega

theorem size_le_length_encSym (s : Sym) : s.size ≤ (encSym s).length + 1 := by
  cases s with
  | term a =>
    have := numSize_le_length_encNat a
    simp only [length_encSym, Sym.size]; omega
  | var x =>
    have := numSize_le_length_encNat x
    simp only [length_encSym, Sym.size]; omega

theorem length_encNat_add_one_le (n : ℕ) : (encNat n).length + 1 ≤ 2 * numSize n := by
  have := length_encNat_le n; have := one_le_numSize n; omega

theorem length_encAtom_le (a : Atom) : (encAtom a).length + 1 ≤ 4 * a.size := by
  cases a with
  | eq x α =>
    have h1 := length_encNat_le x
    have h2 := length_encList_le encSym Sym.size 2 α fun s _ => length_encSym_le s
    simp only [encAtom_apply, atomBits, List.length_cons,
      length_encPair, Atom.size]
    omega
  | rel R ys =>
    have h1 := length_encNat_le R
    have h2 := length_encList_le encNat numSize 2 ys fun n _ => length_encNat_add_one_le n
    simp only [encAtom_apply, atomBits, List.length_cons,
      length_encPair, Atom.size]
    omega

theorem size_le_length_encAtom (a : Atom) : a.size ≤ (encAtom a).length := by
  cases a with
  | eq x α =>
    have h1 := numSize_le_length_encNat x
    have h2 := sum_le_length_encList encSym Sym.size α fun s _ => by
      have := size_le_length_encSym s; omega
    simp only [encAtom_apply, atomBits, List.length_cons,
      length_encPair, Atom.size]
    omega
  | rel R ys =>
    have h1 := numSize_le_length_encNat R
    have h2 := sum_le_length_encList encNat numSize ys fun n _ => by
      have := numSize_le_length_encNat n; omega
    simp only [encAtom_apply, atomBits, List.length_cons,
      length_encPair, Atom.size]
    omega

theorem length_encRule_le (r : Rule) : (encRule r).length + 1 ≤ 8 * r.size := by
  have h1 := length_encNat_le r.headRel
  have h2 := length_encList_le encNat numSize 2 r.headArgs fun n _ => length_encNat_add_one_le n
  have h3 := length_encList_le encAtom Atom.size 4 r.body fun a _ => length_encAtom_le a
  simp only [encRule_apply, length_encPair, Rule.size]
  omega

theorem size_le_length_encRule (r : Rule) : r.size ≤ (encRule r).length := by
  have h1 := numSize_le_length_encNat r.headRel
  have h2 := sum_le_length_encList encNat numSize r.headArgs fun n _ => by
    have := numSize_le_length_encNat n; omega
  have h3 := sum_le_length_encList encAtom Atom.size r.body fun a _ => by
    have := size_le_length_encAtom a; omega
  simp only [encRule_apply, length_encPair, Rule.size]
  omega

theorem length_encProgram_le (P : Program) : (encProgram P).length + 1 ≤ 16 * P.size := by
  have h1 := length_encNat_le P.univ
  have h1' := one_le_numSize P.univ
  have h2 := length_encNat_le P.ans
  have h2' := one_le_numSize P.ans
  have h3 := length_encList_le (encPair encNat encNat) (fun p => numSize p.1 + numSize p.2) 4
    P.relations fun p _ => by
      have := length_encNat_le p.1; have := one_le_numSize p.1
      have := length_encNat_le p.2; have := one_le_numSize p.2
      rw [length_encPair]; omega
  have h4 := length_encList_le encRule Rule.size 8 P.rules fun r _ => length_encRule_le r
  simp only [encProgram_apply, length_encPair, Program.size]
  omega

theorem size_le_length_encProgram (P : Program) : P.size ≤ (encProgram P).length := by
  have h1 := numSize_le_length_encNat P.univ
  have h2 := numSize_le_length_encNat P.ans
  have h3 := sum_le_length_encList (encPair encNat encNat) (fun p => numSize p.1 + numSize p.2)
    P.relations fun p _ => by
      have := numSize_le_length_encNat p.1
      have := numSize_le_length_encNat p.2
      rw [length_encPair]; omega
  have h4 := sum_le_length_encList encRule Rule.size P.rules fun r _ => by
    have := size_le_length_encRule r; omega
  simp only [encProgram_apply, length_encPair, Program.size]
  omega

/-- The encoding is at most linearly longer than `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨32, 1, fun i => ?_⟩
  have h1 := length_encProgram_le i.program
  have h2 := length_encList_le encNat numSize 2 i.word fun n _ => length_encNat_add_one_le n
  simp only [enc_apply, length_encPair, Problem.size, pow_one]
  omega

/-- `Problem.size` is at most the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have h1 := size_le_length_encProgram i.program
  have h2 := sum_le_length_encList encNat numSize i.word fun n _ => by
    have := numSize_le_length_encNat n; omega
  simp only [enc_apply, length_encPair, Problem.size, pow_one]
  omega

end Spec

/-- **Theorem 3.5 (combined complexity).** Model checking for linear FC-Datalog — given a
Boolean FC-Datalog program `P` and a word `w`, both part of the input, decide whether `P` is a
well-formed Boolean linear program and `w ∈ L(P)` — is `PSPACE`-complete under polynomial-time
many-one reductions, with instances encoded by `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.PSPACEComplete Spec.enc {i | Problem.IsYes i}
