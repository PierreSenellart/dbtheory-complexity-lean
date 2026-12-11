import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# ⪯^edit-dist-repair-existence for a bounded number of examples, on finite structures

Statement of Theorem 5.15(2), second sentence, of ten Cate, Kolaitis and Lutz, "Query
Repairs" (ICDT 2025): for inputs with a bounded number of examples,
⪯^edit-dist-repair-existence is coNP-complete. The bound `b : Problem.Param` is the fixed
part of the input.

An instance is encoded as a word structure: its universe is the set of positions of a word
over the alphabet `Sym`, `lt` is the order of positions, and `letter c` marks the positions
carrying the letter `c`. The word `serialize x` of an instance `x` lists its tokens (`Tok`):
the query marker, the answer variables and the body atoms of the query, then the positive and
the negative examples, each opened by its marker and followed by its tuple and its facts. A
number is written in binary, least significant digit first, followed by a terminator
(`endNum` for an entry of a list, `endRel` for the relation symbol of an atom). The finite
sets (the facts of an example, the positive and the negative examples) are listed in
increasing order for fixed linear orders. The word has exactly `Problem.size x` letters
(`length_serialize`).

Every word describes an instance (`parse`), and `parse (serialize x) = x`. The problem
`problem b` holds on the structures isomorphic to the word structure of a word that describes
a yes-instance of `Problem.IsYes b`. Well-formedness (`wfSentence`) is the first-order
sentence stating that `lt` is a strict linear order and that every element carries exactly
one letter, i.e. that the structure is a word structure. The decoder reads the word off a
presented word structure by ranking its elements along `lt`.

## Main declarations

* `Spec.L`, `Spec.problem`, `Spec.wfSentence`, `Spec.wellFormed`;
* `Spec.encoding`, with `Spec.encoding_size` and `Spec.faithful`;
* `Spec.decoding`;
* `MainStatement`, the statement of the result (not proved here).
-/

namespace Spec

open Problem

/-! ## Letters and tokens -/

/-- The letters of the words encoding instances: the binary digits `zero` and `one`, the
terminators `endNum` (of a number in a list) and `endRel` (of a relation symbol), and the
markers `query`, `pos` and `neg` opening the query and a positive or negative example. -/
inductive Sym
  | zero | one | endNum | endRel | query | pos | neg
  deriving DecidableEq, Repr

/-- All letters, as a list. -/
def Sym.all : List Sym := [.zero, .one, .endNum, .endRel, .query, .pos, .neg]

theorem Sym.mem_all (c : Sym) : c ∈ Sym.all := by cases c <;> simp [Sym.all]

instance : Fintype Sym := ⟨⟨Sym.all, by decide⟩, Sym.mem_all⟩

/-- The tokens of an instance: a number of a list (`num`), a relation symbol opening an atom
(`rel`), and the markers of the query and of the examples. -/
inductive Tok
  | num (n : ℕ)
  | rel (r : ℕ)
  | query | pos | neg
  deriving DecidableEq, Repr

/-- The binary digits of a number, least significant first; `0` is written `[false]`. -/
def bitsOf (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

/-- The letter of a binary digit. -/
def bitSym (b : Bool) : Sym := if b then .one else .zero

/-- The letters of a token: a number is its binary digits followed by its terminator. -/
def Tok.syms : Tok → List Sym
  | .num n => (bitsOf n).map bitSym ++ [.endNum]
  | .rel r => (bitsOf r).map bitSym ++ [.endRel]
  | .query => [.query]
  | .pos => [.pos]
  | .neg => [.neg]

/-! ## Serialization -/

/-- Atoms are ordered lexicographically by their relation symbol followed by their
arguments; this order lists the facts of an example. -/
instance : LinearOrder Atom :=
  LinearOrder.lift' (fun α => α.rel :: α.args) (by
    intro a b h
    cases a
    cases b
    simp_all)

/-- The key ordering data examples: the tuple, then the sorted facts. -/
def DataExample.key (e : DataExample) : List (List ℕ) :=
  e.tuple :: (e.facts.sort (· ≤ ·)).map fun α => α.rel :: α.args

theorem DataExample.key_injective : Function.Injective DataExample.key := by
  intro e e' h
  obtain ⟨F, t⟩ := e
  obtain ⟨F', t'⟩ := e'
  simp only [DataExample.key, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hinj : Function.Injective fun α : Atom => α.rel :: α.args := by
    intro a b hab
    cases a
    cases b
    simp_all
  have hs := (List.map_injective_iff.mpr hinj) h
  have hF : F = F' := by
    rw [← Finset.sort_toFinset F (· ≤ ·), ← Finset.sort_toFinset F' (· ≤ ·)]
    exact congrArg List.toFinset hs
  subst hF
  rfl

/-- Data examples are ordered by their key; this order lists the examples of an instance. -/
instance : LinearOrder DataExample := LinearOrder.lift' DataExample.key DataExample.key_injective

/-- The tokens of an atom: its relation symbol, then its arguments. -/
def atomToks (α : Atom) : List Tok := .rel α.rel :: α.args.map .num

/-- The tokens of a data example, after the marker `m`: its tuple, then its facts in
increasing order. -/
def exampleToks (m : Tok) (e : DataExample) : List Tok :=
  m :: (e.tuple.map .num ++ (e.facts.sort (· ≤ ·)).flatMap atomToks)

/-- The tokens of an instance: the query marker, the answer variables and the body atoms of
the query, then the positive and the negative examples, each in increasing order. -/
def instanceToks (x : Problem.Instance) : List Tok :=
  .query :: (x.query.head.map .num ++ (x.query.body.flatMap atomToks ++
    ((x.pos.sort (· ≤ ·)).flatMap (exampleToks .pos) ++
      (x.neg.sort (· ≤ ·)).flatMap (exampleToks .neg))))

/-- The word encoding an instance: the letters of its tokens. -/
def serialize (x : Problem.Instance) : List Sym := (instanceToks x).flatMap Tok.syms

/-! ## Parsing -/

/-- Read a binary digit into the number of the first token (the digit just to its right
having been read already). -/
def pushBit (b : Bool) : List Tok → List Tok
  | .num m :: ts => .num (2 * m + b.toNat) :: ts
  | .rel m :: ts => .rel (2 * m + b.toNat) :: ts
  | ts => ts

/-- One step of the tokenizer, reading a word from right to left. -/
def symStep : Sym → List Tok → List Tok
  | .zero, ts => pushBit false ts
  | .one, ts => pushBit true ts
  | .endNum, ts => .num 0 :: ts
  | .endRel, ts => .rel 0 :: ts
  | .query, ts => .query :: ts
  | .pos, ts => .pos :: ts
  | .neg, ts => .neg :: ts

/-- The tokens of a word. Every word has tokens: a terminator `endNum` or `endRel` makes a
number of the digits just before it, and digits that do not precede a terminator (through
other digits only) are ignored. -/
def tokenize (w : List Sym) : List Tok := w.foldr symStep []

/-- The state of the parser, which reads the tokens from right to left: the numbers and the
atoms read since the last marker, the examples read so far, and the query. -/
structure ParseState where
  /-- The numbers read since the last relation symbol or marker. -/
  nums : List ℕ
  /-- The atoms read since the last marker. -/
  atoms : List Atom
  /-- The positive examples read so far. -/
  pos : List DataExample
  /-- The negative examples read so far. -/
  neg : List DataExample
  /-- The query (that of the leftmost query marker read so far). -/
  query : CQ

/-- One step of the parser: a number is collected; a relation symbol makes an atom of the
numbers collected; a marker makes an example or the query of the numbers and atoms
collected. -/
def tokStep : Tok → ParseState → ParseState
  | .num n, s => { s with nums := n :: s.nums }
  | .rel r, s => { s with nums := [], atoms := ⟨r, s.nums⟩ :: s.atoms }
  | .pos, s => { s with nums := [], atoms := [], pos := ⟨s.atoms.toFinset, s.nums⟩ :: s.pos }
  | .neg, s => { s with nums := [], atoms := [], neg := ⟨s.atoms.toFinset, s.nums⟩ :: s.neg }
  | .query, s => { s with nums := [], atoms := [], query := ⟨s.nums, s.atoms⟩ }

/-- The initial state of the parser: nothing read, and the query with no answer variable and
no atom. -/
def ParseState.init : ParseState := ⟨[], [], [], [], ⟨[], []⟩⟩

/-- The instance described by a list of tokens. -/
def parseToks (ts : List Tok) : Problem.Instance :=
  let s := ts.foldr tokStep ParseState.init
  ⟨s.query, s.pos.toFinset, s.neg.toFinset⟩

/-- The instance described by a word. Every word describes an instance. -/
def parse (w : List Sym) : Problem.Instance := parseToks (tokenize w)

/-! ## Parsing inverts serialization -/

theorem foldr_bits_num (bs : List Bool) (m : ℕ) (ts : List Tok) :
    (bs.map bitSym).foldr symStep (.num m :: ts) =
      .num (bs.foldr (fun b a => 2 * a + b.toNat) m) :: ts := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    cases b <;> rfl

theorem foldr_bits_rel (bs : List Bool) (m : ℕ) (ts : List Tok) :
    (bs.map bitSym).foldr symStep (.rel m :: ts) =
      .rel (bs.foldr (fun b a => 2 * a + b.toNat) m) :: ts := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    cases b <;> rfl

theorem bits_val (n : ℕ) : n.bits.foldr (fun b a => 2 * a + b.toNat) 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.foldr_cons, ih, Nat.bit_val]

theorem bitsOf_val (n : ℕ) : (bitsOf n).foldr (fun b a => 2 * a + b.toNat) 0 = n := by
  unfold bitsOf
  split_ifs with h
  · simp [h]
  · exact bits_val n

theorem tokenize_syms (t : Tok) (ts : List Tok) : t.syms.foldr symStep ts = t :: ts := by
  cases t with
  | num n =>
    simp only [Tok.syms, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [show symStep .endNum ts = .num 0 :: ts from rfl, foldr_bits_num, bitsOf_val]
  | rel r =>
    simp only [Tok.syms, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [show symStep .endRel ts = .rel 0 :: ts from rfl, foldr_bits_rel, bitsOf_val]
  | query => rfl
  | pos => rfl
  | neg => rfl

theorem tokenize_flatMap (ts : List Tok) : tokenize (ts.flatMap Tok.syms) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, tokenize, List.foldr_append]
    rw [tokenize] at ih
    rw [ih, tokenize_syms]

theorem foldr_nums (ns : List ℕ) (v : List ℕ) (a : List Atom) (p n : List DataExample)
    (qq : CQ) : (ns.map Tok.num).foldr tokStep ⟨v, a, p, n, qq⟩ = ⟨ns ++ v, a, p, n, qq⟩ := by
  induction ns with
  | nil => rfl
  | cons m ns ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    rfl

theorem foldr_atoms (as : List Atom) (a : List Atom) (p n : List DataExample) (qq : CQ) :
    (as.flatMap atomToks).foldr tokStep ⟨[], a, p, n, qq⟩ = ⟨[], as ++ a, p, n, qq⟩ := by
  induction as with
  | nil => rfl
  | cons α as ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, atomToks, List.foldr_cons, foldr_nums]
    simp [tokStep]

theorem foldr_example_pos (e : DataExample) (p n : List DataExample) (qq : CQ) :
    (exampleToks .pos e).foldr tokStep ⟨[], [], p, n, qq⟩ = ⟨[], [], e :: p, n, qq⟩ := by
  rw [exampleToks, List.foldr_cons, List.foldr_append, foldr_atoms, foldr_nums]
  simp only [tokStep, List.append_nil, Finset.sort_toFinset]

theorem foldr_example_neg (e : DataExample) (p n : List DataExample) (qq : CQ) :
    (exampleToks .neg e).foldr tokStep ⟨[], [], p, n, qq⟩ = ⟨[], [], p, e :: n, qq⟩ := by
  rw [exampleToks, List.foldr_cons, List.foldr_append, foldr_atoms, foldr_nums]
  simp only [tokStep, List.append_nil, Finset.sort_toFinset]

theorem foldr_examples_pos (es : List DataExample) (p n : List DataExample) (qq : CQ) :
    (es.flatMap (exampleToks .pos)).foldr tokStep ⟨[], [], p, n, qq⟩ =
      ⟨[], [], es ++ p, n, qq⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, foldr_example_pos, List.cons_append]

theorem foldr_examples_neg (es : List DataExample) (p n : List DataExample) (qq : CQ) :
    (es.flatMap (exampleToks .neg)).foldr tokStep ⟨[], [], p, n, qq⟩ =
      ⟨[], [], p, es ++ n, qq⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, foldr_example_neg, List.cons_append]

theorem parseToks_instanceToks (x : Problem.Instance) : parseToks (instanceToks x) = x := by
  obtain ⟨⟨h, b⟩, P, N⟩ := x
  simp only [parseToks, instanceToks, ParseState.init, List.foldr_cons, List.foldr_append]
  rw [foldr_examples_neg, foldr_examples_pos, foldr_atoms, foldr_nums]
  simp [tokStep, Finset.sort_toFinset]

/-- Parsing inverts serialization. -/
theorem parse_serialize (x : Problem.Instance) : parse (serialize x) = x := by
  rw [parse, serialize, tokenize_flatMap, parseToks_instanceToks]

/-! ## The length of the word is the size of the instance -/

theorem length_bitsOf (n : ℕ) : (bitsOf n).length = numBits n := by
  unfold bitsOf numBits
  split_ifs with h
  · simp [h]
  · rw [Nat.size_eq_bits_len]
    have : 0 < n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    omega

/-- The number of letters of a list of tokens. -/
def symLen (ts : List Tok) : ℕ := (ts.flatMap Tok.syms).length

theorem symLen_append (a b : List Tok) : symLen (a ++ b) = symLen a + symLen b := by
  simp [symLen]

theorem symLen_cons (t : Tok) (ts : List Tok) : symLen (t :: ts) = t.syms.length + symLen ts := by
  simp [symLen]

theorem symLen_flatMap {β : Type} (l : List β) (f : β → List Tok) :
    symLen (l.flatMap f) = (l.map fun a => symLen (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, symLen_append, ih, List.map_cons, List.sum_cons]

theorem symLen_nums (ns : List ℕ) : symLen (ns.map Tok.num) = listSize ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons, symLen_cons, ih]
    simp [listSize, Tok.syms, length_bitsOf]

theorem symLen_atomToks (α : Atom) : symLen (atomToks α) = atomSize α := by
  rw [atomToks, symLen_cons, symLen_nums]
  simp [atomSize, Tok.syms, length_bitsOf]
  omega

theorem symLen_exampleToks (m : Tok) (hm : m.syms.length = 1) (e : DataExample) :
    symLen (exampleToks m e) = exampleSize e := by
  rw [exampleToks, symLen_cons, symLen_append, symLen_nums, symLen_flatMap, hm, exampleSize]
  simp only [symLen_atomToks]
  rw [← List.sum_toFinset _ (Finset.sort_nodup e.facts (· ≤ ·)), Finset.sort_toFinset]
  omega

theorem sum_sort_eq {β : Type} [LinearOrder β] (s : Finset β) (f : β → ℕ) :
    ((s.sort (· ≤ ·)).map f).sum = ∑ a ∈ s, f a := by
  rw [← List.sum_toFinset _ (Finset.sort_nodup s (· ≤ ·)), Finset.sort_toFinset]

/-- The word encoding an instance has exactly as many letters as the size of the
instance. -/
theorem length_serialize (x : Problem.Instance) : (serialize x).length = Problem.size x := by
  have h := symLen_cons .query (x.query.head.map .num ++ (x.query.body.flatMap atomToks ++
    ((x.pos.sort (· ≤ ·)).flatMap (exampleToks .pos) ++
      (x.neg.sort (· ≤ ·)).flatMap (exampleToks .neg))))
  rw [symLen_append, symLen_append, symLen_append, symLen_nums, symLen_flatMap,
    symLen_flatMap, symLen_flatMap] at h
  simp only [symLen_atomToks, symLen_exampleToks .pos rfl, symLen_exampleToks .neg rfl,
    sum_sort_eq] at h
  change symLen (instanceToks x) = _
  rw [instanceToks, h, Problem.size, cqSize]
  have hb : (x.query.body.map fun a => atomSize a) = x.query.body.map atomSize := rfl
  simp only [hb, Tok.syms, List.length_cons, List.length_nil]
  omega

/-! ## The vocabulary and the word structures -/

/-- The relation symbols: a binary relation `lt`, the order of the positions of a word,
and a unary relation `letter c` for each letter `c`, the positions carrying `c`. -/
inductive Rel : ℕ → Type
  | lt : Rel 2
  | letter (c : Sym) : Rel 1
  deriving DecidableEq

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of words over `Sym`: no function symbol, the relations `Rel`. -/
def Lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : Lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order symbol of `Lang`. -/
abbrev ltRel : Lang.Relations 2 := Rel.lt

/-- The symbol of `Lang` for the letter `c`. -/
abbrev letterRel (c : Sym) : Lang.Relations 1 := Rel.letter c

/-- The vocabulary of the problem, the same for every bound `b`. -/
abbrev L (_ : Problem.Param) : FirstOrder.Language.{0, 0} := Lang

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The relations of the word structure of `w`, on its positions `Fin w.length`: `lt` is the
order of positions, `letter c` holds at the positions carrying `c`. -/
def wordRelBool (w : List Sym) : ∀ {n}, Rel n → (Fin n → Fin w.length) → Bool
  | _, .lt, x => decide (x 0 < x 1)
  | _, .letter c, x => decide (w.get (x 0) = c)

/-- The word structure of `w`, as a presented structure. -/
def wordPres (w : List Sym) : FinPresentation Lang := ⟨w.length, fun R x => wordRelBool w R x⟩

theorem wordPres_lt {w : List Sym} (i j : Fin (wordPres w).card) :
    RelMap ltRel ![i, j] ↔ i < j := by
  change wordRelBool w Rel.lt ![i, j] = true ↔ _
  exact decide_eq_true_iff

theorem wordPres_letter {w : List Sym} (c : Sym) (i : Fin (wordPres w).card) :
    RelMap (letterRel c) ![i] ↔ w.get i = c := by
  change wordRelBool w (Rel.letter c) ![i] = true ↔ _
  exact decide_eq_true_iff

/-- Isomorphic word structures are the structures of the same word. -/
theorem word_eq_of_equiv {w w' : List Sym}
    (φ : Fin (wordPres w).card ≃[Lang] Fin (wordPres w').card) : w = w' := by
  have hlt : ∀ i j, i < j ↔ φ i < φ j := by
    intro i j
    have h := φ.map_rel ltRel ![i, j]
    have e : (φ ∘ ![i, j]) = ![φ i, φ j] := by
      ext k
      fin_cases k <;> rfl
    rw [e, wordPres_lt, wordPres_lt] at h
    exact h.symm
  let o : Fin (wordPres w).card ≃o Fin (wordPres w').card :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        change φ a ≤ φ b ↔ a ≤ b
        rw [← not_lt, ← not_lt, ← hlt] }
  have hlen : w.length = w'.length := by
    exact Fin.equiv_iff_eq.mp ⟨φ.toEquiv⟩
  have hval : ∀ i, ((φ i : Fin (wordPres w').card) : ℕ) = i := fun i => Fin.coe_orderIso_apply o i
  refine List.ext_get hlen fun n h₁ h₂ => ?_
  have h := φ.map_rel (letterRel (w.get ⟨n, h₁⟩)) ![⟨n, h₁⟩]
  have e : (φ ∘ ![(⟨n, h₁⟩ : Fin (wordPres w).card)]) = ![φ ⟨n, h₁⟩] := by
    ext k
    fin_cases k
    rfl
  rw [e, wordPres_letter, wordPres_letter] at h
  have h' := h.mpr rfl
  have hφ : (φ ⟨n, h₁⟩ : Fin w'.length) = ⟨n, h₂⟩ := Fin.ext (hval _)
  change w'.get (φ ⟨n, h₁⟩ : Fin w'.length) = _ at h'
  rw [hφ] at h'
  exact h'.symm

/-! ## The problem -/

/-- The decision problem for the bound `b`: the structure is (isomorphic to) the word
structure of a word that describes a yes-instance of `Problem.IsYes b`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := ∃ w : List Sym, Nonempty (A ≃[L q] Fin (wordPres w).card) ∧
    Problem.IsYes q (parse w)
  iso_invariant e :=
    ⟨fun ⟨w, ⟨φ⟩, h⟩ => ⟨w, ⟨φ.comp e.symm⟩, h⟩, fun ⟨w, ⟨φ⟩, h⟩ => ⟨w, ⟨φ.comp e⟩, h⟩⟩

/-- On a word structure, the problem is the question whether the word describes a
yes-instance. -/
theorem problem_wordPres_iff (q : Problem.Param) (w : List Sym) :
    problem q (Fin (wordPres w).card) ↔ Problem.IsYes q (parse w) := by
  constructor
  · rintro ⟨w', ⟨φ⟩, h⟩
    rwa [word_eq_of_equiv φ]
  · intro h
    exact ⟨w, ⟨FirstOrder.Language.Equiv.refl Lang _⟩, h⟩

/-! ## Well-formedness -/

/-- The sentence stating that a structure is a word structure: `lt` is a strict linear order
and every element carries exactly one letter. -/
noncomputable def wordSentence : Lang.Sentence :=
  fo% (∀ x, ¬ ltRel(x, x)) ∧ (∀ x y z, ltRel(x, y) ∧ ltRel(y, z) → ltRel(x, z)) ∧
    (∀ x y, ltRel(x, y) ∨ x ≐ y ∨ ltRel(y, x)) ∧ (∀ x, ⋁ c : Sym, (letterRel c)(x)) ∧
    (∀ x, ⋀ c : Sym, ⋀ d : Sym, (letterRel c)(x) ∧ (letterRel d)(x) →
      if c = d then ⊤ᶠ else ⊥ᶠ)

theorem realize_wordSentence {A : Type} [Lang.Structure A] :
    A ⊨ wordSentence ↔
      (∀ x : A, ¬ RelMap ltRel ![x, x]) ∧
      (∀ x y z : A, RelMap ltRel ![x, y] → RelMap ltRel ![y, z] → RelMap ltRel ![x, z]) ∧
      (∀ x y : A, RelMap ltRel ![x, y] ∨ x = y ∨ RelMap ltRel ![y, x]) ∧
      (∀ x : A, ∃ c, RelMap (letterRel c) ![x]) ∧
      (∀ (x : A) (c d : Sym), RelMap (letterRel c) ![x] → RelMap (letterRel d) ![x] → c = d) := by
  simp only [wordSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_imp, Formula.realize_sup, Formula.realize_iSup,
    Formula.realize_iInf, Formula.realize_rel₂, Formula.realize_rel₁, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · exact ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
  · exact ⟨fun h x y z hxy hyz => h ![x, y, z] ⟨hxy, hyz⟩, fun h i hi => h _ _ _ hi.1 hi.2⟩
  · exact ⟨fun h x y => h ![x, y], fun h i => h _ _⟩
  · exact ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
  · constructor
    · intro h x c d hc hd
      have h' := h (fun _ => x) c d ⟨hc, hd⟩
      by_contra hcd
      simp [hcd] at h'
    · intro h i c d hcd
      simp [h _ c d hcd.1 hcd.2]


/-- The sentence `wordSentence`, for the bound `b`. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence := wordSentence

/-- Well-formedness: the structure is a word structure. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- Every word structure is well formed. -/
theorem wordPres_wellFormed (q : Problem.Param) (w : List Sym) :
    wellFormed q (Fin (wordPres w).card) := by
  change Fin (wordPres w).card ⊨ wordSentence
  rw [realize_wordSentence]
  simp only [wordPres_lt, wordPres_letter]
  refine ⟨fun x => lt_irrefl x, fun x y z => lt_trans, fun x y => lt_trichotomy x y,
    fun x => ⟨_, rfl⟩, fun x c d hc hd => hc.symm.trans hd⟩

/-! ## The encoding -/

/-- The encoding of an instance: the word structure of `serialize x`, whose universe has one
element per unit of `Problem.size x`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ x := Fin (serialize x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x := fun R v => wordRelBool (serialize x) R v
  card_le := ⟨1, 1, fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, length_serialize, pow_one]
    omega⟩
  le_card := ⟨1, 1, fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, length_serialize, pow_one]
    omega⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-- The encoded structure of an instance is the word structure of its serialization. -/
def encodingEquiv (q : Problem.Param) (x : Problem.Instance) :
    (encoding q).Univ x ≃[L q] Fin (wordPres (serialize x)).card where
  toEquiv := _root_.Equiv.refl _
  map_fun' := fun {_} f => isEmptyElim f
  map_rel' := fun {_} _ _ => Iff.rfl

theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  rw [DecisionProblem.min_holds, (wellFormed q).iso_invariant (encodingEquiv q x),
    (problem q).iso_invariant (encodingEquiv q x), problem_wordPres_iff, parse_serialize]
  exact ⟨fun h => ⟨wordPres_wellFormed q _, h⟩, And.right⟩

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation Lang)

/-- The rank of an element of a presented structure: the number of elements below it for
`lt`. -/
def rank (i : Fin S.card) : ℕ := (Finset.univ.filter fun j => S.relBool ltRel ![j, i]).card

/-- The letter of an element: the first letter of `Sym.all` it carries (`zero` if none). -/
def letterAt (i : Fin S.card) : Sym :=
  (Sym.all.find? fun c => S.relBool (letterRel c) ![i]).getD .zero

/-- The first element of rank `k` (`k` itself if there is none). -/
def elemOfRank (k : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun i => rank S i = k).getD k

/-- The word read off a presented structure: the letters of its elements by increasing
rank. -/
def readWord : List Sym := List.ofFn fun k => letterAt S (elemOfRank S k)

/-- The ranks number the elements in the order `lt`, and every element carries exactly the
letter `letterAt`: the presented structure is the word structure of `readWord`. -/
def IsWordPres : Prop :=
  (∀ i j, S.relBool ltRel ![i, j] = true ↔ rank S i < rank S j) ∧
  (∀ i, rank S i < S.card) ∧
  (∀ i j, rank S i = rank S j → i = j) ∧
  (∀ i c, S.relBool (letterRel c) ![i] = true ↔ letterAt S i = c)

instance : Decidable (IsWordPres S) := by
  unfold IsWordPres
  infer_instance

/-- The decoder: the instance described by the word read off a presented word structure;
`none` if the presented structure is not a word structure. -/
def decode : Option Problem.Instance :=
  if IsWordPres S then some (parse (readWord S)) else none

variable {S}

theorem elemOfRank_rank (h : IsWordPres S) (i : Fin S.card) :
    elemOfRank S ⟨rank S i, h.2.1 i⟩ = i := by
  obtain ⟨j, hj⟩ : ∃ j, (List.finRange S.card).find? (fun j => rank S j = rank S i) = some j :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨i, List.mem_finRange i, by simp⟩)
  have hji : rank S j = rank S i := by simpa using List.find?_some hj
  rw [elemOfRank]
  simp only [hj, Option.getD_some]
  exact h.2.2.1 _ _ hji

/-- The map sending an element to its rank, as a position of `readWord`. -/
def rankPos (h : IsWordPres S) (i : Fin S.card) : Fin (wordPres (readWord S)).card :=
  ⟨rank S i, by simpa [wordPres, readWord] using h.2.1 i⟩

theorem rankPos_bijective (h : IsWordPres S) : Function.Bijective (rankPos h) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => ?_, ?_⟩
  · exact h.2.2.1 _ _ (congrArg Fin.val hij)
  · simp [wordPres, readWord]

theorem readWord_get (h : IsWordPres S) (i : Fin S.card) :
    (readWord S).get (rankPos h i) = letterAt S i := by
  have hi : rank S i < (readWord S).length := by simpa [readWord] using h.2.1 i
  change (readWord S).get ⟨rank S i, hi⟩ = _
  rw [List.get_eq_getElem]
  simp only [readWord, List.getElem_ofFn]
  exact congrArg (letterAt S) (elemOfRank_rank h i)

/-- A presented word structure is isomorphic to the word structure of the word read off
it. -/
noncomputable def wordEquiv (h : IsWordPres S) :
    Fin S.card ≃[Lang] Fin (wordPres (readWord S)).card where
  toEquiv := _root_.Equiv.ofBijective _ (rankPos_bijective h)
  map_fun' := fun {_} f => isEmptyElim f
  map_rel' := by
    intro n R x
    cases R with
    | lt =>
      have ex : x = ![x 0, x 1] := by
        ext k
        fin_cases k <;> rfl
      rw [ex]
      change decide (_ < _) = true ↔ S.relBool ltRel ![x 0, x 1] = true
      rw [h.1, decide_eq_true_iff]
      rfl
    | letter c =>
      have ex : x = ![x 0] := by
        ext k
        fin_cases k
        rfl
      rw [ex]
      change decide (_ = c) = true ↔ S.relBool (letterRel c) ![x 0] = true
      rw [h.2.2.2, decide_eq_true_iff]
      change (readWord S).get (rankPos h (x 0)) = c ↔ _
      rw [readWord_get]

/-- A well-formed presented structure is a presented word structure. -/
theorem isWordPres_of_wellFormed (hW : Fin S.card ⊨ wordSentence) : IsWordPres S := by
  obtain ⟨hirr, htrans, htot, hex, huniq⟩ := realize_wordSentence.mp hW
  simp only [FinPresentation.relMap_iff] at hirr htrans htot hex huniq
  have hsub : ∀ i j, S.relBool ltRel ![i, j] = true →
      Finset.univ.filter (fun k => S.relBool ltRel ![k, i]) ⊂
        Finset.univ.filter (fun k => S.relBool ltRel ![k, j]) := by
    intro i j hij
    refine (Finset.ssubset_iff_of_subset fun k hk => ?_).mpr ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact htrans _ _ _ hk hij
    · simpa using hij
    · simpa using hirr i
  have hrlt : ∀ i j, S.relBool ltRel ![i, j] = true → rank S i < rank S j :=
    fun i j hij => Finset.card_lt_card (hsub i j hij)
  refine ⟨fun i j => ⟨hrlt i j, fun hr => ?_⟩, fun i => ?_, fun i j hr => ?_, fun i c => ?_⟩
  · rcases htot i j with h | h | h
    · exact h
    · subst h
      exact absurd hr (lt_irrefl _)
    · exact absurd (hrlt j i h) (not_lt.mpr hr.le)
  · have hs : Finset.univ.filter (fun k => S.relBool ltRel ![k, i]) ⊂ Finset.univ := by
      refine (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr ⟨i, Finset.mem_univ _, ?_⟩
      simpa using hirr i
    simpa [rank] using Finset.card_lt_card hs
  · rcases htot i j with h | h | h
    · exact absurd hr (hrlt i j h).ne
    · exact h
    · exact absurd hr (hrlt j i h).ne'
  · obtain ⟨c₀, hc₀⟩ := hex i
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, (Sym.all.find? fun c => S.relBool (letterRel c) ![i]) = some c₁ :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨c₀, Sym.mem_all c₀, hc₀⟩)
    have h₁ := List.find?_some hc₁
    rw [letterAt, hc₁, Option.getD_some]
    exact ⟨fun hc => huniq i c₁ c h₁ hc, fun hc => hc ▸ h₁⟩

theorem decode_sound (q : Problem.Param) (x : Problem.Instance) (hx : x ∈ decode S) :
    Problem.IsYes q x ↔ problem q (Fin S.card) := by
  unfold decode at hx
  split_ifs at hx with h
  · rw [Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [(problem q).iso_invariant (wordEquiv h), problem_wordPres_iff]
  · exact absurd hx (Option.not_mem_none _)

end Decoder

/-- The decoding of well-formed structures: the instance described by the word read off a
presented word structure. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound S x hx := decode_sound q x hx
  total S _ hW := by
    have h := isWordPres_of_wellFormed (S := S) hW
    simp [decode, h]

/-! ## Examples -/

/-- A sample instance: the query `q(1, 2) :- R₅(1, 2), R₀(2, 2)`, two positive examples and
one negative example. -/
def sampleInstance : Problem.Instance :=
  ⟨⟨[1, 2], [⟨5, [1, 2]⟩, ⟨0, [2, 2]⟩]⟩,
    {⟨{⟨5, [3, 4]⟩, ⟨0, [4, 4]⟩}, [3, 4]⟩, ⟨{⟨5, [7, 8]⟩}, [7, 8]⟩},
    {⟨{⟨0, [9, 9]⟩, ⟨5, [10, 11]⟩}, [10, 11]⟩}⟩

/-- The word structure of `w`, presented with its positions listed in reverse order. -/
def reversedPres (w : List Sym) : FinPresentation Lang where
  card := w.length
  relBool := fun {n} R x =>
    match n, R with
    | _, .lt => decide ((x 1 : ℕ) < x 0)
    | _, .letter c => decide (w.reverse.get ⟨x 0, by simp⟩ = c)

/-- A presented structure on two elements whose `lt` is not an order. -/
def nonWordPres : FinPresentation Lang where
  card := 2
  relBool := fun {n} R _ =>
    match n, R with
    | _, .lt => true
    | _, .letter c => c == .zero

/-- Whether an instance is `sampleInstance`. -/
def isSample (x : Problem.Instance) : Bool :=
  x.query == sampleInstance.query && decide (x.pos = sampleInstance.pos) &&
    decide (x.neg = sampleInstance.neg)

#guard (serialize sampleInstance).length = Problem.size sampleInstance
#guard (decode (wordPres (serialize sampleInstance))).map isSample = some true
#guard (decode (reversedPres (serialize sampleInstance))).map isSample = some true
#guard (decode nonWordPres).isNone

end Spec

open DescriptiveComplexity in
/-- Theorem 5.15(2), second sentence: for every bound `b` on the number of examples,
⪯^edit-dist-repair-existence on well-formed structures is in coNP, and for some bound it is
coNP-hard. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.coNP) ∧
  (∃ q, DescriptiveComplexity.coNP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
