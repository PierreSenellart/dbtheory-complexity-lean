import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes
import DescriptiveComplexity.Syntax

/-!
# ⪯^edit-dist-specialization-existence on finite structures

An instance `Problem.Instance` is written as a word over the alphabet `Letter`: the
letter `start`, then the query (its answer variables, each preceded by `num`, then its
atoms, each preceded by `atom`), then the positive examples (each preceded by `pos`), then
the negative examples (each preceded by `neg`); an example is its tuple, then its facts.
An atom or fact is its relation symbol, then its arguments, each preceded by `num`. Every
number (relation symbol, variable, value) is written in binary with the letters `d0` and
`d1`, least significant digit first, without leading zeros.

The word is the finite structure on its positions with the order `lt` of positions and a
unary predicate `letter c` for each letter `c` (`encoding`). The sentence `wfSentence` says
that `lt` is a strict linear order, that each position carries exactly one letter, and that
the word spelled satisfies the local syntactic constraints of encodings; the nonempty
finite structures satisfying it are exactly those isomorphic to an encoding
(`wellFormed_iff`). The problem `problem` holds on the structures isomorphic to the
encoding of a yes-instance.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## Letters and the vocabulary -/

/-- The letters of the words encoding instances. -/
inductive Letter
  /-- The first letter of every encoding. -/
  | start
  /-- The binary digit `0`. -/
  | d0
  /-- The binary digit `1`. -/
  | d1
  /-- Marks a number of a list of numbers (answer variables, tuple values, arguments). -/
  | num
  /-- Marks an atom of the query or a fact of an example. -/
  | atom
  /-- Marks a positive example. -/
  | pos
  /-- Marks a negative example. -/
  | neg
  deriving DecidableEq, Repr

instance : Fintype Letter :=
  ⟨{.start, .d0, .d1, .num, .atom, .pos, .neg}, fun x => by cases x <;> simp⟩

/-- The relation symbols: a binary order `lt` on positions and one unary predicate per
letter. -/
inductive Rel : ℕ → Type
  /-- `lt x y`: position `x` comes before position `y`. -/
  | lt : Rel 2
  /-- `letter c x`: position `x` carries the letter `c`. -/
  | letter : Letter → Rel 1

/-- The vocabulary of words: no function symbols, the relation symbols `Rel`. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ## The word of an instance -/

/-- The letter of a binary digit. -/
def digitLetter (d : ℕ) : Letter := if d = 0 then .d0 else .d1

/-- The binary digit of a letter (`1` for `d1`, `0` for every other letter). -/
def letterDigit (c : Letter) : ℕ := if c = .d1 then 1 else 0

/-- A natural number in binary, least significant digit first, without leading zeros
(`Nat.digits 2`); `0` is the empty word. -/
def encNum (n : ℕ) : List Letter := (Nat.digits 2 n).map digitLetter

/-- A list of items, each preceded by the marker `m`. -/
def encList {α : Type} (m : Letter) (f : α → List Letter) (l : List α) : List Letter :=
  l.flatMap fun a => m :: f a

/-- A list of numbers, each preceded by `num`. -/
def encNums (l : List ℕ) : List Letter := encList .num encNum l

/-- An atom or fact `R(u₁, …, uₙ)`: the relation symbol, then the arguments. -/
def encAtom (a : Problem.Atom) : List Letter := encNum a.1 ++ encNums a.2

/-- A list of atoms or facts, each preceded by `atom`. -/
def encAtoms (l : List Problem.Atom) : List Letter := encList .atom encAtom l

/-- A CQ: its answer variables, then its atoms. -/
def encCQ (q : Problem.CQ) : List Letter := encNums q.head ++ encAtoms q.body

/-- A data example: its tuple, then its facts. -/
def encEx (e : Problem.DataExample) : List Letter := encNums e.tuple ++ encAtoms e.facts

/-- The word of an instance: `start`, the query, the positive examples (each preceded by
`pos`), the negative examples (each preceded by `neg`). -/
def encInst (x : Problem.Instance) : List Letter :=
  .start :: (encCQ x.query ++ encList .pos encEx x.pos ++ encList .neg encEx x.neg)

/-! ## Reading a word back -/

/-- Splits a word at the occurrences of the marker `m`: the part before the first
occurrence, and the parts following each occurrence. -/
def split (m : Letter) : List Letter → List Letter × List (List Letter)
  | [] => ([], [])
  | c :: w =>
    let r := split m w
    if c = m then ([], r.1 :: r.2) else (c :: r.1, r.2)

/-- Reads a number written in binary, least significant digit first. -/
def decNum (w : List Letter) : ℕ := Nat.ofDigits 2 (w.map letterDigit)

/-- Reads a list of numbers each preceded by `num`. -/
def decNums (w : List Letter) : List ℕ := (split .num w).2.map decNum

/-- Reads an atom or fact. -/
def decAtom (w : List Letter) : Problem.Atom :=
  (decNum (split .num w).1, (split .num w).2.map decNum)

/-- Reads a CQ. -/
def decCQ (w : List Letter) : Problem.CQ :=
  ⟨decNums (split .atom w).1, (split .atom w).2.map decAtom⟩

/-- Reads a data example. -/
def decEx (w : List Letter) : Problem.DataExample :=
  ⟨(split .atom w).2.map decAtom, decNums (split .atom w).1⟩

/-- Reads an instance (the first letter is skipped). -/
def decInst (w : List Letter) : Problem.Instance :=
  ⟨decCQ (split .pos (split .neg w.tail).1).1,
    (split .pos (split .neg w.tail).1).2.map decEx,
    (split .neg w.tail).2.map decEx⟩

/-! ## Reading back the word of an instance -/

theorem split_append (m : Letter) {h : List Letter} (hh : m ∉ h) (r : List Letter) :
    split m (h ++ r) = (h ++ (split m r).1, (split m r).2) := by
  induction h with
  | nil => rfl
  | cons c h ih =>
    have hc : c ≠ m := fun e => hh (e ▸ List.mem_cons_self ..)
    have hh' : m ∉ h := fun e => hh (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, split, hc, ↓reduceIte, ih hh']

theorem split_encList {α : Type} (m : Letter) (f : α → List Letter) (hf : ∀ a, m ∉ f a)
    (l : List α) : split m (encList m f l) = ([], l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [encList, List.flatMap_cons, List.cons_append, split, ↓reduceIte] at ih ⊢
    rw [split_append m (hf a), ih]
    simp

theorem split_append_encList {α : Type} (m : Letter) {h : List Letter} (hh : m ∉ h)
    (f : α → List Letter) (hf : ∀ a, m ∉ f a) (l : List α) :
    split m (h ++ encList m f l) = (h, l.map f) := by
  rw [split_append m hh, split_encList m f hf]
  simp

theorem digitLetter_mem (d : ℕ) : digitLetter d = .d0 ∨ digitLetter d = .d1 := by
  unfold digitLetter; split_ifs <;> simp

theorem mem_encNum {n : ℕ} {c : Letter} (h : c ∈ encNum n) : c = .d0 ∨ c = .d1 := by
  simp only [encNum, List.mem_map] at h
  obtain ⟨d, -, rfl⟩ := h
  exact digitLetter_mem d

theorem decNum_encNum (n : ℕ) : decNum (encNum n) = n := by
  unfold decNum encNum
  rw [List.map_map]
  conv_rhs => rw [← Nat.ofDigits_digits 2 n]
  congr 1
  conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
  refine List.map_congr_left fun d hd => ?_
  have := Nat.digits_lt_base (by norm_num) hd
  unfold digitLetter letterDigit
  interval_cases d <;> simp

theorem mem_encList {α : Type} {m : Letter} {f : α → List Letter} {l : List α} {c : Letter}
    (h : c ∈ encList m f l) : c = m ∨ ∃ a ∈ l, c ∈ f a := by
  simp only [encList, List.mem_flatMap, List.mem_cons] at h
  obtain ⟨a, ha, h | h⟩ := h
  · exact Or.inl h
  · exact Or.inr ⟨a, ha, h⟩

theorem mem_encNums {l : List ℕ} {c : Letter} (h : c ∈ encNums l) :
    c = .num ∨ c = .d0 ∨ c = .d1 := by
  rcases mem_encList h with h | ⟨a, -, h⟩
  · exact Or.inl h
  · exact Or.inr (mem_encNum h)

theorem mem_encAtom {a : Problem.Atom} {c : Letter} (h : c ∈ encAtom a) :
    c = .num ∨ c = .d0 ∨ c = .d1 := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inr (mem_encNum h)
  · exact mem_encNums h

theorem mem_encAtoms {l : List Problem.Atom} {c : Letter} (h : c ∈ encAtoms l) :
    c = .atom ∨ c = .num ∨ c = .d0 ∨ c = .d1 := by
  rcases mem_encList h with h | ⟨a, -, h⟩
  · exact Or.inl h
  · exact Or.inr (mem_encAtom h)

theorem mem_encCQ {q : Problem.CQ} {c : Letter} (h : c ∈ encCQ q) :
    c = .atom ∨ c = .num ∨ c = .d0 ∨ c = .d1 := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inr (mem_encNums h)
  · exact mem_encAtoms h

theorem mem_encEx {e : Problem.DataExample} {c : Letter} (h : c ∈ encEx e) :
    c = .atom ∨ c = .num ∨ c = .d0 ∨ c = .d1 := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inr (mem_encNums h)
  · exact mem_encAtoms h

theorem decNums_encNums (l : List ℕ) : decNums (encNums l) = l := by
  unfold decNums encNums
  rw [split_encList _ _ (fun n h => by rcases mem_encNum h with h | h <;> cases h)]
  simp [List.map_map, Function.comp_def, decNum_encNum]

theorem decAtom_encAtom (a : Problem.Atom) : decAtom (encAtom a) = a := by
  unfold decAtom encAtom encNums
  rw [split_append_encList _ (fun h => by rcases mem_encNum h with h | h <;> cases h) _
    (fun n h => by rcases mem_encNum h with h | h <;> cases h)]
  simp [List.map_map, Function.comp_def, decNum_encNum]

theorem decCQ_encCQ (q : Problem.CQ) : decCQ (encCQ q) = q := by
  unfold decCQ encCQ encAtoms
  rw [split_append_encList _ (fun h => by rcases mem_encNums h with h | h | h <;> cases h) _
    (fun n h => by rcases mem_encAtom h with h | h | h <;> cases h)]
  simp [List.map_map, Function.comp_def, decAtom_encAtom, decNums_encNums]

theorem decEx_encEx (e : Problem.DataExample) : decEx (encEx e) = e := by
  unfold decEx encEx encAtoms
  rw [split_append_encList _ (fun h => by rcases mem_encNums h with h | h | h <;> cases h) _
    (fun n h => by rcases mem_encAtom h with h | h | h <;> cases h)]
  simp [List.map_map, Function.comp_def, decAtom_encAtom, decNums_encNums]

theorem decInst_encInst (x : Problem.Instance) : decInst (encInst x) = x := by
  unfold decInst encInst
  simp only [List.tail_cons]
  rw [split_append_encList _ (fun h => by
      rcases List.mem_append.mp h with h | h
      · rcases mem_encCQ h with h | h | h | h <;> cases h
      · rcases mem_encList h with h | ⟨a, -, h⟩
        · cases h
        · rcases mem_encEx h with h | h | h | h <;> cases h) _
    (fun n h => by rcases mem_encEx h with h | h | h | h <;> cases h)]
  rw [split_append_encList _ (fun h => by rcases mem_encCQ h with h | h | h | h <;> cases h) _
    (fun n h => by rcases mem_encEx h with h | h | h | h <;> cases h)]
  simp [List.map_map, Function.comp_def, decCQ_encCQ, decEx_encEx]

theorem encInst_injective : Function.Injective encInst := fun x y h => by
  rw [← decInst_encInst x, h, decInst_encInst]

/-! ## Length of the word of an instance -/

theorem sum_le_two_mul {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ 2 * g a) :
    (l.map f).sum ≤ 2 * (l.map g).sum := by
  rw [← List.sum_map_mul_left]; exact List.sum_le_sum h

theorem length_encList {α : Type} (m : Letter) (f : α → List Letter) (l : List α) :
    (encList m f l).length = (l.map fun a => (f a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [encList, List.flatMap_cons, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem length_encNum (n : ℕ) :
    (encNum n).length ≤ Problem.bits n ∧ Problem.bits n ≤ (encNum n).length + 1 := by
  unfold encNum Problem.bits
  rw [List.length_map]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.length_digits 2 n (by norm_num) hn.ne']; omega

theorem length_encNums (l : List ℕ) :
    (l.map Problem.bits).sum ≤ (encNums l).length ∧
      (encNums l).length ≤ 2 * (l.map Problem.bits).sum := by
  unfold encNums
  rw [length_encList]
  refine ⟨List.sum_le_sum fun n _ => (length_encNum n).2, sum_le_two_mul fun n _ => ?_⟩
  have := length_encNum n
  have : 1 ≤ Problem.bits n := by unfold Problem.bits; omega
  omega

theorem length_encAtom (a : Problem.Atom) :
    Problem.atomSize a ≤ (encAtom a).length + 2 ∧
      (encAtom a).length + 1 ≤ 2 * Problem.atomSize a := by
  unfold encAtom Problem.atomSize
  have h1 := length_encNum a.1
  have h2 := length_encNums a.2
  rw [List.length_append]
  omega

theorem length_encAtoms (l : List Problem.Atom) :
    Problem.atomsSize l ≤ 2 * (encAtoms l).length ∧
      (encAtoms l).length ≤ 2 * Problem.atomsSize l := by
  unfold encAtoms Problem.atomsSize
  rw [length_encList]
  refine ⟨sum_le_two_mul fun a _ => ?_, sum_le_two_mul fun a _ => ?_⟩ <;>
  · have := length_encAtom a; omega

theorem length_encCQ (q : Problem.CQ) :
    q.size ≤ 2 * (encCQ q).length + 1 ∧ (encCQ q).length + 1 ≤ 2 * q.size := by
  unfold encCQ Problem.CQ.size
  have h1 := length_encNums q.head
  have h2 := length_encAtoms q.body
  rw [List.length_append]
  omega

theorem length_encEx (e : Problem.DataExample) :
    e.size ≤ 2 * (encEx e).length + 1 ∧ (encEx e).length + 1 ≤ 2 * e.size := by
  unfold encEx Problem.DataExample.size
  have h1 := length_encNums e.tuple
  have h2 := length_encAtoms e.facts
  rw [List.length_append]
  omega

theorem length_encExs (m : Letter) (l : List Problem.DataExample) :
    (l.map Problem.DataExample.size).sum ≤ 2 * (encList m encEx l).length ∧
      (encList m encEx l).length ≤ 2 * (l.map Problem.DataExample.size).sum := by
  rw [length_encList]
  refine ⟨sum_le_two_mul fun a _ => ?_, sum_le_two_mul fun a _ => ?_⟩ <;>
  · have := length_encEx a; omega

/-- The word of an instance has at most twice its size as length, and conversely. -/
theorem length_encInst (x : Problem.Instance) :
    Problem.size x ≤ 2 * (encInst x).length ∧ (encInst x).length ≤ 2 * Problem.size x := by
  unfold encInst Problem.size
  have h1 := length_encCQ x.query
  have h2 := length_encExs .pos x.pos
  have h3 := length_encExs .neg x.neg
  simp only [List.length_cons, List.length_append]
  omega

/-! ## Words as structures -/

/-- The relations of the structure of a word `w` on its positions `Fin w.length`: `lt` is
the order of positions, `letter c` marks the positions carrying `c`. -/
def wordRel (w : List Letter) : ∀ {n}, Rel n → (Fin n → Fin w.length) → Bool
  | _, .lt, x => decide (x 0 < x 1)
  | _, .letter c, x => decide (w.get (x 0) = c)

/-- The positions of a word, as a carrier for its structure. -/
def Word (w : List Letter) : Type := Fin w.length

instance (w : List Letter) : Fintype (Word w) := inferInstanceAs (Fintype (Fin w.length))

instance (w : List Letter) : DecidableEq (Word w) := inferInstanceAs (DecidableEq (Fin w.length))

instance (w : List Letter) : L.Structure (Word w) where
  funMap f := isEmptyElim f
  RelMap R x := wordRel w R x = true

/-- The symbol `lt`. -/
abbrev ltR : L.Relations 2 := Rel.lt

/-- The symbol `letter c`. -/
abbrev letR (c : Letter) : L.Relations 1 := Rel.letter c

section Shorthands

variable {A : Type} [L.Structure A]

/-- `x` comes before `y`. -/
def Lt (x y : A) : Prop := RelMap ltR ![x, y]

/-- `x` carries the letter `c`. -/
def Let (c : Letter) (x : A) : Prop := RelMap (letR c) ![x]

end Shorthands

/-- A position of a word, as an element of `Fin`. -/
def Word.toFin {w : List Letter} (a : Word w) : Fin w.length := a

/-- An element of `Fin`, as a position of a word. -/
def Word.ofFin {w : List Letter} (a : Fin w.length) : Word w := a

@[simp] theorem Word.toFin_ofFin {w : List Letter} (a : Fin w.length) :
    (Word.ofFin a : Word w).toFin = a := rfl

theorem word_lt {w : List Letter} (a b : Word w) : Lt a b ↔ a.toFin < b.toFin := by
  change decide _ = true ↔ _
  simp [Word.toFin]

theorem word_let {w : List Letter} (c : Letter) (a : Word w) :
    Let c a ↔ w.get a.toFin = c := by
  change decide _ = true ↔ _
  simp [Word.toFin]

theorem Lt.map {A B : Type} [L.Structure A] [L.Structure B] (f : A ≃[L] B) (a b : A) :
    Lt (f a) (f b) ↔ Lt a b := by
  have := f.map_rel ltR ![a, b]
  simp only [Lt]
  convert this using 2
  ext i; fin_cases i <;> rfl

theorem Let.map {A B : Type} [L.Structure A] [L.Structure B] (f : A ≃[L] B) (c : Letter)
    (a : A) : Let c (f a) ↔ Let c a := by
  have := f.map_rel (letR c) ![a]
  simp only [Let]
  convert this using 2
  ext i; fin_cases i; rfl

/-- Isomorphic words are equal. -/
theorem word_eq_of_equiv {w w' : List Letter} (f : Word w ≃[L] Word w') : w = w' := by
  let g : Fin w.length ≃o Fin w'.length :=
    { toFun := fun a => (f (Word.ofFin a)).toFin
      invFun := fun a => (f.symm (Word.ofFin a)).toFin
      left_inv := fun a => f.symm_apply_apply (Word.ofFin a)
      right_inv := fun a => f.apply_symm_apply (Word.ofFin a)
      map_rel_iff' := fun {a b} => by
        change (f (Word.ofFin a)).toFin ≤ (f (Word.ofFin b)).toFin ↔ a ≤ b
        rw [← not_lt, ← not_lt, ← word_lt, Lt.map, word_lt]
        rfl }
  have hlen : w.length = w'.length := by
    simpa using Fintype.card_congr g.toEquiv
  have hg : ∀ a, (g a : ℕ) = a := fun a => by
    have : g = Fin.castOrderIso hlen := Subsingleton.elim _ _
    rw [this]; rfl
  apply List.ext_get hlen
  intro n h1 h2
  have e1 : Let (w.get ⟨n, h1⟩) (Word.ofFin ⟨n, h1⟩ : Word w) := (word_let _ _).mpr rfl
  rw [← Let.map f, word_let] at e1
  have : (f (Word.ofFin ⟨n, h1⟩)).toFin = ⟨n, h2⟩ := Fin.ext (hg ⟨n, h1⟩)
  rw [this] at e1
  exact e1.symm

/-! ## Well-formedness -/

/-- The digits. -/
def isDigit (c : Letter) : Bool := c == .d0 || c == .d1

/-- The letters that may follow one another in the word of an instance: `start` never
follows a letter; after `start`, `pos` or `neg` there is no digit; after `d0` there is a
digit. -/
def ok : Letter → Letter → Bool
  | _, .start => false
  | .d0, c => isDigit c
  | .start, c => !isDigit c
  | .pos, c => !isDigit c
  | .neg, c => !isDigit c
  | _, _ => true

/-- `lt` is irreflexive. -/
noncomputable def wfIrrefl : L.Sentence := fo% ∀ x, ¬ ltR(x, x)

/-- `lt` is transitive. -/
noncomputable def wfTrans : L.Sentence := fo% ∀ x y z, ltR(x, y) ∧ ltR(y, z) → ltR(x, z)

/-- `lt` is total. -/
noncomputable def wfTotal : L.Sentence := fo% ∀ x y, ltR(x, y) ∨ x ≐ y ∨ ltR(y, x)

/-- Every position carries a letter. -/
noncomputable def wfSome : L.Sentence := fo% ∀ x, ⋁ c : Letter, (letR c)(x)

/-- No position carries two letters. -/
noncomputable def wfOne : L.Sentence :=
  fo% ∀ x, ⋀ c : Letter, ⋀ c' : Letter,
    if c = c' then ⊤ᶠ else ¬((letR c)(x) ∧ (letR c')(x))

/-- `start` is the letter of the first position, and of no other position. -/
noncomputable def wfStart : L.Sentence :=
  fo% ∀ x, (letR Letter.start)(x) ↔ ∀ y, ¬ ltR(y, x)

/-- Consecutive letters are allowed by `ok`. -/
noncomputable def wfAdj : L.Sentence :=
  fo% ∀ x y, ltR(x, y) ∧ (∀ z, ¬(ltR(x, z) ∧ ltR(z, y))) →
    ⋀ c : Letter, ⋀ c' : Letter,
      if ok c c' = true then ⊤ᶠ else ¬((letR c)(x) ∧ (letR c')(y))

/-- The last letter is not `d0`. -/
noncomputable def wfLast : L.Sentence := fo% ∀ x, (letR Letter.d0)(x) → ∃ y, ltR(x, y)

/-- Every `pos` comes before every `neg`. -/
noncomputable def wfPosNeg : L.Sentence :=
  fo% ∀ x y, (letR Letter.neg)(x) ∧ (letR Letter.pos)(y) → ltR(y, x)

section Realize

set_option linter.unusedSimpArgs false

variable {A : Type} [L.Structure A]

theorem realize_ite {α : Type} {p : Prop} [Decidable p] (φ ψ : L.Formula α) (v : α → A) :
    (if p then φ else ψ).Realize v ↔ if p then φ.Realize v else ψ.Realize v := by
  split <;> rfl

theorem cons_three {B : Type} {a b c : B} {f : Fin 0 → B} :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → B) 2 = c := rfl

theorem realize_wfIrrefl : A ⊨ wfIrrefl ↔ ∀ x : A, ¬Lt x x := by
  simp [wfIrrefl, Sentence.Realize, Lt, Fin.forall_fin_succ_pi, cons_three, realize_ite]

theorem realize_wfTrans : A ⊨ wfTrans ↔ ∀ x y z : A, Lt x y → Lt y z → Lt x z := by
  simp [wfTrans, Sentence.Realize, Lt, Fin.forall_fin_succ_pi, cons_three, realize_ite]

theorem realize_wfTotal : A ⊨ wfTotal ↔ ∀ x y : A, Lt x y ∨ x = y ∨ Lt y x := by
  simp [wfTotal, Sentence.Realize, Lt, Fin.forall_fin_succ_pi, cons_three, realize_ite]

theorem realize_wfSome : A ⊨ wfSome ↔ ∀ x : A, ∃ c, Let c x := by
  simp [wfSome, Sentence.Realize, Let, Fin.forall_fin_succ_pi, cons_three, realize_ite]

theorem realize_wfOne : A ⊨ wfOne ↔ ∀ (x : A) c c', Let c x → Let c' x → c = c' := by
  simp only [wfOne, Sentence.Realize, Let, Formula.realize_iAlls, Formula.realize_iInf,
    realize_ite, Fin.forall_fin_succ_pi]
  simp
  exact ⟨fun h x c c' h1 h2 => by_contra fun hne => h x c c' hne h1 h2,
    fun h x c c' hne h1 h2 => hne (h x c c' h1 h2)⟩

theorem realize_wfStart : A ⊨ wfStart ↔ ∀ x : A, Let .start x ↔ ∀ y, ¬Lt y x := by
  simp [wfStart, Sentence.Realize, Let, Lt, Fin.forall_fin_succ_pi, cons_three, realize_ite]

theorem realize_wfAdj : A ⊨ wfAdj ↔ ∀ x y : A, Lt x y → (∀ z, ¬(Lt x z ∧ Lt z y)) →
    ∀ c c', Let c x → Let c' y → ok c c' = true := by
  simp [wfAdj, Sentence.Realize, Let, Lt, Fin.forall_fin_succ_pi, cons_three, realize_ite]
  refine ⟨fun h x y h1 h2 c c' h3 h4 => ?_, fun h x y h1 h2 c c' h3 h4 h5 => ?_⟩
  · by_contra hne
    exact h x y h1 h2 c c' (by simpa using hne) h3 h4
  · have := h x y h1 h2 c c' h4 h5
    rw [h3] at this
    exact Bool.false_ne_true this

theorem realize_wfLast : A ⊨ wfLast ↔ ∀ x : A, Let .d0 x → ∃ y, Lt x y := by
  simp [wfLast, Sentence.Realize, Let, Lt, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi]

theorem realize_wfPosNeg : A ⊨ wfPosNeg ↔ ∀ x y : A, Let .neg x → Let .pos y → Lt y x := by
  simp [wfPosNeg, Sentence.Realize, Let, Lt, Fin.forall_fin_succ_pi, cons_three, realize_ite]

end Realize

/-- The well-formedness sentence: the positions are linearly ordered by `lt`, each carries
exactly one letter, and the word they spell starts with `start` (and has no other
`start`), has only consecutive letters allowed by `ok`, does not end with `d0`, and has
every `pos` before every `neg`. -/
noncomputable def wfSentence : L.Sentence :=
  wfIrrefl ⊓ (wfTrans ⊓ (wfTotal ⊓ (wfSome ⊓ (wfOne ⊓ (wfStart ⊓ (wfAdj ⊓
    (wfLast ⊓ wfPosNeg)))))))

/-- The structures that satisfy `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- What `wfSentence` says, read on a structure. -/
def WFStr (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, ¬Lt x x) ∧ (∀ x y z : A, Lt x y → Lt y z → Lt x z) ∧
  (∀ x y : A, Lt x y ∨ x = y ∨ Lt y x) ∧ (∀ x : A, ∃ c, Let c x) ∧
  (∀ (x : A) c c', Let c x → Let c' x → c = c') ∧
  (∀ x : A, Let .start x ↔ ∀ y, ¬Lt y x) ∧
  (∀ x y : A, Lt x y → (∀ z, ¬(Lt x z ∧ Lt z y)) →
    ∀ c c', Let c x → Let c' y → ok c c' = true) ∧
  (∀ x : A, Let .d0 x → ∃ y, Lt x y) ∧
  (∀ x y : A, Let .neg x → Let .pos y → Lt y x)

theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WFStr A := by
  have e : A ⊨ wfSentence ↔ A ⊨ wfIrrefl ∧ (A ⊨ wfTrans ∧ (A ⊨ wfTotal ∧ (A ⊨ wfSome ∧
      (A ⊨ wfOne ∧ (A ⊨ wfStart ∧ (A ⊨ wfAdj ∧ (A ⊨ wfLast ∧ A ⊨ wfPosNeg))))))) := by
    simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  rw [e, realize_wfIrrefl, realize_wfTrans, realize_wfTotal, realize_wfSome, realize_wfOne,
    realize_wfStart, realize_wfAdj, realize_wfLast, realize_wfPosNeg]
  rfl

/-- What `wfSentence` says, read on a word. -/
def WFWord (w : List Letter) : Prop :=
  (∀ i : Fin w.length, w.get i = .start ↔ i.val = 0) ∧
  (∀ (i : ℕ) (h : i + 1 < w.length), ok w[i] w[i + 1] = true) ∧
  (∀ i : Fin w.length, w.get i = .d0 → i.val + 1 < w.length) ∧
  (∀ i j : Fin w.length, w.get i = .neg → w.get j = .pos → j < i)

theorem wfStr_of_wfWord {w : List Letter} (h : WFWord w) : WFStr (Word w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [WFStr, word_lt, word_let]
  refine ⟨fun x => lt_irrefl _, fun x y z => lt_trans, fun x y => ?_, fun x => ⟨_, rfl⟩,
    fun x c c' hc hc' => hc.symm.trans hc', fun x => ?_, fun x y hxy hz c c' hc hc' => ?_,
    fun x hx => ?_, fun x y hx hy => h4 _ _ hx hy⟩
  · rcases lt_trichotomy x.toFin y.toFin with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [h1]
    constructor
    · intro h0 y hy
      have : (y.toFin : ℕ) < x.toFin := hy
      omega
    · intro hy
      by_contra hne
      exact hy (Word.ofFin ⟨0, by omega⟩) (show (0 : ℕ) < x.toFin by omega)
  · have hs : (y.toFin : ℕ) = x.toFin + 1 := by
      have : (x.toFin : ℕ) < y.toFin := hxy
      by_contra hne
      exact hz (Word.ofFin ⟨x.toFin + 1, by omega⟩)
        ⟨show (x.toFin : ℕ) < x.toFin + 1 by omega, show (x.toFin : ℕ) + 1 < y.toFin by omega⟩
    have := h2 x.toFin (by omega)
    subst hc hc'
    simp only [List.get_eq_getElem] at this ⊢
    convert this using 3
  · have := h3 _ hx
    exact ⟨Word.ofFin ⟨x.toFin + 1, this⟩, show (x.toFin : ℕ) < x.toFin + 1 by omega⟩

/-! ## The word of an instance is well-formed -/

/-- A segment of a word: consecutive letters allowed by `ok`, no `start`, not ending with
`d0`, not starting with a digit. -/
def Seg (u : List Letter) : Prop :=
  u.IsChain (fun a b => ok a b = true) ∧ Letter.start ∉ u ∧ u.getLast? ≠ some .d0 ∧
    ∀ c ∈ u.head?, isDigit c = false

theorem seg_nil : Seg [] := by simp [Seg]

theorem seg_append {a b : List Letter} (ha : Seg a) (hb : Seg b) : Seg (a ++ b) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  refine ⟨List.isChain_append.mpr ⟨ha1, hb1, fun x hx y hy => ?_⟩, ?_, ?_, ?_⟩
  · have hxa : x ∈ a := List.mem_of_getLast? hx
    have hyb : y ∈ b := List.mem_of_head? hy
    have hx0 : x ≠ .d0 := fun e => ha3 (e ▸ hx)
    have hxs : x ≠ .start := fun e => ha2 (e ▸ hxa)
    have hys : y ≠ .start := fun e => hb2 (e ▸ hyb)
    have hyd := hb4 y hy
    cases x <;> cases y <;> simp_all [ok, isDigit]
  · simp [ha2, hb2]
  · rw [List.getLast?_append]
    cases hbl : b.getLast? with
    | none => simpa using ha3
    | some c => simpa [hbl] using hb3
  · intro c hc
    rw [List.head?_append] at hc
    cases hal : a.head? with
    | none =>
      rw [hal] at hc
      exact hb4 c (by simpa using hc)
    | some d =>
      rw [hal] at hc
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hc
      exact hc ▸ ha4 d hal

theorem seg_flatMap {α : Type} {l : List α} {g : α → List Letter} (h : ∀ a ∈ l, Seg (g a)) :
    Seg (l.flatMap g) := by
  induction l with
  | nil => exact seg_nil
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact seg_append (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem seg_cons {m : Letter} {u : List Letter} (hm : m ≠ .start) (hmd : isDigit m = false)
    (hu : Seg u) : Seg (m :: u) := by
  have : Seg [m] := by
    refine ⟨List.IsChain.singleton m, by simpa using hm.symm, ?_, by simpa using hmd⟩
    intro h
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; simp [isDigit] at hmd
  exact seg_append this hu

theorem seg_digits {m : Letter} (hm : m = .num ∨ m = .atom) (n : ℕ) : Seg (m :: encNum n) := by
  have hchain : (encNum n).IsChain (fun a b => ok a b = true) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := mem_encNum (List.getElem_mem (l := encNum n) (n := i) (by omega))
    have h2 := mem_encNum (List.getElem_mem (l := encNum n) (n := i + 1) hi)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, ok, isDigit]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.isChain_cons]
    refine ⟨fun y hy => ?_, hchain⟩
    rcases mem_encNum (List.mem_of_head? hy) with h | h <;>
      rcases hm with hm | hm <;> simp [h, hm, ok]
  · intro h
    rcases List.mem_cons.mp h with h | h
    · rcases hm with hm | hm <;> simp [← h] at hm
    · rcases mem_encNum h with h | h <;> cases h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases hm with hm | hm <;> simp [encNum, hm]
    · have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
      have hlast := Nat.getLast_digit_ne_zero 2 hn.ne'
      rw [List.getLast?_cons, encNum, List.getLast?_map, List.getLast?_eq_some_getLast hne]
      simp only [Option.map_some, Option.getD_some, ne_eq, Option.some.injEq]
      unfold digitLetter
      simp [hlast]
  · rcases hm with hm | hm <;> simp [hm, isDigit]

theorem seg_encNums (l : List ℕ) : Seg (encNums l) :=
  seg_flatMap fun n _ => seg_digits (Or.inl rfl) n

theorem seg_encAtom (a : Problem.Atom) : Seg (.atom :: encAtom a) :=
  seg_append (seg_digits (Or.inr rfl) a.1) (seg_encNums a.2)

theorem seg_encAtoms (l : List Problem.Atom) : Seg (encAtoms l) :=
  seg_flatMap fun a _ => seg_encAtom a

theorem seg_encCQ (q : Problem.CQ) : Seg (encCQ q) :=
  seg_append (seg_encNums _) (seg_encAtoms _)

theorem seg_encEx (e : Problem.DataExample) : Seg (encEx e) :=
  seg_append (seg_encNums _) (seg_encAtoms _)

theorem seg_encExs {m : Letter} (hm : m = .pos ∨ m = .neg) (l : List Problem.DataExample) :
    Seg (encList m encEx l) :=
  seg_flatMap fun e _ => seg_cons (by rcases hm with hm | hm <;> simp [hm])
    (by rcases hm with hm | hm <;> simp [hm, isDigit]) (seg_encEx e)

theorem posNeg_of_split {p q : List Letter} (hp : Letter.neg ∉ p) (hq : Letter.pos ∉ q) :
    ∀ i j : Fin (p ++ q).length, (p ++ q).get i = .neg → (p ++ q).get j = .pos → j < i := by
  intro i j hi hj
  by_contra hji
  have hji : (i : ℕ) ≤ j := by simpa using hji
  simp only [List.get_eq_getElem] at hi hj
  by_cases hip : (i : ℕ) < p.length
  · rw [List.getElem_append_left hip] at hi
    exact hp (hi ▸ List.getElem_mem hip)
  · have hjp : ¬ (j : ℕ) < p.length := by omega
    rw [List.getElem_append_right (by omega)] at hj
    exact hq (hj ▸ List.getElem_mem _)

theorem wfWord_encInst (x : Problem.Instance) : WFWord (encInst x) := by
  have hbody : Seg (encCQ x.query ++ encList .pos encEx x.pos ++ encList .neg encEx x.neg) :=
    seg_append (seg_append (seg_encCQ _) (seg_encExs (Or.inl rfl) _))
      (seg_encExs (Or.inr rfl) _)
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbody
  have hchain : (encInst x).IsChain (fun a b => ok a b = true) := by
    unfold encInst
    rw [List.isChain_cons]
    refine ⟨fun y hy => ?_, hb1⟩
    have hys : y ≠ .start := fun e => hb2 (e ▸ List.mem_of_head? hy)
    have hyd := hb4 y hy
    cases y <;> simp_all [ok, isDigit]
  refine ⟨fun i => ?_, List.isChain_iff_getElem.mp hchain, fun i hi => ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨_ | k, hk⟩ := i
      · rfl
      · exfalso
        simp only [encInst, List.get_eq_getElem, List.getElem_cons_succ] at h
        exact hb2 (h ▸ List.getElem_mem _)
    · intro h
      simp only [List.get_eq_getElem]
      simp [encInst, h]
  · by_contra hlast
    have hi' : (i : ℕ) = (encInst x).length - 1 := by omega
    have : (encInst x).getLast? = some .d0 := by
      rw [List.getLast?_eq_getElem?]
      simp only [List.get_eq_getElem] at hi
      rw [← hi', List.getElem?_eq_getElem i.2, hi]
    unfold encInst at this
    rw [List.getLast?_cons] at this
    cases hl : (encCQ x.query ++ encList .pos encEx x.pos ++ encList .neg encEx x.neg).getLast?
    · rw [hl] at this; simp at this
    · rw [hl] at this
      simp only [Option.getD_some] at this
      exact hb3 (hl.trans this)
  · have := posNeg_of_split (p := .start :: (encCQ x.query ++ encList .pos encEx x.pos))
      (q := encList .neg encEx x.neg) ?_ ?_
    · rw [show encInst x = Letter.start :: (encCQ x.query ++ encList .pos encEx x.pos) ++
        encList .neg encEx x.neg from (by simp [encInst])]
      exact this
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h
      rcases List.mem_append.mp h with h | h
      · rcases mem_encCQ h with h | h | h | h <;> cases h
      · rcases mem_encList h with h | ⟨a, -, h⟩
        · cases h
        · rcases mem_encEx h with h | h | h | h <;> cases h
    · intro h
      rcases mem_encList h with h | ⟨a, -, h⟩
      · cases h
      · rcases mem_encEx h with h | h | h | h <;> cases h

/-! ## Well-formed words are words of instances -/

theorem split_spec (m : Letter) (w : List Letter) :
    w = (split m w).1 ++ encList m id (split m w).2 ∧ m ∉ (split m w).1 ∧
      ∀ p ∈ (split m w).2, m ∉ p := by
  induction w with
  | nil => simp [split, encList]
  | cons c w ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    by_cases hc : c = m
    · subst hc
      simp only [split, ↓reduceIte, List.nil_append, List.mem_cons, forall_eq_or_imp,
        List.not_mem_nil, not_false_eq_true, true_and]
      refine ⟨?_, ih2, ih3⟩
      simp only [encList, List.flatMap_cons, id, List.cons_append]
      exact congrArg _ ih1
    · simp only [split, hc, ↓reduceIte, List.cons_append, List.mem_cons, not_or]
      exact ⟨congrArg _ ih1, ⟨Ne.symm hc, ih2⟩, ih3⟩

theorem mem_of_mem_split_fst {m : Letter} {w : List Letter} {c : Letter}
    (h : c ∈ (split m w).1) : c ∈ w := by
  rw [(split_spec m w).1]; exact List.mem_append_left _ h

theorem mem_of_mem_split_snd {m : Letter} {w : List Letter} {p : List Letter} {c : Letter}
    (hp : p ∈ (split m w).2) (h : c ∈ p) : c ∈ w := by
  rw [(split_spec m w).1]
  refine List.mem_append_right _ ?_
  simp only [encList, List.mem_flatMap, List.mem_cons, id]
  exact ⟨p, hp, Or.inr h⟩

theorem encList_map {α : Type} (m : Letter) (f : α → List Letter) (g : List Letter → α)
    (t : List (List Letter)) (h : ∀ p ∈ t, f (g p) = p) :
    encList m f (t.map g) = encList m id t := by
  simp only [encList, List.flatMap_map]
  exact List.flatMap_congr fun p hp => by rw [h p hp]; rfl

/-- The letters of a word `a :: u`, followed by a marker, are consecutive letters allowed
by `ok`. -/
def Good (a : Letter) (u : List Letter) : Prop :=
  (a :: (u ++ [.neg])).IsChain fun x y => ok x y = true

/-- The markers that separate the items of lists. -/
def IsMarker (m : Letter) : Prop := m = .num ∨ m = .atom ∨ m = .pos ∨ m = .neg

theorem ok_marker {m : Letter} (hm : IsMarker m) (x : Letter) : ok x m = ok x .neg := by
  rcases hm with rfl | rfl | rfl | rfl <;> cases x <;> rfl

theorem good_append_cons {a m : Letter} (hm : IsMarker m) (h rest : List Letter) :
    Good a (h ++ m :: rest) ↔ Good a h ∧ Good m rest := by
  unfold Good
  have e1 : a :: (h ++ m :: rest ++ [Letter.neg]) = (a :: h) ++ (m :: (rest ++ [.neg])) := by
    simp
  have e2 : a :: (h ++ [Letter.neg]) = (a :: h) ++ [.neg] := by simp
  rw [e1, e2, List.isChain_append, List.isChain_append]
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', ok_marker hm,
    List.IsChain.singleton, true_and]
  tauto

theorem good_split {a m : Letter} (hm : IsMarker m) (t : List (List Letter)) :
    ∀ h, Good a (h ++ encList m id t) → Good a h ∧ ∀ p ∈ t, Good m p := by
  induction t generalizing a with
  | nil => intro h hg; simpa [encList] using hg
  | cons p t ih =>
    intro h hg
    have e : h ++ encList m id (p :: t) = h ++ m :: (p ++ encList m id t) := by
      simp [encList]
    rw [e, good_append_cons hm] at hg
    obtain ⟨h1, h2⟩ := hg
    obtain ⟨h3, h4⟩ := ih p h2
    exact ⟨h1, fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h3
      · exact h4 q hq⟩

theorem good_getLast {a : Letter} {u : List Letter} (hg : Good a u) :
    u.getLast? ≠ some .d0 := by
  intro hl
  obtain ⟨u', rfl⟩ := List.getLast?_eq_some_iff.mp hl
  unfold Good at hg
  have e : a :: (u' ++ [Letter.d0] ++ [.neg]) = (a :: u' ++ [.d0]) ++ [.neg] := by simp
  rw [e, List.isChain_append] at hg
  have := hg.2.2 .d0 (by rw [List.getLast?_append]; simp) .neg (by simp)
  simp [ok, isDigit] at this

/-- The letters that may open a CQ or an example: `start`, `pos`, `neg`. -/
def IsOpener (a : Letter) : Prop := a = .start ∨ a = .pos ∨ a = .neg

theorem good_head {a : Letter} (ha : IsOpener a) {u : List Letter} (hg : Good a u) :
    ∀ c ∈ u.head?, isDigit c = false := by
  intro c hc
  obtain ⟨u', rfl⟩ : ∃ u', u = c :: u' := by
    cases u with
    | nil => simp at hc
    | cons d u' => simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc; exact ⟨u', hc ▸ rfl⟩
  unfold Good at hg
  simp only [List.cons_append, List.isChain_cons_cons] at hg
  have := hg.1
  rcases ha with rfl | rfl | rfl <;> cases c <;> simp_all [ok, isDigit]

theorem encNum_decNum {p : List Letter} (hd : ∀ c ∈ p, isDigit c = true)
    (hl : p.getLast? ≠ some .d0) : encNum (decNum p) = p := by
  have hdig : ∀ c ∈ p, c = .d0 ∨ c = .d1 := fun c hc => by
    have := hd c hc; cases c <;> simp_all [isDigit]
  unfold encNum decNum
  rw [Nat.digits_ofDigits 2 (by norm_num)]
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id p]
    refine List.map_congr_left fun c hc => ?_
    rcases hdig c hc with rfl | rfl <;> rfl
  · intro l hl'
    simp only [List.mem_map] at hl'
    obtain ⟨c, -, rfl⟩ := hl'
    unfold letterDigit; split_ifs <;> norm_num
  · intro hne
    rw [List.getLast_map]
    have hne' : p ≠ [] := by simpa using hne
    have hlast := List.getLast_mem hne'
    rcases hdig _ hlast with h | h
    · exact absurd (by rw [List.getLast?_eq_some_getLast hne', h]) hl
    · simp [h, letterDigit]

theorem encNums_decNums {a : Letter} (ha : IsOpener a) {u : List Letter}
    (hl : ∀ c ∈ u, c = .num ∨ isDigit c = true) (hg : Good a u) :
    encNums (decNums u) = u := by
  obtain ⟨hs1, hs2, hs3⟩ := split_spec .num u
  have hm : IsMarker .num := Or.inl rfl
  rw [hs1] at hg
  obtain ⟨hg1, hg2⟩ := good_split hm _ _ hg
  have h0 : (split .num u).1 = [] := by
    cases hh : (split .num u).1 with
    | nil => rfl
    | cons c h' =>
      exfalso
      rw [hh] at hg1 hs2
      have hcu : c ∈ u := mem_of_mem_split_fst (m := .num) (by rw [hh]; exact List.mem_cons_self ..)
      have hc := good_head ha hg1 c (by simp)
      rcases hl c hcu with e | e
      · exact hs2 (e ▸ List.mem_cons_self ..)
      · rw [hc] at e; exact Bool.false_ne_true e
  have hp : ∀ p ∈ (split .num u).2, encNum (decNum p) = p := fun p hp =>
    encNum_decNum (fun c hc => by
      rcases hl c (mem_of_mem_split_snd hp hc) with e | e
      · exact absurd (e ▸ hc) (hs3 p hp)
      · exact e) (good_getLast (hg2 p hp))
  unfold encNums decNums
  rw [encList_map _ _ _ _ hp]
  conv_rhs => rw [hs1, h0]
  rfl

theorem encAtom_decAtom {u : List Letter} (hl : ∀ c ∈ u, c = .num ∨ isDigit c = true)
    (hg : Good .atom u) : encAtom (decAtom u) = u := by
  obtain ⟨hs1, hs2, hs3⟩ := split_spec .num u
  have hm : IsMarker .num := Or.inl rfl
  rw [hs1] at hg
  obtain ⟨hg1, hg2⟩ := good_split hm _ _ hg
  have hp : ∀ p ∈ (split .num u).2, encNum (decNum p) = p := fun p hp =>
    encNum_decNum (fun c hc => by
      rcases hl c (mem_of_mem_split_snd hp hc) with e | e
      · exact absurd (e ▸ hc) (hs3 p hp)
      · exact e) (good_getLast (hg2 p hp))
  have hh : encNum (decNum (split .num u).1) = (split .num u).1 :=
    encNum_decNum (fun c hc => by
      rcases hl c (mem_of_mem_split_fst hc) with e | e
      · exact absurd (e ▸ hc) hs2
      · exact e) (good_getLast hg1)
  unfold encAtom decAtom encNums
  simp only
  rw [hh, encList_map _ _ _ _ hp]
  exact hs1.symm

theorem body_round_trip {a : Letter} (ha : IsOpener a) {u : List Letter}
    (hl : ∀ c ∈ u, c = .num ∨ c = .atom ∨ isDigit c = true) (hg : Good a u) :
    encCQ (decCQ u) = u ∧ encEx (decEx u) = u := by
  obtain ⟨hs1, hs2, hs3⟩ := split_spec .atom u
  have hm : IsMarker .atom := Or.inr (Or.inl rfl)
  rw [hs1] at hg
  obtain ⟨hg1, hg2⟩ := good_split hm _ _ hg
  have hh : encNums (decNums (split .atom u).1) = (split .atom u).1 :=
    encNums_decNums ha (fun c hc => by
      rcases hl c (mem_of_mem_split_fst hc) with e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ hc) hs2
      · exact Or.inr e) hg1
  have ht : encList .atom encAtom ((split .atom u).2.map decAtom) =
      encList .atom id (split .atom u).2 :=
    encList_map _ _ _ _ fun p hp => encAtom_decAtom (fun c hc => by
      rcases hl c (mem_of_mem_split_snd hp hc) with e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ hc) (hs3 p hp)
      · exact Or.inr e) (hg2 p hp)
  constructor
  · unfold encCQ decCQ encAtoms
    simp only
    rw [hh, ht]; exact hs1.symm
  · unfold encEx decEx encAtoms
    simp only
    rw [hh, ht]; exact hs1.symm

theorem letter_cases (c : Letter) (h1 : c ≠ .start) (h2 : c ≠ .pos) (h3 : c ≠ .neg) :
    c = .num ∨ c = .atom ∨ isDigit c = true := by
  cases c <;> simp_all [isDigit]

/-- A nonempty word satisfying `WFWord` is the word of the instance it is read as. -/
theorem encInst_decInst {w : List Letter} (hw : WFWord w) (hne : w ≠ []) :
    encInst (decInst w) = w := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  obtain ⟨c0, r, rfl⟩ : ∃ c0 r, w = c0 :: r := List.exists_cons_of_ne_nil hne
  have hc0 : c0 = .start := (h1 ⟨0, by simp⟩).mpr rfl
  subst hc0
  have hstart : Letter.start ∉ r := fun hr => by
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hr
    have := (h1 ⟨k + 1, by simp; omega⟩).mp (by simpa using e)
    simp at this
  have hchain : (Letter.start :: r).IsChain fun x y => ok x y = true :=
    List.isChain_iff_getElem.mpr h2
  have hgood : Good .start r := by
    unfold Good
    rw [← List.cons_append, List.isChain_append]
    refine ⟨hchain, List.IsChain.singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rw [List.getLast?_eq_getElem?] at hx
    have hlen : (Letter.start :: r).length - 1 < (Letter.start :: r).length := by simp
    rw [List.getElem?_eq_getElem hlen, Option.mem_def, Option.some.injEq] at hx
    by_cases hd : x = .d0
    · have := h3 ⟨_, hlen⟩ (by simpa [← hx] using hd)
      simp at this
    · cases x <;> simp_all [ok, isDigit]
  have hposneg : ∀ h rest, r = h ++ .neg :: rest → Letter.pos ∉ rest := by
    intro h rest e hp
    obtain ⟨k, hk, ek⟩ := List.getElem_of_mem hp
    have hi : h.length + 1 < (Letter.start :: r).length := by simp [e]
    have hj : h.length + 2 + k < (Letter.start :: r).length := by simp [e]; omega
    have e' : Letter.start :: r = (Letter.start :: h ++ [Letter.neg]) ++ rest := by simp [e]
    have hpos : (Letter.start :: r)[h.length + 2 + k]'hj = .pos := by
      rw [List.getElem_of_eq e', List.getElem_append_right (by simp)]
      convert ek using 2
      simp
    have := h4 ⟨_, hi⟩ ⟨_, hj⟩ (by simp [e]) hpos
    simp [Fin.lt_def] at this
    omega
  obtain ⟨n1, n2, n3⟩ := split_spec .neg r
  obtain ⟨p1, p2, p3⟩ := split_spec .pos (split .neg r).1
  have hmn : IsMarker .neg := Or.inr (Or.inr (Or.inr rfl))
  have hmp : IsMarker .pos := Or.inr (Or.inr (Or.inl rfl))
  have hg := hgood
  rw [n1] at hg
  obtain ⟨hgh, hgt⟩ := good_split hmn _ _ hg
  have hg' := hgh
  rw [p1] at hg'
  obtain ⟨hgh', hgt'⟩ := good_split hmp _ _ hg'
  have hnopos : ∀ p ∈ (split .neg r).2, Letter.pos ∉ p := by
    intro p hp
    cases ht : (split .neg r).2 with
    | nil => rw [ht] at hp; simp at hp
    | cons q t =>
      have e : r = (split .neg r).1 ++ .neg :: (q ++ encList .neg id t) := by
        conv_lhs => rw [n1, ht]
        simp [encList]
      have := hposneg _ _ e
      rw [ht] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact fun hh => this (List.mem_append_left _ hh)
      · refine fun hh => this (List.mem_append_right _ ?_)
        simp only [encList, List.mem_flatMap, List.mem_cons, id]
        exact ⟨p, hp, Or.inr hh⟩
  have memh' : ∀ c ∈ (split .pos (split .neg r).1).1, c ∈ r := fun c hc =>
    mem_of_mem_split_fst (m := .neg) (mem_of_mem_split_fst (m := .pos) hc)
  have memt' : ∀ p ∈ (split .pos (split .neg r).1).2, ∀ c ∈ p, c ∈ r := fun p hp c hc =>
    mem_of_mem_split_fst (m := .neg) (mem_of_mem_split_snd (m := .pos) hp hc)
  have memt'' : ∀ p ∈ (split .pos (split .neg r).1).2, ∀ c ∈ p, c ∈ (split .neg r).1 :=
    fun p hp c hc => mem_of_mem_split_snd (m := .pos) hp hc
  have hq : encCQ (decCQ (split .pos (split .neg r).1).1) = (split .pos (split .neg r).1).1 :=
    (body_round_trip (Or.inl rfl) (fun c hc => letter_cases c
      (fun e => hstart (e ▸ memh' c hc))
      (fun e => p2 (e ▸ hc))
      (fun e => n2 (by subst e; exact mem_of_mem_split_fst (m := .pos) hc))) hgh').1
  have hp : encList .pos encEx ((split .pos (split .neg r).1).2.map decEx) =
      encList .pos id (split .pos (split .neg r).1).2 :=
    encList_map _ _ _ _ fun p hp => (body_round_trip (Or.inr (Or.inl rfl)) (fun c hc =>
      letter_cases c
        (fun e => hstart (e ▸ memt' p hp c hc))
        (fun e => p3 p hp (e ▸ hc))
        (fun e => n2 (e ▸ memt'' p hp c hc))) (hgt' p hp)).2
  have hn : encList .neg encEx ((split .neg r).2.map decEx) = encList .neg id (split .neg r).2 :=
    encList_map _ _ _ _ fun p hp => (body_round_trip (Or.inr (Or.inr rfl)) (fun c hc =>
      letter_cases c
        (fun e => hstart (e ▸ mem_of_mem_split_snd (m := .neg) hp hc))
        (fun e => hnopos p hp (e ▸ hc))
        (fun e => n3 p hp (e ▸ hc))) (hgt p hp)).2
  unfold encInst decInst
  simp only [List.tail_cons]
  rw [hq, hp, hn, ← p1, ← n1]

theorem wfWord_of_wfStr {w : List Letter} (h : WFStr (Word w)) : WFWord w := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, h9⟩ := h
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hi hj => ?_⟩
  · have := h6 (Word.ofFin i)
    rw [word_let, Word.toFin_ofFin] at this
    rw [this]
    constructor
    · intro hy
      by_contra hne
      exact hy (Word.ofFin ⟨0, by omega⟩) ((word_lt _ _).mpr
        (show (0 : ℕ) < i by omega))
    · intro h0 y hy
      have : ((Word.toFin y : Fin w.length) : ℕ) < i := (word_lt _ _).mp hy
      omega
  · have := h7 (Word.ofFin ⟨i, by omega⟩) (Word.ofFin ⟨i + 1, hi⟩)
      ((word_lt _ _).mpr (show i < i + 1 by omega)) (fun z ⟨hz1, hz2⟩ => by
        have a1 : i < ((Word.toFin z : Fin w.length) : ℕ) := (word_lt _ _).mp hz1
        have a2 : ((Word.toFin z : Fin w.length) : ℕ) < i + 1 := (word_lt _ _).mp hz2
        omega) _ _ ((word_let _ _).mpr rfl) ((word_let _ _).mpr rfl)
    simpa [Word.toFin, Word.ofFin] using this
  · obtain ⟨y, hy⟩ := h8 (Word.ofFin i) ((word_let _ _).mpr hi)
    have : (i : ℕ) < ((Word.toFin y : Fin w.length) : ℕ) := (word_lt _ _).mp hy
    have := (Word.toFin y).2
    omega
  · exact (word_lt _ _).mp (h9 (Word.ofFin i) (Word.ofFin j) ((word_let _ _).mpr hi)
      ((word_let _ _).mpr hj))

/-! ## The encoding and the problem -/

/-- The encoding of an instance: the structure of its word `encInst x`, on the positions
`Fin (encInst x).length`. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ x := Fin (encInst x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {_} R := wordRel (encInst x) R
  card_le := ⟨2, 1, fun x => by
    have := (length_encInst x).2
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]
    omega⟩
  le_card := ⟨2, 1, fun x => by
    have := (length_encInst x).1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]
    omega⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-- The encoded structure of an instance is the structure of its word. -/
def univEquiv (x : Problem.Instance) : encoding.Univ x ≃[L] Word (encInst x) where
  toEquiv := Equiv.refl _
  map_fun' f := isEmptyElim f
  map_rel' _ _ := Iff.rfl

/-- The problem on structures: the structure is isomorphic to the encoding of a
yes-instance of ⪯^edit-dist-specialization-existence. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ x : Problem.Instance, Problem.IsYes x ∧ Nonempty (A ≃[L] Word (encInst x))
  iso_invariant e :=
    ⟨fun ⟨x, hx, ⟨f⟩⟩ => ⟨x, hx, ⟨f.comp e.symm⟩⟩, fun ⟨x, hx, ⟨f⟩⟩ => ⟨x, hx, ⟨f.comp e⟩⟩⟩

theorem problem_word (w : List Letter) :
    problem (Word w) ↔ ∃ x, Problem.IsYes x ∧ w = encInst x :=
  ⟨fun ⟨x, hx, ⟨f⟩⟩ => ⟨x, hx, word_eq_of_equiv f⟩,
    fun ⟨x, hx, e⟩ => ⟨x, hx, ⟨e ▸ Language.Equiv.refl L (Word w)⟩⟩⟩

theorem problem_word_encInst (x : Problem.Instance) :
    problem (Word (encInst x)) ↔ Problem.IsYes x := by
  rw [problem_word]
  exact ⟨fun ⟨y, hy, e⟩ => encInst_injective e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem wellFormed_word_encInst (x : Problem.Instance) : wellFormed (Word (encInst x)) :=
  realize_wfSentence.mpr (wfStr_of_wfWord (wfWord_encInst x))

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun x => by
  rw [(wellFormed ⊓ problem).iso_invariant (univEquiv x), DecisionProblem.min_holds,
    problem_word_encInst]
  exact ⟨fun h => ⟨wellFormed_word_encInst x, h⟩, And.right⟩

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation L)

/-- The rank of an element: the number of elements before it. -/
def rank (x : Fin S.card) : ℕ :=
  (Finset.univ.filter fun y => S.relBool ltR ![y, x]).card

/-- All letters. -/
def allLetters : List Letter := [.start, .d0, .d1, .num, .atom, .pos, .neg]

theorem mem_allLetters (c : Letter) : c ∈ allLetters := by cases c <;> simp [allLetters]

/-- The letter at rank `r`: a letter of an element of rank `r` (`start` if none). -/
def letterAt (r : ℕ) : Letter :=
  ((allLetters.find? fun c =>
    decide (∃ x : Fin S.card, rank S x = r ∧ S.relBool (letR c) ![x] = true))).getD .start

/-- The word spelled by the elements in the order of their ranks. -/
def wordOf : List Letter := List.ofFn fun r : Fin S.card => letterAt S r

/-- The ranks are distinct positions of `wordOf S`, and order and letters are read off
them. -/
def rankCheck : Bool :=
  decide (∀ x : Fin S.card, rank S x < S.card) &&
  decide (∀ x y : Fin S.card, rank S x = rank S y → x = y) &&
  decide (∀ v : Fin 2 → Fin S.card, S.relBool ltR v = decide (rank S (v 0) < rank S (v 1))) &&
  decide (∀ (v : Fin 1 → Fin S.card) (c : Letter),
    S.relBool (letR c) v = decide (letterAt S (rank S (v 0)) = c))

/-- The decoder: when the ranks give an isomorphism with the word `wordOf S` and this word
is the word of an instance, that instance; `none` otherwise. -/
def decode : Option Problem.Instance :=
  if rankCheck S && decide (encInst (decInst (wordOf S)) = wordOf S) then
    some (decInst (wordOf S))
  else none

theorem length_wordOf : (wordOf S).length = S.card := by simp [wordOf]

/-- The isomorphism given by the ranks. -/
noncomputable def rankEquiv (h : rankCheck S = true) : Fin S.card ≃[L] Word (wordOf S) := by
  simp only [rankCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  let φ : Fin S.card → Word (wordOf S) := fun x =>
    Word.ofFin ⟨rank S x, by rw [length_wordOf]; exact h1 x⟩
  have hinj : Function.Injective φ := fun x y hxy => by
    apply h2
    have := congrArg (fun a : Word (wordOf S) => (a.toFin : ℕ)) hxy
    exact this
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    change Fintype.card (Fin S.card) = Fintype.card (Fin (wordOf S).length)
    simp [length_wordOf]
  exact
    { toEquiv := Equiv.ofBijective φ hbij
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun {n} R v => by
        change wordRel (wordOf S) R (φ ∘ v) = true ↔ S.relBool R v = true
        cases R with
        | lt =>
          rw [h3 v]
          simp [wordRel, φ, Word.ofFin, Fin.lt_def]
        | letter c =>
          rw [h4 v c]
          simp [wordRel, φ, Word.ofFin, wordOf] }

theorem decode_sound (x : Problem.Instance) (hx : x ∈ decode S) :
    Problem.IsYes x ↔ problem (Fin S.card) := by
  unfold decode at hx
  split at hx
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [problem.iso_invariant (rankEquiv S h.1)]
    have := problem_word_encInst (decInst (wordOf S))
    rw [h.2] at this
    exact this.symm
  · exact absurd hx (by simp)

theorem rankCheck_of_wf (hW : WFStr (Fin S.card)) : rankCheck S = true := by
  obtain ⟨hirr, htr, htot, hsome, hone, -⟩ := hW
  have hlt : ∀ x y : Fin S.card, Lt x y ↔ S.relBool ltR ![x, y] = true := fun _ _ => Iff.rfl
  have hlet : ∀ (c : Letter) (x : Fin S.card), Let c x ↔ S.relBool (letR c) ![x] = true :=
    fun _ _ => Iff.rfl
  have hrank_lt : ∀ x y : Fin S.card, Lt x y → rank S x < rank S y := fun x y hxy => by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · simpa [← hlt] using hxy
      · simpa [← hlt] using hirr x
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hlt] at hz ⊢
      exact htr _ _ _ hz hxy
  have hrank_inj : ∀ x y : Fin S.card, rank S x = rank S y → x = y := fun x y h => by
    rcases htot x y with hxy | hxy | hxy
    · exact absurd h (hrank_lt x y hxy).ne
    · exact hxy
    · exact absurd h (hrank_lt y x hxy).ne'
  have hlt_iff : ∀ x y : Fin S.card, Lt x y ↔ rank S x < rank S y := fun x y => by
    refine ⟨hrank_lt x y, fun h => ?_⟩
    rcases htot x y with hxy | hxy | hxy
    · exact hxy
    · subst hxy; omega
    · have := hrank_lt y x hxy; omega
  have hletterAt : ∀ x : Fin S.card, Let (letterAt S (rank S x)) x := fun x => by
    obtain ⟨c₁, hc₁⟩ := hsome x
    unfold letterAt
    cases hf : allLetters.find? (fun c =>
        decide (∃ x' : Fin S.card, rank S x' = rank S x ∧ S.relBool (letR c) ![x'] = true)) with
    | none =>
      rw [List.find?_eq_none] at hf
      have h' := hf c₁ (mem_allLetters c₁)
      simp only [decide_eq_true_eq, not_exists, not_and] at h'
      exact absurd hc₁ (h' x rfl)
    | some c =>
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      obtain ⟨x', hx', hc⟩ := this
      rw [hrank_inj _ _ hx'] at hc
      exact hc
  simp only [rankCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fun x => ?_, hrank_inj⟩, fun v => ?_⟩, fun v c => ?_⟩
  · calc rank S x < (Finset.univ : Finset (Fin S.card)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨x, Finset.mem_univ _, by simpa [← hlt] using hirr x⟩
      _ = S.card := by simp
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    have := hlt_iff (v 0) (v 1)
    rw [hlt] at this
    by_cases h : rank S (v 0) < rank S (v 1)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, decide_true]
      exact this.mpr h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, decide_false]
      exact Bool.eq_false_iff.mpr fun e => h (this.mp e)
  · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    have h0 := hletterAt (v 0)
    by_cases h : letterAt S (rank S (v 0)) = c
    · simp only [Matrix.cons_val_zero, h, decide_true]
      rw [h] at h0
      exact (hlet c (v 0)).mp h0
    · simp only [Matrix.cons_val_zero, h, decide_false]
      exact Bool.eq_false_iff.mpr fun e => h (hone _ _ _ h0 ((hlet c (v 0)).mpr e))

/-- A nonempty well-formed presentation passes the rank check, and its word is the word
of an instance. -/
theorem decode_wf (hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    rankCheck S = true ∧ encInst (decInst (wordOf S)) = wordOf S := by
  have h := rankCheck_of_wf S (realize_wfSentence.mp hW)
  refine ⟨h, encInst_decInst (wfWord_of_wfStr (realize_wfSentence.mp
    ((wellFormed.iso_invariant (rankEquiv S h)).mp hW))) ?_⟩
  rw [← List.length_pos_iff, length_wordOf]
  exact hpos

theorem decode_total (hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  obtain ⟨h1, h2⟩ := decode_wf S hpos hW
  unfold decode
  simp [h1, h2]

end Decoder

/-- The decoding of well-formed structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

/-- The nonempty finite structures satisfying `wfSentence` are exactly the structures
isomorphic to the encoding of an instance. -/
theorem wellFormed_iff (A : Type) [L.Structure A] [Finite A] [Nonempty A] :
    wellFormed A ↔ ∃ x : Problem.Instance, Nonempty (A ≃[L] encoding.Univ x) := by
  constructor
  · intro hW
    have : Fintype A := Fintype.ofFinite A
    let S := FinPresentation.ofStructure (L := L) A
    let g := FinPresentation.equivOfStructure (L := L) A
    have hW' : wellFormed (Fin S.card) := (wellFormed.iso_invariant g).mp hW
    obtain ⟨h1, h2⟩ := decode_wf S Fintype.card_pos hW'
    refine ⟨decInst (wordOf S), ⟨(univEquiv _).symm.comp ?_⟩⟩
    rw [h2]
    exact (rankEquiv S h1).comp g
  · rintro ⟨x, ⟨f⟩⟩
    exact (wellFormed.iso_invariant ((univEquiv x).comp f)).mpr (wellFormed_word_encInst x)

end Spec

/-- Theorem 5.15, item 2, first sentence, with the closing sentence of the theorem, for
⪯^edit-dist-specialization-existence: the problem is coNExpTime-complete. -/
def MainStatement : Prop := DescriptiveComplexity.coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
