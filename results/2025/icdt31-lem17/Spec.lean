import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.PSpace

/-!
# Boundedness of connected linear monadic plain datalog queries, on finite structures

An instance `(π, G)` of `Problem` is written down as a *word* over a seven-letter
alphabet (`Spec.Letter`), and the word is presented as a finite structure in the
usual way: the universe is the set of positions of the word, `le` is the order of
positions, and one unary predicate per letter marks the positions carrying that
letter.

The word of an instance (`Spec.word`) lists the *tokens* of the program (`Spec.tokens`):
every rule contributes the token `rule p` for the relation symbol `p` of its head,
one token `arg v` for each argument `v` of the head, and then, for each body atom,
a token `body q` for its relation symbol followed by one token `arg v` per argument.
The goal predicate `g` closes the word with the token `goal g`. A token is written as
its marker letter followed by the binary numeral of its number (`Spec.numeral`):
the most significant digit first, with the digits `bit0` and `bit1`, except for the
number `0`, which is written as the single letter `zero`. So every name is written
with exactly `Problem.bits` digits.

* `Spec.L`: the vocabulary (`le`, and one unary symbol per letter);
* `Spec.wfSentence`: the first-order well-formedness condition: `le` is a linear
  order, every position carries exactly one letter, and the word is in the language
  of the words of instances;
* `Spec.problem`: a structure is a yes-instance iff it is isomorphic to the
  structure of a word whose decoded instance (`Spec.parse`) is a yes-instance of
  `Problem.IsYes`;
* `Spec.encoding`, `Spec.faithful`, `Spec.decoding`.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## The alphabet and the vocabulary -/

/-- The letters of the words of instances. `rule`, `body`, `arg` and `goal` are the
*markers* starting a token; `zero`, `bit0` and `bit1` are the *digits* of binary
numerals (`zero` is the numeral of the number `0`, written alone). -/
inductive Letter where
  /-- Starts the token of the relation symbol of a rule head. -/
  | rule
  /-- Starts the token of the relation symbol of a body atom. -/
  | body
  /-- Starts the token of an argument (a variable) of the preceding atom. -/
  | arg
  /-- Starts the token of the goal predicate. -/
  | goal
  /-- The numeral of the number `0`. -/
  | zero
  /-- The binary digit `0` of the numeral of a positive number. -/
  | bit0
  /-- The binary digit `1` of the numeral of a positive number. -/
  | bit1
  deriving DecidableEq, Repr

instance : Fintype Letter :=
  ⟨{.rule, .body, .arg, .goal, .zero, .bit0, .bit1}, by intro x; cases x <;> simp⟩

/-- The digits: `zero`, `bit0` and `bit1`. -/
def Letter.isDigit : Letter → Bool
  | .zero | .bit0 | .bit1 => true
  | _ => false

/-- The relation symbols of the vocabulary: the order `le` of positions, and one unary
symbol per letter. -/
inductive Rel : ℕ → Type
  /-- `le x y`: position `x` comes before position `y`, or is `y`. -/
  | le : Rel 2
  /-- `letter c x`: position `x` carries the letter `c`. -/
  | letter : Letter → Rel 1

/-- The vocabulary of words of instances: no function symbols, and the relation
symbols `Spec.Rel`. -/
def L : Language := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order symbol of `Spec.L`. -/
abbrev leSym : L.Relations 2 := Rel.le

/-- The symbol of `Spec.L` marking the positions that carry the letter `c`. -/
abbrev letSym (c : Letter) : L.Relations 1 := Rel.letter c

/-! ## Words of instances -/

/-- The letter of a binary digit (`0` or `1`). -/
def digitLetter (b : ℕ) : Letter := if b = 0 then .bit0 else .bit1

/-- The binary numeral of a number: the single letter `zero` for `0`, and otherwise
its binary digits, most significant (always `1`) first. -/
def numeral (n : ℕ) : List Letter :=
  if n = 0 then [.zero] else (Nat.digits 2 n).reverse.map digitLetter

/-- The value of a digit letter (`1` for `bit1`, `0` otherwise). -/
def digitVal : Letter → ℕ
  | .bit1 => 1
  | _ => 0

/-- The number read from a list of digit letters, most significant first. -/
def value (l : List Letter) : ℕ := Nat.ofDigits 2 (l.reverse.map digitVal)

/-- A token: a marker letter and a number (a relation symbol, a variable, or the
goal). -/
abbrev Token := Letter × ℕ

/-- The tokens of an atom whose relation symbol is introduced by the marker `m`:
`m p`, followed by `arg v` for each argument `v`, in order. -/
def atomTokens (m : Letter) (a : Problem.Atom) : List Token :=
  (m, a.pred) :: a.args.map fun v => (.arg, v)

/-- The tokens of a rule: those of its head (marker `rule`), then those of each body
atom (marker `body`), in order. -/
def ruleTokens (r : Problem.Rule) : List Token :=
  atomTokens .rule r.head ++ r.body.flatMap (atomTokens .body)

/-- The tokens of an instance: those of its rules, in order, then `goal g`. -/
def tokens (I : Problem.Instance) : List Token :=
  I.rules.flatMap ruleTokens ++ [(.goal, I.goal)]

/-- A token written as letters: its marker, then the numeral of its number. -/
def chunk (t : Token) : List Letter := t.1 :: numeral t.2

/-- The word of an instance: its tokens, written one after the other. -/
def word (I : Problem.Instance) : List Letter := (tokens I).flatMap chunk

/-! ## Reading a word back -/

/-- The token starting at the beginning of a word, if the word starts with a marker:
the marker, paired with the value of the run of digits that follows it. -/
def tokenAt : List Letter → Option Token
  | [] => none
  | c :: w => if c.isDigit then none else some (c, value (w.takeWhile Letter.isDigit))

/-- Splits a word into tokens: one token for each position carrying a marker, namely
the marker paired with the value of the run of digits that follows it (`Spec.tokenAt`
on the suffix of the word starting at that position). Digits before the first marker
give no token. -/
def lex (w : List Letter) : List Token :=
  (List.range w.length).filterMap fun i => tokenAt (w.drop i)

/-- The state of the right-to-left reading of a list of tokens: the arguments read
since the last atom, the body atoms read since the last rule, the rules read, and
the goal. -/
structure PState where
  /-- The arguments of the atom being read. -/
  args : List ℕ
  /-- The body atoms of the rule being read. -/
  body : List Problem.Atom
  /-- The rules read so far. -/
  rules : List Problem.Rule
  /-- The goal predicate. -/
  goal : ℕ

/-- One step of the right-to-left reading of tokens: `arg v` adds an argument,
`body q` closes a body atom, `rule p` closes a rule (with its head and the pending
body atoms), and `goal g` sets the goal and discards everything read after it. -/
def step : Token → PState → PState
  | (.arg, v), s => ⟨v :: s.args, s.body, s.rules, s.goal⟩
  | (.body, q), s => ⟨[], ⟨q, s.args⟩ :: s.body, s.rules, s.goal⟩
  | (.rule, p), s => ⟨[], [], ⟨⟨p, s.args⟩, s.body⟩ :: s.rules, s.goal⟩
  | (.goal, g), _ => ⟨[], [], [], g⟩
  | _, s => s

/-- The instance read from a word: the tokens of the word, read from right to left
by `Spec.step` from the empty state with goal `0`. It is a left inverse of
`Spec.word` (`Spec.parse_word`), and total: a word that is not the word of an
instance is still read as some instance. -/
def parse (w : List Letter) : Problem.Instance :=
  let s := (lex w).foldr step ⟨[], [], [], 0⟩
  ⟨s.rules, s.goal⟩

/-! ### Numerals -/

theorem digitLetter_ne_zero (b : ℕ) : digitLetter b ≠ .zero := by
  unfold digitLetter; split <;> simp

theorem digitLetter_isDigit (b : ℕ) : (digitLetter b).isDigit = true := by
  unfold digitLetter; split <;> rfl

theorem numeral_isDigit (n : ℕ) : ∀ c ∈ numeral n, c.isDigit = true := by
  unfold numeral
  split
  · simp [Letter.isDigit]
  · simp only [List.mem_map, List.mem_reverse]
    rintro c ⟨b, -, rfl⟩
    exact digitLetter_isDigit b

theorem numeral_ne_nil (n : ℕ) : numeral n ≠ [] := by
  unfold numeral
  split
  · simp
  · rename_i h
    simpa using Nat.digits_ne_nil_iff_ne_zero.mpr h

theorem numeral_length (n : ℕ) : (numeral n).length = Problem.bits n := by
  unfold numeral Problem.bits
  split
  · subst_vars; simp
  · rename_i h
    rw [List.length_map, List.length_reverse, Nat.digits_two_eq_bits, List.length_map,
      Nat.size_eq_bits_len]
    have : 0 < Nat.size n := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    omega

theorem value_numeral (n : ℕ) : value (numeral n) = n := by
  unfold numeral value
  split
  · subst_vars; simp [digitVal]
  · simp only [List.map_map, List.map_reverse, List.reverse_reverse]
    have : ∀ b ∈ Nat.digits 2 n, (digitVal ∘ digitLetter) b = b := by
      intro b hb
      have := Nat.digits_lt_base (by norm_num) hb
      unfold digitLetter digitVal
      interval_cases b <;> rfl
    rw [List.map_congr_left this, List.map_id', Nat.ofDigits_digits]

/-! ### Reading back the word of an instance -/

theorem lex_nil : lex [] = [] := rfl

theorem lex_cons (c : Letter) (w : List Letter) :
    lex (c :: w) = (tokenAt (c :: w)).toList ++ lex w := by
  unfold lex
  rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  simp only [List.drop_zero, Function.comp_def, List.drop_succ_cons]
  cases tokenAt (c :: w) <;> rfl

theorem lex_digits_append (ds w : List Letter) (h : ∀ c ∈ ds, c.isDigit = true) :
    lex (ds ++ w) = lex w := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.cons_append, lex_cons, ih h.2]
    simp [tokenAt, h.1]

theorem takeWhile_digits_append (ds w : List Letter) (h : ∀ c ∈ ds, c.isDigit = true)
    (hw : ∀ c ∈ w.head?, c.isDigit = false) : (ds ++ w).takeWhile Letter.isDigit = ds := by
  induction ds with
  | nil =>
    cases w with
    | nil => rfl
    | cons c w => simp [hw c rfl]
  | cons c ds ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [h.1, ih h.2]

theorem lex_flatMap_chunk (ts : List Token) (h : ∀ t ∈ ts, t.1.isDigit = false) :
    lex (ts.flatMap chunk) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.flatMap_cons, chunk, List.cons_append, lex_cons,
      lex_digits_append _ _ (numeral_isDigit t.2), ih h.2]
    have hw : ∀ c ∈ (ts.flatMap chunk).head?, c.isDigit = false := by
      cases ts with
      | nil => simp
      | cons t' ts =>
        intro c hc
        simp only [List.flatMap_cons, chunk, List.cons_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hc
        exact hc ▸ h.2 t' (List.mem_cons_self ..)
    simp [tokenAt, h.1, takeWhile_digits_append _ _ (numeral_isDigit t.2) hw, value_numeral]

theorem foldr_step_args (vs : List ℕ) (s : PState) :
    (vs.map fun v => ((.arg, v) : Token)).foldr step s = ⟨vs ++ s.args, s.body, s.rules, s.goal⟩ := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih, step]

theorem foldr_step_body (as : List Problem.Atom) (B : List Problem.Atom) (R : List Problem.Rule)
    (g : ℕ) : (as.flatMap (atomTokens .body)).foldr step ⟨[], B, R, g⟩ = ⟨[], as ++ B, R, g⟩ := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, atomTokens, List.foldr_cons, foldr_step_args]
    simp [step]

theorem foldr_step_rules (rs : List Problem.Rule) (R : List Problem.Rule) (g : ℕ) :
    (rs.flatMap ruleTokens).foldr step ⟨[], [], R, g⟩ = ⟨[], [], rs ++ R, g⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, ruleTokens, List.foldr_append,
      foldr_step_body, atomTokens, List.foldr_cons, foldr_step_args]
    simp [step]

theorem tokens_marker (I : Problem.Instance) : ∀ t ∈ tokens I, t.1.isDigit = false := by
  intro t ht
  simp only [tokens, ruleTokens, atomTokens, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.mem_map, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨r, -, ⟨rfl | ⟨v, -, rfl⟩⟩ | ⟨a, -, rfl | ⟨v, -, rfl⟩⟩⟩ | rfl <;> rfl

/-- Reading the word of an instance gives the instance back. -/
theorem parse_word (I : Problem.Instance) : parse (word I) = I := by
  rw [parse, word, lex_flatMap_chunk _ (tokens_marker I), tokens, List.foldr_append]
  simp only [List.foldr_cons, step]
  rw [foldr_step_rules]
  simp

/-! ### Sizes -/

theorem one_le_bits (n : ℕ) : 1 ≤ Problem.bits n := le_max_left _ _

theorem sum_flatMap' {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_bits_atomTokens (m : Letter) (a : Problem.Atom) :
    ((atomTokens m a).map fun t => Problem.bits t.2).sum = Problem.atomSize a := by
  simp [atomTokens, Problem.atomSize, Function.comp_def]

theorem sum_bits_ruleTokens (r : Problem.Rule) :
    ((ruleTokens r).map fun t => Problem.bits t.2).sum = Problem.ruleSize r := by
  simp only [ruleTokens, List.map_append, List.sum_append, sum_bits_atomTokens, List.map_flatMap,
    sum_flatMap', Problem.ruleSize]

/-- The size of an instance is the total number of digits of the numerals of its
tokens. -/
theorem size_eq_sum (I : Problem.Instance) :
    Problem.size I = ((tokens I).map fun t => Problem.bits t.2).sum := by
  simp only [tokens, List.map_append, List.sum_append, List.map_flatMap, sum_flatMap',
    sum_bits_ruleTokens, Problem.size]
  simp

theorem length_flatMap_chunk (ts : List Token) :
    (ts.flatMap chunk).length = ts.length + (ts.map fun t => Problem.bits t.2).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, ih, chunk, List.length_cons,
      numeral_length, List.map_cons, List.sum_cons]
    omega

theorem length_le_sum_bits (ts : List Token) :
    ts.length ≤ (ts.map fun t => Problem.bits t.2).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := one_le_bits t.2
    omega

theorem size_le_length_word (I : Problem.Instance) : Problem.size I ≤ (word I).length := by
  rw [word, length_flatMap_chunk, size_eq_sum]
  omega

theorem length_word_le (I : Problem.Instance) : (word I).length ≤ 2 * Problem.size I := by
  rw [word, length_flatMap_chunk, size_eq_sum]
  have := length_le_sum_bits (tokens I)
  omega

/-! ## Words as finite structures -/

/-- The relations of the structure of a word `w` on its positions `Fin w.length`:
`le` is the order of positions and `letter c` holds at the positions carrying `c`. -/
def wordRel (w : List Letter) : ∀ {n}, L.Relations n → (Fin n → Fin w.length) → Bool
  | _, .le, x => decide (x 0 ≤ x 1)
  | _, .letter c, x => decide (w.get (x 0) = c)

/-- The structure of a word, as a concretely presented structure. -/
def wordPres (w : List Letter) : FinPresentation L := ⟨w.length, wordRel w⟩

/-- The encoding of instances: the structure of the word of the instance. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ I := Fin (word I).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I _ R := wordRel (word I) R
  card_le := Encoding.linear_bound (c := 2) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    have := length_word_le I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    have := size_le_length_word I
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ## The well-formedness sentence -/

/-- The allowed successions of letters in the words of instances: a marker is
followed by the first digit of a numeral (`zero` or `bit1`, as numerals have no
leading zero); `zero` is a whole numeral, so it is followed by a marker; `bit0` and
`bit1` are followed by a marker or by `bit0` or `bit1`. -/
def next : Letter → Letter → Bool
  | .rule, d | .body, d | .arg, d | .goal, d => d == .zero || d == .bit1
  | .zero, d => !d.isDigit
  | _, d => d != .zero

/-- The formula “`x` carries a digit”. -/
noncomputable def digitF {α : Type} (x : α) : L.Formula α :=
  fo%[x] (letSym .zero)(x) ∨ (letSym .bit0)(x) ∨ (letSym .bit1)(x)

/-- `le` is a linear order. -/
noncomputable def orderAx : L.Sentence :=
  fo% (∀ x, leSym(x, x)) ∧ (∀ x y, leSym(x, y) ∧ leSym(y, x) → x ≐ y) ∧
    (∀ x y z, leSym(x, y) ∧ leSym(y, z) → leSym(x, z)) ∧ (∀ x y, leSym(x, y) ∨ leSym(y, x))

/-- Every position carries exactly one letter. -/
noncomputable def letterAx : L.Sentence :=
  fo% ∀ x, (⋁ c : Letter, (letSym c)(x)) ∧
    ⋀ p : {p : Letter × Letter // p.1 ≠ p.2}, ¬ ((letSym p.1.1)(x) ∧ (letSym p.1.2)(x))

/-- The first position carries `rule` or `goal`. -/
noncomputable def firstAx : L.Sentence :=
  fo% ∀ x, (∀ y, leSym(x, y)) → (letSym .rule)(x) ∨ (letSym .goal)(x)

/-- The last position carries a digit. -/
noncomputable def lastAx : L.Sentence :=
  fo% ∀ x, (∀ y, leSym(y, x)) → digitF⟨x⟩

/-- Consecutive positions carry letters allowed to follow each other (`Spec.next`). -/
noncomputable def nextAx : L.Sentence :=
  fo% ∀ x y, (leSym(x, y) ∧ ¬ x ≐ y ∧ ∀ z, leSym(x, z) ∧ leSym(z, y) → z ≐ x ∨ z ≐ y) →
    ⋀ p : {p : Letter × Letter // next p.1 p.2 = false}, ¬ ((letSym p.1.1)(x) ∧ (letSym p.1.2)(y))

/-- Some position carries `goal`, and every later position carries a digit. -/
noncomputable def goalAx : L.Sentence :=
  fo% (∃ x, (letSym .goal)(x)) ∧ ∀ x y, (letSym .goal)(x) ∧ leSym(x, y) → x ≐ y ∨ digitF⟨y⟩

/-- **Well-formedness**: the structure is (isomorphic to) the structure of a word
(`Spec.orderAx`, `Spec.letterAx`), and the word is in the language of the words of
instances: it is a sequence of tokens, a marker followed by a numeral without
leading zero, starting with `rule` or `goal` and ending with the only `goal` token
(`Spec.firstAx`, `Spec.lastAx`, `Spec.nextAx`, `Spec.goalAx`). -/
noncomputable def wfSentence : L.Sentence :=
  orderAx ⊓ letterAx ⊓ firstAx ⊓ lastAx ⊓ nextAx ⊓ goalAx

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-! ### Meaning of the sentence -/

section Realize

variable {A : Type} [L.Structure A]

/-- `x` comes before `y`, or is `y`. -/
def Le (x y : A) : Prop := RelMap leSym ![x, y]

/-- `x` carries the letter `c`. -/
def Has (c : Letter) (x : A) : Prop := RelMap (letSym c) ![x]

/-- `x` carries a digit. -/
def IsDig (x : A) : Prop := Has .zero x ∨ Has .bit0 x ∨ Has .bit1 x

variable (A) in
/-- The structure is a word: `Le` is a linear order, and every position carries
exactly one letter. -/
def WordAx : Prop :=
  ((∀ x : A, Le x x) ∧ (∀ x y : A, Le x y ∧ Le y x → x = y) ∧
    (∀ x y z : A, Le x y ∧ Le y z → Le x z) ∧ (∀ x y : A, Le x y ∨ Le y x)) ∧
  (∀ x : A, (∃ c, Has c x) ∧ ∀ p : {p : Letter × Letter // p.1 ≠ p.2}, ¬ (Has p.1.1 x ∧ Has p.1.2 x))

variable (A) in
/-- The word is in the language of the words of instances. -/
def GrammarAx : Prop :=
  (∀ x : A, (∀ y, Le x y) → Has .rule x ∨ Has .goal x) ∧
  (∀ x : A, (∀ y, Le y x) → IsDig x) ∧
  (∀ x y : A, (Le x y ∧ ¬ x = y ∧ ∀ z, Le x z ∧ Le z y → z = x ∨ z = y) →
    ∀ p : {p : Letter × Letter // next p.1 p.2 = false}, ¬ (Has p.1.1 x ∧ Has p.1.2 y)) ∧
  ((∃ x : A, Has .goal x) ∧ ∀ x y : A, Has .goal x ∧ Le x y → x = y ∨ IsDig y)

theorem cons3_two {B : Type} (a b c : B) (f : Fin 0 → B) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → B) 2 = c := rfl

theorem realize_wfSentence : A ⊨ wfSentence ↔ WordAx A ∧ GrammarAx A := by
  simp only [wfSentence, orderAx, letterAx, firstAx, lastAx, nextAx, goalAx, digitF,
    Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁, Formula.realize_not,
    Formula.realize_equal, Formula.realize_sup, Formula.realize_iInf, Formula.realize_iSup,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two,
    WordAx, GrammarAx, Le, Has, IsDig, and_assoc]

end Realize

/-! ### The structure of a word -/

section WordStructure

variable {w : List Letter}

theorem relMap_le_wordPres (v : Fin 2 → Fin (wordPres w).card) :
    RelMap leSym v ↔ v 0 ≤ v 1 := by
  change wordRel w leSym v = true ↔ _
  exact decide_eq_true_iff

theorem relMap_letter_wordPres (c : Letter) (v : Fin 1 → Fin (wordPres w).card) :
    RelMap (letSym c) v ↔ w.get (v 0) = c := by
  change wordRel w (letSym c) v = true ↔ _
  simp [wordRel]

theorem le_wordPres (x y : Fin (wordPres w).card) : Le x y ↔ x ≤ y :=
  relMap_le_wordPres _

theorem has_wordPres (c : Letter) (x : Fin (wordPres w).card) :
    Has c x ↔ w[(x : ℕ)]'(by exact x.isLt) = c :=
  relMap_letter_wordPres c _

theorem isDig_wordPres (x : Fin (wordPres w).card) :
    IsDig x ↔ (w[(x : ℕ)]'(by exact x.isLt)).isDigit = true := by
  simp only [IsDig, has_wordPres]
  cases w[(x : ℕ)]'(by exact x.isLt) <;> simp [Letter.isDigit]

theorem wordAx_wordPres : WordAx (Fin (wordPres w).card) := by
  simp only [WordAx, le_wordPres, has_wordPres]
  refine ⟨⟨fun x => le_refl x, fun x y h => le_antisymm h.1 h.2, fun x y z h => h.1.trans h.2,
    fun x y => le_total x y⟩, fun x => ⟨⟨_, rfl⟩, fun p h => p.2 (h.1.symm.trans h.2)⟩⟩

/-- Two words with isomorphic structures are equal: the structure of a word is
rigid. -/
theorem eq_of_equiv {w' : List Letter} (f : Fin (wordPres w).card ≃[L] Fin (wordPres w').card) :
    w = w' := by
  have hle : ∀ {a b : Fin (wordPres w).card}, f a ≤ f b ↔ a ≤ b := fun {a b} => by
    have := f.map_rel leSym ![a, b]
    rw [relMap_le_wordPres, relMap_le_wordPres] at this
    simpa using this
  let o : Fin w.length ≃o Fin w'.length := ⟨f.toEquiv, hle⟩
  have hval : ∀ a, (f a : ℕ) = a := fun a => Fin.coe_orderIso_apply o a
  have hlen : w.length = w'.length := by
    have := Fintype.card_congr f.toEquiv
    simp only [Fintype.card_fin] at this
    exact this
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have := f.map_rel (letSym w[i]) ![⟨i, h1⟩]
  rw [relMap_letter_wordPres, relMap_letter_wordPres] at this
  have hf : f ⟨i, h1⟩ = ⟨i, h2⟩ := Fin.ext (hval _)
  simp only [Function.comp_apply, Matrix.cons_val_fin_one, hf] at this
  exact (this.mpr rfl).symm

end WordStructure

/-! ## The problem -/

/-- **The problem on finite structures**: the structure is isomorphic to the structure
of a word whose decoded instance is a yes-instance (`Problem.IsYes`), i.e. a
connected linear monadic plain datalog query that is bounded. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ w : List Letter, Nonempty (A ≃[L] Fin (wordPres w).card) ∧ Problem.IsYes (parse w)
  iso_invariant e :=
    ⟨fun ⟨w, ⟨f⟩, h⟩ => ⟨w, ⟨f.comp e.symm⟩, h⟩, fun ⟨w, ⟨f⟩, h⟩ => ⟨w, ⟨f.comp e⟩, h⟩⟩

theorem problem_wordPres (w : List Letter) :
    problem (Fin (wordPres w).card) ↔ Problem.IsYes (parse w) := by
  constructor
  · rintro ⟨w', ⟨f⟩, h⟩
    rwa [eq_of_equiv f]
  · exact fun h => ⟨w, ⟨Language.Equiv.refl L _⟩, h⟩

/-- The encoded structure of an instance is the structure of its word. -/
def encIso (I : Problem.Instance) : encoding.Univ I ≃[L] Fin (wordPres (word I)).card where
  toEquiv := Equiv.refl _
  map_fun' f := isEmptyElim f
  map_rel' _ _ := Iff.rfl

/-! ### Words of instances are well formed -/

theorem next_digit_marker (c d : Letter) (hc : c.isDigit = true) (hd : d.isDigit = false) :
    next c d = true := by
  cases c <;> cases d <;> simp_all [Letter.isDigit, next]

theorem numeral_head (n : ℕ) : ∀ d ∈ (numeral n).head?, d = .zero ∨ d = .bit1 := by
  unfold numeral
  split
  · simp
  · rename_i h
    intro d hd
    right
    have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h
    rw [List.head?_map, List.head?_reverse, List.getLast?_eq_some_getLast hne] at hd
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hd
    rw [← hd, digitLetter, ite_eq_right_iff.mpr (fun h' => absurd h' (Nat.getLast_digit_ne_zero 2 h))]

theorem isChain_numeral (n : ℕ) : List.IsChain (fun a b => next a b = true) (numeral n) := by
  unfold numeral
  split
  · simp
  · have : ∀ c ∈ (Nat.digits 2 n).reverse.map digitLetter, c = .bit0 ∨ c = .bit1 := by
      simp only [List.mem_map, List.mem_reverse]
      rintro c ⟨b, -, rfl⟩
      unfold digitLetter
      split <;> simp
    generalize (Nat.digits 2 n).reverse.map digitLetter = l at this
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at this
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, ih this.2⟩
      have hy' := this.2 y (List.mem_of_mem_head? hy)
      rcases this.1 with rfl | rfl <;> rcases hy' with rfl | rfl <;> rfl

theorem isChain_flatMap_chunk (ts : List Token) (h : ∀ t ∈ ts, t.1.isDigit = false) :
    List.IsChain (fun a b => next a b = true) (ts.flatMap chunk) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.flatMap_cons, List.isChain_append]
    refine ⟨?_, ih h.2, ?_⟩
    · rw [chunk, List.isChain_cons]
      refine ⟨fun y hy => ?_, isChain_numeral _⟩
      have hy := numeral_head _ y hy
      have := h.1
      cases ht : t.1 <;> rcases hy with rfl | rfl <;> simp_all [next, Letter.isDigit]
    · intro x hx y hy
      have hx' : x ∈ numeral t.2 := by
        rw [chunk, List.getLast?_cons, Option.mem_def] at hx
        cases hn : (numeral t.2).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hn) (numeral_ne_nil _)
        | some z =>
          rw [hn] at hx
          simp only [Option.getD_some, Option.some.injEq] at hx
          subst hx
          exact List.mem_of_getLast? hn
      have hy' : y.isDigit = false := by
        cases ts with
        | nil => simp at hy
        | cons t' ts =>
          simp only [List.flatMap_cons, chunk, List.cons_append, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hy
          exact hy ▸ h.2 t' (List.mem_cons_self ..)
      exact next_digit_marker _ _ (numeral_isDigit _ _ hx') hy'

/-- The tokens of the rules carry the markers `rule`, `body` and `arg`. -/
theorem ruleTokens_marker (rs : List Problem.Rule) :
    ∀ t ∈ rs.flatMap ruleTokens, t.1 = .rule ∨ t.1 = .body ∨ t.1 = .arg := by
  intro t ht
  simp only [ruleTokens, atomTokens, List.mem_flatMap, List.mem_append, List.mem_cons,
    List.mem_map] at ht
  rcases ht with ⟨r, -, ⟨rfl | ⟨v, -, rfl⟩⟩ | ⟨a, -, rfl | ⟨v, -, rfl⟩⟩⟩ <;> simp

theorem word_eq (I : Problem.Instance) :
    word I = (I.rules.flatMap ruleTokens).flatMap chunk ++ .goal :: numeral I.goal := by
  simp [word, tokens, chunk]

theorem goal_not_mem_prefix (I : Problem.Instance) :
    Letter.goal ∉ (I.rules.flatMap ruleTokens).flatMap chunk := by
  intro h
  rw [List.mem_flatMap] at h
  obtain ⟨t, ht, hg⟩ := h
  rw [chunk, List.mem_cons] at hg
  rcases hg with hg | hg
  · rcases ruleTokens_marker _ t ht with h | h | h <;> rw [h] at hg <;> cases hg
  · have := numeral_isDigit _ _ hg
    simp [Letter.isDigit] at this

theorem word_first (I : Problem.Instance) (h : 0 < (word I).length) :
    (word I)[0] = .rule ∨ (word I)[0] = .goal := by
  have : (word I).head? = some .rule ∨ (word I).head? = some .goal := by
    cases hr : I.rules with
    | nil => simp [word, tokens, hr, chunk]
    | cons r rs => simp [word, tokens, hr, ruleTokens, atomTokens, chunk]
  rwa [List.head?_eq_getElem?, List.getElem?_eq_getElem h, Option.some.injEq,
    Option.some.injEq] at this

theorem word_last (I : Problem.Instance) (i : ℕ) (h : i + 1 = (word I).length) :
    ((word I)[i]'(by omega)).isDigit = true := by
  have hl : (word I).getLast? = (numeral I.goal).getLast? := by
    rw [word_eq, List.getLast?_append, List.getLast?_cons]
    cases hn : (numeral I.goal).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hn) (numeral_ne_nil _)
    | some z => simp
  have h2 : (word I).getLast? = some ((word I)[i]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]
    have : (word I).length - 1 = i := by omega
    simp only [this]
    exact List.getElem?_eq_getElem _
  rw [h2] at hl
  exact numeral_isDigit _ _ (List.mem_of_getLast? hl.symm)

theorem after_goal (A N : List Letter) (hA : Letter.goal ∉ A) (hN : ∀ c ∈ N, c.isDigit = true)
    (i j : ℕ) (hi : i < (A ++ .goal :: N).length) (hj : j < (A ++ .goal :: N).length) (hij : i ≤ j)
    (hg : (A ++ .goal :: N)[i] = .goal) : i = j ∨ (A ++ .goal :: N)[j].isDigit = true := by
  have hiA : A.length ≤ i := by
    by_contra hlt
    rw [not_le] at hlt
    rw [List.getElem_append_left hlt] at hg
    exact hA (hg ▸ List.getElem_mem hlt)
  by_cases hji : j = i
  · exact Or.inl hji.symm
  · right
    have hlen : (A ++ .goal :: N).length = A.length + 1 + N.length := by
      simp only [List.length_append, List.length_cons]; omega
    rw [List.getElem_append_right (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, j - A.length = k + 1 := ⟨j - A.length - 1, by omega⟩
    simp only [hk, List.getElem_cons_succ]
    exact hN _ (List.getElem_mem _)

theorem word_after_goal (I : Problem.Instance) (i j : ℕ) (hi : i < (word I).length)
    (hj : j < (word I).length) (hij : i ≤ j) (hg : (word I)[i] = .goal) :
    i = j ∨ (word I)[j].isDigit = true := by
  have key : ∀ (w A N : List Letter), w = A ++ .goal :: N → Letter.goal ∉ A →
      (∀ c ∈ N, c.isDigit = true) → ∀ i j (hi : i < w.length) (hj : j < w.length), i ≤ j →
      w[i] = .goal → i = j ∨ w[j].isDigit = true := by
    rintro w A N rfl hA hN i j hi hj hij hg
    exact after_goal A N hA hN i j hi hj hij hg
  exact key _ _ _ (word_eq I) (goal_not_mem_prefix I) (numeral_isDigit _) i j hi hj hij hg

theorem grammarAx_word (I : Problem.Instance) : GrammarAx (Fin (wordPres (word I)).card) := by
  simp only [GrammarAx, le_wordPres, has_wordPres, isDig_wordPres]
  have hpos : 0 < (word I).length := by rw [word_eq]; simp
  have hcard : (wordPres (word I)).card = (word I).length := rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x y hxy p hp => ?_, ⟨?_, fun x y h => ?_⟩⟩
  · have hx0 : (x : ℕ) = 0 := Nat.le_zero.mp (Fin.le_def.mp (hx ⟨0, hpos⟩))
    have := word_first I hpos
    have hx' : x = ⟨0, hpos⟩ := Fin.ext hx0
    subst hx'
    exact this
  · have hx1 : (x : ℕ) + 1 = (word I).length := by
      have h1 := Fin.le_def.mp (hx ⟨(word I).length - 1, by omega⟩)
      have h2 := x.2
      simp only at h1 h2
      omega
    exact word_last I x hx1
  · obtain ⟨hle, hne, hbt⟩ := hxy
    have hlt : (x : ℕ) < y := lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne (Fin.ext h))
    have hz : (x : ℕ) + 1 < (word I).length := by
      have : (y : ℕ) < (word I).length := y.2
      omega
    have hy : (y : ℕ) = x + 1 := by
      rcases hbt ⟨x + 1, hz⟩ ⟨Fin.le_def.mpr (Nat.le_succ _),
        Fin.le_def.mpr (show (x : ℕ) + 1 ≤ y by omega)⟩ with h | h
      · exact absurd (congrArg Fin.val h) (by show ¬ ((x : ℕ) + 1 = x); omega)
      · exact (congrArg Fin.val h).symm
    have hc : next (word I)[(x : ℕ)] (word I)[(x : ℕ) + 1] = true :=
      (isChain_flatMap_chunk _ (tokens_marker I)).getElem x hz
    obtain ⟨hp1, hp2⟩ := hp
    have hy' : y = ⟨x + 1, hz⟩ := Fin.ext hy
    subst hy'
    have e1 : (word I)[(x : ℕ)] = p.1.1 := hp1
    have e2 : (word I)[(x : ℕ) + 1] = p.1.2 := hp2
    rw [e1, e2] at hc
    exact absurd hc (by simp [p.2])
  · obtain ⟨k, hk⟩ := List.mem_iff_get.mp (show Letter.goal ∈ word I by rw [word_eq]; simp)
    exact ⟨k, hk⟩
  · rcases word_after_goal I x y x.2 y.2 (Fin.le_def.mp h.2) h.1 with h' | h'
    · exact Or.inl (Fin.ext h')
    · exact Or.inr h'

theorem wellFormed_word (I : Problem.Instance) : wellFormed (Fin (wordPres (word I)).card) :=
  realize_wfSentence.mpr ⟨wordAx_wordPres, grammarAx_word I⟩

/-- **Faithfulness**: an instance is a yes-instance iff its encoding is a well-formed
yes-instance of `Spec.problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  rw [DecisionProblem.min_holds, wellFormed.iso_invariant (encIso I),
    problem.iso_invariant (encIso I), problem_wordPres, parse_word]
  exact ⟨fun h => ⟨wellFormed_word I, h⟩, And.right⟩

/-! ## Decoding -/

section Decoder

variable (S : FinPresentation L)

/-- The order of a presented structure, as a computation. -/
def leB (x y : Fin S.card) : Bool := S.relBool leSym ![x, y]

/-- The letters of a presented structure, as a computation. -/
def hasB (c : Letter) (x : Fin S.card) : Bool := S.relBool (letSym c) ![x]

/-- The presented structure is a word: `le` is a linear order and every position
carries exactly one letter. -/
def WordAxB : Prop :=
  ((∀ x, leB S x x = true) ∧ (∀ x y, leB S x y = true ∧ leB S y x = true → x = y) ∧
    (∀ x y z, leB S x y = true ∧ leB S y z = true → leB S x z = true) ∧
    (∀ x y, leB S x y = true ∨ leB S y x = true)) ∧
  (∀ x, (∃ c, hasB S c x = true) ∧
    ∀ p : {p : Letter × Letter // p.1 ≠ p.2}, ¬ (hasB S p.1.1 x = true ∧ hasB S p.1.2 x = true))

instance : DecidablePred WordAxB := fun S => by unfold WordAxB; infer_instance

/-- The rank of a position: the number of positions strictly before it. -/
def rank (x : Fin S.card) : ℕ := (Finset.univ.filter fun y => leB S y x = true ∧ y ≠ x).card

/-- All the letters. -/
def allLetters : List Letter := [.rule, .body, .arg, .goal, .zero, .bit0, .bit1]

/-- The letter carried by the position of rank `i`. -/
def letterAt (i : ℕ) : Letter :=
  (allLetters.find? fun c => decide (∃ x, rank S x = i ∧ hasB S c x = true)).getD .goal

/-- The word read off a presented structure: the letters of its positions, by rank. -/
def readWord : List Letter := (List.range S.card).map (letterAt S)

/-- **The decoder**: a presented structure that is a word is decoded as the instance
read from its word (`Spec.parse`); any other structure is junk. -/
def decode : Option Problem.Instance :=
  if WordAxB S then some (parse (readWord S)) else none

variable {S}

theorem wordAxB_iff : WordAxB S ↔ WordAx (Fin S.card) := Iff.rfl

theorem rank_lt_rank (h : WordAxB S) {x y : Fin S.card} (hxy : leB S x y = true) (hne : x ≠ y) :
    rank S x < rank S y := by
  obtain ⟨⟨hr, ha, ht, -⟩, -⟩ := h
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [hxy, hne], by simp⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine ⟨ht z x y ⟨hz.1, hxy⟩, fun hzy => hne (ha x y ⟨hxy, hzy ▸ hz.1⟩)⟩

theorem rank_lt_card (x : Fin S.card) : rank S x < S.card := by
  have : rank S x < (Finset.univ : Finset (Fin S.card)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨x, Finset.mem_univ _, by simp⟩
  simpa using this

theorem rank_injective (h : WordAxB S) : Function.Injective (rank S) := by
  intro x y hxy
  by_contra hne
  rcases h.1.2.2.2 x y with h' | h'
  · exact absurd hxy (Nat.ne_of_lt (rank_lt_rank h h' hne))
  · exact absurd hxy.symm (Nat.ne_of_lt (rank_lt_rank h h' (Ne.symm hne)))

theorem leB_iff (h : WordAxB S) (x y : Fin S.card) : leB S x y = true ↔ rank S x ≤ rank S y := by
  constructor
  · intro hxy
    by_cases hne : x = y
    · rw [hne]
    · exact (rank_lt_rank h hxy hne).le
  · intro hr
    by_contra hn
    rcases h.1.2.2.2 x y with h' | h'
    · exact hn h'
    · have hne : y ≠ x := fun e => hn (e ▸ h.1.1 y)
      exact absurd (rank_lt_rank h h' hne) (not_lt.mpr hr)

theorem letterAt_rank (h : WordAxB S) (x : Fin S.card) (c : Letter) :
    letterAt S (rank S x) = c ↔ hasB S c x = true := by
  obtain ⟨c₀, hc₀⟩ := (h.2 x).1
  have huniq : ∀ d, hasB S d x = true → d = c₀ := fun d hd => by
    by_contra hne
    exact (h.2 x).2 ⟨(d, c₀), hne⟩ ⟨hd, hc₀⟩
  have hp : ∀ d, decide (∃ x', rank S x' = rank S x ∧ hasB S d x' = true) = hasB S d x := by
    intro d
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨x', hx', hd⟩
      rwa [← rank_injective h hx']
    · exact fun hd => ⟨x, rfl, hd⟩
  have hfind : letterAt S (rank S x) = c₀ := by
    unfold letterAt
    simp only [hp]
    have hsome : (allLetters.find? fun d => hasB S d x).isSome := by
      rw [List.find?_isSome]
      exact ⟨c₀, by cases c₀ <;> simp [allLetters], hc₀⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
    rw [hd, Option.getD_some]
    have := List.find?_some hd
    exact huniq d this
  rw [hfind]
  exact ⟨fun e => e ▸ hc₀, fun hc => (huniq c hc).symm⟩

theorem length_readWord : (readWord S).length = S.card := by simp [readWord]

theorem vec2_eta {α : Type} (v : Fin 2 → α) : ![v 0, v 1] = v := by
  funext i; fin_cases i <;> rfl

theorem vec1_eta {α : Type} (v : Fin 1 → α) : ![v 0] = v := by
  funext i; fin_cases i; rfl

/-- The positions of a presented word, sent to their ranks. -/
noncomputable def readEquiv (h : WordAxB S) : Fin S.card ≃ Fin (wordPres (readWord S)).card :=
  Equiv.ofBijective (fun x => ⟨rank S x, by
      change rank S x < (readWord S).length
      rw [length_readWord]; exact rank_lt_card x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y hxy => rank_injective h (congrArg Fin.val hxy), by
        simp only [Fintype.card_fin]; exact length_readWord.symm⟩)

/-- A presented structure that is a word is isomorphic to the structure of the word
read off it. -/
noncomputable def readIso (h : WordAxB S) : Fin S.card ≃[L] Fin (wordPres (readWord S)).card where
  toEquiv := readEquiv h
  map_fun' f := isEmptyElim f
  map_rel' {n} r v := by
    cases r with
    | le =>
      have e := (leB_iff h (v 0) (v 1)).symm
      simp only [leB, vec2_eta] at e
      rw [relMap_le_wordPres]
      exact e
    | letter c =>
      have e := letterAt_rank h (v 0) c
      simp only [hasB, vec1_eta] at e
      have e2 : (readWord S)[rank S (v 0)]'(by rw [length_readWord]; exact rank_lt_card _) =
          letterAt S (rank S (v 0)) := by simp [readWord]
      rw [← e2] at e
      rw [relMap_letter_wordPres]
      exact e

theorem decode_sound (S : FinPresentation L) (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes i ↔ problem (Fin S.card) := by
  unfold decode at hi
  split at hi
  · rename_i h
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    rw [problem.iso_invariant (readIso h), problem_wordPres]
  · simp at hi

theorem decode_total (S : FinPresentation L) (_ : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have h : WordAxB S := (realize_wfSentence.mp hW).1
  simp [decode, h]

end Decoder

/-- **The decoding** of well-formed structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- **Lemma 17**: deciding boundedness of connected linear monadic queries in plain
datalog is PSPACE-hard, on well-formed encodings. -/
def MainStatement : Prop := DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed ⊓ Spec.problem)
