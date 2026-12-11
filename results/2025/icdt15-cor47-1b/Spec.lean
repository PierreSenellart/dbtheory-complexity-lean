import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# ⪯^cod-generalization-existence with a bounded number of examples, on finite structures

The statement of Corollary 4.7(1), second sentence, of ten Cate, Kolaitis, Lutz,
*Query Repairs*, for the problems `Problem.IsYes q` of `Problem.lean`.

An input `(q, E)` is encoded as a word over the finite alphabet `Letter`, and the
word as a finite structure of the vocabulary `lang`: the universe is the set of
positions, `lt` orders them, and one unary predicate per letter tells which
letter each position carries. Relation symbols, variables and values are written
in binary, so the length of the word of an input is exactly `Problem.size` of the
input (`length_ser`).

* `ser` writes an input as a word, and `parse` reads a word back as an input
  (`parse_ser`: `parse (ser i) = i`).
* `word A` is the word of a finite structure `A`, read along the ranks of its
  elements for `lt`; `problem q` holds of `A` when `parse (word A)` is a
  yes-instance of `Problem.IsYes q`.
* `wfSentence q` says that `lt` is a strict linear order and that each element
  carries exactly one letter, i.e., that the structure is a word.
* `encoding q`, `faithful q` and `decoding q` are the encoding, its faithfulness
  for `wellFormed q ⊓ problem q`, and the decoding of presented structures.
* `MainStatement` is the statement of the result.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

namespace Spec

/-! ### The alphabet -/

/-- The letters of the string encoding of an input. -/
inductive Letter where
  /-- Binary digit `0` of a tuple entry (a variable or a value). -/
  | d0
  /-- Binary digit `1` of a tuple entry. -/
  | d1
  /-- Binary digit `0` of a relation symbol. -/
  | s0
  /-- Binary digit `1` of a relation symbol. -/
  | s1
  /-- End of a tuple entry. -/
  | sep
  /-- End of a tuple. -/
  | close
  /-- End of the body of the input query. -/
  | qend
  /-- End of the database of a positive example. -/
  | pend
  /-- End of the database of a negative example. -/
  | nend
  /-- End of the input. -/
  | stop
  deriving DecidableEq, Repr

/-- The index of a letter. -/
def Letter.toNat : Letter → ℕ
  | d0 => 0 | d1 => 1 | s0 => 2 | s1 => 3 | sep => 4
  | close => 5 | qend => 6 | pend => 7 | nend => 8 | stop => 9

theorem Letter.toNat_injective : Function.Injective Letter.toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Letters are ordered by their index; strings of letters are then ordered
lexicographically, which is used to list finite sets in a fixed order. -/
instance : LinearOrder Letter := LinearOrder.lift' Letter.toNat Letter.toNat_injective

/-- All the letters, in order. -/
def allLetters : List Letter :=
  [.d0, .d1, .s0, .s1, .sep, .close, .qend, .pend, .nend, .stop]

theorem mem_allLetters (c : Letter) : c ∈ allLetters := by
  cases c <;> simp [allLetters]

instance : Fintype Letter := ⟨⟨allLetters, by decide⟩, mem_allLetters⟩

/-! ### The vocabulary -/

/-- The relation symbols: one unary predicate per letter, and a binary order. -/
inductive Rel : ℕ → Type where
  /-- `letter c x`: position `x` carries the letter `c`. -/
  | letter : Letter → Rel 1
  /-- `lt x y`: position `x` comes before position `y`. -/
  | lt : Rel 2

/-- The vocabulary of words over `Letter`: an order and one predicate per letter. -/
def lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- The vocabulary, for every value of the fixed part. -/
abbrev L (_ : Problem.Param) : FirstOrder.Language.{0, 0} := lang

instance : lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order symbol, as a symbol of `lang`. -/
abbrev ltSym : lang.Relations 2 := Rel.lt

/-- The predicate of a letter, as a symbol of `lang`. -/
abbrev letterSym (c : Letter) : lang.Relations 1 := Rel.letter c

/-! ### Serialization -/

/-- The binary digits of a number, least significant first; `0` is written
with the single digit `0`. -/
def numDigits (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

/-- The number written by binary digits, least significant first. -/
def ofBits (l : List Bool) : ℕ := l.foldr (fun b n => 2 * n + b.toNat) 0

/-- The letter of a binary digit of a tuple entry. -/
def digE (b : Bool) : Letter := if b then .d1 else .d0

/-- The letter of a binary digit of a relation symbol. -/
def digS (b : Bool) : Letter := if b then .s1 else .s0

/-- A tuple entry: its binary digits, then `sep`. -/
def serEntry (n : ℕ) : List Letter := (numDigits n).map digE ++ [.sep]

/-- A tuple: its entries, then `close`. -/
def serTuple (l : List ℕ) : List Letter := l.flatMap serEntry ++ [.close]

/-- A fact or an atom: the binary digits of its relation symbol, then its tuple. -/
def serFact (f : Problem.Fact) : List Letter := (numDigits f.1).map digS ++ serTuple f.2

/-- A finite set of strings, listed in lexicographic order and concatenated. -/
def serSet (s : Finset (List Letter)) : List Letter := (s.sort (· ≤ ·)).flatten

/-- The letter ending the database of an example: `pend` for a positive one,
`nend` for a negative one. -/
def dbEnd (pol : Bool) : Letter := if pol then .pend else .nend

/-- A data example of polarity `pol`: the facts of its database, then the
letter `dbEnd pol`, then its tuple. -/
def serExample (pol : Bool) (e : Problem.DataExample) : List Letter :=
  serSet (e.1.image serFact) ++ [dbEnd pol] ++ serTuple e.2

/-- The string encoding of an input `(q, E)`: the head of `q`, the atoms of `q`
in order, `qend`, the positive examples, the negative examples, `stop`. -/
def ser (i : Problem.Instance) : List Letter :=
  serTuple i.query.head ++ i.query.body.flatMap serFact ++ [.qend] ++
    serSet (i.pos.image (serExample true)) ++ serSet (i.neg.image (serExample false)) ++
    [.stop]

/-! ### Parsing -/

/-- The part of the input being read. -/
inductive Phase where
  /-- The head of the query. -/
  | head
  /-- The body of the query. -/
  | body
  /-- The database of an example. -/
  | db
  /-- The tuple of a positive example. -/
  | tupP
  /-- The tuple of a negative example. -/
  | tupN
  deriving DecidableEq

/-- The state of the parser. -/
structure St where
  /-- The part of the input being read. -/
  phase : Phase
  /-- The digits read of the current tuple entry. -/
  digs : List Bool
  /-- The digits read of the current relation symbol. -/
  sym : List Bool
  /-- The entries read of the current tuple. -/
  tup : List ℕ
  /-- The atoms read of the query body, or the facts read of the current database. -/
  facts : List Problem.Fact
  /-- The head of the query. -/
  head : List ℕ
  /-- The body of the query. -/
  body : List Problem.Fact
  /-- The positive examples read. -/
  pos : List Problem.DataExample
  /-- The negative examples read. -/
  neg : List Problem.DataExample

/-- One step of the parser, reading one letter. A digit is appended to the
current entry or relation symbol; `sep` ends an entry; `close` ends a tuple,
which is the head of the query (phase `head`), an atom of the body or a fact of
a database (phases `body` and `db`), or the tuple of an example (phases `tupP`
and `tupN`, the database of the example being the set of facts read since the
last example); `qend` ends the body; `pend` and `nend` end the database of a
positive and of a negative example; `stop` is read as nothing. -/
def step (s : St) : Letter → St
  | .d0 => { s with digs := s.digs ++ [false] }
  | .d1 => { s with digs := s.digs ++ [true] }
  | .s0 => { s with sym := s.sym ++ [false] }
  | .s1 => { s with sym := s.sym ++ [true] }
  | .sep => { s with tup := s.tup ++ [ofBits s.digs], digs := [] }
  | .close =>
    match s.phase with
    | .head => { s with phase := .body, head := s.tup, tup := [] }
    | .body | .db => { s with facts := s.facts ++ [(ofBits s.sym, s.tup)], sym := [], tup := [] }
    | .tupP => { s with phase := .db, pos := s.pos ++ [(s.facts.toFinset, s.tup)],
                        facts := [], tup := [] }
    | .tupN => { s with phase := .db, neg := s.neg ++ [(s.facts.toFinset, s.tup)],
                        facts := [], tup := [] }
  | .qend => { s with phase := .db, body := s.facts, facts := [] }
  | .pend => { s with phase := .tupP }
  | .nend => { s with phase := .tupN }
  | .stop => s

/-- The initial state of the parser. -/
def St.init : St := ⟨.head, [], [], [], [], [], [], [], []⟩

/-- The input read from a word by the parser `step`, from the initial state:
the head of the query, its body (in order), and the examples read, as finite
sets. Every word is read: on a word that is not of the form `ser i`, each
letter is read as `step` says in the current phase (`stop` being ignored
wherever it occurs), and what is left unfinished at the end is dropped. -/
def parse (w : List Letter) : Problem.Instance :=
  let s := w.foldl step St.init
  ⟨⟨s.head, s.body⟩, s.pos.toFinset, s.neg.toFinset⟩

/-! ### Reading back an encoded input -/

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [ofBits]
      · rw [Nat.bit0_bits m (by omega)]
        have := ih m (by omega)
        simp only [ofBits, List.foldr_cons] at this ⊢
        rw [this]
        simp
    · rw [Nat.bit1_bits m]
      have := ih m (by omega)
      simp only [ofBits, List.foldr_cons] at this ⊢
      rw [this]
      simp

theorem ofBits_numDigits (n : ℕ) : ofBits (numDigits n) = n := by
  unfold numDigits
  split_ifs with h
  · simp [h, ofBits]
  · exact ofBits_bits n

theorem length_numDigits (n : ℕ) : (numDigits n).length = Problem.bits n := by
  unfold numDigits Problem.bits
  split_ifs with h
  · simp [h]
  · rw [Nat.size_eq_bits_len]
    have := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    rw [max_eq_right this]

theorem foldl_digE (l : List Bool) (s : St) :
    (l.map digE).foldl step s = { s with digs := s.digs ++ l } := by
  induction l generalizing s with
  | nil => cases s; simp
  | cons b l ih => cases b <;> cases s <;> simp [digE, step, ih]

theorem foldl_digS (l : List Bool) (s : St) :
    (l.map digS).foldl step s = { s with sym := s.sym ++ l } := by
  induction l generalizing s with
  | nil => cases s; simp
  | cons b l ih => cases b <;> cases s <;> simp [digS, step, ih]

theorem foldl_serEntry (n : ℕ) (s : St) (hs : s.digs = []) :
    (serEntry n).foldl step s = { s with tup := s.tup ++ [n] } := by
  cases s
  subst hs
  simp [serEntry, foldl_digE, step, ofBits_numDigits]

theorem foldl_entries (l : List ℕ) (s : St) (hs : s.digs = []) :
    (l.flatMap serEntry).foldl step s = { s with tup := s.tup ++ l } := by
  induction l generalizing s with
  | nil => cases s; simp
  | cons n l ih =>
    rw [List.flatMap_cons, List.foldl_append, foldl_serEntry n s hs,
      ih { s with tup := s.tup ++ [n] } hs]
    cases s
    simp

theorem foldl_serFact (f : Problem.Fact) (s : St) (hp : s.phase = .body ∨ s.phase = .db)
    (hd : s.digs = []) (hs : s.sym = []) (ht : s.tup = []) :
    (serFact f).foldl step s = { s with facts := s.facts ++ [f] } := by
  cases s
  simp only at hp hd hs ht
  subst hd hs ht
  simp only [serFact, serTuple, List.foldl_append, foldl_digS]
  rw [foldl_entries _ _ rfl]
  rcases hp with rfl | rfl <;> simp [step, ofBits_numDigits]

theorem foldl_facts (F : List Problem.Fact) (s : St) (hp : s.phase = .body ∨ s.phase = .db)
    (hd : s.digs = []) (hs : s.sym = []) (ht : s.tup = []) :
    (F.flatMap serFact).foldl step s = { s with facts := s.facts ++ F } := by
  induction F generalizing s with
  | nil => cases s; simp
  | cons f F ih =>
    rw [List.flatMap_cons, List.foldl_append, foldl_serFact f s hp hd hs ht,
      ih { s with facts := s.facts ++ [f] } hp hd hs ht]
    cases s
    simp

theorem serFact_injective : Function.Injective serFact := by
  intro f f' h
  have := congrArg (fun w => (w.foldl step { St.init with phase := .body }).facts) h
  simp only at this
  rw [foldl_serFact _ _ (Or.inl rfl) rfl rfl rfl, foldl_serFact _ _ (Or.inl rfl) rfl rfl rfl]
    at this
  simpa [St.init] using this

/-- A finite set listed in lexicographic order of the strings of its elements:
the list of its elements in that order. -/
theorem sort_image_eq_map {α : Type} [DecidableEq α] (g : α → List Letter)
    (hg : Function.Injective g) (I : Finset α) :
    ∃ F : List α, (I.image g).sort (· ≤ ·) = F.map g ∧ F.toFinset = I ∧ F.Nodup := by
  have key : ∀ Ls : List (List Letter), (∀ x ∈ Ls, ∃ a ∈ I, g a = x) →
      ∃ F : List α, Ls = F.map g ∧ ∀ a ∈ F, a ∈ I := by
    intro Ls
    induction Ls with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons x Ls ih =>
      intro h
      obtain ⟨a, ha, rfl⟩ := h x (by simp)
      obtain ⟨F, hF, hFI⟩ := ih (fun y hy => h y (by simp [hy]))
      refine ⟨a :: F, by simp [hF], ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hFI b hb
  obtain ⟨F, hF, hFI⟩ := key _ (fun x hx => by
    rw [Finset.mem_sort] at hx
    simpa using Finset.mem_image.mp hx)
  refine ⟨F, hF, ?_, ?_⟩
  · ext a
    simp only [List.mem_toFinset]
    refine ⟨hFI a, fun ha => ?_⟩
    have : g a ∈ (I.image g).sort (· ≤ ·) :=
      (Finset.mem_sort _).mpr (Finset.mem_image_of_mem g ha)
    rw [hF, List.mem_map] at this
    obtain ⟨b, hb, hba⟩ := this
    rwa [← hg hba]
  · have := Finset.sort_nodup (I.image g) (· ≤ ·)
    rw [hF] at this
    exact List.Nodup.of_map g this

theorem foldl_serExample (pol : Bool) (e : Problem.DataExample) (s : St) (hp : s.phase = .db)
    (hd : s.digs = []) (hs : s.sym = []) (ht : s.tup = []) (hf : s.facts = []) :
    (serExample pol e).foldl step s =
      if pol then { s with pos := s.pos ++ [e] } else { s with neg := s.neg ++ [e] } := by
  obtain ⟨F, hF, hFI, -⟩ := sort_image_eq_map serFact serFact_injective e.1
  cases s
  simp only at hp hd hs ht hf
  subst hp hd hs ht hf
  simp only [serExample, serSet, hF, ← List.flatMap_def, serTuple, List.foldl_append]
  rw [foldl_facts _ _ (Or.inr rfl) rfl rfl rfl]
  cases pol
  · simp only [List.foldl_cons, List.foldl_nil, dbEnd, step]
    rw [foldl_entries _ _ rfl]
    simp [hFI]
  · simp only [List.foldl_cons, List.foldl_nil, dbEnd, step]
    rw [foldl_entries _ _ rfl]
    simp [hFI]

theorem foldl_examples (pol : Bool) (E : List Problem.DataExample) (s : St)
    (hp : s.phase = .db) (hd : s.digs = []) (hs : s.sym = []) (ht : s.tup = [])
    (hf : s.facts = []) :
    (E.flatMap (serExample pol)).foldl step s =
      if pol then { s with pos := s.pos ++ E } else { s with neg := s.neg ++ E } := by
  induction E generalizing s with
  | nil => cases pol <;> cases s <;> simp
  | cons e E ih =>
    rw [List.flatMap_cons, List.foldl_append, foldl_serExample pol e s hp hd hs ht hf]
    cases pol
    · simp only [Bool.false_eq_true, ite_false] at ih ⊢
      rw [ih { s with neg := s.neg ++ [e] } hp hd hs ht hf]
      cases s
      simp
    · simp only [ite_true] at ih ⊢
      rw [ih { s with pos := s.pos ++ [e] } hp hd hs ht hf]
      cases s
      simp

theorem serExample_injective (pol : Bool) : Function.Injective (serExample pol) := by
  intro e e' h
  have := congrArg (fun w => w.foldl step { St.init with phase := .db }) h
  simp only at this
  rw [foldl_serExample pol _ _ rfl rfl rfl rfl rfl, foldl_serExample pol _ _ rfl rfl rfl rfl rfl]
    at this
  cases pol
  · simpa [St.init] using congrArg St.neg this
  · simpa [St.init] using congrArg St.pos this

/-- The input read from the encoding of an input is that input. -/
theorem parse_ser (i : Problem.Instance) : parse (ser i) = i := by
  obtain ⟨⟨hd, bd⟩, pos, neg⟩ := i
  obtain ⟨P, hP, hPI, -⟩ := sort_image_eq_map (serExample true) (serExample_injective true) pos
  obtain ⟨N, hN, hNI, -⟩ :=
    sort_image_eq_map (serExample false) (serExample_injective false) neg
  simp only [parse, ser, serTuple, serSet, hP, hN, ← List.flatMap_def, List.foldl_append]
  rw [foldl_entries _ _ rfl]
  simp only [List.foldl_cons, List.foldl_nil, step, St.init]
  rw [foldl_facts _ _ (Or.inl rfl) rfl rfl rfl]
  rw [foldl_examples true _ _ rfl rfl rfl rfl rfl]
  simp only [ite_true]
  rw [foldl_examples false _ _ rfl rfl rfl rfl rfl]
  simp [hPI, hNI]

/-! ### Length of the encoding -/

theorem length_serSet_image {α : Type} [DecidableEq α] (g : α → List Letter)
    (hg : Function.Injective g) (I : Finset α) :
    (serSet (I.image g)).length = ∑ a ∈ I, (g a).length := by
  obtain ⟨F, hF, hFI, hnd⟩ := sort_image_eq_map g hg I
  rw [serSet, hF, List.length_flatten, List.map_map, ← hFI, List.sum_toFinset _ hnd]
  rfl

theorem length_serTuple (l : List ℕ) : (serTuple l).length = Problem.tupleSize l := by
  simp [serTuple, Problem.tupleSize, List.length_flatMap, serEntry, length_numDigits]

theorem length_serFact (f : Problem.Fact) : (serFact f).length = Problem.factSize f := by
  simp [serFact, Problem.factSize, length_serTuple, length_numDigits]

theorem length_serExample (pol : Bool) (e : Problem.DataExample) :
    (serExample pol e).length = Problem.exampleSize e := by
  simp only [serExample, List.length_append, length_serSet_image _ serFact_injective,
    length_serFact, length_serTuple, Problem.exampleSize, Problem.dbSize, List.length_singleton]

/-- The encoding of an input has exactly the size of the input as its length. -/
theorem length_ser (i : Problem.Instance) : (ser i).length = Problem.size i := by
  simp only [ser, List.length_append, length_serTuple, List.length_flatMap, length_serFact,
    length_serSet_image _ (serExample_injective _), length_serExample, Problem.size,
    Problem.cqSize, List.length_singleton]

/-! ### The word of a finite structure -/

/-- The first letter satisfying `p`, and `stop` if there is none. -/
def letterOf (p : Letter → Prop) [DecidablePred p] : Letter :=
  (allLetters.find? fun c => decide (p c)).getD .stop

theorem letterOf_congr {p p' : Letter → Prop} [DecidablePred p] [DecidablePred p']
    (h : ∀ c, p c ↔ p' c) : letterOf p = letterOf p' := by
  unfold letterOf
  have : (fun c => decide (p c)) = fun c => decide (p' c) :=
    funext fun c => decide_eq_decide.mpr (h c)
  rw [this]

theorem letterOf_eq {p : Letter → Prop} [DecidablePred p] {c₀ : Letter}
    (h : ∀ c, p c ↔ c = c₀) : letterOf p = c₀ := by
  unfold letterOf
  have : (fun c => decide (p c)) = fun c => decide (c = c₀) :=
    funext fun c => decide_eq_decide.mpr (h c)
  rw [this]
  cases c₀ <;> rfl

/-- The rank of `x` for the relation `lt`: the number of elements `y` with `lt y x`. -/
def rank {A : Type} [Fintype A] (lt : A → A → Prop) [DecidableRel lt] (x : A) : ℕ :=
  (Finset.univ.filter fun y => lt y x).card

/-- The word read from a finite set with a relation `lt` and letter predicates
`has`: its `k`-th letter is the first letter carried by an element of rank `k`
(and `stop` if there is none); its length is the number of elements. -/
def wordOf {A : Type} [Fintype A] (lt : A → A → Prop) [DecidableRel lt]
    (has : Letter → A → Prop) [∀ c, DecidablePred (has c)] : List Letter :=
  (List.range (Fintype.card A)).map fun k => letterOf fun c => ∃ x, rank lt x = k ∧ has c x

theorem wordOf_equiv {A B : Type} [iA : Fintype A] [iB : Fintype B]
    {ltA : A → A → Prop} [dA : DecidableRel ltA] {ltB : B → B → Prop} [dB : DecidableRel ltB]
    {hasA : Letter → A → Prop} [hA : ∀ c, DecidablePred (hasA c)]
    {hasB : Letter → B → Prop} [hB : ∀ c, DecidablePred (hasB c)] (u : A ≃ B)
    (hlt : ∀ x y, ltA x y ↔ ltB (u x) (u y)) (hhas : ∀ c x, hasA c x ↔ hasB c (u x)) :
    wordOf ltA hasA = wordOf ltB hasB := by
  have hrank : ∀ x, rank ltA x = rank ltB (u x) := by
    intro x
    unfold rank
    apply Finset.card_bij (fun y _ => u y)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (hlt y x).mp hy
    · intro a _ b _ h
      exact u.injective h
    · intro b hb
      refine ⟨u.symm b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [hlt]
      simpa using hb
  unfold wordOf
  rw [Fintype.card_congr u]
  congr 1
  funext k
  apply letterOf_congr
  intro c
  constructor
  · rintro ⟨x, hx, hc⟩
    exact ⟨u x, by rw [← hrank]; exact hx, (hhas c x).mp hc⟩
  · rintro ⟨y, hy, hc⟩
    refine ⟨u.symm y, ?_, ?_⟩
    · rw [hrank]
      simpa using hy
    · rw [hhas]
      simpa using hc

section Structure

variable {A : Type} [lang.Structure A]

/-- `x` comes before `y`. -/
def Lt (x y : A) : Prop := RelMap ltSym ![x, y]

/-- `x` carries the letter `c`. -/
def Has (c : Letter) (x : A) : Prop := RelMap (letterSym c) ![x]

end Structure

open Classical in
/-- The word of a structure: for a finite structure, the word read along the
ranks of its elements for the order symbol (`wordOf`); for an infinite one, the
empty word. -/
noncomputable def word (A : Type) [lang.Structure A] : List Letter :=
  if _ : Finite A then
    haveI := Fintype.ofFinite A
    wordOf (Lt (A := A)) (Has (A := A))
  else []

theorem word_eq (A : Type) [lang.Structure A] [Fintype A] [DecidableRel (Lt (A := A))]
    [∀ c, DecidablePred (Has (A := A) c)] : word A = wordOf (Lt (A := A)) (Has (A := A)) := by
  unfold word
  simp only [Finite.of_fintype A, ↓reduceDIte]
  exact wordOf_equiv (iA := Fintype.ofFinite A) (dA := fun _ _ => Classical.propDecidable _)
    (hA := fun _ _ => Classical.propDecidable _) (Equiv.refl A) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl)

theorem word_iso {A B : Type} [lang.Structure A] [lang.Structure B] (e : A ≃[lang] B) :
    word A = word B := by
  have hf : Finite A ↔ Finite B :=
    ⟨fun _ => Finite.of_equiv A e.toEquiv, fun _ => Finite.of_equiv B e.toEquiv.symm⟩
  by_cases hA : Finite A
  · have hB := hf.mp hA
    have := Fintype.ofFinite A
    have := Fintype.ofFinite B
    classical
    rw [word_eq A, word_eq B]
    exact wordOf_equiv e.toEquiv (fun x y => relMap_equiv₂ e ltSym x y)
      (fun c x => relMap_equiv₁ e (letterSym c) x)
  · have hB : ¬ Finite B := mt hf.mpr hA
    unfold word
    simp only [hA, hB, ↓reduceDIte]

/-! ### The problem on finite structures -/

/-- ⪯^cod-generalization-existence with at most `q` examples, on structures:
the input read from the word of the structure (`parse (word A)`) is a
yes-instance. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A inst => Problem.IsYes q (parse (@word A inst))
  iso_invariant := fun e => by rw [word_iso e]

/-! ### The encoding -/

/-- The relations of the encoding of an input: position `x` carries the letter
`c` when the `x`-th letter of `ser i` is `c`, and positions are ordered as
numbers. -/
def encRel (i : Problem.Instance) : ∀ {n}, Rel n → (Fin n → Fin (ser i).length) → Bool
  | _, .letter c => fun x => decide ((ser i).get (x 0) = c)
  | _, .lt => fun x => decide (x 0 < x 1)

/-- The encoding of an input: the word `ser i`, as a structure on its positions. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := fun i => Fin (ser i).length
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => encRel i R
  card_le := ⟨1, 1, fun i => by simp [length_ser]⟩
  le_card := ⟨1, 1, fun i => by simp [length_ser]⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

theorem rank_fin {n : ℕ} (x : Fin n) : rank (fun a b : Fin n => a < b) x = x.val := by
  unfold rank
  have : (Finset.univ.filter fun y : Fin n => y < x) = Finset.Iio x := by
    ext y
    simp
  rw [this, Fin.card_Iio]

theorem lt_encoding (q : Problem.Param) (i : Problem.Instance) (x y : (encoding q).Univ i) :
    Lt x y ↔ @LT.lt (Fin (ser i).length) _ x y :=
  decide_eq_true_iff

theorem has_encoding (q : Problem.Param) (i : Problem.Instance) (c : Letter)
    (x : (encoding q).Univ i) : Has c x ↔ (ser i).get x = c :=
  decide_eq_true_iff

/-- The word of the encoding of an input is its string encoding. -/
theorem word_encoding (q : Problem.Param) (i : Problem.Instance) :
    word ((encoding q).Univ i) = ser i := by
  classical
  rw [word_eq]
  rw [wordOf_equiv (A := (encoding q).Univ i) (B := Fin (ser i).length) (Equiv.refl _)
    (ltA := Lt) (hasA := Has) (ltB := fun x y => x < y) (hasB := fun c x => (ser i).get x = c)
    (fun x y => lt_encoding q i x y) (fun c x => has_encoding q i c x)]
  unfold wordOf
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    apply letterOf_eq
    intro c
    simp only [rank_fin]
    constructor
    · rintro ⟨x, hx, hc⟩
      subst hx
      rw [← hc]
      rfl
    · rintro rfl
      exact ⟨⟨k, h2⟩, rfl, rfl⟩

/-! ### Well-formedness -/

/-- Well-formedness: the order symbol is a strict linear order, and every
element carries exactly one letter. The structure is then a word over
`Letter`. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% ∀ x y z,
    ¬ ltSym(x, x) ∧ (ltSym(x, y) ∧ ltSym(y, z) → ltSym(x, z)) ∧
    (ltSym(x, y) ∨ x ≐ y ∨ ltSym(y, x)) ∧
    (⋁ c : Letter, (letterSym c)(x)) ∧
    (⋀ p : {p : Letter × Letter // p.1 ≠ p.2},
      ¬ ((letterSym p.1.1)(x) ∧ (letterSym p.1.2)(x)))

/-- The well-formed structures: those satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence {A : Type} [lang.Structure A] (q : Problem.Param) :
    A ⊨ wfSentence q ↔ ∀ x y z : A, ¬ Lt x x ∧ (Lt x y ∧ Lt y z → Lt x z) ∧
      (Lt x y ∨ x = y ∨ Lt y x) ∧ (∃ c, Has c x) ∧
      ∀ p : {p : Letter × Letter // p.1 ≠ p.2}, ¬ (Has p.1.1 x ∧ Has p.1.2 x) := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_not, Formula.realize_imp, Formula.realize_sup, Formula.realize_iSup,
    Formula.realize_iInf, Formula.realize_rel₂, Formula.realize_rel₁, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Lt, Has]
  constructor
  · intro h x y z
    simpa using h ![x, y, z]
  · intro h i
    exact h (i 0) (i 1) (i 2)

theorem wellFormed_encoding (q : Problem.Param) (i : Problem.Instance) :
    wellFormed q ((encoding q).Univ i) := by
  show _ ⊨ wfSentence q
  rw [realize_wfSentence]
  intro x y z
  simp only [lt_encoding, has_encoding]
  refine ⟨lt_irrefl _, fun h => lt_trans h.1 h.2, ?_, ⟨_, rfl⟩, ?_⟩
  · rcases lt_trichotomy (α := Fin (ser i).length) x y with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro ⟨⟨c, d⟩, hcd⟩ ⟨hc, hd⟩
    exact hcd (hc.symm.trans hd)

/-! ### Faithfulness -/

/-- The encoding is faithful: an input is a yes-instance exactly when its
encoding is a well-formed yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro i
  show Problem.IsYes q i ↔ wellFormed q _ ∧ Problem.IsYes q (parse (word _))
  rw [word_encoding, parse_ser]
  exact ⟨fun h => ⟨wellFormed_encoding q i, h⟩, And.right⟩

/-! ### The decoding -/

/-- The input read from a presented structure: `parse` of the word read along
the ranks of its elements. -/
def decode (S : FinPresentation lang) : Problem.Instance :=
  parse (wordOf (A := Fin S.card) (fun x y => S.relBool ltSym ![x, y] = true)
    (fun c x => S.relBool (letterSym c) ![x] = true))

theorem word_presentation (S : FinPresentation lang) :
    word (Fin S.card) = wordOf (A := Fin S.card) (fun x y => S.relBool ltSym ![x, y] = true)
      (fun c x => S.relBool (letterSym c) ![x] = true) := by
  classical
  rw [word_eq]
  exact wordOf_equiv (Equiv.refl _) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

/-- The decoding of presented structures: every presented structure is read
as the input `decode S`. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec S := some (decode S)
  sound S i hi := by
    obtain rfl := Option.some.inj hi
    show Problem.IsYes q (decode S) ↔ Problem.IsYes q (parse (word (Fin S.card)))
    rw [word_presentation]
    rfl
  total _ _ _ := rfl

end Spec

/-- Corollary 4.7(1), second sentence: for inputs with a bounded number of
examples, ⪯^cod-generalization-existence is coNP-complete. Membership holds
for every bound, and hardness for some bound. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.coNP) ∧
  (∃ q, DescriptiveComplexity.coNP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
