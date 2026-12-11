import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes
import DescriptiveComplexity.Syntax

/-!
# Combined complexity of FC-Datalog model checking, on finite structures

An instance (a program and a word) is written as a word over the finite alphabet `Spec.Sym`,
and this word is presented as a finite structure: its positions, linearly ordered by `lt`,
with one unary predicate per letter of `Spec.Sym`. See `Spec.NOTES.md`.
-/

namespace Spec

open Problem DescriptiveComplexity

/-! ### The alphabet of serialized instances -/

/-- The role of a number in an instance. Each role has its own digits, so that the role of
every symbol of a serialized instance can be read off the symbol itself. -/
inductive Kind where
  /-- the universe variable `u` -/
  | univ
  /-- the name of a relation symbol declared in `R` -/
  | rel
  /-- the output symbol `Ans` -/
  | ans
  /-- the head relation symbol of a rule -/
  | head
  /-- a head argument of a rule -/
  | harg
  /-- the left-hand variable `x` of a pattern equation `x ≐ α` -/
  | eqv
  /-- a terminal symbol of a pattern -/
  | pterm
  /-- a variable of a pattern -/
  | pvar
  /-- the relation symbol of a relation atom -/
  | rsym
  /-- an argument of a relation atom -/
  | rarg
  /-- a letter of the input word -/
  | letter
  deriving DecidableEq, Repr

/-- All kinds. -/
def allKinds : List Kind :=
  [.univ, .rel, .ans, .head, .harg, .eqv, .pterm, .pvar, .rsym, .rarg, .letter]

theorem mem_allKinds (k : Kind) : k ∈ allKinds := by
  cases k <;> decide

instance : Fintype Kind := Fintype.ofList allKinds mem_allKinds

/-- The letters of serialized instances. A number `n` of kind `k` is written in binary, most
significant digit first, as `zero k` if `n = 0`, and otherwise as `one k` (the leading
digit `1`) followed by `bit k b` for each further digit `b`. The arity of a relation symbol is
written in unary, as a run of `tally` letters. -/
inductive Sym where
  /-- the number `0`, of kind `k` -/
  | zero (k : Kind)
  /-- the leading digit `1` of a positive number of kind `k` -/
  | one (k : Kind)
  /-- a non-leading binary digit of a number of kind `k` -/
  | bit (k : Kind) (b : Bool)
  /-- one unit of the arity of a relation symbol -/
  | tally
  deriving DecidableEq, Repr

/-- All letters. -/
def allSyms : List Sym :=
  allKinds.map .zero ++ allKinds.map .one ++ allKinds.map (.bit · false) ++
    allKinds.map (.bit · true) ++ [.tally]

theorem mem_allSyms (c : Sym) : c ∈ allSyms := by
  cases c with
  | zero k => cases k <;> decide
  | one k => cases k <;> decide
  | bit k b => cases k <;> cases b <;> decide
  | tally => decide

instance : Fintype Sym := Fintype.ofList allSyms mem_allSyms

/-! ### The vocabulary -/

/-- The relation symbols of the vocabulary: a binary order `lt` on positions, and one unary
predicate per letter of `Sym`. -/
inductive Rel : ℕ → Type where
  /-- `lt x y`: position `x` comes before position `y` -/
  | lt : Rel 2
  /-- `sym c x`: position `x` carries the letter `c` -/
  | sym (c : Sym) : Rel 1
  deriving DecidableEq

/-- The relational vocabulary of word structures over the alphabet `Sym`. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ### Serialization -/

/-- The binary digits of `n` after the leading one, most significant first (empty for
`n < 2`). -/
def binTail (n : ℕ) : List Bool :=
  (Nat.bits n).reverse.tail

/-- The letters writing the number `n` with kind `k`, in binary. -/
def numSyms (k : Kind) (n : ℕ) : List Sym :=
  if n = 0 then [.zero k] else .one k :: (binTail n).map (.bit k)

/-- A token of a serialized instance: a number with its kind, or one unit of an arity. -/
inductive Tok where
  /-- a number `n` of kind `k` -/
  | num (k : Kind) (n : ℕ)
  /-- one unit of an arity -/
  | tally
  deriving DecidableEq, Repr

/-- The kind of a token (`none` for a tally). -/
def Tok.kind : Tok → Option Kind
  | .num k _ => some k
  | .tally => none

/-- The letters writing a token. -/
def Tok.syms : Tok → List Sym
  | .num k n => numSyms k n
  | .tally => [.tally]

/-- A declaration `(R, k)` of `R`: the name in binary, then the arity in unary. -/
def relToks (p : RelSym × ℕ) : List Tok :=
  .num .rel p.1 :: List.replicate p.2 .tally

/-- A pattern symbol. -/
def psymTok : PSym → Tok
  | .term a => .num .pterm a
  | .var x => .num .pvar x

/-- An atom: `x ≐ α` as `x` followed by the symbols of `α`; `R(y⃗)` as `R` followed by
`y⃗`. -/
def atomToks : Atom → List Tok
  | .eq x α => .num .eqv x :: α.map psymTok
  | .rel R args => .num .rsym R :: args.map (.num .rarg)

/-- A rule: its head symbol, its head arguments, then its body atoms. -/
def ruleToks (ρ : Rule) : List Tok :=
  .num .head ρ.head :: (ρ.headArgs.map (.num .harg) ++ ρ.body.flatMap atomToks)

/-- An instance: `u`, the declarations of `R`, `Ans`, the rules, then the input word. -/
def toks (i : Instance) : List Tok :=
  .num .univ i.program.univ :: (i.program.rels.flatMap relToks ++
    (.num .ans i.program.ans :: (i.program.rules.flatMap ruleToks ++
      i.word.map (.num .letter))))

/-- The serialization of an instance, as a word over `Sym`. -/
def ser (i : Instance) : List Sym :=
  (toks i).flatMap Tok.syms

/-! ### Parsing -/

/-- Splitting a list into groups, each beginning at an element satisfying `p`: the first
component is the part before the first such element, the second the list of groups. -/
def splitAux {α : Type} (p : α → Bool) : List α → List α × List (List α)
  | [] => ([], [])
  | a :: l =>
    let r := splitAux p l
    if p a then ([], (a :: r.1) :: r.2) else (a :: r.1, r.2)

/-- The groups of a list, each beginning at an element satisfying `p`; what comes before the
first such element is dropped. -/
def splitStarts {α : Type} (p : α → Bool) (l : List α) : List (List α) :=
  (splitAux p l).2

/-- Whether a letter begins a token. -/
def Sym.isStart : Sym → Bool
  | .bit _ _ => false
  | _ => true

/-- The kind of a letter (`none` for a tally). -/
def Sym.kind : Sym → Option Kind
  | .zero k => some k
  | .one k => some k
  | .bit k _ => some k
  | .tally => none

/-- The binary digit of a letter. -/
def Sym.digit : Sym → ℕ
  | .bit _ b => b.toNat
  | _ => 0

/-- Reading a group of letters as a token. -/
def decodeTok : List Sym → Tok
  | .zero k :: _ => .num k 0
  | .one k :: rest => .num k (rest.foldl (fun a c => 2 * a + c.digit) 1)
  | _ => .tally

/-- Reading a word as a list of tokens. -/
def tokenize (s : List Sym) : List Tok :=
  (splitStarts Sym.isStart s).map decodeTok

/-- The number of a token (`0` for a tally). -/
def Tok.val : Tok → ℕ
  | .num _ n => n
  | .tally => 0

/-- Whether a token is a number of kind `k`. -/
def Tok.isKind (k : Kind) : Tok → Bool
  | .num k' _ => k' == k
  | .tally => false

/-- The number of the first token of a list (`0` if there is none). -/
def firstVal (ts : List Tok) : ℕ :=
  match ts with
  | t :: _ => t.val
  | [] => 0

/-- The part of the instance a token belongs to. -/
inductive Part where
  | univ | rels | ans | rules | word
  deriving DecidableEq

/-- The part of the instance a token of a given kind belongs to. -/
def Part.ofKind : Option Kind → Part
  | some .univ => .univ
  | some .rel => .rels
  | none => .rels
  | some .ans => .ans
  | some .letter => .word
  | some _ => .rules

/-- Whether a token belongs to the part `p`. -/
def Tok.inPart (p : Part) (t : Tok) : Bool :=
  Part.ofKind t.kind == p

/-- Whether a number of kind `k` belongs to the body of a rule. -/
def Kind.inBody : Kind → Bool
  | .eqv | .pterm | .pvar | .rsym | .rarg => true
  | _ => false

/-- Whether a number of kind `k` begins a body atom. -/
def Kind.atomStart : Kind → Bool
  | .eqv | .rsym => true
  | _ => false

/-- Whether a token belongs to the body of a rule. -/
def Tok.inBody : Tok → Bool
  | .num k _ => k.inBody
  | .tally => false

/-- Whether a token begins a body atom. -/
def Tok.atomStart : Tok → Bool
  | .num k _ => k.atomStart
  | .tally => false

/-- Reading a declaration of `R`. -/
def parseRel (ts : List Tok) : RelSym × ℕ :=
  (firstVal (ts.filter (Tok.isKind .rel)), (ts.filter (· == .tally)).length)

/-- Reading a pattern symbol. -/
def parsePSym (t : Tok) : PSym :=
  if t.isKind .pterm then .term t.val else .var t.val

/-- Reading an atom. -/
def parseAtom (ts : List Tok) : Atom :=
  if (ts.head?.map (Tok.isKind .eqv)).getD false then
    .eq (firstVal (ts.filter (Tok.isKind .eqv)))
      ((ts.filter fun t => t.isKind .pterm || t.isKind .pvar).map parsePSym)
  else
    .rel (firstVal (ts.filter (Tok.isKind .rsym))) ((ts.filter (Tok.isKind .rarg)).map Tok.val)

/-- Reading a rule. -/
def parseRule (ts : List Tok) : Rule where
  head := firstVal (ts.filter (Tok.isKind .head))
  headArgs := (ts.filter (Tok.isKind .harg)).map Tok.val
  body := (splitStarts Tok.atomStart (ts.filter Tok.inBody)).map parseAtom

/-- Reading an instance from a list of tokens. Every list of tokens is read as some
instance; on the serializations of instances, this inverts `toks`. -/
def parseToks (ts : List Tok) : Instance where
  program :=
    { univ := firstVal (ts.filter (Tok.inPart .univ))
      rels := (splitStarts (Tok.isKind .rel) (ts.filter (Tok.inPart .rels))).map parseRel
      ans := firstVal (ts.filter (Tok.inPart .ans))
      rules := (splitStarts (Tok.isKind .head) (ts.filter (Tok.inPart .rules))).map parseRule }
  word := (ts.filter (Tok.inPart .word)).map Tok.val

/-- Reading an instance from a word over `Sym`. -/
def parse (s : List Sym) : Instance :=
  parseToks (tokenize s)


/-! ### Parsing inverts serialization -/

section RoundTrip

theorem binTail_lt (n : ℕ) (h : n < 2) : binTail n = [] := by
  interval_cases n <;> decide

theorem binTail_ge (n : ℕ) (h : 2 ≤ n) : binTail n = binTail (n / 2) ++ [n % 2 == 1] := by
  have hb : n = Nat.bit (n % 2 == 1) (n / 2) := by
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;>
      simp [Nat.bit, h2] <;> omega
  have hbits : n.bits = (n % 2 == 1) :: (n / 2).bits := by
    conv_lhs => rw [hb]
    exact Nat.bits_append_bit _ _ (fun h0 => by omega)
  have hne : (n / 2).bits ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [Nat.size_eq_bits_len] at hl
    have := (Nat.size_pos (n := n / 2)).mpr (by omega)
    simp at hl
    omega
  unfold binTail
  rw [hbits, List.reverse_cons]
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne)
  rw [hl]; rfl

theorem binTail_val (n : ℕ) (hn : 1 ≤ n) :
    (binTail n).foldl (fun a b => 2 * a + b.toNat) 1 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [binTail_lt n h]; simp; omega
    · rw [binTail_ge n h, List.foldl_append, ih (n / 2) (by omega) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem binTail_length (n : ℕ) : (binTail n).length = Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [binTail_lt n h, Nat.log_of_lt h]; rfl
    · rw [binTail_ge n h, List.length_append, ih (n / 2) (by omega),
        Nat.log_of_one_lt_of_le (by norm_num) h]
      rfl

theorem decodeTok_syms (t : Tok) : decodeTok t.syms = t := by
  cases t with
  | num k n =>
    simp only [Tok.syms, numSyms]
    split_ifs with h
    · subst h; rfl
    · simp only [decodeTok, List.foldl_map]
      congr 1
      exact binTail_val n (by omega)
  | tally => rfl

variable {α : Type}

/-- A group for `p`: a nonempty list whose first element, and only it, satisfies `p`. -/
def IsGroup (p : α → Bool) (g : List α) : Prop :=
  ∃ a rest, g = a :: rest ∧ p a = true ∧ ∀ x ∈ rest, p x = false

theorem splitAux_nonstart (p : α → Bool) (rest l : List α) (h : ∀ x ∈ rest, p x = false) :
    splitAux p (rest ++ l) = (rest ++ (splitAux p l).1, (splitAux p l).2) := by
  induction rest with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, splitAux]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h a List.mem_cons_self]
    simp

theorem splitAux_flatten (p : α → Bool) (gs : List (List α)) (h : ∀ g ∈ gs, IsGroup p g) :
    splitAux p gs.flatten = ([], gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨a, rest, rfl, ha, hr⟩ := h g List.mem_cons_self
    rw [List.flatten_cons, List.cons_append, splitAux,
      splitAux_nonstart p rest _ hr, ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    simp [ha]

theorem splitStarts_flatMap {β : Type} (p : α → Bool) (f : β → List α) (xs : List β)
    (h : ∀ x ∈ xs, IsGroup p (f x)) : splitStarts p (xs.flatMap f) = xs.map f := by
  rw [splitStarts, List.flatMap_def, splitAux_flatten]
  simpa using h

theorem tokenize_ser (i : Instance) : tokenize (ser i) = toks i := by
  rw [tokenize, ser, splitStarts_flatMap, List.map_map]
  · conv_rhs => rw [← List.map_id (toks i)]
    exact List.map_congr_left fun t _ => decodeTok_syms t
  · intro t _
    cases t with
    | num k n =>
      simp only [Tok.syms, numSyms]
      split_ifs
      · exact ⟨_, [], rfl, rfl, by simp⟩
      · refine ⟨_, _, rfl, rfl, fun x hx => ?_⟩
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
        rfl
    | tally => exact ⟨_, [], rfl, rfl, by simp⟩

theorem filter_flatMap_nil {β : Type} (p : α → Bool) (f : β → List α) (xs : List β)
    (h : ∀ x ∈ xs, ∀ t ∈ f x, p t = false) : (xs.flatMap f).filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro t ht
  obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp ht
  simp [h x hx t ht]

theorem filter_flatMap_self {β : Type} (p : α → Bool) (f : β → List α) (xs : List β)
    (h : ∀ x ∈ xs, ∀ t ∈ f x, p t = true) : (xs.flatMap f).filter p = xs.flatMap f := by
  rw [List.filter_eq_self]
  intro t ht
  obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp ht
  exact h x hx t ht

theorem kind_relToks (p : RelSym × ℕ) :
    ∀ t ∈ relToks p, t = .tally ∨ ∃ n, t = .num .rel n := by
  intro t ht
  simp only [relToks, List.mem_cons, List.mem_replicate] at ht
  rcases ht with rfl | ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem kind_atomToks (a : Atom) :
    ∀ t ∈ atomToks a, ∃ k n, t = .num k n ∧ k.inBody = true := by
  intro t ht
  cases a with
  | eq x α =>
    simp only [atomToks, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨s, _, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
    · cases s
      · exact ⟨_, _, rfl, rfl⟩
      · exact ⟨_, _, rfl, rfl⟩
  | rel R args =>
    simp only [atomToks, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨s, _, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩

theorem kind_ruleToks (ρ : Rule) :
    ∀ t ∈ ruleToks ρ, ∃ k n, t = .num k n ∧ Part.ofKind (some k) = .rules := by
  intro t ht
  simp only [ruleToks, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨x, _, rfl⟩ | ⟨a, _, ht⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · obtain ⟨k, n, rfl, hk⟩ := kind_atomToks a t ht
    refine ⟨k, n, rfl, ?_⟩
    cases k <;> first | rfl | exact absurd hk (by decide)

@[simp] theorem parsePSym_psymTok (s : PSym) : parsePSym (psymTok s) = s := by
  cases s <;> rfl

theorem parseAtom_atomToks (a : Atom) : parseAtom (atomToks a) = a := by
  cases a with
  | eq x α =>
    have h1 : (α.map psymTok).filter (Tok.isKind .eqv) = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
      cases s <;> simp [psymTok, Tok.isKind]
    have h2 : (α.map psymTok).filter (fun t => t.isKind .pterm || t.isKind .pvar) =
        α.map psymTok := by
      rw [List.filter_eq_self]; intro t ht
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
      cases s <;> rfl
    simp only [parseAtom, atomToks, List.filter_cons, h1, h2, List.head?_cons,
      Option.map_some, Option.getD_some]
    simp [Tok.isKind, firstVal, Tok.val, List.map_map, Function.comp_def]
  | rel R args =>
    have h1 : (args.map (Tok.num .rarg)).filter (Tok.isKind .rsym) = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
      simp [Tok.isKind]
    have h2 : (args.map (Tok.num .rarg)).filter (Tok.isKind .rarg) = args.map (Tok.num .rarg) := by
      rw [List.filter_eq_self]; intro t ht
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
      rfl
    simp only [parseAtom, atomToks, List.filter_cons, h1, h2, List.head?_cons,
      Option.map_some, Option.getD_some]
    simp [Tok.isKind, firstVal, Tok.val, List.map_map, Function.comp_def]

theorem parseRule_ruleToks (ρ : Rule) : parseRule (ruleToks ρ) = ρ := by
  obtain ⟨h, hargs, body⟩ := ρ
  have hb : ∀ k, k = Kind.head ∨ k = .harg →
      (body.flatMap atomToks).filter (Tok.isKind k) = [] := by
    intro k hk
    refine filter_flatMap_nil _ _ _ fun a _ t ht => ?_
    obtain ⟨k', n, rfl, hk'⟩ := kind_atomToks a t ht
    rcases hk with rfl | rfl <;> cases k' <;> first | rfl | exact absurd hk' (by decide)
  have hh : (hargs.map (Tok.num .harg)).filter (Tok.isKind .head) = [] := by
    rw [List.filter_eq_nil_iff]; intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    simp [Tok.isKind]
  have hh' : (hargs.map (Tok.num .harg)).filter Tok.inBody = [] := by
    rw [List.filter_eq_nil_iff]; intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    simp [Tok.inBody, Kind.inBody]
  have ha : (hargs.map (Tok.num .harg)).filter (Tok.isKind .harg) = hargs.map (Tok.num .harg) := by
    rw [List.filter_eq_self]; intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    simp [Tok.isKind]
  have hbb : (body.flatMap atomToks).filter Tok.inBody = body.flatMap atomToks :=
    filter_flatMap_self _ _ _ fun a _ t ht => by
      obtain ⟨k', n, rfl, hk'⟩ := kind_atomToks a t ht
      exact hk'
  have hsplit : splitStarts Tok.atomStart (body.flatMap atomToks) = body.map atomToks := by
    refine splitStarts_flatMap _ _ _ fun a _ => ?_
    cases a with
    | eq x α =>
      refine ⟨_, _, rfl, rfl, fun t ht => ?_⟩
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
      cases s <;> rfl
    | rel R args =>
      refine ⟨_, _, rfl, rfl, fun t ht => ?_⟩
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
      rfl
  simp only [parseRule, ruleToks, List.filter_cons, List.filter_append, hb _ (Or.inl rfl),
    hb _ (Or.inr rfl), hh, hh', ha, hbb]
  simp only [Tok.isKind, Tok.inBody, Kind.inBody, beq_self_eq_true, reduceCtorEq, beq_iff_eq,
    ite_true, ite_false, Bool.false_eq_true, List.append_nil, List.nil_append]
  rw [hsplit]
  simp [firstVal, Tok.val, List.map_map, Function.comp_def, parseAtom_atomToks]

theorem parseToks_toks (i : Instance) : parseToks (toks i) = i := by
  obtain ⟨⟨u, rels, ans, rules⟩, w⟩ := i
  have hrels : ∀ q, q ≠ Part.rels → (rels.flatMap relToks).filter (Tok.inPart q) = [] := by
    intro q hq
    refine filter_flatMap_nil _ _ _ fun p _ t ht => ?_
    rcases kind_relToks p t ht with rfl | ⟨n, rfl⟩ <;>
      simp [Tok.inPart, Tok.kind, Part.ofKind, Ne.symm hq]
  have hrels' : (rels.flatMap relToks).filter (Tok.inPart .rels) = rels.flatMap relToks :=
    filter_flatMap_self _ _ _ fun p _ t ht => by
      rcases kind_relToks p t ht with rfl | ⟨n, rfl⟩ <;> rfl
  have hrules : ∀ q, q ≠ Part.rules → (rules.flatMap ruleToks).filter (Tok.inPart q) = [] := by
    intro q hq
    refine filter_flatMap_nil _ _ _ fun ρ _ t ht => ?_
    obtain ⟨k, n, rfl, hk⟩ := kind_ruleToks ρ t ht
    simp [Tok.inPart, Tok.kind, hk, Ne.symm hq]
  have hrules' : (rules.flatMap ruleToks).filter (Tok.inPart .rules) = rules.flatMap ruleToks :=
    filter_flatMap_self _ _ _ fun ρ _ t ht => by
      obtain ⟨k, n, rfl, hk⟩ := kind_ruleToks ρ t ht
      simp [Tok.inPart, Tok.kind, hk]
  have hword : ∀ q, q ≠ Part.word → (w.map (Tok.num .letter)).filter (Tok.inPart q) = [] := by
    intro q hq
    rw [List.filter_eq_nil_iff]; intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    simp [Tok.inPart, Tok.kind, Part.ofKind, Ne.symm hq]
  have hword' : (w.map (Tok.num .letter)).filter (Tok.inPart .word) = w.map (Tok.num .letter) := by
    rw [List.filter_eq_self]; intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    rfl
  have hsr : splitStarts (Tok.isKind .rel) (rels.flatMap relToks) = rels.map relToks := by
    refine splitStarts_flatMap _ _ _ fun p _ => ⟨_, _, rfl, by simp [Tok.isKind],
      fun t ht => ?_⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
    rfl
  have hsu : splitStarts (Tok.isKind .head) (rules.flatMap ruleToks) = rules.map ruleToks := by
    refine splitStarts_flatMap _ _ _ fun ρ _ => ⟨_, _, rfl, by simp [Tok.isKind],
      fun t ht => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with ⟨_, _, rfl⟩ | ⟨a, _, ht⟩
    · rfl
    · obtain ⟨k, n, rfl, hk⟩ := kind_atomToks a t ht
      cases k <;> first | rfl | exact absurd hk (by decide)
  have hpr : ∀ p : RelSym × ℕ, parseRel (relToks p) = p := by
    rintro ⟨a, k⟩
    simp [parseRel, relToks, Tok.isKind, firstVal, Tok.val]
  simp only [parseToks, toks, List.filter_cons, List.filter_append,
    hrels _ (by decide : Part.univ ≠ .rels), hrels _ (by decide : Part.ans ≠ .rels),
    hrels _ (by decide : Part.rules ≠ .rels), hrels _ (by decide : Part.word ≠ .rels),
    hrules _ (by decide : Part.univ ≠ .rules), hrules _ (by decide : Part.ans ≠ .rules),
    hrules _ (by decide : Part.rels ≠ .rules), hrules _ (by decide : Part.word ≠ .rules),
    hword _ (by decide : Part.univ ≠ .word), hword _ (by decide : Part.ans ≠ .word),
    hword _ (by decide : Part.rels ≠ .word), hword _ (by decide : Part.rules ≠ .word),
    hrels', hrules', hword']
  simp only [Tok.inPart, Tok.kind, Part.ofKind, beq_self_eq_true, reduceCtorEq, beq_iff_eq,
    ite_true, ite_false, List.append_nil, List.nil_append]
  rw [hsr, hsu]
  simp [firstVal, Tok.val, List.map_map, Function.comp_def, hpr, parseRule_ruleToks]

/-- **Parsing inverts serialization.** -/
theorem parse_ser (i : Instance) : parse (ser i) = i := by
  rw [parse, tokenize_ser, parseToks_toks]

end RoundTrip

/-! ### Well-formed words -/

/-- `follow a b`: in a serialized instance, a token of kind `b` may come right after a token
of kind `a` (`none` is a tally). The tokens of an instance come in the order
`u (R k)* Ans (H x* ((x ≐ α) | (R y*))*)* w*`. -/
def follow : Option Kind → Option Kind → Bool
  | some .univ, b => b == some .rel || b == some .ans
  | some .rel, b | none, b => b == none || b == some .rel || b == some .ans
  | some .ans, b => b == some .head || b == some .letter
  | some .head, b | some .harg, b =>
    b == some .harg || b == some .eqv || b == some .rsym || b == some .head || b == some .letter
  | some .eqv, b | some .pterm, b | some .pvar, b =>
    b == some .pterm || b == some .pvar || b == some .eqv || b == some .rsym ||
      b == some .head || b == some .letter
  | some .rsym, b | some .rarg, b =>
    b == some .rarg || b == some .eqv || b == some .rsym || b == some .head || b == some .letter
  | some .letter, b => b == some .letter

/-- A serialized instance may end with a token of kind `a`: anything from `Ans` on. -/
def endOK : Option Kind → Bool
  | some .univ | some .rel | none => false
  | _ => true

/-- `cont c d`: the letter `d` continues the number whose last letter so far is `c`. -/
def cont : Sym → Sym → Bool
  | .one k, .bit k' _ => k == k'
  | .bit k _, .bit k' _ => k == k'
  | _, _ => false

/-- `c.next d`: the letter `d` may come right after the letter `c` in a serialized instance:
either `d` continues the number of `c`, or `d` begins a new token whose kind may follow that
of the token of `c`. -/
def Sym.next (c d : Sym) : Bool :=
  cont c d || (d.isStart && follow c.kind d.kind)

/-- A serialized instance may begin with the letter `c`: the first letter of `u`. -/
def Sym.first (c : Sym) : Bool :=
  c.isStart && c.kind == some .univ

/-- A serialized instance may end with the letter `c`. -/
def Sym.last (c : Sym) : Bool :=
  endOK c.kind

/-- The well-formed words: nonempty, beginning with a letter allowed first, ending with a
letter allowed last, and such that each letter may follow the one before it. -/
def LocalOK (s : List Sym) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s.head?, c.first = true) ∧ (∀ c ∈ s.getLast?, c.last = true) ∧
    s.IsChain (fun c d => c.next d = true)

section LocalOKSer

/-- Running the token automaton: the kind of the last token if every token may follow the one
before it. -/
def run : Option Kind → List Tok → Option (Option Kind)
  | a, [] => some a
  | a, t :: l => if follow a t.kind then run t.kind l else none

theorem run_append (a : Option Kind) (l₁ l₂ : List Tok) :
    run a (l₁ ++ l₂) = (run a l₁).bind (fun b => run b l₂) := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons t l ih =>
    simp only [List.cons_append, run]
    split_ifs
    · exact ih _
    · rfl

theorem run_cons (a : Option Kind) (t : Tok) (l : List Tok) (h : follow a t.kind = true) :
    run a (t :: l) = run t.kind l := by
  simp [run, h]

theorem run_cons_num (a : Option Kind) (k : Kind) (n : ℕ) (l : List Tok)
    (h : follow a (some k) = true) : run a (.num k n :: l) = run (some k) l := by
  simp [run, Tok.kind, h]

theorem bimp {S S' : Option Kind → Bool} (h : ∀ a, S a = true → S' a = true) (a : Option Kind)
    (ha : S a = true) : S' a = true :=
  h a ha

theorem run_spec (t₀ : Tok) (l : List Tok) (b : Option Kind) (h : run t₀.kind l = some b) :
    (t₀ :: l).IsChain (fun t u => follow t.kind u.kind = true) ∧
      ∀ t ∈ (t₀ :: l).getLast?, t.kind = b := by
  induction l generalizing t₀ with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst h
    simp
  | cons t l ih =>
    simp only [run] at h
    split_ifs at h with hf
    obtain ⟨h1, h2⟩ := ih t h
    refine ⟨List.IsChain.cons_cons hf h1, ?_⟩
    simpa [List.getLast?_cons] using h2

theorem run_all (S T : Option Kind → Bool) (hST : ∀ a b, S a = true → T b = true → follow a b = true)
    (hTS : ∀ b, T b = true → S b = true) :
    ∀ l : List Tok, (∀ t ∈ l, T t.kind = true) → ∀ a, S a = true →
      ∃ b, run a l = some b ∧ S b = true := by
  intro l hl
  induction l with
  | nil => exact fun a ha => ⟨a, rfl, ha⟩
  | cons t l ih =>
    intro a ha
    have ht := hl t List.mem_cons_self
    rw [run_cons a t l (hST a _ ha ht)]
    exact ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) _ (hTS _ ht)

theorem run_flatMap {β : Type} (S : Option Kind → Bool) (f : β → List Tok) (xs : List β)
    (h : ∀ x ∈ xs, ∀ a, S a = true → ∃ b, run a (f x) = some b ∧ S b = true) :
    ∀ a, S a = true → ∃ b, run a (xs.flatMap f) = some b ∧ S b = true := by
  induction xs with
  | nil => exact fun a ha => ⟨a, rfl, ha⟩
  | cons x xs ih =>
    intro a ha
    obtain ⟨b, hb, hSb⟩ := h x List.mem_cons_self a ha
    rw [List.flatMap_cons, run_append, hb, Option.bind_some]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) b hSb

/-- States before or inside the declarations of `R`. -/
def SR (a : Option Kind) : Bool := a == some .univ || a == some .rel || a == none
/-- States inside one declaration of `R`. -/
def SRT (a : Option Kind) : Bool := a == some .rel || a == none
/-- States before or between rules. -/
def SB (a : Option Kind) : Bool := endOK a && a != some .letter
/-- States inside the head of a rule. -/
def SH (a : Option Kind) : Bool := a == some .head || a == some .harg
/-- States inside the body of a rule. -/
def SA (a : Option Kind) : Bool := SB a && a != some .ans
/-- States inside a pattern equation. -/
def SE (a : Option Kind) : Bool := a == some .eqv || a == some .pterm || a == some .pvar
/-- States inside a relation atom. -/
def SQ (a : Option Kind) : Bool := a == some .rsym || a == some .rarg

theorem run_toks (i : Instance) :
    ∃ b, run (some .univ) ((toks i).tail) = some b ∧ endOK b = true := by
  obtain ⟨⟨u, rels, ans, rules⟩, w⟩ := i
  simp only [toks, List.tail_cons]
  -- the declarations of `R`
  obtain ⟨b₁, h₁, hS₁⟩ := run_flatMap SR relToks rels (fun p _ a ha => by
      rw [relToks, run_cons_num a .rel _ _
        (@bimp SR (fun a => follow a (some .rel)) (by decide) a ha)]
      obtain ⟨b, hb, hSb⟩ := run_all SRT (fun a => a == none)
        (by decide) (by decide) (List.replicate p.2 Tok.tally) (fun t ht => by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht; rfl) (some .rel) rfl
      exact ⟨b, hb, @bimp SRT SR (by decide) b hSb⟩) (some .univ) rfl
  rw [run_append, h₁, Option.bind_some,
    run_cons_num b₁ .ans _ _ (@bimp SR (fun a => follow a (some .ans)) (by decide) b₁ hS₁)]
  -- the rules
  obtain ⟨b₂, h₂, hS₂⟩ := run_flatMap SB ruleToks rules (fun ρ _ a ha => by
    rw [ruleToks, run_cons_num a .head _ _
      (@bimp SB (fun a => follow a (some .head)) (by decide) a ha), run_append]
    obtain ⟨b, hb, hSb⟩ := run_all SH (fun a => a == some .harg) (by decide) (by decide)
      (ρ.headArgs.map (Tok.num .harg))
      (fun t ht => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; rfl) (some .head) rfl
    rw [hb, Option.bind_some]
    obtain ⟨b', hb', hSb'⟩ := run_flatMap SA atomToks ρ.body (fun at_ _ a ha => by
      cases at_ with
      | eq x α =>
        rw [atomToks, run_cons_num a .eqv _ _
          (@bimp SA (fun a => follow a (some .eqv)) (by decide) a ha)]
        obtain ⟨b, hb, hSb⟩ := run_all SE (fun a => a == some .pterm || a == some .pvar)
          (by decide) (by decide) (α.map psymTok) (fun t ht => by
            obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
            cases s <;> rfl) (some .eqv) rfl
        exact ⟨b, hb, @bimp SE SA (by decide) b hSb⟩
      | rel R args =>
        rw [atomToks, run_cons_num a .rsym _ _
          (@bimp SA (fun a => follow a (some .rsym)) (by decide) a ha)]
        obtain ⟨b, hb, hSb⟩ := run_all SQ (fun a => a == some .rarg) (by decide) (by decide)
          (args.map (Tok.num .rarg))
          (fun t ht => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; rfl) (some .rsym) rfl
        exact ⟨b, hb, @bimp SQ SA (by decide) b hSb⟩) b (@bimp SH SA (by decide) b hSb)
    exact ⟨b', hb', @bimp SA SB (by decide) b' hSb'⟩) (some .ans) rfl
  rw [run_append, h₂, Option.bind_some]
  -- the word
  exact run_all endOK (fun a => a == some .letter) (by decide) (by decide)
    (w.map (Tok.num .letter)) (fun t ht => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; rfl) b₂
    (@bimp SB endOK (by decide) b₂ hS₂)

theorem syms_ne_nil (t : Tok) : t.syms ≠ [] := by
  cases t with
  | num k n => simp only [Tok.syms, numSyms]; split_ifs <;> simp
  | tally => simp [Tok.syms]

theorem kind_of_mem_syms (t : Tok) : ∀ c ∈ t.syms, c.kind = t.kind := by
  cases t with
  | num k n =>
    simp only [Tok.syms, numSyms]
    split_ifs
    · simp [Sym.kind, Tok.kind]
    · intro c hc
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨b, _, rfl⟩ <;> rfl
  | tally => simp [Tok.syms, Sym.kind, Tok.kind]

theorem isStart_head_syms (t : Tok) : ∀ c ∈ t.syms.head?, c.isStart = true := by
  cases t with
  | num k n =>
    simp only [Tok.syms, numSyms]
    split_ifs <;> simp [Sym.isStart]
  | tally => simp [Tok.syms, Sym.isStart]

theorem isChain_bits (k : Kind) (l : List Bool) :
    ∀ c : Sym, (∀ b, c.next (.bit k b) = true) →
      (c :: l.map (.bit k)).IsChain (fun c d => c.next d = true) := by
  induction l with
  | nil => intro c _; exact List.isChain_singleton c
  | cons b l ih =>
    intro c hc
    refine List.IsChain.cons_cons (hc b) (ih _ fun b' => ?_)
    simp [Sym.next, cont]

theorem isChain_syms (t : Tok) : t.syms.IsChain (fun c d => c.next d = true) := by
  cases t with
  | num k n =>
    simp only [Tok.syms, numSyms]
    split_ifs
    · exact List.isChain_singleton _
    · exact isChain_bits k _ _ fun b => by simp [Sym.next, cont]
  | tally => exact List.isChain_singleton _

theorem getLast?_flatMap_mem {β : Type} (f : β → List Sym) (hf : ∀ x, f x ≠ []) :
    ∀ (l : List β), ∀ c ∈ (l.flatMap f).getLast?, ∃ t ∈ l.getLast?, c ∈ f t := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro c hc
    rw [List.flatMap_cons, List.getLast?_append] at hc
    rcases l with _ | ⟨y, l⟩
    · simp only [List.flatMap_nil, List.getLast?_nil, Option.none_or] at hc
      exact ⟨x, by simp, List.mem_of_getLast? hc⟩
    · have hne : (List.flatMap f (y :: l)) ≠ [] := by
        simp only [List.flatMap_cons]
        exact fun h => hf y (List.append_eq_nil_iff.mp h).1
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hne)
      rw [hd, Option.some_or] at hc
      obtain ⟨t, ht, hct⟩ := ih c (by rw [hd]; exact hc)
      refine ⟨t, ?_, hct⟩
      rw [List.getLast?_cons_cons]
      exact ht

/-- **Every serialized instance is a well-formed word.** -/
theorem localOK_ser (i : Instance) : LocalOK (ser i) := by
  obtain ⟨b, hrun, hend⟩ := run_toks i
  have htoks : toks i = .num .univ i.program.univ :: (toks i).tail := rfl
  obtain ⟨hchain, hlast⟩ := run_spec (.num .univ i.program.univ) _ b hrun
  rw [← htoks] at hchain hlast
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ser, htoks, List.flatMap_cons]
    exact fun h => syms_ne_nil _ (List.append_eq_nil_iff.mp h).1
  · intro c hc
    rw [ser, htoks, List.flatMap_cons, List.head?_append] at hc
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp
      (mt List.head?_eq_none_iff.mp (syms_ne_nil (.num .univ i.program.univ)))
    rw [hd, Option.some_or, Option.mem_def, Option.some.injEq] at hc
    subst hc
    have h1 := isStart_head_syms (.num .univ i.program.univ) d hd
    have h2 := kind_of_mem_syms (.num .univ i.program.univ) d (List.mem_of_head? hd)
    simp [Sym.first, h1, h2, Tok.kind]
  · intro c hc
    obtain ⟨t, ht, hct⟩ := getLast?_flatMap_mem Tok.syms syms_ne_nil _ c hc
    rw [htoks] at ht
    simp only [Sym.last, kind_of_mem_syms t c hct, hlast t ht, hend]
  · rw [ser, List.flatMap_def, List.isChain_flatten (by simpa using fun t _ => syms_ne_nil t)]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
      exact isChain_syms t
    · rw [List.isChain_map]
      refine hchain.imp fun t u htu x hx y hy => ?_
      have hxk := kind_of_mem_syms t x (List.mem_of_getLast? hx)
      have hyk := kind_of_mem_syms u y (List.mem_of_head? hy)
      have hys := isStart_head_syms u y hy
      simp [Sym.next, hys, hxk, hyk, htu]

end LocalOKSer

/-! ### Word structures -/

/-- The order symbol, as a symbol of `L`. -/
abbrev ltR : L.Relations 2 := Rel.lt

/-- The predicate of the letter `c`, as a symbol of `L`. -/
abbrev symR (c : Sym) : L.Relations 1 := Rel.sym c

/-- The relations of the word structure of `s`: positions ordered by `<`, each carrying its
letter. -/
def wordRel (s : List Sym) : ∀ {n}, Rel n → (Fin n → Fin s.length) → Bool
  | _, .lt => fun x => decide (x 0 < x 1)
  | _, .sym c => fun x => decide (s.get (x 0) = c)

/-- The word structure of `s`, as a presented structure. -/
def wordPres (s : List Sym) : FinPresentation L :=
  ⟨s.length, fun {_} R => wordRel s R⟩

open FirstOrder Language in
/-- The well-formedness sentence: `lt` is a strict linear order, each element carries exactly
one letter, there is an element, and the word read along `lt` is well formed (`LocalOK`): its
first letter may begin a serialized instance, its last letter may end one, and each letter may
follow the one before it. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ x, ¬ ltR(x, x)) ⊓
  (fo% ∀ x y z, ltR(x, y) ∧ ltR(y, z) → ltR(x, z)) ⊓
  (fo% ∀ x y, ltR(x, y) ∨ x ≐ y ∨ ltR(y, x)) ⊓
  (fo% ∀ x, ⋁ c : Sym, (symR c)(x)) ⊓
  (fo% ∀ x, ⋀ c : Sym, ⋀ d : {d : Sym // d ≠ c}, ¬ ((symR c)(x) ∧ (symR d.1)(x))) ⊓
  (fo% ∃ x, x ≐ x) ⊓
  (fo% ∀ x, (∀ y, ¬ ltR(y, x)) → ⋁ c : {c : Sym // c.first = true}, (symR c.1)(x)) ⊓
  (fo% ∀ x, (∀ y, ¬ ltR(x, y)) → ⋁ c : {c : Sym // c.last = true}, (symR c.1)(x)) ⊓
  (fo% ∀ x y, ltR(x, y) ∧ (∀ z, ¬ (ltR(x, z) ∧ ltR(z, y))) →
    ⋀ c : Sym, ((symR c)(x) → ⋁ d : {d : Sym // c.next d = true}, (symR d.1)(y)))

open FirstOrder Language Structure

section WordStructures

theorem word_lt (s : List Sym) (a b : Fin (wordPres s).card) : RelMap ltR ![a, b] ↔ a < b := by
  exact decide_eq_true_iff

theorem word_sym (s : List Sym) (c : Sym) (a : Fin (wordPres s).card) :
    RelMap (symR c) ![a] ↔ s.get a = c := by
  exact decide_eq_true_iff

/-- **Word structures are rigid**: isomorphic word structures carry the same word. -/
theorem word_rigid (s t : List Sym) (g : Fin (wordPres s).card ≃[L] Fin (wordPres t).card) :
    s = t := by
  have hlt : ∀ x y, g x < g y ↔ x < y := fun x y => by
    rw [← word_lt, ← word_lt, ← relMap_equiv₂ g ltR x y]
  let o : Fin (wordPres s).card ≃o Fin (wordPres t).card :=
    OrderIso.ofRelIsoLT ⟨g.toEquiv, fun {x y} => hlt x y⟩
  have hn : (wordPres s).card = (wordPres t).card := by
    simpa using Fintype.card_congr g.toEquiv
  have ho : o = Fin.castOrderIso hn :=
    (OrderIso.subsingleton_of_wellFoundedLT).elim _ _
  have hg : ∀ x, (g x).val = x.val := fun x => by
    have : (o x).val = (Fin.castOrderIso hn x).val := by rw [ho]
    exact this
  refine List.ext_get hn fun k h₁ h₂ => ?_
  have h := (relMap_equiv₁ g (symR (s.get ⟨k, h₁⟩)) ⟨k, h₁⟩).mp ((word_sym s _ _).mpr rfl)
  rw [word_sym] at h
  rw [← h]
  congr 1
  exact Fin.ext (hg ⟨k, h₁⟩)

end WordStructures

/-! ### The problem on finite structures -/

/-- The yes-instances on finite structures: the word structures whose word, read as an
instance by `parse`, is a yes-instance of `Problem.IsYes`. -/
def Holds (A : Type) [L.Structure A] : Prop :=
  ∃ s : List Sym, Nonempty (A ≃[L] Fin (wordPres s).card) ∧ IsYes (parse s)

/-- The model checking problem on finite structures (see `Holds`). -/
def problem : DecisionProblem L where
  Holds A _ := Holds A
  iso_invariant e :=
    ⟨fun ⟨s, ⟨g⟩, h⟩ => ⟨s, ⟨g.comp e.symm⟩, h⟩, fun ⟨s, ⟨g⟩, h⟩ => ⟨s, ⟨g.comp e⟩, h⟩⟩

theorem problem_word (s : List Sym) : problem (Fin (wordPres s).card) ↔ IsYes (parse s) := by
  constructor
  · rintro ⟨t, ⟨g⟩, h⟩
    rwa [word_rigid s t g]
  · exact fun h => ⟨s, ⟨Language.Equiv.refl L _⟩, h⟩

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L :=
  DecisionProblem.ofSentence wfSentence

theorem realize_wf_of_localOK (s : List Sym) (hs : LocalOK s) :
    Fin (wordPres s).card ⊨ wfSentence := by
  obtain ⟨hne, hfirst, hlast, hchain⟩ := hs
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_not, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_iInf, Formula.realize_iSup, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, word_lt, word_sym]
  have hpos : 0 < s.length := List.length_pos_iff.mpr hne
  refine ⟨⟨⟨⟨⟨⟨⟨⟨fun i => lt_irrefl _, fun i h => h.1.trans h.2⟩, fun i => ?_⟩,
    fun i => ⟨_, rfl⟩⟩, fun i c d h => d.2 (h.2.symm.trans h.1)⟩,
    ⟨fun _ => ⟨0, hpos⟩, trivial⟩⟩, fun i h => ?_⟩, fun i h => ?_⟩, fun i h c hc => ?_⟩
  · rcases lt_trichotomy (i 0) (i 1) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · have hc : (wordPres s).card = s.length := rfl
    generalize i 0 = x at h ⊢
    obtain ⟨k, hk⟩ := x
    have h0 : k = 0 := by
      by_contra h'
      exact h (fun _ => ⟨0, hpos⟩) (Fin.mk_lt_mk.mpr (by omega))
    subst h0
    refine ⟨⟨s.get ⟨0, hk⟩, hfirst _ ?_⟩, rfl⟩
    simp [List.head?_eq_getElem?, List.getElem?_eq_getElem hk]
    rfl
  · have hc : (wordPres s).card = s.length := rfl
    generalize i 0 = x at h ⊢
    obtain ⟨k, hk⟩ := x
    have h0 : k = s.length - 1 := by
      by_contra h'
      exact h (fun _ => ⟨s.length - 1, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
    subst h0
    refine ⟨⟨s.get ⟨s.length - 1, hk⟩, hlast _ ?_⟩, rfl⟩
    simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk]
    rfl
  · obtain ⟨hlt, hbetween⟩ := h
    generalize i 0 = x at hlt hbetween hc ⊢
    generalize i 1 = y at hlt hbetween ⊢
    obtain ⟨k, hk⟩ := x
    obtain ⟨m, hm⟩ := y
    have hkm := Fin.mk_lt_mk.mp hlt
    have h1 : m = k + 1 := by
      by_contra h'
      exact hbetween (fun _ => ⟨k + 1, by omega⟩)
        ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩
    subst h1 hc
    refine ⟨⟨s.get ⟨k + 1, hm⟩, ?_⟩, rfl⟩
    exact List.isChain_iff_getElem.mp hchain k hm

/-! ### Decoding -/

section Decoder

variable (S : FinPresentation L)

/-- A presented structure is a word structure: `lt` is a strict linear order and every element
carries exactly one letter. -/
def IsWordPres : Prop :=
  (∀ x, S.relBool ltR ![x, x] = false) ∧
  (∀ x y z, S.relBool ltR ![x, y] = true → S.relBool ltR ![y, z] = true →
    S.relBool ltR ![x, z] = true) ∧
  (∀ x y, x ≠ y → S.relBool ltR ![x, y] = true ∨ S.relBool ltR ![y, x] = true) ∧
  (∀ x, ∃ c, S.relBool (symR c) ![x] = true) ∧
  (∀ x c d, S.relBool (symR c) ![x] = true → S.relBool (symR d) ![x] = true → c = d)

instance : Decidable (IsWordPres S) := by
  unfold IsWordPres; infer_instance

/-- The rank of an element: the number of elements before it. -/
def rank (x : Fin S.card) : ℕ :=
  (Finset.univ.filter fun y => S.relBool ltR ![y, x]).card

/-- The element of rank `j`. -/
def elemAt (j : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun x => rank S x == j.val).getD j

/-- The letter of an element. -/
def symOf (x : Fin S.card) : Sym :=
  (allSyms.find? fun c => S.relBool (symR c) ![x]).getD .tally

/-- The word of a presented structure: the letters of its elements, in the order of their
ranks. -/
def read : List Sym :=
  List.ofFn fun j => symOf S (elemAt S j)

/-- The decoder: a presented word structure is read as a word, and the word as an instance;
any other presented structure is rejected. -/
def dec : Option Instance :=
  if IsWordPres S then some (parse (read S)) else none

variable {S}

theorem rank_lt_iff (hS : IsWordPres S) (x y : Fin S.card) :
    S.relBool ltR ![x, y] = true ↔ rank S x < rank S y := by
  obtain ⟨hirr, htr, htot, -, -⟩ := hS
  have key : ∀ x y, S.relBool ltR ![x, y] = true → rank S x < rank S y := by
    intro x y hxy
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.mpr ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact htr _ _ _ hz hxy
    · simpa using hxy
    · simp [hirr]
  refine ⟨key x y, fun h => ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact absurd h (lt_irrefl _)
  · rcases htot x y hxy with h' | h'
    · exact h'
    · exact absurd (key y x h') (not_lt.mpr h.le)

theorem rank_injective (hS : IsWordPres S) : Function.Injective (rank S) := by
  intro x y h
  by_contra hxy
  rcases hS.2.2.1 x y hxy with h' | h'
  · exact absurd ((rank_lt_iff hS x y).mp h') (by omega)
  · exact absurd ((rank_lt_iff hS y x).mp h') (by omega)

theorem rank_lt_card (hS : IsWordPres S) (x : Fin S.card) : rank S x < S.card := by
  have : rank S x < (Finset.univ : Finset (Fin S.card)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨x, Finset.mem_univ _, ?_⟩
    simp [hS.1 x]
  simpa using this

theorem elemAt_rank (hS : IsWordPres S) (x : Fin S.card) :
    elemAt S ⟨rank S x, rank_lt_card hS x⟩ = x := by
  unfold elemAt
  have hsome : ((List.finRange S.card).find? fun y => rank S y == rank S x).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, List.mem_finRange x, by simp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  simp only [hy, Option.getD_some]
  exact rank_injective hS (by simpa using List.find?_some hy)

theorem symOf_eq_iff (hS : IsWordPres S) (x : Fin S.card) (c : Sym) :
    symOf S x = c ↔ S.relBool (symR c) ![x] = true := by
  obtain ⟨-, -, -, hex, huniq⟩ := hS
  have hsome : (allSyms.find? fun c => S.relBool (symR c) ![x]).isSome := by
    rw [List.find?_isSome]
    obtain ⟨d, hd⟩ := hex x
    exact ⟨d, mem_allSyms d, hd⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
  have hdx := List.find?_some hd
  simp only [symOf, hd, Option.getD_some]
  exact ⟨fun h => h ▸ hdx, fun h => huniq x d c hdx h⟩

theorem length_read : (read S).length = S.card := List.length_ofFn

theorem read_get (hS : IsWordPres S) (x : Fin S.card) (i : Fin (read S).length)
    (hi : i.val = rank S x) : (read S).get i = symOf S x := by
  obtain ⟨k, hk⟩ := i
  simp only at hi
  subst hi
  rw [List.get_eq_getElem]
  simp only [read, List.getElem_ofFn]
  exact congrArg (symOf S) (elemAt_rank hS x)

/-- The position of an element in the word of a presented word structure. -/
def rankFin (hS : IsWordPres S) (x : Fin S.card) : Fin (wordPres (read S)).card :=
  ⟨rank S x, (rank_lt_card hS x).trans_eq length_read.symm⟩

/-- A presented word structure is isomorphic to the word structure of its word. -/
noncomputable def readEquiv (hS : IsWordPres S) : Fin S.card ≃[L] Fin (wordPres (read S)).card where
  toEquiv := Equiv.ofBijective (rankFin hS)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => rank_injective hS (congrArg Fin.val h), by
        simp [show (wordPres (read S)).card = (read S).length from rfl, length_read]⟩)
  map_fun' := fun {n} f => isEmptyElim f
  map_rel' := fun {n} R v => by
    cases R with
    | lt =>
      have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
      change decide (_ < _) = true ↔ S.relBool ltR v = true
      rw [hv, rank_lt_iff hS]
      simp only [decide_eq_true_eq]
      exact Fin.lt_def
    | sym c =>
      have hv : v = ![v 0] := by funext j; fin_cases j; rfl
      rw [hv]
      change decide ((read S).get (rankFin hS (v 0)) = c) = true ↔
        S.relBool (symR c) ![v 0] = true
      rw [← symOf_eq_iff hS, decide_eq_true_eq]
      rw [read_get hS (v 0) (rankFin hS (v 0)) rfl]

theorem dec_sound (i : Instance) (hi : i ∈ dec S) : IsYes i ↔ problem (Fin S.card) := by
  unfold dec at hi
  split_ifs at hi with hS
  · rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact ((problem_word (read S)).symm.trans (problem.iso_invariant (readEquiv hS)).symm)
  · exact absurd hi (by simp)

theorem isWordPres_of_realize (h : Fin S.card ⊨ wfSentence) : IsWordPres S := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_not, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_iInf, Formula.realize_iSup, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    FinPresentation.relMap_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hxy => ?_, fun x => ?_,
    fun x c d hc hd => ?_⟩
  · simpa using h1 ![x]
  · simpa using h2 ![x, y, z] ⟨(by simpa using hxy), (by simpa using hyz)⟩
  · rcases h3 ![x, y] with h | h | h
    · exact Or.inl (by simpa using h)
    · exact absurd (by simpa using h) hxy
    · exact Or.inr (by simpa using h)
  · obtain ⟨c, hc⟩ := h4 ![x]
    exact ⟨c, by simpa using hc⟩
  · by_contra hcd
    exact h5 ![x] c ⟨d, Ne.symm hcd⟩ ⟨(by simpa using hc), (by simpa using hd)⟩

theorem dec_total (_hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) : (dec S).isSome := by
  simp [dec, isWordPres_of_realize hW]

end Decoder

/-! ### Capping the arities -/

/-- The instance with every arity `k` replaced by `min k (size i + 1)`. No list of arguments of
the instance is longer than `size i`, so this does not change the answer (`isYes_capInst`). -/
def capInst (i : Instance) : Instance :=
  { i with program := { i.program with
      rels := i.program.rels.map fun p => (p.1, min p.2 (size i + 1)) } }

section Cap

theorem one_le_bits (n : ℕ) : 1 ≤ bits n := Nat.le_add_left 1 _

theorem length_le_sum_bits (l : List ℕ) : l.length ≤ (l.map bits).sum := by
  have := List.length_le_sum_of_one_le (l.map bits) (by
    intro x hx; obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx; exact one_le_bits n)
  simpa using this

theorem headArgs_length_le (i : Instance) (ρ : Rule) (hρ : ρ ∈ i.program.rules) :
    ρ.headArgs.length ≤ size i := by
  have h1 : ruleSize ρ ≤ (i.program.rules.map ruleSize).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hρ)
  have h2 := length_le_sum_bits ρ.headArgs
  simp only [size, programSize, ruleSize] at h1 ⊢
  omega

theorem args_length_le (i : Instance) (ρ : Rule) (hρ : ρ ∈ i.program.rules) (R : RelSym)
    (args : List Var) (ha : Atom.rel R args ∈ ρ.body) : args.length ≤ size i := by
  have h1 : ruleSize ρ ≤ (i.program.rules.map ruleSize).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hρ)
  have h2 : atomSize (.rel R args) ≤ (ρ.body.map atomSize).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ha)
  have h3 := length_le_sum_bits args
  simp only [size, programSize, ruleSize, atomSize] at h1 h2 ⊢
  omega

theorem hasArity_capInst (i : Instance) (R : RelSym) (k : ℕ) (hk : k ≤ size i) :
    (capInst i).program.HasArity R k ↔ i.program.HasArity R k := by
  simp only [Program.HasArity, capInst, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, hm⟩
    have : b = k := by omega
    subst this
    exact hab
  · intro h
    exact ⟨(R, k), h, rfl, by omega⟩

theorem ruleWF_capInst (i : Instance) (ρ : Rule) (hρ : ρ ∈ i.program.rules) :
    (capInst i).program.RuleWF ρ ↔ i.program.RuleWF ρ := by
  unfold Program.RuleWF
  rw [hasArity_capInst i _ _ (headArgs_length_le i ρ hρ)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  refine forall₂_congr fun φ hφ => ?_
  cases φ with
  | eq x α => exact Iff.rfl
  | rel R args => exact hasArity_capInst i _ _ (args_length_le i ρ hρ R args hφ)

theorem stage_capInst (i : Instance) (n : ℕ) :
    stage (capInst i).program i.word n = stage i.program i.word n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stage, ih]; rfl

theorem accepts_capInst (i : Instance) :
    Accepts (capInst i).program (capInst i).word ↔ Accepts i.program i.word := by
  simp only [Accepts, eval]
  exact exists_congr fun n => by
    change [] ∈ stage (capInst i).program i.word n i.program.ans ↔ _
    rw [stage_capInst]

/-- **Capping the arities does not change the answer.** -/
theorem isYes_capInst (i : Instance) : IsYes (capInst i) ↔ IsYes i := by
  unfold IsYes Program.IsBooleanProgram
  refine and_congr (and_congr ?_ (and_congr ?_ ?_)) (accepts_capInst i)
  · simp [capInst, List.map_map, Function.comp_def]
  · exact hasArity_capInst i _ _ (Nat.zero_le _)
  · exact forall₂_congr fun ρ hρ => ruleWF_capInst i ρ hρ

end Cap

/-! ### Sizes -/

/-- The number of letters writing an atom. -/
def atomLen : Atom → ℕ
  | .eq x α => bits x + (α.map psymSize).sum
  | .rel R args => bits R + (args.map bits).sum

/-- The number of letters writing a rule. -/
def ruleLen (ρ : Rule) : ℕ :=
  bits ρ.head + (ρ.headArgs.map bits).sum + (ρ.body.map atomLen).sum

section Sizes

theorem length_numSyms (k : Kind) (n : ℕ) : (numSyms k n).length = bits n := by
  unfold numSyms bits
  split_ifs with h
  · subst h; simp
  · simp [binTail_length]

@[simp] theorem length_syms_num (k : Kind) (n : ℕ) : (Tok.num k n).syms.length = bits n :=
  length_numSyms k n

theorem length_flatMap_map_num (k : Kind) (l : List ℕ) :
    ((l.map (Tok.num k)).flatMap Tok.syms).length = (l.map bits).sum := by
  simp [List.length_flatMap, List.map_map, Function.comp_def]

theorem length_flatMap_flatMap {β : Type} (f : β → List Tok) (g : β → ℕ)
    (h : ∀ x, ((f x).flatMap Tok.syms).length = g x) (xs : List β) :
    ((xs.flatMap f).flatMap Tok.syms).length = (xs.map g).sum := by
  rw [List.flatMap_assoc, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun x _ => h x)

theorem length_atomToks (a : Atom) : ((atomToks a).flatMap Tok.syms).length = atomLen a := by
  cases a with
  | eq x α =>
    rw [atomToks, List.flatMap_cons, List.length_append, length_syms_num, atomLen,
      List.length_flatMap, List.map_map]
    congr 2
    refine List.map_congr_left fun s _ => ?_
    cases s <;> simp [psymTok, psymSize, Tok.syms, length_numSyms]
  | rel R args =>
    rw [atomToks, List.flatMap_cons, List.length_append, length_syms_num, atomLen,
      length_flatMap_map_num]

theorem length_ruleToks (ρ : Rule) : ((ruleToks ρ).flatMap Tok.syms).length = ruleLen ρ := by
  rw [ruleToks, List.flatMap_cons, List.flatMap_append, List.length_append, List.length_append,
    length_syms_num, length_flatMap_map_num, length_flatMap_flatMap _ _ length_atomToks, ruleLen,
    add_assoc]

theorem length_relToks (p : RelSym × ℕ) :
    ((relToks p).flatMap Tok.syms).length = bits p.1 + p.2 := by
  simp [relToks, List.length_flatMap, Tok.syms, length_numSyms]

theorem length_ser (j : Instance) :
    (ser j).length = bits j.program.univ +
      (j.program.rels.map fun p => bits p.1 + p.2).sum + bits j.program.ans +
      (j.program.rules.map ruleLen).sum + (j.word.map bits).sum := by
  rw [ser, toks, List.flatMap_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_append,
    List.length_append, List.length_append, List.length_append, List.length_append,
    length_syms_num, length_syms_num, length_flatMap_map_num,
    length_flatMap_flatMap _ _ length_relToks, length_flatMap_flatMap _ _ length_ruleToks]
  omega

theorem atomLen_le (a : Atom) : atomLen a ≤ atomSize a := by
  cases a <;> simp [atomLen, atomSize]

theorem atomSize_le (a : Atom) : atomSize a ≤ 2 * atomLen a := by
  cases a with
  | eq x α => have := one_le_bits x; simp [atomLen, atomSize]; omega
  | rel R args => have := one_le_bits R; simp [atomLen, atomSize]; omega

theorem ruleLen_le (ρ : Rule) : ruleLen ρ ≤ ruleSize ρ := by
  have := List.sum_le_sum (l := ρ.body) fun a _ => atomLen_le a
  simp only [ruleLen, ruleSize]; omega

theorem ruleSize_le (ρ : Rule) : ruleSize ρ ≤ 2 * ruleLen ρ := by
  have h1 := List.sum_le_sum (l := ρ.body) fun a _ => atomSize_le a
  rw [List.sum_map_mul_left] at h1
  have := one_le_bits ρ.head
  simp only [ruleLen, ruleSize]; omega

theorem bits_le_self (n : ℕ) (hn : 1 ≤ n) : bits n ≤ n := by
  unfold bits
  have := Nat.log_lt_self 2 (by omega : n ≠ 0)
  omega

theorem rels_bits_le (i : Instance) (p : RelSym × ℕ) (hp : p ∈ i.program.rels) :
    bits p.1 + bits p.2 ≤ size i := by
  have : bits p.1 + bits p.2 ≤ (i.program.rels.map fun p => bits p.1 + bits p.2).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : RelSym × ℕ => bits p.1 + bits p.2) hp)
  simp only [size, programSize] at this ⊢
  omega

theorem size_eq (i : Instance) : size i = bits i.program.univ +
    (i.program.rels.map fun p => bits p.1 + bits p.2).sum + bits i.program.ans +
    (i.program.rules.map ruleSize).sum + (i.word.map bits).sum := by
  simp only [size, programSize]

theorem length_ser_capInst (i : Instance) : (ser (capInst i)).length = bits i.program.univ +
    (i.program.rels.map fun p => bits p.1 + min p.2 (size i + 1)).sum + bits i.program.ans +
    (i.program.rules.map ruleLen).sum + (i.word.map bits).sum := by
  rw [length_ser]
  simp [capInst, List.map_map, Function.comp_def]

/-- No padding: the serialization is at most quadratic in the size. -/
theorem length_ser_le (i : Instance) : (ser (capInst i)).length ≤ (size i + 1) ^ 2 := by
  rw [length_ser_capInst]
  have hrels : (i.program.rels.map fun p => bits p.1 + min p.2 (size i + 1)).sum ≤
      (i.program.rels.map fun p => bits p.1 + bits p.2).sum +
        i.program.rels.length * (size i + 1) := by
    have := List.sum_le_sum (l := i.program.rels)
      (f := fun p => bits p.1 + min p.2 (size i + 1))
      (g := fun p => (bits p.1 + bits p.2) + (size i + 1)) fun p _ => by omega
    rw [List.sum_map_add] at this
    simpa using this
  have hlen : i.program.rels.length ≤ (i.program.rels.map fun p => bits p.1 + bits p.2).sum := by
    have := List.length_le_sum_of_one_le (i.program.rels.map fun p => bits p.1 + bits p.2) (by
      intro x hx; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; have := one_le_bits p.1; omega)
    simpa using this
  have hrules := List.sum_le_sum (l := i.program.rules) fun ρ _ => ruleLen_le ρ
  have hs := size_eq i
  have hmul : i.program.rels.length * (size i + 1) ≤ size i * (size i + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- No compression: the size is at most twice the length of the serialization. -/
theorem size_le_length_ser (i : Instance) : size i ≤ 2 * (ser (capInst i)).length := by
  rw [length_ser_capInst]
  have hs := size_eq i
  have hrels : (i.program.rels.map fun p => bits p.1 + bits p.2).sum ≤
      2 * (i.program.rels.map fun p => bits p.1 + min p.2 (size i + 1)).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun p hp => ?_
    have h1 := rels_bits_le i p hp
    have h2 := one_le_bits p.1
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · rw [h, Nat.zero_min]
      simp only [bits, Nat.log_zero_right]
      omega
    · have := bits_le_self p.2 h
      omega
  have hrules : (i.program.rules.map ruleSize).sum ≤ 2 * (i.program.rules.map ruleLen).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun ρ _ => ruleSize_le ρ
  have := one_le_bits i.program.univ
  omega

end Sizes

/-! ### The encoder -/

/-- A declaration `(R, k)` of `R`, written with the arity `k` given directly: the name in
binary, then `k` tallies. -/
def relToksC (R k : ℕ) : List Tok :=
  .num .rel R :: List.replicate k .tally

/-- The tokens of the instance with capped arities (`capInst i`), with the cap applied while
writing each declaration. -/
def toksEnc (i : Instance) : List Tok :=
  .num .univ i.program.univ ::
    (i.program.rels.flatMap (fun p => relToksC p.1 (min p.2 (size i + 1))) ++
    (.num .ans i.program.ans :: (i.program.rules.flatMap ruleToks ++
      i.word.map (.num .letter))))

/-- The word written by the encoder: the serialization of the instance with capped
arities. -/
def serEnc (i : Instance) : List Sym :=
  (toksEnc i).flatMap Tok.syms

theorem serEnc_eq (i : Instance) : serEnc i = ser (capInst i) := by
  simp [serEnc, ser, toksEnc, toks, capInst, relToksC, relToks, List.flatMap_map]

/-! ### The encoding and the decoding -/

/-- The encoder: an instance is mapped to the word structure of the serialization of the
instance with capped arities. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ i := Fin (serEnc i).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool i {_} R := wordRel (serEnc i) R
  card_le := ⟨1, 2, fun i => by simpa [serEnc_eq] using length_ser_le i⟩
  le_card := ⟨2, 1, fun i => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, pow_one, serEnc_eq]
    have := size_le_length_ser i
    omega⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-- The encoded structure of an instance is the word structure of its serialization. -/
def encodingEquiv (i : Instance) :
    encoding.Univ i ≃[L] Fin (wordPres (serEnc i)).card where
  toEquiv := _root_.Equiv.refl _
  map_fun' := fun {_} f => isEmptyElim f
  map_rel' := fun {_} _ _ => Iff.rfl

/-- **The encoding is faithful.** -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := fun i => by
  rw [DecisionProblem.min_holds, wellFormed.iso_invariant (encodingEquiv i),
    problem.iso_invariant (encodingEquiv i), problem_word, serEnc_eq, parse_ser, isYes_capInst]
  exact ⟨fun h => ⟨realize_wf_of_localOK _ (localOK_ser _), h⟩, And.right⟩

/-- **The decoding of well-formed structures.** -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := dec
  sound := fun _ i hi => dec_sound i hi
  total := fun _ hpos hW => dec_total hpos hW

/-! ### The well-formed structures are exactly the serializations -/

section Exact

theorem localOK_of_realize (s : List Sym) (h : Fin (wordPres s).card ⊨ wfSentence) :
    LocalOK s := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_not, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_iInf, Formula.realize_iSup, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, word_lt, word_sym] at h
  obtain ⟨⟨⟨⟨-, ⟨x, -⟩⟩, hfirst⟩, hlast⟩, hnext⟩ := h
  have hc : (wordPres s).card = s.length := rfl
  have hpos : 0 < s.length := (x 0).pos
  refine ⟨List.ne_nil_of_length_pos hpos, fun c hc' => ?_, fun c hc' => ?_, ?_⟩
  · obtain ⟨⟨d, hd⟩, hd'⟩ := hfirst (fun _ => ⟨0, hpos⟩) (fun i h => by
      simp [Fin.lt_def] at h)
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.mem_def,
      Option.some.injEq] at hc'
    have : s[0] = d := hd'
    rw [← hc', this]
    exact hd
  · obtain ⟨⟨d, hd⟩, hd'⟩ := hlast (fun _ => ⟨s.length - 1, by omega⟩) (fun i h => by
      have := (i 0).isLt
      simp [Fin.lt_def] at h
      omega)
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.mem_def,
      Option.some.injEq] at hc'
    have : s[s.length - 1] = d := hd'
    rw [← hc', this]
    exact hd
  · rw [List.isChain_iff_getElem]
    intro k hk
    obtain ⟨⟨d, hd⟩, hd'⟩ := hnext ![⟨k, by omega⟩, ⟨k + 1, hk⟩]
      ⟨by simp [Fin.lt_def], fun i h => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.lt_def] at h
        omega⟩ s[k] rfl
    simp only [Matrix.cons_val_one] at hd'
    rw [← hd'] at hd
    exact hd

/-- On word structures, the well-formedness sentence expresses exactly `LocalOK`. -/
theorem realize_wf_iff (s : List Sym) : Fin (wordPres s).card ⊨ wfSentence ↔ LocalOK s :=
  ⟨localOK_of_realize s, realize_wf_of_localOK s⟩

/-! #### From letters to tokens -/

theorem foldl_bits_ge (bl : List Bool) :
    ∀ a, a ≤ bl.foldl (fun a b => 2 * a + b.toNat) a := by
  induction bl with
  | nil => intro a; exact le_rfl
  | cons b bl ih =>
    intro a
    rw [List.foldl_cons]
    exact le_trans (show a ≤ 2 * a + b.toNat by omega) (ih _)

theorem binTail_foldl (bl : List Bool) :
    ∀ a, 1 ≤ a → binTail (bl.foldl (fun a b => 2 * a + b.toNat) a) = binTail a ++ bl := by
  induction bl with
  | nil => intro a _; simp
  | cons b bl ih =>
    intro a ha
    rw [List.foldl_cons, ih _ (by omega),
      binTail_ge _ (by
        rcases b with _ | _ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)]
    have h1 : (2 * a + b.toNat) / 2 = a := by
      rcases b with _ | _ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h2 : ((2 * a + b.toNat) % 2 == 1) = b := by
      rcases b with _ | _ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> simp
    rw [h1, h2]
    simp

theorem numSyms_foldl (k : Kind) (bl : List Bool) :
    numSyms k (bl.foldl (fun a b => 2 * a + b.toNat) 1) = .one k :: bl.map (.bit k) := by
  have hne : bl.foldl (fun a (b : Bool) => 2 * a + b.toNat) 1 ≠ 0 := by
    have := foldl_bits_ge bl 1
    omega
  simp only [numSyms, hne, ↓reduceIte]
  rw [binTail_foldl bl 1 le_rfl, binTail_lt 1 (by norm_num)]
  rfl

theorem bits_of_chain (k : Kind) :
    ∀ (bs : List Sym) (c : Sym), (c = .one k ∨ ∃ b, c = .bit k b) →
      (∀ d ∈ bs, d.isStart = false) → (c :: bs).IsChain (fun c d => c.next d = true) →
      ∃ bl : List Bool, bs = bl.map (.bit k) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _; exact ⟨[], rfl⟩
  | cons d bs ih =>
    intro c hc hns hch
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hcd, hch⟩ := hch
    have hd := hns d List.mem_cons_self
    have hcont : cont c d = true := by
      simpa [Sym.next, hd] using hcd
    obtain ⟨b, rfl⟩ : ∃ b, d = .bit k b := by
      rcases hc with rfl | ⟨b', rfl⟩ <;> cases d <;> simp_all [cont]
    obtain ⟨bl, rfl⟩ := ih (.bit k b) (Or.inr ⟨b, rfl⟩)
      (fun d hd => hns d (List.mem_cons_of_mem _ hd)) hch
    exact ⟨b :: bl, rfl⟩

theorem tok_of_chain (c : Sym) (bs : List Sym) (hc : c.isStart = true)
    (hns : ∀ d ∈ bs, d.isStart = false) (hch : (c :: bs).IsChain (fun c d => c.next d = true)) :
    ∃ t : Tok, t.syms = c :: bs := by
  have hnil : (∀ k, c ≠ .one k) → bs = [] := by
    intro hk
    rcases bs with _ | ⟨d, bs⟩
    · rfl
    · rw [List.isChain_cons_cons] at hch
      have hd := hns d List.mem_cons_self
      exfalso
      cases c <;> cases d <;> simp_all [Sym.next, cont, Sym.isStart]
  cases c with
  | zero k => exact ⟨.num k 0, by rw [hnil (fun _ h => by cases h)]; rfl⟩
  | one k =>
    obtain ⟨bl, rfl⟩ := bits_of_chain k bs (.one k) (Or.inl rfl) hns hch
    exact ⟨.num k (bl.foldl (fun a (b : Bool) => 2 * a + b.toNat) 1), numSyms_foldl k bl⟩
  | bit k b => simp [Sym.isStart] at hc
  | tally => exact ⟨.tally, by rw [hnil (fun _ h => by cases h)]; rfl⟩

theorem exists_toks (s : List Sym) (hc : s.IsChain (fun c d => c.next d = true))
    (hh : ∀ c ∈ s.head?, c.isStart = true) : ∃ ts : List Tok, ts.flatMap Tok.syms = s := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s with _ | ⟨c, rest⟩
    · exact ⟨[], rfl⟩
    · have hsplit := (List.takeWhile_append_dropWhile (p := fun d => !d.isStart) (l := rest))
      set bs := rest.takeWhile (fun d => !d.isStart)
      set r := rest.dropWhile (fun d => !d.isStart)
      have hc' : (c :: (bs ++ r)).IsChain (fun c d => c.next d = true) := by rwa [hsplit]
      have hc1 : (c :: bs).IsChain (fun c d => c.next d = true) :=
        hc'.infix ⟨[], r, by simp⟩
      have hc2 : r.IsChain (fun c d => c.next d = true) :=
        hc'.infix ⟨c :: bs, [], by simp⟩
      have hr : ∀ d ∈ r.head?, d.isStart = true := by
        intro d hd
        have := List.head?_dropWhile_not (fun d : Sym => !d.isStart) rest
        rw [show (rest.dropWhile fun d => !d.isStart) = r from rfl, hd] at this
        simpa using this
      have hlen : r.length < n := by
        rw [← hn]
        have : r.length ≤ rest.length := List.length_dropWhile_le _ _
        simp only [List.length_cons]
        omega
      obtain ⟨ts, hts⟩ := ih r.length hlen r hc2 hr rfl
      obtain ⟨t, ht⟩ := tok_of_chain c bs (hh c (by simp))
        (fun d hd => by simpa using List.mem_takeWhile_imp hd) hc1
      refine ⟨t :: ts, ?_⟩
      rw [List.flatMap_cons, ht, hts, List.cons_append, hsplit]

theorem tokenize_flatMap (ts : List Tok) : tokenize (ts.flatMap Tok.syms) = ts := by
  rw [tokenize, splitStarts_flatMap, List.map_map]
  · conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left fun t _ => decodeTok_syms t
  · intro t _
    cases t with
    | num k n =>
      simp only [Tok.syms, numSyms]
      split_ifs
      · exact ⟨_, [], rfl, rfl, by simp⟩
      · refine ⟨_, _, rfl, rfl, fun x hx => ?_⟩
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
        rfl
    | tally => exact ⟨_, [], rfl, rfl, by simp⟩

/-! #### From tokens to instances -/

theorem Tok.eq_num (t : Tok) (k : Kind) (h : t.kind = some k) : t = .num k t.val := by
  cases t <;> simp_all [Tok.kind, Tok.val]

theorem Tok.eq_tally (t : Tok) (h : t.kind = none) : t = .tally := by
  cases t <;> simp_all [Tok.kind]

theorem Tok.isKind_num (k k' : Kind) (n : ℕ) : (Tok.num k n).isKind k' = (k == k') := rfl

theorem Tok.isKind_eq (k : Kind) (t : Tok) : t.isKind k = (t.kind == some k) := by
  cases t <;> simp [Tok.isKind, Tok.kind]

/-- `Kind.inBody`, extended to tallies. -/
def kInBody : Option Kind → Bool
  | some k => k.inBody
  | none => false

/-- `Kind.atomStart`, extended to tallies. -/
def kAtomStart : Option Kind → Bool
  | some k => k.atomStart
  | none => false

theorem Tok.inBody_eq (t : Tok) : t.inBody = kInBody t.kind := by
  cases t <;> rfl

theorem Tok.atomStart_eq (t : Tok) : t.atomStart = kAtomStart t.kind := by
  cases t <;> rfl

variable {α : Type}

theorem splitAux_spec (p : α → Bool) (l : List α) :
    (splitAux p l).1 ++ (splitAux p l).2.flatten = l ∧ (∀ x ∈ (splitAux p l).1, p x = false) ∧
      ∀ g ∈ (splitAux p l).2, IsGroup p g := by
  induction l with
  | nil => simp [splitAux]
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases ha : p a = true
    · have e : splitAux p (a :: l) = ([], (a :: (splitAux p l).1) :: (splitAux p l).2) := by
        simp [splitAux, ha]
      rw [e]
      refine ⟨by simp [h1], by simp, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨a, _, rfl, ha, h2⟩
      · exact h3 g hg
    · have e : splitAux p (a :: l) = (a :: (splitAux p l).1, (splitAux p l).2) := by
        simp [splitAux, ha]
      rw [e]
      refine ⟨by simp [h1], fun x hx => ?_, h3⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using ha
      · exact h2 x hx

theorem splitAux_fst (p : α → Bool) (l : List α) (h : ∀ x ∈ l.head?, p x = true) :
    (splitAux p l).1 = [] := by
  rcases l with _ | ⟨a, l⟩
  · rfl
  · simp [splitAux, h a rfl]

theorem infix_of_mem_splitStarts (p : α → Bool) (l g : List α) (hg : g ∈ splitStarts p l) :
    g <:+: l := by
  have h := (splitAux_spec p l).1
  exact (List.infix_of_mem_flatten hg).trans ⟨(splitAux p l).1, [], by rw [List.append_nil]; exact h⟩

theorem flatMap_splitStarts (p : α → Bool) (F : List α → List α) (l : List α)
    (h : ∀ x ∈ l.head?, p x = true) (hF : ∀ g ∈ splitStarts p l, F g = g) :
    (splitStarts p l).flatMap F = l := by
  have h1 := (splitAux_spec p l).1
  rw [splitAux_fst p l h, List.nil_append] at h1
  rw [List.flatMap_def, List.map_congr_left hF, List.map_id']
  exact h1

theorem chain_closed (R : α → α → Prop) (S Q : α → Prop) (hS : ∀ a b, S a → R a b → Q b → S b) :
    ∀ (l : List α) (x : α), (x :: l).IsChain R → S x → (∀ y ∈ l, Q y) → ∀ y ∈ l, S y := by
  intro l
  induction l with
  | nil => intro _ _ _ _ y hy; simp at hy
  | cons z l ih =>
    intro x hch hx hQ y hy
    rw [List.isChain_cons_cons] at hch
    have hz := hS x z hx hch.1 (hQ z List.mem_cons_self)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hz
    · exact ih z hch.2 hz (fun w hw => hQ w (List.mem_cons_of_mem _ hw)) y hy

/-- The relation between consecutive tokens of a well-formed token list. -/
abbrev FK (t t' : Tok) : Prop := follow t.kind t'.kind = true

theorem atomToks_parseAtom (a : List Tok) (hg : IsGroup Tok.atomStart a)
    (hb : ∀ t ∈ a, t.inBody = true) (hch : a.IsChain FK) : atomToks (parseAtom a) = a := by
  obtain ⟨e, rest, rfl, he, hrest⟩ := hg
  have hrb : ∀ t ∈ rest, t.inBody = true := fun t ht => hb t (List.mem_cons_of_mem _ ht)
  rw [Tok.atomStart_eq] at he
  rcases he' : e.kind with _ | k
  · rw [he'] at he; simp [kAtomStart] at he
  have hek : k = .eqv ∨ k = .rsym := by
    rw [he'] at he; cases k <;> simp_all [kAtomStart, Kind.atomStart]
  rcases hek with rfl | rfl
  · -- a pattern equation
    have hp : ∀ t ∈ rest, t.kind = some .pterm ∨ t.kind = some .pvar := by
      have := chain_closed FK (fun t => t.kind = some .eqv ∨ t.kind = some .pterm ∨
        t.kind = some .pvar) (fun t => kInBody t.kind = true ∧ kAtomStart t.kind = false)
        (fun t t' ht hf hq => by
          have key : ∀ a b : Option Kind, (a = some .eqv ∨ a = some .pterm ∨ a = some .pvar) →
              follow a b = true → kInBody b = true ∧ kAtomStart b = false →
              b = some .eqv ∨ b = some .pterm ∨ b = some .pvar := by decide
          exact key _ _ ht hf hq) rest e hch (Or.inl he')
        (fun t ht => ⟨by rw [← Tok.inBody_eq]; exact hrb t ht,
          by rw [← Tok.atomStart_eq]; exact hrest t ht⟩)
      intro t ht
      rcases this t ht with h | h
      · have := hrest t ht
        rw [Tok.atomStart_eq, h] at this
        simp [kAtomStart, Kind.atomStart] at this
      · exact h
    have h1 : rest.filter (Tok.isKind .eqv) = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht
      rcases hp t ht with h | h <;> simp [Tok.isKind_eq, h]
    have h2 : rest.filter (fun t => t.isKind .pterm || t.isKind .pvar) = rest := by
      rw [List.filter_eq_self]; intro t ht
      rcases hp t ht with h | h <;> simp [Tok.isKind_eq, h]
    have h3 : (rest.map parsePSym).map psymTok = rest := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id rest]
      refine List.map_congr_left fun t ht => ?_
      rcases hp t ht with h | h
      · rw [Tok.eq_num t _ h]; rfl
      · rw [Tok.eq_num t _ h]; rfl
    rw [Tok.eq_num e _ he']
    simp only [parseAtom, List.filter_cons, List.head?_cons, Option.map_some, Option.getD_some, h1,
      h2, Tok.isKind_num, beq_self_eq_true, ite_true]
    simp [atomToks, firstVal, Tok.val, h3]
  · -- a relation atom
    have hp : ∀ t ∈ rest, t.kind = some .rarg := by
      have := chain_closed FK (fun t => t.kind = some .rsym ∨ t.kind = some .rarg)
        (fun t => kInBody t.kind = true ∧ kAtomStart t.kind = false)
        (fun t t' ht hf hq => by
          have key : ∀ a b : Option Kind, (a = some .rsym ∨ a = some .rarg) →
              follow a b = true → kInBody b = true ∧ kAtomStart b = false →
              b = some .rsym ∨ b = some .rarg := by decide
          exact key _ _ ht hf hq) rest e hch (Or.inl he')
        (fun t ht => ⟨by rw [← Tok.inBody_eq]; exact hrb t ht,
          by rw [← Tok.atomStart_eq]; exact hrest t ht⟩)
      intro t ht
      rcases this t ht with h | h
      · have := hrest t ht
        rw [Tok.atomStart_eq, h] at this
        simp [kAtomStart, Kind.atomStart] at this
      · exact h
    have h1 : rest.filter (Tok.isKind .rsym) = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht
      simp [Tok.isKind_eq, hp t ht]
    have h2 : rest.filter (Tok.isKind .rarg) = rest := by
      rw [List.filter_eq_self]; intro t ht
      simp [Tok.isKind_eq, hp t ht]
    have h3 : (rest.map Tok.val).map (Tok.num .rarg) = rest := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id rest]
      exact List.map_congr_left fun t ht => (Tok.eq_num t _ (hp t ht)).symm
    rw [Tok.eq_num e _ he']
    simp only [parseAtom, List.filter_cons, List.head?_cons, Option.map_some, Option.getD_some, h1,
      h2, Tok.isKind_num, beq_self_eq_true, ite_true]
    simp [atomToks, firstVal, Tok.val, h3]

theorem mem_of_mem_splitStarts (p : α → Bool) (l g : List α) (hg : g ∈ splitStarts p l)
    (x : α) (hx : x ∈ g) : x ∈ l :=
  (infix_of_mem_splitStarts p l g hg).subset hx

theorem isGroup_of_mem_splitStarts (p : α → Bool) (l g : List α) (hg : g ∈ splitStarts p l) :
    IsGroup p g :=
  (splitAux_spec p l).2.2 g hg

theorem last_mem_cons (x : α) (l : List α) : ∀ y ∈ (x :: l).getLast?, y ∈ x :: l :=
  fun _ hy => List.mem_of_getLast? hy

theorem ruleToks_parseRule (g : List Tok) (hg : IsGroup (Tok.isKind .head) g)
    (hr : ∀ t ∈ g, Part.ofKind t.kind = .rules) (hch : g.IsChain FK) :
    ruleToks (parseRule g) = g := by
  obtain ⟨h, rest, rfl, hh, hrest⟩ := hg
  have hhk : h.kind = some .head := by simpa [Tok.isKind_eq] using hh
  have hsplit := (List.takeWhile_append_dropWhile (p := Tok.isKind .harg) (l := rest))
  set Hs := rest.takeWhile (Tok.isKind .harg)
  set Bd := rest.dropWhile (Tok.isKind .harg)
  have hHs : ∀ t ∈ Hs, t.kind = some .harg := fun t ht => by
    simpa [Tok.isKind_eq] using List.mem_takeWhile_imp ht
  have hBdmem : ∀ t ∈ Bd, t ∈ rest := fun t ht => by rw [← hsplit]; exact List.mem_append_right _ ht
  have hch' : ((h :: Hs) ++ Bd).IsChain FK := by rw [List.cons_append, hsplit]; exact hch
  rw [List.isChain_append] at hch'
  obtain ⟨-, hchB, hjoin⟩ := hch'
  -- the body tokens
  have hBd : (∀ t ∈ Bd.head?, kAtomStart t.kind = true) ∧ ∀ t ∈ Bd, kInBody t.kind = true := by
    rcases hB : Bd with _ | ⟨b, Bd'⟩
    · simp
    · have hb : b ∈ rest := hBdmem b (by rw [hB]; exact List.mem_cons_self)
      have hbr := hr b (List.mem_cons_of_mem _ hb)
      have hbh : b.kind ≠ some .head := fun e => by
        have := hrest b hb; simp [Tok.isKind_eq, e] at this
      have hbx : b.kind ≠ some .harg := fun e => by
        have := List.head?_dropWhile_not (Tok.isKind .harg) rest
        rw [show rest.dropWhile (Tok.isKind .harg) = Bd from rfl, hB] at this
        simp [Tok.isKind_eq, e] at this
      obtain ⟨x, hx⟩ : ∃ x, (h :: Hs).getLast? = some x := ⟨_, List.getLast?_cons⟩
      have hxb : FK x b := hjoin x hx b (by rw [hB]; rfl)
      have hxk : x.kind = some .head ∨ x.kind = some .harg := by
        rcases List.mem_cons.mp (List.mem_of_getLast? hx) with rfl | hx'
        · exact Or.inl hhk
        · exact Or.inr (hHs x hx')
      have key : ∀ a c : Option Kind, (a = some .head ∨ a = some .harg) → follow a c = true →
          Part.ofKind c = .rules → c ≠ some .head → c ≠ some .harg →
          kAtomStart c = true ∧ kInBody c = true := by decide
      obtain ⟨hb1, hb2⟩ := key _ _ hxk hxb hbr hbh hbx
      refine ⟨by simpa using hb1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hb2
      · rw [hB] at hchB
        refine chain_closed FK (fun t => kInBody t.kind = true)
          (fun t => Part.ofKind t.kind = .rules ∧ t.kind ≠ some .head)
          (fun a c ha hf hq => by
            have key : ∀ a c : Option Kind, kInBody a = true → follow a c = true →
                Part.ofKind c = .rules ∧ c ≠ some .head → kInBody c = true := by decide
            exact key _ _ ha hf hq) Bd' b hchB hb2 (fun y hy => ⟨?_, ?_⟩) t ht
        · exact hr y (List.mem_cons_of_mem _ (hBdmem y (by rw [hB]; exact List.mem_cons_of_mem _ hy)))
        · intro e
          have := hrest y (hBdmem y (by rw [hB]; exact List.mem_cons_of_mem _ hy))
          simp [Tok.isKind_eq, e] at this
  obtain ⟨hBhead, hBbody⟩ := hBd
  -- the filters
  have f1 : (Hs ++ Bd).filter (Tok.isKind .head) = [] := by
    rw [List.filter_eq_nil_iff]; intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · simp [Tok.isKind_eq, hHs t ht]
    · have := hBbody t ht
      revert this; rw [Tok.isKind_eq]; generalize t.kind = c; revert c; decide
  have f2 : (Hs ++ Bd).filter (Tok.isKind .harg) = Hs := by
    rw [List.filter_append, List.filter_eq_self.mpr (fun t ht => by simp [Tok.isKind_eq, hHs t ht]),
      List.filter_eq_nil_iff.mpr (fun t ht => by
        have := hBbody t ht
        revert this; rw [Tok.isKind_eq]; generalize t.kind = c; revert c; decide),
      List.append_nil]
  have f3 : (Hs ++ Bd).filter Tok.inBody = Bd := by
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun t ht => by
        simp [Tok.inBody_eq, hHs t ht, kInBody, Kind.inBody]),
      List.filter_eq_self.mpr (fun t ht => by rw [Tok.inBody_eq]; exact hBbody t ht),
      List.nil_append]
  have hHs' : (Hs.map Tok.val).map (Tok.num .harg) = Hs := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Hs]
    exact List.map_congr_left fun t ht => (Tok.eq_num t _ (hHs t ht)).symm
  have hBd' : ((splitStarts Tok.atomStart Bd).map parseAtom).flatMap atomToks = Bd := by
    rw [List.flatMap_map]
    refine flatMap_splitStarts _ (fun a => atomToks (parseAtom a)) Bd
      (fun t ht => by rw [Tok.atomStart_eq]; exact hBhead t ht) fun a ha => ?_
    exact atomToks_parseAtom a (isGroup_of_mem_splitStarts _ _ _ ha)
      (fun t ht => by
        rw [Tok.inBody_eq]; exact hBbody t (mem_of_mem_splitStarts _ _ _ ha t ht))
      (hchB.infix (infix_of_mem_splitStarts _ _ _ ha))
  rw [← hsplit]
  have hhb : h.inBody = false := by rw [Tok.inBody_eq, hhk]; rfl
  simp only [parseRule, List.filter_cons, hh, hhb, ite_true, Bool.false_eq_true, ite_false,
    f1, f2, f3, Tok.isKind_eq, hhk]
  simp only [ruleToks, firstVal, reduceCtorEq, ite_false,
    beq_iff_eq, Option.some.injEq]
  rw [hHs', hBd', ← Tok.eq_num h _ hhk]

theorem relToks_parseRel (g : List Tok) (hg : IsGroup (Tok.isKind .rel) g)
    (hr : ∀ t ∈ g, Part.ofKind t.kind = .rels) : relToks (parseRel g) = g := by
  obtain ⟨r, rest, rfl, hrk, hrest⟩ := hg
  have hrk' : r.kind = some .rel := by simpa [Tok.isKind_eq] using hrk
  have ht : ∀ t ∈ rest, t = .tally := fun t ht => by
    have h1 := hrest t ht
    have h2 := hr t (List.mem_cons_of_mem _ ht)
    rw [Tok.isKind_eq] at h1
    refine Tok.eq_tally t ?_
    revert h1 h2; generalize t.kind = c; revert c; decide
  have f1 : rest.filter (Tok.isKind .rel) = [] :=
    List.filter_eq_nil_iff.mpr fun t h => by simp [ht t h, Tok.isKind]
  have f2 : rest.filter (· == .tally) = rest :=
    List.filter_eq_self.mpr fun t h => by simp [ht t h]
  have hr' : (r == Tok.tally) = false := by rw [Tok.eq_num r _ hrk']; rfl
  simp only [parseRel, List.filter_cons, hrk, hr', ite_true, Bool.false_eq_true, ite_false, f1,
    f2, firstVal, relToks]
  rw [← Tok.eq_num r _ hrk']
  congr 1
  exact (List.eq_replicate_iff.mpr ⟨rfl, ht⟩).symm

theorem filter_inPart (q : Part) (l : List Tok) (p : Part) (h : ∀ t ∈ l, Part.ofKind t.kind = p) :
    l.filter (Tok.inPart q) = if p = q then l else [] := by
  split_ifs with hpq
  · exact List.filter_eq_self.mpr fun t ht => by simp [Tok.inPart, h t ht, hpq]
  · exact List.filter_eq_nil_iff.mpr fun t ht => by simp [Tok.inPart, h t ht, hpq]

theorem toks_parseToks (U : Tok) (rest : List Tok) (hU : U.kind = some .univ)
    (hch : (U :: rest).IsChain FK) (hlast : ∀ t ∈ (U :: rest).getLast?, endOK t.kind = true) :
    toks (parseToks (U :: rest)) = U :: rest := by
  -- the declarations of `R`
  have hs1 := List.takeWhile_append_dropWhile (p := Tok.inPart .rels) (l := rest)
  set R := rest.takeWhile (Tok.inPart .rels)
  set rest2 := rest.dropWhile (Tok.inPart .rels)
  have hR : ∀ t ∈ R, Part.ofKind t.kind = .rels := fun t ht => by
    simpa [Tok.inPart] using List.mem_takeWhile_imp ht
  have hch1 : ((U :: R) ++ rest2).IsChain FK := by rw [List.cons_append, hs1]; exact hch
  have hlastUR : ∀ x ∈ (U :: R).getLast?, x.kind = some .univ ∨ Part.ofKind x.kind = .rels :=
    fun x hx => by
      rcases List.mem_cons.mp (List.mem_of_getLast? hx) with rfl | hx'
      · exact Or.inl hU
      · exact Or.inr (hR x hx')
  obtain ⟨A, rest3, hA⟩ : ∃ A rest3, rest2 = A :: rest3 := by
    rcases h : rest2 with _ | ⟨A, rest3⟩
    · exfalso
      have hts : U :: rest = U :: R := by rw [← hs1, h, List.append_nil]
      obtain ⟨x, hx⟩ : ∃ x, (U :: R).getLast? = some x := ⟨_, List.getLast?_cons⟩
      have h1 := hlast x (by rw [hts]; exact hx)
      rcases hlastUR x hx with h2 | h2
      · rw [h2] at h1; exact absurd h1 (by decide)
      · revert h1 h2; generalize x.kind = c; revert c; decide
    · exact ⟨A, rest3, rfl⟩
  have hAk : A.kind = some .ans := by
    have hnot := List.head?_dropWhile_not (Tok.inPart .rels) rest
    rw [show rest.dropWhile (Tok.inPart .rels) = rest2 from rfl, hA] at hnot
    simp only [Tok.inPart, beq_eq_false_iff_ne, ne_eq] at hnot
    obtain ⟨x, hx⟩ : ∃ x, (U :: R).getLast? = some x := ⟨_, List.getLast?_cons⟩
    have hf : FK x A := (List.isChain_append.mp hch1).2.2 x hx A (by rw [hA]; rfl)
    have key : ∀ a c : Option Kind, (a = some .univ ∨ Part.ofKind a = .rels) →
        follow a c = true → Part.ofKind c ≠ .rels → c = some .ans := by decide
    exact key _ _ (hlastUR x hx) hf hnot
  -- the rules and the word
  have hch2 : (A :: rest3).IsChain FK := by
    rw [← hA]; exact (List.isChain_append.mp hch1).2.1
  have hs2 := List.takeWhile_append_dropWhile (p := Tok.inPart .rules) (l := rest3)
  set B := rest3.takeWhile (Tok.inPart .rules)
  set W := rest3.dropWhile (Tok.inPart .rules)
  have hB : ∀ t ∈ B, Part.ofKind t.kind = .rules := fun t ht => by
    simpa [Tok.inPart] using List.mem_takeWhile_imp ht
  have hch3 : ((A :: B) ++ W).IsChain FK := by rw [List.cons_append, hs2]; exact hch2
  have hW : ∀ t ∈ W, t.kind = some .letter := by
    rcases hWe : W with _ | ⟨w, W'⟩
    · simp
    · have hnot := List.head?_dropWhile_not (Tok.inPart .rules) rest3
      rw [show rest3.dropWhile (Tok.inPart .rules) = W from rfl, hWe] at hnot
      simp only [Tok.inPart, beq_eq_false_iff_ne, ne_eq] at hnot
      obtain ⟨x, hx⟩ : ∃ x, (A :: B).getLast? = some x := ⟨_, List.getLast?_cons⟩
      have hf : FK x w := (List.isChain_append.mp hch3).2.2 x hx w (by rw [hWe]; rfl)
      have hxk : x.kind = some .ans ∨ Part.ofKind x.kind = .rules := by
        rcases List.mem_cons.mp (List.mem_of_getLast? hx) with rfl | hx'
        · exact Or.inl hAk
        · exact Or.inr (hB x hx')
      have key : ∀ a c : Option Kind, (a = some .ans ∨ Part.ofKind a = .rules) →
          follow a c = true → Part.ofKind c ≠ .rules → c = some .letter := by decide
      have hw := key _ _ hxk hf hnot
      have hchW : (w :: W').IsChain FK := by rw [← hWe]; exact (List.isChain_append.mp hch3).2.1
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hw
      · exact chain_closed FK (fun t => t.kind = some .letter) (fun _ => True)
          (fun a c ha hf _ => by
            have key : ∀ c : Option Kind, follow (some .letter) c = true → c = some .letter := by
              decide
            rw [FK, ha] at hf; exact key _ hf) W' w hchW hw (fun _ _ => trivial) t ht
  -- the parts of the token list
  have hts : rest = R ++ A :: (B ++ W) := by rw [← hs1, hA, hs2]
  have hRh : ∀ t ∈ R.head?, t.isKind .rel = true := by
    rcases hRe : R with _ | ⟨r, R'⟩
    · simp
    · intro t ht
      have hrt : t = r := by simpa using ht.symm
      rw [hrt]
      have hf : FK U r := by
        have := hch; rw [hts, hRe] at this; exact (List.isChain_cons_cons.mp this).1
      have hr := hR r (by rw [hRe]; exact List.mem_cons_self)
      have key : ∀ c : Option Kind, follow (some .univ) c = true → Part.ofKind c = .rels →
          c = some .rel := by decide
      rw [FK, hU] at hf
      simp [Tok.isKind_eq, key _ hf hr]
  have hBh : ∀ t ∈ B.head?, t.isKind .head = true := by
    rcases hBe : B with _ | ⟨b, B'⟩
    · simp
    · intro t ht
      have hbt : t = b := by simpa using ht.symm
      rw [hbt]
      have hf : FK A b := by
        have := hch2; rw [← hs2, hBe] at this; exact (List.isChain_cons_cons.mp this).1
      have hb := hB b (by rw [hBe]; exact List.mem_cons_self)
      have key : ∀ c : Option Kind, follow (some .ans) c = true → Part.ofKind c = .rules →
          c = some .head := by decide
      rw [FK, hAk] at hf
      simp [Tok.isKind_eq, key _ hf hb]
  have hWp : ∀ t ∈ W, Part.ofKind t.kind = .word := fun t ht => by rw [hW t ht]; rfl
  have hchB : B.IsChain FK := hch.infix ⟨U :: R ++ [A], W, by rw [hts]; simp⟩
  -- reading the parts back
  have hrels : ((splitStarts (Tok.isKind .rel) R).map parseRel).flatMap relToks = R := by
    rw [List.flatMap_map]
    exact flatMap_splitStarts _ (fun g => relToks (parseRel g)) R hRh fun g hg =>
      relToks_parseRel g (isGroup_of_mem_splitStarts _ _ _ hg)
        (fun t ht => hR t (mem_of_mem_splitStarts _ _ _ hg t ht))
  have hrules : ((splitStarts (Tok.isKind .head) B).map parseRule).flatMap ruleToks = B := by
    rw [List.flatMap_map]
    exact flatMap_splitStarts _ (fun g => ruleToks (parseRule g)) B hBh fun g hg =>
      ruleToks_parseRule g (isGroup_of_mem_splitStarts _ _ _ hg)
        (fun t ht => hB t (mem_of_mem_splitStarts _ _ _ hg t ht))
        (hchB.infix (infix_of_mem_splitStarts _ _ _ hg))
  have hword : (W.map Tok.val).map (Tok.num .letter) = W := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id W]
    exact List.map_congr_left fun t ht => (Tok.eq_num t _ (hW t ht)).symm
  have pU : Part.ofKind U.kind = .univ := by rw [hU]; rfl
  have pA : Part.ofKind A.kind = .ans := by rw [hAk]; rfl
  have fR : ∀ q, R.filter (Tok.inPart q) = if Part.rels = q then R else [] :=
    fun q => filter_inPart q R .rels hR
  have fB : ∀ q, B.filter (Tok.inPart q) = if Part.rules = q then B else [] :=
    fun q => filter_inPart q B .rules hB
  have fW : ∀ q, W.filter (Tok.inPart q) = if Part.word = q then W else [] :=
    fun q => filter_inPart q W .word hWp
  rw [hts]
  simp only [parseToks, toks, List.filter_cons, List.filter_append, fR, fB, fW, Tok.inPart, pU, pA]
  simp only [beq_self_eq_true, ite_true, reduceCtorEq, beq_iff_eq, ite_false, List.nil_append,
    List.append_nil, firstVal, ← Tok.eq_num U _ hU, ← Tok.eq_num A _ hAk, hrels, hrules, hword]

/-- On a well-formed word, serializing the instance read from it gives the word back. -/
theorem ser_parse (s : List Sym) (h : LocalOK s) : ser (parse s) = s := by
  obtain ⟨hne, hfirst, hlast, hchain⟩ := h
  obtain ⟨ts, rfl⟩ := exists_toks s hchain (fun c hc => by
    have := hfirst c hc; simp only [Sym.first, Bool.and_eq_true] at this; exact this.1)
  rw [parse, tokenize_flatMap, ser]
  congr 1
  rcases ts with _ | ⟨U, rest⟩
  · simp at hne
  have hU : U.kind = some .univ := by
    obtain ⟨c, hc⟩ : ∃ c, U.syms.head? = some c :=
      Option.ne_none_iff_exists'.mp (mt List.head?_eq_none_iff.mp (syms_ne_nil U))
    have h1 := hfirst c (by rw [List.flatMap_cons, List.head?_append, hc]; rfl)
    simp only [Sym.first, Bool.and_eq_true, beq_iff_eq] at h1
    rw [← kind_of_mem_syms U c (List.mem_of_head? hc), h1.2]
  refine toks_parseToks U rest hU ?_ ?_
  · rw [List.flatMap_def, List.isChain_flatten (fun h => by
        obtain ⟨t, _, ht⟩ := List.mem_map.mp h; exact syms_ne_nil t ht),
      List.isChain_map] at hchain
    refine hchain.2.imp fun t u htu => ?_
    obtain ⟨x, hx⟩ : ∃ x, t.syms.getLast? = some x :=
      Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp (syms_ne_nil t))
    obtain ⟨y, hy⟩ : ∃ y, u.syms.head? = some y :=
      Option.ne_none_iff_exists'.mp (mt List.head?_eq_none_iff.mp (syms_ne_nil u))
    have hxy := htu x hx y hy
    have hys := isStart_head_syms u y hy
    have hcont : cont x y = false := by
      cases y <;> simp_all [Sym.isStart] <;> cases x <;> rfl
    simp only [Sym.next, hcont, hys, Bool.false_or, Bool.true_and] at hxy
    rw [FK, ← kind_of_mem_syms t x (List.mem_of_getLast? hx),
      ← kind_of_mem_syms u y (List.mem_of_head? hy)]
    exact hxy
  · intro t ht
    obtain ⟨x, hx⟩ : ∃ x, t.syms.getLast? = some x :=
      Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp (syms_ne_nil t))
    have h1 := hlast x (by
      rw [List.flatMap_def]
      obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp ht
      rw [hl, List.map_append, List.flatten_append, List.getLast?_append]
      simp [hx])
    rw [← kind_of_mem_syms t x (List.mem_of_getLast? hx)]
    exact h1

/-- **The well-formed words are exactly the serializations** of instances (whose arities are
arbitrary: they are not capped). -/
theorem localOK_iff (s : List Sym) : LocalOK s ↔ ∃ j : Instance, ser j = s :=
  ⟨fun h => ⟨parse s, ser_parse s h⟩, by rintro ⟨j, rfl⟩; exact localOK_ser j⟩

/-- **The well-formed structures are exactly the serializations**: a finite structure satisfies
`wfSentence` exactly when it is isomorphic to the word structure of the serialization of some
instance. -/
theorem wellFormed_iff (A : Type) [L.Structure A] [Finite A] :
    wellFormed A ↔ ∃ j : Instance, Nonempty (A ≃[L] Fin (wordPres (ser j)).card) := by
  have : Fintype A := Fintype.ofFinite A
  let g := FinPresentation.equivOfStructure (L := L) A
  constructor
  · intro hW
    have hS : IsWordPres (FinPresentation.ofStructure (L := L) A) :=
      isWordPres_of_realize ((wellFormed.iso_invariant g).mp hW)
    let e := (readEquiv hS).comp g
    have hloc : LocalOK (read (FinPresentation.ofStructure (L := L) A)) :=
      localOK_of_realize _ ((wellFormed.iso_invariant e).mp hW)
    refine ⟨parse (read (FinPresentation.ofStructure (L := L) A)), ⟨?_⟩⟩
    rw [ser_parse _ hloc]
    exact e
  · rintro ⟨j, ⟨e⟩⟩
    exact (wellFormed.iso_invariant e).mpr (realize_wf_of_localOK _ (localOK_ser j))

end Exact

/-! ### Examples -/

/-- A sample instance, with an arity (`1000`) above the cap. -/
def sample : Instance :=
  ⟨⟨5, [(3, 0), (7, 1000)], 3,
    [⟨3, [], [.eq 9 [.term 4, .var 9, .var 2], .rel 7 [1, 2] ]⟩,
     ⟨7, [1, 0], [.rel 7 [], .eq 0 [] ]⟩, ⟨8, [], []⟩]⟩, [0, 1, 6, 4]⟩

/-- The word structure of `s` with its positions listed in reverse order. -/
def wordPresRev (s : List Sym) : FinPresentation L :=
  ⟨s.length, fun {n} R => match n, R with
    | _, .lt => fun x => decide (x 1 < x 0)
    | _, .sym c => fun x => decide (s.reverse.get ⟨(x 0).val, by simp⟩ = c)⟩

#guard parse (ser sample) == sample
#guard (capInst sample).program.rels == [(3, 0), (7, 71)]
#guard decoding.dec (wordPres (ser (capInst sample))) == some (capInst sample)
#guard decoding.dec (wordPresRev (ser (capInst sample))) == some (capInst sample)
#guard serEnc sample == ser (capInst sample)

end Spec





/-- Theorem 3.1: the combined complexity of FC-Datalog model checking is EXPTIME-complete. -/
def MainStatement : Prop := DescriptiveComplexity.EXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
