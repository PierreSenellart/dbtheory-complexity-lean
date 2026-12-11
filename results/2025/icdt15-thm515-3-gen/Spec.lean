import Problem
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# `⪯^edit-dist`-generalization-verification on finite structures

An instance (`Problem.Instance`) is encoded by its string encoding (`serialize`): the query,
the positive examples, the negative examples and the candidate, each one a block opened by a
`head` token, with every number (relation symbol, variable, value) written in binary, one
token per binary digit, each token tagged with the kind of its block and the place of the
number in the block. The structure encoding an instance has the positions of this string as
universe, a strict linear order `lt` on them, and one unary predicate per token.

* `wfSentence` says that `lt` is a strict linear order, that every element carries exactly
  one token, and that the string read along `lt` satisfies local constraints on its first
  token, on its last token and on every pair of consecutive tokens; the strings satisfying
  them are exactly the encodings of instances (`valid_iff`).
* `problem` holds of the structures isomorphic to the encoding of a yes-instance.
* `decoding` reads the string off a presented structure along `lt`, cuts it into blocks at
  the heads, the blocks into numbers at the leading digits and the numbers of a block into
  its tuple and its atoms at the relation symbols (`readBlocks`), and returns the instance so
  obtained when the structure is isomorphic to its encoding.

See `Spec.NOTES.md` for the choices made.
-/

namespace Spec

open FirstOrder

/-! ## Tokens -/

/-- The four kinds of blocks of an instance: the query `q`, a positive example, a negative
example, and the candidate `q'`. -/
inductive Kind
  | query | pos | neg | cand
  deriving DecidableEq, Repr

/-- The three places where a number occurs inside a block: the tuple (answer variables of a
CQ, tuple of a data example), the relation symbol of an atom, an argument of an atom. -/
inductive Ctx
  | tup | sym | arg
  deriving DecidableEq, Repr

/-- The tokens of the string encoding of an instance. A block starts with `head k`. A
number `n` occurring at place `c` of a block of kind `k` is written as its binary digits,
most significant first: `lead k c false` alone for `n = 0`; otherwise `lead k c true` (the
leading digit `1`), followed by one `bit k c b` per further digit `b`. -/
inductive Tok
  | head (k : Kind)
  | lead (k : Kind) (c : Ctx) (one : Bool)
  | bit (k : Kind) (c : Ctx) (b : Bool)
  deriving DecidableEq, Repr

/-- All kinds. -/
def allKinds : List Kind := [.query, .pos, .neg, .cand]

/-- All places. -/
def allCtxs : List Ctx := [.tup, .sym, .arg]

/-- All tokens. -/
def allToks : List Tok :=
  allKinds.map Tok.head ++ allKinds.flatMap fun k => allCtxs.flatMap fun c =>
    [Tok.lead k c false, Tok.lead k c true, Tok.bit k c false, Tok.bit k c true]

theorem mem_allToks (t : Tok) : t ∈ allToks := by
  rcases t with k | ⟨k, c, b⟩ | ⟨k, c, b⟩ <;>
    cases k <;> (try cases c) <;> (try cases b) <;> decide

instance : Fintype Tok := Fintype.ofList allToks mem_allToks

/-! ## The string encoding of an instance -/

/-- The binary digits of `n` after its leading digit `1`, most significant first (empty
for `n < 2`): the digits of `Nat.bits n` (least significant first, ending with the leading
`1`), reversed, without their first entry. -/
def binDigits (n : ℕ) : List Bool :=
  (Nat.bits n).reverse.tail

/-- The binary digits of a nonzero number, least significant first. -/
theorem bits_eq_cons (n : ℕ) (h : n ≠ 0) :
    Nat.bits n = (n % 2 == 1) :: Nat.bits (n / 2) := by
  have hb : Nat.bit (n % 2 == 1) (n / 2) = n := by
    rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> simp [Nat.bit, h'] <;> omega
  conv_lhs => rw [← hb]
  exact Nat.bits_append_bit _ _ (by
    intro h0
    have h1 : n = 1 := by omega
    subst h1; rfl)

/-- The defining equation of `binDigits`: the digits of `n / 2`, then the last digit of `n`. -/
theorem binDigits_eq (n : ℕ) :
    binDigits n = if n < 2 then [] else binDigits (n / 2) ++ [n % 2 == 1] := by
  unfold binDigits
  by_cases h : n < 2
  · simp only [h, ↓reduceIte]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  · simp only [h, ↓reduceIte]
    rw [bits_eq_cons n (by omega), List.reverse_cons, bits_eq_cons (n / 2) (by omega),
      List.reverse_cons]
    cases (Nat.bits (n / 2 / 2)).reverse <;> simp

/-- The tokens of a number `n` at place `c` of a block of kind `k`: exactly `numSize n`
tokens. -/
def numToks (k : Kind) (c : Ctx) (n : ℕ) : List Tok :=
  if n = 0 then [Tok.lead k c false] else Tok.lead k c true :: (binDigits n).map (Tok.bit k c)

/-- A block: a tuple of numbers and a list of atoms (for a CQ, its answer variables and its
body; for a data example, its tuple and its facts). -/
abbrev Block : Type := List ℕ × List Problem.Atom

/-- The tokens of an atom of a block of kind `k`: its relation symbol, then its arguments. -/
def atomToks (k : Kind) (a : Problem.Atom) : List Tok :=
  numToks k .sym a.1 ++ a.2.flatMap (numToks k .arg)

/-- The tokens of a block of kind `k`: `head k`, the tuple, then the atoms. -/
def blockToks (k : Kind) (b : Block) : List Tok :=
  Tok.head k :: (b.1.flatMap (numToks k .tup) ++ b.2.flatMap (atomToks k))

/-- The tokens of a list of blocks. -/
def blocksToks (bs : List (Kind × Block)) : List Tok :=
  bs.flatMap fun p => blockToks p.1 p.2

/-- The blocks of an instance: the query, the positive examples, the negative examples,
and the candidate, in this order. -/
def toBlocks (x : Problem.Instance) : List (Kind × Block) :=
  (Kind.query, (x.query.answer, x.query.body)) ::
    (x.pos.map (fun e => (Kind.pos, (e.tuple, e.facts))) ++
      x.neg.map (fun e => (Kind.neg, (e.tuple, e.facts))) ++
      [(Kind.cand, (x.candidate.answer, x.candidate.body))])

/-- The string encoding of an instance. -/
def serialize (x : Problem.Instance) : List Tok :=
  blocksToks (toBlocks x)


/-! ## Numbers -/

/-- Appending the binary digit `b` to `v`. -/
def bump (b : Bool) (v : ℕ) : ℕ := 2 * v + b.toNat

theorem binDigits_bump (b : Bool) {v : ℕ} (hv : 1 ≤ v) :
    binDigits (bump b v) = binDigits v ++ [b] := by
  rw [binDigits_eq]
  have h1 : ¬ bump b v < 2 := by unfold bump; omega
  have h2 : bump b v / 2 = v := by unfold bump; cases b <;> simp; omega
  have h3 : (bump b v % 2 == 1) = b := by unfold bump; cases b <;> simp
  simp only [h1, ↓reduceIte, h2, h3]

theorem numToks_bump (k : Kind) (c : Ctx) (b : Bool) {v : ℕ} (hv : 1 ≤ v) :
    numToks k c (bump b v) = numToks k c v ++ [Tok.bit k c b] := by
  have h1 : bump b v ≠ 0 := by unfold bump; omega
  have h2 : v ≠ 0 := by omega
  simp [numToks, h1, h2, binDigits_bump b hv]

theorem foldl_bump_binDigits (n : ℕ) (hn : 1 ≤ n) :
    (binDigits n).foldl (fun v b => bump b v) 1 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [binDigits_eq]
    by_cases h : n < 2
    · simp only [h, ↓reduceIte, List.foldl_nil]; omega
    · simp only [h, ↓reduceIte]
      rw [List.foldl_append, ih (n / 2) (by omega) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, bump]
      rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> simp [h'] <;> omega

theorem length_binDigits (n : ℕ) (hn : 1 ≤ n) : (binDigits n).length + 1 = Nat.size n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [binDigits_eq]
    by_cases h : n < 2
    · simp only [h, ↓reduceIte]
      have : n = 1 := by omega
      subst this; rfl
    · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]
      have ih' := ih (n / 2) (by omega) (by omega)
      have hb : Nat.bit (Nat.bodd n) (Nat.div2 n) = n := Nat.bit_bodd_div2 n
      have hs := Nat.size_bit (b := Nat.bodd n) (n := Nat.div2 n) (by rw [hb]; omega)
      rw [hb, Nat.div2_val] at hs
      omega

theorem length_numToks (k : Kind) (c : Ctx) (n : ℕ) :
    (numToks k c n).length = Problem.numSize n := by
  unfold numToks Problem.numSize
  by_cases h : n = 0
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have := length_binDigits n (by omega)
    have h2 : 1 ≤ Nat.size n := by omega
    simp; omega


/-! ## Local constraints on consecutive tokens -/

/-- The kinds of two consecutive blocks: the query, then the positive examples, then the
negative examples, then the candidate. -/
def kindNext : Kind → Kind → Bool
  | .query, .pos | .query, .neg | .query, .cand
  | .pos, .pos | .pos, .neg | .pos, .cand
  | .neg, .neg | .neg, .cand => true
  | _, _ => false

/-- The places of two consecutive numbers of a block: the tuple comes first, then the atoms,
each one a relation symbol followed by its arguments. -/
def ctxNext : Ctx → Ctx → Bool
  | .tup, .tup | .tup, .sym | .sym, .sym | .sym, .arg | .arg, .sym | .arg, .arg => true
  | _, _ => false

/-- What a token tells about the position reached in the string: just after the head of a
block of kind `k`, or inside a number at place `c` of a block of kind `k` (`open_` when
further binary digits may follow, i.e. the number read so far is not `0`). -/
inductive Phase
  | atHead (k : Kind)
  | inNum (k : Kind) (c : Ctx) (open_ : Bool)

/-- The phase reached after reading a token. -/
def phase : Tok → Phase
  | .head k => .atHead k
  | .lead k c o => .inNum k c o
  | .bit k c _ => .inNum k c true

/-- The kind of the block of a phase. -/
def Phase.kind : Phase → Kind
  | .atHead k => k
  | .inNum k _ _ => k

/-- The kind of the block of a token. -/
def Tok.kind : Tok → Kind
  | .head k => k
  | .lead k _ _ => k
  | .bit k _ _ => k

/-- Which token may follow in a given phase. -/
def allowedP : Phase → Tok → Bool
  | .atHead k, .head k' => kindNext k k'
  | .atHead k, .lead k' c _ => k == k' && c != .arg
  | .atHead _, .bit _ _ _ => false
  | .inNum k _ _, .head k' => kindNext k k'
  | .inNum k c _, .lead k' c' _ => k == k' && ctxNext c c'
  | .inNum k c o, .bit k' c' _ => o && k == k' && c == c'

/-- The token `t` may follow the token `a`. -/
def allowed (a t : Tok) : Bool := allowedP (phase a) t

/-- The token may end the string: it belongs to the candidate block. -/
def final (t : Tok) : Bool := t.kind == .cand

/-- The strings satisfying the local constraints: the first token is the head of the query
block, consecutive tokens are allowed, and the last token belongs to the candidate block. -/
def Valid (w : List Tok) : Prop :=
  w.head? = some (.head .query) ∧ w.IsChain (fun a t => allowed a t = true) ∧
    ∀ t ∈ w.getLast?, final t = true

/-! ## Reading a string back token by token: the builder

The builder reads a string one token at a time; the strings it reads back to an instance are
characterized below (`exists_of_valid`). The decoder itself reads strings with the parser of
the next section. -/

/-- Apply `f` to the last element of a list. -/
def mapLast {α : Type} (f : α → α) : List α → List α
  | [] => []
  | [a] => [f a]
  | a :: b :: l => a :: mapLast f (b :: l)

theorem mapLast_append_singleton {α : Type} (f : α → α) :
    ∀ (l : List α) (a : α), mapLast f (l ++ [a]) = l ++ [f a]
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, a => by
    show x :: mapLast f (y :: l ++ [a]) = _
    rw [mapLast_append_singleton f (y :: l) a]
    rfl

/-- The effect of a token other than a head on the block being read. -/
def stepBlock : Tok → Block → Block
  | .lead _ .tup o, (t, as) => (t ++ [o.toNat], as)
  | .lead _ .sym o, (t, as) => (t, as ++ [(o.toNat, [])])
  | .lead _ .arg o, (t, as) => (t, mapLast (fun a => (a.1, a.2 ++ [o.toNat])) as)
  | .bit _ .tup b, (t, as) => (mapLast (bump b) t, as)
  | .bit _ .sym b, (t, as) => (t, mapLast (fun a => (bump b a.1, a.2)) as)
  | .bit _ .arg b, (t, as) => (t, mapLast (fun a => (a.1, mapLast (bump b) a.2)) as)
  | .head _, b => b

/-- The effect of a token on the list of blocks read so far: a head opens a new block,
any other token updates the last block. -/
def step (st : List (Kind × Block)) : Tok → List (Kind × Block)
  | .head k => st ++ [(k, ([], []))]
  | t => mapLast (fun p => (p.1, stepBlock t p.2)) st

/-- The blocks read from a string. -/
def build (w : List Tok) : List (Kind × Block) := w.foldl step []

/-- The data example of a block. -/
def toEx (b : Block) : Problem.DataExample := ⟨b.2, b.1⟩

/-- The CQ of a block. -/
def toCQ (b : Block) : Problem.CQ := ⟨b.1, b.2⟩

/-- The instance of a list of blocks: the first block (of kind `query`) is the query, the last
one (of kind `cand`) the candidate, and the blocks in between of kind `pos` and `neg` the
positive and negative examples. -/
def ofBlocks : List (Kind × Block) → Option Problem.Instance
  | (.query, qb) :: rest =>
    match rest.getLast? with
    | some (.cand, cb) =>
      some ⟨toCQ qb, ((rest.dropLast).filter (·.1 == .pos)).map (fun p => toEx p.2),
        ((rest.dropLast).filter (·.1 == .neg)).map (fun p => toEx p.2), toCQ cb⟩
    | _ => none
  | _ => none

/-! ## Reading a string back: the parser -/

/-- The segments of a list, each one opened by an element satisfying `p`: for every element
`a` of the list with `p a`, the pair of `a` and of the elements that follow it up to the next
element satisfying `p`. The elements before the first one satisfying `p` are dropped. -/
def segments {α : Type} (p : α → Bool) : List α → List (α × List α)
  | [] => []
  | a :: l => if p a then (a, l.takeWhile fun b => !p b) :: segments p l else segments p l

/-- The token is a head. -/
def Tok.isHead : Tok → Bool
  | .head _ => true
  | _ => false

/-- The token is the leading digit of a number. -/
def Tok.isLead : Tok → Bool
  | .lead _ _ _ => true
  | _ => false

/-- The place of the number of a token (`tup` for a head). -/
def Tok.ctx : Tok → Ctx
  | .lead _ c _ => c
  | .bit _ c _ => c
  | .head _ => .tup

/-- The binary digit carried by a token (`false` for a head). -/
def Tok.digit : Tok → Bool
  | .lead _ _ o => o
  | .bit _ _ b => b
  | .head _ => false

/-- The number written by a leading digit `t` followed by the digit tokens `ds`, together
with its place. -/
def readNum (t : Tok) (ds : List Tok) : Ctx × ℕ :=
  (t.ctx, ds.foldl (fun v d => bump d.digit v) t.digit.toNat)

/-- The numbers of the body of a block, with their places: one per leading digit. -/
def readNums (body : List Tok) : List (Ctx × ℕ) :=
  (segments Tok.isLead body).map fun s => readNum s.1 s.2

/-- The block of a body: its tuple is made of the numbers at place `tup` before the first
relation symbol; every relation symbol opens an atom, whose arguments are the numbers that
follow it up to the next relation symbol. -/
def readBlock (body : List Tok) : Block :=
  (((readNums body).takeWhile fun n => n.1 == .tup).map Prod.snd,
    (segments (fun n => n.1 == .sym) (readNums body)).map fun s => (s.1.2, s.2.map Prod.snd))

/-- The blocks read from a string: one per head, of the kind of the head. -/
def readBlocks (w : List Tok) : List (Kind × Block) :=
  (segments Tok.isHead w).map fun s => (s.1.kind, readBlock s.2)


/-! ## Reading back the encoding of an instance -/

/-- The token is not a head. -/
def Tok.notHead : Tok → Bool
  | .head _ => false
  | _ => true

theorem step_of_notHead (st : List (Kind × Block)) {t : Tok} (ht : t.notHead = true) :
    step st t = mapLast (fun p => (p.1, stepBlock t p.2)) st := by
  cases t with
  | head k => simp [Tok.notHead] at ht
  | lead k c o => rfl
  | bit k c b => rfl

theorem foldl_step_noHead (st : List (Kind × Block)) :
    ∀ (w : List Tok) (_ : ∀ t ∈ w, t.notHead = true) (p : Kind × Block),
      w.foldl step (st ++ [p]) = st ++ [(p.1, w.foldl (fun b t => stepBlock t b) p.2)]
  | [], _, p => rfl
  | t :: w, hw, p => by
    simp only [List.foldl_cons]
    rw [step_of_notHead _ (hw t (by simp)), mapLast_append_singleton]
    exact foldl_step_noHead st w (fun t' ht' => hw t' (by simp [ht'])) _

theorem numToks_notHead (k : Kind) (c : Ctx) (n : ℕ) : ∀ t ∈ numToks k c n, t.notHead = true := by
  intro t ht
  unfold numToks at ht
  split at ht
  · simp only [List.mem_singleton] at ht; subst ht; rfl
  · simp only [List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨b, -, rfl⟩ <;> rfl

theorem atomToks_notHead (k : Kind) (a : Problem.Atom) :
    ∀ t ∈ atomToks k a, t.notHead = true := by
  intro t ht
  simp only [atomToks, List.mem_append, List.mem_flatMap] at ht
  rcases ht with ht | ⟨n, -, ht⟩
  · exact numToks_notHead _ _ _ t ht
  · exact numToks_notHead _ _ _ t ht

/-- Reading the binary digits of a number, at each of the three places. -/
theorem foldl_bits_tup (k : Kind) (as : List Problem.Atom) :
    ∀ (ds : List Bool) (t : List ℕ) (u : ℕ),
      (ds.map (Tok.bit k .tup)).foldl (fun b t => stepBlock t b) (t ++ [u], as) =
        (t ++ [ds.foldl (fun v b => bump b v) u], as)
  | [], _, _ => rfl
  | d :: ds, t, u => by
    simp only [List.map_cons, List.foldl_cons, stepBlock, mapLast_append_singleton]
    exact foldl_bits_tup k as ds t (bump d u)

theorem foldl_bits_sym (k : Kind) (t : List ℕ) :
    ∀ (ds : List Bool) (as : List Problem.Atom) (u : ℕ),
      (ds.map (Tok.bit k .sym)).foldl (fun b t => stepBlock t b) (t, as ++ [(u, [])]) =
        (t, as ++ [(ds.foldl (fun v b => bump b v) u, [])])
  | [], _, _ => rfl
  | d :: ds, as, u => by
    simp only [List.map_cons, List.foldl_cons, stepBlock, mapLast_append_singleton]
    exact foldl_bits_sym k t ds as (bump d u)

theorem foldl_bits_arg (k : Kind) (t : List ℕ) (as : List Problem.Atom) (s : ℕ) :
    ∀ (ds : List Bool) (args : List ℕ) (u : ℕ),
      (ds.map (Tok.bit k .arg)).foldl (fun b t => stepBlock t b) (t, as ++ [(s, args ++ [u])]) =
        (t, as ++ [(s, args ++ [ds.foldl (fun v b => bump b v) u])])
  | [], _, _ => rfl
  | d :: ds, args, u => by
    simp only [List.map_cons, List.foldl_cons, stepBlock, mapLast_append_singleton]
    exact foldl_bits_arg k t as s ds args (bump d u)

theorem foldl_num_tup (k : Kind) (as : List Problem.Atom) (t : List ℕ) (v : ℕ) :
    (numToks k .tup v).foldl (fun b t => stepBlock t b) (t, as) = (t ++ [v], as) := by
  unfold numToks
  split
  · next h => subst h; rfl
  · next h =>
    rw [List.foldl_cons]
    show List.foldl (fun b t => stepBlock t b) (t ++ [1], as) _ = _
    rw [foldl_bits_tup, foldl_bump_binDigits v (by omega)]

theorem foldl_num_sym (k : Kind) (as : List Problem.Atom) (t : List ℕ) (v : ℕ) :
    (numToks k .sym v).foldl (fun b t => stepBlock t b) (t, as) = (t, as ++ [(v, [])]) := by
  unfold numToks
  split
  · next h => subst h; rfl
  · next h =>
    rw [List.foldl_cons]
    show List.foldl (fun b t => stepBlock t b) (t, as ++ [(1, [])]) _ = _
    rw [foldl_bits_sym, foldl_bump_binDigits v (by omega)]

theorem foldl_num_arg (k : Kind) (as : List Problem.Atom) (t : List ℕ) (s : ℕ)
    (args : List ℕ) (v : ℕ) :
    (numToks k .arg v).foldl (fun b t => stepBlock t b) (t, as ++ [(s, args)]) =
      (t, as ++ [(s, args ++ [v])]) := by
  unfold numToks
  split
  · next h => subst h; simp [stepBlock, mapLast_append_singleton]
  · next h =>
    rw [List.foldl_cons]
    show List.foldl (fun b t => stepBlock t b)
      (t, mapLast (fun a => (a.1, a.2 ++ [1])) (as ++ [(s, args)])) _ = _
    rw [mapLast_append_singleton, foldl_bits_arg, foldl_bump_binDigits v (by omega)]

theorem foldl_tuple (k : Kind) (as : List Problem.Atom) :
    ∀ (l t : List ℕ),
      (l.flatMap (numToks k .tup)).foldl (fun b t => stepBlock t b) (t, as) = (t ++ l, as)
  | [], t => by simp
  | v :: l, t => by
    rw [List.flatMap_cons, List.foldl_append, foldl_num_tup, foldl_tuple k as l]
    simp

theorem foldl_args (k : Kind) (t : List ℕ) (as : List Problem.Atom) (s : ℕ) :
    ∀ (l args : List ℕ),
      (l.flatMap (numToks k .arg)).foldl (fun b t => stepBlock t b) (t, as ++ [(s, args)]) =
        (t, as ++ [(s, args ++ l)])
  | [], args => by simp
  | v :: l, args => by
    rw [List.flatMap_cons, List.foldl_append, foldl_num_arg, foldl_args k t as s l]
    simp

theorem foldl_atom (k : Kind) (t : List ℕ) (as : List Problem.Atom) (a : Problem.Atom) :
    (atomToks k a).foldl (fun b t => stepBlock t b) (t, as) = (t, as ++ [a]) := by
  rw [atomToks, List.foldl_append, foldl_num_sym, foldl_args]
  simp

theorem foldl_atoms (k : Kind) (t : List ℕ) :
    ∀ (l as : List Problem.Atom),
      (l.flatMap (atomToks k)).foldl (fun b t => stepBlock t b) (t, as) = (t, as ++ l)
  | [], as => by simp
  | a :: l, as => by
    rw [List.flatMap_cons, List.foldl_append, foldl_atom, foldl_atoms k t l]
    simp

theorem foldl_block (st : List (Kind × Block)) (k : Kind) (b : Block) :
    (blockToks k b).foldl step st = st ++ [(k, b)] := by
  rw [blockToks, List.foldl_cons]
  change List.foldl step (st ++ [(k, ([], []))]) _ = _
  rw [foldl_step_noHead]
  · rw [List.foldl_append, foldl_tuple, foldl_atoms]
    simp
  · intro t ht
    simp only [List.mem_append, List.mem_flatMap] at ht
    rcases ht with ⟨n, -, ht⟩ | ⟨a, -, ht⟩
    · exact numToks_notHead _ _ _ t ht
    · exact atomToks_notHead _ _ t ht

theorem foldl_blocks : ∀ (bs st : List (Kind × Block)),
    (blocksToks bs).foldl step st = st ++ bs
  | [], st => by simp [blocksToks]
  | p :: bs, st => by
    rw [blocksToks, List.flatMap_cons, List.foldl_append, foldl_block]
    rw [← blocksToks, foldl_blocks bs]
    simp

theorem build_blocksToks (bs : List (Kind × Block)) : build (blocksToks bs) = bs := by
  rw [build, foldl_blocks]
  simp

theorem ofBlocks_toBlocks (x : Problem.Instance) : ofBlocks (toBlocks x) = some x := by
  obtain ⟨⟨qa, qb⟩, ps, ns, ⟨ca, cb⟩⟩ := x
  simp only [toBlocks, ofBlocks]
  rw [List.getLast?_append, List.getLast?_singleton]
  simp only [Option.some_or]
  rw [List.dropLast_concat]
  simp only [List.filter_append, List.filter_map, List.map_append, List.map_map]
  have h1 : ∀ (l : List Problem.DataExample),
      List.filter ((fun x : Kind × Block => x.1 == Kind.pos) ∘
        fun e : Problem.DataExample => (Kind.neg, (e.tuple, e.facts))) l = [] := by
    intro l; simp
  have h2 : ∀ (l : List Problem.DataExample),
      List.filter ((fun x : Kind × Block => x.1 == Kind.neg) ∘
        fun e : Problem.DataExample => (Kind.pos, (e.tuple, e.facts))) l = [] := by
    intro l; simp
  have h3 : ∀ (l : List Problem.DataExample),
      List.filter ((fun x : Kind × Block => x.1 == Kind.pos) ∘
        fun e : Problem.DataExample => (Kind.pos, (e.tuple, e.facts))) l = l := by
    intro l; simp
  have h4 : ∀ (l : List Problem.DataExample),
      List.filter ((fun x : Kind × Block => x.1 == Kind.neg) ∘
        fun e : Problem.DataExample => (Kind.neg, (e.tuple, e.facts))) l = l := by
    intro l; simp
  rw [h1, h2, h3, h4]
  simp [toEx, toCQ, Function.comp_def]

theorem serialize_injective : Function.Injective serialize := by
  intro x y h
  have hx := ofBlocks_toBlocks x
  have hy := ofBlocks_toBlocks y
  rw [← build_blocksToks (toBlocks x)] at hx
  rw [← build_blocksToks (toBlocks y)] at hy
  have : some x = some y := by
    rw [← hx, ← hy]
    exact congrArg (fun w => ofBlocks (build w)) h
  exact Option.some_injective _ this


/-! ## The encoding of an instance satisfies the local constraints -/

/-- The tokens of `l` may follow one another, starting in phase `p`. -/
def ChainP : Phase → List Tok → Prop
  | _, [] => True
  | p, t :: l => allowedP p t = true ∧ ChainP (phase t) l

/-- The phase reached after reading `l` from phase `p`. -/
def endPhase : Phase → List Tok → Phase
  | p, [] => p
  | _, t :: l => endPhase (phase t) l

theorem chainP_append : ∀ (p : Phase) (l₁ l₂ : List Tok),
    ChainP p (l₁ ++ l₂) ↔ ChainP p l₁ ∧ ChainP (endPhase p l₁) l₂
  | p, [], l₂ => by simp [ChainP, endPhase]
  | p, t :: l₁, l₂ => by
    simp only [List.cons_append, ChainP, endPhase, chainP_append (phase t) l₁ l₂, and_assoc]

theorem endPhase_append : ∀ (p : Phase) (l₁ l₂ : List Tok),
    endPhase p (l₁ ++ l₂) = endPhase (endPhase p l₁) l₂
  | _, [], _ => rfl
  | _, t :: l₁, l₂ => endPhase_append (phase t) l₁ l₂

theorem isChain_iff_chainP : ∀ (a : Tok) (l : List Tok),
    (a :: l).IsChain (fun a t => allowed a t = true) ↔ ChainP (phase a) l
  | a, [] => by simp [ChainP]
  | a, b :: l => by
    rw [List.isChain_cons_cons, isChain_iff_chainP b l]
    rfl

theorem endPhase_eq_phase : ∀ (p : Phase) (l : List Tok), ∀ t ∈ l.getLast?, endPhase p l = phase t
  | _, [], t, ht => by simp at ht
  | _, [a], t, ht => by simp at ht; subst ht; rfl
  | _, a :: b :: l, t, ht => by
    rw [List.getLast?_cons_cons] at ht
    exact endPhase_eq_phase (phase b) (b :: l) t ht

theorem phase_kind (t : Tok) : (phase t).kind = t.kind := by
  cases t <;> rfl

theorem allowedP_lead (p : Phase) (k : Kind) (c : Ctx) (o : Bool) :
    allowedP p (.lead k c o) = allowedP p (.lead k c false) := by
  cases p <;> rfl

theorem allowedP_head (p : Phase) (k : Kind) : allowedP p (.head k) = kindNext p.kind k := by
  cases p <;> rfl

theorem chainP_bits (k : Kind) (c : Ctx) : ∀ ds : List Bool,
    ChainP (.inNum k c true) (ds.map (Tok.bit k c)) ∧
      endPhase (.inNum k c true) (ds.map (Tok.bit k c)) = .inNum k c true
  | [] => ⟨trivial, rfl⟩
  | d :: ds => by
    simp only [List.map_cons, ChainP, endPhase, phase]
    refine ⟨⟨by simp [allowedP], (chainP_bits k c ds).1⟩, (chainP_bits k c ds).2⟩

theorem chainP_num (p : Phase) (k : Kind) (c : Ctx) (v : ℕ)
    (h : allowedP p (.lead k c false) = true) :
    ChainP p (numToks k c v) ∧ ∃ o, endPhase p (numToks k c v) = .inNum k c o := by
  unfold numToks
  split
  · exact ⟨⟨h, trivial⟩, false, rfl⟩
  · refine ⟨⟨by rw [allowedP_lead]; exact h, (chainP_bits k c _).1⟩, true, ?_⟩
    exact (chainP_bits k c _).2

theorem chainP_nums (k : Kind) (c : Ctx) (hc : ctxNext c c = true) :
    ∀ (l : List ℕ) (p : Phase), allowedP p (.lead k c false) = true →
      ChainP p (l.flatMap (numToks k c)) ∧
        (endPhase p (l.flatMap (numToks k c)) = p ∨
          ∃ o, endPhase p (l.flatMap (numToks k c)) = .inNum k c o)
  | [], p, _ => ⟨trivial, Or.inl rfl⟩
  | v :: l, p, h => by
    obtain ⟨h1, o, h2⟩ := chainP_num p k c v h
    have h3 : allowedP (.inNum k c o) (.lead k c false) = true := by simp [allowedP, hc]
    obtain ⟨h4, h5⟩ := chainP_nums k c hc l _ h3
    rw [List.flatMap_cons, chainP_append, endPhase_append, h2]
    refine ⟨⟨h1, h4⟩, Or.inr ?_⟩
    rcases h5 with h5 | h5
    · exact ⟨o, h5⟩
    · exact h5

theorem chainP_atom (p : Phase) (k : Kind) (a : Problem.Atom)
    (h : allowedP p (.lead k .sym false) = true) :
    ChainP p (atomToks k a) ∧ ∃ c o, c ≠ .tup ∧ endPhase p (atomToks k a) = .inNum k c o := by
  obtain ⟨h1, o, h2⟩ := chainP_num p k .sym a.1 h
  have h3 : allowedP (.inNum k .sym o) (.lead k .arg false) = true := by simp [allowedP, ctxNext]
  obtain ⟨h4, h5⟩ := chainP_nums k .arg rfl a.2 _ h3
  rw [atomToks, chainP_append, endPhase_append, h2]
  refine ⟨⟨h1, h4⟩, ?_⟩
  rcases h5 with h5 | ⟨o', h5⟩
  · exact ⟨.sym, o, by decide, h5⟩
  · exact ⟨.arg, o', by decide, h5⟩

theorem chainP_atoms (k : Kind) :
    ∀ (l : List Problem.Atom) (p : Phase), allowedP p (.lead k .sym false) = true →
      ChainP p (l.flatMap (atomToks k)) ∧
        (endPhase p (l.flatMap (atomToks k)) = p ∨
          ∃ c o, c ≠ .tup ∧ endPhase p (l.flatMap (atomToks k)) = .inNum k c o)
  | [], p, _ => ⟨trivial, Or.inl rfl⟩
  | a :: l, p, h => by
    obtain ⟨h1, c, o, hc, h2⟩ := chainP_atom p k a h
    have h3 : allowedP (.inNum k c o) (.lead k .sym false) = true := by
      cases c <;> simp_all [allowedP, ctxNext]
    obtain ⟨h4, h5⟩ := chainP_atoms k l _ h3
    rw [List.flatMap_cons, chainP_append, endPhase_append, h2]
    refine ⟨⟨h1, h4⟩, Or.inr ?_⟩
    rcases h5 with h5 | h5
    · exact ⟨c, o, hc, h5⟩
    · exact h5

theorem chainP_blockBody (k : Kind) (b : Block) :
    ChainP (.atHead k) (b.1.flatMap (numToks k .tup) ++ b.2.flatMap (atomToks k)) ∧
      (endPhase (.atHead k) (b.1.flatMap (numToks k .tup) ++ b.2.flatMap (atomToks k))).kind =
        k := by
  have h0 : allowedP (.atHead k) (.lead k .tup false) = true := by simp [allowedP]
  obtain ⟨h1, h2⟩ := chainP_nums k .tup rfl b.1 _ h0
  have h3 : allowedP (endPhase (.atHead k) (b.1.flatMap (numToks k .tup)))
      (.lead k .sym false) = true := by
    rcases h2 with h2 | ⟨o, h2⟩ <;> rw [h2] <;> simp [allowedP, ctxNext]
  obtain ⟨h4, h5⟩ := chainP_atoms k b.2 _ h3
  rw [chainP_append, endPhase_append]
  refine ⟨⟨h1, h4⟩, ?_⟩
  rcases h5 with h5 | ⟨c, o, -, h5⟩ <;> rw [h5]
  · rcases h2 with h2 | ⟨o, h2⟩ <;> rw [h2] <;> rfl
  · rfl

theorem chainP_block (p : Phase) (k : Kind) (b : Block) (h : kindNext p.kind k = true) :
    ChainP p (blockToks k b) ∧ (endPhase p (blockToks k b)).kind = k := by
  rw [blockToks]
  simp only [ChainP, endPhase, phase]
  exact ⟨⟨by rw [allowedP_head]; exact h, (chainP_blockBody k b).1⟩, (chainP_blockBody k b).2⟩

theorem chainP_blocks (k : Kind) (hk : kindNext k k = true) :
    ∀ (l : List (Kind × Block)) (_ : ∀ q ∈ l, q.1 = k) (p : Phase), kindNext p.kind k = true →
      ChainP p (blocksToks l) ∧
        (endPhase p (blocksToks l) = p ∨ (endPhase p (blocksToks l)).kind = k)
  | [], _, p, _ => ⟨trivial, Or.inl rfl⟩
  | q :: l, hl, p, h => by
    have hq : q.1 = k := hl q (by simp)
    obtain ⟨h1, h2⟩ := chainP_block p q.1 q.2 (by rw [hq]; exact h)
    obtain ⟨h4, h5⟩ := chainP_blocks k hk l (fun q' hq' => hl q' (by simp [hq'])) _
      (by rw [h2, hq]; exact hk)
    rw [blocksToks, List.flatMap_cons, chainP_append, endPhase_append, ← blocksToks]
    refine ⟨⟨h1, h4⟩, Or.inr ?_⟩
    rcases h5 with h5 | h5
    · rw [h5, h2, hq]
    · exact h5

theorem blocksToks_append (l₁ l₂ : List (Kind × Block)) :
    blocksToks (l₁ ++ l₂) = blocksToks l₁ ++ blocksToks l₂ := by
  simp [blocksToks]

theorem valid_serialize (x : Problem.Instance) : Valid (serialize x) := by
  set P := x.pos.map (fun e => (Kind.pos, (e.tuple, e.facts))) with hP
  set N := x.neg.map (fun e => (Kind.neg, (e.tuple, e.facts))) with hN
  have hser : serialize x = Tok.head .query ::
      ((x.query.answer.flatMap (numToks .query .tup) ++
        x.query.body.flatMap (atomToks .query)) ++
        (blocksToks P ++ (blocksToks N ++ blockToks .cand (x.candidate.answer, x.candidate.body)))) := by
    simp only [serialize, toBlocks]
    simp [blocksToks, blockToks, hP, hN]
  have hPk : ∀ q ∈ P, q.1 = .pos := by simp [hP]
  have hNk : ∀ q ∈ N, q.1 = .neg := by simp [hN]
  obtain ⟨c1, e1⟩ := chainP_blockBody .query (x.query.answer, x.query.body)
  obtain ⟨c2, e2⟩ := chainP_blocks .pos rfl P hPk _ (by rw [e1]; rfl)
  set p2 := endPhase (.atHead .query) (x.query.answer.flatMap (numToks .query .tup) ++
        x.query.body.flatMap (atomToks .query)) with hp2
  have k2' : (endPhase p2 (blocksToks P)).kind = .query ∨
      (endPhase p2 (blocksToks P)).kind = .pos := by
    rcases e2 with e2 | e2
    · rw [e2]; exact Or.inl e1
    · exact Or.inr e2
  obtain ⟨c3, e3⟩ := chainP_blocks .neg rfl N hNk _ (by rcases k2' with h | h <;> rw [h] <;> rfl)
  have k3 : (endPhase (endPhase p2 (blocksToks P)) (blocksToks N)).kind = .query ∨
      (endPhase (endPhase p2 (blocksToks P)) (blocksToks N)).kind = .pos ∨
      (endPhase (endPhase p2 (blocksToks P)) (blocksToks N)).kind = .neg := by
    rcases e3 with e3 | e3
    · rw [e3]; rcases k2' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr e3)
  obtain ⟨c4, e4⟩ := chainP_block _ .cand (x.candidate.answer, x.candidate.body)
    (by rcases k3 with h | h | h <;> rw [h] <;> rfl)
  refine ⟨by rw [hser]; rfl, ?_, ?_⟩
  · rw [hser, isChain_iff_chainP]
    exact (chainP_append _ _ _).mpr ⟨c1, (chainP_append _ _ _).mpr
      ⟨c2, (chainP_append _ _ _).mpr ⟨c3, c4⟩⟩⟩
  · intro t ht
    rw [hser] at ht
    have h0 := endPhase_eq_phase (.atHead .cand) _ t ht
    change endPhase (.atHead .query) _ = phase t at h0
    rw [final, ← phase_kind, ← h0]
    simp only [endPhase_append]
    rw [← endPhase_append (.atHead .query) (x.query.answer.flatMap _), ← hp2, e4]
    rfl


/-! ## Every string satisfying the local constraints encodes an instance -/

/-- The shape of the block being read, given the phase reached. -/
def BShape : Phase → Block → Prop
  | .atHead _, b => b = ([], [])
  | .inNum _ .tup o, b => ∃ t v, b = (t ++ [v], []) ∧ (o = true → 1 ≤ v)
  | .inNum _ .sym o, b => ∃ t as v, b = (t, as ++ [(v, [])]) ∧ (o = true → 1 ≤ v)
  | .inNum _ .arg o, b =>
    ∃ t as s args v, b = (t, as ++ [(s, args ++ [v])]) ∧ (o = true → 1 ≤ v)

theorem numToks_toNat (k : Kind) (c : Ctx) (o : Bool) :
    numToks k c o.toNat = [Tok.lead k c o] := by
  cases o
  · rfl
  · simp [numToks, binDigits_eq]

theorem one_le_toNat (o : Bool) : o = true → 1 ≤ o.toNat := by
  rintro rfl; rfl

theorem stepBlock_spec (p : Phase) (b : Block) (t : Tok) (hb : BShape p b)
    (ht : allowedP p t = true) (hnh : t.notHead = true) :
    blockToks p.kind (stepBlock t b) = blockToks p.kind b ++ [t] ∧
      BShape (phase t) (stepBlock t b) ∧ (phase t).kind = p.kind := by
  rcases p with k | ⟨k, c, o⟩
  · simp only [BShape] at hb
    subst hb
    rcases t with k' | ⟨k', c', o'⟩ | ⟨k', c', b'⟩
    · simp [Tok.notHead] at hnh
    · simp only [allowedP, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ht
      obtain ⟨rfl, hc'⟩ := ht
      cases c'
      · refine ⟨?_, ⟨[], o'.toNat, rfl, one_le_toNat o'⟩, rfl⟩
        simp [stepBlock, blockToks, numToks_toNat, Phase.kind]
      · refine ⟨?_, ⟨[], [], o'.toNat, rfl, one_le_toNat o'⟩, rfl⟩
        simp [stepBlock, blockToks, atomToks, numToks_toNat, Phase.kind]
      · exact absurd rfl hc'
    · simp [allowedP] at ht
  · rcases t with k' | ⟨k', c', o'⟩ | ⟨k', c', b'⟩
    · simp [Tok.notHead] at hnh
    · simp only [allowedP, Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨rfl, hcc⟩ := ht
      cases c <;> cases c' <;> simp [ctxNext] at hcc
      · obtain ⟨t, v, rfl, -⟩ := hb
        refine ⟨?_, ⟨t ++ [v], o'.toNat, rfl, one_le_toNat o'⟩, rfl⟩
        simp [stepBlock, blockToks, numToks_toNat, Phase.kind]
      · obtain ⟨t, v, rfl, -⟩ := hb
        refine ⟨?_, ⟨t ++ [v], [], o'.toNat, rfl, one_le_toNat o'⟩, rfl⟩
        simp [stepBlock, blockToks, atomToks, numToks_toNat, Phase.kind]
      · obtain ⟨t, as, v, rfl, -⟩ := hb
        refine ⟨?_, ⟨t, as ++ [(v, [])], o'.toNat, rfl, one_le_toNat o'⟩, rfl⟩
        simp [stepBlock, blockToks, atomToks, numToks_toNat, Phase.kind]
      · obtain ⟨t, as, v, rfl, -⟩ := hb
        refine ⟨?_, ⟨t, as, v, [], o'.toNat, ?_, one_le_toNat o'⟩, rfl⟩
        · simp [stepBlock, blockToks, atomToks, numToks_toNat, Phase.kind,
            mapLast_append_singleton]
        · simp [stepBlock, mapLast_append_singleton]
      · obtain ⟨t, as, s, args, v, rfl, -⟩ := hb
        refine ⟨?_, ⟨t, as ++ [(s, args ++ [v])], o'.toNat, rfl, one_le_toNat o'⟩, rfl⟩
        simp [stepBlock, blockToks, atomToks, numToks_toNat, Phase.kind]
      · obtain ⟨t, as, s, args, v, rfl, -⟩ := hb
        refine ⟨?_, ⟨t, as, s, args ++ [v], o'.toNat, ?_, one_le_toNat o'⟩, rfl⟩
        · simp [stepBlock, blockToks, atomToks, numToks_toNat, Phase.kind,
            mapLast_append_singleton]
        · simp [stepBlock, mapLast_append_singleton]
    · simp only [allowedP, Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht
      cases c
      · obtain ⟨t, v, rfl, hv⟩ := hb
        have hv := hv rfl
        refine ⟨?_, ⟨t, bump b' v, ?_, fun _ => by unfold bump; omega⟩, rfl⟩
        · simp [stepBlock, blockToks, mapLast_append_singleton, numToks_bump _ _ _ hv,
            Phase.kind]
        · simp [stepBlock, mapLast_append_singleton]
      · obtain ⟨t, as, v, rfl, hv⟩ := hb
        have hv := hv rfl
        refine ⟨?_, ⟨t, as, bump b' v, ?_, fun _ => by unfold bump; omega⟩, rfl⟩
        · simp [stepBlock, blockToks, atomToks, mapLast_append_singleton,
            numToks_bump _ _ _ hv, Phase.kind]
        · simp [stepBlock, mapLast_append_singleton]
      · obtain ⟨t, as, s, args, v, rfl, hv⟩ := hb
        have hv := hv rfl
        refine ⟨?_, ⟨t, as, s, args, bump b' v, ?_, fun _ => by unfold bump; omega⟩, rfl⟩
        · simp [stepBlock, blockToks, atomToks, mapLast_append_singleton,
            numToks_bump _ _ _ hv, Phase.kind]
        · simp [stepBlock, mapLast_append_singleton]


/-- The invariant of the builder, in phase `p`: the last block read has the kind of `p` and
the shape given by `p`, and the kinds of the blocks read so far follow `kindNext`, starting
with the query. -/
def Inv (p : Phase) (st : List (Kind × Block)) : Prop :=
  ∃ bs b, st = bs ++ [(p.kind, b)] ∧ BShape p b ∧
    (bs.map Prod.fst ++ [p.kind]).IsChain (fun a b => kindNext a b = true) ∧
    (bs.map Prod.fst ++ [p.kind]).head? = some .query

theorem inv_step (p : Phase) (st : List (Kind × Block)) (t : Tok) (hinv : Inv p st)
    (ht : allowedP p t = true) :
    Inv (phase t) (step st t) ∧ blocksToks (step st t) = blocksToks st ++ [t] := by
  obtain ⟨bs, b, rfl, hb, hc, hh⟩ := hinv
  cases t with
  | head k' =>
    rw [allowedP_head] at ht
    refine ⟨⟨bs ++ [(p.kind, b)], ([], []), rfl, rfl, ?_, ?_⟩, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.isChain_append]
      refine ⟨hc, List.isChain_singleton _, ?_⟩
      intro x hx y hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      exact ht
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.head?_append, hh]
      rfl
    · simp [step, blocksToks, blockToks]
  | lead k' c' o' =>
    obtain ⟨h1, h2, h3⟩ := stepBlock_spec p b _ hb ht rfl
    refine ⟨⟨bs, stepBlock (.lead k' c' o') b, ?_, h2, by rw [h3]; exact hc,
      by rw [h3]; exact hh⟩, ?_⟩
    · show mapLast _ _ = _
      rw [mapLast_append_singleton, h3]
    · show blocksToks (mapLast _ _) = _
      rw [mapLast_append_singleton]
      simp only [blocksToks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rw [h1]
  | bit k' c' b' =>
    obtain ⟨h1, h2, h3⟩ := stepBlock_spec p b _ hb ht rfl
    refine ⟨⟨bs, stepBlock (.bit k' c' b') b, ?_, h2, by rw [h3]; exact hc,
      by rw [h3]; exact hh⟩, ?_⟩
    · show mapLast _ _ = _
      rw [mapLast_append_singleton, h3]
    · show blocksToks (mapLast _ _) = _
      rw [mapLast_append_singleton]
      simp only [blocksToks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      rw [h1]

theorem build_spec : ∀ (u : List Tok) (p : Phase) (st : List (Kind × Block)), Inv p st →
    ChainP p u → Inv (endPhase p u) (u.foldl step st) ∧
      blocksToks (u.foldl step st) = blocksToks st ++ u
  | [], _, _, h, _ => ⟨h, by simp⟩
  | t :: u, p, st, h, ⟨ht, hu⟩ => by
    obtain ⟨h1, h2⟩ := inv_step p st t h ht
    obtain ⟨h3, h4⟩ := build_spec u (phase t) (step st t) h1 hu
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2]
    simp

theorem kinds_allNeg : ∀ (mid : List (Kind × Block)),
    (Kind.neg :: (mid.map Prod.fst ++ [Kind.cand])).IsChain (fun a b => kindNext a b = true) →
      ∀ q ∈ mid, q.1 = .neg
  | [], _ => by simp
  | q :: mid, h => by
    rw [List.map_cons, List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨h1, h2⟩ := h
    have hq : q.1 = .neg := by
      cases hk : q.1 <;> simp only [hk] at h1 h2 <;>
        first | rfl | (simp [kindNext] at h1; done) | (cases mid <;> simp [kindNext] at h2)
    intro q' hq'
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hq
    · rw [hq] at h2
      exact kinds_allNeg mid h2 q' hq'

theorem kinds_sorted : ∀ (mid : List (Kind × Block)) (k0 : Kind), (k0 = .query ∨ k0 = .pos) →
    (k0 :: (mid.map Prod.fst ++ [Kind.cand])).IsChain (fun a b => kindNext a b = true) →
      mid.filter (·.1 == .pos) ++ mid.filter (·.1 == .neg) = mid
  | [], _, _, _ => rfl
  | q :: mid, k0, hk0, h => by
    rw [List.map_cons, List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨h1, h2⟩ := h
    rcases hk : q.1
    · rw [hk] at h1; rcases hk0 with rfl | rfl <;> simp [kindNext] at h1
    · rw [hk] at h2
      have := kinds_sorted mid .pos (Or.inr rfl) h2
      simp [hk, this]
    · rw [hk] at h2
      have hneg := kinds_allNeg mid h2
      have e1 : mid.filter (·.1 == .pos) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha; simp [hneg a ha]
      have e2 : mid.filter (·.1 == .neg) = mid := by
        rw [List.filter_eq_self]
        intro a ha; simp [hneg a ha]
      simp [hk, e1, e2]
    · rw [hk] at h2
      cases mid <;> simp [kindNext] at h2

theorem ofBlocks_spec (bs : List (Kind × Block)) (cb : Block)
    (hc : (bs.map Prod.fst ++ [Kind.cand]).IsChain (fun a b => kindNext a b = true))
    (hh : (bs.map Prod.fst ++ [Kind.cand]).head? = some .query) :
    ∃ x, ofBlocks (bs ++ [(.cand, cb)]) = some x ∧ toBlocks x = bs ++ [(.cand, cb)] := by
  rcases bs with _ | ⟨⟨k0, qb⟩, mid⟩
  · simp at hh
  · simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hs := kinds_sorted mid .query (Or.inl rfl) hc
    refine ⟨⟨toCQ qb, (mid.filter (·.1 == .pos)).map (fun p => toEx p.2),
      (mid.filter (·.1 == .neg)).map (fun p => toEx p.2), toCQ cb⟩, ?_, ?_⟩
    · simp only [List.cons_append, ofBlocks]
      rw [List.getLast?_append, List.getLast?_singleton]
      simp only [Option.some_or, List.dropLast_concat]
    · simp only [toBlocks, toCQ, toEx, List.map_map, Function.comp_def,
        List.cons_append, List.cons.injEq, true_and]
      have hp : List.map (fun p : Kind × Block => (Kind.pos, p.2.1, p.2.2))
          (mid.filter (·.1 == .pos)) = mid.filter (·.1 == .pos) := by
        rw [List.map_congr_left (g := id), List.map_id]
        intro a ha
        simp only [List.mem_filter, beq_iff_eq] at ha
        simp [← ha.2]
      have hn : List.map (fun p : Kind × Block => (Kind.neg, p.2.1, p.2.2))
          (mid.filter (·.1 == .neg)) = mid.filter (·.1 == .neg) := by
        rw [List.map_congr_left (g := id), List.map_id]
        intro a ha
        simp only [List.mem_filter, beq_iff_eq] at ha
        simp [← ha.2]
      rw [hp, hn, hs]

theorem exists_of_valid (w : List Tok) (hw : Valid w) :
    ∃ x, ofBlocks (build w) = some x ∧ serialize x = w := by
  obtain ⟨hh, hc, hl⟩ := hw
  rcases w with _ | ⟨a, u⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [isChain_iff_chainP] at hc
    have h0 : Inv (.atHead .query) [(.query, ([], []))] :=
      ⟨[], ([], []), rfl, rfl, by simp, rfl⟩
    obtain ⟨h1, h2⟩ := build_spec u _ _ h0 hc
    have hb : build (Tok.head .query :: u) = u.foldl step [(.query, ([], []))] := rfl
    obtain ⟨t, ht⟩ : ∃ t, t ∈ (Tok.head Kind.query :: u).getLast? := by
      simp [List.getLast?_cons]
    have hk : (endPhase (.atHead .query) u).kind = .cand := by
      have h3 := endPhase_eq_phase (.atHead .cand) _ t ht
      change endPhase (.atHead .query) u = phase t at h3
      have h4 := hl t ht
      simp only [final, beq_iff_eq] at h4
      rw [h3, phase_kind, h4]
    obtain ⟨bs, b, hst, -, hkc, hkh⟩ := h1
    rw [hk] at hst hkc hkh
    obtain ⟨x, hx1, hx2⟩ := ofBlocks_spec bs b hkc hkh
    refine ⟨x, by rw [hb, hst]; exact hx1, ?_⟩
    rw [serialize, hx2, ← hst, h2]
    rfl

theorem valid_iff (w : List Tok) : Valid w ↔ ∃ x, serialize x = w :=
  ⟨fun h => (exists_of_valid w h).imp fun _ h => h.2, fun ⟨x, hx⟩ => hx ▸ valid_serialize x⟩


/-! ## The parser reads back the encoding of an instance -/

section Parser

variable {α : Type}

theorem segments_of_false (p : α → Bool) :
    ∀ (u r : List α), (∀ t ∈ u, p t = false) → segments p (u ++ r) = segments p r
  | [], _, _ => rfl
  | a :: u, r, h => by
    rw [List.cons_append, segments, h a (by simp), ite_eq_right (by simp)]
    exact segments_of_false p u r (fun t ht => h t (by simp [ht]))

theorem takeWhile_append_of (q : α → Bool) :
    ∀ (u r : List α), (∀ t ∈ u, q t = true) → (∀ a ∈ r.head?, q a = false) →
      (u ++ r).takeWhile q = u
  | [], [], _, _ => rfl
  | [], a :: r, _, h => by simp [h a rfl]
  | a :: u, r, hu, hr => by
    rw [List.cons_append, List.takeWhile_cons, hu a (by simp), ite_eq_left rfl,
      takeWhile_append_of q u r (fun t ht => hu t (by simp [ht])) hr]

theorem head?_flatMap_cons (segs : List (α × List α)) :
    ∀ a ∈ (segs.flatMap fun s => s.1 :: s.2).head?, ∃ s ∈ segs, a = s.1 := by
  intro a ha
  rcases segs with _ | ⟨s, segs⟩
  · simp at ha
  · simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.mem_def,
      Option.some.injEq] at ha
    exact ⟨s, by simp, ha.symm⟩

theorem segments_flatMap (p : α → Bool) :
    ∀ segs : List (α × List α), (∀ s ∈ segs, p s.1 = true ∧ ∀ t ∈ s.2, p t = false) →
      segments p (segs.flatMap fun s => s.1 :: s.2) = segs
  | [], _ => rfl
  | s :: segs, h => by
    have hs := h s (by simp)
    have hrest : ∀ s' ∈ segs, p s'.1 = true ∧ ∀ t ∈ s'.2, p t = false :=
      fun s' hs' => h s' (by simp [hs'])
    rw [List.flatMap_cons, List.cons_append, segments, ite_eq_left hs.1,
      segments_of_false p _ _ hs.2, segments_flatMap p segs hrest,
      takeWhile_append_of _ _ _ (fun t ht => by simp [hs.2 t ht])]
    intro a ha
    obtain ⟨s', hs', rfl⟩ := head?_flatMap_cons segs a ha
    simp [(hrest s' hs').1]

end Parser

/-- The leading digit of a number and the digit tokens that follow it. -/
def numSeg (k : Kind) (c : Ctx) (n : ℕ) : Tok × List Tok :=
  if n = 0 then (Tok.lead k c false, []) else (Tok.lead k c true, (binDigits n).map (Tok.bit k c))

theorem numToks_eq (k : Kind) (c : Ctx) (n : ℕ) :
    numToks k c n = (numSeg k c n).1 :: (numSeg k c n).2 := by
  unfold numToks numSeg
  split <;> rfl

theorem numSeg_spec (k : Kind) (c : Ctx) (n : ℕ) :
    (numSeg k c n).1.isLead = true ∧ (numSeg k c n).1.notHead = true ∧
      ∀ t ∈ (numSeg k c n).2, t.isLead = false ∧ t.notHead = true := by
  unfold numSeg
  split
  · simp [Tok.isLead, Tok.notHead]
  · simp only [List.mem_map]
    refine ⟨rfl, rfl, ?_⟩
    rintro t ⟨b, -, rfl⟩
    exact ⟨rfl, rfl⟩

theorem readNum_numSeg (k : Kind) (c : Ctx) (n : ℕ) :
    readNum (numSeg k c n).1 (numSeg k c n).2 = (c, n) := by
  unfold numSeg readNum
  split
  · next h => subst h; rfl
  · next h =>
    simp only [Tok.ctx, Tok.digit, Bool.toNat_true, List.foldl_map]
    rw [foldl_bump_binDigits n (by omega)]

/-- The segments of the numbers of a block body, in order. -/
def blockSegs (k : Kind) (b : Block) : List (Tok × List Tok) :=
  b.1.map (numSeg k .tup) ++
    b.2.flatMap fun a => numSeg k .sym a.1 :: a.2.map (numSeg k .arg)

theorem blockBody_eq (k : Kind) (b : Block) :
    b.1.flatMap (numToks k .tup) ++ b.2.flatMap (atomToks k) =
      (blockSegs k b).flatMap fun s => s.1 :: s.2 := by
  have h1 : ∀ c, numToks k c = fun n => (numSeg k c n).1 :: (numSeg k c n).2 :=
    fun c => funext (numToks_eq k c)
  have h2 : atomToks k = fun a => numToks k .sym a.1 ++ a.2.flatMap (numToks k .arg) := rfl
  simp only [blockSegs, List.flatMap_append, List.flatMap_map, h2, h1, List.flatMap_assoc,
    List.flatMap_cons, List.cons_append]

theorem blockSegs_spec (k : Kind) (b : Block) :
    ∀ s ∈ blockSegs k b, s.1.isLead = true ∧ ∀ t ∈ s.2, t.isLead = false := by
  have h : ∀ c n, ∀ s, s = numSeg k c n →
      s.1.isLead = true ∧ ∀ t ∈ s.2, t.isLead = false := by
    rintro c n s rfl
    exact ⟨(numSeg_spec k c n).1, fun t ht => ((numSeg_spec k c n).2.2 t ht).1⟩
  intro s hs
  simp only [blockSegs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons] at hs
  rcases hs with ⟨n, -, rfl⟩ | ⟨a, -, rfl | ⟨n, -, rfl⟩⟩
  · exact h _ _ _ rfl
  · exact h _ _ _ rfl
  · exact h _ _ _ rfl

theorem readNums_blockBody (k : Kind) (b : Block) :
    readNums (b.1.flatMap (numToks k .tup) ++ b.2.flatMap (atomToks k)) =
      b.1.map (fun n => (Ctx.tup, n)) ++
        b.2.flatMap fun a => (Ctx.sym, a.1) :: a.2.map fun n => (Ctx.arg, n) := by
  rw [readNums, blockBody_eq, segments_flatMap _ _ (blockSegs_spec k b)]
  simp [blockSegs, List.map_flatMap, Function.comp_def, readNum_numSeg]

theorem readBlock_blockBody (k : Kind) (b : Block) :
    readBlock (b.1.flatMap (numToks k .tup) ++ b.2.flatMap (atomToks k)) = b := by
  rw [readBlock, readNums_blockBody]
  have hatoms : (b.2.flatMap fun a => (Ctx.sym, a.1) :: a.2.map fun n => (Ctx.arg, n)) =
      (b.2.map fun a => ((Ctx.sym, a.1), a.2.map fun n => (Ctx.arg, n))).flatMap
        fun s => s.1 :: s.2 := by
    simp [List.flatMap_map]
  have hsegs : ∀ s ∈ b.2.map (fun a => ((Ctx.sym, a.1), a.2.map fun n => (Ctx.arg, n))),
      (fun n : Ctx × ℕ => n.1 == Ctx.sym) s.1 = true ∧
        ∀ t ∈ s.2, (fun n : Ctx × ℕ => n.1 == Ctx.sym) t = false := by
    intro s hs
    simp only [List.mem_map] at hs
    obtain ⟨a, -, rfl⟩ := hs
    refine ⟨rfl, ?_⟩
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨n, -, rfl⟩ := ht
    rfl
  rw [takeWhile_append_of _ _ _ (by simp), segments_of_false _ _ _ (by simp), hatoms,
    segments_flatMap _ _ hsegs]
  · obtain ⟨t, as⟩ := b
    simp [List.map_map, Function.comp_def]
  · intro a ha
    rcases hb : b.2 with _ | ⟨a', as⟩
    · rw [hb] at ha; simp at ha
    · rw [hb] at ha
      simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at ha
      subst ha
      rfl

theorem readBlocks_blocksToks (bs : List (Kind × Block)) : readBlocks (blocksToks bs) = bs := by
  have hb : blocksToks bs =
      (bs.map fun p => (Tok.head p.1, p.2.1.flatMap (numToks p.1 .tup) ++
        p.2.2.flatMap (atomToks p.1))).flatMap fun s => s.1 :: s.2 := by
    simp [blocksToks, blockToks, List.flatMap_map]
  have hs : ∀ s ∈ bs.map (fun p => (Tok.head p.1, p.2.1.flatMap (numToks p.1 .tup) ++
        p.2.2.flatMap (atomToks p.1))),
      s.1.isHead = true ∧ ∀ t ∈ s.2, t.isHead = false := by
    intro s hs
    simp only [List.mem_map] at hs
    obtain ⟨p, -, rfl⟩ := hs
    refine ⟨rfl, fun t ht => ?_⟩
    have : t.notHead = true := by
      simp only [List.mem_append, List.mem_flatMap] at ht
      rcases ht with ⟨n, -, ht⟩ | ⟨a, -, ht⟩
      · exact numToks_notHead _ _ _ t ht
      · exact atomToks_notHead _ _ t ht
    cases t <;> simp_all [Tok.notHead, Tok.isHead]
  rw [readBlocks, hb, segments_flatMap _ _ hs, List.map_map]
  conv_rhs => rw [← List.map_id bs]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, Tok.kind, readBlock_blockBody, id]

theorem ofBlocks_readBlocks_serialize (x : Problem.Instance) :
    ofBlocks (readBlocks (serialize x)) = some x := by
  rw [serialize, readBlocks_blocksToks, ofBlocks_toBlocks]


/-! ## Sizes -/

/-- The number of tokens of an atom. -/
def atomLen (a : Problem.Atom) : ℕ := Problem.numSize a.1 + (a.2.map Problem.numSize).sum

/-- The size of a block, counted as in `Problem.cqSize` and `Problem.exampleSize`. -/
def blockSize (b : Block) : ℕ := Problem.listSize b.1 + (b.2.map Problem.atomSize).sum + 1

theorem one_le_numSize (n : ℕ) : 1 ≤ Problem.numSize n := le_max_right _ _

theorem length_atomToks (k : Kind) (a : Problem.Atom) : (atomToks k a).length = atomLen a := by
  simp [atomToks, atomLen, List.length_flatMap, length_numToks]

theorem length_blockToks (k : Kind) (b : Block) :
    (blockToks k b).length =
      1 + (b.1.map Problem.numSize).sum + (b.2.map atomLen).sum := by
  simp only [blockToks, List.length_cons, List.length_append, List.length_flatMap,
    length_numToks, length_atomToks]
  exact (by omega : ∀ x y : ℕ, x + y + 1 = 1 + x + y) _ _

theorem sum_map_le {α : Type} (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    ∀ l : List α, (l.map f).sum ≤ (l.map g).sum
  | [] => le_rfl
  | a :: l => by simpa using Nat.add_le_add (h a) (sum_map_le f g h l)

theorem blockLen_le (k : Kind) (b : Block) : (blockToks k b).length ≤ blockSize b := by
  rw [length_blockToks, blockSize, Problem.listSize]
  have : (b.2.map atomLen).sum ≤ (b.2.map Problem.atomSize).sum :=
    sum_map_le _ _ (fun a => by simp [atomLen, Problem.atomSize, Problem.listSize]; omega) _
  omega

theorem blockSize_le (k : Kind) (b : Block) : blockSize b ≤ 3 * (blockToks k b).length := by
  rw [length_blockToks, blockSize, Problem.listSize]
  have h : (b.2.map Problem.atomSize).sum ≤ (b.2.map fun a => 3 * atomLen a).sum :=
    sum_map_le _ _ (fun a => by
      have := one_le_numSize a.1
      simp [atomLen, Problem.atomSize, Problem.listSize]; omega) _
  rw [List.sum_map_mul_left] at h
  omega

theorem size_eq (x : Problem.Instance) :
    Problem.size x = ((toBlocks x).map fun p => blockSize p.2).sum := by
  simp only [Problem.size, toBlocks, List.map_cons, List.map_append, List.map_map,
    List.sum_cons, List.sum_append, List.map_nil, List.sum_nil]
  simp only [Function.comp_def]
  have hq : ∀ q : Problem.CQ, Problem.cqSize q = blockSize (q.answer, q.body) := fun _ => rfl
  have he' : Problem.exampleSize = fun e => blockSize (e.tuple, e.facts) := rfl
  simp only [hq, he']
  omega

theorem length_serialize (x : Problem.Instance) :
    (serialize x).length = ((toBlocks x).map fun p => (blockToks p.1 p.2).length).sum := by
  simp [serialize, blocksToks, List.length_flatMap]

theorem length_serialize_le (x : Problem.Instance) : (serialize x).length ≤ Problem.size x := by
  rw [length_serialize, size_eq]
  exact sum_map_le _ _ (fun (p : Kind × Block) => blockLen_le p.1 p.2) _

theorem size_le_length_serialize (x : Problem.Instance) :
    Problem.size x ≤ 3 * (serialize x).length := by
  rw [length_serialize, size_eq, ← List.sum_map_mul_left]
  exact sum_map_le _ _ (fun (p : Kind × Block) => blockSize_le p.1 p.2) _

/-! ## The vocabulary and the encoding -/

/-- The relation symbols: a strict linear order on the positions of the string, and one
unary predicate per token. -/
inductive Rel : ℕ → Type
  | lt : Rel 2
  | tok (t : Tok) : Rel 1

/-- The vocabulary of string encodings: a strict linear order `lt` and the unary predicates
`tok t`, one for each token `t`. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order symbol. -/
abbrev ltSym : L.Relations 2 := Rel.lt

/-- The predicate symbol of the token `t`. -/
abbrev tokSym (t : Tok) : L.Relations 1 := Rel.tok t

/-- The encoder: on the positions `Fin (serialize x).length` of the string encoding of `x`,
`lt` is the order of positions and `tok t` holds at the positions carrying `t`. -/
def encRelBool (x : Problem.Instance) :
    ∀ {n : ℕ}, L.Relations n → (Fin n → Fin (serialize x).length) → Bool
  | _, .lt, v => decide (v 0 < v 1)
  | _, .tok t, v => decide ((serialize x)[v 0] = t)

/-- The encoding of instances: the string `serialize x`, as a structure on its positions. -/
def encoding : DescriptiveComplexity.Encoding L Problem.Instance where
  size := Problem.size
  Univ x := Fin (serialize x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {_} R v := encRelBool x R v
  card_le := DescriptiveComplexity.Encoding.linear_bound (c := 1) fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have := length_serialize_le x
    omega
  le_card := DescriptiveComplexity.Encoding.linear_bound (c := 3) fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have := size_le_length_serialize x
    omega

theorem encoding_size : encoding.size = Problem.size := rfl


/-! ## Well-formedness -/

section WellFormedness

open FirstOrder Language Structure

variable {A : Type} [L.Structure A]

/-- `a` comes before `b`. -/
def Lt (a b : A) : Prop := RelMap ltSym ![a, b]

/-- The position `a` carries the token `t`. -/
def TokAt (t : Tok) (a : A) : Prop := RelMap (tokSym t) ![a]

/-- `lt` is irreflexive. -/
noncomputable def wfIrrefl : L.Sentence := fo% ∀ x, ¬ ltSym(x, x)

/-- `lt` is transitive. -/
noncomputable def wfTrans : L.Sentence :=
  fo% ∀ x y z, (ltSym(x, y) ∧ ltSym(y, z)) → ltSym(x, z)

/-- `lt` is total. -/
noncomputable def wfTotal : L.Sentence := fo% ∀ x y, ltSym(x, y) ∨ (x ≐ y ∨ ltSym(y, x))

/-- Every position carries exactly one token. -/
noncomputable def wfTok : L.Sentence :=
  fo% ∀ x, (⋁ t : Tok, (tokSym t)(x)) ∧
    (⋀ p : {p : Tok × Tok // p.1 ≠ p.2}, ¬ ((tokSym p.1.1)(x) ∧ (tokSym p.1.2)(x)))

/-- The first position carries the head of the query block. -/
noncomputable def wfFirst : L.Sentence :=
  fo% ∀ x, (∀ y, ¬ ltSym(y, x)) → (tokSym (.head .query))(x)

/-- The tokens at two consecutive positions may follow one another. -/
noncomputable def wfChain : L.Sentence :=
  fo% ∀ x y, (ltSym(x, y) ∧ (∀ z, ¬ (ltSym(x, z) ∧ ltSym(z, y)))) →
    ⋁ p : {p : Tok × Tok // allowed p.1 p.2 = true}, (tokSym p.1.1)(x) ∧ (tokSym p.1.2)(y)

/-- The last position carries a token of the candidate block. -/
noncomputable def wfLast : L.Sentence :=
  fo% ∀ x, (∀ y, ¬ ltSym(x, y)) → ⋁ t : {t : Tok // final t = true}, (tokSym t.1)(x)

/-- Well-formedness, as a Lean predicate on structures: `lt` is a strict linear order, every
element carries exactly one token, and the string read along `lt` satisfies the local
constraints of `Valid` (or is empty). -/
def WFProp (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, ¬ Lt x x) ∧ (∀ x y z : A, Lt x y → Lt y z → Lt x z) ∧
  (∀ x y : A, Lt x y ∨ x = y ∨ Lt y x) ∧
  (∀ x : A, (∃ t, TokAt t x) ∧ ∀ t t', t ≠ t' → ¬ (TokAt t x ∧ TokAt t' x)) ∧
  (∀ x : A, (∀ y, ¬ Lt y x) → TokAt (.head .query) x) ∧
  (∀ x y : A, Lt x y ∧ (∀ z, ¬ (Lt x z ∧ Lt z y)) →
    ∃ a b, allowed a b = true ∧ TokAt a x ∧ TokAt b y) ∧
  (∀ x : A, (∀ y, ¬ Lt x y) → ∃ t, final t = true ∧ TokAt t x)

end WellFormedness

/-- The well-formedness sentence: `lt` is a strict linear order, every element carries
exactly one token, and the string of tokens read along `lt` starts with the head of the query
block, has only allowed pairs of consecutive tokens, and ends with a token of the candidate
block. -/
noncomputable def wfSentence : L.Sentence :=
  wfIrrefl ⊓ wfTrans ⊓ wfTotal ⊓ wfTok ⊓ wfFirst ⊓ wfChain ⊓ wfLast

theorem fin_cons3_two {α : Type} (a b c : α) (f : Fin 0 → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → α) 2 = c := rfl

open FirstOrder Language Structure in
theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, wfIrrefl, wfTrans, wfTotal, wfTok, wfFirst, wfChain, wfLast,
    Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_iSup, Formula.realize_iInf, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.cons_zero, Fin.cons_one, fin_cons3_two, WFProp, Lt, TokAt, and_assoc, and_imp,
    Subtype.exists, Subtype.forall, Prod.exists, Prod.forall, exists_prop]

/-- The structures satisfying `wfSentence`. -/
noncomputable def wellFormed : DescriptiveComplexity.DecisionProblem L :=
  DescriptiveComplexity.DecisionProblem.ofSentence wfSentence


/-- A structure whose elements are put in order-preserving bijection `σ` with the positions
of a string `w`, each element carrying the token at its position, is well formed exactly when
`w` is empty or satisfies the local constraints. -/
theorem wfProp_iff {A : Type} [L.Structure A] (w : List Tok) (σ : A ≃ Fin w.length)
    (hlt : ∀ a b : A, Lt a b ↔ σ a < σ b) (htok : ∀ (t : Tok) (a : A), TokAt t a ↔ w[σ a] = t) :
    WFProp A ↔ (w = [] ∨ Valid w) := by
  by_cases hne : w = []
  · simp only [hne, true_or, iff_true]
    have hA : ∀ a : A, False := fun a => by
      have := (σ a).isLt
      simp [hne] at this
    exact ⟨fun a => (hA a).elim, fun a => (hA a).elim, fun a => (hA a).elim,
      fun a => (hA a).elim, fun a => (hA a).elim, fun a => (hA a).elim, fun a => (hA a).elim⟩
  have hlen : 0 < w.length := List.length_pos_iff.mpr hne
  -- the elements at given positions
  let at_ (i : ℕ) (h : i < w.length) : A := σ.symm ⟨i, h⟩
  have hat : ∀ i h, (σ (at_ i h) : ℕ) = i := fun i h => by simp [at_]
  have hmin : ∀ x : A, (∀ y, ¬ Lt y x) ↔ (σ x : ℕ) = 0 := by
    intro x
    constructor
    · intro h
      by_contra h'
      exact h (at_ ((σ x : ℕ) - 1) (by omega)) (by rw [hlt, Fin.lt_def, hat]; omega)
    · intro h y hy
      rw [hlt, Fin.lt_def] at hy
      omega
  have hmax : ∀ x : A, (∀ y, ¬ Lt x y) ↔ (σ x : ℕ) = w.length - 1 := by
    intro x
    constructor
    · intro h
      by_contra h'
      have := (σ x).isLt
      exact h (at_ ((σ x : ℕ) + 1) (by omega)) (by rw [hlt, Fin.lt_def, hat]; omega)
    · intro h y hy
      rw [hlt, Fin.lt_def] at hy
      have := (σ y).isLt
      omega
  have hsucc : ∀ x y : A, (Lt x y ∧ ∀ z, ¬ (Lt x z ∧ Lt z y)) ↔ (σ y : ℕ) = σ x + 1 := by
    intro x y
    constructor
    · rintro ⟨h1, h2⟩
      rw [hlt, Fin.lt_def] at h1
      by_contra h'
      have := (σ y).isLt
      exact h2 (at_ ((σ x : ℕ) + 1) (by omega))
        ⟨by rw [hlt, Fin.lt_def, hat]; omega, by rw [hlt, Fin.lt_def, hat]; omega⟩
    · intro h
      refine ⟨by rw [hlt, Fin.lt_def]; omega, fun z hz => ?_⟩
      rw [hlt, hlt, Fin.lt_def, Fin.lt_def] at hz
      omega
  have htok' : ∀ (t : Tok) (a : A), TokAt t a ↔ w[(σ a : ℕ)]? = some t := fun t a => by
    rw [htok, List.getElem?_eq_getElem (σ a).isLt, Option.some.injEq]
    rfl
  have htokv : ∀ a : A, TokAt (w[(σ a : ℕ)]'(σ a).isLt) a := fun a => (htok _ _).mpr rfl
  constructor
  · rintro ⟨-, -, -, -, hfirst, hchain, hlast⟩
    refine Or.inr ⟨?_, ?_, ?_⟩
    · have h := hfirst (at_ 0 hlen) ((hmin _).mpr (hat _ _))
      rw [htok', hat] at h
      rw [List.head?_eq_getElem?]
      exact h
    · rw [List.isChain_iff_getElem]
      intro i hi
      obtain ⟨a, b, hab, ha, hb⟩ := hchain (at_ i (by omega)) (at_ (i + 1) hi)
        ((hsucc _ _).mpr (by rw [hat, hat]))
      rw [htok', hat, List.getElem?_eq_getElem (by omega), Option.some.injEq] at ha hb
      rw [ha, hb]
      exact hab
    · intro t ht
      rw [List.getLast?_eq_getElem?] at ht
      obtain ⟨t', ht', h⟩ := hlast (at_ (w.length - 1) (by omega)) ((hmax _).mpr (hat _ _))
      rw [htok', hat] at h
      rw [Option.mem_def, h, Option.some.injEq] at ht
      rw [← ht]
      exact ht'
  · rintro (h | ⟨hh, hc, hl⟩)
    · exact absurd h hne
    refine ⟨fun x h => ?_, fun x y z h1 h2 => ?_, fun x y => ?_, fun x => ?_, fun x hx => ?_,
      fun x y hxy => ?_, fun x hx => ?_⟩
    · rw [hlt] at h
      exact lt_irrefl _ h
    · rw [hlt] at h1 h2 ⊢
      exact h1.trans h2
    · rw [hlt, hlt]
      rcases lt_trichotomy (σ x) (σ y) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (σ.injective h))
      · exact Or.inr (Or.inr h)
    · refine ⟨⟨_, htokv x⟩, fun t t' htt' ⟨h1, h2⟩ => htt' ?_⟩
      rw [htok'] at h1 h2
      rw [h1, Option.some.injEq] at h2
      exact h2
    · rw [htok', (hmin x).mp hx]
      rw [List.head?_eq_getElem?] at hh
      exact hh
    · have h := (hsucc x y).mp hxy
      have hy := (σ y).isLt
      refine ⟨_, _, ?_, htokv x, htokv y⟩
      have := List.isChain_iff_getElem.mp hc (σ x) (by omega)
      simp only [h]
      exact this
    · refine ⟨_, ?_, htokv x⟩
      have h := (hmax x).mp hx
      apply hl
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [h, Option.mem_def]


/-! ## The encoded structures -/

theorem lt_iff_enc (x : Problem.Instance) (a b : Fin (serialize x).length) :
    Lt (A := encoding.Univ x) a b ↔ a < b := by
  simp only [Lt, DescriptiveComplexity.Encoding.relMap_iff]
  change decide (a < b) = true ↔ _
  simp

theorem tokAt_iff_enc (x : Problem.Instance) (t : Tok) (a : Fin (serialize x).length) :
    TokAt (A := encoding.Univ x) t a ↔ (serialize x)[a] = t := by
  simp only [TokAt, DescriptiveComplexity.Encoding.relMap_iff]
  change decide ((serialize x)[a] = t) = true ↔ _
  simp

theorem wellFormed_encoding (x : Problem.Instance) : wellFormed (encoding.Univ x) := by
  change encoding.Univ x ⊨ wfSentence
  rw [realize_wfSentence, wfProp_iff (A := encoding.Univ x) (serialize x) (Equiv.refl _)
    (lt_iff_enc x) (tokAt_iff_enc x)]
  exact Or.inr (valid_serialize x)

theorem vec2_comp {α β : Type} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

theorem vec1_comp {α β : Type} (f : α → β) (a : α) : f ∘ ![a] = ![f a] := by
  funext i; fin_cases i; rfl

/-- Isomorphic encoded structures encode the same instance. -/
theorem eq_of_iso (x y : Problem.Instance) (e : encoding.Univ x ≃[L] encoding.Univ y) :
    x = y := by
  let f : Fin (serialize x).length → Fin (serialize y).length := e
  have hlt : ∀ a b : Fin (serialize x).length, f a < f b ↔ a < b := by
    intro a b
    have := e.map_rel ltSym ![a, b]
    erw [vec2_comp] at this
    change Lt (A := encoding.Univ y) (f a) (f b) ↔ Lt (A := encoding.Univ x) a b at this
    rwa [lt_iff_enc, lt_iff_enc] at this
  have hlen : (serialize x).length = (serialize y).length := by
    simpa using Fintype.card_congr (α := Fin (serialize x).length)
      (β := Fin (serialize y).length) e.toEquiv
  let o : Fin (serialize x).length ≃o Fin (serialize y).length :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} => by
        change f a ≤ f b ↔ a ≤ b
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt]
        exact or_congr Iff.rfl e.injective.eq_iff }
  have hid : ∀ i, (f i : ℕ) = i := by
    have h := Subsingleton.elim (o.trans (Fin.castOrderIso hlen.symm)) (OrderIso.refl _)
    intro i
    have := congrArg (fun g => ((g i : Fin (serialize x).length) : ℕ)) h
    simp only [OrderIso.trans_apply, Fin.castOrderIso_apply, Fin.val_cast,
      OrderIso.refl_apply] at this
    exact this
  apply serialize_injective
  apply List.ext_getElem hlen
  intro n h1 h2
  have := e.map_rel (tokSym ((serialize x)[n])) ![(⟨n, h1⟩ : Fin (serialize x).length)]
  erw [vec1_comp] at this
  change TokAt (A := encoding.Univ y) _ (f ⟨n, h1⟩) ↔ TokAt (A := encoding.Univ x) _ ⟨n, h1⟩
    at this
  rw [tokAt_iff_enc, tokAt_iff_enc] at this
  have h := this.mpr rfl
  have hn : (f ⟨n, h1⟩ : ℕ) = n := hid _
  rw [← h]
  simp only [Fin.getElem_fin, hn]

/-! ## The problem -/

open FirstOrder Language in
/-- The problem on structures: the structure is isomorphic to the encoding of a yes-instance
of `⪯^edit-dist`-generalization-verification. -/
def problem : DescriptiveComplexity.DecisionProblem L where
  Holds A _ := ∃ x, Problem.IsYes x ∧ Nonempty (encoding.Univ x ≃[L] A)
  iso_invariant e :=
    ⟨fun ⟨x, hx, ⟨f⟩⟩ => ⟨x, hx, ⟨e.comp f⟩⟩, fun ⟨x, hx, ⟨f⟩⟩ => ⟨x, hx, ⟨e.symm.comp f⟩⟩⟩

theorem problem_iff_of_iso (x : Problem.Instance) (A : Type) [L.Structure A]
    (e : encoding.Univ x ≃[L] A) : problem A ↔ Problem.IsYes x := by
  constructor
  · rintro ⟨y, hy, ⟨f⟩⟩
    rwa [eq_of_iso x y (f.symm.comp e)]
  · intro hx
    exact ⟨x, hx, ⟨e⟩⟩

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro x
  rw [DescriptiveComplexity.DecisionProblem.min_holds,
    problem_iff_of_iso x _ (FirstOrder.Language.Equiv.refl L _)]
  exact ⟨fun h => ⟨wellFormed_encoding x, h⟩, fun h => h.2⟩

/-! ## The decoder -/

section Decoder

variable (S : DescriptiveComplexity.FinPresentation L)

/-- The token carried by an element of a presented structure (the first one in `allToks`,
or `head query` when there is none). -/
def tokOf (e : Fin S.card) : Tok :=
  (allToks.find? fun t => S.relBool (tokSym t) ![e]).getD (.head .query)

/-- The rank of an element of a presented structure: the number of elements before it
along `lt`. -/
def rank (e : Fin S.card) : ℕ :=
  (Finset.univ.filter fun e' => S.relBool ltSym ![e', e] = true).card

/-- The string read off a presented structure: at position `i`, the token of the element of
rank `i`. -/
def readString : List Tok :=
  List.ofFn fun i : Fin S.card =>
    match (List.finRange S.card).find? (fun e => rank S e == i.val) with
    | some e => tokOf S e
    | none => .head .query

/-- The test that `rank` is an isomorphism from the presented structure onto the encoding
of `x`. -/
def check (x : Problem.Instance) : Bool :=
  decide ((serialize x).length = S.card) &&
  decide (∀ e : Fin S.card, rank S e < S.card) &&
  decide (∀ e e' : Fin S.card, rank S e = rank S e' → e = e') &&
  decide (∀ e e' : Fin S.card, S.relBool ltSym ![e, e'] = decide (rank S e < rank S e')) &&
  decide (∀ (e : Fin S.card) (t : Tok),
    S.relBool (tokSym t) ![e] = decide ((serialize x)[rank S e]? = some t))

/-- The decoder: read the string along `lt`, parse the instance from it (`readBlocks`,
`ofBlocks`), and keep it if the presented structure is isomorphic to its encoding. -/
def decode : Option Problem.Instance :=
  match ofBlocks (readBlocks (readString S)) with
  | some x => if check S x then some x else none
  | none => none

theorem lt_iff_pres (a b : Fin S.card) : Lt a b ↔ S.relBool ltSym ![a, b] = true := Iff.rfl

theorem tokAt_iff_pres (t : Tok) (a : Fin S.card) :
    TokAt t a ↔ S.relBool (tokSym t) ![a] = true := Iff.rfl

theorem vec2_eta {α : Type} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

theorem vec1_eta {α : Type} (v : Fin 1 → α) : v = ![v 0] := by
  funext i; fin_cases i; rfl

theorem iso_of_check (x : Problem.Instance) (h : check S x = true) :
    Nonempty (Fin S.card ≃[L] encoding.Univ x) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  let r : Fin S.card → Fin (serialize x).length := fun e => ⟨rank S e, by rw [h1]; exact h2 e⟩
  have hr : Function.Injective r := fun a b hab => h3 a b (congrArg Fin.val hab)
  have hb : Function.Bijective r :=
    (Fintype.bijective_iff_injective_and_card r).mpr ⟨hr, by simp [h1]⟩
  refine ⟨⟨Equiv.ofBijective r hb, ?_, ?_⟩⟩
  · intro n f
    exact isEmptyElim f
  intro n R v
  cases R with
  | lt =>
    change encRelBool x ltSym (r ∘ v) = true ↔ S.relBool ltSym v = true
    rw [vec2_eta v, h4]
    simp [encRelBool, r, Fin.lt_def]
  | tok t =>
    change encRelBool x (tokSym t) (r ∘ v) = true ↔ S.relBool (tokSym t) v = true
    rw [vec1_eta v, h5]
    simp only [encRelBool, Function.comp_apply, decide_eq_true_eq, Matrix.cons_val_fin_one]
    rw [List.getElem?_eq_getElem (by rw [h1]; exact h2 _), Option.some.injEq]
    rfl

theorem decode_sound (x : Problem.Instance) (hx : x ∈ decode S) :
    Problem.IsYes x ↔ problem (Fin S.card) := by
  unfold decode at hx
  split at hx
  · next y _ =>
    split at hx
    · next hc =>
      rw [Option.mem_def, Option.some.injEq] at hx
      subst hx
      obtain ⟨e⟩ := iso_of_check S y hc
      exact (problem_iff_of_iso y _ e.symm).symm
    · simp at hx
  · simp at hx

section Rank

variable {S}

theorem rank_lt_of_lt (hw : WFProp (Fin S.card)) {a b : Fin S.card} (h : Lt a b) :
    rank S a < rank S b := by
  obtain ⟨hirr, htrans, -⟩ := hw
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simpa [← lt_iff_pres] using h, by simpa [← lt_iff_pres] using hirr a⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← lt_iff_pres] at hc ⊢
    exact htrans _ _ _ hc h

theorem lt_iff_rank (hw : WFProp (Fin S.card)) (a b : Fin S.card) :
    Lt a b ↔ rank S a < rank S b := by
  refine ⟨rank_lt_of_lt hw, fun h => ?_⟩
  rcases hw.2.2.1 a b with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl _)
  · exact absurd (rank_lt_of_lt hw h') (by omega)

theorem rank_injective (hw : WFProp (Fin S.card)) : Function.Injective (rank S) := by
  intro a b hab
  rcases hw.2.2.1 a b with h' | h' | h'
  · exact absurd (rank_lt_of_lt hw h') (by omega)
  · exact h'
  · exact absurd (rank_lt_of_lt hw h') (by omega)

theorem rank_lt_card (hw : WFProp (Fin S.card)) (a : Fin S.card) : rank S a < S.card := by
  have : rank S a < (Finset.univ : Finset (Fin S.card)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨a, Finset.mem_univ _, by simpa [← lt_iff_pres] using hw.1 a⟩
  simpa using this

theorem tokOf_spec (hw : WFProp (Fin S.card)) (a : Fin S.card) (t : Tok) :
    TokAt t a ↔ tokOf S a = t := by
  obtain ⟨⟨t0, ht0⟩, huniq⟩ := hw.2.2.2.1 a
  have hsome : (allToks.find? fun t => S.relBool (tokSym t) ![a]).isSome := by
    rw [List.find?_isSome]
    exact ⟨t0, mem_allToks t0, ht0⟩
  obtain ⟨t1, ht1⟩ := Option.isSome_iff_exists.mp hsome
  have h1' := List.find?_some ht1
  have h1 : TokAt t1 a := h1'
  have hdef : tokOf S a = t1 := by rw [tokOf, ht1]; rfl
  rw [hdef]
  constructor
  · intro ht
    by_contra hne
    exact huniq t t1 (Ne.symm hne) ⟨ht, h1⟩
  · rintro rfl; exact h1

theorem length_readString : (readString S).length = S.card := by simp [readString]

theorem readString_rank (hw : WFProp (Fin S.card)) (a : Fin S.card) (h : rank S a < (readString S).length) :
    (readString S)[rank S a] = tokOf S a := by
  simp only [readString, List.getElem_ofFn]
  have hf : (List.finRange S.card).find? (fun e => rank S e == rank S a) = some a := by
    have hs : ((List.finRange S.card).find? (fun e => rank S e == rank S a)).isSome := by
      rw [List.find?_isSome]
      exact ⟨a, List.mem_finRange a, by simp⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    have := List.find?_some hb
    simp only [beq_iff_eq] at this
    rw [hb, rank_injective hw this]
  split
  · next e he =>
    rw [hf, Option.some.injEq] at he
    rw [he]
  · next he =>
    rw [hf] at he
    exact absurd he (by simp)

end Rank

theorem decode_total (hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have hw : WFProp (Fin S.card) := (realize_wfSentence _).mp hW
  have hlenS := length_readString (S := S)
  let σ : Fin S.card ≃ Fin (readString S).length :=
    Equiv.ofBijective (fun e => ⟨rank S e, by rw [hlenS]; exact rank_lt_card hw e⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b hab => rank_injective hw (congrArg Fin.val hab), by simp [hlenS]⟩)
  have hσ : ∀ e, (σ e : ℕ) = rank S e := fun _ => rfl
  have hlt : ∀ a b, Lt a b ↔ σ a < σ b := fun a b => by
    rw [lt_iff_rank hw, Fin.lt_def, hσ, hσ]
  have htok : ∀ (t : Tok) (a : Fin S.card), TokAt t a ↔ (readString S)[σ a] = t := by
    intro t a
    rw [tokOf_spec hw]
    simp only [Fin.getElem_fin, hσ]
    rw [readString_rank hw]
  have hvalid : Valid (readString S) := by
    rcases (wfProp_iff (readString S) σ hlt htok).mp hw with h | h
    · rw [← List.length_eq_zero_iff, hlenS] at h; omega
    · exact h
  obtain ⟨x, hx1, hx2⟩ := exists_of_valid _ hvalid
  have hc : check S x = true := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨by rw [hx2, hlenS], rank_lt_card hw⟩, fun a b h => rank_injective hw h⟩,
      fun a b => ?_⟩, fun a t => ?_⟩
    · rw [Bool.eq_iff_iff, ← lt_iff_pres, lt_iff_rank hw, decide_eq_true_iff]
    · rw [Bool.eq_iff_iff, ← tokAt_iff_pres, tokOf_spec hw, decide_eq_true_iff, hx2,
        List.getElem?_eq_getElem (by rw [hlenS]; exact rank_lt_card hw a), Option.some.injEq,
        readString_rank hw]
  have hx1' : ofBlocks (readBlocks (readString S)) = some x := by
    rw [← hx2]; exact ofBlocks_readBlocks_serialize x
  unfold decode
  rw [hx1']
  simp [hc]

end Decoder

/-- The decoding of well-formed structures into instances. -/
def decoding : DescriptiveComplexity.Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

open DescriptiveComplexity

/-- The claim of Theorem 5.15(3) of ten Cate, Kolaitis and Lutz (ICDT 2025), for
generalizations: `⪯^edit-dist`-generalization-verification, on the well-formed structures, is
in `Σᵖ₃` and is `Πᵖ₂`-hard. -/
def MainStatement : Prop :=
  ((Spec.wellFormed ⊓ Spec.problem) ∈ DescriptiveComplexity.SigmaP 3) ∧
  DescriptiveComplexity.ComplexityClass.Hard (DescriptiveComplexity.PiP 2) (Spec.wellFormed ⊓ Spec.problem)
