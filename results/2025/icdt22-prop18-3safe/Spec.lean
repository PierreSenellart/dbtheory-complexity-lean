import Problem
import Coding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.RecursivelyEnumerable
import DescriptiveComplexity.Syntax

/-!
# Safety of RA expressions with external predicates, on finite structures

Statement of Proposition 18, item 3 (safety) of "Queries with External Predicates" (ICDT 2025):
deciding whether an RA expression is safe is undecidable, stated as co-RE-hardness of the problem
on finite structures `Spec.wellFormed ⊓ Spec.problem`.

An instance of `Problem` is encoded as a *word structure*: its universe is the set of positions
of a word over the finite alphabet `Spec.Tok`, ordered by `lt`, each position carrying its letter.
The word lists the database schema, the access schema, then the expression in prefix notation.
Numbers are written in binary (one bit letter per binary digit), except predicate names in the
expression, which are written in unary (as a number of `unit` letters) after being capped at the
size of the instance. A binary relation `close` links each expression node to the last position of
its subexpression, which makes the grammar of the words first-order.

* `Spec.encoding` is the encoding, `Spec.faithful` its faithfulness;
* `Spec.problem` holds on structures that read as a yes-instance (`Spec.Reads`);
* `Spec.wfSentence` states that the structure is a word, that the word follows the grammar of
  encoded instances, and that `close` is the end-of-subexpression relation;
* `Spec.decoding` decodes every structure: one that reads as an instance to that instance, any
  other one to a fixed no-instance. It reads the word with recursions on a budget
  (`Coding.Budget.fix`), which compute as the parser `parseInstance` used by `Spec.problem`
  (`Spec.parseInstanceB_eq`).

See `Spec.NOTES.md` for the choices made in the encoding.
-/

namespace Spec

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity
open Problem (Instance Expr AccessPattern)

/-- The kind of number a bit token belongs to: the arity of a database predicate (`db`), the
arity of an external predicate (`acc`), a position of the input (`inP`) or output (`outP`) set
of an access pattern, a value of a constant tuple (`cv`), a position of a projection list
(`pv`), and the first (`selA`) or second (`selB`) position of a selection. -/
inductive BitCtx
  | db
  | acc
  | inP
  | outP
  | cv
  | pv
  | selA
  | selB
  deriving DecidableEq, Inhabited, Repr

/-- The letters of the word encoding an instance.

* `dbEntry`, `accEntry`: start of an entry of the database schema, of the access schema;
* `pattern`, `inPos`, `outPos`: start of an access pattern, of a position of its input set,
  of a position of its output set;
* `nDb`, …, `nProj`: a node of the expression, one letter per constructor of `Problem.Expr`;
* `cval`, `pval`: start of a value of a constant tuple, of a position of a projection list;
* `unit`: one unit of the (unary) name of a predicate;
* `bit c b`: a binary digit `b` of a number of kind `c`, least significant digit first. -/
inductive Tok
  | dbEntry
  | accEntry
  | pattern
  | inPos
  | outPos
  | nDb
  | nExt
  | nConst
  | nUnion
  | nDiff
  | nProd
  | nSelect
  | nProj
  | cval
  | pval
  | unit
  | bit (c : BitCtx) (b : Bool)
  deriving DecidableEq, Inhabited, Repr

/-- All letters, in a fixed order. -/
def allToks : List Tok :=
  [.dbEntry, .accEntry, .pattern, .inPos, .outPos, .nDb, .nExt, .nConst, .nUnion, .nDiff,
    .nProd, .nSelect, .nProj, .cval, .pval, .unit,
    .bit .db false, .bit .db true, .bit .acc false, .bit .acc true,
    .bit .inP false, .bit .inP true, .bit .outP false, .bit .outP true,
    .bit .cv false, .bit .cv true, .bit .pv false, .bit .pv true,
    .bit .selA false, .bit .selA true, .bit .selB false, .bit .selB true]

/-- `allToks` lists every letter. -/
theorem mem_allToks (t : Tok) : t ∈ allToks := by
  cases t with
  | bit c b => cases c <;> cases b <;> simp [allToks]
  | _ => simp [allToks]

/-- Relation symbols: the linear order `lt` of the positions of the word, the unary letter
predicates `lab t`, and the binary relation `close` linking each expression node to the last
position of the subexpression it starts. -/
inductive Rel : ℕ → Type
  | lt : Rel 2
  | lab (t : Tok) : Rel 1
  | close : Rel 2

/-- The relational vocabulary of encoded instances. -/
def L : Language := ⟨fun _ => Empty, Rel⟩
  deriving IsRelational

/-- The order symbol. -/
abbrev ltSym : L.Relations 2 := Rel.lt
/-- The letter symbol for `t`. -/
abbrev labSym (t : Tok) : L.Relations 1 := Rel.lab t
/-- The symbol linking a node to the last position of its subexpression. -/
abbrev closeSym : L.Relations 2 := Rel.close

/-! ## Serialization -/

/-- The binary digits of `n`, least significant first; `0` is written with one digit, so that
the number of digits is `Problem.numSize n`. -/
def bitsOf (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

/-- The number written by a list of binary digits, least significant first. -/
def valOf (l : List Bool) : ℕ := l.foldr (fun b acc => Nat.bit b acc) 0

/-- The bit letters of kind `c` writing `n` in binary. -/
def numToks (c : BitCtx) (n : ℕ) : List Tok := (bitsOf n).map (Tok.bit c)

/-- A list of numbers: each entry is the marker `m` followed by its bits of kind `c`. -/
def listToks (m : Tok) (c : BitCtx) (l : List ℕ) : List Tok :=
  l.flatMap fun n => m :: numToks c n

/-- A code of an access pattern, used only to list the patterns of a finite set in a fixed
order. -/
def patCode (p : AccessPattern) : ℕ :=
  Encodable.encode (p.1.sort (· ≤ ·), p.2.sort (· ≤ ·))

/-- Distinct patterns have distinct codes. -/
theorem patCode_injective : Function.Injective patCode := by
  intro p q h
  have h' := Encodable.encode_injective h
  simp only [Prod.mk.injEq] at h'
  have h1 := congrArg List.toFinset h'.1
  have h2 := congrArg List.toFinset h'.2
  rw [Finset.sort_toFinset, Finset.sort_toFinset] at h1 h2
  exact Prod.ext h1 h2

/-- The order in which the access patterns of an external predicate are written. -/
def PatLE (p q : AccessPattern) : Prop := patCode p ≤ patCode q

instance : DecidableRel PatLE := fun p q => inferInstanceAs (Decidable (patCode p ≤ patCode q))
instance : IsTrans AccessPattern PatLE := ⟨fun _ _ _ => le_trans⟩
instance : Std.Antisymm PatLE := ⟨fun _ _ h1 h2 => patCode_injective (le_antisymm h1 h2)⟩
instance : Std.Total PatLE := ⟨fun _ _ => le_total _ _⟩

/-- An access pattern `I ⇝ O`: the letter `pattern`, then the positions of `I`, then those
of `O`, each set in increasing order. -/
def patternToks (p : AccessPattern) : List Tok :=
  .pattern :: (listToks .inPos .inP (p.1.sort (· ≤ ·)) ++
    listToks .outPos .outP (p.2.sort (· ≤ ·)))

/-- An entry `(k, E(L))` of the access schema: the letter `accEntry`, the arity `k` in binary,
then the access patterns. -/
def accToks (a : ℕ × Finset AccessPattern) : List Tok :=
  .accEntry :: (numToks .acc a.1 ++ (a.2.sort PatLE).flatMap patternToks)

/-- An expression, in prefix (Polish) notation: the letter of the root constructor, then its
numbers, then its subexpressions. Predicate names are written in unary, as a number of `unit`
letters, after being capped at `B`. -/
def exprToks (B : ℕ) : Expr → List Tok
  | .db R => .nDb :: List.replicate (min R B) .unit
  | .ext l => .nExt :: List.replicate (min l B) .unit
  | .const α => .nConst :: listToks .cval .cv α
  | .union e₁ e₂ => .nUnion :: (exprToks B e₁ ++ exprToks B e₂)
  | .diff e₁ e₂ => .nDiff :: (exprToks B e₁ ++ exprToks B e₂)
  | .prod e₁ e₂ => .nProd :: (exprToks B e₁ ++ exprToks B e₂)
  | .select i j e => .nSelect :: (numToks .selA i ++ (numToks .selB j ++ exprToks B e))
  | .proj s e => .nProj :: (listToks .pval .pv s ++ exprToks B e)

/-- The word encoding an instance: the database schema, the access schema, then the
expression, whose predicate names are capped at the size of the instance. -/
def toks (x : Instance) : List Tok :=
  listToks .dbEntry .db x.dbSchema ++
    (x.accessSchema.flatMap accToks ++ exprToks (Problem.size x) x.expr)

/-! ## Parsing -/

/-- Reads the maximal prefix of bit letters of kind `c`. -/
def readBits (c : BitCtx) : List Tok → List Bool × List Tok
  | [] => ([], [])
  | t :: rest =>
    match t with
    | .bit c' b =>
      if c' = c then
        let r := readBits c rest
        (b :: r.1, r.2)
      else ([], t :: rest)
    | _ => ([], t :: rest)

/-- Reads the maximal prefix of `unit` letters and counts them. -/
def readUnits : List Tok → ℕ × List Tok
  | [] => (0, [])
  | t :: rest =>
    if t = .unit then
      let r := readUnits rest
      (r.1 + 1, r.2)
    else (0, t :: rest)

/-- Reads a list of numbers written by `listToks m c`, with fuel `f`. -/
def readEntries (m : Tok) (c : BitCtx) : ℕ → List Tok → List ℕ × List Tok
  | 0, l => ([], l)
  | _ + 1, [] => ([], [])
  | f + 1, t :: rest =>
    if t = m then
      let b := readBits c rest
      let r := readEntries m c f b.2
      (valOf b.1 :: r.1, r.2)
    else ([], t :: rest)

/-- Reads a list of access patterns, with fuel `f`. -/
def readPatterns : ℕ → List Tok → List AccessPattern × List Tok
  | 0, l => ([], l)
  | _ + 1, [] => ([], [])
  | f + 1, t :: rest =>
    if t = .pattern then
      let a := readEntries .inPos .inP f rest
      let b := readEntries .outPos .outP f a.2
      let r := readPatterns f b.2
      ((a.1.toFinset, b.1.toFinset) :: r.1, r.2)
    else ([], t :: rest)

/-- Reads the entries of an access schema, with fuel `f`. -/
def readAcc : ℕ → List Tok → List (ℕ × Finset AccessPattern) × List Tok
  | 0, l => ([], l)
  | _ + 1, [] => ([], [])
  | f + 1, t :: rest =>
    if t = .accEntry then
      let k := readBits .acc rest
      let ps := readPatterns f k.2
      let r := readAcc f ps.2
      ((valOf k.1, ps.1.toFinset) :: r.1, r.2)
    else ([], t :: rest)

/-- Reads an expression in prefix notation, with fuel `f`; returns it with the rest of the
word. -/
def parseExpr : ℕ → List Tok → Option (Expr × List Tok)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, t :: rest =>
    match t with
    | .nDb =>
      let r := readUnits rest
      some (.db r.1, r.2)
    | .nExt =>
      let r := readUnits rest
      some (.ext r.1, r.2)
    | .nConst =>
      let r := readEntries .cval .cv f rest
      some (.const r.1, r.2)
    | .nUnion => (parseExpr f rest).bind fun p =>
        (parseExpr f p.2).map fun q => (.union p.1 q.1, q.2)
    | .nDiff => (parseExpr f rest).bind fun p =>
        (parseExpr f p.2).map fun q => (.diff p.1 q.1, q.2)
    | .nProd => (parseExpr f rest).bind fun p =>
        (parseExpr f p.2).map fun q => (.prod p.1 q.1, q.2)
    | .nSelect =>
      let i := readBits .selA rest
      let j := readBits .selB i.2
      (parseExpr f j.2).map fun p => (.select (valOf i.1) (valOf j.1) p.1, p.2)
    | .nProj =>
      let s := readEntries .pval .pv f rest
      (parseExpr f s.2).map fun p => (.proj s.1 p.1, p.2)
    | _ => none

/-- Reads an instance from a whole word: the database schema, the access schema, then one
expression that must end the word. -/
def parseInstance (w : List Tok) : Option Instance :=
  let a := readEntries .dbEntry .db w.length w
  let b := readAcc w.length a.2
  match parseExpr w.length b.2 with
  | some (e, []) => some ⟨a.1, b.1, e⟩
  | _ => none

/-! ## Parsing on a budget

The decoder reads the word with the following readers, which compute the same as the readers
above (`parseInstanceB_eq`). Each reader is a recursion on a budget (`Coding.Budget.fix`) that
returns what it read together with the number of letters it read; the reading goes on at the
rest of the word, obtained with `List.drop`. A reader that calls another one shares its budget
with it. -/

open Coding in
/-- One step of `readEntriesB`, `rec` standing for the recursive calls. -/
def readEntriesF (m : Tok) (c : BitCtx) (rec : List Tok → Budget (List ℕ × ℕ)) (l : List Tok) :
    Budget (List ℕ × ℕ) :=
  match l with
  | [] => pure ([], 0)
  | t :: rest =>
    if t = m then do
      let r ← rec (rest.drop (readBits c rest).1.length)
      pure (valOf (readBits c rest).1 :: r.1, r.2 + (readBits c rest).1.length + 1)
    else pure ([], 0)

open Coding in
/-- Reads a list of numbers written by `listToks m c`; returns it with the number of letters
read. -/
def readEntriesB (m : Tok) (c : BitCtx) : List Tok → Budget (List ℕ × ℕ) :=
  Budget.fix (readEntriesF m c)

open Coding in
/-- One step of `readPatternsB`, `rec` standing for the recursive calls. -/
def readPatternsF (rec : List Tok → Budget (List AccessPattern × ℕ)) (l : List Tok) :
    Budget (List AccessPattern × ℕ) :=
  match l with
  | [] => pure ([], 0)
  | t :: rest =>
    if t = .pattern then do
      let a ← readEntriesB .inPos .inP rest
      let b ← readEntriesB .outPos .outP (rest.drop a.2)
      let r ← rec ((rest.drop a.2).drop b.2)
      pure ((a.1.toFinset, b.1.toFinset) :: r.1, a.2 + b.2 + r.2 + 1)
    else pure ([], 0)

open Coding in
/-- Reads a list of access patterns; returns it with the number of letters read. -/
def readPatternsB : List Tok → Budget (List AccessPattern × ℕ) :=
  Budget.fix readPatternsF

open Coding in
/-- One step of `readAccB`, `rec` standing for the recursive calls. -/
def readAccF (rec : List Tok → Budget (List (ℕ × Finset AccessPattern) × ℕ)) (l : List Tok) :
    Budget (List (ℕ × Finset AccessPattern) × ℕ) :=
  match l with
  | [] => pure ([], 0)
  | t :: rest =>
    if t = .accEntry then do
      let ps ← readPatternsB (rest.drop (readBits .acc rest).1.length)
      let r ← rec ((rest.drop (readBits .acc rest).1.length).drop ps.2)
      pure ((valOf (readBits .acc rest).1, ps.1.toFinset) :: r.1,
        (readBits .acc rest).1.length + ps.2 + r.2 + 1)
    else pure ([], 0)

open Coding in
/-- Reads the entries of an access schema; returns them with the number of letters read. -/
def readAccB : List Tok → Budget (List (ℕ × Finset AccessPattern) × ℕ) :=
  Budget.fix readAccF

open Coding in
/-- One step of `parseExprB`, `rec` standing for the recursive calls. -/
def parseExprF (rec : List Tok → Budget (Expr × ℕ)) (l : List Tok) : Budget (Expr × ℕ) :=
  match l with
  | [] => Budget.fail
  | t :: rest =>
    match t with
    | .nDb => pure (.db (readUnits rest).1, (readUnits rest).1 + 1)
    | .nExt => pure (.ext (readUnits rest).1, (readUnits rest).1 + 1)
    | .nConst => do
      let a ← readEntriesB .cval .cv rest
      pure (.const a.1, a.2 + 1)
    | .nUnion => do
      let p ← rec rest
      let q ← rec (rest.drop p.2)
      pure (.union p.1 q.1, p.2 + q.2 + 1)
    | .nDiff => do
      let p ← rec rest
      let q ← rec (rest.drop p.2)
      pure (.diff p.1 q.1, p.2 + q.2 + 1)
    | .nProd => do
      let p ← rec rest
      let q ← rec (rest.drop p.2)
      pure (.prod p.1 q.1, p.2 + q.2 + 1)
    | .nSelect => do
      let p ← rec ((rest.drop (readBits .selA rest).1.length).drop
        (readBits .selB (rest.drop (readBits .selA rest).1.length)).1.length)
      pure (.select (valOf (readBits .selA rest).1)
          (valOf (readBits .selB (rest.drop (readBits .selA rest).1.length)).1) p.1,
        (readBits .selA rest).1.length +
          (readBits .selB (rest.drop (readBits .selA rest).1.length)).1.length + p.2 + 1)
    | .nProj => do
      let s ← readEntriesB .pval .pv rest
      let p ← rec (rest.drop s.2)
      pure (.proj s.1 p.1, s.2 + p.2 + 1)
    | _ => Budget.fail

open Coding in
/-- Reads an expression in prefix notation; returns it with the number of letters read. -/
def parseExprB : List Tok → Budget (Expr × ℕ) :=
  Budget.fix parseExprF

/-- `readEntriesB`, run with a budget of the length of the word plus one. -/
def entriesB (m : Tok) (c : BitCtx) (l : List Tok) : List ℕ × ℕ :=
  (Coding.Budget.run (readEntriesB m c l) (l.length + 1)).getD ([], 0)

/-- `readAccB`, run with a budget of three times the length of the word plus one. -/
def accB (l : List Tok) : List (ℕ × Finset AccessPattern) × ℕ :=
  (Coding.Budget.run (readAccB l) (3 * l.length + 1)).getD ([], 0)

/-- `parseExprB`, run with a budget of three times the length of the word plus one. -/
def exprB (l : List Tok) : Option (Expr × ℕ) :=
  Coding.Budget.run (parseExprB l) (3 * l.length + 1)

/-- Reads an instance from a whole word, as `parseInstance` does: the database schema, the
access schema, then one expression that must end the word. -/
def parseInstanceB (w : List Tok) : Option Instance :=
  match exprB ((w.drop (entriesB .dbEntry .db w).2).drop
      (accB (w.drop (entriesB .dbEntry .db w).2)).2) with
  | some (e, n) =>
    if (((w.drop (entriesB .dbEntry .db w).2).drop
        (accB (w.drop (entriesB .dbEntry .db w).2)).2).drop n).isEmpty then
      some ⟨(entriesB .dbEntry .db w).1, (accB (w.drop (entriesB .dbEntry .db w).2)).1, e⟩
    else none
  | none => none

/-- Replaces every predicate name `R` of an expression by `min R B`. -/
def capExpr (B : ℕ) : Expr → Expr
  | .db R => .db (min R B)
  | .ext l => .ext (min l B)
  | .const α => .const α
  | .union e₁ e₂ => .union (capExpr B e₁) (capExpr B e₂)
  | .diff e₁ e₂ => .diff (capExpr B e₁) (capExpr B e₂)
  | .prod e₁ e₂ => .prod (capExpr B e₁) (capExpr B e₂)
  | .select i j e => .select i j (capExpr B e)
  | .proj s e => .proj s (capExpr B e)

/-- The instance whose predicate names are capped at the size of the instance: what the
encoding of an instance represents. -/
def capInstance (x : Instance) : Instance :=
  { x with expr := capExpr (Problem.size x) x.expr }


theorem valOf_cons (b : Bool) (l : List Bool) : valOf (b :: l) = Nat.bit b (valOf l) := rfl

theorem valOf_bits (n : ℕ) : valOf n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [valOf]
  | bit b n ih =>
    by_cases h : n = 0 → b = true
    · rw [Nat.bits_append_bit n b h, valOf_cons, ih]
    · simp only [not_imp, Bool.not_eq_true] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [valOf]

theorem valOf_bitsOf (n : ℕ) : valOf (bitsOf n) = n := by
  unfold bitsOf
  split_ifs with h
  · subst h; rfl
  · exact valOf_bits n

theorem length_bitsOf (n : ℕ) : (bitsOf n).length = Problem.numSize n := by
  unfold bitsOf Problem.numSize
  split_ifs with h
  · subst h; simp
  · rw [Nat.size_eq_bits_len]
    have : 0 < n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    omega

theorem bitsOf_ne_nil (n : ℕ) : bitsOf n ≠ [] := by
  intro h
  have := length_bitsOf n
  rw [h] at this
  simp only [List.length_nil, Problem.numSize] at this
  have := le_max_left 1 n.size
  omega

/-- The letter is a bit of kind `c`. -/
def isBit (c : BitCtx) : Tok → Bool
  | .bit c' _ => c' == c
  | _ => false

/-- The letter is an expression node. -/
def isNode : Tok → Bool
  | .nDb | .nExt | .nConst | .nUnion | .nDiff | .nProd | .nSelect | .nProj => true
  | _ => false

/-- The head of `r`, if any, satisfies `P`. -/
def HeadSat (P : Tok → Prop) (r : List Tok) : Prop := ∀ t ∈ r.head?, P t

theorem head_append {P : Tok → Prop} {l r : List Tok} (hl : HeadSat P l) (hr : HeadSat P r) :
    HeadSat P (l ++ r) := by
  cases l <;> simp_all [HeadSat]

theorem head_cons {P : Tok → Prop} {t : Tok} {l : List Tok} (h : P t) : HeadSat P (t :: l) := by
  simpa [HeadSat] using h

theorem head_listToks {P : Tok → Prop} (m : Tok) (c : BitCtx) (l : List ℕ) (hm : P m) :
    HeadSat P (listToks m c l) := by
  cases l <;> simp [listToks, HeadSat, hm]

theorem head_numToks_append {P : Tok → Prop} (c : BitCtx) (n : ℕ) (r : List Tok)
    (hb : ∀ b, P (.bit c b)) : HeadSat P (numToks c n ++ r) := by
  have := bitsOf_ne_nil n
  unfold numToks
  cases h : bitsOf n with
  | nil => exact absurd h this
  | cons b l => simp [HeadSat, hb]

theorem head_exprToks {P : Tok → Prop} (B : ℕ) (e : Expr) (r : List Tok)
    (hn : ∀ t, isNode t = true → P t) : HeadSat P (exprToks B e ++ r) := by
  cases e <;> exact head_cons (hn _ rfl)

theorem node_facts (t : Tok) (h : isNode t = true) : t ≠ .pattern ∧ t ≠ .inPos ∧ t ≠ .outPos ∧
    t ≠ .accEntry ∧ t ≠ .dbEntry ∧ t ≠ .unit ∧ t ≠ .cval ∧ t ≠ .pval ∧ ∀ c, isBit c t = false := by
  cases t <;> simp_all [isNode, isBit]

theorem readBits_map (c : BitCtx) (bs : List Bool) (r : List Tok)
    (hr : HeadSat (fun t => isBit c t = false) r) :
    readBits c (bs.map (Tok.bit c) ++ r) = (bs, r) := by
  induction bs with
  | nil =>
    cases r with
    | nil => rfl
    | cons t r =>
      have h : isBit c t = false := hr t rfl
      cases t with
      | bit c' b =>
        simp only [isBit, beq_eq_false_iff_ne, ne_eq] at h
        simp [readBits, h]
      | _ => rfl
  | cons b bs ih => simp [readBits, ih]

theorem readBits_numToks (c : BitCtx) (n : ℕ) (r : List Tok)
    (hr : HeadSat (fun t => isBit c t = false) r) :
    readBits c (numToks c n ++ r) = (bitsOf n, r) :=
  readBits_map c _ r hr

theorem readUnits_replicate (k : ℕ) (r : List Tok) (hr : HeadSat (fun t => t ≠ .unit) r) :
    readUnits (List.replicate k .unit ++ r) = (k, r) := by
  induction k with
  | zero =>
    cases r with
    | nil => rfl
    | cons t r => simp [readUnits, hr t rfl]
  | succ k ih => simp [List.replicate_succ, readUnits, ih]

theorem length_listToks (m : Tok) (c : BitCtx) (l : List ℕ) :
    (listToks m c l).length = Problem.listSize l := by
  induction l with
  | nil => simp [listToks, Problem.listSize]
  | cons n l ih =>
    simp only [listToks, List.flatMap_cons, List.length_append, List.length_cons,
      numToks, List.length_map, length_bitsOf] at ih ⊢
    simp only [Problem.listSize, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem readEntries_listToks (m : Tok) (c : BitCtx) (hm : isBit c m = false) (l : List ℕ)
    (r : List Tok) (hr : HeadSat (fun t => t ≠ m ∧ isBit c t = false) r) :
    ∀ f, (listToks m c l).length ≤ f → readEntries m c f (listToks m c l ++ r) = (l, r) := by
  induction l with
  | nil =>
    intro f _
    cases f with
    | zero => rfl
    | succ f =>
      cases r with
      | nil => rfl
      | cons t r => simp [listToks, readEntries, (hr t rfl).1]
  | cons n l ih =>
    intro f hf
    cases f with
    | zero =>
      simp only [listToks, List.flatMap_cons, List.length_append, List.length_cons] at hf
      omega
    | succ f =>
      have hb : readBits c (numToks c n ++ (listToks m c l ++ r)) =
          (bitsOf n, listToks m c l ++ r) := by
        apply readBits_numToks
        apply head_append (head_listToks (P := fun t => isBit c t = false) m c l hm)
        intro t ht; exact (hr t ht).2
      have hf' : (listToks m c l).length ≤ f := by
        simp only [listToks, List.flatMap_cons, List.length_append, List.length_cons] at hf ⊢
        omega
      have e : listToks m c (n :: l) ++ r = m :: (numToks c n ++ (listToks m c l ++ r)) := by
        simp [listToks]
      rw [e]
      simp only [readEntries, hb, ih f hf', valOf_bitsOf, ite_true]

theorem readPatterns_flatMap (ps : List AccessPattern) (r : List Tok)
    (hr : HeadSat (fun t => t ≠ .pattern ∧ t ≠ .inPos ∧ t ≠ .outPos ∧ isBit .inP t = false ∧
      isBit .outP t = false) r) :
    ∀ f, (ps.flatMap patternToks).length ≤ f →
      readPatterns f (ps.flatMap patternToks ++ r) = (ps, r) := by
  induction ps with
  | nil =>
    intro f _
    cases f with
    | zero => rfl
    | succ f =>
      cases r with
      | nil => rfl
      | cons t r => simp [readPatterns, (hr t rfl).1]
  | cons p ps ih =>
    intro f hf
    cases f with
    | zero =>
      simp only [List.flatMap_cons, List.length_append, patternToks, List.length_cons] at hf
      omega
    | succ f =>
      have hlen := hf
      simp only [List.flatMap_cons, List.length_append, patternToks, List.length_cons] at hlen
      have hrest : HeadSat (fun t => t ≠ .inPos ∧ t ≠ .outPos ∧ isBit .inP t = false ∧
          isBit .outP t = false) (ps.flatMap patternToks ++ r) := by
        intro t ht
        cases ps with
        | nil => exact (hr t (by simpa using ht)).2
        | cons q qs =>
          simp [patternToks] at ht
          subst ht
          simp [isBit]
      have h1 : readEntries .inPos .inP f (listToks .inPos .inP (p.1.sort (· ≤ ·)) ++
          (listToks .outPos .outP (p.2.sort (· ≤ ·)) ++ (ps.flatMap patternToks ++ r))) =
          (p.1.sort (· ≤ ·),
            listToks .outPos .outP (p.2.sort (· ≤ ·)) ++ (ps.flatMap patternToks ++ r)) := by
        apply readEntries_listToks _ _ rfl
        · apply head_append (head_listToks (P := fun t => t ≠ .inPos ∧ isBit .inP t = false)
            _ _ _ (by simp [isBit]))
          intro t ht
          exact ⟨(hrest t ht).1, (hrest t ht).2.2.1⟩
        · omega
      have h2 : readEntries .outPos .outP f (listToks .outPos .outP (p.2.sort (· ≤ ·)) ++
          (ps.flatMap patternToks ++ r)) = (p.2.sort (· ≤ ·), ps.flatMap patternToks ++ r) := by
        apply readEntries_listToks _ _ rfl
        · intro t ht
          exact ⟨(hrest t ht).2.1, (hrest t ht).2.2.2⟩
        · omega
      have e : (p :: ps).flatMap patternToks ++ r =
          .pattern :: (listToks .inPos .inP (p.1.sort (· ≤ ·)) ++
          (listToks .outPos .outP (p.2.sort (· ≤ ·)) ++ (ps.flatMap patternToks ++ r))) := by
        simp [patternToks]
      rw [e]
      simp only [readPatterns, ite_true, h1, h2, ih f (by omega), Finset.sort_toFinset]

theorem head_patterns (ps : List AccessPattern) (r : List Tok) {P : Tok → Prop}
    (hp : P .pattern) (hr : HeadSat P r) : HeadSat P (ps.flatMap patternToks ++ r) := by
  cases ps with
  | nil => simpa using hr
  | cons q qs => exact head_cons hp

theorem readAcc_flatMap (as : List (ℕ × Finset AccessPattern)) (r : List Tok)
    (hr : HeadSat (fun t => isNode t = true) r) :
    ∀ f, (as.flatMap accToks).length ≤ f → readAcc f (as.flatMap accToks ++ r) = (as, r) := by
  induction as with
  | nil =>
    intro f _
    cases f with
    | zero => rfl
    | succ f =>
      cases r with
      | nil => rfl
      | cons t r => simp [readAcc, (node_facts t (hr t rfl)).2.2.2.1]
  | cons a as ih =>
    intro f hf
    cases f with
    | zero =>
      simp only [List.flatMap_cons, List.length_append, accToks, List.length_cons] at hf
      omega
    | succ f =>
      have hlen := hf
      simp only [List.flatMap_cons, List.length_append, accToks, List.length_cons] at hlen
      have hrest : HeadSat (fun t => t ≠ .pattern ∧ t ≠ .inPos ∧ t ≠ .outPos ∧
          isBit .inP t = false ∧ isBit .outP t = false ∧ isBit .acc t = false)
          (as.flatMap accToks ++ r) := by
        intro t ht
        cases as with
        | nil =>
          have := node_facts t (hr t (by simpa using ht))
          exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2.2.2.2.2 _, this.2.2.2.2.2.2.2.2 _,
            this.2.2.2.2.2.2.2.2 _⟩
        | cons q qs => simp [accToks] at ht; subst ht; simp [isBit]
      have h1 : readBits .acc (numToks .acc a.1 ++ ((a.2.sort PatLE).flatMap patternToks ++
          (as.flatMap accToks ++ r))) =
          (bitsOf a.1, (a.2.sort PatLE).flatMap patternToks ++ (as.flatMap accToks ++ r)) := by
        apply readBits_numToks
        exact head_patterns (P := fun t => isBit .acc t = false) _ _ rfl
          (fun t ht => (hrest t ht).2.2.2.2.2)
      have h2 : readPatterns f ((a.2.sort PatLE).flatMap patternToks ++
          (as.flatMap accToks ++ r)) = (a.2.sort PatLE, as.flatMap accToks ++ r) := by
        refine readPatterns_flatMap _ _ ?_ f (by omega)
        intro t ht
        have := hrest t ht
        exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
      have e : (a :: as).flatMap accToks ++ r = .accEntry :: (numToks .acc a.1 ++
          ((a.2.sort PatLE).flatMap patternToks ++ (as.flatMap accToks ++ r))) := by
        simp [accToks]
      rw [e]
      simp only [readAcc, ite_true, h1, h2, ih f (by omega), Finset.sort_toFinset, valOf_bitsOf]

theorem parseExpr_exprToks (B : ℕ) (e : Expr) :
    ∀ (r : List Tok), HeadSat (fun t => isNode t = true) r →
      ∀ f, (exprToks B e).length ≤ f → parseExpr f (exprToks B e ++ r) = some (capExpr B e, r) := by
  have nb : ∀ (c : BitCtx) (r : List Tok), HeadSat (fun t => isNode t = true) r →
      HeadSat (fun t => isBit c t = false) r :=
    fun c r hr t ht => (node_facts t (hr t ht)).2.2.2.2.2.2.2.2 c
  have hn : ∀ (e : Expr) (r : List Tok), HeadSat (fun t => isNode t = true) (exprToks B e ++ r) :=
    fun e r => head_exprToks B e r (fun _ h => h)
  induction e with
  | db R =>
    intro r hr f hf
    cases f with
    | zero => simp [exprToks] at hf
    | succ f =>
      have := readUnits_replicate (min R B) r (fun t ht => (node_facts t (hr t ht)).2.2.2.2.2.1)
      simp [exprToks, parseExpr, this, capExpr]
  | ext l =>
    intro r hr f hf
    cases f with
    | zero => simp [exprToks] at hf
    | succ f =>
      have := readUnits_replicate (min l B) r (fun t ht => (node_facts t (hr t ht)).2.2.2.2.2.1)
      simp [exprToks, parseExpr, this, capExpr]
  | const α =>
    intro r hr f hf
    cases f with
    | zero => simp [exprToks] at hf
    | succ f =>
      have := readEntries_listToks .cval .cv rfl α r
        (fun t ht => ⟨(node_facts t (hr t ht)).2.2.2.2.2.2.1, nb .cv r hr t ht⟩)
        f (by simp [exprToks] at hf; omega)
      simp [exprToks, parseExpr, this, capExpr]
  | union e₁ e₂ ih₁ ih₂ =>
    intro r hr f hf
    cases f with
    | zero => simp [exprToks] at hf
    | succ f =>
      simp only [exprToks, List.length_cons, List.length_append] at hf
      have h2 := ih₂ r hr f (by omega)
      have h1 := ih₁ (exprToks B e₂ ++ r) (hn e₂ r) f (by omega)
      simp [exprToks, parseExpr, h1, h2, capExpr]
  | diff e₁ e₂ ih₁ ih₂ =>
    intro r hr f hf
    cases f with
    | zero => simp [exprToks] at hf
    | succ f =>
      simp only [exprToks, List.length_cons, List.length_append] at hf
      have h2 := ih₂ r hr f (by omega)
      have h1 := ih₁ (exprToks B e₂ ++ r) (hn e₂ r) f (by omega)
      simp [exprToks, parseExpr, h1, h2, capExpr]
  | prod e₁ e₂ ih₁ ih₂ =>
    intro r hr f hf
    cases f with
    | zero => simp [exprToks] at hf
    | succ f =>
      simp only [exprToks, List.length_cons, List.length_append] at hf
      have h2 := ih₂ r hr f (by omega)
      have h1 := ih₁ (exprToks B e₂ ++ r) (hn e₂ r) f (by omega)
      simp [exprToks, parseExpr, h1, h2, capExpr]
  | select i j e ih =>
    intro r hr f hf
    cases f with
    | zero => simp [exprToks] at hf
    | succ f =>
      simp only [exprToks, List.length_cons, List.length_append] at hf
      have h := ih r hr f (by omega)
      have hj := readBits_numToks .selB j (exprToks B e ++ r) (nb _ _ (hn e r))
      have hi := readBits_numToks .selA i (numToks .selB j ++ (exprToks B e ++ r))
        (head_numToks_append _ _ _ (fun b => by simp [isBit]))
      simp [exprToks, parseExpr, hi, hj, h, capExpr, valOf_bitsOf]
  | proj s e ih =>
    intro r hr f hf
    cases f with
    | zero => simp [exprToks] at hf
    | succ f =>
      simp only [exprToks, List.length_cons, List.length_append] at hf
      have h := ih r hr f (by omega)
      have hs := readEntries_listToks .pval .pv rfl s (exprToks B e ++ r)
        (fun t ht => ⟨(node_facts t (hn e r t ht)).2.2.2.2.2.2.2.1, nb _ _ (hn e r) t ht⟩) f
        (by omega)
      simp [exprToks, parseExpr, hs, h, capExpr]

theorem parseInstance_toks (x : Instance) : parseInstance (toks x) = some (capInstance x) := by
  have hE := parseExpr_exprToks (Problem.size x) x.expr [] (by simp [HeadSat]) (toks x).length
    (by simp [toks]; omega)
  have hA := readAcc_flatMap x.accessSchema (exprToks (Problem.size x) x.expr ++ [])
    (head_exprToks _ _ _ (fun _ h => h)) (toks x).length (by simp [toks]; omega)
  have hD : readEntries .dbEntry .db (toks x).length (toks x) =
      (x.dbSchema, x.accessSchema.flatMap accToks ++ exprToks (Problem.size x) x.expr) := by
    apply readEntries_listToks .dbEntry .db rfl x.dbSchema
    · intro t ht
      cases h : x.accessSchema with
      | nil =>
        rw [h] at ht
        have := node_facts t (head_exprToks (P := fun t => isNode t = true) (Problem.size x)
          x.expr [] (fun _ h => h) t (by simpa using ht))
        exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.2.2.2 _⟩
      | cons a as => rw [h] at ht; simp [accToks] at ht; subst ht; simp [isBit]
    · simp [toks]
  rw [List.append_nil] at hA hE
  unfold parseInstance
  rw [hD]
  simp only
  rw [hA]
  simp only
  rw [hE]
  rfl

theorem sum_sort {α : Type*} (s : Finset α) (r : α → α → Prop) [DecidableRel r] [IsTrans α r]
    [Std.Antisymm r] [Std.Total r] (g : α → ℕ) : ((s.sort r).map g).sum = s.sum g := by
  rw [((Finset.sort_perm_toList s r).map g).sum_eq, Finset.sum_map_toList]

theorem length_flatMap_eq {α : Type*} (l : List α) (g : α → List Tok) :
    (l.flatMap g).length = (l.map fun a => (g a).length).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem length_finsetToks (m : Tok) (c : BitCtx) (s : Finset ℕ) :
    (listToks m c (s.sort (· ≤ ·))).length = Problem.finsetSize s := by
  rw [length_listToks, Problem.listSize, sum_sort, Problem.finsetSize]

theorem length_patternToks (p : AccessPattern) :
    (patternToks p).length = 1 + Problem.finsetSize p.1 + Problem.finsetSize p.2 := by
  simp only [patternToks, List.length_cons, List.length_append, length_finsetToks]
  omega

theorem length_accToks (a : ℕ × Finset AccessPattern) :
    (accToks a).length = 1 + Problem.numSize a.1 +
      a.2.sum (fun p => 1 + Problem.finsetSize p.1 + Problem.finsetSize p.2) := by
  simp only [accToks, List.length_cons, List.length_append, numToks, List.length_map,
    length_bitsOf, length_flatMap_eq, length_patternToks, sum_sort]
  omega

theorem length_accs (E : List (ℕ × Finset AccessPattern)) :
    (E.flatMap accToks).length = Problem.accessSchemaSize E := by
  rw [length_flatMap_eq, Problem.accessSchemaSize]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [length_accToks]

theorem numSize_le_succ (n : ℕ) : Problem.numSize n ≤ n + 1 := by
  unfold Problem.numSize
  have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

theorem numSize_pos (n : ℕ) : 1 ≤ Problem.numSize n := le_max_left _ _

theorem length_exprToks_le (B : ℕ) (e : Expr) :
    (exprToks B e).length ≤ (B + 1) * Problem.exprSize e := by
  induction e with
  | db R =>
    simp only [exprToks, List.length_cons, List.length_replicate, Problem.exprSize]
    have := numSize_pos R
    have : min R B ≤ B := min_le_right _ _
    nlinarith
  | ext l =>
    simp only [exprToks, List.length_cons, List.length_replicate, Problem.exprSize]
    have := numSize_pos l
    have : min l B ≤ B := min_le_right _ _
    nlinarith
  | const α =>
    simp only [exprToks, List.length_cons, length_listToks, Problem.exprSize]
    nlinarith
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize]
    nlinarith
  | diff e₁ e₂ ih₁ ih₂ =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize]
    nlinarith
  | prod e₁ e₂ ih₁ ih₂ =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize]
    nlinarith
  | select i j e ih =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize, numToks,
      List.length_map, length_bitsOf]
    nlinarith
  | proj s e ih =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize, length_listToks]
    nlinarith

theorem exprSize_le_length (B : ℕ) (e : Expr) (hB : Problem.exprSize e ≤ B) :
    Problem.exprSize e ≤ 2 * (exprToks B e).length := by
  induction e with
  | db R =>
    simp only [exprToks, List.length_cons, List.length_replicate, Problem.exprSize] at hB ⊢
    rcases le_total R B with h | h
    · rw [min_eq_left h]; have := numSize_le_succ R; omega
    · rw [min_eq_right h]; omega
  | ext l =>
    simp only [exprToks, List.length_cons, List.length_replicate, Problem.exprSize] at hB ⊢
    rcases le_total l B with h | h
    · rw [min_eq_left h]; have := numSize_le_succ l; omega
    · rw [min_eq_right h]; omega
  | const α =>
    simp only [exprToks, List.length_cons, length_listToks, Problem.exprSize]
    omega
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize] at hB ⊢
    have := ih₁ (by omega); have := ih₂ (by omega); omega
  | diff e₁ e₂ ih₁ ih₂ =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize] at hB ⊢
    have := ih₁ (by omega); have := ih₂ (by omega); omega
  | prod e₁ e₂ ih₁ ih₂ =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize] at hB ⊢
    have := ih₁ (by omega); have := ih₂ (by omega); omega
  | select i j e ih =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize, numToks,
      List.length_map, length_bitsOf] at hB ⊢
    have := ih (by omega); omega
  | proj s e ih =>
    simp only [exprToks, List.length_cons, List.length_append, Problem.exprSize,
      length_listToks] at hB ⊢
    have := ih (by omega); omega

theorem length_toks (x : Instance) : (toks x).length = Problem.listSize x.dbSchema +
    Problem.accessSchemaSize x.accessSchema + (exprToks (Problem.size x) x.expr).length := by
  simp only [toks, List.length_append, length_listToks, length_accs]
  omega

theorem length_toks_le (x : Instance) : (toks x).length ≤ (Problem.size x + 1) ^ 2 := by
  rw [length_toks]
  have := length_exprToks_le (Problem.size x) x.expr
  have hs : Problem.size x = Problem.listSize x.dbSchema +
    Problem.accessSchemaSize x.accessSchema + Problem.exprSize x.expr := rfl
  nlinarith

theorem size_le_length_toks (x : Instance) : Problem.size x ≤ 2 * (toks x).length := by
  rw [length_toks]
  have hs : Problem.size x = Problem.listSize x.dbSchema +
    Problem.accessSchemaSize x.accessSchema + Problem.exprSize x.expr := rfl
  have := exprSize_le_length (Problem.size x) x.expr (by omega)
  omega

section Cap
open Problem

theorem arity_capExpr (S : List ℕ) (E : List (ℕ × Finset AccessPattern)) (B : ℕ)
    (hS : S.length ≤ B) (hE : E.length ≤ B) (e : Expr) :
    arity S E (capExpr B e) = arity S E e := by
  induction e with
  | db R =>
    simp only [capExpr, arity]
    rcases le_total R B with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  | ext l =>
    simp only [capExpr, arity]
    rcases le_total l B with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  | const α => rfl
  | union e₁ e₂ ih₁ ih₂ => simp only [capExpr, arity, ih₁, ih₂]
  | diff e₁ e₂ ih₁ ih₂ => simp only [capExpr, arity, ih₁, ih₂]
  | prod e₁ e₂ ih₁ ih₂ => simp only [capExpr, arity, ih₁, ih₂]
  | select i j e ih => simp only [capExpr, arity, ih]
  | proj s e ih => simp only [capExpr, arity, ih]

theorem capExpr_eq_of_isSome (S : List ℕ) (E : List (ℕ × Finset AccessPattern)) (B : ℕ)
    (hS : S.length ≤ B) (hE : E.length ≤ B) (e : Expr) (h : (arity S E e).isSome) :
    capExpr B e = e := by
  induction e with
  | db R =>
    simp only [arity] at h
    have : R < S.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    simp only [capExpr, min_eq_left (by omega : R ≤ B)]
  | ext l =>
    simp only [arity, Option.isSome_map] at h
    have : l < E.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    simp only [capExpr, min_eq_left (by omega : l ≤ B)]
  | const α => rfl
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [arity] at h
    cases h₁ : arity S E e₁ <;> cases h₂ : arity S E e₂ <;> simp only [h₁, h₂] at h ih₁ ih₂ <;>
      simp_all [capExpr]
  | diff e₁ e₂ ih₁ ih₂ =>
    simp only [arity] at h
    cases h₁ : arity S E e₁ <;> cases h₂ : arity S E e₂ <;> simp only [h₁, h₂] at h ih₁ ih₂ <;>
      simp_all [capExpr]
  | prod e₁ e₂ ih₁ ih₂ =>
    simp only [arity] at h
    cases h₁ : arity S E e₁ <;> cases h₂ : arity S E e₂ <;> simp only [h₁, h₂] at h ih₁ ih₂ <;>
      simp_all [capExpr]
  | select i j e ih =>
    simp only [arity] at h
    cases h₁ : arity S E e <;> simp only [h₁] at h ih <;> simp_all [capExpr]
  | proj s e ih =>
    simp only [arity] at h
    cases h₁ : arity S E e <;> simp only [h₁] at h ih <;> simp_all [capExpr]

theorem length_le_listSize (l : List ℕ) : l.length ≤ listSize l := by
  induction l with
  | nil => simp [listSize]
  | cons n l ih => simp only [listSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

theorem length_le_accessSchemaSize (E : List (ℕ × Finset AccessPattern)) :
    E.length ≤ accessSchemaSize E := by
  induction E with
  | nil => simp [accessSchemaSize]
  | cons a E ih =>
    simp only [accessSchemaSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

theorem isYes_capInstance (x : Instance) : IsYes (capInstance x) ↔ IsYes x := by
  have hS : x.dbSchema.length ≤ size x := by
    have := length_le_listSize x.dbSchema; unfold size; omega
  have hE : x.accessSchema.length ≤ size x := by
    have := length_le_accessSchemaSize x.accessSchema; unfold size; omega
  have har := arity_capExpr x.dbSchema x.accessSchema (size x) hS hE x.expr
  have hwf : WellFormed (capInstance x) ↔ WellFormed x := by
    simp only [WellFormed, capInstance, har]
  constructor
  · intro h
    have hw := hwf.mp h.1
    have : capInstance x = x := by
      unfold capInstance
      rw [capExpr_eq_of_isSome _ _ _ hS hE _ hw.2]
    rwa [this] at h
  · intro h
    have : capInstance x = x := by
      unfold capInstance
      rw [capExpr_eq_of_isSome _ _ _ hS hE _ h.1.2]
    rwa [this]

end Cap


/-- The letters form a finite type. -/
instance : Fintype Tok where
  elems := allToks.toFinset
  complete t := List.mem_toFinset.mpr (mem_allToks t)

/-- The number of tokens of the expression that the token list starts with (`0` if it does not
start with one). -/
def span (l : List Tok) : ℕ :=
  match parseExpr l.length l with
  | some (_, r) => l.length - r.length
  | none => 0

/-- The relations of the encoding of `x`, on the positions `Fin (toks x).length` of its word:
`lt` is the order of positions, `lab t` holds at the positions carrying `t`, and `close p q`
holds when `p` carries an expression node and `q` is the last position of the subexpression
starting at `p`. -/
def encRel (x : Instance) : ∀ {n}, Rel n → (Fin n → Fin (toks x).length) → Bool
  | _, .lt, v => decide (v 0 < v 1)
  | _, .lab t, v => decide ((toks x)[v 0] = t)
  | _, .close, v =>
    isNode (toks x)[v 0] && ((v 1 : ℕ) + 1 == (v 0 : ℕ) + span ((toks x).drop (v 0)))

/-- The encoding of instances: the word structure of `toks x`, with its `close` relation. The
declared size is `Problem.size`. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ x := Fin (toks x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {_} R v := encRel x R v
  card_le := ⟨1, 2, fun x => by simpa [Nat.card_eq_fintype_card] using length_toks_le x⟩
  le_card := ⟨2, 1, fun x => by
    have := size_le_length_toks x
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]
    omega⟩

/-- The size of the encoding is the size of `Problem`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-- A quantifier over one-variable assignments. -/
theorem forall_fin_one_fun {A : Type} {P : (Fin 1 → A) → Prop} :
    (∀ i, P i) ↔ ∀ a, P (fun _ => a) :=
  ⟨fun h a => h _, fun h i => by
    have : i = fun _ => i 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [this]; exact h _⟩

/-- A quantifier over one-variable assignments. -/
theorem exists_fin_one_fun {A : Type} {P : (Fin 1 → A) → Prop} :
    (∃ i, P i) ↔ ∃ a, P (fun _ => a) :=
  ⟨fun ⟨i, h⟩ => ⟨i 0, by
    have : i = fun _ => i 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rwa [this] at h⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩

section Reading
variable {A : Type} [L.Structure A]

/-- `a` precedes `b`. -/
def Lt (a b : A) : Prop := RelMap ltSym ![a, b]

/-- `a` carries the letter `t`. -/
def Lab (t : Tok) (a : A) : Prop := RelMap (labSym t) ![a]

/-- `b` is the last position of the subexpression starting at `a`. -/
def Close (a b : A) : Prop := RelMap closeSym ![a, b]

/-- `a` carries a letter satisfying `P`. -/
def LabIn (P : Tok → Bool) (a : A) : Prop := ∃ t, P t = true ∧ Lab t a

/-- `b` immediately follows `a`. -/
def Succ (a b : A) : Prop := Lt a b ∧ ∀ z, Lt a z → ¬ Lt z b

@[simp] theorem relMap_lt (a b : A) : RelMap ltSym ![a, b] ↔ Lt a b := Iff.rfl
@[simp] theorem relMap_lab (t : Tok) (a : A) : RelMap (labSym t) ![a] ↔ Lab t a := Iff.rfl
@[simp] theorem relMap_close (a b : A) : RelMap closeSym ![a, b] ↔ Close a b := Iff.rfl

theorem formula_realize_ite {α : Type} (c : Prop) [Decidable c] (φ ψ : L.Formula α) (v : α → A) :
    (if c then φ else ψ).Realize v ↔ (if c then φ.Realize v else ψ.Realize v) := by
  split_ifs <;> rfl

open Classical in
/-- The letter carried by `a` (the first one in `allToks`, if there are several; `unit` if
there is none). -/
noncomputable def labelOf (a : A) : Tok := (allToks.find? fun t => decide (Lab t a)).getD .unit

theorem labelOf_eq {a : A} {t : Tok} (ht : Lab t a) (hu : ∀ t', Lab t' a → t' = t) :
    labelOf a = t := by
  classical
  unfold labelOf
  cases h : allToks.find? (fun t => decide (Lab t a)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (decide_eq_true ht) (h t (mem_allToks t))
  | some s =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    exact hu s this

/-- Rank of an element along an order isomorphism onto `Fin n`. -/
theorem card_lt_eq [Fintype A] {n : ℕ} (f : A ≃ Fin n) (hf : ∀ a b, Lt a b ↔ f a < f b)
    (a : A) [DecidablePred fun b => Lt b a] :
    (Finset.univ.filter fun b => Lt b a).card = f a := by
  have : (Finset.univ.filter fun b => Lt b a) =
      (Finset.univ.filter fun k : Fin n => k < f a).map f.symm.toEmbedding := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, hf]
    constructor
    · intro h; exact ⟨f b, h, by simp⟩
    · rintro ⟨k, hk, rfl⟩; simpa using hk
  rw [this, Finset.card_map, Finset.filter_gt_eq_Iio, Fin.card_Iio]

end Reading

/-- Letters of the schema part of the word (before the expression). -/
def isPre : Tok → Bool
  | .dbEntry | .accEntry | .pattern | .inPos | .outPos => true
  | .bit .db _ | .bit .acc _ | .bit .inP _ | .bit .outP _ => true
  | _ => false

/-- Letters a word may start with. -/
def startOK (t : Tok) : Bool := t == .dbEntry || t == .accEntry || isNode t

/-- Letters allowed to follow a letter of the schema part of the word; there is no constraint
after the other letters. -/
def nextOK : Tok → Tok → Bool
  | .dbEntry, t | .bit .db _, t => isBit .db t || t == .dbEntry || t == .accEntry || isNode t
  | .accEntry, t | .bit .acc _, t => isBit .acc t || t == .pattern || t == .accEntry || isNode t
  | .pattern, t => t == .inPos || t == .outPos || t == .pattern || t == .accEntry || isNode t
  | .inPos, t | .bit .inP _, t =>
    isBit .inP t || t == .inPos || t == .outPos || t == .pattern || t == .accEntry || isNode t
  | .outPos, t | .bit .outP _, t =>
    isBit .outP t || t == .outPos || t == .pattern || t == .accEntry || isNode t
  | _, _ => true

/-- Nodes of a predicate (database or external), whose name follows in unary. -/
def isName (t : Tok) : Bool := t == .nDb || t == .nExt
/-- Nodes of a binary operator. -/
def isBinOp (t : Tok) : Bool := t == .nUnion || t == .nDiff || t == .nProd
/-- Letters of a constant tuple. -/
def isCvTok (t : Tok) : Bool := t == .cval || isBit .cv t
/-- Letters of a projection list. -/
def isPvTok (t : Tok) : Bool := t == .pval || isBit .pv t
/-- Bits of the positions of a selection. -/
def isSelBit (t : Tok) : Bool := isBit .selA t || isBit .selB t


/-- `lt` is irreflexive. -/
noncomputable def wfIrrefl : L.Sentence := fo% ∀ x, ¬ ltSym(x, x)
/-- `lt` is transitive. -/
noncomputable def wfTrans : L.Sentence := fo% ∀ x y z, ltSym(x, y) ∧ ltSym(y, z) → ltSym(x, z)
/-- `lt` is total. -/
noncomputable def wfTotal : L.Sentence := fo% ∀ x y, ltSym(x, y) ∨ x ≐ y ∨ ltSym(y, x)
/-- Every element carries a letter. -/
noncomputable def wfSomeLabel : L.Sentence := fo% ∀ x, ⋁ t : Tok, (labSym t)(x)
/-- No element carries two letters. -/
noncomputable def wfOneLabel : L.Sentence :=
  fo% ∀ x, ⋀ t : Tok, ⋀ t' : Tok, if t = t' then ⊤ᶠ else (labSym t)(x) → ¬ (labSym t')(x)


/-- The formula “`x` carries a letter satisfying `P`”. -/
noncomputable def labInF {α : Type} (P : Tok → Bool) (x : α) : L.Formula α :=
  fo%[x] ⋁ t : {t : Tok // P t = true}, (labSym t.1)(x)

/-- The formula “`y` immediately follows `x`”. -/
noncomputable def succF {α : Type} (x y : α) : L.Formula α :=
  fo%[x, y] ltSym(x, y) ∧ ∀ z, ltSym(x, z) → ¬ ltSym(z, y)

/-- The formula “`x` is the first position”. -/
noncomputable def minF {α : Type} (x : α) : L.Formula α := fo%[x] ∀ z, ¬ ltSym(z, x)

/-- The formula “`x` is the last position”. -/
noncomputable def maxF {α : Type} (x : α) : L.Formula α := fo%[x] ∀ z, ¬ ltSym(x, z)

/-- The formula “`x` precedes or equals `y`”. -/
noncomputable def leF {α : Type} (x y : α) : L.Formula α := fo%[x, y] ltSym(x, y) ∨ x ≐ y

section Realize

variable {A : Type} [L.Structure A] {α : Type} (v : α → A)

@[simp] theorem realize_labInF (P : Tok → Bool) (x : α) :
    (labInF P x).Realize v ↔ LabIn P (v x) := by
  simp only [labInF, Formula.realize_iSup, Formula.realize_rel₁, Term.realize_var, LabIn, Lab]
  exact ⟨fun ⟨t, h⟩ => ⟨t.1, t.2, h⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩⟩

@[simp] theorem realize_succF (x y : α) : (succF x y).Realize v ↔ Succ (v x) (v y) := by
  simp only [succF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    forall_fin_one_fun, Succ, Lt]

@[simp] theorem realize_minF (x : α) : (minF x).Realize v ↔ ∀ z, ¬ Lt z (v x) := by
  simp only [minF, Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, forall_fin_one_fun, Lt]

@[simp] theorem realize_maxF (x : α) : (maxF x).Realize v ↔ ∀ z, ¬ Lt (v x) z := by
  simp only [maxF, Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, forall_fin_one_fun, Lt]

@[simp] theorem realize_leF (x y : α) : (leF x y).Realize v ↔ Lt (v x) (v y) ∨ v x = v y := by
  simp only [leF, Formula.realize_sup, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Lt]

end Realize

/-- The word starts with `dbEntry`, `accEntry` or an expression node. -/
noncomputable def wfStart : L.Sentence := fo% ∀ x, minF⟨x⟩ → (labInF startOK)⟨x⟩

/-- Successions in the schema part of the word are allowed by `nextOK`: database entries,
then access-schema entries with their patterns, then an expression node. -/
noncomputable def wfStep : L.Sentence :=
  fo% ∀ x, ∀ y, succF⟨x, y⟩ → ⋀ t : Tok,
    if isPre t = true then (labSym t)(x) → (labInF (nextOK t))⟨y⟩ else ⊤ᶠ

/-- There is an expression node; the first one, the root, has its subexpression end at the last
position of the word. -/
noncomputable def wfRoot : L.Sentence :=
  fo% ∃ r, (labInF isNode)⟨r⟩ ∧ (∀ z, ltSym(z, r) → ¬ (labInF isNode)⟨z⟩) ∧
    ∀ q, closeSym(r, q) → maxF⟨q⟩

/-- `close` only starts at expression nodes, and goes forward. -/
noncomputable def wfCloseDom : L.Sentence :=
  fo% ∀ x, ∀ y, closeSym(x, y) → (labInF isNode)⟨x⟩ ∧ leF⟨x, y⟩

/-- Every expression node is linked by `close` to exactly one position. -/
noncomputable def wfCloseFun : L.Sentence :=
  fo% ∀ x, (labInF isNode)⟨x⟩ → ∃ y, closeSym(x, y) ∧ ∀ y', closeSym(x, y') → y' ≐ y

/-- The subexpression of a predicate node consists of the node and `unit` letters. -/
noncomputable def wfLeaf : L.Sentence :=
  fo% ∀ p, ∀ q, (labInF isName)⟨p⟩ ∧ closeSym(p, q) →
    ∀ z, ltSym(p, z) ∧ leF⟨z, q⟩ → (labSym Tok.unit)(z)

/-- The subexpression of a constant node consists of the node and `cval` and bit letters of
kind `cv`, the first letter after the node not being a bit. -/
noncomputable def wfConst : L.Sentence :=
  fo% ∀ p, ∀ q, (labSym Tok.nConst)(p) ∧ closeSym(p, q) →
    (∀ z, ltSym(p, z) ∧ leF⟨z, q⟩ → (labInF isCvTok)⟨z⟩) ∧
    ∀ z, succF⟨p, z⟩ → ¬ (labInF (isBit .cv))⟨z⟩

/-- A binary node is followed by its first subexpression, then immediately by its second,
which ends where the node's subexpression ends. -/
noncomputable def wfBinary : L.Sentence :=
  fo% ∀ p, (labInF isBinOp)⟨p⟩ → ∃ c₁, ∃ q₁, ∃ c₂, succF⟨p, c₁⟩ ∧ (labInF isNode)⟨c₁⟩ ∧
    closeSym(c₁, q₁) ∧ succF⟨q₁, c₂⟩ ∧ (labInF isNode)⟨c₂⟩ ∧
    ∀ q, closeSym(p, q) ↔ closeSym(c₂, q)

/-- A selection node is followed by bits of kind `selA`, then bits of kind `selB`, then its
subexpression, which ends where the node's subexpression ends. -/
noncomputable def wfSelect : L.Sentence :=
  fo% ∀ p, (labSym Tok.nSelect)(p) → ∃ c, ltSym(p, c) ∧ (labInF isNode)⟨c⟩ ∧
    (∀ z, ltSym(p, z) ∧ ltSym(z, c) → (labInF isSelBit)⟨z⟩) ∧
    (∀ z, ∀ z', ltSym(p, z) ∧ ltSym(z, z') ∧ ltSym(z', c) →
      (labInF (isBit .selB))⟨z⟩ → ¬ (labInF (isBit .selA))⟨z'⟩) ∧
    ∀ q, closeSym(p, q) ↔ closeSym(c, q)

/-- A projection node is followed by `pval` and bit letters of kind `pv` (a bit not coming
first), then its subexpression, which ends where the node's subexpression ends. -/
noncomputable def wfProj : L.Sentence :=
  fo% ∀ p, (labSym Tok.nProj)(p) → ∃ c, ltSym(p, c) ∧ (labInF isNode)⟨c⟩ ∧
    (∀ z, ltSym(p, z) ∧ ltSym(z, c) → (labInF isPvTok)⟨z⟩) ∧
    (∀ z, succF⟨p, z⟩ → ¬ (labInF (isBit .pv))⟨z⟩) ∧
    ∀ q, closeSym(p, q) ↔ closeSym(c, q)



/-- The structure is a word: `lt` is a strict linear order and every element carries exactly
one letter. -/
noncomputable def wfWord : L.Sentence :=
  wfIrrefl ⊓ wfTrans ⊓ wfTotal ⊓ wfSomeLabel ⊓ wfOneLabel

/-- The word follows the grammar of encoded instances, and `close` links each expression node to
the end of its subexpression. -/
noncomputable def wfGrammar : L.Sentence :=
  wfStart ⊓ (wfStep ⊓ (wfRoot ⊓ (wfCloseDom ⊓ (wfCloseFun ⊓ (wfLeaf ⊓ (wfConst ⊓
    (wfBinary ⊓ (wfSelect ⊓ wfProj))))))))

/-- Well-formedness of a structure: a word that follows the grammar of encoded instances, with
its `close` relation. -/
noncomputable def wfSentence : L.Sentence := wfWord ⊓ wfGrammar

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- Realization of a conjunction of sentences. -/
theorem realize_inf_sentence {A : Type} [L.Structure A] (φ ψ : L.Sentence) :
    A ⊨ φ ⊓ ψ ↔ A ⊨ φ ∧ A ⊨ ψ := Formula.realize_inf

section WordRealize
variable {A : Type} [L.Structure A]

/-- The meaning of `wfWord`. -/
theorem realize_wfWord : A ⊨ wfWord ↔
    ((∀ a : A, ¬ Lt a a) ∧ (∀ a b c : A, Lt a b → Lt b c → Lt a c) ∧
      (∀ a b : A, Lt a b ∨ a = b ∨ Lt b a)) ∧
    (∀ a : A, ∃ t, Lab t a) ∧ (∀ (a : A) t t', Lab t a → Lab t' a → t = t') := by
  simp only [wfWord, wfIrrefl, wfTrans, wfTotal, wfSomeLabel, wfOneLabel,
    Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_rel₂, Formula.realize_rel₁, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    Formula.realize_iSup, Formula.realize_iInf]
  simp only [formula_realize_ite, Formula.realize_top, Formula.realize_imp, Formula.realize_not,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inr]
  have h1 : ∀ p : A → Prop, (∀ i : Fin 1 → A, p (i 0)) ↔ ∀ a, p a :=
    fun p => ⟨fun h a => h (fun _ => a), fun h i => h (i 0)⟩
  have h2 : ∀ p : A → A → Prop, (∀ i : Fin 2 → A, p (i 0) (i 1)) ↔ ∀ a b, p a b :=
    fun p => ⟨fun h a b => by simpa using h ![a, b], fun h i => h (i 0) (i 1)⟩
  have h3 : ∀ p : A → A → A → Prop, (∀ i : Fin 3 → A, p (i 0) (i 1) (i 2)) ↔ ∀ a b c, p a b c :=
    fun p => ⟨fun h a b c => by simpa using h ![a, b, c], fun h i => h (i 0) (i 1) (i 2)⟩
  rw [h1 (fun a => ¬RelMap ltSym ![a, a]),
    h3 (fun a b c => RelMap ltSym ![a, b] ∧ RelMap ltSym ![b, c] → RelMap ltSym ![a, c]),
    h2 (fun a b => RelMap ltSym ![a, b] ∨ a = b ∨ RelMap ltSym ![b, a]),
    h1 (fun a => ∃ t, RelMap (labSym t) ![a]),
    h1 (fun a => ∀ t t' : Tok, if t = t' then True else
      (RelMap (labSym t) ![a] → ¬RelMap (labSym t') ![a]))]
  simp only [Lt, Lab, and_assoc]
  refine and_congr Iff.rfl (and_congr ⟨fun h a b c h1 h2 => h a b c ⟨h1, h2⟩,
    fun h a b c h' => h a b c h'.1 h'.2⟩ (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  constructor
  · intro h a t t' ht ht'
    by_contra hne
    have := h a t t'
    simp only [hne, ite_false] at this
    exact this ht ht'
  · intro h a t t'
    by_cases hne : t = t'
    · simp only [hne, ite_true]
    · simp only [hne, ite_false]
      exact fun ht ht' => hne (h a t t' ht ht')

end WordRealize


/-- `A` reads as the instance `x`: `A` is a word structure (every element carries exactly one
letter, and `lt` is a strict linear order of the elements, given by an order isomorphism onto
`Fin n`), and its word, read along `lt`, parses to `x`. The `close` relation is not read. -/
def Reads (A : Type) [L.Structure A] (x : Instance) : Prop :=
  (∀ a : A, ∃ t, Lab t a) ∧ (∀ (a : A) t t', Lab t a → Lab t' a → t = t') ∧
  ∃ (n : ℕ) (f : A ≃ Fin n), (∀ a b, Lt a b ↔ f a < f b) ∧
    parseInstance (List.ofFn fun k => labelOf (f.symm k)) = some x

/-- Reading is invariant under isomorphism. -/
theorem reads_of_equiv {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) (x : Instance)
    (h : Reads A x) : Reads B x := by
  obtain ⟨h1, h2, n, f, hf, hp⟩ := h
  have hlab : ∀ t (a : A), Lab t (e a) ↔ Lab t a := fun t a => (relMap_equiv₁ e (labSym t) a).symm
  have hlab' : ∀ t (b : B), Lab t b ↔ Lab t (e.symm b) := fun t b => by
    rw [← hlab t (e.symm b)]; simp
  have hlt' : ∀ b b' : B, Lt b b' ↔ Lt (e.symm b) (e.symm b') := fun b b' => by
    have := (relMap_equiv₂ e ltSym (e.symm b) (e.symm b'))
    simp only [Language.Equiv.apply_symm_apply] at this
    exact this.symm
  have hlabel : ∀ a : A, labelOf (e a) = labelOf a := fun a => by
    classical
    unfold labelOf
    have : (fun t => decide (Lab t (e a))) = fun t => decide (Lab t a) :=
      funext fun t => decide_eq_decide.mpr (hlab t a)
    rw [this]
  refine ⟨fun b => ?_, fun b t t' ht ht' => ?_, n, e.toEquiv.symm.trans f, fun b b' => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := h1 (e.symm b); exact ⟨t, (hlab' t b).mpr ht⟩
  · exact h2 (e.symm b) t t' ((hlab' t b).mp ht) ((hlab' t' b).mp ht')
  · rw [hlt', hf]; rfl
  · convert hp using 3
    funext k
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
    exact hlabel _

/-- The problem on finite structures: the structure reads as an instance that is a
yes-instance, i.e. a well-formed expression that is safe. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ x, Reads A x ∧ Problem.IsYes x
  iso_invariant e := ⟨fun ⟨x, hr, hy⟩ => ⟨x, reads_of_equiv e x hr, hy⟩,
    fun ⟨x, hr, hy⟩ => ⟨x, reads_of_equiv e.symm x hr, hy⟩⟩


/-! ## The encoded structures -/

/-- The structure of the encoding of `x`, on its universe `Fin (toks x).length`. -/
instance encStr (x : Instance) : L.Structure (Fin (toks x).length) := encoding.str x

theorem enc_lt (x : Instance) (a b : Fin (toks x).length) : Lt a b ↔ a < b := by
  show decide _ = true ↔ _
  simp

theorem enc_lab (x : Instance) (t : Tok) (a : Fin (toks x).length) :
    Lab t a ↔ (toks x).get a = t := by
  show decide _ = true ↔ _
  simp

theorem enc_labelOf (x : Instance) (a : Fin (toks x).length) : labelOf a = (toks x).get a :=
  labelOf_eq ((enc_lab x _ a).mpr rfl) (fun t' h => ((enc_lab x t' a).mp h).symm)

theorem reads_encoding (x y : Instance) :
    Reads (Fin (toks x).length) y ↔ y = capInstance x := by
  constructor
  · rintro ⟨-, -, n, f, hf, hp⟩
    have hval : ∀ a : Fin (toks x).length, (f a : ℕ) = a := by
      intro a
      classical
      rw [← card_lt_eq f hf a, card_lt_eq (Equiv.refl _) (fun a b => enc_lt x a b) a]
      rfl
    have hn : n = (toks x).length := by
      have := Fintype.card_congr f
      simp only [Fintype.card_fin] at this
      exact this.symm
    have hw : (List.ofFn fun k => labelOf (f.symm k)) = toks x := by
      apply List.ext_get
      · simp [hn]
      · intro k h1 h2
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        rw [enc_labelOf]
        congr 1
        apply Fin.ext
        have := hval (f.symm ⟨k, by simpa using h1⟩)
        simp only [Equiv.apply_symm_apply] at this
        exact this.symm
    rw [hw, parseInstance_toks] at hp
    exact (Option.some.inj hp).symm
  · rintro rfl
    refine ⟨fun a => ⟨_, (enc_lab x _ a).mpr rfl⟩,
      fun a t t' ht ht' => ((enc_lab x t a).mp ht).symm.trans ((enc_lab x t' a).mp ht'),
      (toks x).length, Equiv.refl _, fun a b => enc_lt x a b, ?_⟩
    have : (List.ofFn fun k => labelOf ((Equiv.refl (Fin (toks x).length)).symm k)) = toks x := by
      simp only [Equiv.refl_symm, Equiv.refl_apply, enc_labelOf]
      exact List.ofFn_get _
    rw [this, parseInstance_toks]


/-! ### The prefix of the word -/

/-- The schema part of the word of `x`. -/
def pre (x : Instance) : List Tok :=
  listToks .dbEntry .db x.dbSchema ++ x.accessSchema.flatMap accToks

theorem toks_eq (x : Instance) : toks x = pre x ++ exprToks (Problem.size x) x.expr := by
  simp [toks, pre]

theorem mem_numToks {c : BitCtx} {n : ℕ} {t : Tok} (h : t ∈ numToks c n) : isBit c t = true := by
  simp only [numToks, List.mem_map] at h
  obtain ⟨b, -, rfl⟩ := h
  simp [isBit]

theorem mem_listToks {m : Tok} {c : BitCtx} {l : List ℕ} {t : Tok} (h : t ∈ listToks m c l) :
    t = m ∨ isBit c t = true := by
  simp only [listToks, List.mem_flatMap, List.mem_cons] at h
  obtain ⟨n, -, h | h⟩ := h
  · exact Or.inl h
  · exact Or.inr (mem_numToks h)

theorem isPre_of_bit {c : BitCtx} {t : Tok} (hc : c = .db ∨ c = .acc ∨ c = .inP ∨ c = .outP)
    (h : isBit c t = true) : isPre t = true := by
  cases t with
  | bit c' b =>
    simp only [isBit, beq_iff_eq] at h
    subst h
    rcases hc with rfl | rfl | rfl | rfl <;> rfl
  | _ => simp [isBit] at h

theorem mem_pre {x : Instance} {t : Tok} (h : t ∈ pre x) : isPre t = true := by
  simp only [pre, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨a, -, h⟩
  · rcases mem_listToks h with rfl | h
    · rfl
    · exact isPre_of_bit (by simp) h
  · simp only [accToks, List.mem_cons, List.mem_append, List.mem_flatMap] at h
    rcases h with rfl | h | ⟨p, -, h⟩
    · rfl
    · exact isPre_of_bit (by simp) (mem_numToks h)
    · simp only [patternToks, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · rfl
      · rcases mem_listToks h with rfl | h
        · rfl
        · exact isPre_of_bit (by simp) h
      · rcases mem_listToks h with rfl | h
        · rfl
        · exact isPre_of_bit (by simp) h

theorem mem_exprToks {B : ℕ} {e : Expr} {t : Tok} (h : t ∈ exprToks B e) :
    isNode t = true ∨ t = .unit ∨ isCvTok t = true ∨ isPvTok t = true ∨ isSelBit t = true := by
  induction e with
  | db R | ext R =>
    simp only [exprToks, List.mem_cons, List.mem_replicate] at h
    rcases h with rfl | ⟨-, rfl⟩
    · simp [isNode]
    · simp
  | const α =>
    simp only [exprToks, List.mem_cons] at h
    rcases h with rfl | h
    · simp [isNode]
    · rcases mem_listToks h with rfl | h <;> simp [isCvTok, h]
  | union e₁ e₂ ih₁ ih₂ | diff e₁ e₂ ih₁ ih₂ | prod e₁ e₂ ih₁ ih₂ =>
    simp only [exprToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · simp [isNode]
    · exact ih₁ h
    · exact ih₂ h
  | select i j e ih =>
    simp only [exprToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h | h
    · simp [isNode]
    · simp [isSelBit, mem_numToks h]
    · simp [isSelBit, mem_numToks h]
    · exact ih h
  | proj s e ih =>
    simp only [exprToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · simp [isNode]
    · rcases mem_listToks h with rfl | h <;> simp [isPvTok, h]
    · exact ih h

theorem not_isPre_of_mem_exprToks {B : ℕ} {e : Expr} {t : Tok} (h : t ∈ exprToks B e) :
    isPre t = false := by
  rcases mem_exprToks h with h | rfl | h | h | h
  · cases t <;> simp_all [isNode, isPre]
  · rfl
  · cases t with
    | bit c b => cases c <;> simp_all [isCvTok, isBit, isPre]
    | _ => simp_all [isCvTok, isBit, isPre]
  · cases t with
    | bit c b => cases c <;> simp_all [isPvTok, isBit, isPre]
    | _ => simp_all [isPvTok, isBit, isPre]
  · cases t with
    | bit c b => cases c <;> simp_all [isSelBit, isBit, isPre]
    | _ => simp_all [isSelBit, isBit]

theorem not_isNode_of_isPre {t : Tok} (h : isPre t = true) : isNode t = false := by
  cases t with
  | bit c b => rfl
  | _ => simp_all [isPre, isNode]

/-! ### Successive tokens -/

/-- Allowed successions, as a relation. -/
def NextOK (a b : Tok) : Prop := nextOK a b = true

theorem nextOK_of_not_isPre {a : Tok} (h : isPre a = false) (b : Tok) : NextOK a b := by
  cases a with
  | bit c b' => cases c <;> simp_all [isPre, nextOK, NextOK]
  | _ => simp_all [isPre, nextOK, NextOK]

theorem chain_of_not_isPre (l : List Tok) (h : ∀ t ∈ l, isPre t = false) : l.IsChain NextOK := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    rw [List.isChain_cons]
    exact ⟨fun b _ => nextOK_of_not_isPre (h a (by simp)) b,
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩

theorem chain_bits (c : BitCtx) (bs : List Bool) (r : List Tok)
    (hR : ∀ b b', NextOK (.bit c b) (.bit c b'))
    (hr : HeadSat (fun t => ∀ b, NextOK (.bit c b) t) r) (hc : r.IsChain NextOK) :
    (bs.map (Tok.bit c) ++ r).IsChain NextOK := by
  induction bs with
  | nil => simpa using hc
  | cons b bs ih =>
    rw [List.map_cons, List.cons_append, List.isChain_cons]
    refine ⟨?_, ih⟩
    cases bs with
    | nil => intro t ht; exact hr t (by simpa using ht) b
    | cons b' bs => intro t ht; simp at ht; subst ht; exact hR b b'

theorem chain_listToks (m : Tok) (c : BitCtx) (l : List ℕ) (r : List Tok)
    (hm : ∀ b, NextOK m (.bit c b)) (hbm : ∀ b, NextOK (.bit c b) m)
    (hR : ∀ b b', NextOK (.bit c b) (.bit c b'))
    (hr : HeadSat (fun t => ∀ b, NextOK (.bit c b) t) r) (hc : r.IsChain NextOK) :
    (listToks m c l ++ r).IsChain NextOK := by
  induction l with
  | nil => simpa [listToks] using hc
  | cons n l ih =>
    have e : listToks m c (n :: l) ++ r = m :: (numToks c n ++ (listToks m c l ++ r)) := by
      simp [listToks]
    rw [e, List.isChain_cons]
    refine ⟨head_numToks_append c n _ hm, chain_bits c _ _ hR ?_ ih⟩
    exact head_append (head_listToks (P := fun t => ∀ b, NextOK (.bit c b) t) m c l hbm) hr

theorem chain_patterns (ps : List AccessPattern) (r : List Tok)
    (hr : HeadSat (fun t => t = .accEntry ∨ isNode t = true) r) (hc : r.IsChain NextOK) :
    (ps.flatMap patternToks ++ r).IsChain NextOK := by
  induction ps with
  | nil => simpa using hc
  | cons p ps ih =>
    have hrest : HeadSat (fun t => t = .pattern ∨ t = .accEntry ∨ isNode t = true)
        (ps.flatMap patternToks ++ r) :=
      head_patterns ps r (Or.inl rfl) (fun t ht => Or.inr (hr t ht))
    have e : (p :: ps).flatMap patternToks ++ r =
        .pattern :: (listToks .inPos .inP (p.1.sort (· ≤ ·)) ++
        (listToks .outPos .outP (p.2.sort (· ≤ ·)) ++ (ps.flatMap patternToks ++ r))) := by
      simp [patternToks]
    rw [e, List.isChain_cons]
    refine ⟨?_, ?_⟩
    · refine head_append (head_listToks (P := fun t => NextOK .pattern t) _ _ _ rfl) ?_
      refine head_append (head_listToks (P := fun t => NextOK .pattern t) _ _ _ rfl) ?_
      intro t ht
      rcases hrest t ht with rfl | rfl | h <;> simp_all [NextOK, nextOK]
    · refine chain_listToks _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_
      · refine head_append (head_listToks (P := fun t => ∀ b, NextOK (.bit .inP b) t)
          _ _ _ (fun _ => rfl)) ?_
        intro t ht b
        rcases hrest t ht with rfl | rfl | h <;> simp_all [NextOK, nextOK]
      · refine chain_listToks _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_ ih
        intro t ht b
        rcases hrest t ht with rfl | rfl | h <;> simp_all [NextOK, nextOK]

theorem chain_accs (as : List (ℕ × Finset AccessPattern)) (r : List Tok)
    (hr : HeadSat (fun t => isNode t = true) r) (hc : r.IsChain NextOK) :
    (as.flatMap accToks ++ r).IsChain NextOK := by
  induction as with
  | nil => simpa using hc
  | cons a as ih =>
    have hrest : HeadSat (fun t => t = .accEntry ∨ isNode t = true) (as.flatMap accToks ++ r) := by
      cases as with
      | nil => intro t ht; exact Or.inr (hr t (by simpa using ht))
      | cons q qs => intro t ht; simp [accToks] at ht; exact Or.inl ht.symm
    have e : (a :: as).flatMap accToks ++ r = .accEntry :: (numToks .acc a.1 ++
        ((a.2.sort PatLE).flatMap patternToks ++ (as.flatMap accToks ++ r))) := by
      simp [accToks]
    rw [e, List.isChain_cons]
    refine ⟨head_numToks_append _ _ _ (fun _ => rfl), ?_⟩
    refine chain_bits _ _ _ (fun _ _ => rfl) ?_ (chain_patterns _ _ hrest ih)
    refine head_patterns (P := fun t => ∀ b, NextOK (.bit .acc b) t) _ _ (fun _ => rfl) ?_
    intro t ht b
    rcases hrest t ht with rfl | h <;> simp_all [NextOK, nextOK]

theorem chain_toks (x : Instance) : (toks x).IsChain NextOK := by
  have hE : (exprToks (Problem.size x) x.expr).IsChain NextOK :=
    chain_of_not_isPre _ (fun t ht => not_isPre_of_mem_exprToks ht)
  have hEh : HeadSat (fun t => isNode t = true) (exprToks (Problem.size x) x.expr) := by
    simpa using head_exprToks (P := fun t => isNode t = true) (Problem.size x) x.expr []
      (fun _ h => h)
  unfold toks
  refine chain_listToks _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_
    (chain_accs _ _ hEh hE)
  intro t ht b
  cases h : x.accessSchema with
  | nil =>
    rw [h] at ht
    have := hEh t (by simpa using ht)
    simp_all [NextOK, nextOK]
  | cons a as => rw [h] at ht; simp [accToks] at ht; subst ht; rfl

/-! ### Subexpressions -/

theorem drop_append_ge {A X : List Tok} {k : ℕ} (h : A.length ≤ k) :
    (A ++ X).drop k = X.drop (k - A.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

theorem headSat_drop_lt {P : Tok → Prop} {A X : List Tok} {k : ℕ} (hk : k < A.length)
    (h : HeadSat P ((A ++ X).drop k)) : ∃ t ∈ A, P t := by
  refine ⟨A[k], List.getElem_mem hk, h _ ?_⟩
  rw [List.head?_drop, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  rfl

theorem decomp (B : ℕ) : ∀ (e : Expr) (r : List Tok), HeadSat (fun t => isNode t = true) r →
    ∀ k, k < (exprToks B e).length → HeadSat (fun t => isNode t = true) ((exprToks B e ++ r).drop k) →
    ∃ e' r', (exprToks B e ++ r).drop k = exprToks B e' ++ r' ∧
      HeadSat (fun t => isNode t = true) r' := by
  have hn : ∀ (e : Expr) (r : List Tok), HeadSat (fun t => isNode t = true) (exprToks B e ++ r) :=
    fun e r => head_exprToks B e r (fun _ h => h)
  intro e
  induction e with
  | db R | ext R =>
    intro r hr k hk hk'
    cases k with
    | zero => exact ⟨_, r, rfl, hr⟩
    | succ k =>
      simp only [exprToks, List.cons_append, List.drop_succ_cons, List.length_cons,
        List.length_replicate] at hk hk'
      obtain ⟨t, ht, hnode⟩ := headSat_drop_lt (by simp only [List.length_replicate]; omega) hk'
      rw [List.eq_of_mem_replicate ht] at hnode
      simp [isNode] at hnode
  | const α =>
    intro r hr k hk hk'
    cases k with
    | zero => exact ⟨_, r, rfl, hr⟩
    | succ k =>
      simp only [exprToks, List.cons_append, List.drop_succ_cons, List.length_cons] at hk hk'
      obtain ⟨t, ht, hnode⟩ := headSat_drop_lt (by omega) hk'
      rcases mem_listToks ht with rfl | h
      · simp [isNode] at hnode
      · cases t <;> simp_all [isNode, isBit]
  | union e₁ e₂ ih₁ ih₂ | diff e₁ e₂ ih₁ ih₂ | prod e₁ e₂ ih₁ ih₂ =>
    intro r hr k hk hk'
    cases k with
    | zero => exact ⟨_, r, rfl, hr⟩
    | succ k =>
      simp only [exprToks, List.cons_append, List.drop_succ_cons, List.length_cons,
        List.length_append, List.append_assoc] at hk hk' ⊢
      by_cases h₁ : k < (exprToks B e₁).length
      · exact ih₁ _ (hn e₂ r) k h₁ hk'
      · rw [drop_append_ge (by omega)] at hk' ⊢
        exact ih₂ r hr _ (by omega) hk'
  | select i j e ih =>
    intro r hr k hk hk'
    cases k with
    | zero => exact ⟨_, r, rfl, hr⟩
    | succ k =>
      simp only [exprToks, List.cons_append, List.drop_succ_cons, List.length_cons,
        List.length_append, List.append_assoc] at hk hk' ⊢
      by_cases h₁ : k < (numToks .selA i).length
      · obtain ⟨t, ht, hnode⟩ := headSat_drop_lt h₁ hk'
        have := mem_numToks ht
        cases t <;> simp_all [isNode, isBit]
      rw [drop_append_ge (by omega)] at hk' ⊢
      by_cases h₂ : k - (numToks .selA i).length < (numToks .selB j).length
      · obtain ⟨t, ht, hnode⟩ := headSat_drop_lt h₂ hk'
        have := mem_numToks ht
        cases t <;> simp_all [isNode, isBit]
      rw [drop_append_ge (by omega)] at hk' ⊢
      exact ih r hr _ (by omega) hk'
  | proj s e ih =>
    intro r hr k hk hk'
    cases k with
    | zero => exact ⟨_, r, rfl, hr⟩
    | succ k =>
      simp only [exprToks, List.cons_append, List.drop_succ_cons, List.length_cons,
        List.length_append, List.append_assoc] at hk hk' ⊢
      by_cases h₁ : k < (listToks .pval .pv s).length
      · obtain ⟨t, ht, hnode⟩ := headSat_drop_lt h₁ hk'
        rcases mem_listToks ht with rfl | h
        · simp [isNode] at hnode
        · cases t <;> simp_all [isNode, isBit]
      rw [drop_append_ge (by omega)] at hk' ⊢
      exact ih r hr _ (by omega) hk'

theorem span_eq (B : ℕ) (e : Expr) (r : List Tok) (hr : HeadSat (fun t => isNode t = true) r) :
    span (exprToks B e ++ r) = (exprToks B e).length := by
  unfold span
  rw [parseExpr_exprToks B e r hr _ (by simp)]
  simp


/-! ### The encoded structures satisfy the grammar sentences -/

section EncGrammar

variable (x : Instance)

theorem enc_labIn (P : Tok → Bool) (a : Fin (toks x).length) :
    LabIn P a ↔ P (toks x)[(a : ℕ)] = true := by
  simp only [LabIn, enc_lab, List.get_eq_getElem]
  exact ⟨fun ⟨t, h, ht⟩ => ht ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem enc_succ (a b : Fin (toks x).length) : Succ a b ↔ (b : ℕ) = a + 1 := by
  simp only [Succ, enc_lt, Fin.lt_def]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    exact h2 ⟨a + 1, by omega⟩ (by simp) (by simp; omega)
  · intro h
    exact ⟨by omega, fun z h1 h2 => by omega⟩

theorem enc_close (a b : Fin (toks x).length) :
    Close a b ↔ isNode (toks x)[(a : ℕ)] = true ∧ (b : ℕ) + 1 = a + span ((toks x).drop a) := by
  show encRel x Rel.close ![a, b] = true ↔ _
  simp [encRel]

theorem getElem_of_headSat {P : Tok → Prop} {k : ℕ} (hk : k < (toks x).length)
    (h : HeadSat P ((toks x).drop k)) : P (toks x)[k] :=
  h _ (by rw [List.head?_drop, List.getElem?_eq_getElem hk]; rfl)

theorem headSat_drop_of_mem {P : Tok → Prop} {A X : List Tok} {k : ℕ} (hk : k < A.length)
    (h : ∀ t ∈ A, P t) : HeadSat P ((A ++ X).drop k) := by
  intro t ht
  rw [List.head?_drop, List.getElem?_append_left hk, List.getElem?_eq_getElem hk] at ht
  cases ht
  exact h _ (List.getElem_mem hk)

theorem enc_node_drop (a : ℕ) (ha : a < (toks x).length) (hn : isNode (toks x)[a] = true) :
    ∃ e' r', (toks x).drop a = exprToks (Problem.size x) e' ++ r' ∧
      HeadSat (fun t => isNode t = true) r' := by
  have hm : (pre x).length ≤ a := by
    by_contra h
    have hmem : (toks x)[a] ∈ pre x := by
      have : (toks x)[a] = (pre x)[a]'(by omega) := by
        simp only [toks_eq]
        exact List.getElem_append_left (by omega)
      rw [this]; exact List.getElem_mem _
    rw [not_isNode_of_isPre (mem_pre hmem)] at hn
    exact absurd hn (by simp)
  have e1 : (toks x).drop a = (exprToks (Problem.size x) x.expr ++ []).drop (a - (pre x).length) := by
    rw [List.append_nil, ← drop_append_ge hm, ← toks_eq]
  rw [e1]
  apply decomp _ _ _ (by simp [HeadSat])
  · have := congrArg List.length (toks_eq x)
    simp only [List.length_append] at this
    omega
  · rw [← e1]
    intro t ht
    rw [List.head?_drop, List.getElem?_eq_getElem ha] at ht
    cases ht
    exact hn

theorem span_node (a : ℕ) {e' : Expr} {r' : List Tok}
    (h : (toks x).drop a = exprToks (Problem.size x) e' ++ r')
    (hr : HeadSat (fun t => isNode t = true) r') :
    span ((toks x).drop a) = (exprToks (Problem.size x) e').length := by
  rw [h, span_eq _ _ _ hr]

theorem drop_add_of_drop {a : ℕ} {L : List Tok} (h : (toks x).drop a = L) (i : ℕ) :
    (toks x).drop (a + i) = L.drop i := by
  rw [← h, List.drop_drop]

theorem length_drop_of_drop {a : ℕ} {L : List Tok} (h : (toks x).drop a = L) :
    (toks x).length = a + L.length ∨ (toks x).length < a := by
  have := congrArg List.length h
  rw [List.length_drop] at this
  omega

theorem binary_aux (a : Fin (toks x).length) (op : Tok) (hop : isNode op = true) (e' e₁ e₂ : Expr)
    (r' : List Tok) (hd : (toks x).drop a = exprToks (Problem.size x) e' ++ r')
    (hr' : HeadSat (fun t => isNode t = true) r')
    (he : exprToks (Problem.size x) e' =
      op :: (exprToks (Problem.size x) e₁ ++ exprToks (Problem.size x) e₂)) :
    ∃ c₁ q₁ c₂ : Fin (toks x).length, Succ a c₁ ∧ LabIn isNode c₁ ∧ Close c₁ q₁ ∧ Succ q₁ c₂ ∧
      LabIn isNode c₂ ∧ ∀ q, Close a q ↔ Close c₂ q := by
  have hpos₁ : 0 < (exprToks (Problem.size x) e₁).length := by cases e₁ <;> simp [exprToks]
  have hpos₂ : 0 < (exprToks (Problem.size x) e₂).length := by cases e₂ <;> simp [exprToks]
  have hlen := length_drop_of_drop x hd
  simp only [he, List.cons_append, List.length_cons, List.length_append] at hlen
  have ha := a.2
  have hlen' : (toks x).length = a + ((exprToks (Problem.size x) e₁).length + (exprToks (Problem.size x) e₂).length + 1 +
      r'.length) := by omega
  have hd₁ : (toks x).drop (a + 1) = exprToks (Problem.size x) e₁ ++ (exprToks (Problem.size x) e₂ ++ r') := by
    rw [drop_add_of_drop x hd 1, he]; simp
  have hd₂ : (toks x).drop (a + 1 + (exprToks (Problem.size x) e₁).length) = exprToks (Problem.size x) e₂ ++ r' := by
    rw [drop_add_of_drop x hd₁, List.drop_append_of_le_length le_rfl, List.drop_length,
      List.nil_append]
  have hn₁ : isNode (toks x)[a.1 + 1] = true :=
    getElem_of_headSat x (P := fun t => isNode t = true) (k := a.1 + 1) (by omega) (by rw [hd₁]; exact head_exprToks _ _ _ (fun _ h => h))
  have hn₂ : isNode (toks x)[a.1 + 1 + (exprToks (Problem.size x) e₁).length] = true :=
    getElem_of_headSat x (P := fun t => isNode t = true) (k := a.1 + 1 + (exprToks (Problem.size x) e₁).length)
      (by omega) (by rw [hd₂]; exact head_exprToks _ _ _ (fun _ h => h))
  have hn : isNode (toks x)[a.1] = true :=
    getElem_of_headSat x (P := fun t => isNode t = true) (k := a.1) a.2 (by rw [hd, he]; exact head_cons hop)
  refine ⟨⟨a + 1, by omega⟩, ⟨a + (exprToks (Problem.size x) e₁).length, by omega⟩,
    ⟨a + 1 + (exprToks (Problem.size x) e₁).length, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [enc_succ]
  · rw [enc_labIn]; exact hn₁
  · rw [enc_close]
    refine ⟨hn₁, ?_⟩
    simp only
    rw [span_node x _ hd₁ (head_exprToks _ _ _ (fun _ h => h))]
    omega
  · rw [enc_succ]; simp only; omega
  · rw [enc_labIn]; exact hn₂
  · intro q
    rw [enc_close, enc_close]
    simp only
    rw [span_node x _ hd hr', span_node x _ hd₂ hr', he]
    simp only [List.length_cons, List.length_append]
    constructor
    · rintro ⟨-, h⟩; exact ⟨hn₂, by omega⟩
    · rintro ⟨-, h⟩; exact ⟨hn, by omega⟩

theorem enc_shape (a : Fin (toks x).length) (hn : isNode (toks x)[(a : ℕ)] = true) :
    ∃ e' r', (toks x).drop a = exprToks (Problem.size x) e' ++ r' ∧
      HeadSat (fun t => isNode t = true) r' ∧
      HeadSat (fun t => t = (toks x)[(a : ℕ)]) (exprToks (Problem.size x) e' ++ r') := by
  obtain ⟨e', r', hd, hr⟩ := enc_node_drop x a a.2 hn
  refine ⟨e', r', hd, hr, ?_⟩
  rw [← hd]
  intro t ht
  rw [List.head?_drop, List.getElem?_eq_getElem a.2] at ht
  cases ht
  rfl

theorem leaf_aux (a : Fin (toks x).length) (op : Tok) (k : ℕ) (e' : Expr) (r' : List Tok)
    (hd : (toks x).drop a = exprToks (Problem.size x) e' ++ r')
    (hr' : HeadSat (fun t => isNode t = true) r')
    (he : exprToks (Problem.size x) e' = op :: List.replicate k .unit)
    (q : Fin (toks x).length) (hq : Close a q) (z : Fin (toks x).length)
    (hz : Lt a z ∧ (Lt z q ∨ z = q)) : Lab .unit z := by
  rw [enc_close, span_node x _ hd hr', he] at hq
  simp only [List.length_cons, List.length_replicate] at hq
  rw [enc_lt, enc_lt, Fin.lt_def, Fin.lt_def, Fin.ext_iff] at hz
  rw [enc_lab, List.get_eq_getElem]
  have hd' := drop_add_of_drop x hd (z - a)
  rw [show (a : ℕ) + (z - a) = z by omega, he, List.cons_append,
    show (z : ℕ) - a = (z - a - 1) + 1 by omega, List.drop_succ_cons] at hd'
  refine getElem_of_headSat x (P := fun t => t = .unit) z.2 ?_
  rw [hd']
  exact headSat_drop_of_mem (by simp; omega) (fun t ht => List.eq_of_mem_replicate ht)

theorem const_aux (a : Fin (toks x).length) (α : List ℕ) (e' : Expr) (r' : List Tok)
    (hd : (toks x).drop a = exprToks (Problem.size x) e' ++ r')
    (hr' : HeadSat (fun t => isNode t = true) r')
    (he : exprToks (Problem.size x) e' = .nConst :: listToks .cval .cv α)
    (q : Fin (toks x).length) (hq : Close a q) :
    (∀ z, Lt a z ∧ (Lt z q ∨ z = q) → LabIn isCvTok z) ∧
      ∀ z, Succ a z → ¬ LabIn (isBit .cv) z := by
  rw [enc_close, span_node x _ hd hr', he] at hq
  simp only [List.length_cons] at hq
  constructor
  · intro z hz
    rw [enc_lt, enc_lt, Fin.lt_def, Fin.lt_def, Fin.ext_iff] at hz
    rw [enc_labIn]
    have hd' := drop_add_of_drop x hd (z - a)
    rw [show (a : ℕ) + (z - a) = z by omega, he, List.cons_append,
      show (z : ℕ) - a = (z - a - 1) + 1 by omega, List.drop_succ_cons] at hd'
    refine getElem_of_headSat x (P := fun t => isCvTok t = true) z.2 ?_
    rw [hd']
    refine headSat_drop_of_mem (by omega) (fun t ht => ?_)
    rcases mem_listToks ht with rfl | h
    · rfl
    · simp [isCvTok, h]
  · intro z hz
    rw [enc_succ] at hz
    rw [enc_labIn, Bool.not_eq_true]
    have hd' := drop_add_of_drop x hd 1
    rw [he, List.cons_append, List.drop_succ_cons, List.drop_zero, ← hz] at hd'
    refine getElem_of_headSat x (P := fun t => isBit .cv t = false) z.2 ?_
    rw [hd']
    exact head_append (head_listToks _ _ _ rfl)
      (fun t ht => (node_facts t (hr' t ht)).2.2.2.2.2.2.2.2 _)

theorem select_aux (a : Fin (toks x).length) (i j : ℕ) (e' e'' : Expr) (r' : List Tok)
    (hd : (toks x).drop a = exprToks (Problem.size x) e' ++ r')
    (hr' : HeadSat (fun t => isNode t = true) r')
    (he : exprToks (Problem.size x) e' = .nSelect :: (numToks .selA i ++ (numToks .selB j ++
      exprToks (Problem.size x) e''))) :
    ∃ c : Fin (toks x).length, Lt a c ∧ LabIn isNode c ∧
      (∀ z, Lt a z ∧ Lt z c → LabIn isSelBit z) ∧
      (∀ z z', Lt a z ∧ Lt z z' ∧ Lt z' c → LabIn (isBit .selB) z → ¬ LabIn (isBit .selA) z') ∧
      ∀ q, Close a q ↔ Close c q := by
  have hpos : 0 < (exprToks (Problem.size x) e'').length := by cases e'' <;> simp [exprToks]
  have hlen := length_drop_of_drop x hd
  simp only [he, List.cons_append, List.length_cons, List.length_append] at hlen
  have ha := a.2
  set nA := (numToks .selA i).length
  set nB := (numToks .selB j).length
  have hdc : (toks x).drop (a + 1 + nA + nB) = exprToks (Problem.size x) e'' ++ r' := by
    rw [show (a : ℕ) + 1 + nA + nB = a + (1 + nA + nB) by omega, drop_add_of_drop x hd, he]
    simp only [List.cons_append, List.append_assoc]
    rw [show 1 + nA + nB = (nA + nB) + 1 by omega, List.drop_succ_cons, ← List.append_assoc,
      List.drop_append_of_le_length (by simp [nA, nB]), List.drop_eq_nil_of_le (by simp [nA, nB]),
      List.nil_append]
  have hbits : ∀ z : ℕ, a < z → z < a + 1 + nA + nB → (hz : z < (toks x).length) →
      (z < a + 1 + nA → isBit .selA (toks x)[z] = true) ∧
      (a + 1 + nA ≤ z → isBit .selB (toks x)[z] = true) := by
    intro z h1 h2 hz
    have hd' := drop_add_of_drop x hd (z - a)
    rw [show (a : ℕ) + (z - a) = z by omega, he, List.cons_append,
      show (z : ℕ) - a = (z - a - 1) + 1 by omega, List.drop_succ_cons, List.append_assoc,
      List.append_assoc] at hd'
    constructor
    · intro h3
      refine getElem_of_headSat x (P := fun t => isBit .selA t = true) hz ?_
      rw [hd']
      exact headSat_drop_of_mem (by omega) (fun t ht => mem_numToks ht)
    · intro h3
      refine getElem_of_headSat x (P := fun t => isBit .selB t = true) hz ?_
      rw [hd', drop_append_ge (by omega)]
      exact headSat_drop_of_mem (by omega) (fun t ht => mem_numToks ht)
  have hnc : isNode (toks x)[a.1 + 1 + nA + nB] = true :=
    getElem_of_headSat x (P := fun t => isNode t = true) (k := a.1 + 1 + nA + nB) (by omega)
      (by rw [hdc]; exact head_exprToks _ _ _ (fun _ h => h))
  have hn : isNode (toks x)[a.1] = true :=
    getElem_of_headSat x (P := fun t => isNode t = true) (k := a.1) a.2
      (by rw [hd, he]; exact head_cons rfl)
  refine ⟨⟨a + 1 + nA + nB, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [enc_lt, Fin.lt_def]; simp only; omega
  · rw [enc_labIn]; exact hnc
  · rintro z ⟨h1, h2⟩
    rw [enc_lt, Fin.lt_def] at h1 h2
    simp only at h2
    rw [enc_labIn]
    have := hbits z h1 h2 z.2
    by_cases h3 : (z : ℕ) < a + 1 + nA
    · simp [isSelBit, this.1 h3]
    · simp [isSelBit, this.2 (by omega)]
  · rintro z z' ⟨h1, h2, h3⟩ hB hA
    rw [enc_lt, Fin.lt_def] at h1 h2 h3
    simp only at h3
    rw [enc_labIn] at hB hA
    have hz := hbits z h1 (by omega) z.2
    have hz' := hbits z' (by omega) h3 z'.2
    by_cases h4 : (z : ℕ) < a + 1 + nA
    · have := hz.1 h4
      cases ht : (toks x)[(z : ℕ)] <;> simp_all [isBit]
    · have := hz'.2 (by omega)
      cases ht : (toks x)[(z' : ℕ)] <;> simp_all [isBit]
  · intro q
    rw [enc_close, enc_close]
    simp only
    rw [span_node x _ hd hr', span_node x _ hdc hr', he]
    simp only [List.length_cons, List.length_append]
    constructor
    · rintro ⟨-, h⟩; exact ⟨hnc, by omega⟩
    · rintro ⟨-, h⟩; exact ⟨hn, by omega⟩

theorem proj_aux (a : Fin (toks x).length) (s : List ℕ) (e' e'' : Expr) (r' : List Tok)
    (hd : (toks x).drop a = exprToks (Problem.size x) e' ++ r')
    (hr' : HeadSat (fun t => isNode t = true) r')
    (he : exprToks (Problem.size x) e' = .nProj :: (listToks .pval .pv s ++
      exprToks (Problem.size x) e'')) :
    ∃ c : Fin (toks x).length, Lt a c ∧ LabIn isNode c ∧
      (∀ z, Lt a z ∧ Lt z c → LabIn isPvTok z) ∧
      (∀ z, Succ a z → ¬ LabIn (isBit .pv) z) ∧
      ∀ q, Close a q ↔ Close c q := by
  have hpos : 0 < (exprToks (Problem.size x) e'').length := by cases e'' <;> simp [exprToks]
  have hlen := length_drop_of_drop x hd
  simp only [he, List.cons_append, List.length_cons, List.length_append] at hlen
  have ha := a.2
  set nP := (listToks .pval .pv s).length
  have hdc : (toks x).drop (a + 1 + nP) = exprToks (Problem.size x) e'' ++ r' := by
    rw [show (a : ℕ) + 1 + nP = a + (nP + 1) by omega, drop_add_of_drop x hd, he]
    simp only [List.cons_append, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_append_of_le_length le_rfl, List.drop_length,
      List.nil_append]
  have hnc : isNode (toks x)[a.1 + 1 + nP] = true :=
    getElem_of_headSat x (P := fun t => isNode t = true) (k := a.1 + 1 + nP) (by omega)
      (by rw [hdc]; exact head_exprToks _ _ _ (fun _ h => h))
  have hn : isNode (toks x)[a.1] = true :=
    getElem_of_headSat x (P := fun t => isNode t = true) (k := a.1) a.2
      (by rw [hd, he]; exact head_cons rfl)
  refine ⟨⟨a + 1 + nP, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [enc_lt, Fin.lt_def]; simp only; omega
  · rw [enc_labIn]; exact hnc
  · rintro z ⟨h1, h2⟩
    rw [enc_lt, Fin.lt_def] at h1 h2
    simp only at h2
    rw [enc_labIn]
    have hd' := drop_add_of_drop x hd (z - a)
    rw [show (a : ℕ) + (z - a) = z by omega, he, List.cons_append,
      show (z : ℕ) - a = (z - a - 1) + 1 by omega, List.drop_succ_cons, List.append_assoc] at hd'
    refine getElem_of_headSat x (P := fun t => isPvTok t = true) z.2 ?_
    rw [hd']
    refine headSat_drop_of_mem (by omega) (fun t ht => ?_)
    rcases mem_listToks ht with rfl | h
    · rfl
    · simp [isPvTok, h]
  · intro z hz
    rw [enc_succ] at hz
    rw [enc_labIn, Bool.not_eq_true]
    have hd' := drop_add_of_drop x hd 1
    rw [he, List.cons_append, List.drop_succ_cons, List.drop_zero, ← hz] at hd'
    refine getElem_of_headSat x (P := fun t => isBit .pv t = false) z.2 ?_
    rw [hd', List.append_assoc]
    exact head_append (head_listToks _ _ _ rfl) (head_exprToks _ _ _
      (fun t ht => (node_facts t ht).2.2.2.2.2.2.2.2 _))
  · intro q
    rw [enc_close, enc_close]
    simp only
    rw [span_node x _ hd hr', span_node x _ hdc hr', he]
    simp only [List.length_cons, List.length_append]
    constructor
    · rintro ⟨-, h⟩; exact ⟨hnc, by omega⟩
    · rintro ⟨-, h⟩; exact ⟨hn, by omega⟩

/-- The letter of the root constructor of an expression. -/
def headTok : Expr → Tok
  | .db _ => .nDb
  | .ext _ => .nExt
  | .const _ => .nConst
  | .union _ _ => .nUnion
  | .diff _ _ => .nDiff
  | .prod _ _ => .nProd
  | .select _ _ _ => .nSelect
  | .proj _ _ => .nProj

theorem enc_shape' (a : Fin (toks x).length) (hn : isNode (toks x)[(a : ℕ)] = true) :
    ∃ e' r', (toks x).drop a = exprToks (Problem.size x) e' ++ r' ∧
      HeadSat (fun t => isNode t = true) r' ∧ (toks x)[(a : ℕ)] = headTok e' := by
  obtain ⟨e', r', hd, hr, hh⟩ := enc_shape x a hn
  refine ⟨e', r', hd, hr, ?_⟩
  cases e' <;> exact (hh _ (by simp [exprToks, headTok])).symm

theorem headSat_toks (P : Tok → Prop) (h1 : P .dbEntry) (h2 : P .accEntry)
    (h3 : ∀ t, isNode t = true → P t) : HeadSat P (toks x) := by
  unfold toks
  refine head_append (head_listToks _ _ _ h1) ?_
  cases x.accessSchema with
  | nil => simpa using head_exprToks _ _ [] h3
  | cons a as => simp [accToks, HeadSat, h2]

theorem enc_wfStart : Fin (toks x).length ⊨ wfStart := by
  simp only [wfStart, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Sum.elim_inr, realize_labInF, realize_minF,
    forall_fin_one_fun]
  intro a ha
  have h0 : (a : ℕ) = 0 := by
    by_contra h
    exact ha ⟨0, by omega⟩ (by rw [enc_lt, Fin.lt_def]; simp; omega)
  rw [enc_labIn]
  have hS := headSat_toks x (fun t => startOK t = true) rfl rfl (fun t h => by simp [startOK, h])
  have := getElem_of_headSat x (P := fun t => startOK t = true) (k := 0) (by omega)
    (by simpa using hS)
  obtain ⟨a, ha'⟩ := a
  simp only at h0
  subst h0
  exact this

theorem enc_wfStep : Fin (toks x).length ⊨ wfStep := by
  simp only [wfStep, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iInf, Formula.realize_top, formula_realize_ite, Formula.realize_rel₁,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_labInF, realize_succF,
    forall_fin_one_fun, relMap_lab]
  intro a b hab t
  by_cases ht : isPre t = true
  · simp only [ht, ite_true]
    intro hl
    rw [enc_succ] at hab
    rw [enc_lab, List.get_eq_getElem] at hl
    rw [enc_labIn]
    have := (chain_toks x).getElem a (by omega)
    simp only [NextOK, hl] at this
    have hb : (toks x)[(b : ℕ)] = (toks x)[(a : ℕ) + 1] := by simp [hab]
    rw [hb]; exact this
  · simp only [ht]
    trivial

theorem enc_wfRoot : Fin (toks x).length ⊨ wfRoot := by
  simp only [wfRoot, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_labInF, realize_maxF,
    forall_fin_one_fun, exists_fin_one_fun, relMap_lt, relMap_close]
  have hlen : (toks x).length = (pre x).length + (exprToks (Problem.size x) x.expr).length := by
    rw [toks_eq, List.length_append]
  have hpos : 0 < (exprToks (Problem.size x) x.expr).length := by
    cases x.expr <;> simp [exprToks]
  have hd : (toks x).drop (pre x).length = exprToks (Problem.size x) x.expr ++ [] := by
    rw [toks_eq, List.drop_left, List.append_nil]
  have hn : isNode (toks x)[(pre x).length] = true :=
    getElem_of_headSat x (P := fun t => isNode t = true) (k := (pre x).length) (by omega)
      (by rw [hd]; exact head_exprToks _ _ _ (fun _ h => h))
  refine ⟨⟨(pre x).length, by omega⟩, ?_, ?_, ?_⟩
  · rw [enc_labIn]; exact hn
  · intro z hz
    rw [enc_lt, Fin.lt_def] at hz
    rw [enc_labIn, Bool.not_eq_true]
    have hmem : (toks x)[(z : ℕ)] ∈ pre x := by
      have : (toks x)[(z : ℕ)] = (pre x)[(z : ℕ)]'hz := by
        simp only [toks_eq]
        exact List.getElem_append_left hz
      rw [this]; exact List.getElem_mem _
    exact not_isNode_of_isPre (mem_pre hmem)
  · intro q hq z hz
    rw [enc_close] at hq
    rw [enc_lt, Fin.lt_def] at hz
    simp only at hq
    rw [hd, span_eq _ _ _ (by simp [HeadSat])] at hq
    have := z.2
    omega

theorem enc_wfCloseDom : Fin (toks x).length ⊨ wfCloseDom := by
  simp only [wfCloseDom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    realize_labInF, realize_leF, forall_fin_one_fun, relMap_close]
  intro a b hab
  rw [enc_close] at hab
  obtain ⟨e', r', hd, hr, -⟩ := enc_shape x a hab.1
  rw [span_node x _ hd hr] at hab
  have hpos : 0 < (exprToks (Problem.size x) e').length := by cases e' <;> simp [exprToks]
  refine ⟨(enc_labIn x _ a).mpr hab.1, ?_⟩
  rw [enc_lt, Fin.lt_def, Fin.ext_iff]
  omega

theorem enc_wfCloseFun : Fin (toks x).length ⊨ wfCloseFun := by
  simp only [wfCloseFun, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_labInF, forall_fin_one_fun,
    exists_fin_one_fun, relMap_close]
  intro a ha
  rw [enc_labIn] at ha
  obtain ⟨e', r', hd, hr, -⟩ := enc_shape x a ha
  have hpos : 0 < (exprToks (Problem.size x) e').length := by cases e' <;> simp [exprToks]
  have hlen := length_drop_of_drop x hd
  simp only [List.length_append] at hlen
  have := a.2
  refine ⟨⟨a + (exprToks (Problem.size x) e').length - 1, by omega⟩, ?_, ?_⟩
  · rw [enc_close, span_node x _ hd hr]
    exact ⟨ha, by simp only; omega⟩
  · intro b hb
    rw [enc_close, span_node x _ hd hr] at hb
    apply Fin.ext
    simp only
    omega

theorem enc_wfLeaf : Fin (toks x).length ⊨ wfLeaf := by
  simp only [wfLeaf, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, Formula.realize_rel₁, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, realize_labInF, realize_leF, forall_fin_one_fun, relMap_close,
    relMap_lt, relMap_lab]
  rintro p q ⟨hp, hq⟩ z hz
  rw [enc_labIn] at hp
  have hn : isNode (toks x)[(p : ℕ)] = true := by
    simp only [isName, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with h | h <;> rw [h] <;> rfl
  obtain ⟨e', r', hd, hr, hh⟩ := enc_shape' x p hn
  rw [hh] at hp
  cases e' with
  | db R => exact leaf_aux x p _ _ _ r' hd hr rfl q hq z hz
  | ext l => exact leaf_aux x p _ _ _ r' hd hr rfl q hq z hz
  | _ => simp [isName, headTok] at hp

theorem enc_wfConst : Fin (toks x).length ⊨ wfConst := by
  simp only [wfConst, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, Formula.realize_rel₂, Formula.realize_rel₁,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_labInF, realize_leF, realize_succF,
    forall_fin_one_fun, relMap_close, relMap_lt, relMap_lab]
  rintro p q ⟨hp, hq⟩
  rw [enc_lab, List.get_eq_getElem] at hp
  obtain ⟨e', r', hd, hr, hh⟩ := enc_shape' x p (by rw [hp]; rfl)
  rw [hh] at hp
  cases e' with
  | const α => exact const_aux x p α _ r' hd hr rfl q hq
  | _ => simp [headTok] at hp

theorem enc_wfBinary : Fin (toks x).length ⊨ wfBinary := by
  simp only [wfBinary, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_iff, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_labInF, realize_succF,
    forall_fin_one_fun, exists_fin_one_fun, relMap_close]
  intro p hp
  rw [enc_labIn] at hp
  have hn : isNode (toks x)[(p : ℕ)] = true := by
    simp only [isBinOp, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with (h | h) | h <;> rw [h] <;> rfl
  obtain ⟨e', r', hd, hr, hh⟩ := enc_shape' x p hn
  rw [hh] at hp
  cases e' with
  | union e₁ e₂ => exact binary_aux x p _ rfl _ e₁ e₂ r' hd hr rfl
  | diff e₁ e₂ => exact binary_aux x p _ rfl _ e₁ e₂ r' hd hr rfl
  | prod e₁ e₂ => exact binary_aux x p _ rfl _ e₁ e₂ r' hd hr rfl
  | _ => simp [isBinOp, headTok] at hp

theorem enc_wfSelect : Fin (toks x).length ⊨ wfSelect := by
  simp only [wfSelect, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_not, Formula.realize_iff,
    Formula.realize_rel₂, Formula.realize_rel₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    realize_labInF, forall_fin_one_fun, exists_fin_one_fun, relMap_close, relMap_lt, relMap_lab]
  intro p hp
  rw [enc_lab, List.get_eq_getElem] at hp
  obtain ⟨e', r', hd, hr, hh⟩ := enc_shape' x p (by rw [hp]; rfl)
  rw [hh] at hp
  cases e' with
  | select i j e'' => exact select_aux x p i j _ e'' r' hd hr rfl
  | _ => simp [headTok] at hp

theorem enc_wfProj : Fin (toks x).length ⊨ wfProj := by
  simp only [wfProj, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_not, Formula.realize_iff,
    Formula.realize_rel₂, Formula.realize_rel₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    realize_labInF, realize_succF, forall_fin_one_fun, exists_fin_one_fun, relMap_close,
    relMap_lt, relMap_lab]
  intro p hp
  rw [enc_lab, List.get_eq_getElem] at hp
  obtain ⟨e', r', hd, hr, hh⟩ := enc_shape' x p (by rw [hp]; rfl)
  rw [hh] at hp
  cases e' with
  | proj s e'' => exact proj_aux x p s _ e'' r' hd hr rfl
  | _ => simp [headTok] at hp

end EncGrammar

theorem wellFormed_encoding (x : Instance) : wellFormed (Fin (toks x).length) := by
  show Fin (toks x).length ⊨ wfSentence
  simp only [wfSentence, wfGrammar, realize_inf_sentence]
  refine ⟨?_, enc_wfStart x, enc_wfStep x, enc_wfRoot x, enc_wfCloseDom x, enc_wfCloseFun x,
    enc_wfLeaf x, enc_wfConst x, enc_wfBinary x, enc_wfSelect x, enc_wfProj x⟩
  rw [realize_wfWord]
  simp only [enc_lt, enc_lab]
  refine ⟨⟨fun a => lt_irrefl _, fun a b c => lt_trans, fun a b => ?_⟩, fun a => ⟨_, rfl⟩,
    fun a t t' ht ht' => ht.symm.trans ht'⟩
  rcases lt_trichotomy a b with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)


theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro x
  change Problem.IsYes x ↔ (wellFormed ⊓ problem) (Fin (toks x).length)
  rw [DecisionProblem.min_holds]
  refine ⟨fun h => ⟨wellFormed_encoding x, capInstance x, (reads_encoding x _).mpr rfl,
    (isYes_capInstance x).mpr h⟩, ?_⟩
  rintro ⟨-, y, hr, hy⟩
  rw [reads_encoding] at hr
  subst hr
  exact (isYes_capInstance x).mp hy


/-! ## The readers on a budget compute as the readers with fuel -/

section BudgetReaders

open Coding

theorem readBits_len (c : BitCtx) :
    ∀ l : List Tok, (readBits c l).2 = l.drop (readBits c l).1.length ∧
      (readBits c l).1.length + (readBits c l).2.length = l.length
  | [] => by simp [readBits]
  | t :: rest => by
    have ih := readBits_len c rest
    cases t with
    | bit c' b =>
      by_cases h : c' = c
      · subst h
        simp only [readBits, ite_true, List.length_cons, List.drop_succ_cons]
        exact ⟨ih.1, by omega⟩
      · simp [readBits, h]
    | _ => simp [readBits]

theorem readUnits_len :
    ∀ l : List Tok, (readUnits l).2 = l.drop (readUnits l).1 ∧
      (readUnits l).1 + (readUnits l).2.length = l.length
  | [] => by simp [readUnits]
  | t :: rest => by
    have ih := readUnits_len rest
    by_cases h : t = .unit
    · subst h
      simp only [readUnits, ite_true, List.length_cons, List.drop_succ_cons]
      exact ⟨ih.1, by omega⟩
    · simp [readUnits, h]

theorem readBits_suffix (c : BitCtx) (l : List Tok) : (readBits c l).2 <:+ l := by
  rw [(readBits_len c l).1]; exact List.drop_suffix _ _

theorem readEntries_suffix (m : Tok) (c : BitCtx) :
    ∀ (f : ℕ) (l : List Tok), (readEntries m c f l).2 <:+ l
  | 0, l => by simp [readEntries]
  | _ + 1, [] => by simp [readEntries]
  | f + 1, t :: rest => by
    simp only [readEntries]
    split_ifs
    · exact ((readEntries_suffix m c f _).trans (readBits_suffix c rest)).trans
        (List.suffix_cons _ _)
    · exact List.suffix_refl _

theorem readPatterns_suffix : ∀ (f : ℕ) (l : List Tok), (readPatterns f l).2 <:+ l
  | 0, l => by simp [readPatterns]
  | _ + 1, [] => by simp [readPatterns]
  | f + 1, t :: rest => by
    simp only [readPatterns]
    split_ifs
    · exact (((readPatterns_suffix f _).trans (readEntries_suffix _ _ f _)).trans
        (readEntries_suffix _ _ f _)).trans (List.suffix_cons _ _)
    · exact List.suffix_refl _

theorem readAcc_suffix : ∀ (f : ℕ) (l : List Tok), (readAcc f l).2 <:+ l
  | 0, l => by simp [readAcc]
  | _ + 1, [] => by simp [readAcc]
  | f + 1, t :: rest => by
    simp only [readAcc]
    split_ifs
    · exact (((readAcc_suffix f _).trans (readPatterns_suffix f _)).trans
        (readBits_suffix _ _)).trans (List.suffix_cons _ _)
    · exact List.suffix_refl _

theorem drop_of_suffix {l r : List Tok} (h : r <:+ l) : l.drop (l.length - r.length) = r :=
  (List.suffix_iff_eq_drop.mp h).symm

/-- The budgeted reader of lists of numbers computes as `readEntries`. -/
theorem readEntriesB_spec (mk : Tok) (c : BitCtx) : ∀ (k : ℕ) (l : List Tok) (m f : ℕ),
    l.length < m → m ≤ k → l.length ≤ f →
    ∃ m', (Budget.fixAux (readEntriesF mk c) k l).raw m =
        some (((readEntries mk c f l).1, l.length - (readEntries mk c f l).2.length), m') ∧
      m ≤ m' + (l.length - (readEntries mk c f l).2.length) + 1 ∧ m' ≤ m
  | 0, l, m, f, h1, h2, _ => by omega
  | k + 1, l, m, f, h1, h2, h3 => by
    obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    cases l with
    | nil =>
      refine ⟨m0, ?_, by simp, by omega⟩
      cases f <;> simp [readEntriesF, readEntries]
    | cons t rest =>
      obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by simp at h3; omega⟩
      simp only [List.length_cons] at h1 h3
      by_cases ht : t = mk
      · subst ht
        have hb := readBits_len c rest
        obtain ⟨m', hr, hm1, hm2⟩ := readEntriesB_spec t c k (readBits c rest).2 m0 f0
          (by omega) (by omega) (by omega)
        have hs := (readEntries_suffix t c f0 (readBits c rest).2).length_le
        refine ⟨m', ?_, ?_, by omega⟩
        · simp only [readEntriesF, ite_true, Budget.raw_bind, ← hb.1, hr, readEntries,
            Budget.raw_pure, List.length_cons, Option.some.injEq, Prod.mk.injEq, and_true, true_and]
          omega
        · simp only [readEntries, ite_true, List.length_cons]
          omega
      · refine ⟨m0, ?_, by simp [readEntries, ht], by omega⟩
        simp [readEntriesF, readEntries, ht]

theorem readEntriesB_raw (mk : Tok) (c : BitCtx) (l : List Tok) (m f : ℕ)
    (h1 : l.length < m) (h3 : l.length ≤ f) :
    ∃ m', (readEntriesB mk c l).raw m =
        some (((readEntries mk c f l).1, l.length - (readEntries mk c f l).2.length), m') ∧
      m ≤ m' + (l.length - (readEntries mk c f l).2.length) + 1 ∧ m' ≤ m :=
  readEntriesB_spec mk c m l m f h1 le_rfl h3

/-- The budgeted reader of lists of access patterns computes as `readPatterns`. -/
theorem readPatternsB_spec : ∀ (k : ℕ) (l : List Tok) (m f : ℕ),
    3 * l.length < m → m ≤ k → l.length ≤ f →
    ∃ m', (Budget.fixAux readPatternsF k l).raw m =
        some (((readPatterns f l).1, l.length - (readPatterns f l).2.length), m') ∧
      m ≤ m' + 3 * (l.length - (readPatterns f l).2.length) + 1 ∧ m' ≤ m
  | 0, l, m, f, h1, h2, _ => by omega
  | k + 1, l, m, f, h1, h2, h3 => by
    obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    cases l with
    | nil =>
      refine ⟨m0, ?_, by simp, by omega⟩
      cases f <;> simp [readPatternsF, readPatterns]
    | cons t rest =>
      obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by simp at h3; omega⟩
      simp only [List.length_cons] at h1 h3
      by_cases ht : t = .pattern
      · subst ht
        obtain ⟨ma, ha, ha1, ha2⟩ := readEntriesB_raw .inPos .inP rest m0 f0 (by omega) (by omega)
        have hsa := readEntries_suffix .inPos .inP f0 rest
        have hla := hsa.length_le
        obtain ⟨mb, hb, hb1, hb2⟩ := readEntriesB_raw .outPos .outP
          (readEntries .inPos .inP f0 rest).2 ma f0 (by omega) (by omega)
        have hsb := readEntries_suffix .outPos .outP f0 (readEntries .inPos .inP f0 rest).2
        have hlb := hsb.length_le
        obtain ⟨mr, hr, hr1, hr2⟩ := readPatternsB_spec k
          (readEntries .outPos .outP f0 (readEntries .inPos .inP f0 rest).2).2 mb f0
          (by omega) (by omega) (by omega)
        have hlr := (readPatterns_suffix f0
          (readEntries .outPos .outP f0 (readEntries .inPos .inP f0 rest).2).2).length_le
        refine ⟨mr, ?_, ?_, by omega⟩
        · simp only [readPatternsF, ite_true, Budget.raw_bind, ha, drop_of_suffix hsa, hb,
            drop_of_suffix hsb, hr, readPatterns, Budget.raw_pure, List.length_cons,
            Option.some.injEq, Prod.mk.injEq, and_true, true_and]
          omega
        · simp only [readPatterns, ite_true, List.length_cons]
          omega
      · refine ⟨m0, ?_, by simp [readPatterns, ht], by omega⟩
        simp [readPatternsF, readPatterns, ht]

theorem readPatternsB_raw (l : List Tok) (m f : ℕ) (h1 : 3 * l.length < m) (h3 : l.length ≤ f) :
    ∃ m', (readPatternsB l).raw m =
        some (((readPatterns f l).1, l.length - (readPatterns f l).2.length), m') ∧
      m ≤ m' + 3 * (l.length - (readPatterns f l).2.length) + 1 ∧ m' ≤ m :=
  readPatternsB_spec m l m f h1 le_rfl h3

/-- The budgeted reader of access schemas computes as `readAcc`. -/
theorem readAccB_spec : ∀ (k : ℕ) (l : List Tok) (m f : ℕ),
    3 * l.length < m → m ≤ k → l.length ≤ f →
    ∃ m', (Budget.fixAux readAccF k l).raw m =
        some (((readAcc f l).1, l.length - (readAcc f l).2.length), m') ∧
      m ≤ m' + 3 * (l.length - (readAcc f l).2.length) + 1 ∧ m' ≤ m
  | 0, l, m, f, h1, h2, _ => by omega
  | k + 1, l, m, f, h1, h2, h3 => by
    obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    cases l with
    | nil =>
      refine ⟨m0, ?_, by simp, by omega⟩
      cases f <;> simp [readAccF, readAcc]
    | cons t rest =>
      obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by simp at h3; omega⟩
      simp only [List.length_cons] at h1 h3
      by_cases ht : t = .accEntry
      · subst ht
        have hk := readBits_len .acc rest
        obtain ⟨mp, hp, hp1, hp2⟩ := readPatternsB_raw (readBits .acc rest).2 m0 f0
          (by omega) (by omega)
        have hsp := readPatterns_suffix f0 (readBits .acc rest).2
        have hlp := hsp.length_le
        obtain ⟨mr, hr, hr1, hr2⟩ := readAccB_spec k (readPatterns f0 (readBits .acc rest).2).2
          mp f0 (by omega) (by omega) (by omega)
        have hlr := (readAcc_suffix f0 (readPatterns f0 (readBits .acc rest).2).2).length_le
        refine ⟨mr, ?_, ?_, by omega⟩
        · simp only [readAccF, ite_true, Budget.raw_bind, ← hk.1, hp, drop_of_suffix hsp, hr,
            readAcc, Budget.raw_pure, List.length_cons, Option.some.injEq, Prod.mk.injEq,
            and_true, true_and]
          omega
        · simp only [readAcc, ite_true, List.length_cons]
          omega
      · refine ⟨m0, ?_, by simp [readAcc, ht], by omega⟩
        simp [readAccF, readAcc, ht]

theorem parseExpr_suffix : ∀ (f : ℕ) (l : List Tok) (e : Expr) (r : List Tok),
    parseExpr f l = some (e, r) → r <:+ l
  | 0, _, _, _, h => by simp [parseExpr] at h
  | _ + 1, [], _, _, h => by simp [parseExpr] at h
  | f + 1, t :: rest, e, r, h => by
    have ih := parseExpr_suffix f
    have hc := List.suffix_cons t rest
    cases t with
    | nDb =>
      simp only [parseExpr, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, (readUnits_len rest).1]
      exact (List.drop_suffix _ _).trans hc
    | nExt =>
      simp only [parseExpr, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, (readUnits_len rest).1]
      exact (List.drop_suffix _ _).trans hc
    | nConst =>
      simp only [parseExpr, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact (readEntries_suffix _ _ _ _).trans hc
    | nUnion =>
      simp only [parseExpr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, q, hq, he⟩ := h
      cases he
      exact ((ih _ _ _ hq).trans (ih _ _ _ hp)).trans hc
    | nDiff =>
      simp only [parseExpr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, q, hq, he⟩ := h
      cases he
      exact ((ih _ _ _ hq).trans (ih _ _ _ hp)).trans hc
    | nProd =>
      simp only [parseExpr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, q, hq, he⟩ := h
      cases he
      exact ((ih _ _ _ hq).trans (ih _ _ _ hp)).trans hc
    | nSelect =>
      simp only [parseExpr, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, he⟩ := h
      cases he
      exact (((ih _ _ _ hp).trans (readBits_suffix _ _)).trans (readBits_suffix _ _)).trans hc
    | nProj =>
      simp only [parseExpr, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, he⟩ := h
      cases he
      exact ((ih _ _ _ hp).trans (readEntries_suffix _ _ _ _)).trans hc
    | _ => simp [parseExpr] at h

/-- The budgeted reader of expressions computes as `parseExpr`. -/
theorem parseExprB_spec : ∀ (k : ℕ) (l : List Tok) (m f : ℕ),
    3 * l.length < m → m ≤ k → l.length ≤ f →
    (∀ e r, parseExpr f l = some (e, r) →
      ∃ m', (Budget.fixAux parseExprF k l).raw m = some ((e, l.length - r.length), m') ∧
        m ≤ m' + 3 * (l.length - r.length) ∧ m' ≤ m) ∧
    (parseExpr f l = none → (Budget.fixAux parseExprF k l).raw m = none)
  | 0, l, m, f, h1, h2, _ => by omega
  | k + 1, l, m, f, h1, h2, h3 => by
    obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    have ih := parseExprB_spec k
    cases l with
    | nil =>
      cases f <;> simp [parseExprF, parseExpr]
    | cons t rest =>
      obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by simp at h3; omega⟩
      simp only [List.length_cons] at h1 h3 ⊢
      cases t with
      | nDb =>
        have hu := readUnits_len rest
        refine ⟨fun e r h => ?_, fun h => by simp [parseExpr] at h⟩
        simp only [parseExpr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨m0, ?_, by omega, by omega⟩
        simp only [parseExprF, Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, and_true,
          true_and]
        omega
      | nExt =>
        have hu := readUnits_len rest
        refine ⟨fun e r h => ?_, fun h => by simp [parseExpr] at h⟩
        simp only [parseExpr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨m0, ?_, by omega, by omega⟩
        simp only [parseExprF, Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, and_true,
          true_and]
        omega
      | nConst =>
        refine ⟨fun e r h => ?_, fun h => by simp [parseExpr] at h⟩
        simp only [parseExpr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ma, ha, ha1, ha2⟩ := readEntriesB_raw .cval .cv rest m0 f0 (by omega) (by omega)
        have hla := (readEntries_suffix .cval .cv f0 rest).length_le
        refine ⟨ma, ?_, by omega, by omega⟩
        simp only [parseExprF, Budget.raw_bind, ha, Budget.raw_pure, Option.some.injEq,
          Prod.mk.injEq, and_true, true_and]
        omega
      | nUnion =>
        constructor
        · intro e r h
          simp only [parseExpr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨⟨e1, r1⟩, hp, ⟨e2, r2⟩, hq, he⟩ := h
          cases he
          have hs1 := parseExpr_suffix f0 rest e1 r1 hp
          have hs2 := parseExpr_suffix f0 r1 e2 r2 hq
          have hl1 := hs1.length_le
          have hl2 := hs2.length_le
          obtain ⟨m1, h1', h11, h12⟩ := (ih rest m0 f0 (by omega) (by omega) (by omega)).1 e1 r1 hp
          obtain ⟨m2, h2', h21, h22⟩ := (ih r1 m1 f0 (by omega) (by omega) (by omega)).1 e2 r2 hq
          dsimp only
          refine ⟨m2, ?_, by omega, by omega⟩
          simp only [parseExprF, Budget.raw_bind, h1', drop_of_suffix hs1, h2', Budget.raw_pure,
            Option.some.injEq, Prod.mk.injEq, and_true, true_and]
          omega
        · intro h
          simp only [parseExprF, Budget.raw_bind]
          cases hp : parseExpr f0 rest with
          | none =>
            rw [(ih rest m0 f0 (by omega) (by omega) (by omega)).2 hp]
          | some p =>
            obtain ⟨e1, r1⟩ := p
            have hs1 := parseExpr_suffix f0 rest e1 r1 hp
            have hl1 := hs1.length_le
            obtain ⟨m1, h1', h11, h12⟩ :=
              (ih rest m0 f0 (by omega) (by omega) (by omega)).1 e1 r1 hp
            have hq : parseExpr f0 r1 = none := by
              simp only [parseExpr, hp, Option.bind_some, Option.map_eq_none_iff] at h
              exact h
            rw [h1']
            simp only [drop_of_suffix hs1]
            rw [(ih r1 m1 f0 (by omega) (by omega) (by omega)).2 hq]
      | nDiff =>
        constructor
        · intro e r h
          simp only [parseExpr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨⟨e1, r1⟩, hp, ⟨e2, r2⟩, hq, he⟩ := h
          cases he
          have hs1 := parseExpr_suffix f0 rest e1 r1 hp
          have hs2 := parseExpr_suffix f0 r1 e2 r2 hq
          have hl1 := hs1.length_le
          have hl2 := hs2.length_le
          obtain ⟨m1, h1', h11, h12⟩ := (ih rest m0 f0 (by omega) (by omega) (by omega)).1 e1 r1 hp
          obtain ⟨m2, h2', h21, h22⟩ := (ih r1 m1 f0 (by omega) (by omega) (by omega)).1 e2 r2 hq
          dsimp only
          refine ⟨m2, ?_, by omega, by omega⟩
          simp only [parseExprF, Budget.raw_bind, h1', drop_of_suffix hs1, h2', Budget.raw_pure,
            Option.some.injEq, Prod.mk.injEq, and_true, true_and]
          omega
        · intro h
          simp only [parseExprF, Budget.raw_bind]
          cases hp : parseExpr f0 rest with
          | none =>
            rw [(ih rest m0 f0 (by omega) (by omega) (by omega)).2 hp]
          | some p =>
            obtain ⟨e1, r1⟩ := p
            have hs1 := parseExpr_suffix f0 rest e1 r1 hp
            have hl1 := hs1.length_le
            obtain ⟨m1, h1', h11, h12⟩ :=
              (ih rest m0 f0 (by omega) (by omega) (by omega)).1 e1 r1 hp
            have hq : parseExpr f0 r1 = none := by
              simp only [parseExpr, hp, Option.bind_some, Option.map_eq_none_iff] at h
              exact h
            rw [h1']
            simp only [drop_of_suffix hs1]
            rw [(ih r1 m1 f0 (by omega) (by omega) (by omega)).2 hq]
      | nProd =>
        constructor
        · intro e r h
          simp only [parseExpr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨⟨e1, r1⟩, hp, ⟨e2, r2⟩, hq, he⟩ := h
          cases he
          have hs1 := parseExpr_suffix f0 rest e1 r1 hp
          have hs2 := parseExpr_suffix f0 r1 e2 r2 hq
          have hl1 := hs1.length_le
          have hl2 := hs2.length_le
          obtain ⟨m1, h1', h11, h12⟩ := (ih rest m0 f0 (by omega) (by omega) (by omega)).1 e1 r1 hp
          obtain ⟨m2, h2', h21, h22⟩ := (ih r1 m1 f0 (by omega) (by omega) (by omega)).1 e2 r2 hq
          dsimp only
          refine ⟨m2, ?_, by omega, by omega⟩
          simp only [parseExprF, Budget.raw_bind, h1', drop_of_suffix hs1, h2', Budget.raw_pure,
            Option.some.injEq, Prod.mk.injEq, and_true, true_and]
          omega
        · intro h
          simp only [parseExprF, Budget.raw_bind]
          cases hp : parseExpr f0 rest with
          | none =>
            rw [(ih rest m0 f0 (by omega) (by omega) (by omega)).2 hp]
          | some p =>
            obtain ⟨e1, r1⟩ := p
            have hs1 := parseExpr_suffix f0 rest e1 r1 hp
            have hl1 := hs1.length_le
            obtain ⟨m1, h1', h11, h12⟩ :=
              (ih rest m0 f0 (by omega) (by omega) (by omega)).1 e1 r1 hp
            have hq : parseExpr f0 r1 = none := by
              simp only [parseExpr, hp, Option.bind_some, Option.map_eq_none_iff] at h
              exact h
            rw [h1']
            simp only [drop_of_suffix hs1]
            rw [(ih r1 m1 f0 (by omega) (by omega) (by omega)).2 hq]
      | nSelect =>
        have hi := readBits_len .selA rest
        have hj := readBits_len .selB (readBits .selA rest).2
        constructor
        · intro e r h
          simp only [parseExpr, Option.map_eq_some_iff] at h
          obtain ⟨⟨e1, r1⟩, hp, he⟩ := h
          cases he
          have hs1 := parseExpr_suffix f0 _ e1 r1 hp
          have hl1 := hs1.length_le
          obtain ⟨m1, h1', h11, h12⟩ := (ih _ m0 f0 (by omega) (by omega) (by omega)).1 e1 r1 hp
          dsimp only
          refine ⟨m1, ?_, by omega, by omega⟩
          simp only [parseExprF, Budget.raw_bind, ← hi.1, ← hj.1, h1', Budget.raw_pure,
            Option.some.injEq, Prod.mk.injEq, and_true, true_and]
          omega
        · intro h
          simp only [parseExpr, Option.map_eq_none_iff] at h
          simp only [parseExprF, Budget.raw_bind, ← hi.1, ← hj.1]
          rw [(ih _ m0 f0 (by omega) (by omega) (by omega)).2 h]
      | nProj =>
        obtain ⟨ma, ha, ha1, ha2⟩ := readEntriesB_raw .pval .pv rest m0 f0 (by omega) (by omega)
        have hsa := readEntries_suffix .pval .pv f0 rest
        have hla := hsa.length_le
        constructor
        · intro e r h
          simp only [parseExpr, Option.map_eq_some_iff] at h
          obtain ⟨⟨e1, r1⟩, hp, he⟩ := h
          cases he
          have hs1 := parseExpr_suffix f0 _ e1 r1 hp
          have hl1 := hs1.length_le
          obtain ⟨m1, h1', h11, h12⟩ := (ih _ ma f0 (by omega) (by omega) (by omega)).1 e1 r1 hp
          dsimp only
          refine ⟨m1, ?_, by omega, by omega⟩
          simp only [parseExprF, Budget.raw_bind, ha, drop_of_suffix hsa, h1', Budget.raw_pure,
            Option.some.injEq, Prod.mk.injEq, and_true, true_and]
          omega
        · intro h
          simp only [parseExpr, Option.map_eq_none_iff] at h
          simp only [parseExprF, Budget.raw_bind, ha, drop_of_suffix hsa]
          rw [(ih _ ma f0 (by omega) (by omega) (by omega)).2 h]
      | _ => simp [parseExprF, parseExpr]

theorem entriesB_eq (mk : Tok) (c : BitCtx) (l : List Tok) (f : ℕ) (hf : l.length ≤ f) :
    entriesB mk c l =
      ((readEntries mk c f l).1, l.length - (readEntries mk c f l).2.length) := by
  obtain ⟨m', h, -, -⟩ := readEntriesB_raw mk c l (l.length + 1) f (by omega) hf
  simp [entriesB, Budget.run, h]

theorem accB_eq (l : List Tok) (f : ℕ) (hf : l.length ≤ f) :
    accB l = ((readAcc f l).1, l.length - (readAcc f l).2.length) := by
  obtain ⟨m', h, -, -⟩ := readAccB_spec (3 * l.length + 1) l (3 * l.length + 1) f (by omega)
    le_rfl hf
  unfold accB Budget.run readAccB
  rw [Budget.raw_fix, h]
  rfl

theorem exprB_eq (l : List Tok) (f : ℕ) (hf : l.length ≤ f) :
    exprB l = (parseExpr f l).map fun p => (p.1, l.length - p.2.length) := by
  have hs := parseExprB_spec (3 * l.length + 1) l (3 * l.length + 1) f (by omega) le_rfl hf
  cases h : parseExpr f l with
  | none =>
    unfold exprB Budget.run parseExprB
    rw [Budget.raw_fix, hs.2 h]
    rfl
  | some p =>
    obtain ⟨e, r⟩ := p
    obtain ⟨m', h', -, -⟩ := hs.1 e r h
    unfold exprB Budget.run parseExprB
    rw [Budget.raw_fix, h']
    rfl

/-- The reader of the decoder computes as `parseInstance`. -/
theorem parseInstanceB_eq (w : List Tok) : parseInstanceB w = parseInstance w := by
  have hsa := readEntries_suffix .dbEntry .db w.length w
  have hsb := readAcc_suffix w.length (readEntries .dbEntry .db w.length w).2
  have hla := hsa.length_le
  have hlb := hsb.length_le
  unfold parseInstanceB parseInstance
  rw [entriesB_eq _ _ w w.length le_rfl]
  simp only [drop_of_suffix hsa]
  rw [accB_eq _ w.length (by omega)]
  simp only [drop_of_suffix hsb]
  rw [exprB_eq _ w.length (by omega)]
  cases h : parseExpr w.length (readAcc w.length (readEntries .dbEntry .db w.length w).2).2 with
  | none => rfl
  | some p =>
    obtain ⟨e, r⟩ := p
    have hr := parseExpr_suffix _ _ e r h
    simp only [Option.map_some, drop_of_suffix hr]
    cases r <;> simp

end BudgetReaders

/-! ## Decoding -/

/-- A fixed no-instance: the expression `R₀` over the empty database schema. -/
def noInst : Instance := ⟨[], [], .db 0⟩

/-- `noInst` is a no-instance. -/
theorem not_isYes_noInst : ¬ Problem.IsYes noInst := by
  rintro ⟨⟨-, h⟩, -⟩
  simp [noInst, Problem.arity] at h

theorem find?_unique {α : Type} (p : α → Bool) (l : List α) (c : α) (hc : c ∈ l)
    (hp : ∀ a, p a = true ↔ a = c) : l.find? p = some c := by
  cases h : l.find? p with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd ((hp c).mpr rfl) (h c hc)
  | some s => rw [(hp s).mp (List.find?_some h)]

section Decoder

variable (S : FinPresentation L)

/-- The order of a presented structure, as a computation. -/
def presLt (a b : Fin S.card) : Bool := S.relBool ltSym ![a, b]

/-- The letters of a presented structure, as a computation. -/
def presLab (t : Tok) (a : Fin S.card) : Bool := S.relBool (labSym t) ![a]

/-- The number of elements before `a`. -/
def rank (a : Fin S.card) : ℕ := (Finset.univ.filter fun b => presLt S b a = true).card

/-- `lt` is a strict linear order, the elements being numbered by their ranks. -/
def orderOK : Bool :=
  decide (∀ a b : Fin S.card, (presLt S a b = true ↔ rank S a < rank S b) ∧
    (rank S a = rank S b → a = b))

/-- Every element carries exactly one letter. -/
def labelsOK : Bool :=
  decide (∀ a : Fin S.card, (∃ t, presLab S t a = true) ∧
    ∀ t t', presLab S t a = true → presLab S t' a = true → t = t')

/-- The letter of `a`, as a computation. -/
def labelB (a : Fin S.card) : Tok := (allToks.find? fun t => presLab S t a).getD .unit

/-- The word of a presented structure: the letter of the element of rank `k`, for each `k`. -/
def word : List Tok :=
  List.ofFn fun k : Fin S.card =>
    match (List.finRange S.card).find? (fun a => rank S a == k) with
    | some a => labelB S a
    | none => .unit

/-- The decoder: the instance the presented structure reads as, or `noInst` if it reads as
none. -/
def decodeInst : Instance :=
  if orderOK S && labelsOK S then (parseInstanceB (word S)).getD noInst else noInst

theorem pres_lt (a b : Fin S.card) : Lt a b ↔ presLt S a b = true := Iff.rfl

theorem pres_lab (t : Tok) (a : Fin S.card) : Lab t a ↔ presLab S t a = true := Iff.rfl

theorem labelOf_pres (a : Fin S.card) : labelOf a = labelB S a := by
  classical
  unfold labelOf labelB
  have : (fun t => decide (Lab t a)) = fun t => presLab S t a :=
    funext fun t => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact pres_lab S t a)
  rw [this]

/-- Along an order isomorphism, the rank of an element is its image. -/
theorem rank_eq {n : ℕ} (f : Fin S.card ≃ Fin n) (hf : ∀ a b, Lt a b ↔ f a < f b)
    (a : Fin S.card) : rank S a = f a := by
  classical
  unfold rank
  rw [← card_lt_eq f hf a]
  congr 1
  apply Finset.filter_congr
  intro b _
  exact Iff.rfl

theorem word_eq {n : ℕ} (f : Fin S.card ≃ Fin n) (hf : ∀ a b, Lt a b ↔ f a < f b) :
    (List.ofFn fun k => labelOf (f.symm k)) = word S := by
  have hn : n = S.card := by
    have := Fintype.card_congr f
    simp only [Fintype.card_fin] at this
    exact this.symm
  subst hn
  unfold word
  congr 1
  funext k
  have hfind : (List.finRange S.card).find? (fun a => rank S a == k) = some (f.symm k) := by
    apply find?_unique _ _ _ (List.mem_finRange _)
    intro a
    rw [beq_iff_eq, rank_eq S f hf a]
    constructor
    · intro h; rw [← Fin.ext h]; simp
    · rintro rfl; simp
  rw [hfind, labelOf_pres]

theorem orderOK_of_iso {n : ℕ} (f : Fin S.card ≃ Fin n) (hf : ∀ a b, Lt a b ↔ f a < f b) :
    orderOK S = true := by
  unfold orderOK
  rw [decide_eq_true_iff]
  intro a b
  rw [rank_eq S f hf a, rank_eq S f hf b, ← pres_lt, hf]
  refine ⟨Fin.lt_def, fun h => f.injective (Fin.ext h)⟩

theorem iso_of_orderOK (h : orderOK S = true) :
    ∃ f : Fin S.card ≃ Fin S.card, ∀ a b, Lt a b ↔ f a < f b := by
  unfold orderOK at h
  rw [decide_eq_true_iff] at h
  have hlt : ∀ a, rank S a < S.card := by
    intro a
    have hsub : (Finset.univ.filter fun b => presLt S b a = true) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      refine ⟨a, Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro haa
      exact lt_irrefl _ (((h a a).1).mp haa)
    have := Finset.card_lt_card hsub
    simpa [rank] using this
  let g : Fin S.card → Fin S.card := fun a => ⟨rank S a, hlt a⟩
  have hg : Function.Injective g := fun a b hab => (h a b).2 (Fin.ext_iff.mp hab)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun a b => ?_⟩
  rw [pres_lt, (h a b).1]
  rfl

theorem labelsOK_iff : labelsOK S = true ↔
    (∀ a : Fin S.card, ∃ t, Lab t a) ∧ (∀ (a : Fin S.card) t t', Lab t a → Lab t' a → t = t') := by
  unfold labelsOK
  rw [decide_eq_true_iff, forall_and]
  rfl

theorem reads_pres_iff (hO : orderOK S = true) (hL : labelsOK S = true) (y : Instance) :
    Reads (Fin S.card) y ↔ parseInstance (word S) = some y := by
  constructor
  · rintro ⟨-, -, n, f, hf, hp⟩
    rwa [word_eq S f hf] at hp
  · intro hp
    obtain ⟨f, hf⟩ := iso_of_orderOK S hO
    obtain ⟨h1, h2⟩ := (labelsOK_iff S).mp hL
    exact ⟨h1, h2, S.card, f, hf, by rwa [word_eq S f hf]⟩

theorem not_reads_pres (h : ¬(orderOK S = true ∧ labelsOK S = true)) (y : Instance) :
    ¬ Reads (Fin S.card) y := by
  rintro ⟨h1, h2, n, f, hf, -⟩
  exact h ⟨orderOK_of_iso S f hf, (labelsOK_iff S).mpr ⟨h1, h2⟩⟩

theorem decodeInst_eq : decodeInst S =
    if orderOK S && labelsOK S then (parseInstance (word S)).getD noInst else noInst := by
  unfold decodeInst
  rw [parseInstanceB_eq]

theorem decodeInst_sound : Problem.IsYes (decodeInst S) ↔ problem (Fin S.card) := by
  show _ ↔ ∃ x, Reads (Fin S.card) x ∧ Problem.IsYes x
  by_cases hc : orderOK S = true ∧ labelsOK S = true
  · have hd : decodeInst S = (parseInstance (word S)).getD noInst := by
      simp [decodeInst_eq, hc.1, hc.2]
    rw [hd]
    cases hp : parseInstance (word S) with
    | none =>
      simp only [Option.getD_none]
      refine ⟨fun h => absurd h not_isYes_noInst, ?_⟩
      rintro ⟨x, hr, -⟩
      rw [reads_pres_iff S hc.1 hc.2, hp] at hr
      exact absurd hr (by simp)
    | some y =>
      simp only [Option.getD_some]
      refine ⟨fun h => ⟨y, (reads_pres_iff S hc.1 hc.2 y).mpr hp, h⟩, ?_⟩
      rintro ⟨x, hr, hx⟩
      rw [reads_pres_iff S hc.1 hc.2, hp] at hr
      rwa [Option.some.inj hr]
  · have hd : decodeInst S = noInst := by
      have hb : (orderOK S && labelsOK S) = false := by
        cases h1 : orderOK S <;> cases h2 : labelsOK S <;> simp_all
      simp [decodeInst_eq, hb]
    rw [hd]
    refine ⟨fun h => absurd h not_isYes_noInst, ?_⟩
    rintro ⟨x, hr, -⟩
    exact (not_reads_pres S hc x hr).elim

end Decoder

/-- The decoding of structures into instances. Every structure is decoded: structures that do
not read as an instance are no-instances of `problem`, and are decoded to `noInst`. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec S := some (decodeInst S)
  sound S i hi := by
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact decodeInst_sound S
  total _ _ _ := rfl

end Spec


/-- Proposition 18, item 3 (safety): deciding whether an RA expression is safe is co-RE-hard. -/
def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)
