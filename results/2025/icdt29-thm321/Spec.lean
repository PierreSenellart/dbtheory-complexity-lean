import Problem
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.PSpace
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Interpretation

/-!
# DOLLA FC-Datalog model checking (combined complexity) on finite structures

An instance (`Problem.Instance`: alphabet size, program, word) is written as a string of
tokens, and the string is presented as a finite structure: the universe is the set of
positions, `lt` is the strict order of positions, and each position carries a *role*
(which component of the instance it belongs to) and a *kind* (item marker, binary digit,
or unary unit).

The string is a sequence of *items*. An item is a marker token followed by the body of a
number:

* for the binary roles (alphabet size, variables, letters), the number `v` is written as
  the binary digits of `v + 1` without its leading `1`, least significant digit first;
* for the unary roles (relation symbols, arities), the number `v` is written as `v` unit
  tokens. The encoder first caps such a number at the size of the instance.

The items are, in order: the alphabet size, the universe variable, the output relation
symbol `Ans`, the arities, the rules, and the letters of the word. A rule is its head
symbol, its head variables, and its atoms; an atom is either a pattern equation (its
left-hand variable followed by the terms of its pattern) or a relation atom (its symbol
followed by its argument variables).

`Spec.parse` reads a token string back into an instance; `Spec.problem` holds of a
structure that spells a token string whose parse is a yes-instance. `Spec.wfSentence`
states that the structure is a token string (a strict linear order whose elements carry
exactly one role and one kind) that follows the grammar of encoded instances, which is a
condition on consecutive tokens. `Spec.encoding` encodes an instance by its token string,
`Spec.decoding` sorts the elements of a well-formed structure by `lt` and parses the token
string they spell.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## Tokens -/

/-- The role of a token: the component of the instance its item stands for. -/
inductive Role where
  /-- the alphabet size `sigma` (binary) -/
  | sigma
  /-- the universe variable `u` (binary) -/
  | univ
  /-- the output relation symbol `Ans` (unary) -/
  | ans
  /-- one entry of the arity list (unary) -/
  | arity
  /-- the head relation symbol of a rule (unary) -/
  | head
  /-- a head variable of a rule (binary) -/
  | hvar
  /-- the left-hand variable of a pattern equation (binary) -/
  | eqv
  /-- a variable of a pattern (binary) -/
  | tvar
  /-- a letter of a pattern (binary) -/
  | tlit
  /-- the relation symbol of a relation atom (unary) -/
  | rel
  /-- an argument variable of a relation atom (binary) -/
  | rvar
  /-- a letter of the input word (binary) -/
  | letter
  deriving DecidableEq, Repr

instance : Fintype Role where
  elems := {.sigma, .univ, .ans, .arity, .head, .hvar, .eqv, .tvar, .tlit, .rel, .rvar, .letter}
  complete := by intro x; cases x <;> decide

/-- The kind of a token: the marker opening an item, a binary digit, or a unary unit. -/
inductive Kind where
  /-- the marker opening an item -/
  | mark
  /-- the binary digit `0` -/
  | b0
  /-- the binary digit `1` -/
  | b1
  /-- a unary unit -/
  | unit
  deriving DecidableEq, Repr

instance : Fintype Kind where
  elems := {.mark, .b0, .b1, .unit}
  complete := by intro x; cases x <;> decide

/-- A token: a role and a kind. -/
abbrev Tok := Role × Kind

/-- The roles whose number is written in unary: relation symbols and arities. -/
def Role.unary : Role → Bool
  | .ans | .arity | .head | .rel => true
  | _ => false

/-- The kinds allowed for a role: markers always, units for unary roles, binary digits for
binary roles. -/
def kindOK : Tok → Bool
  | (_, .mark) => true
  | (r, .unit) => r.unary
  | (r, .b0) => !r.unary
  | (r, .b1) => !r.unary

/-- The grammar of item sequences: `trans r n` says that an item of role `r` may be
followed by an item of role `n` (`none`: the end of the string). The only item that may
start the string is the alphabet size. -/
def trans : Role → Option Role → Bool
  | .sigma, some .univ => true
  | .univ, some .ans => true
  | .ans, n | .arity, n =>
      n = none || n = some .arity || n = some .head || n = some .letter
  | .head, n | .hvar, n =>
      n = none || n = some .hvar || n = some .eqv || n = some .rel || n = some .head ||
        n = some .letter
  | .eqv, n | .tvar, n | .tlit, n =>
      n = none || n = some .tvar || n = some .tlit || n = some .eqv || n = some .rel ||
        n = some .head || n = some .letter
  | .rel, n | .rvar, n =>
      n = none || n = some .rvar || n = some .eqv || n = some .rel || n = some .head ||
        n = some .letter
  | .letter, n => n = none || n = some .letter
  | _, _ => false

/-- Token `x` may be followed by `y` (`none`: the end of the string): a marker starts a
new item, which must be allowed by the grammar `trans`; any other token continues the
current item, so it has the same role. -/
def allowed (x : Tok) : Option Tok → Bool
  | none => trans x.1 none
  | some y => if y.2 = .mark then trans x.1 (some y.1) else y.1 == x.1

/-! ## Numbers -/

/-- The binary digits of `m ≥ 1` without its leading `1`, least significant first: the bits
of `m` at the positions `0, …, ⌊log₂ m⌋ - 1`. -/
def digits (m : ℕ) : List Bool :=
  (List.range (Nat.log 2 m)).map m.testBit

theorem digits_length (m : ℕ) : (digits m).length = Nat.log 2 m := by
  simp [digits]

theorem digits_one : digits 1 = [] := by simp [digits]

theorem digits_add_two (m : ℕ) :
    digits (m + 2) = ((m + 2) % 2 == 1) :: digits ((m + 2) / 2) := by
  have hlog : Nat.log 2 (m + 2) = Nat.log 2 ((m + 2) / 2) + 1 := by
    rw [Nat.log_div_base]
    have : 1 ≤ Nat.log 2 (m + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  simp only [digits, hlog, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (m + 2) with h | h <;> simp [h]
  · refine List.map_congr_left fun k _ => ?_
    simp [Nat.testBit_succ]

/-- The digit value of a kind. -/
def Kind.bit : Kind → ℕ
  | .b1 => 1
  | _ => 0

/-- The number whose binary representation is `1` followed by the digits `ks` read from
the most significant (last) one. -/
def horner (ks : List Kind) : ℕ :=
  ks.foldr (fun k acc => 2 * acc + k.bit) 1

/-- The number written by the body `ks` of an item of role `r`: its length for a unary
role; `horner ks - 1` for a binary one. -/
def value (r : Role) (ks : List Kind) : ℕ :=
  if r.unary then ks.length else horner ks - 1

/-- The body of an item of role `r` writing the number `v`. -/
def bodyKinds (r : Role) (v : ℕ) : List Kind :=
  if r.unary then List.replicate v .unit
  else (digits (v + 1)).map fun b => if b then .b1 else .b0

/-- The tokens of an item: its marker followed by its body. -/
def itemToks (r : Role) (v : ℕ) : List Tok :=
  (r, .mark) :: (bodyKinds r v).map fun k => (r, k)

/-- The tokens of a sequence of items. -/
def flatToks (l : List (Role × ℕ)) : List Tok :=
  l.flatMap fun p => itemToks p.1 p.2

/-! ## Items of an instance -/

/-- The item of a term of a pattern. -/
def termItem : Problem.Term → Role × ℕ
  | .var y => (.tvar, y)
  | .lit a => (.tlit, a)

/-- The items of an atom. -/
def atomItems : Problem.Atom → List (Role × ℕ)
  | .eq x α => (.eqv, x) :: α.map termItem
  | .rel S ys => (.rel, S) :: ys.map fun y => (.rvar, y)

/-- The items of a rule. -/
def ruleItems (ρ : Problem.Rule) : List (Role × ℕ) :=
  (.head, ρ.head) :: (ρ.headArgs.map fun x => (.hvar, x)) ++ ρ.body.flatMap atomItems

/-- The items of an instance, uncapped. -/
def items (i : Problem.Instance) : List (Role × ℕ) :=
  (.sigma, i.sigma) :: (.univ, i.program.univ) :: (.ans, i.program.ans) ::
    ((i.program.arities.map fun n => (.arity, n)) ++ i.program.rules.flatMap ruleItems ++
      i.word.map fun a => (.letter, a))

/-! ## Capping relation symbols and arities -/

/-- Cap the relation symbol of an atom at `B`. -/
def capAtom (B : ℕ) : Problem.Atom → Problem.Atom
  | .eq x α => .eq x α
  | .rel S ys => .rel (min S B) ys

/-- Cap the relation symbols of a rule at `B`. -/
def capRule (B : ℕ) (ρ : Problem.Rule) : Problem.Rule :=
  ⟨min ρ.head B, ρ.headArgs, ρ.body.map (capAtom B)⟩

/-- Cap every relation symbol and every arity of an instance at `B`. -/
def capInst (B : ℕ) (i : Problem.Instance) : Problem.Instance :=
  ⟨i.sigma, ⟨i.program.univ, i.program.arities.map (min · B), min i.program.ans B,
    i.program.rules.map (capRule B)⟩, i.word⟩

/-- Cap the number of an item of a unary role at `B`. -/
def capItem (B : ℕ) (p : Role × ℕ) : Role × ℕ := (p.1, if p.1.unary then min p.2 B else p.2)

theorem items_capInst (B : ℕ) (i : Problem.Instance) : items (capInst B i) = (items i).map (capItem B) := by
  have ht : ∀ α : Problem.Pattern, α.map termItem = (α.map termItem).map (capItem B) := by
    intro α
    conv_lhs => rw [← List.map_id (α.map termItem)]
    refine List.map_congr_left fun p hp => ?_
    simp only [List.mem_map] at hp
    obtain ⟨t, -, rfl⟩ := hp
    cases t <;> rfl
  have ha : ∀ a : Problem.Atom, atomItems (capAtom B a) = (atomItems a).map (capItem B) := by
    intro a
    cases a with
    | eq x α => simp only [capAtom, atomItems, List.map_cons]; rw [← ht]; rfl
    | rel S ys => simp [capAtom, atomItems, capItem, Role.unary]
  have hr : ∀ ρ : Problem.Rule, ruleItems (capRule B ρ) = (ruleItems ρ).map (capItem B) := by
    intro ρ
    simp [ruleItems, capRule, List.flatMap_map, ha, List.map_flatMap, capItem, Role.unary]
  simp [items, capInst, List.flatMap_map, hr, List.map_flatMap, capItem, Role.unary,
    Function.comp_def]

/-- The tokens of an item, its number being capped at `B` if its role is unary: the marker
followed by `min B v` units (unary role), or by the binary digits of `v` as in
`bodyKinds` (binary role). -/
def itemToksCap (B : ℕ) (r : Role) (v : ℕ) : List Tok :=
  (r, .mark) :: (if r.unary then List.replicate (min B v) Kind.unit
    else (digits (v + 1)).map fun b => if b then Kind.b1 else Kind.b0).map fun k => (r, k)

/-- The tokens of a sequence of items, the numbers of unary roles being capped at `B`. -/
def flatToksCap (B : ℕ) (l : List (Role × ℕ)) : List Tok :=
  l.flatMap fun p => itemToksCap B p.1 p.2

/-- The token string of an instance: its items, the numbers of the unary roles (relation
symbols and arities) being capped at the size of the instance. -/
def serialize (i : Problem.Instance) : List Tok :=
  flatToksCap (Problem.size i) (items i)

theorem itemToksCap_eq (B : ℕ) (p : Role × ℕ) :
    itemToksCap B p.1 p.2 = itemToks (capItem B p).1 (capItem B p).2 := by
  obtain ⟨r, v⟩ := p
  simp only [itemToksCap, itemToks, capItem, bodyKinds]
  split <;> simp [*, min_comm]

theorem flatToksCap_eq (B : ℕ) (l : List (Role × ℕ)) :
    flatToksCap B l = flatToks (l.map (capItem B)) := by
  simp only [flatToksCap, flatToks, List.flatMap_map]
  exact List.flatMap_congr fun p _ => itemToksCap_eq B p

/-- The token string of an instance is that of the items of the instance whose relation
symbols and arities are capped at its size. -/
theorem serialize_eq (i : Problem.Instance) :
    serialize i = flatToks (items (capInst (Problem.size i) i)) := by
  rw [serialize, flatToksCap_eq, items_capInst]

/-! ## Parsing -/

/-- The components of an instance read so far by the parser, which reads a token string
from right to left: `terms`, `args`, `atoms` and `hargs` collect those of the pattern,
relation atom and rule being read. -/
structure Core where
  terms : List Problem.Term
  args : List ℕ
  atoms : List Problem.Atom
  hargs : List ℕ
  rules : List Problem.Rule
  arities : List ℕ
  letters : List ℕ
  ans : ℕ
  univ : ℕ
  sigma : ℕ

/-- Nothing read yet. -/
def Core.init : Core := ⟨[], [], [], [], [], [], [], 0, 0, 0⟩

/-- The state of the parser: `next` is the token to the right of the part read so far
(`none` at the right end of the string), `body` the body of the current item, `core` the
components read so far. -/
structure PState where
  next : Option Tok
  body : List Kind
  core : Core

/-- The initial state of the parser, at the right end of the string. -/
def PState.init : PState := ⟨none, [], Core.init⟩

/-- Record a complete item of role `r` and number `v`. -/
def itemUpd : Role → ℕ → Core → Core
  | .sigma, v, c => { c with sigma := v }
  | .univ, v, c => { c with univ := v }
  | .ans, v, c => { c with ans := v }
  | .arity, v, c => { c with arities := v :: c.arities }
  | .head, v, c => { c with rules := ⟨v, c.hargs, c.atoms⟩ :: c.rules, hargs := [], atoms := [] }
  | .hvar, v, c => { c with hargs := v :: c.hargs }
  | .eqv, v, c => { c with atoms := .eq v c.terms :: c.atoms, terms := [] }
  | .tvar, v, c => { c with terms := .var v :: c.terms }
  | .tlit, v, c => { c with terms := .lit v :: c.terms }
  | .rel, v, c => { c with atoms := .rel v c.args :: c.atoms, args := [] }
  | .rvar, v, c => { c with args := v :: c.args }
  | .letter, v, c => { c with letters := v :: c.letters }

/-- Read one token (to the left of the part already read): a body token is collected, a
marker completes its item. -/
def upd (x : Tok) (s : PState) : PState :=
  match x.2 with
  | .mark => ⟨some x, [], itemUpd x.1 (value x.1 s.body) s.core⟩
  | k => ⟨some x, k :: s.body, s.core⟩

/-- One step of the parser: fail unless the token has a kind allowed for its role and may
be followed by the token to its right. -/
def step (x : Tok) (s : PState) : Option PState :=
  if kindOK x && allowed x s.next then some (upd x s) else none

/-- Run the parser on a token string, from right to left, starting from state `s`. -/
def runFrom (t : List Tok) (s : PState) : Option PState :=
  t.foldr (fun x acc => acc.bind (step x)) (some s)

@[simp] theorem runFrom_nil (s : PState) : runFrom [] s = some s := rfl

@[simp] theorem runFrom_cons (x : Tok) (xs : List Tok) (s : PState) :
    runFrom (x :: xs) s = (runFrom xs s).bind (step x) := rfl

/-- The instance read by the parser. -/
def Core.toInst (c : Core) : Problem.Instance :=
  ⟨c.sigma, ⟨c.univ, c.arities, c.ans, c.rules⟩, c.letters⟩

/-- Parse a token string: every token has a kind allowed for its role and may be followed
by the next token, and the string starts with the marker of the alphabet size. -/
def parse (t : List Tok) : Option Problem.Instance :=
  match runFrom t PState.init with
  | some s => if s.next = some (.sigma, .mark) then some s.core.toInst else none
  | none => none

/-! ## The parser inverts the serializer -/

section RoundTrip

theorem horner_digits (m : ℕ) (hm : 1 ≤ m) :
    horner ((digits m).map fun b => if b then Kind.b1 else Kind.b0) = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, hm with
    | 1, _ => simp [digits_one, horner]
    | m + 2, _ =>
      have h := ih ((m + 2) / 2) (by omega) (by omega)
      rw [digits_add_two]
      simp only [horner, List.map_cons, List.foldr_cons] at h ⊢
      rw [h]
      rcases Nat.mod_two_eq_zero_or_one (m + 2) with h2 | h2 <;>
        simp [h2, Kind.bit] <;> omega

theorem value_bodyKinds (r : Role) (v : ℕ) : value r (bodyKinds r v) = v := by
  unfold value bodyKinds
  split
  · simp [*]
  · simp [*, horner_digits (v + 1) (by omega)]

theorem bodyKinds_ok (r : Role) (v : ℕ) :
    ∀ k ∈ bodyKinds r v, k ≠ .mark ∧ kindOK (r, k) = true := by
  intro k hk
  unfold bodyKinds at hk
  split at hk
  · obtain rfl := List.eq_of_mem_replicate hk
    simp [kindOK, *]
  · simp only [List.mem_map] at hk
    obtain ⟨b, -, rfl⟩ := hk
    cases b <;> simp [kindOK, *]

theorem runFrom_append (A B : List Tok) (s : PState) :
    runFrom (A ++ B) s = (runFrom B s).bind (runFrom A) := by
  induction A with
  | nil => rw [List.nil_append]; cases runFrom B s <;> rfl
  | cons x A ih => rw [List.cons_append, runFrom_cons, ih]; cases runFrom B s <;> simp

/-- The token to the right of the part read, after reading the body `ks` of an item of
role `r`. -/
def bodyNext (r : Role) : List Kind → Option Tok → Option Tok
  | [], n => n
  | k :: _, _ => some (r, k)

/-- `n` is the end of the string or a marker. -/
def MarkOrNone (n : Option Tok) : Prop := ∀ y, n = some y → y.2 = .mark

theorem allowed_of_mark {x : Tok} {n : Option Tok} (hn : MarkOrNone n) :
    allowed x n = trans x.1 (n.map Prod.fst) := by
  cases n with
  | none => rfl
  | some y => simp [allowed, hn y rfl]

theorem runFrom_body (r : Role) (s : PState) (hn : MarkOrNone s.next)
    (ht : trans r (s.next.map Prod.fst) = true) :
    ∀ ks : List Kind, (∀ k ∈ ks, k ≠ .mark ∧ kindOK (r, k) = true) →
      runFrom (ks.map fun k => (r, k)) s = some ⟨bodyNext r ks s.next, ks ++ s.body, s.core⟩
  | [], _ => by simp [runFrom_nil, bodyNext]
  | k :: ks, hks => by
    have ih := runFrom_body r s hn ht ks (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
    obtain ⟨hk1, hk2⟩ := hks k List.mem_cons_self
    simp only [List.map_cons, runFrom_cons, ih, Option.bind_some]
    have hal : allowed (r, k) (bodyNext r ks s.next) = true := by
      cases ks with
      | nil => simp only [bodyNext]; rw [allowed_of_mark hn]; exact ht
      | cons k' ks' =>
        have := (hks k' (by simp)).1
        simp [bodyNext, allowed, this]
    simp only [step, hk2, hal, Bool.and_self, ite_true]
    cases k <;> simp_all [upd, bodyNext]

theorem runFrom_item (r : Role) (v : ℕ) (s : PState) (hb : s.body = [])
    (hn : MarkOrNone s.next) (ht : trans r (s.next.map Prod.fst) = true) :
    runFrom (itemToks r v) s = some ⟨some (r, .mark), [], itemUpd r v s.core⟩ := by
  simp only [itemToks, runFrom_cons, runFrom_body r s hn ht _ (bodyKinds_ok r v), Option.bind_some]
  have hal : allowed (r, .mark) (bodyNext r (bodyKinds r v) s.next) = true := by
    cases h : bodyKinds r v with
    | nil => simp only [bodyNext]; rw [allowed_of_mark hn]; exact ht
    | cons k ks =>
      have := (bodyKinds_ok r v k (by simp [h])).1
      simp [bodyNext, allowed, this]
  simp [step, hal, kindOK, upd, hb, value_bodyKinds]

/-- The role of the first item of `l`, or `n` if `l` is empty. -/
def headRole : List (Role × ℕ) → Option Role → Option Role
  | [], n => n
  | p :: _, _ => some p.1

/-- The marker of the first item of `l`, or `n` if `l` is empty. -/
def headNext : List (Role × ℕ) → Option Tok → Option Tok
  | [], n => n
  | p :: _, _ => some (p.1, .mark)

/-- The grammar `trans` holds along the item sequence `l` followed by `n`. -/
def ItemsOK : List (Role × ℕ) → Option Role → Prop
  | [], _ => True
  | p :: l, n => trans p.1 (headRole l n) = true ∧ ItemsOK l n

/-- The components read from a sequence of items. -/
def coreFold (l : List (Role × ℕ)) (c : Core) : Core :=
  l.foldr (fun p c => itemUpd p.1 p.2 c) c

theorem runFrom_flatToks : ∀ (l : List (Role × ℕ)) (s : PState), s.body = [] →
    MarkOrNone s.next → ItemsOK l (s.next.map Prod.fst) →
    runFrom (flatToks l) s = some ⟨headNext l s.next, [], coreFold l s.core⟩
  | [], s, hb, _, _ => by
    obtain ⟨n, b, c⟩ := s
    simp_all [flatToks, runFrom_nil, headNext, coreFold]
  | p :: l, s, hb, hn, hok => by
    obtain ⟨hp, hl⟩ := hok
    have ih := runFrom_flatToks l s hb hn hl
    have e : flatToks (p :: l) = itemToks p.1 p.2 ++ flatToks l := by simp [flatToks]
    rw [e, runFrom_append, ih, Option.bind_some]
    have hmn : MarkOrNone (headNext l s.next) := by
      cases l with
      | nil => exact hn
      | cons q l => intro y hy; simp [headNext] at hy; subst hy; rfl
    have htr : trans p.1 ((headNext l s.next).map Prod.fst) = true := by
      cases l with
      | nil => exact hp
      | cons q l => simpa [headNext, headRole] using hp
    rw [runFrom_item p.1 p.2 _ rfl hmn htr]
    simp [headNext, coreFold]

theorem headRole_append (A B : List (Role × ℕ)) (n : Option Role) :
    headRole (A ++ B) n = headRole A (headRole B n) := by
  cases A <;> rfl

theorem itemsOK_append (A B : List (Role × ℕ)) (n : Option Role) :
    ItemsOK (A ++ B) n ↔ ItemsOK A (headRole B n) ∧ ItemsOK B n := by
  induction A with
  | nil => simp [ItemsOK]
  | cons p A ih => simp only [List.cons_append, ItemsOK, headRole_append, ih, and_assoc]

theorem coreFold_append (A B : List (Role × ℕ)) (c : Core) :
    coreFold (A ++ B) c = coreFold A (coreFold B c) := by
  simp [coreFold, List.foldr_append]

theorem coreFold_cons (p : Role × ℕ) (l : List (Role × ℕ)) (c : Core) :
    coreFold (p :: l) c = itemUpd p.1 p.2 (coreFold l c) := rfl

/-! ### The components read from the items of an instance -/

theorem fold_terms (α : Problem.Pattern) (c : Core) :
    coreFold (α.map termItem) c = { c with terms := α ++ c.terms } := by
  induction α with
  | nil => rfl
  | cons t α ih => cases t <;> simp [coreFold_cons, ih, termItem, itemUpd]

theorem fold_rvars (ys : List ℕ) (c : Core) :
    coreFold (ys.map fun y => (Role.rvar, y)) c = { c with args := ys ++ c.args } := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [coreFold_cons, ih, itemUpd]

theorem fold_hvars (xs : List ℕ) (c : Core) :
    coreFold (xs.map fun x => (Role.hvar, x)) c = { c with hargs := xs ++ c.hargs } := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [coreFold_cons, ih, itemUpd]

theorem fold_arities (ns : List ℕ) (c : Core) :
    coreFold (ns.map fun n => (Role.arity, n)) c = { c with arities := ns ++ c.arities } := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [coreFold_cons, ih, itemUpd]

theorem fold_letters (w : List ℕ) (c : Core) :
    coreFold (w.map fun a => (Role.letter, a)) c = { c with letters := w ++ c.letters } := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [coreFold_cons, ih, itemUpd]

theorem fold_atom (a : Problem.Atom) (c : Core) (h1 : c.terms = []) (h2 : c.args = []) :
    coreFold (atomItems a) c = { c with atoms := a :: c.atoms } := by
  obtain ⟨te, ar, at', ha, ru, ari, le, an, un, si⟩ := c
  simp only at h1 h2
  subst h1 h2
  cases a with
  | eq x α => simp [atomItems, coreFold_cons, fold_terms, itemUpd]
  | rel S ys => simp [atomItems, coreFold_cons, fold_rvars, itemUpd]

theorem fold_atoms (body : List Problem.Atom) (c : Core) (h1 : c.terms = []) (h2 : c.args = []) :
    coreFold (body.flatMap atomItems) c = { c with atoms := body ++ c.atoms } := by
  induction body with
  | nil => rfl
  | cons a body ih =>
    rw [List.flatMap_cons, coreFold_append, ih, fold_atom a { c with atoms := body ++ c.atoms } h1 h2]
    simp

theorem fold_rule (ρ : Problem.Rule) (c : Core) (h1 : c.terms = []) (h2 : c.args = [])
    (h3 : c.atoms = []) (h4 : c.hargs = []) :
    coreFold (ruleItems ρ) c = { c with rules := ρ :: c.rules } := by
  obtain ⟨te, ar, at', ha, ru, ari, le, an, un, si⟩ := c
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  simp [ruleItems, coreFold_cons, coreFold_append, fold_atoms, fold_hvars, itemUpd]

theorem fold_rules (rules : List Problem.Rule) (c : Core) (h1 : c.terms = []) (h2 : c.args = [])
    (h3 : c.atoms = []) (h4 : c.hargs = []) :
    coreFold (rules.flatMap ruleItems) c = { c with rules := rules ++ c.rules } := by
  induction rules with
  | nil => rfl
  | cons ρ rules ih =>
    rw [List.flatMap_cons, coreFold_append, ih,
      fold_rule ρ { c with rules := rules ++ c.rules } h1 h2 h3 h4]
    simp

theorem fold_items (j : Problem.Instance) : (coreFold (items j) Core.init).toInst = j := by
  simp [items, coreFold_cons, coreFold_append, fold_letters, fold_rules, fold_arities, itemUpd,
    Core.init, Core.toInst]

/-! ### The items of an instance follow the grammar -/

/-- What may follow an atom. -/
def AfterAtom (n : Option Role) : Prop :=
  n = none ∨ n = some .head ∨ n = some .letter ∨ n = some .eqv ∨ n = some .rel

/-- What may follow a rule. -/
def AfterRule (n : Option Role) : Prop :=
  n = none ∨ n = some .head ∨ n = some .letter

theorem ok_terms (α : Problem.Pattern) (n : Option Role) (h : trans .eqv n = true) :
    ItemsOK (α.map termItem) n ∧ trans .eqv (headRole (α.map termItem) n) = true := by
  induction α with
  | nil => exact ⟨trivial, h⟩
  | cons t α ih =>
    refine ⟨⟨?_, ih.1⟩ , ?_⟩
    · have := ih.2
      cases t <;> revert this <;> generalize headRole (α.map termItem) n = m <;>
        rcases m with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [termItem, trans]
    · cases t <;> simp [termItem, headRole, trans]

theorem ok_rvars (ys : List ℕ) (n : Option Role) (h : trans .rel n = true) :
    ItemsOK (ys.map fun y => (Role.rvar, y)) n ∧
      trans .rel (headRole (ys.map fun y => (Role.rvar, y)) n) = true := by
  induction ys with
  | nil => exact ⟨trivial, h⟩
  | cons y ys ih =>
    refine ⟨⟨?_, ih.1⟩, by simp [headRole, trans]⟩
    have := ih.2
    revert this
    generalize headRole (ys.map fun y => (Role.rvar, y)) n = m
    rcases m with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [trans]

theorem ok_hvars (xs : List ℕ) (n : Option Role) (h : trans .head n = true) :
    ItemsOK (xs.map fun x => (Role.hvar, x)) n ∧
      trans .head (headRole (xs.map fun x => (Role.hvar, x)) n) = true := by
  induction xs with
  | nil => exact ⟨trivial, h⟩
  | cons x xs ih =>
    refine ⟨⟨?_, ih.1⟩, by simp [headRole, trans]⟩
    have := ih.2
    revert this
    generalize headRole (xs.map fun x => (Role.hvar, x)) n = m
    rcases m with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [trans]

theorem ok_arities (ns : List ℕ) (n : Option Role) (h : trans .ans n = true) :
    ItemsOK (ns.map fun x => (Role.arity, x)) n ∧
      trans .ans (headRole (ns.map fun x => (Role.arity, x)) n) = true := by
  induction ns with
  | nil => exact ⟨trivial, h⟩
  | cons x ns ih =>
    refine ⟨⟨?_, ih.1⟩, by simp [headRole, trans]⟩
    have := ih.2
    revert this
    generalize headRole (ns.map fun x => (Role.arity, x)) n = m
    rcases m with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [trans]

theorem ok_letters (w : List ℕ) :
    ItemsOK (w.map fun x => (Role.letter, x)) none ∧
      (headRole (w.map fun x => (Role.letter, x)) none = none ∨
        headRole (w.map fun x => (Role.letter, x)) none = some .letter) := by
  induction w with
  | nil => exact ⟨trivial, Or.inl rfl⟩
  | cons x w ih =>
    refine ⟨⟨?_, ih.1⟩, Or.inr rfl⟩
    rcases ih.2 with h | h <;> simp [h, trans]

theorem ok_atom (a : Problem.Atom) (n : Option Role) (h : AfterAtom n) :
    ItemsOK (atomItems a) n ∧ AfterAtom (headRole (atomItems a) n) := by
  have he : trans .eqv n = true := by
    rcases h with h | h | h | h | h <;> simp [h, trans]
  have hr : trans .rel n = true := by
    rcases h with h | h | h | h | h <;> simp [h, trans]
  cases a with
  | eq x α =>
    exact ⟨⟨(ok_terms α n he).2, (ok_terms α n he).1⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | rel S ys =>
    exact ⟨⟨(ok_rvars ys n hr).2, (ok_rvars ys n hr).1⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem ok_atoms (body : List Problem.Atom) (n : Option Role) (h : AfterAtom n) :
    ItemsOK (body.flatMap atomItems) n ∧ AfterAtom (headRole (body.flatMap atomItems) n) := by
  induction body with
  | nil => exact ⟨trivial, h⟩
  | cons a body ih =>
    rw [List.flatMap_cons, itemsOK_append, headRole_append]
    exact ⟨⟨(ok_atom a _ ih.2).1, ih.1⟩, (ok_atom a _ ih.2).2⟩

theorem ok_rule (ρ : Problem.Rule) (n : Option Role) (h : AfterRule n) :
    ItemsOK (ruleItems ρ) n := by
  have ha : AfterAtom n := by rcases h with h | h | h <;> simp [AfterAtom, h]
  obtain ⟨h1, h2⟩ := ok_atoms ρ.body n ha
  have hh : trans .head (headRole (ρ.body.flatMap atomItems) n) = true := by
    rcases h2 with h | h | h | h | h <;> simp [h, trans]
  obtain ⟨h3, h4⟩ := ok_hvars ρ.headArgs _ hh
  have e : ruleItems ρ = (Role.head, ρ.head) ::
      ((ρ.headArgs.map fun x => (Role.hvar, x)) ++ ρ.body.flatMap atomItems) := rfl
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [headRole_append]; exact h4
  · rw [itemsOK_append]; exact ⟨h3, h1⟩

theorem ok_rules (rules : List Problem.Rule) (n : Option Role) (h : AfterRule n) :
    ItemsOK (rules.flatMap ruleItems) n ∧ AfterRule (headRole (rules.flatMap ruleItems) n) := by
  induction rules with
  | nil => exact ⟨trivial, h⟩
  | cons ρ rules ih =>
    rw [List.flatMap_cons, itemsOK_append, headRole_append]
    exact ⟨⟨ok_rule ρ _ ih.2, ih.1⟩, Or.inr (Or.inl rfl)⟩

theorem ok_items (j : Problem.Instance) : ItemsOK (items j) none := by
  obtain ⟨hl1, hl2⟩ := ok_letters j.word
  obtain ⟨hr1, hr2⟩ := ok_rules j.program.rules
    (headRole (j.word.map fun x => (Role.letter, x)) none)
    (by rcases hl2 with h | h <;> simp [AfterRule, h])
  have ha : trans .ans (headRole (j.program.rules.flatMap ruleItems) (headRole
      (j.word.map fun x => (Role.letter, x)) none)) = true := by
    rcases hr2 with h | h | h <;> simp [h, trans]
  obtain ⟨ha1, ha2⟩ := ok_arities j.program.arities _ ha
  simp only [items, ItemsOK, itemsOK_append, headRole_append]
  refine ⟨by simp [headRole, trans], by simp [headRole, trans], ha2, ⟨ha1, hr1⟩, hl1⟩

/-- **Round trip**: the parser reads back every instance from its items. -/
theorem parse_flatToks_items (j : Problem.Instance) : parse (flatToks (items j)) = some j := by
  have h := runFrom_flatToks (items j) PState.init rfl (by intro y hy; simp [PState.init] at hy)
    (ok_items j)
  simp only [parse, h]
  have hn : headNext (items j) PState.init.next = some (.sigma, .mark) := rfl
  simp only [hn, ite_true]
  exact congrArg some (fold_items j)

/-- The parser reads back from the token string of an instance the instance whose relation
symbols and arities are capped at its size. -/
theorem parse_serialize (i : Problem.Instance) :
    parse (serialize i) = some (capInst (Problem.size i) i) := by
  rw [serialize_eq]; exact parse_flatToks_items _

end RoundTrip

/-! ## Capping preserves the answer -/

section Cap

open Problem

/-- Every relation symbol occurring in the program is one of `0, …, arities.length - 1`. -/
def AllValid (P : Program) : Prop :=
  P.ans < P.arities.length ∧ ∀ ρ ∈ P.rules, ρ.head < P.arities.length ∧
    ∀ S args, Atom.rel S args ∈ ρ.body → S < P.arities.length

theorem lt_of_arity {P : Program} {S k : ℕ} (h : P.arity S = some k) :
    S < P.arities.length := by
  unfold Program.arity at h
  by_contra hS
  rw [List.getElem?_eq_none (by omega)] at h
  exact absurd h (by simp)

theorem allValid_of_wf {P : Program} (h : P.WellFormedBoolean) : AllValid P :=
  ⟨lt_of_arity h.1, fun ρ hρ => ⟨lt_of_arity (h.2 ρ hρ).1,
    fun S args ha => lt_of_arity ((h.2 ρ hρ).2.2.1 S args ha)⟩⟩

/-- Cap every relation symbol and arity of a program at `B`. -/
def capProg (B : ℕ) (P : Program) : Program :=
  ⟨P.univ, P.arities.map (min · B), min P.ans B, P.rules.map (capRule B)⟩

theorem capInst_eq (B : ℕ) (i : Instance) : capInst B i = ⟨i.sigma, capProg B i.program, i.word⟩ :=
  rfl

theorem capProg_eq {B : ℕ} {P : Program} (hv : AllValid P) (hB : P.arities.length ≤ B) :
    capProg B P = { P with arities := P.arities.map (min · B) } := by
  obtain ⟨ha, hr⟩ := hv
  have hrules : P.rules.map (capRule B) = P.rules := by
    conv_rhs => rw [← List.map_id P.rules]
    refine List.map_congr_left fun ρ hρ => ?_
    obtain ⟨hh, hs⟩ := hr ρ hρ
    obtain ⟨h, args, body⟩ := ρ
    have hbody : body.map (capAtom B) = body := by
      conv_rhs => rw [← List.map_id body]
      refine List.map_congr_left fun a ha => ?_
      cases a with
      | eq x α => rfl
      | rel S ys =>
        have := hs S ys ha
        simp only [capAtom, id, Atom.rel.injEq, and_true]
        omega
    simp only [capRule, id, hbody, Rule.mk.injEq, and_true]
    simp only at hh
    omega
  simp only [capProg, hrules]
  congr 1
  omega

theorem allValid_of_cap_wf {B : ℕ} {P : Program} (hB : P.arities.length ≤ B)
    (h : (capProg B P).WellFormedBoolean) : AllValid P := by
  have hv := allValid_of_wf h
  simp only [AllValid, capProg, List.length_map] at hv
  obtain ⟨ha, hr⟩ := hv
  refine ⟨by omega, fun ρ hρ => ?_⟩
  obtain ⟨hh, hs⟩ := hr (capRule B ρ) (List.mem_map_of_mem hρ)
  refine ⟨by simp only [capRule] at hh; omega, fun S args hS => ?_⟩
  have := hs (min S B) args (by
    simp only [capRule]
    exact List.mem_map_of_mem (f := capAtom B) hS)
  omega

theorem arity_capArities (B : ℕ) (P : Program) (S : ℕ) :
    ({ P with arities := P.arities.map (min · B) } : Program).arity S =
      (P.arity S).map (min · B) := by
  simp [Program.arity, List.getElem?_map]

theorem map_min_eq_some {B k : ℕ} (hk : k < B) (o : Option ℕ) :
    o.map (min · B) = some k ↔ o = some k := by
  cases o with
  | none => simp
  | some n =>
    simp only [Option.map_some, Option.some.injEq]
    omega

theorem wf_capArities {B : ℕ} {P : Program} (hB0 : 0 < B)
    (hlen : ∀ ρ ∈ P.rules, ρ.headArgs.length < B ∧
      ∀ S args, Atom.rel S args ∈ ρ.body → args.length < B) :
    ({ P with arities := P.arities.map (min · B) } : Program).WellFormedBoolean ↔
      P.WellFormedBoolean := by
  unfold Program.WellFormedBoolean
  simp only [arity_capArities, map_min_eq_some hB0]
  refine and_congr Iff.rfl (forall₂_congr fun ρ hρ => ?_)
  rw [map_min_eq_some (hlen ρ hρ).1]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  exact forall₂_congr fun S args => imp_congr_right fun ha =>
    map_min_eq_some ((hlen ρ hρ).2 S args ha) _

/-- Capping the relation symbols and the arities at a bound `B` larger than the number of
relation symbols and than every argument list does not change the answer. -/
theorem isYes_capInst (i : Instance) {B : ℕ} (hB0 : 0 < B)
    (hB : i.program.arities.length ≤ B)
    (hlen : ∀ ρ ∈ i.program.rules, ρ.headArgs.length < B ∧
      ∀ S args, Atom.rel S args ∈ ρ.body → args.length < B) :
    IsYes (capInst B i) ↔ IsYes i := by
  by_cases hv : AllValid i.program
  · rw [capInst_eq, capProg_eq hv hB]
    exact and_congr Iff.rfl (and_congr (and_congr (wf_capArities hB0 hlen) Iff.rfl) Iff.rfl)
  · constructor
    · intro h
      exact absurd (allValid_of_cap_wf hB h.2.1.1) hv
    · intro h
      exact absurd (allValid_of_wf h.2.1.1) hv

end Cap

/-! ## Sizes -/

section Sizes

open Problem

/-- The share of an item in the size of an instance. -/
def weight (p : Role × ℕ) : ℕ := 1 + bitLen p.2

theorem sum_flatMap {α : Type} (l : List α) (g : α → List (Role × ℕ)) (f : Role × ℕ → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

theorem weight_atom (a : Atom) : ((atomItems a).map weight).sum = a.size := by
  cases a with
  | eq x α =>
    have : (weight ∘ termItem) = Term.size := by
      funext t; cases t <;> rfl
    simp only [atomItems, List.map_cons, List.sum_cons, List.map_map, Atom.size, this]
    simp only [weight]
  | rel S ys =>
    have : (weight ∘ fun y => (Role.rvar, y)) = fun y => 1 + bitLen y := rfl
    simp only [atomItems, List.map_cons, List.sum_cons, List.map_map, Atom.size, this]
    simp only [weight]

theorem weight_rule (ρ : Rule) : ((ruleItems ρ).map weight).sum = ρ.size := by
  have e : ruleItems ρ = (Role.head, ρ.head) ::
      ((ρ.headArgs.map fun x => (Role.hvar, x)) ++ ρ.body.flatMap atomItems) := rfl
  rw [e, List.map_cons, List.sum_cons, List.map_append, List.sum_append, sum_flatMap]
  have : (weight ∘ fun x => (Role.hvar, x)) = fun x => 1 + bitLen x := rfl
  simp only [weight_atom, Rule.size, List.map_map, this]
  have e2 : (fun x : Atom => x.size) = Atom.size := rfl
  simp only [weight, e2]
  omega

theorem weight_items (i : Instance) : ((items i).map weight).sum = size i + 2 := by
  have h1 : (weight ∘ fun n => (Role.arity, n)) = fun x => 1 + bitLen x := rfl
  have h2 : (weight ∘ fun n => (Role.letter, n)) = fun x => 1 + bitLen x := rfl
  have e2 : (fun x : Rule => x.size) = Rule.size := rfl
  simp only [items, List.map_cons, List.sum_cons, List.map_append, List.sum_append, sum_flatMap,
    weight_rule, List.map_map, size, Program.size, h1, h2, e2]
  simp only [weight]
  omega

theorem length_le_sum {α : Type} (l : List α) (f : α → ℕ) :
    l.length ≤ (l.map fun x => 1 + f x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem le_sum_of_mem' {α : Type} {l : List α} {f : α → ℕ} {x : α} (hx : x ∈ l) :
    f x ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem hx)

theorem size_pos (i : Instance) : 0 < size i := by
  simp only [size, Program.size]; omega

theorem arities_le_size (i : Instance) : i.program.arities.length ≤ size i := by
  have := length_le_sum i.program.arities bitLen
  simp only [size, Program.size]; omega

theorem rule_size_le (i : Instance) {ρ : Rule} (hρ : ρ ∈ i.program.rules) :
    ρ.size ≤ size i := by
  have := le_sum_of_mem' (f := Rule.size) hρ
  simp only [size, Program.size]; omega

theorem lengths_lt_size (i : Instance) : ∀ ρ ∈ i.program.rules,
    ρ.headArgs.length < size i ∧ ∀ S args, Atom.rel S args ∈ ρ.body → args.length < size i := by
  intro ρ hρ
  have hr := rule_size_le i hρ
  refine ⟨?_, fun S args ha => ?_⟩
  · have := length_le_sum ρ.headArgs bitLen
    simp only [Rule.size] at hr; omega
  · have h1 := le_sum_of_mem' (f := Atom.size) ha
    have h2 := length_le_sum args bitLen
    simp only [Atom.size] at h1
    simp only [Rule.size] at hr; omega

/-- Capping at the size of the instance does not change the answer. -/
theorem isYes_capInst_size (i : Instance) : IsYes (capInst (size i) i) ↔ IsYes i :=
  isYes_capInst i (size_pos i) (arities_le_size i) (lengths_lt_size i)

/-- The number of tokens of an item, its number being capped at `B` if its role is unary. -/
def tokLen (B : ℕ) (p : Role × ℕ) : ℕ :=
  1 + if p.1.unary then min p.2 B else Nat.log 2 (p.2 + 1)

theorem length_itemToks_cap (B : ℕ) (p : Role × ℕ) :
    (itemToks (capItem B p).1 (capItem B p).2).length = tokLen B p := by
  obtain ⟨r, v⟩ := p
  simp only [itemToks, capItem, List.length_cons, List.length_map, bodyKinds, tokLen]
  split
  · simp [*]; omega
  · simp [*, digits_length (v + 1)]; omega

theorem length_serialize (i : Instance) :
    (serialize i).length = ((items i).map (tokLen (size i))).sum := by
  simp only [serialize_eq, flatToks, List.length_flatMap, items_capInst, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp]
  exact length_itemToks_cap _ p

theorem log_succ_le (v : ℕ) : Nat.log 2 (v + 1) ≤ Nat.log 2 v + 1 := by
  have h1 : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
  have h2 : v + 1 < 2 ^ (Nat.log 2 v + 2) := by
    rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  omega

theorem weight_le_tokLen (B : ℕ) (p : Role × ℕ) (hp : weight p ≤ B + 2) :
    weight p ≤ 2 * tokLen B p := by
  obtain ⟨r, v⟩ := p
  simp only [weight, bitLen, tokLen] at hp ⊢
  have h1 := Nat.log_le_self 2 v
  have h2 : Nat.log 2 v ≤ Nat.log 2 (v + 1) := Nat.log_mono_right (by omega)
  split <;> omega

theorem tokLen_le_weight (B : ℕ) (p : Role × ℕ) : tokLen B p ≤ (B + 1) * weight p := by
  obtain ⟨r, v⟩ := p
  simp only [weight, bitLen, tokLen]
  have h1 := log_succ_le v
  have h3 : 1 * (2 + Nat.log 2 v) ≤ (B + 1) * (1 + (Nat.log 2 v + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (B + 1) * 1 ≤ (B + 1) * (1 + (Nat.log 2 v + 1)) :=
    Nat.mul_le_mul (le_refl _) (by omega)
  split <;> omega

theorem size_le_length (i : Instance) : size i ≤ 2 * (serialize i).length := by
  rw [length_serialize, ← List.sum_map_mul_left]
  have hw := weight_items i
  have : ((items i).map weight).sum ≤ ((items i).map fun p => 2 * tokLen (size i) p).sum := by
    apply List.sum_le_sum
    intro p hp
    apply weight_le_tokLen
    have := le_sum_of_mem' (f := weight) hp
    omega
  omega

theorem length_le_size (i : Instance) :
    (serialize i).length ≤ 2 * (size i + 1) ^ 2 := by
  rw [length_serialize]
  have hw := weight_items i
  have h1 : ((items i).map (tokLen (size i))).sum ≤
      ((items i).map fun p => (size i + 1) * weight p).sum :=
    List.sum_le_sum fun p _ => tokLen_le_weight _ p
  rw [List.sum_map_mul_left, hw] at h1
  nlinarith

end Sizes

/-! ## The vocabulary -/

/-- The relation symbols: the strict order `lt` of positions, the roles and the kinds. -/
inductive Rel : ℕ → Type
  /-- `lt x y`: position `x` comes before position `y`. -/
  | lt : Rel 2
  /-- `role r x`: the token at position `x` has role `r`. -/
  | role : Role → Rel 1
  /-- `kind k x`: the token at position `x` has kind `k`. -/
  | kind : Kind → Rel 1

/-- The vocabulary of token strings. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `lt`. -/
def ltS : L.Relations 2 := Rel.lt

/-- The symbol `role r`. -/
def roleS (r : Role) : L.Relations 1 := Rel.role r

/-- The symbol `kind k`. -/
def kindS (k : Kind) : L.Relations 1 := Rel.kind k

section Predicates

variable {A : Type} [L.Structure A]

/-- `x` comes before `y`. -/
def Lt (x y : A) : Prop := RelMap ltS ![x, y]

/-- The token at `x` has role `r`. -/
def HasRole (r : Role) (x : A) : Prop := RelMap (roleS r) ![x]

/-- The token at `x` has kind `k`. -/
def HasKind (k : Kind) (x : A) : Prop := RelMap (kindS k) ![x]

/-- The token at `x` is `a`. -/
def HasTok (a : Tok) (x : A) : Prop := HasRole a.1 x ∧ HasKind a.2 x

/-- The structure spells the token string `t` along the bijection `f`: `f` maps the order
of positions of `t` onto `lt`, and the position `f k` carries exactly the role and the kind
of the token `t[k]`. -/
def Spells (t : List Tok) (f : Fin t.length ≃ A) : Prop :=
  (∀ a b, Lt (f a) (f b) ↔ a < b) ∧ (∀ k r, HasRole r (f k) ↔ t[k].1 = r) ∧
    ∀ k c, HasKind c (f k) ↔ t[k].2 = c

end Predicates

/-! ## The problem on finite structures -/

/-- The structure spells a token string that parses to a yes-instance. -/
def Holds (A : Type) [L.Structure A] : Prop :=
  ∃ (t : List Tok) (f : Fin t.length ≃ A), Spells t f ∧ ∃ i, parse t = some i ∧ Problem.IsYes i

theorem holds_of_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    Holds A → Holds B := by
  rintro ⟨t, f, ⟨h1, h2, h3⟩, rest⟩
  refine ⟨t, f.trans e.toEquiv, ⟨fun a b => ?_, fun k r => ?_, fun k c => ?_⟩, rest⟩
  · rw [← h1]; exact (relMap_equiv₂ e ltS _ _).symm
  · rw [← h2]; exact (relMap_equiv₁ e (roleS r) _).symm
  · rw [← h3]; exact (relMap_equiv₁ e (kindS c) _).symm

/-- DOLLA FC-Datalog model checking on token strings: the structure spells a token string
whose parse is a yes-instance of `Problem.IsYes`. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => ⟨holds_of_iso e, holds_of_iso e.symm⟩

/-! ## Well-formedness -/

/-- The formula "the token at `v` is `a`". -/
def tokF {β : Type} (a : Tok) (v : β) : L.Formula β :=
  Relations.formula₁ (roleS a.1) (Term.var v) ⊓ Relations.formula₁ (kindS a.2) (Term.var v)

/-- Pairs of distinct roles. -/
abbrev RolePair := {p : Role × Role // p.1 ≠ p.2}

/-- Pairs of distinct kinds. -/
abbrev KindPair := {p : Kind × Kind // p.1 ≠ p.2}

/-- Tokens whose kind is not allowed for their role. -/
abbrev BadKind := {a : Tok // kindOK a = false}

/-- Tokens that may not end the string. -/
abbrev BadLast := {a : Tok // allowed a none = false}

/-- Pairs of tokens that may not be consecutive. -/
abbrev BadPair := {p : Tok × Tok // allowed p.1 (some p.2) = false}

/-- `lt` is a strict linear order. -/
noncomputable def orderAx : L.Sentence :=
  fo% (∀ x, ¬ ltS(x, x)) ∧ (∀ x y z, ltS(x, y) ∧ ltS(y, z) → ltS(x, z)) ∧
    (∀ x y, x ≐ y ∨ ltS(x, y) ∨ ltS(y, x))

/-- Every position has exactly one role and exactly one kind. -/
noncomputable def labelAx : L.Sentence :=
  fo% ∀ x, (⋁ r : Role, (roleS r)(x)) ∧ (⋀ p : RolePair, ¬ ((roleS p.1.1)(x) ∧ (roleS p.1.2)(x))) ∧
    (⋁ k : Kind, (kindS k)(x)) ∧ (⋀ p : KindPair, ¬ ((kindS p.1.1)(x) ∧ (kindS p.1.2)(x)))

/-- The token string follows the grammar: every token has a kind allowed for its role
(`kindOK`), the first token is the marker of the alphabet size, the last token may end the
string, and any two consecutive tokens are allowed to be (`allowed`). -/
noncomputable def grammarAx : L.Sentence :=
  fo% (∀ x, ⋀ a : BadKind, ¬ (tokF a.1)⟨x⟩) ∧
    (∀ x, (¬ ∃ y, ltS(y, x)) → (tokF (Role.sigma, Kind.mark))⟨x⟩) ∧
    (∀ x, (¬ ∃ y, ltS(x, y)) → ⋀ a : BadLast, ¬ (tokF a.1)⟨x⟩) ∧
    (∀ x y, ltS(x, y) ∧ (¬ ∃ z, ltS(x, z) ∧ ltS(z, y)) →
      ⋀ p : BadPair, ¬ ((tokF p.1.1)⟨x⟩ ∧ (tokF p.1.2)⟨y⟩))

/-- Well-formedness: the structure is a token string (a strict linear order whose
positions carry exactly one role and one kind) that follows the grammar of encoded
instances. -/
noncomputable def wfSentence : L.Sentence := orderAx ⊓ labelAx ⊓ grammarAx

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence


section Realize

variable (A : Type) [L.Structure A]

/-- `lt` is a strict linear order. -/
def IsOrder : Prop :=
  (∀ x : A, ¬ Lt x x) ∧ (∀ x y z : A, Lt x y → Lt y z → Lt x z) ∧
    ∀ x y : A, x = y ∨ Lt x y ∨ Lt y x

/-- Every element has exactly one role and exactly one kind. -/
def Labeled : Prop :=
  ∀ x : A, (∃ r, HasRole r x) ∧ (∀ r r', HasRole r x → HasRole r' x → r = r') ∧
    (∃ k, HasKind k x) ∧ (∀ k k', HasKind k x → HasKind k' x → k = k')

/-- The grammar of token strings, read along `lt`. -/
def Grammar : Prop :=
  (∀ (x : A) a, HasTok a x → kindOK a = true) ∧
    (∀ x : A, (∀ y, ¬ Lt y x) → HasTok (.sigma, .mark) x) ∧
    (∀ x : A, (∀ y, ¬ Lt x y) → ∀ a, HasTok a x → allowed a none = true) ∧
    ∀ x y : A, Lt x y → (∀ z, ¬ (Lt x z ∧ Lt z y)) → ∀ a b, HasTok a x → HasTok b y →
      allowed a (some b) = true

theorem realize_orderAx : A ⊨ orderAx ↔ IsOrder A := by
  simp only [orderAx, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not, Formula.realize_equal, Formula.realize_rel₂,
    Formula.realize_sup, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x => h1 ![x], fun x y z hxy hyz => h2 ![x, y, z] ⟨hxy, hyz⟩,
      fun x y => h3 ![x, y]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => h1 (i 0), fun i h => h2 _ _ _ h.1 h.2, fun i => h3 (i 0) (i 1)⟩

theorem realize_labelAx : A ⊨ labelAx ↔ Labeled A := by
  simp only [labelAx, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_rel₁, Formula.realize_iSup, Formula.realize_iInf,
    Term.realize_var, Sum.elim_inr]
  constructor
  · intro h x
    obtain ⟨h1, h2, h3, h4⟩ := h ![x]
    refine ⟨h1, fun r r' hr hr' => ?_, h3, fun k k' hk hk' => ?_⟩
    · by_contra hne
      exact h2 ⟨(r, r'), hne⟩ ⟨hr, hr'⟩
    · by_contra hne
      exact h4 ⟨(k, k'), hne⟩ ⟨hk, hk'⟩
  · intro h i
    obtain ⟨h1, h2, h3, h4⟩ := h (i 0)
    exact ⟨h1, fun p hp => p.2 (h2 _ _ hp.1 hp.2), h3, fun p hp => p.2 (h4 _ _ hp.1 hp.2)⟩

theorem realize_grammarAx : A ⊨ grammarAx ↔ Grammar A := by
  simp only [grammarAx, tokF, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_iInf, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x a ha => ?_, fun x hx => h2 ![x] fun ⟨j, hj⟩ => hx (j 0) hj,
      fun x hx a ha => ?_, fun x y hxy hz a b ha hb => ?_⟩
    · by_contra hne
      exact h1 ![x] ⟨a, by simpa using hne⟩ ha
    · by_contra hne
      exact h3 ![x] (fun ⟨j, hj⟩ => hx (j 0) hj) ⟨a, by simpa using hne⟩ ha
    · by_contra hne
      exact h4 ![x, y] ⟨hxy, fun ⟨j, hj⟩ => hz (j 0) hj⟩ ⟨(a, b), by simpa using hne⟩ ⟨ha, hb⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i b hb => ?_, fun i hi => h2 (i 0) fun y hy => hi ⟨![y], hy⟩,
      fun i hi b hb => ?_, fun i hi b hb => ?_⟩
    · have := h1 (i 0) b.1 hb
      simp [b.2] at this
    · have := h3 (i 0) (fun y hy => hi ⟨![y], hy⟩) b.1 hb
      simp [b.2] at this
    · have := h4 (i 0) (i 1) hi.1 (fun z hz => hi.2 ⟨![z], hz⟩) b.1.1 b.1.2 hb.1 hb.2
      simp [b.2] at this

theorem realize_wf : A ⊨ wfSentence ↔ IsOrder A ∧ Labeled A ∧ Grammar A := by
  simp only [wfSentence, Sentence.realize_inf, realize_orderAx, realize_labelAx,
    realize_grammarAx, and_assoc]

end Realize

/-! ## The encoding -/

/-- The relations of the encoded structure of an instance: positions of its token string,
in their order, with the role and the kind of their token. -/
def encRel (i : Problem.Instance) {n : ℕ} (R : Rel n) (x : Fin n → Fin (serialize i).length) :
    Bool :=
  match n, R with
  | _, .lt => decide (x 0 < x 1)
  | _, .role r => (serialize i)[x 0].1 == r
  | _, .kind k => (serialize i)[x 0].2 == k

/-- The encoding of instances by token strings. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := fun i => Fin (serialize i).length
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => encRel i R
  card_le := ⟨2, 2, fun i => by
    simpa [Nat.card_eq_fintype_card] using length_le_size i⟩
  le_card := ⟨2, 1, fun i => by
    have := size_le_length i
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]
    omega⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ## Faithfulness -/

section Faithful

theorem runFrom_local : ∀ (t : List Tok) (s : PState), runFrom t PState.init = some s →
    s.next = t.head? ∧ ∀ k (hk : k < t.length), kindOK t[k] = true ∧ allowed t[k] t[k + 1]? = true
  | [], s, h => by
    simp only [runFrom_nil, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | x :: xs, s, h => by
    simp only [runFrom_cons] at h
    obtain ⟨s', hs', hstep⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ih1, ih2⟩ := runFrom_local xs s' hs'
    simp only [step] at hstep
    split at hstep
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq] at hstep
      subst hstep
      refine ⟨by simp only [upd]; split <;> rfl, fun k hk => ?_⟩
      cases k with
      | zero =>
        refine ⟨hc.1, ?_⟩
        have := hc.2
        rw [ih1] at this
        cases xs <;> simpa using this
      | succ k =>
        simp only [List.length_cons] at hk
        simpa using ih2 k (by omega)
    · exact absurd hstep (by simp)

theorem parse_local {t : List Tok} {j : Problem.Instance} (h : parse t = some j) :
    t.head? = some (.sigma, .mark) ∧
      ∀ k (hk : k < t.length), kindOK t[k] = true ∧ allowed t[k] t[k + 1]? = true := by
  unfold parse at h
  split at h
  · next s hs =>
    split at h
    · next hn =>
      obtain ⟨h1, h2⟩ := runFrom_local t s hs
      exact ⟨h1 ▸ hn, h2⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem fin_equiv_val {m n : ℕ} (g : Fin m ≃ Fin n) (hg : ∀ a b, g a < g b ↔ a < b)
    (k : Fin m) : (g k : ℕ) = k :=
  Fin.coe_orderIso_apply ⟨g, fun {a b} => by
    rw [← not_lt, hg, not_lt]⟩ k

theorem runFrom_of_local : ∀ t : List Tok,
    (∀ k (hk : k < t.length), kindOK t[k] = true ∧ allowed t[k] t[k + 1]? = true) →
      ∃ s, runFrom t PState.init = some s ∧ s.next = t.head?
  | [], _ => ⟨PState.init, rfl, rfl⟩
  | x :: xs, h => by
    obtain ⟨s', hs', hn⟩ := runFrom_of_local xs fun k hk => by
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ] at this
      exact this
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, zero_add, List.getElem?_cons_succ] at h0
    refine ⟨upd x s', ?_, ?_⟩
    · simp only [runFrom_cons, hs', Option.bind_some, step]
      have hal : allowed x s'.next = true := by
        rw [hn]; cases xs <;> simpa using h0.2
      simp only [h0.1, hal, Bool.and_self, ite_true]
    · simp only [upd]; split <;> rfl

theorem parse_isSome_of_local {t : List Tok} (hhead : t.head? = some (.sigma, .mark))
    (hloc : ∀ k (hk : k < t.length), kindOK t[k] = true ∧ allowed t[k] t[k + 1]? = true) :
    (parse t).isSome := by
  obtain ⟨s, hs, hn⟩ := runFrom_of_local t hloc
  simp [parse, hs, hn, hhead]

/-- A structure that spells a nonempty token string and satisfies the grammar along `lt`:
the token string satisfies the grammar along its positions. -/
theorem local_of_grammar {A : Type} [L.Structure A] {t : List Tok} {f : Fin t.length ≃ A}
    (hs : Spells t f) (hg : Grammar A) (hne : t ≠ []) :
    t.head? = some (.sigma, .mark) ∧
      ∀ k (hk : k < t.length), kindOK t[k] = true ∧ allowed t[k] t[k + 1]? = true := by
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have htok : ∀ k a, HasTok a (f k) ↔ t[k] = a := fun k a => by
    rw [HasTok, h2, h3, Prod.ext_iff]
  have hlen : 0 < t.length := List.length_pos_iff.mpr hne
  refine ⟨?_, fun k hk => ⟨g1 (f ⟨k, hk⟩) _ ((htok ⟨k, hk⟩ _).mpr rfl), ?_⟩⟩
  · have := g2 (f ⟨0, hlen⟩) fun y hy => by
      obtain ⟨m, rfl⟩ := f.surjective y
      rw [h1] at hy
      exact absurd hy (by simp [Fin.lt_def])
    rw [htok] at this
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
    simpa using this
  · by_cases hk1 : k + 1 < t.length
    · rw [List.getElem?_eq_getElem hk1]
      refine g4 (f ⟨k, hk⟩) (f ⟨k + 1, hk1⟩) ((h1 _ _).mpr (by simp [Fin.lt_def]))
        (fun z hz => ?_) _ _ ((htok _ _).mpr rfl) ((htok _ _).mpr rfl)
      obtain ⟨m, rfl⟩ := f.surjective z
      rw [h1, h1] at hz
      simp only [Fin.lt_def] at hz
      omega
    · rw [List.getElem?_eq_none (by omega)]
      refine g3 (f ⟨k, hk⟩) (fun y hy => ?_) _ ((htok _ _).mpr rfl)
      obtain ⟨m, rfl⟩ := f.surjective y
      rw [h1] at hy
      simp only [Fin.lt_def] at hy
      have := m.2
      omega

section Enc

variable (i : Problem.Instance)

/-- The structure of the encoding of `i`, on the positions of its token string. -/
@[instance_reducible] def encStr : L.Structure (Fin (serialize i).length) := encoding.str i

attribute [local instance] encStr

theorem enc_lt (a b : Fin (serialize i).length) : Lt a b ↔ a < b := by
  change encRel i Rel.lt ![a, b] = true ↔ a < b
  simp [encRel]

theorem enc_role (r : Role) (a : Fin (serialize i).length) :
    HasRole r a ↔ (serialize i)[a].1 = r := by
  change encRel i (Rel.role r) ![a] = true ↔ _
  simp [encRel]

theorem enc_kind (c : Kind) (a : Fin (serialize i).length) :
    HasKind c a ↔ (serialize i)[a].2 = c := by
  change encRel i (Rel.kind c) ![a] = true ↔ _
  simp [encRel]

theorem enc_tok (c : Tok) (a : Fin (serialize i).length) :
    HasTok c a ↔ (serialize i)[a] = c := by
  rw [HasTok, enc_role, enc_kind, Prod.ext_iff]

theorem enc_wf : wellFormed (Fin (serialize i).length) := by
  change Fin (serialize i).length ⊨ wfSentence
  rw [realize_wf]
  obtain ⟨hhead, hloc⟩ := parse_local (parse_serialize i)
  refine ⟨⟨fun x => ?_, fun x y z => ?_, fun x y => ?_⟩, fun x => ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [enc_lt]; exact lt_irrefl _
  · simp only [enc_lt]; exact lt_trans
  · simp only [enc_lt]; rcases lt_trichotomy x y with h | h | h <;> simp [h]
  · simp only [enc_role, enc_kind]
    exact ⟨⟨_, rfl⟩, fun r r' h h' => h ▸ h', ⟨_, rfl⟩, fun k k' h h' => h ▸ h'⟩
  · intro x a ha
    rw [enc_tok] at ha
    rw [← ha]
    exact (hloc x x.2).1
  · intro x hx
    rw [enc_tok]
    have hx0 : (x : ℕ) = 0 := by
      by_contra hne
      exact hx ⟨0, by have := x.2; omega⟩ (by rw [enc_lt]; change 0 < (x : ℕ); omega)
    have hne : serialize i ≠ [] := by
      intro he; have := x.2; simp [he] at this
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
    have hx' : (x : Fin (serialize i).length) = ⟨0, by simp [hy]⟩ := Fin.ext hx0
    rw [hx']
    simp only [hy, List.head?_cons, Option.some.injEq] at hhead
    simp [hy, hhead]
  · intro x hx a ha
    rw [enc_tok] at ha
    have hlast : (x : ℕ) + 1 = (serialize i).length := by
      by_contra hne
      exact hx ⟨(x : ℕ) + 1, by have := x.2; omega⟩
        (by rw [enc_lt]; change (x : ℕ) < (x : ℕ) + 1; omega)
    have := (hloc x x.2).2
    rw [List.getElem?_eq_none (by omega)] at this
    rw [← ha]
    exact this
  · intro x y hxy hz a b ha hb
    rw [enc_tok] at ha hb
    rw [enc_lt] at hxy
    have hsucc : (y : ℕ) = (x : ℕ) + 1 := by
      by_contra hne
      have hxy' : (x : ℕ) < y := hxy
      exact hz ⟨(x : ℕ) + 1, by have := y.2; omega⟩
        ⟨by rw [enc_lt]; change (x : ℕ) < (x : ℕ) + 1; omega,
          by rw [enc_lt]; change (x : ℕ) + 1 < y; omega⟩
    have := (hloc x x.2).2
    rw [List.getElem?_eq_getElem (by have := y.2; omega)] at this
    rw [← ha, ← hb]
    convert this using 3
    simp [hsucc]

theorem enc_holds : Holds (Fin (serialize i).length) ↔ Problem.IsYes i := by
  constructor
  · rintro ⟨t, f, ⟨h1, h2, h3⟩, j, hj, hyes⟩
    have hval : ∀ k, (f k : ℕ) = k :=
      fin_equiv_val (n := (serialize i).length) f fun a b => by rw [← enc_lt i]; exact h1 a b
    have hlen : t.length = (serialize i).length := by
      simpa using Fintype.card_congr f
    have ht : t = serialize i := by
      refine List.ext_getElem hlen fun k hk hk' => ?_
      have e1 := (h2 ⟨k, hk⟩ ((serialize i)[f ⟨k, hk⟩]).1).mp
        ((enc_role i _ _).mpr rfl)
      have e2 := (h3 ⟨k, hk⟩ ((serialize i)[f ⟨k, hk⟩]).2).mp
        ((enc_kind i _ _).mpr rfl)
      have hk2 := hval ⟨k, hk⟩
      simp only [Fin.getElem_fin] at e1 e2
      simp only [hk2] at e1 e2
      exact Prod.ext e1 e2
    subst ht
    rw [parse_serialize, Option.some.injEq] at hj
    subst hj
    exact (isYes_capInst_size i).mp hyes
  · intro hyes
    refine ⟨serialize i, Equiv.refl _, ⟨fun a b => enc_lt i a b, fun k r => enc_role i r k,
      fun k c => enc_kind i c k⟩, _, parse_serialize i, (isYes_capInst_size i).mpr hyes⟩

end Enc

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun i =>
  ⟨fun h => ⟨enc_wf i, (enc_holds i).mpr h⟩, fun h => (enc_holds i).mp h.2⟩

end Faithful

/-! ## Decoding -/

section Decoder

variable (S : FinPresentation L)

/-- The order of a presented structure. -/
def ltB (x y : Fin S.card) : Bool := S.relBool ltS ![x, y]

/-- The roles of a presented structure. -/
def roleB (r : Role) (x : Fin S.card) : Bool := S.relBool (roleS r) ![x]

/-- The kinds of a presented structure. -/
def kindB (k : Kind) (x : Fin S.card) : Bool := S.relBool (kindS k) ![x]

/-- The presented structure is a strict linear order whose elements have exactly one role
and exactly one kind. -/
def PresOK : Prop :=
  (∀ x, ltB S x x = false) ∧ (∀ x y z, ltB S x y = true → ltB S y z = true → ltB S x z = true) ∧
    (∀ x y, x = y ∨ ltB S x y = true ∨ ltB S y x = true) ∧
    (∀ x, ∃ r, roleB S r x = true) ∧ (∀ x r r', roleB S r x = true → roleB S r' x = true → r = r') ∧
    (∀ x, ∃ k, kindB S k x = true) ∧ (∀ x k k', kindB S k x = true → kindB S k' x = true → k = k')

instance : Decidable (PresOK S) := by unfold PresOK; infer_instance

/-- The number of elements before `x`. -/
def rank (x : Fin S.card) : ℕ := (Finset.univ.filter fun y => ltB S y x = true).card

variable {S}

theorem rank_lt_rank (h : PresOK S) {x y : Fin S.card} (hxy : ltB S x y = true) :
    rank S x < rank S y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.mpr ⟨x, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact h.2.1 z x y hz hxy
  · simpa using hxy
  · simp [h.1 x]

theorem rank_lt_iff (h : PresOK S) (x y : Fin S.card) : ltB S x y = true ↔ rank S x < rank S y := by
  refine ⟨rank_lt_rank h, fun hr => ?_⟩
  rcases h.2.2.1 x y with hxy | hxy | hxy
  · subst hxy; omega
  · exact hxy
  · have := rank_lt_rank h hxy; omega

theorem rank_lt_card (h : PresOK S) (x : Fin S.card) : rank S x < S.card := by
  have : rank S x < (Finset.univ : Finset (Fin S.card)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨x, Finset.mem_univ _, ?_⟩
    simp [h.1 x]
  simpa using this

/-- The rank of an element, as a position. -/
def rankFn (h : PresOK S) (x : Fin S.card) : Fin S.card := ⟨rank S x, rank_lt_card h x⟩

theorem rankFn_injective (h : PresOK S) : Function.Injective (rankFn h) := by
  intro x y hxy
  have hxy' : rank S x = rank S y := congrArg Fin.val hxy
  rcases h.2.2.1 x y with e | e | e
  · exact e
  · have := rank_lt_rank h e; omega
  · have := rank_lt_rank h e; omega

theorem rankFn_existsUnique (h : PresOK S) (k : Fin S.card) : ∃! x, rankFn h x = k := by
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp (rankFn_injective h)) k
  exact ⟨x, hx, fun y hy => rankFn_injective h (hy.trans hx.symm)⟩

/-- The ranks, as a bijection of the positions. -/
def rankEquiv (h : PresOK S) : Fin S.card ≃ Fin S.card where
  toFun := rankFn h
  invFun k := Fintype.choose (fun x => rankFn h x = k) (rankFn_existsUnique h k)
  left_inv x := rankFn_injective h
    (Fintype.choose_spec (fun y => rankFn h y = rankFn h x) (rankFn_existsUnique h _))
  right_inv k := Fintype.choose_spec (fun y => rankFn h y = k) (rankFn_existsUnique h k)

theorem rankEquiv_lt_iff (h : PresOK S) (x y : Fin S.card) :
    ltB S x y = true ↔ rankEquiv h x < rankEquiv h y :=
  rank_lt_iff h x y

theorem role_unique (h : PresOK S) (x : Fin S.card) : ∃! r, roleB S r x = true :=
  let ⟨r, hr⟩ := h.2.2.2.1 x
  ⟨r, hr, fun r' hr' => h.2.2.2.2.1 x r' r hr' hr⟩

theorem kind_unique (h : PresOK S) (x : Fin S.card) : ∃! k, kindB S k x = true :=
  let ⟨k, hk⟩ := h.2.2.2.2.2.1 x
  ⟨k, hk, fun k' hk' => h.2.2.2.2.2.2 x k' k hk' hk⟩

/-- The token at an element. -/
def label (h : PresOK S) (x : Fin S.card) : Tok :=
  (Fintype.choose (fun r => roleB S r x = true) (role_unique h x),
    Fintype.choose (fun k => kindB S k x = true) (kind_unique h x))

theorem roleB_iff (h : PresOK S) (x : Fin S.card) (r : Role) :
    roleB S r x = true ↔ (label h x).1 = r := by
  constructor
  · intro hr
    exact h.2.2.2.2.1 x _ _ (Fintype.choose_spec (fun r => roleB S r x = true) (role_unique h x)) hr
  · rintro rfl
    exact Fintype.choose_spec (fun r => roleB S r x = true) (role_unique h x)

theorem kindB_iff (h : PresOK S) (x : Fin S.card) (k : Kind) :
    kindB S k x = true ↔ (label h x).2 = k := by
  constructor
  · intro hk
    exact h.2.2.2.2.2.2 x _ _ (Fintype.choose_spec (fun k => kindB S k x = true) (kind_unique h x)) hk
  · rintro rfl
    exact Fintype.choose_spec (fun k => kindB S k x = true) (kind_unique h x)

/-- The token string spelled by a presented structure. -/
def tokensOf (h : PresOK S) : List Tok :=
  List.ofFn fun k => label h ((rankEquiv h).symm k)

theorem tokensOf_length (h : PresOK S) : (tokensOf h).length = S.card := by simp [tokensOf]

/-- The bijection between the positions of `tokensOf h` and the elements. -/
def posEquiv (h : PresOK S) : Fin (tokensOf h).length ≃ Fin S.card :=
  (finCongr (tokensOf_length h)).trans (rankEquiv h).symm

theorem spells_tokensOf (h : PresOK S) : Spells (tokensOf h) (posEquiv h) := by
  have hget : ∀ (k : ℕ) (hk : k < (tokensOf h).length),
      (tokensOf h)[k] = label h ((rankEquiv h).symm ⟨k, by simpa [tokensOf] using hk⟩) := by
    intro k hk; simp [tokensOf]
  refine ⟨fun a b => ?_, fun k r => ?_, fun k c => ?_⟩
  · change ltB S _ _ = true ↔ a < b
    rw [rankEquiv_lt_iff h]
    simp only [posEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
    exact Fin.cast_lt_cast (tokensOf_length h)
  · change roleB S r _ = true ↔ _
    rw [roleB_iff h, Fin.getElem_fin, hget]
    rfl
  · change kindB S c _ = true ↔ _
    rw [kindB_iff h, Fin.getElem_fin, hget]
    rfl

theorem holds_iff (h : PresOK S) :
    Holds (Fin S.card) ↔ ∃ j, parse (tokensOf h) = some j ∧ Problem.IsYes j := by
  constructor
  · rintro ⟨t, f, ⟨h1, h2, h3⟩, j, hj, hyes⟩
    have hval : ∀ k, ((rankEquiv h (f k) : Fin S.card) : ℕ) = k :=
      fin_equiv_val (f.trans (rankEquiv h)) fun a b => by
        rw [Equiv.trans_apply, Equiv.trans_apply, ← rankEquiv_lt_iff h]
        exact h1 a b
    have hlen : t.length = S.card := by simpa using Fintype.card_congr f
    have ht : t = tokensOf h := by
      refine List.ext_getElem (by simp [tokensOf, hlen]) fun k hk hk' => ?_
      have hf : f ⟨k, hk⟩ = (rankEquiv h).symm ⟨k, by omega⟩ := by
        rw [Equiv.eq_symm_apply]
        exact Fin.ext (hval ⟨k, hk⟩)
      have e1 := (h2 ⟨k, hk⟩ (label h (f ⟨k, hk⟩)).1).mp ((roleB_iff h _ _).mpr rfl)
      have e2 := (h3 ⟨k, hk⟩ (label h (f ⟨k, hk⟩)).2).mp ((kindB_iff h _ _).mpr rfl)
      simp only [tokensOf, List.getElem_ofFn]
      rw [← hf]
      exact Prod.ext e1 e2
    exact ⟨j, ht ▸ hj, hyes⟩
  · rintro ⟨j, hj, hyes⟩
    exact ⟨tokensOf h, posEquiv h, spells_tokensOf h, j, hj, hyes⟩

variable (S) in
/-- The decoder: the elements of a presented structure are sorted by `lt`, and the token
string they spell is read by `parse`. -/
def decode : Option Problem.Instance :=
  if h : PresOK S then parse (tokensOf h) else none

theorem decode_sound (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes i ↔ problem (Fin S.card) := by
  unfold decode at hi
  split at hi
  · next h =>
    rw [Option.mem_def] at hi
    change _ ↔ Holds (Fin S.card)
    rw [holds_iff h]
    exact ⟨fun hy => ⟨i, hi, hy⟩, fun ⟨j, hj, hy⟩ => by rw [hi] at hj; cases hj; exact hy⟩
  · exact absurd hi (by simp)

theorem decode_total (hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have hW' : Fin S.card ⊨ wfSentence := hW
  rw [realize_wf] at hW'
  obtain ⟨⟨o1, o2, o3⟩, hl, hg⟩ := hW'
  have h : PresOK S := by
    refine ⟨fun x => ?_, fun x y z => o2 x y z, fun x y => o3 x y, fun x => (hl x).1,
      fun x => (hl x).2.1, fun x => (hl x).2.2.1, fun x => (hl x).2.2.2⟩
    have := o1 x
    simpa [Lt, ltB] using this
  have hne : tokensOf h ≠ [] := by
    intro he
    have := tokensOf_length h
    rw [he] at this
    simp at this
    omega
  obtain ⟨hhead, hloc⟩ := local_of_grammar (spells_tokensOf h) hg hne
  simp only [decode, h, dite_true]
  exact parse_isSome_of_local hhead hloc

end Decoder

/-- The decoding of well-formed structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun _ i hi => decode_sound i hi
  total := fun _ hpos hW => decode_total hpos hW

end Spec

/-- **Theorem 3.21** (combined complexity of DOLLA FC-Datalog): model checking for DOLLA
FC-Datalog programs, the program and the word being both part of the input, is
PSPACE-complete. -/
def MainStatement : Prop := DescriptiveComplexity.PSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)
