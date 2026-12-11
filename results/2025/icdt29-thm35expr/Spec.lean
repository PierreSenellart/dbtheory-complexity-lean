import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.PSpace
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax

/-!
# Linear FC-Datalog model checking with a fixed word, on finite structures

A program `P` (the measured input of `Problem.IsYes q`) is represented by a finite
relational structure. Its elements are:

* one element per distinct variable and per distinct relation symbol occurring in `P`
  (the *name* elements), whose names are written in binary over the *bit positions*;
* one element per bit position `0, …, M - 1`, where `M` is the largest binary length of a
  name;
* one element per entry of the list of declared relation symbols (a *declaration*),
  whose arity is written in unary as a set of *unit* elements;
* one element per rule, per atom of a rule body, per argument of a rule head, and per
  symbol of the argument list of a relation atom or of the pattern of a pattern equation
  (the *positions*);
* for each terminal of a pattern, a set of unit elements writing the letter in unary.

A strict linear order `lt` on the universe gives the order of the rules, of the
declarations, of the atoms of each body and of the positions of each list. Numbers written
in unary (arities and letters) are first capped at `Problem.size P + k`, where `k` is the
size of the alphabet, which keeps every answer unchanged.

* `encoding q`: the encoder, on `Fin (numElems q P)`, the elements being laid out by kind
  (`validList`) and the order `lt` being the order of indices.
* `problem q`: the problem on structures. The elements of a structure are renumbered by
  their rank in `lt` and a program is read off the renumbered relations (`read`): names are
  ranks, the lists are listed in the order `lt`, arities and letters are numbers of units,
  and a position without a variable is a terminal. The structure is a yes-instance when
  that program is a yes-instance of `Problem.IsYes q`. A structure whose `lt` is not a
  strict linear order reads as a fixed program without rules, a no-instance.
* `wfSentence q`: the well-formedness sentence, the conjunction of `wfOrder` (`lt` is a
  strict linear order), `wfSorts` (every element has exactly one of the nine sorts),
  `wfMarks` (exactly one universe variable and one output symbol), `wfTyping` (the links
  relate elements of the right sorts), `wfFunctional` (the links that must be unique exist
  and are unique), `wfPositions` (what a position holds) and `wfNames` (distinct names
  are distinct in binary).
* `decoding q`: the decoder, which returns the program read off a presented structure.

See `Spec.NOTES.md`.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of FC-Datalog programs. -/
fo_language fcProgram with fcp where
  /-- `lt x y`: `x` comes before `y` in the order of the encoding. -/
  lt : 2
  /-- `var x`: `x` is a variable. -/
  var : 1
  /-- `sym x`: `x` is a relation symbol. -/
  sym : 1
  /-- `bitPos x`: `x` is a bit position of the binary names. -/
  bitPos : 1
  /-- `decl x`: `x` is an entry of the list of declared relation symbols. -/
  decl : 1
  /-- `unit x`: `x` is a unit of a number written in unary. -/
  unit : 1
  /-- `rule x`: `x` is a rule. -/
  rule : 1
  /-- `eqAtom x`: `x` is a pattern equation `y ≐ α` of a rule body. -/
  eqAtom : 1
  /-- `relAtom x`: `x` is a relation atom `R(y₁, …, yₙ)` of a rule body. -/
  relAtom : 1
  /-- `pos x`: `x` is a position of a head argument list, of a relation atom argument
  list, or of a pattern. -/
  pos : 1
  /-- `univ x`: `x` is the universe variable `u`. -/
  univ : 1
  /-- `ans x`: `x` is the output relation symbol `Ans`. -/
  ans : 1
  /-- `bit x b`: bit number `b` of the name of `x` is `1`. -/
  bit : 2
  /-- `declSym d s`: the declaration `d` declares the relation symbol `s`. -/
  declSym : 2
  /-- `unitOf e x`: the unit `e` counts towards the number of `x` (the arity of a
  declaration, or the letter of a terminal position). -/
  unitOf : 2
  /-- `headSym r s`: the head of rule `r` has relation symbol `s`. -/
  headSym : 2
  /-- `inBody a r`: the atom `a` belongs to the body of rule `r`. -/
  inBody : 2
  /-- `eqLhs a v`: the pattern equation `a` has left-hand side the variable `v`. -/
  eqLhs : 2
  /-- `atomSym a s`: the relation atom `a` has relation symbol `s`. -/
  atomSym : 2
  /-- `posOf p o`: `p` is a position of the head of rule `o`, or of the atom `o`. -/
  posOf : 2
  /-- `posVar p v`: the position `p` holds the variable `v`. -/
  posVar : 2

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary of the problem: the same for every fixed part. -/
abbrev L (_q : Param) : Language := Language.fcProgram

instance (q : Param) : (L q).IsRelational :=
  inferInstanceAs (Language.fcProgram.IsRelational)

/-! ## Accessors and names of a program -/

/-- A placeholder rule, returned out of range. -/
def defaultRule : Rule := ⟨0, [], []⟩

/-- The `r`-th rule. -/
def ruleAt (P : Program) (r : ℕ) : Rule := P.rules.getD r defaultRule

/-- The list of symbols of an atom: the pattern of a pattern equation, the arguments (as
variable symbols) of a relation atom. -/
def atomSyms : Atom → List Sym
  | .eq _ α => α
  | .rel _ ys => ys.map Sym.var

/-- The `j`-th atom of the body of the `r`-th rule. -/
def atomAt (P : Program) (r j : ℕ) : Atom := (ruleAt P r).body.getD j (.rel 0 [])

/-- The `l`-th symbol of the `j`-th atom of the `r`-th rule. -/
def symAt (P : Program) (r j l : ℕ) : Sym := (atomSyms (atomAt P r j)).getD l (.term 0)

/-- The `i`-th declaration. -/
def declAt (P : Program) (i : ℕ) : ℕ × ℕ := P.relations.getD i (0, 0)

/-- Whether an atom is a pattern equation. -/
def isEqAtom : Atom → Bool
  | .eq _ _ => true
  | .rel _ _ => false

/-- The variable occurrences of a rule. -/
def ruleVarOcc (ρ : Rule) : List ℕ := ρ.headArgs ++ ρ.body.flatMap Atom.vars

/-- All variable occurrences of a program, the universe variable first. -/
def allVars (P : Program) : List ℕ := P.univVar :: P.rules.flatMap ruleVarOcc

/-- The relation symbol occurrences of an atom. -/
def atomSymOcc : Atom → List ℕ
  | .eq _ _ => []
  | .rel R _ => [R]

/-- The relation symbol occurrences of a rule. -/
def ruleSymOcc (ρ : Rule) : List ℕ := ρ.headRel :: ρ.body.flatMap atomSymOcc

/-- All relation symbol occurrences of a program, `Ans` first. -/
def allSyms (P : Program) : List ℕ :=
  P.ans :: (P.relations.map Prod.fst ++ P.rules.flatMap ruleSymOcc)

/-- The distinct variables of a program. -/
def varList (P : Program) : List ℕ := (allVars P).dedup

/-- The distinct relation symbols of a program. -/
def symList (P : Program) : List ℕ := (allSyms P).dedup

/-- The largest binary length of a name (variable or relation symbol) of a program. -/
def maxBits (P : Program) : ℕ := (allVars P ++ allSyms P).foldr (fun x m => max (numSize x) m) 0

/-- The cap applied to numbers written in unary: the size of the program plus the size of
the alphabet. -/
def bound (q : Param) (P : Program) : ℕ := Problem.size P + q.alphabetSize

/-- A number capped at `bound q P`. -/
def capN (q : Param) (P : Program) (a : ℕ) : ℕ := min a (bound q P)

/-- The number of unit elements of a pattern symbol: the capped letter of a terminal, none
for a variable. -/
def termCount (q : Param) (P : Program) : Sym → ℕ
  | .term a => capN q P a
  | .var _ => 0

/-- The index of the element of a variable. -/
def vIdx (P : Program) (x : ℕ) : ℕ := (varList P).idxOf x

/-- The index of the element of a relation symbol. -/
def sIdx (P : Program) (R : ℕ) : ℕ := (symList P).idxOf R

/-! ## Elements of the encoding -/

/-- The kinds of elements of the encoding of a program, with their indices. -/
inductive Desc : Type
  /-- The `i`-th distinct variable. -/
  | var (i : ℕ)
  /-- The `i`-th distinct relation symbol. -/
  | sym (i : ℕ)
  /-- The bit position `b`. -/
  | bit (b : ℕ)
  /-- The `d`-th declaration. -/
  | decl (d : ℕ)
  /-- The `j`-th unit of the arity of the `d`-th declaration. -/
  | aunit (d j : ℕ)
  /-- The `r`-th rule. -/
  | rule (r : ℕ)
  /-- The `j`-th atom of the body of the `r`-th rule. -/
  | atom (r j : ℕ)
  /-- The `j`-th head argument of the `r`-th rule. -/
  | hpos (r j : ℕ)
  /-- The `l`-th symbol of the `j`-th atom of the `r`-th rule. -/
  | apos (r j l : ℕ)
  /-- The `m`-th unit of the letter of the `l`-th symbol of the `j`-th atom of the `r`-th
  rule. -/
  | tunit (r j l m : ℕ)
  deriving DecidableEq

instance : Inhabited Desc := ⟨.var 0⟩

/-- The elements of the encoding of `P`, in the order `lt` of the encoding: names, bit
positions, declarations and their units, rules, atoms, head positions, atom positions,
letter units. -/
@[irreducible] def validList (q : Param) (P : Program) : List Desc :=
  (List.range (varList P).length).map .var ++
  (List.range (symList P).length).map .sym ++
  (List.range (maxBits P)).map .bit ++
  (List.range P.relations.length).map .decl ++
  (List.range P.relations.length).flatMap
    (fun i => (List.range (capN q P (declAt P i).2)).map (.aunit i)) ++
  (List.range P.rules.length).map .rule ++
  (List.range P.rules.length).flatMap
    (fun r => (List.range (ruleAt P r).body.length).map (.atom r)) ++
  (List.range P.rules.length).flatMap
    (fun r => (List.range (ruleAt P r).headArgs.length).map (.hpos r)) ++
  (List.range P.rules.length).flatMap
    (fun r => (List.range (ruleAt P r).body.length).flatMap
      (fun j => (List.range (atomSyms (atomAt P r j)).length).map (.apos r j))) ++
  (List.range P.rules.length).flatMap
    (fun r => (List.range (ruleAt P r).body.length).flatMap
      (fun j => (List.range (atomSyms (atomAt P r j)).length).flatMap
        (fun l => (List.range (termCount q P (symAt P r j l))).map (.tunit r j l))))

/-- The number of elements of the encoding. -/
abbrev numElems (q : Param) (P : Program) : ℕ := (validList q P).length

/-- The kind of the element of index `i`. -/
def dAt (q : Param) (P : Program) (i : ℕ) : Desc := (validList q P).getD i default

/-- The unary relations, on kinds of elements. -/
def descRel1 (P : Program) : fcProgramRel 1 → Desc → Bool
  | .var, .var _ => true
  | .sym, .sym _ => true
  | .bitPos, .bit _ => true
  | .decl, .decl _ => true
  | .unit, .aunit _ _ => true
  | .unit, .tunit _ _ _ _ => true
  | .rule, .rule _ => true
  | .eqAtom, .atom r j => isEqAtom (atomAt P r j)
  | .relAtom, .atom r j => !isEqAtom (atomAt P r j)
  | .pos, .hpos _ _ => true
  | .pos, .apos _ _ _ => true
  | .univ, .var i => i == vIdx P P.univVar
  | .ans, .sym i => i == sIdx P P.ans
  | _, _ => false

/-- The binary relations other than the order, on kinds of elements. -/
def descRel2 (P : Program) : fcProgramRel 2 → Desc → Desc → Bool
  | .bit, .var i, .bit m => ((varList P).getD i 0).testBit m
  | .bit, .sym i, .bit m => ((symList P).getD i 0).testBit m
  | .declSym, .decl i, .sym s => s == sIdx P (declAt P i).1
  | .unitOf, .aunit i _, .decl i' => i == i'
  | .unitOf, .tunit r j l _, .apos r' j' l' => r == r' && j == j' && l == l'
  | .headSym, .rule r, .sym s => s == sIdx P (ruleAt P r).headRel
  | .inBody, .atom r _, .rule r' => r == r'
  | .eqLhs, .atom r j, .var v =>
    match atomAt P r j with
    | .eq x _ => v == vIdx P x
    | .rel _ _ => false
  | .atomSym, .atom r j, .sym s =>
    match atomAt P r j with
    | .rel R _ => s == sIdx P R
    | .eq _ _ => false
  | .posOf, .hpos r _, .rule r' => r == r'
  | .posOf, .apos r j _, .atom r' j' => r == r' && j == j'
  | .posVar, .hpos r j, .var v => v == vIdx P ((ruleAt P r).headArgs.getD j 0)
  | .posVar, .apos r j l, .var v =>
    match symAt P r j l with
    | .var x => v == vIdx P x
    | .term _ => false
  | _, _, _ => false

/-- The relations of the encoding, on indices of elements: the order is the order of
indices, the other relations are read on the kinds of the elements. -/
def relIdx (q : Param) (P : Program) : {k : ℕ} → fcProgramRel k → (Fin k → ℕ) → Bool
  | _, .lt, xs => decide (xs 0 < xs 1)
  | _, .var, xs => descRel1 P .var (dAt q P (xs 0))
  | _, .sym, xs => descRel1 P .sym (dAt q P (xs 0))
  | _, .bitPos, xs => descRel1 P .bitPos (dAt q P (xs 0))
  | _, .decl, xs => descRel1 P .decl (dAt q P (xs 0))
  | _, .unit, xs => descRel1 P .unit (dAt q P (xs 0))
  | _, .rule, xs => descRel1 P .rule (dAt q P (xs 0))
  | _, .eqAtom, xs => descRel1 P .eqAtom (dAt q P (xs 0))
  | _, .relAtom, xs => descRel1 P .relAtom (dAt q P (xs 0))
  | _, .pos, xs => descRel1 P .pos (dAt q P (xs 0))
  | _, .univ, xs => descRel1 P .univ (dAt q P (xs 0))
  | _, .ans, xs => descRel1 P .ans (dAt q P (xs 0))
  | _, .bit, xs => descRel2 P .bit (dAt q P (xs 0)) (dAt q P (xs 1))
  | _, .declSym, xs => descRel2 P .declSym (dAt q P (xs 0)) (dAt q P (xs 1))
  | _, .unitOf, xs => descRel2 P .unitOf (dAt q P (xs 0)) (dAt q P (xs 1))
  | _, .headSym, xs => descRel2 P .headSym (dAt q P (xs 0)) (dAt q P (xs 1))
  | _, .inBody, xs => descRel2 P .inBody (dAt q P (xs 0)) (dAt q P (xs 1))
  | _, .eqLhs, xs => descRel2 P .eqLhs (dAt q P (xs 0)) (dAt q P (xs 1))
  | _, .atomSym, xs => descRel2 P .atomSym (dAt q P (xs 0)) (dAt q P (xs 1))
  | _, .posOf, xs => descRel2 P .posOf (dAt q P (xs 0)) (dAt q P (xs 1))
  | _, .posVar, xs => descRel2 P .posVar (dAt q P (xs 0)) (dAt q P (xs 1))

/-- The encoder: the relations of the encoding of `P`, on `Fin (numElems q P)`. -/
def encRel (q : Param) (P : Program) {k : ℕ} (R : (L q).Relations k)
    (x : Fin k → Fin (numElems q P)) : Bool :=
  relIdx q P R fun i => (x i : ℕ)

/-! ## Reading a program off a structure -/

/-- A relation table on natural numbers. -/
abbrev Table : Type := ∀ {k : ℕ}, fcProgramRel k → (Fin k → ℕ) → Bool

/-- The elements `< n` satisfying `p`, in increasing order. -/
def els (n : ℕ) (p : ℕ → Bool) : List ℕ := (List.range n).filter p

/-- The first element `< n` satisfying `p` (`0` if there is none). -/
def first (n : ℕ) (p : ℕ → Bool) : ℕ := (els n p).headD 0

/-- The number of elements `< n` satisfying `p`. -/
def cnt (n : ℕ) (p : ℕ → Bool) : ℕ := (els n p).length

/-- The variable held by a position. -/
def readVar (n : ℕ) (t : Table) (p : ℕ) : ℕ := first n fun v => t fcpPosVar ![p, v]

/-- A pattern symbol read off a position: the variable it holds, or else the terminal
whose letter is its number of units. -/
def readSym (n : ℕ) (t : Table) (p : ℕ) : Sym :=
  if (els n fun v => t fcpPosVar ![p, v]).isEmpty then .term (cnt n fun e => t fcpUnitOf ![e, p])
  else .var (readVar n t p)

/-- An atom read off an element. -/
def readAtom (n : ℕ) (t : Table) (a : ℕ) : Atom :=
  if t fcpEqAtom ![a] then
    .eq (first n fun v => t fcpEqLhs ![a, v]) ((els n fun p => t fcpPosOf ![p, a]).map (readSym n t))
  else
    .rel (first n fun s => t fcpAtomSym ![a, s])
      ((els n fun p => t fcpPosOf ![p, a]).map (readVar n t))

/-- A rule read off an element. -/
def readRule (n : ℕ) (t : Table) (r : ℕ) : Rule :=
  ⟨first n (fun s => t fcpHeadSym ![r, s]),
    (els n fun p => t fcpPosOf ![p, r]).map (readVar n t),
    (els n fun a => t fcpInBody ![a, r]).map (readAtom n t)⟩

/-- The program read off a relation table on `{0, …, n - 1}` whose order is the order of
numbers: names are indices of elements, lists are listed in increasing order. -/
def readN (n : ℕ) (t : Table) : Program :=
  ⟨first n (fun x => t fcpUniv ![x]),
    (els n fun d => t fcpDecl ![d]).map
      (fun d => (first n (fun s => t fcpDeclSym ![d, s]), cnt n (fun e => t fcpUnitOf ![e, d]))),
    first n (fun x => t fcpAns ![x]),
    (els n fun r => t fcpRule ![r]).map (readRule n t)⟩

/-- The order of a presented structure, as a Boolean function. -/
def ltP {q : Param} (S : FinPresentation (L q)) (i j : Fin S.card) : Bool :=
  S.relBool fcpLt ![i, j]

/-- Whether the relation `lt` of a presented structure is a strict linear order. -/
def isOrd {q : Param} (S : FinPresentation (L q)) : Bool :=
  decide (∀ i, ltP S i i = false) &&
  decide (∀ i j k, ltP S i j = true → ltP S j k = true → ltP S i k = true) &&
  decide (∀ i j, i = j ∨ ltP S i j = true ∨ ltP S j i = true)

/-- The rank of an element in the order `lt`. -/
def rankP {q : Param} (S : FinPresentation (L q)) (i : Fin S.card) : ℕ :=
  (Finset.univ.filter fun j => ltP S j i = true).card

/-- The element of rank `m`, if any. -/
def unrankP {q : Param} (S : FinPresentation (L q)) (m : ℕ) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun i => rankP S i == m

/-- Every relation symbol of the vocabulary has arity at most `2`. -/
theorem arity_le_two {k : ℕ} (R : fcProgramRel k) : k ≤ 2 := by
  cases R <;> decide

/-- The relations of a presented structure, renumbered by rank. A tuple is first checked to
consist of ranks of elements, argument by argument among the (at most two) arguments. -/
def canonT {q : Param} (S : FinPresentation (L q)) : Table := fun {k} R xs =>
  if h : ∀ i : Fin 2, ∀ hi : (i : ℕ) < k, (unrankP S (xs ⟨i, hi⟩)).isSome then
    S.relBool R fun i => (unrankP S (xs i)).get (h ⟨i, lt_of_lt_of_le i.2 (arity_le_two R)⟩ i.2)
  else false

theorem canonT_def {q : Param} (S : FinPresentation (L q)) {k : ℕ} (R : fcProgramRel k)
    (xs : Fin k → ℕ) : canonT S R xs =
      if h : ∀ i, (unrankP S (xs i)).isSome then
        S.relBool R fun i => (unrankP S (xs i)).get (h i)
      else false := by
  have hk := arity_le_two R
  have hiff : (∀ i : Fin 2, ∀ hi : (i : ℕ) < k, (unrankP S (xs ⟨i, hi⟩)).isSome) ↔
      ∀ i, (unrankP S (xs i)).isSome :=
    ⟨fun h i => h ⟨i, lt_of_lt_of_le i.2 hk⟩ i.2, fun h i hi => h _⟩
  unfold canonT
  by_cases h : ∀ i, (unrankP S (xs i)).isSome
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
  · rw [dite_eq_right (fun h' => h (hiff.mp h')), dite_eq_right h]

/-- A placeholder program, read off structures whose `lt` is not a strict linear order. -/
def defaultProgram : Program := ⟨0, [], 0, []⟩

/-- The program read off a presented structure: its elements are renumbered by their rank
in the order `lt`, then read by `readN`. -/
def read {q : Param} (S : FinPresentation (L q)) : Program :=
  if isOrd S then readN S.card (canonT S) else defaultProgram

/-! ## Renaming a program, and capping its unary numbers, keep the answer -/

/-- Rename the variables of a pattern symbol by `σ` and map its letters by `c`. -/
def mapSym (σ c : ℕ → ℕ) : Sym → Sym
  | .term a => .term (c a)
  | .var x => .var (σ x)

/-- Rename an atom: variables by `σ`, relation symbols by `τ`, letters mapped by `c`. -/
def mapAtom (σ τ c : ℕ → ℕ) : Atom → Atom
  | .eq x α => .eq (σ x) (α.map (mapSym σ c))
  | .rel R ys => .rel (τ R) (ys.map σ)

/-- Rename a rule. -/
def mapRule (σ τ c : ℕ → ℕ) (ρ : Rule) : Rule :=
  ⟨τ ρ.headRel, ρ.headArgs.map σ, ρ.body.map (mapAtom σ τ c)⟩

/-- Rename a program: variables by `σ`, relation symbols by `τ`, arities and letters mapped
by `c`. -/
def mapProg (σ τ c : ℕ → ℕ) (P : Program) : Program :=
  ⟨σ P.univVar, P.relations.map (fun p => (τ p.1, c p.2)), τ P.ans,
    P.rules.map (mapRule σ τ c)⟩

section Mem

variable {P : Program}

theorem univ_mem_allVars : P.univVar ∈ allVars P := List.mem_cons_self

theorem head_mem_allVars {ρ : Rule} (hρ : ρ ∈ P.rules) {x : ℕ} (hx : x ∈ ρ.headArgs) :
    x ∈ allVars P :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ρ, hρ, List.mem_append_left _ hx⟩)

theorem atom_mem_allVars {ρ : Rule} (hρ : ρ ∈ P.rules) {φ : Atom} (hφ : φ ∈ ρ.body) {x : ℕ}
    (hx : x ∈ φ.vars) : x ∈ allVars P :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨ρ, hρ, List.mem_append_right _ (List.mem_flatMap.mpr ⟨φ, hφ, hx⟩)⟩)

theorem ans_mem_allSyms : P.ans ∈ allSyms P := List.mem_cons_self

theorem decl_mem_allSyms {p : ℕ × ℕ} (hp : p ∈ P.relations) : p.1 ∈ allSyms P :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hp))

theorem headRel_mem_allSyms {ρ : Rule} (hρ : ρ ∈ P.rules) : ρ.headRel ∈ allSyms P :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨ρ, hρ, List.mem_cons_self⟩))

theorem rel_mem_allSyms {ρ : Rule} (hρ : ρ ∈ P.rules) {R : ℕ} {ys : List ℕ}
    (h : Atom.rel R ys ∈ ρ.body) : R ∈ allSyms P :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨ρ, hρ, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨_, h, List.mem_singleton_self _⟩)⟩))

end Mem

theorem patVars_map (σ c : ℕ → ℕ) (α : List Sym) :
    patVars (α.map (mapSym σ c)) = (patVars α).map σ := by
  induction α with
  | nil => rfl
  | cons s α ih =>
    cases s <;> simp_all [patVars, mapSym]

theorem vars_mapAtom (σ τ c : ℕ → ℕ) (φ : Atom) :
    (mapAtom σ τ c φ).vars = φ.vars.map σ := by
  cases φ <;> simp [mapAtom, Atom.vars, patVars_map]

theorem applySubst_map (σ c : ℕ → ℕ) (θ : ℕ → List ℕ) (α : List Sym)
    (hc : ∀ a, Sym.term a ∈ α → c a = a) :
    applySubst θ (α.map (mapSym σ c)) = applySubst (θ ∘ σ) α := by
  induction α with
  | nil => rfl
  | cons s α ih =>
    have ih' := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    cases s with
    | term a =>
      have := hc a List.mem_cons_self
      simp_all [applySubst, mapSym]
    | var x => simp_all [applySubst, mapSym]

theorem applySubst_congr (θ θ' : ℕ → List ℕ) (α : List Sym)
    (h : ∀ x ∈ patVars α, θ x = θ' x) : applySubst θ α = applySubst θ' α := by
  induction α with
  | nil => rfl
  | cons s α ih =>
    cases s with
    | term a => simp_all [applySubst, patVars]
    | var x =>
      simp only [patVars, List.filterMap_cons, List.mem_cons] at h
      simp only [applySubst, List.flatMap_cons] at ih ⊢
      rw [h x (Or.inl rfl), ih (fun y hy => h y (Or.inr hy))]

section Invariance

variable (k : ℕ) (P : Program) (σ τ c : ℕ → ℕ) (B : ℕ)

/-- The hypotheses under which renaming and capping keep the answer. -/
structure RenOK : Prop where
  injV : Set.InjOn σ {x | x ∈ allVars P}
  injS : Set.InjOn τ {R | R ∈ allSyms P}
  pos : 0 < B
  headLen : ∀ ρ ∈ P.rules, ρ.headArgs.length < B
  relLen : ∀ ρ ∈ P.rules, ∀ R ys, Atom.rel R ys ∈ ρ.body → ys.length < B
  capEq : ∀ a n, n < B → (c a = n ↔ a = n)
  capLt : ∀ a, a < k → c a = a
  capLt' : ∀ a, c a < k → a < k

variable {k P σ τ c B}

theorem memRel (h : RenOK k P σ τ c B) {R n : ℕ} (hR : R ∈ allSyms P) (hn : n < B) :
    (τ R, n) ∈ P.relations.map (fun p => (τ p.1, c p.2)) ↔ (R, n) ∈ P.relations := by
  constructor
  · intro hm
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hpe
    have h1 : p.1 = R := h.injS (decl_mem_allSyms hp) hR hpe.1
    have h2 : p.2 = n := (h.capEq p.2 n hn).mp hpe.2
    have : p = (R, n) := Prod.ext h1 h2
    exact this ▸ hp
  · intro hm
    exact List.mem_map.mpr ⟨(R, n), hm, by simp [(h.capEq n n hn).mpr rfl]⟩

theorem mem_vars_map (h : RenOK k P σ τ c B) {ρ : Rule} (hρ : ρ ∈ P.rules) {φ : Atom}
    (hφ : φ ∈ ρ.body) {x : ℕ} (hx : x ∈ allVars P) :
    σ x ∈ (mapAtom σ τ c φ).vars ↔ x ∈ φ.vars := by
  rw [vars_mapAtom]
  constructor
  · intro hm
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
    exact (h.injV (atom_mem_allVars hρ hφ hy) hx hye) ▸ hy
  · exact List.mem_map_of_mem

theorem atomWF_map (h : RenOK k P σ τ c B) {ρ : Rule} (hρ : ρ ∈ P.rules) {φ : Atom}
    (hφ : φ ∈ ρ.body) :
    AtomWF k (P.relations.map (fun p => (τ p.1, c p.2))) (mapAtom σ τ c φ) ↔
      AtomWF k P.relations φ := by
  cases φ with
  | eq x α =>
    simp only [mapAtom, AtomWF, List.mem_map]
    constructor
    · intro hw a ha
      exact h.capLt' a (hw (c a) ⟨.term a, ha, rfl⟩)
    · rintro hw a' ⟨s, hs, hse⟩
      cases s with
      | term a =>
        simp only [mapSym, Sym.term.injEq] at hse
        subst hse
        rw [h.capLt a (hw a hs)]
        exact hw a hs
      | var y => simp [mapSym] at hse
  | rel R ys =>
    simp only [mapAtom, AtomWF, List.length_map]
    exact memRel h (rel_mem_allSyms hρ hφ) (h.relLen ρ hρ R ys hφ)

theorem isBoolean_map (h : RenOK k P σ τ c B) :
    IsBooleanProgram k (mapProg σ τ c P) ↔ IsBooleanProgram k P := by
  simp only [IsBooleanProgram, mapProg, List.map_map]
  have hfst : (Prod.fst ∘ fun p : ℕ × ℕ => (τ p.1, c p.2)) = τ ∘ Prod.fst := rfl
  rw [hfst, ← List.map_map]
  apply and_congr
  · constructor
    · exact List.Nodup.of_map τ
    · intro hn
      refine hn.map_on ?_
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hy
      exact h.injS (decl_mem_allSyms hp) (decl_mem_allSyms hp') hxy
  apply and_congr (memRel h ans_mem_allSyms h.pos)
  rw [List.forall_mem_map]
  apply forall₂_congr
  intro ρ hρ
  simp only [mapRule, List.length_map, ne_eq, List.map_eq_nil_iff]
  apply and_congr (memRel h (headRel_mem_allSyms hρ) (h.headLen ρ hρ))
  apply and_congr Iff.rfl
  apply and_congr
  · rw [List.forall_mem_map]
    apply forall₂_congr
    intro x hx
    constructor
    · rintro ⟨φ', hφ', hm⟩
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
      exact ⟨φ, hφ, (mem_vars_map h hρ hφ (head_mem_allVars hρ hx)).mp hm⟩
    · rintro ⟨φ, hφ, hm⟩
      exact ⟨_, List.mem_map_of_mem hφ, (mem_vars_map h hρ hφ (head_mem_allVars hρ hx)).mpr hm⟩
  · rw [List.forall_mem_map]
    exact forall₂_congr fun φ hφ => atomWF_map h hρ hφ

theorem dependsOn_map_of (R R' : ℕ) (hd : DependsOn P R R') :
    DependsOn (mapProg σ τ c P) (τ R) (τ R') := by
  obtain ⟨ρ, hρ, rfl, ys, hys⟩ := hd
  exact ⟨mapRule σ τ c ρ, List.mem_map_of_mem hρ, rfl, ys.map σ,
    List.mem_map.mpr ⟨_, hys, rfl⟩⟩

theorem dependsOn_map_inv {a b : ℕ} (hd : DependsOn (mapProg σ τ c P) a b) :
    ∃ R ∈ allSyms P, ∃ R' ∈ allSyms P, a = τ R ∧ b = τ R' ∧ DependsOn P R R' := by
  obtain ⟨ρ', hρ', rfl, ys', hys'⟩ := hd
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hρ'
  obtain ⟨φ, hφ, hφe⟩ := List.mem_map.mp hys'
  cases φ with
  | eq x α => simp [mapAtom] at hφe
  | rel R ys =>
    simp only [mapAtom, Atom.rel.injEq] at hφe
    exact ⟨ρ.headRel, headRel_mem_allSyms hρ, R, rel_mem_allSyms hρ hφ, rfl, hφe.1.symm,
      ρ, hρ, rfl, ys, hφ⟩

theorem transGen_map (h : RenOK k P σ τ c B) {R R' : ℕ} (hR : R ∈ allSyms P)
    (hR' : R' ∈ allSyms P) :
    Relation.TransGen (DependsOn (mapProg σ τ c P)) (τ R) (τ R') ↔
      Relation.TransGen (DependsOn P) R R' := by
  constructor
  · intro ht
    suffices H : ∀ a b, Relation.TransGen (DependsOn (mapProg σ τ c P)) a b →
        ∀ R0 ∈ allSyms P, a = τ R0 →
          ∃ R1 ∈ allSyms P, b = τ R1 ∧ Relation.TransGen (DependsOn P) R0 R1 by
      obtain ⟨R1, hR1, he, ht'⟩ := H _ _ ht R hR rfl
      rwa [h.injS hR' hR1 he]
    intro a b hab
    induction hab with
    | single hd =>
      intro R0 hR0 ha
      obtain ⟨S, hS, S', hS', hSe, hS'e, hdep⟩ := dependsOn_map_inv hd
      rw [h.injS hR0 hS (ha.symm.trans hSe)]
      exact ⟨S', hS', hS'e, Relation.TransGen.single hdep⟩
    | tail _ hd ih =>
      intro R0 hR0 ha
      obtain ⟨R1, hR1, hbe, ht1⟩ := ih R0 hR0 ha
      obtain ⟨S, hS, S', hS', hSe, hS'e, hdep⟩ := dependsOn_map_inv hd
      rw [h.injS hR1 hS (hbe.symm.trans hSe)] at ht1
      exact ⟨S', hS', hS'e, Relation.TransGen.tail ht1 hdep⟩
  · intro ht
    exact Relation.TransGen.lift τ (fun a b hd => dependsOn_map_of a b hd) R R' ht

theorem mutRec_map (h : RenOK k P σ τ c B) {R R' : ℕ} (hR : R ∈ allSyms P)
    (hR' : R' ∈ allSyms P) :
    MutuallyRecursive (mapProg σ τ c P) (τ R) (τ R') ↔ MutuallyRecursive P R R' :=
  and_congr (transGen_map h hR hR') (transGen_map h hR' hR)

theorem isLinear_map (h : RenOK k P σ τ c B) :
    IsLinear (mapProg σ τ c P) ↔ IsLinear P := by
  simp only [IsLinear, mapProg]
  rw [List.forall_mem_map]
  apply forall₂_congr
  intro ρ hρ
  simp only [Rule.IsLinear, mapRule, List.length_map, List.getElem_map]
  have key : ∀ φ ∈ ρ.body, (mapAtom σ τ c φ).IsMutRecWith (mapProg σ τ c P) (τ ρ.headRel) ↔
      φ.IsMutRecWith P ρ.headRel := by
    intro φ hφ
    cases φ with
    | eq x α => simp [mapAtom, Atom.IsMutRecWith]
    | rel R ys =>
      simp only [mapAtom, Atom.IsMutRecWith]
      exact mutRec_map h (headRel_mem_allSyms hρ) (rel_mem_allSyms hρ hφ)
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hi =>
    forall_congr' fun hj => imp_congr (key _ (List.getElem_mem hi))
      (imp_congr (key _ (List.getElem_mem hj)) Iff.rfl)

/-- Every letter of a pattern of `P` is fixed by `c`. -/
def LettersFixed (P : Program) (c : ℕ → ℕ) : Prop :=
  ∀ ρ ∈ P.rules, ∀ x α, Atom.eq x α ∈ ρ.body → ∀ a, Sym.term a ∈ α → c a = a

theorem derived_map_of (h : RenOK k P σ τ c B) (hT : LettersFixed P c) {w : List ℕ}
    {R : ℕ} {t : List (List ℕ)} (hd : Derived P w R t) :
    Derived (mapProg σ τ c P) w (τ R) t := by
  classical
  induction hd with
  | rule ρ hρ θ huniv hfactor heq hrelfactor hrel ih =>
    let θ' : ℕ → List ℕ := fun y =>
      if hy : ∃ x ∈ allVars P, σ x = y then θ (Classical.choose hy) else []
    have hθ' : ∀ x ∈ allVars P, θ' (σ x) = θ x := by
      intro x hx
      have hy : ∃ x' ∈ allVars P, σ x' = σ x := ⟨x, hx, rfl⟩
      simp only [θ', dite_eq_left hy]
      have hs := Classical.choose_spec hy
      rw [h.injV hs.1 hx hs.2]
    have hfac' : ∀ y, θ' y <:+: w := by
      intro y
      simp only [θ']
      split
      · exact hfactor _
      · exact List.nil_infix
    have hsub : ∀ x α, Atom.eq x α ∈ ρ.body →
        applySubst θ' (α.map (mapSym σ c)) = applySubst θ α := by
      intro x α hφ
      rw [applySubst_map σ c θ' α (hT ρ hρ x α hφ)]
      exact applySubst_congr _ _ α fun y hy =>
        hθ' y (atom_mem_allVars hρ hφ (List.mem_cons_of_mem _ hy))
    have hhead : (ρ.headArgs.map σ).map θ' = ρ.headArgs.map θ := by
      rw [List.map_map]
      exact List.map_congr_left fun x hx => hθ' x (head_mem_allVars hρ hx)
    have := Derived.rule (P := mapProg σ τ c P) (w := w) (mapRule σ τ c ρ)
      (List.mem_map_of_mem hρ) θ' ?_ hfac' ?_ (fun _ _ _ _ _ => hfac' _) ?_
    · simpa [mapRule, hhead] using this
    · simp only [mapProg]
      rw [hθ' _ univ_mem_allVars]
      exact huniv
    · intro x' α' hm
      obtain ⟨φ, hφ, hφe⟩ := List.mem_map.mp hm
      cases φ with
      | rel R ys => simp [mapAtom] at hφe
      | eq x α =>
        simp only [mapAtom, Atom.eq.injEq] at hφe
        obtain ⟨rfl, rfl⟩ := hφe
        rw [hθ' x (atom_mem_allVars hρ hφ List.mem_cons_self), hsub x α hφ]
        exact heq x α hφ
    · intro R' ys' hm
      obtain ⟨φ, hφ, hφe⟩ := List.mem_map.mp hm
      cases φ with
      | eq x α => simp [mapAtom] at hφe
      | rel R ys =>
        simp only [mapAtom, Atom.rel.injEq] at hφe
        obtain ⟨rfl, rfl⟩ := hφe
        have hys : (ys.map σ).map θ' = ys.map θ := by
          rw [List.map_map]
          exact List.map_congr_left fun x hx => hθ' x (atom_mem_allVars hρ hφ hx)
        rw [hys]
        exact ih R ys hφ

theorem derived_map_inv (h : RenOK k P σ τ c B) (hT : LettersFixed P c) {w : List ℕ}
    {R' : ℕ} {t : List (List ℕ)} (hd : Derived (mapProg σ τ c P) w R' t) :
    ∀ R ∈ allSyms P, R' = τ R → Derived P w R t := by
  induction hd with
  | rule ρ' hρ' θ' huniv hfactor heq hrelfactor hrel ih =>
    intro R hR hRe
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hρ'
    have hRR : R = ρ.headRel := h.injS hR (headRel_mem_allSyms hρ) hRe.symm
    subst hRR
    have hsub : ∀ x α, Atom.eq x α ∈ ρ.body →
        applySubst θ' (α.map (mapSym σ c)) = applySubst (θ' ∘ σ) α := fun x α hφ =>
      applySubst_map σ c θ' α (hT ρ hρ x α hφ)
    have := Derived.rule (P := P) (w := w) ρ hρ (θ' ∘ σ) huniv (fun x => hfactor _) ?_
      (fun _ _ _ _ _ => hfactor _) ?_
    · simpa [mapRule, List.map_map] using this
    · intro x α hφ
      have hm : Atom.eq (σ x) (α.map (mapSym σ c)) ∈ (mapRule σ τ c ρ).body :=
        List.mem_map.mpr ⟨_, hφ, rfl⟩
      have := heq _ _ hm
      rw [hsub x α hφ] at this
      exact this
    · intro R ys hφ
      have hm : Atom.rel (τ R) (ys.map σ) ∈ (mapRule σ τ c ρ).body :=
        List.mem_map.mpr ⟨_, hφ, rfl⟩
      have := ih _ _ hm R (rel_mem_allSyms hρ hφ) rfl
      simpa [List.map_map] using this

theorem accepts_map (h : RenOK k P σ τ c B) (hT : LettersFixed P c) (w : List ℕ) :
    Accepts (mapProg σ τ c P) w ↔ Accepts P w :=
  ⟨fun hd => derived_map_inv h hT hd P.ans ans_mem_allSyms rfl, derived_map_of h hT⟩

theorem lettersFixed_of_isBoolean (h : RenOK k P σ τ c B) (hb : IsBooleanProgram k P) :
    LettersFixed P c := by
  intro ρ hρ x α hφ a ha
  exact h.capLt a ((hb.2.2 ρ hρ).2.2.2 _ hφ a ha)

/-- **Renaming and capping keep the answer.** -/
theorem isYes_map {q : Param} (h : RenOK q.alphabetSize P σ τ c B) :
    IsYes q (mapProg σ τ c P) ↔ IsYes q P := by
  unfold IsYes
  rw [isBoolean_map h, isLinear_map h]
  constructor
  · rintro ⟨hb, hl, ha⟩
    exact ⟨hb, hl, (accepts_map h (lettersFixed_of_isBoolean h hb) _).mp ha⟩
  · rintro ⟨hb, hl, ha⟩
    exact ⟨hb, hl, (accepts_map h (lettersFixed_of_isBoolean h hb) _).mpr ha⟩

end Invariance


/-! ## The problem on finite structures -/

section Iso

variable {q : Param} {S S' : FinPresentation (L q)}

theorem relBool_iso (e : Fin S.card ≃[L q] Fin S'.card) {k : ℕ} (R : (L q).Relations k)
    (x : Fin k → Fin S.card) : S'.relBool R (e ∘ x) = S.relBool R x := by
  have h := e.map_rel R x
  simp only [FinPresentation.relMap_iff] at h
  exact Bool.eq_iff_iff.mpr h

theorem ltP_iso (e : Fin S.card ≃[L q] Fin S'.card) (i j : Fin S.card) :
    ltP S' (e i) (e j) = ltP S i j := by
  have h := relBool_iso e fcpLt ![i, j]
  have hx : (e ∘ ![i, j]) = ![e i, e j] := by
    funext a; fin_cases a <;> rfl
  rw [hx] at h
  exact h

theorem isOrd_iso (e : Fin S.card ≃[L q] Fin S'.card) : isOrd S' = isOrd S := by
  have hb : ∀ i', i' = e (e.symm i') := fun i' => (e.apply_symm_apply i').symm
  have h1 : (∀ i, ltP S' i i = false) ↔ (∀ i, ltP S i i = false) :=
    ⟨fun h i => by rw [← ltP_iso e]; exact h _,
     fun h i' => by rw [hb i', ltP_iso]; exact h _⟩
  have h2 : (∀ i j k, ltP S' i j = true → ltP S' j k = true → ltP S' i k = true) ↔
      (∀ i j k, ltP S i j = true → ltP S j k = true → ltP S i k = true) :=
    ⟨fun h i j k => by simpa only [ltP_iso] using h (e i) (e j) (e k),
     fun h i j k => by
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      obtain ⟨k, rfl⟩ := e.surjective k
      simpa only [ltP_iso] using h i j k⟩
  have h3 : (∀ i j, i = j ∨ ltP S' i j = true ∨ ltP S' j i = true) ↔
      (∀ i j, i = j ∨ ltP S i j = true ∨ ltP S j i = true) :=
    ⟨fun h i j => by simpa only [ltP_iso, e.injective.eq_iff] using h (e i) (e j),
     fun h i j => by
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      simpa only [ltP_iso, e.injective.eq_iff] using h i j⟩
  simp only [isOrd, decide_eq_decide.mpr h1, decide_eq_decide.mpr h2, decide_eq_decide.mpr h3]

theorem rankP_iso (e : Fin S.card ≃[L q] Fin S'.card) (i : Fin S.card) :
    rankP S' (e i) = rankP S i := by
  simp only [rankP]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (e.toEquiv.subtypeEquiv fun j => ?_).symm
  rw [show e.toEquiv j = e j from rfl, ltP_iso]

theorem isOrd_spec (h : isOrd S = true) :
    (∀ i, ltP S i i = false) ∧
    (∀ i j k, ltP S i j = true → ltP S j k = true → ltP S i k = true) ∧
    (∀ i j, i = j ∨ ltP S i j = true ∨ ltP S j i = true) := by
  simp only [isOrd, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem rankP_lt (h : isOrd S = true) {i j : Fin S.card} (hij : ltP S i j = true) :
    rankP S i < rankP S j := by
  obtain ⟨hirr, htr, -⟩ := isOrd_spec h
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact htr k i j hk hij
  · simpa using hij
  · simp [hirr i]

theorem rankP_inj (h : isOrd S = true) {i j : Fin S.card} (hij : rankP S i = rankP S j) :
    i = j := by
  obtain ⟨-, -, htot⟩ := isOrd_spec h
  rcases htot i j with h1 | h1 | h1
  · exact h1
  · exact absurd hij (rankP_lt h h1).ne
  · exact absurd hij (rankP_lt h h1).ne'

theorem unrankP_eq_some (h : isOrd S = true) (m : ℕ) (i : Fin S.card) :
    unrankP S m = some i ↔ rankP S i = m := by
  constructor
  · intro hs
    have := List.find?_some hs
    simpa using this
  · intro hr
    have hex : (unrankP S m).isSome := by
      simp only [unrankP, List.find?_isSome]
      exact ⟨i, List.mem_finRange i, by simp [hr]⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hex
    have hrj : rankP S j = m := by
      have := List.find?_some hj
      simpa using this
    rw [hj, rankP_inj h (hrj.trans hr.symm)]

theorem unrankP_iso (e : Fin S.card ≃[L q] Fin S'.card) (h : isOrd S = true) (m : ℕ) :
    unrankP S' m = (unrankP S m).map e := by
  have h' : isOrd S' = true := (isOrd_iso e).trans h
  cases hs : unrankP S m with
  | some i =>
    rw [Option.map_some, unrankP_eq_some h', rankP_iso]
    exact (unrankP_eq_some h m i).mp hs
  | none =>
    rw [Option.map_none]
    cases hs' : unrankP S' m with
    | none => rfl
    | some i' =>
      have hr := (unrankP_eq_some h' m i').mp hs'
      rw [← e.apply_symm_apply i', rankP_iso] at hr
      rw [(unrankP_eq_some h m _).mpr hr] at hs
      exact absurd hs (by simp)

theorem canonT_iso (e : Fin S.card ≃[L q] Fin S'.card) (h : isOrd S = true) {k : ℕ}
    (R : fcProgramRel k) (xs : Fin k → ℕ) : canonT S' R xs = canonT S R xs := by
  have hu := unrankP_iso e h
  simp only [canonT_def]
  by_cases hc : ∀ i, (unrankP S (xs i)).isSome
  · have hc' : ∀ i, (unrankP S' (xs i)).isSome := fun i => by
      rw [hu]; simpa using hc i
    rw [dite_eq_left hc, dite_eq_left hc']
    have : (fun i => (unrankP S' (xs i)).get (hc' i)) =
        e ∘ fun i => (unrankP S (xs i)).get (hc i) := by
      funext i
      simp only [Function.comp_apply]
      have := Option.get_map (f := e) (o := unrankP S (xs i)) (h := by simpa using hc i)
      simp only [← hu] at this
      exact this
    rw [this]
    exact relBool_iso e R _
  · have hc' : ¬ ∀ i, (unrankP S' (xs i)).isSome := fun h' => hc fun i => by
      have := h' i; rw [hu] at this; simpa using this
    rw [dite_eq_right hc, dite_eq_right hc']

theorem card_iso (e : Fin S.card ≃[L q] Fin S'.card) : S.card = S'.card := by
  simpa using Fintype.card_congr e.toEquiv

/-- Isomorphic presented structures read off the same program. -/
theorem read_iso (e : Fin S.card ≃[L q] Fin S'.card) : read S = read S' := by
  simp only [read, isOrd_iso e]
  split
  · next h =>
    have ht : @canonT q S' = @canonT q S := by
      funext k R xs
      exact canonT_iso e h R xs
    rw [ht, card_iso e]
  · rfl

end Iso

/-- The problem on finite structures: the program read off the structure (after
renumbering its elements by their rank in `lt`) is a yes-instance. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := ∃ (S : FinPresentation (L q)) (_ : A ≃[L q] Fin S.card), IsYes q (read S)
  iso_invariant {_ _} _ _ e :=
    ⟨fun ⟨S, f, h⟩ => ⟨S, f.comp e.symm, h⟩, fun ⟨S, f, h⟩ => ⟨S, f.comp e, h⟩⟩

theorem problem_fin {q : Param} (S : FinPresentation (L q)) :
    problem q (Fin S.card) ↔ IsYes q (read S) := by
  constructor
  · rintro ⟨S', f, h⟩
    rwa [read_iso f]
  · intro h
    exact ⟨S, FirstOrder.Language.Equiv.refl (L q) _, h⟩

/-! ## The program read off the encoding -/

section Layout

variable (q : Param) (P : Program)

/-- The kinds of elements that occur in the encoding of `P`. -/
def Valid : Desc → Prop
  | .var i => i < (varList P).length
  | .sym i => i < (symList P).length
  | .bit b => b < maxBits P
  | .decl d => d < P.relations.length
  | .aunit d j => d < P.relations.length ∧ j < capN q P (declAt P d).2
  | .rule r => r < P.rules.length
  | .atom r j => r < P.rules.length ∧ j < (ruleAt P r).body.length
  | .hpos r j => r < P.rules.length ∧ j < (ruleAt P r).headArgs.length
  | .apos r j l => r < P.rules.length ∧ j < (ruleAt P r).body.length ∧
      l < (atomSyms (atomAt P r j)).length
  | .tunit r j l m => r < P.rules.length ∧ j < (ruleAt P r).body.length ∧
      l < (atomSyms (atomAt P r j)).length ∧ m < termCount q P (symAt P r j l)

theorem mem_validList (d : Desc) : d ∈ validList q P ↔ Valid q P d := by
  cases d <;> simp [validList, Valid]

omit q P in
theorem nodup_map_range {f : ℕ → Desc} (hf : ∀ i j, f i = f j → i = j) (n : ℕ) :
    ((List.range n).map f).Nodup :=
  List.nodup_range.map hf

omit q P in
theorem pairwise_disjoint_range {f : ℕ → List Desc}
    (hf : ∀ i j, ∀ d ∈ f i, d ∈ f j → i = j) (n : ℕ) :
    (List.range n).Pairwise (Function.onFun List.Disjoint f) :=
  List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij =>
    List.disjoint_left.mpr fun d hd hd' => hij (hf i j d hd hd')

theorem nodup_validList : (validList q P).Nodup := by
  simp only [validList, List.nodup_append, List.nodup_flatMap]
  and_intros
  all_goals repeat' (first | apply And.intro | intro _ _)
  all_goals first
    | exact nodup_map_range (fun i j h => by injection h) _
    | (apply pairwise_disjoint_range; intro i j d hi hj; simp at hi hj; grind)
    | (intro hab; subst hab; simp at *; grind)


end Layout

@[simp] theorem flatMap_nil_fun {α β : Type*} (l : List α) :
    l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l <;> simp_all

theorem filter_const_fun {α : Type*} (l : List α) (b : Bool) :
    l.filter (fun _ => b) = if b = true then l else [] := by
  cases b <;> simp

theorem flatMap_ite_const {α β : Type*} (l : List α) (c : Prop) [Decidable c]
    (f : α → List β) : l.flatMap (fun x => if c then f x else []) = if c then l.flatMap f else [] := by
  split <;> simp

theorem flatMap_range_eq {β : Type*} (n r : ℕ) (f : ℕ → List β) :
    (List.range n).flatMap (fun a => if a = r then f a else []) = if r < n then f r else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    by_cases h : r < n
    · simp [h, show r < n + 1 by omega, show n ≠ r by omega]
    · by_cases h' : n = r
      · subst h'; simp
      · simp [h, h', show ¬ r < n + 1 by omega]

theorem map_ite_nil {α β : Type*} (f : α → β) (c : Prop) [Decidable c] (l : List α) :
    (if c then l else []).map f = if c then l.map f else [] := by
  split <;> rfl

attribute [local simp] map_ite_nil filter_const_fun flatMap_ite_const flatMap_range_eq ite_and


section Read

variable (q : Param) (P : Program)

/-- The encoding of `P`, as a presented structure. -/
def pres : FinPresentation (L q) := ⟨numElems q P, fun R x => encRel q P R x⟩

/-- The renaming of variables done by the encoding: a variable is named by the index of
its element. -/
def ρv (x : ℕ) : ℕ := (validList q P).idxOf (.var (vIdx P x))

/-- The renaming of relation symbols done by the encoding. -/
def ρs (R : ℕ) : ℕ := (validList q P).idxOf (.sym (sIdx P R))

theorem ltP_pres (i j : Fin (pres q P).card) : ltP (pres q P) i j = decide (i < j) := by
  simp only [ltP, pres, encRel, relIdx]
  rfl

theorem isOrd_pres : isOrd (pres q P) = true := by
  simp only [isOrd, ltP_pres, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun i => by simp, fun i j k h1 h2 => ?_⟩, fun i j => ?_⟩
  · exact h1.trans h2
  · exact lt_trichotomy i j |>.elim (Or.inr ∘ Or.inl) fun h => h.elim Or.inl (Or.inr ∘ Or.inr)

theorem rankP_pres (i : Fin (pres q P).card) : rankP (pres q P) i = i := by
  simp only [rankP, ltP_pres, decide_eq_true_eq]
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

theorem unrankP_pres (m : ℕ) (h : m < numElems q P) :
    unrankP (pres q P) m = some ⟨m, h⟩ :=
  (unrankP_eq_some (isOrd_pres q P) m ⟨m, h⟩).mpr (rankP_pres q P _)

theorem unrankP_pres_none (m : ℕ) (h : ¬ m < numElems q P) : unrankP (pres q P) m = none := by
  cases hs : unrankP (pres q P) m with
  | none => rfl
  | some i =>
    have := (unrankP_eq_some (isOrd_pres q P) m i).mp hs
    rw [rankP_pres] at this
    exact absurd (this ▸ i.isLt) h

theorem canonT_pres {k : ℕ} (R : fcProgramRel k) (xs : Fin k → ℕ) :
    canonT (pres q P) R xs = (decide (∀ i, xs i < numElems q P) && relIdx q P R xs) := by
  simp only [canonT_def]
  by_cases h : ∀ i, xs i < numElems q P
  · have hs : ∀ i, (unrankP (pres q P) (xs i)).isSome := fun i => by
      rw [unrankP_pres q P _ (h i)]; rfl
    rw [dite_eq_left hs, decide_eq_true h, Bool.true_and]
    have : (fun i => (unrankP (pres q P) (xs i)).get (hs i)) =
        fun i => (⟨xs i, h i⟩ : Fin (numElems q P)) := by
      funext i
      have := unrankP_pres q P _ (h i)
      simp only [this, Option.get_some]
      rfl
    rw [this]
    rfl
  · have hs : ¬ ∀ i, (unrankP (pres q P) (xs i)).isSome := fun h' => h fun i => by
      by_contra hc
      have := h' i
      rw [unrankP_pres_none q P _ hc] at this
      exact absurd this (by simp)
    rw [dite_eq_right hs, decide_eq_false h, Bool.false_and]

theorem canonT_pres1 (R : fcProgramRel 1) (i : ℕ) :
    canonT (pres q P) R ![i] = (decide (i < numElems q P) && descRel1 P R (dAt q P i)) := by
  rw [canonT_pres]
  have h1 : decide (∀ j : Fin 1, (![i] : Fin 1 → ℕ) j < numElems q P) =
      decide (i < numElems q P) := by
    simp
  rw [h1]
  cases R <;> rfl

theorem canonT_pres2 (R : fcProgramRel 2) (hR : R ≠ .lt) (i j : ℕ) :
    canonT (pres q P) R ![i, j] = (decide (i < numElems q P) && decide (j < numElems q P) &&
      descRel2 P R (dAt q P i) (dAt q P j)) := by
  rw [canonT_pres]
  have h1 : decide (∀ k : Fin 2, (![i, j] : Fin 2 → ℕ) k < numElems q P) =
      (decide (i < numElems q P) && decide (j < numElems q P)) := by
    simp [Fin.forall_fin_two]
  rw [h1]
  cases R <;> first | rfl | exact absurd rfl hR

theorem dAt_eq {i : ℕ} (hi : i < numElems q P) : dAt q P i = (validList q P)[i] :=
  List.getD_eq_getElem _ _ hi

theorem idxOf_lt {d : Desc} (hd : d ∈ validList q P) :
    (validList q P).idxOf d < numElems q P :=
  List.idxOf_lt_length_of_mem hd

theorem dAt_idxOf {d : Desc} (hd : d ∈ validList q P) :
    dAt q P ((validList q P).idxOf d) = d := by
  rw [dAt_eq q P (idxOf_lt q P hd), List.getElem_idxOf]

/-- Listing the elements of the encoding that satisfy a predicate on kinds. -/
theorem els_desc (pd : Desc → Bool) :
    els (numElems q P) (fun i => decide (i < numElems q P) && pd (dAt q P i)) =
      ((validList q P).filter pd).map (validList q P).idxOf := by
  have hnd := nodup_validList q P
  have hpw : (validList q P).Pairwise
      (fun a b => (validList q P).idxOf a < (validList q P).idxOf b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hnd.idxOf_getElem, hnd.idxOf_getElem]
    exact hij
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_range).filter _
  · rw [List.pairwise_map]
    exact hpw.sublist List.filter_sublist
  · intro i
    simp only [els, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      List.mem_map]
    constructor
    · rintro ⟨-, hi, hp⟩
      refine ⟨(validList q P)[i], ⟨List.getElem_mem _, ?_⟩, hnd.idxOf_getElem i hi⟩
      rwa [dAt_eq q P hi] at hp
    · rintro ⟨d, ⟨hd, hp⟩, rfl⟩
      refine ⟨idxOf_lt q P hd, idxOf_lt q P hd, ?_⟩
      rwa [dAt_idxOf q P hd]

theorem els_one (R : fcProgramRel 1) :
    els (numElems q P) (fun x => canonT (pres q P) R ![x]) =
      ((validList q P).filter (descRel1 P R)).map (validList q P).idxOf := by
  simp only [canonT_pres1]
  exact els_desc q P _

theorem els_fst (R : fcProgramRel 2) (hR : R ≠ .lt) {d₀ : Desc} (hd : d₀ ∈ validList q P) :
    els (numElems q P) (fun s => canonT (pres q P) R ![(validList q P).idxOf d₀, s]) =
      ((validList q P).filter (descRel2 P R d₀)).map (validList q P).idxOf := by
  simp only [canonT_pres2 q P R hR, idxOf_lt q P hd, decide_true, Bool.true_and,
    dAt_idxOf q P hd]
  exact els_desc q P _

theorem els_snd (R : fcProgramRel 2) (hR : R ≠ .lt) {d₀ : Desc} (hd : d₀ ∈ validList q P) :
    els (numElems q P) (fun p => canonT (pres q P) R ![p, (validList q P).idxOf d₀]) =
      ((validList q P).filter (fun d => descRel2 P R d d₀)).map (validList q P).idxOf := by
  simp only [canonT_pres2 q P R hR, idxOf_lt q P hd, decide_true, Bool.and_true,
    dAt_idxOf q P hd]
  exact els_desc q P (fun d => descRel2 P R d d₀)

omit q P in
theorem filter_single {l : List Desc} (hl : l.Nodup) {pd : Desc → Bool} {d₀ : Desc}
    (h0 : d₀ ∈ l) (h : ∀ d, pd d = true ↔ d = d₀) : l.filter pd = [d₀] := by
  have hnd : (l.filter pd).Nodup := hl.filter _
  have hmem : ∀ d, d ∈ l.filter pd ↔ d = d₀ := fun d => by
    rw [List.mem_filter, h]
    exact ⟨And.right, fun e => ⟨e ▸ h0, e⟩⟩
  generalize l.filter pd = l' at hnd hmem
  match l', hnd, hmem with
  | [], _, hmem => exact absurd ((hmem d₀).mpr rfl) (by simp)
  | a :: l'', hnd, hmem =>
    have ha : a = d₀ := (hmem a).mp List.mem_cons_self
    subst ha
    cases l'' with
    | nil => rfl
    | cons b l3 =>
      have hb : b = a := (hmem b).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hb
      simp at hnd


omit q P in
theorem map_getD_range {α β : Type*} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.length_map] at h₂
    simp [List.getElem?_eq_getElem h₂]

section Mems

variable {q P}

theorem ruleAt_mem {r : ℕ} (hr : r < P.rules.length) : ruleAt P r ∈ P.rules := by
  simp only [ruleAt, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem _

theorem atomAt_mem {r j : ℕ} (hj : j < (ruleAt P r).body.length) :
    atomAt P r j ∈ (ruleAt P r).body := by
  simp only [atomAt, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _

theorem var_mem {x : ℕ} (hx : x ∈ allVars P) : Desc.var (vIdx P x) ∈ validList q P := by
  rw [mem_validList]
  exact List.idxOf_lt_length_of_mem (List.mem_dedup.mpr hx)

theorem sym_mem {R : ℕ} (hR : R ∈ allSyms P) : Desc.sym (sIdx P R) ∈ validList q P := by
  rw [mem_validList]
  exact List.idxOf_lt_length_of_mem (List.mem_dedup.mpr hR)

theorem symAt_mem_vars {r j l x : ℕ} (hr : r < P.rules.length)
    (hj : j < (ruleAt P r).body.length) (hl : l < (atomSyms (atomAt P r j)).length)
    (h : symAt P r j l = .var x) : x ∈ allVars P := by
  have hm := atomAt_mem hj
  have hs : Sym.var x ∈ atomSyms (atomAt P r j) := by
    rw [← h]; simp only [symAt, List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
  refine atom_mem_allVars (ruleAt_mem hr) hm ?_
  cases ha : atomAt P r j with
  | eq y α =>
    rw [ha] at hs
    simp only [Atom.vars, patVars, List.mem_cons, List.mem_filterMap]
    exact Or.inr ⟨_, hs, rfl⟩
  | rel R ys =>
    rw [ha] at hs
    simpa [Atom.vars, atomSyms] using hs

theorem hpos_mem {r j : ℕ} (hr : r < P.rules.length) (hj : j < (ruleAt P r).headArgs.length) :
    Desc.hpos r j ∈ validList q P := by
  rw [mem_validList]; exact ⟨hr, hj⟩

theorem apos_mem {r j l : ℕ} (hr : r < P.rules.length) (hj : j < (ruleAt P r).body.length)
    (hl : l < (atomSyms (atomAt P r j)).length) : Desc.apos r j l ∈ validList q P := by
  rw [mem_validList]; exact ⟨hr, hj, hl⟩

theorem atom_mem {r j : ℕ} (hr : r < P.rules.length) (hj : j < (ruleAt P r).body.length) :
    Desc.atom r j ∈ validList q P := by
  rw [mem_validList]; exact ⟨hr, hj⟩

theorem rule_mem {r : ℕ} (hr : r < P.rules.length) : Desc.rule r ∈ validList q P := by
  rw [mem_validList]; exact hr

theorem decl_mem {i : ℕ} (hi : i < P.relations.length) : Desc.decl i ∈ validList q P := by
  rw [mem_validList]; exact hi

end Mems

attribute [local simp] filter_const_fun flatMap_ite_const flatMap_range_eq ite_and map_ite_nil

theorem F_univ : (validList q P).filter (descRel1 P .univ) = [.var (vIdx P P.univVar)] :=
  filter_single (nodup_validList q P) (var_mem univ_mem_allVars)
    fun d => by cases d <;> simp [descRel1]

theorem F_ans : (validList q P).filter (descRel1 P .ans) = [.sym (sIdx P P.ans)] :=
  filter_single (nodup_validList q P) (sym_mem ans_mem_allSyms)
    fun d => by cases d <;> simp [descRel1]

theorem F_decl : (validList q P).filter (descRel1 P .decl) =
    (List.range P.relations.length).map .decl := by
  simp [validList, List.filter_append, List.filter_flatMap, List.filter_map,
    Function.comp_def, descRel1]

theorem F_declSym {i : ℕ} (hi : i < P.relations.length) :
    (validList q P).filter (descRel2 P .declSym (.decl i)) = [.sym (sIdx P (declAt P i).1)] := by
  refine filter_single (nodup_validList q P) (sym_mem (decl_mem_allSyms ?_))
    fun d => by cases d <;> simp [descRel2]
  simp only [declAt, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _

theorem F_unitDecl {i : ℕ} (hi : i < P.relations.length) :
    (validList q P).filter (fun e => descRel2 P .unitOf e (.decl i)) =
      (List.range (capN q P (declAt P i).2)).map (.aunit i) := by
  simp [validList, List.filter_append, List.filter_flatMap, List.filter_map,
    Function.comp_def, descRel2, hi]

theorem F_rule : (validList q P).filter (descRel1 P .rule) =
    (List.range P.rules.length).map .rule := by
  simp [validList, List.filter_append, List.filter_flatMap, List.filter_map,
    Function.comp_def, descRel1]

theorem F_headSym {r : ℕ} (hr : r < P.rules.length) :
    (validList q P).filter (descRel2 P .headSym (.rule r)) =
      [.sym (sIdx P (ruleAt P r).headRel)] :=
  filter_single (nodup_validList q P) (sym_mem (headRel_mem_allSyms (ruleAt_mem hr)))
    fun d => by cases d <;> simp [descRel2]

theorem F_hposOf {r : ℕ} (hr : r < P.rules.length) :
    (validList q P).filter (fun d => descRel2 P .posOf d (.rule r)) =
      (List.range (ruleAt P r).headArgs.length).map (.hpos r) := by
  simp [validList, List.filter_append, List.filter_flatMap, List.filter_map,
    Function.comp_def, descRel2, hr]

theorem F_posVarH {r j : ℕ} (hr : r < P.rules.length) (hj : j < (ruleAt P r).headArgs.length) :
    (validList q P).filter (descRel2 P .posVar (.hpos r j)) =
      [.var (vIdx P ((ruleAt P r).headArgs.getD j 0))] := by
  refine filter_single (nodup_validList q P) (var_mem (head_mem_allVars (ruleAt_mem hr) ?_))
    fun d => by cases d <;> simp [descRel2]
  simp only [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _

theorem F_inBody {r : ℕ} (hr : r < P.rules.length) :
    (validList q P).filter (fun d => descRel2 P .inBody d (.rule r)) =
      (List.range (ruleAt P r).body.length).map (.atom r) := by
  simp [validList, List.filter_append, List.filter_flatMap, List.filter_map,
    Function.comp_def, descRel2, hr]

theorem F_aposOf {r j : ℕ} (hr : r < P.rules.length) (hj : j < (ruleAt P r).body.length) :
    (validList q P).filter (fun d => descRel2 P .posOf d (.atom r j)) =
      (List.range (atomSyms (atomAt P r j)).length).map (.apos r j) := by
  simp [validList, List.filter_append, List.filter_flatMap, List.filter_map,
    Function.comp_def, descRel2, hr, hj]

theorem F_unitApos {r j l : ℕ} (hr : r < P.rules.length) (hj : j < (ruleAt P r).body.length)
    (hl : l < (atomSyms (atomAt P r j)).length) :
    (validList q P).filter (fun d => descRel2 P .unitOf d (.apos r j l)) =
      (List.range (termCount q P (symAt P r j l))).map (.tunit r j l) := by
  simp [validList, List.filter_append, List.filter_flatMap, List.filter_map,
    Function.comp_def, descRel2, hr, hj, hl]

theorem F_eqLhs {r j x : ℕ} {α : List Sym} (hr : r < P.rules.length)
    (hj : j < (ruleAt P r).body.length) (h : atomAt P r j = .eq x α) :
    (validList q P).filter (descRel2 P .eqLhs (.atom r j)) = [.var (vIdx P x)] := by
  have hm := atomAt_mem hj
  rw [h] at hm
  refine filter_single (nodup_validList q P)
    (var_mem (atom_mem_allVars (ruleAt_mem hr) hm List.mem_cons_self))
    fun d => by cases d <;> simp [descRel2, h]

theorem F_atomSym {r j R : ℕ} {ys : List ℕ} (hr : r < P.rules.length)
    (hj : j < (ruleAt P r).body.length) (h : atomAt P r j = .rel R ys) :
    (validList q P).filter (descRel2 P .atomSym (.atom r j)) = [.sym (sIdx P R)] := by
  have hm := atomAt_mem hj
  rw [h] at hm
  exact filter_single (nodup_validList q P) (sym_mem (rel_mem_allSyms (ruleAt_mem hr) hm))
    fun d => by cases d <;> simp [descRel2, h]

theorem F_posVarA {r j l x : ℕ} (hr : r < P.rules.length)
    (hj : j < (ruleAt P r).body.length) (hl : l < (atomSyms (atomAt P r j)).length)
    (h : symAt P r j l = .var x) :
    (validList q P).filter (descRel2 P .posVar (.apos r j l)) = [.var (vIdx P x)] :=
  filter_single (nodup_validList q P) (var_mem (symAt_mem_vars hr hj hl h))
    fun d => by cases d <;> simp [descRel2, h]

theorem F_posVarA_term {r j l a : ℕ} (h : symAt P r j l = .term a) :
    (validList q P).filter (descRel2 P .posVar (.apos r j l)) = [] :=
  List.filter_eq_nil_iff.mpr fun d _ => by cases d <;> simp [descRel2, h]

theorem readVar_hpos {r j : ℕ} (hr : r < P.rules.length)
    (hj : j < (ruleAt P r).headArgs.length) :
    readVar (numElems q P) (canonT (pres q P)) ((validList q P).idxOf (.hpos r j)) =
      ρv q P ((ruleAt P r).headArgs.getD j 0) := by
  simp only [readVar, first]
  rw [els_fst q P fcpPosVar (by decide) (hpos_mem hr hj), F_posVarH q P hr hj]
  rfl

theorem readVar_apos {r j l x : ℕ} (hr : r < P.rules.length)
    (hj : j < (ruleAt P r).body.length) (hl : l < (atomSyms (atomAt P r j)).length)
    (h : symAt P r j l = .var x) :
    readVar (numElems q P) (canonT (pres q P)) ((validList q P).idxOf (.apos r j l)) = ρv q P x := by
  simp only [readVar, first]
  rw [els_fst q P fcpPosVar (by decide) (apos_mem hr hj hl), F_posVarA q P hr hj hl h]
  rfl

theorem readSym_apos {r j l : ℕ} (hr : r < P.rules.length)
    (hj : j < (ruleAt P r).body.length) (hl : l < (atomSyms (atomAt P r j)).length) :
    readSym (numElems q P) (canonT (pres q P)) ((validList q P).idxOf (.apos r j l)) =
      mapSym (ρv q P) (capN q P) (symAt P r j l) := by
  cases h : symAt P r j l with
  | var x =>
    simp only [readSym]
    rw [els_fst q P fcpPosVar (by decide) (apos_mem hr hj hl), F_posVarA q P hr hj hl h]
    simp only [List.map_cons, List.map_nil, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      mapSym]
    rw [readVar_apos q P hr hj hl h]
  | term a =>
    simp only [readSym, cnt]
    rw [els_fst q P fcpPosVar (by decide) (apos_mem hr hj hl), F_posVarA_term q P h,
      els_snd q P fcpUnitOf (by decide) (apos_mem hr hj hl), F_unitApos q P hr hj hl]
    simp [mapSym, h, termCount]

theorem readAtom_at {r j : ℕ} (hr : r < P.rules.length) (hj : j < (ruleAt P r).body.length) :
    readAtom (numElems q P) (canonT (pres q P)) ((validList q P).idxOf (.atom r j)) =
      mapAtom (ρv q P) (ρs q P) (capN q P) (atomAt P r j) := by
  have hel := els_snd q P fcpPosOf (by decide) (atom_mem hr hj)
  rw [F_aposOf q P hr hj] at hel
  have hkind : canonT (pres q P) fcpEqAtom ![(validList q P).idxOf (.atom r j)] =
      isEqAtom (atomAt P r j) := by
    rw [canonT_pres1, decide_eq_true (idxOf_lt q P (atom_mem hr hj)), Bool.true_and,
      dAt_idxOf q P (atom_mem hr hj)]
    rfl
  simp only [readAtom, hkind, first]
  rw [hel, List.map_map, List.map_map]
  cases h : atomAt P r j with
  | eq x α =>
    simp only [isEqAtom, ite_true, mapAtom]
    rw [els_fst q P fcpEqLhs (by decide) (atom_mem hr hj), F_eqLhs q P hr hj h]
    congr 1
    rw [← map_getD_range α (.term 0)]
    refine List.map_congr_left fun l hl => ?_
    have hl' : l < (atomSyms (atomAt P r j)).length := by
      rw [h]; simpa [atomSyms] using hl
    have := readSym_apos q P hr hj hl'
    simp only [symAt, h, atomSyms] at this
    simpa [h, atomSyms] using this
  | rel R ys =>
    simp only [isEqAtom, Bool.false_eq_true, ite_false, mapAtom]
    rw [els_fst q P fcpAtomSym (by decide) (atom_mem hr hj), F_atomSym q P hr hj h]
    congr 1
    rw [← map_getD_range ys 0]
    have hlen : (atomSyms (Atom.rel R ys)).length = ys.length := by simp [atomSyms]
    rw [hlen, List.map_map, List.map_map]
    refine List.map_congr_left fun l hl => ?_
    have hl0 : l < ys.length := List.mem_range.mp hl
    have hl' : l < (atomSyms (atomAt P r j)).length := by rw [h, hlen]; exact hl0
    have hs : symAt P r j l = .var (ys.getD l 0) := by
      simp [symAt, h, atomSyms, List.getElem?_eq_getElem hl0]
    exact readVar_apos q P hr hj hl' hs

theorem readRule_at {r : ℕ} (hr : r < P.rules.length) :
    readRule (numElems q P) (canonT (pres q P)) ((validList q P).idxOf (.rule r)) =
      mapRule (ρv q P) (ρs q P) (capN q P) (ruleAt P r) := by
  simp only [readRule, first, mapRule]
  rw [els_fst q P fcpHeadSym (by decide) (rule_mem hr), F_headSym q P hr,
    els_snd q P fcpPosOf (by decide) (rule_mem hr), F_hposOf q P hr,
    els_snd q P fcpInBody (by decide) (rule_mem hr), F_inBody q P hr]
  simp only [List.map_cons, List.map_nil, List.headD_cons, List.map_map]
  congr 1
  · rw [← map_getD_range (ruleAt P r).headArgs 0]
    exact List.map_congr_left fun j hj => readVar_hpos q P hr (List.mem_range.mp hj)
  · rw [← map_getD_range (ruleAt P r).body (.rel 0 [])]
    exact List.map_congr_left fun j hj => readAtom_at q P hr (List.mem_range.mp hj)

/-- **The program read off the encoding of `P`** is `P` with its variables and relation
symbols renamed and its unary numbers capped. -/
theorem read_pres : read (pres q P) = mapProg (ρv q P) (ρs q P) (capN q P) P := by
  have hc : (pres q P).card = numElems q P := rfl
  simp only [read, isOrd_pres, ite_true, readN, first, cnt, mapProg, hc]
  rw [els_one q P fcpUniv, F_univ q P, els_one q P fcpAns, F_ans q P, els_one q P fcpDecl,
    F_decl q P, els_one q P fcpRule, F_rule q P]
  simp only [List.map_cons, List.map_nil, List.headD_cons, List.map_map]
  congr 1
  · rw [← map_getD_range P.relations (0, 0)]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    simp only [Function.comp_apply]
    rw [els_fst q P fcpDeclSym (by decide) (decl_mem hi'), F_declSym q P hi',
      els_snd q P fcpUnitOf (by decide) (decl_mem hi'), F_unitDecl q P hi']
    simp [declAt, ρs]
  · rw [← map_getD_range P.rules defaultRule]
    exact List.map_congr_left fun r hr => readRule_at q P (List.mem_range.mp hr)


/-! ### The renaming hypotheses hold for the encoding -/

omit q P in
theorem numSize_pos (n : ℕ) : 1 ≤ numSize n := le_max_left _ _

omit q P in
theorem length_le_sum_numSize (l : List ℕ) : l.length ≤ (l.map numSize).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := numSize_pos x; omega

theorem ruleSize_lt_size {ρ : Rule} (hρ : ρ ∈ P.rules) : Rule.size ρ < Problem.size P := by
  have h1 : Rule.size ρ ≤ (P.rules.map Rule.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hρ)
  simp only [Problem.size]
  omega

theorem headLen_lt {ρ : Rule} (hρ : ρ ∈ P.rules) : ρ.headArgs.length < Problem.size P := by
  have h1 := ruleSize_lt_size P hρ
  have h2 := length_le_sum_numSize ρ.headArgs
  simp only [Rule.size] at h1
  omega

theorem relLen_lt {ρ : Rule} (hρ : ρ ∈ P.rules) {R : ℕ} {ys : List ℕ}
    (h : Atom.rel R ys ∈ ρ.body) : ys.length < Problem.size P := by
  have h1 := ruleSize_lt_size P hρ
  have h2 : Atom.size (.rel R ys) ≤ (ρ.body.map Atom.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  have h3 := length_le_sum_numSize ys
  simp only [Rule.size] at h1
  simp only [Atom.size] at h2
  omega

theorem size_pos : 0 < Problem.size P := by
  simp only [Problem.size]; omega

omit q P in
theorem idxOf_inj_of_mem {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hx),
    ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)]
  simp only [h]

omit q P in
theorem idxOf_inj_of_mem' {l : List Desc} {x y : Desc} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hx),
    ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)]
  simp only [h]

theorem renOK : RenOK q.alphabetSize P (ρv q P) (ρs q P) (capN q P) (bound q P) where
  injV x hx y hy h := by
    have := idxOf_inj_of_mem' (var_mem (q := q) hx) (var_mem (q := q) hy) h
    simp only [Desc.var.injEq] at this
    exact idxOf_inj_of_mem (List.mem_dedup.mpr hx) (List.mem_dedup.mpr hy) this
  injS x hx y hy h := by
    have := idxOf_inj_of_mem' (sym_mem (q := q) hx) (sym_mem (q := q) hy) h
    simp only [Desc.sym.injEq] at this
    exact idxOf_inj_of_mem (List.mem_dedup.mpr hx) (List.mem_dedup.mpr hy) this
  pos := by have := size_pos P; simp only [bound]; omega
  headLen ρ hρ := by have := headLen_lt P hρ; simp only [bound]; omega
  relLen ρ hρ R ys h := by have := relLen_lt P hρ h; simp only [bound]; omega
  capEq a n hn := by simp only [capN]; omega
  capLt a ha := by simp only [capN, bound] at *; omega
  capLt' a ha := by simp only [capN, bound] at *; omega

/-- The program read off the encoding of `P` is a yes-instance exactly when `P` is. -/
theorem isYes_read_pres : IsYes q (read (pres q P)) ↔ IsYes q P := by
  rw [read_pres]
  exact isYes_map (renOK q P)

end Read
/-! ## Size bounds -/

theorem sum_range_getD {α : Type*} (l : List α) (d : α) (f : α → ℕ) :
    ((List.range l.length).map (fun i => f (l[i]?.getD d))).sum = (l.map f).sum := by
  rw [← map_getD_range l d f]
  simp [List.getD_eq_getElem?_getD]

theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    numSize x ≤ l.foldr (fun x m => max (numSize x) m) 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem le_maxBits {P : Program} {x : ℕ} (hx : x ∈ allVars P ++ allSyms P) :
    numSize x ≤ maxBits P := le_foldr_max hx

section Sizes
variable (q : Param) (P : Program)

/-- The number of symbols of the atoms of a rule. -/
def nSyms (ρ : Rule) : ℕ := (ρ.body.map fun a => (atomSyms a).length).sum

/-- The number of letter units of the atoms of a rule. -/
def nTerm (ρ : Rule) : ℕ := (ρ.body.map fun a => ((atomSyms a).map (termCount q P)).sum).sum

theorem numElems_eq : numElems q P =
    (varList P).length + (symList P).length + maxBits P + P.relations.length +
      (P.relations.map fun p => capN q P p.2).sum + P.rules.length +
      (P.rules.map fun ρ => ρ.body.length).sum + (P.rules.map fun ρ => ρ.headArgs.length).sum +
      (P.rules.map nSyms).sum + (P.rules.map (nTerm q P)).sum := by
  simp only [numElems, validList, List.length_append, List.length_flatMap, List.length_map,
    List.length_range, ruleAt, atomAt, symAt, declAt, List.getD_eq_getElem?_getD]
  simp only [sum_range_getD _ _ (fun a => (atomSyms a).length),
    sum_range_getD _ _ (fun a => termCount q P a),
    sum_range_getD _ _ (fun a => ((atomSyms a).map (termCount q P)).sum)]
  simp only [sum_range_getD _ _ (fun p : ℕ × ℕ => capN q P p.2),
    sum_range_getD _ _ (fun ρ : Rule => ρ.body.length),
    sum_range_getD _ _ (fun ρ : Rule => ρ.headArgs.length),
    sum_range_getD _ _ (fun ρ : Rule => (ρ.body.map fun a => (atomSyms a).length).sum),
    sum_range_getD _ _
      (fun ρ : Rule => (ρ.body.map fun a => ((atomSyms a).map (termCount q P)).sum).sum)]
  rfl


omit q P in
theorem numSize_le_succ (c : ℕ) : numSize c ≤ c + 1 := by
  have : Nat.size c ≤ c := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold numSize; omega

theorem numSize_le_capN {c : ℕ} (h : numSize c ≤ bound q P) : numSize c ≤ 1 + capN q P c := by
  have := numSize_le_succ c
  simp only [capN]; omega

omit q P in
theorem sum_mono {α : Type*} {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

omit q P in
theorem sum_const_mul {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem rule_le_size {ρ : Rule} (hρ : ρ ∈ P.rules) : Rule.size ρ ≤ Problem.size P :=
  (ruleSize_lt_size P hρ).le

omit q P in
theorem atom_le_rule {ρ : Rule} {φ : Atom} (hφ : φ ∈ ρ.body) : Atom.size φ ≤ Rule.size ρ := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Atom.size) hφ)
  simp only [Rule.size]; omega

theorem size_le_bound : Problem.size P ≤ bound q P := by simp only [bound]; omega

theorem term_numSize_le {ρ : Rule} (hρ : ρ ∈ P.rules) {φ : Atom} (hφ : φ ∈ ρ.body) {c : ℕ}
    (hc : Sym.term c ∈ atomSyms φ) : numSize c ≤ bound q P := by
  refine le_trans ?_ ((atom_le_rule hφ).trans ((rule_le_size P hρ).trans (size_le_bound q P)))
  cases φ with
  | rel R ys => simp [atomSyms] at hc
  | eq x α =>
    simp only [atomSyms] at hc
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Sym.size) hc)
    simp only [Atom.size, Sym.size] at this ⊢
    omega

theorem name_le_maxBits_vars {ρ : Rule} (hρ : ρ ∈ P.rules) {φ : Atom} (hφ : φ ∈ ρ.body)
    {x : ℕ} (hx : x ∈ φ.vars) : numSize x ≤ maxBits P :=
  le_maxBits (List.mem_append_left _ (atom_mem_allVars hρ hφ hx))

/-- The size of an atom, bounded by its elements. -/
theorem atom_size_le {ρ : Rule} (hρ : ρ ∈ P.rules) {φ : Atom} (hφ : φ ∈ ρ.body) :
    Atom.size φ ≤ (maxBits P + 2) * (1 + (atomSyms φ).length) +
      ((atomSyms φ).map (termCount q P)).sum := by
  cases φ with
  | eq x α =>
    have hx : numSize x ≤ maxBits P := name_le_maxBits_vars P hρ hφ List.mem_cons_self
    have hs : ∀ s ∈ α, Sym.size s ≤ (maxBits P + 2) + termCount q P s := by
      intro s hs
      cases s with
      | var y =>
        have : numSize y ≤ maxBits P := name_le_maxBits_vars P hρ hφ
          (List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, hs, rfl⟩))
        simp only [Sym.size, termCount]; omega
      | term c =>
        have := numSize_le_capN q P (term_numSize_le q P hρ hφ (c := c) hs)
        simp only [Sym.size, termCount]; omega
    have := sum_mono hs
    rw [List.sum_map_add, sum_const_mul] at this
    simp only [Atom.size, atomSyms]
    nlinarith
  | rel R ys =>
    have hR : numSize R ≤ maxBits P :=
      le_maxBits (List.mem_append_right _ (rel_mem_allSyms hρ hφ))
    have hs : ∀ y ∈ ys, numSize y ≤ maxBits P := fun y hy => name_le_maxBits_vars P hρ hφ hy
    have := sum_mono hs
    rw [sum_const_mul] at this
    have h0 : ((ys.map Sym.var).map (termCount q P)).sum = 0 := by
      simp [List.map_map, Function.comp_def, termCount]
    simp only [Atom.size, atomSyms, List.length_map, h0]
    nlinarith

omit q in
theorem atom_one_le {φ : Atom} : 1 + (atomSyms φ).length ≤ Atom.size φ := by
  cases φ with
  | eq x α =>
    have : ∀ s ∈ α, 1 ≤ Sym.size s := fun s _ => by cases s <;> simp [Sym.size]
    have := sum_mono this
    rw [sum_const_mul] at this
    simp only [Atom.size, atomSyms]; omega
  | rel R ys =>
    have := length_le_sum_numSize ys
    simp only [Atom.size, atomSyms, List.length_map]; omega

omit P in
theorem termCount_sum_le (P : Program) (l : List Sym) :
    (l.map (termCount q P)).sum ≤ bound q P * l.length := by
  have : ∀ s ∈ l, termCount q P s ≤ bound q P := fun s _ => by
    cases s <;> simp [termCount, capN]
  have := sum_mono this
  rwa [sum_const_mul] at this

/-- The size of a rule, bounded by its elements. -/
theorem rule_size_le {ρ : Rule} (hρ : ρ ∈ P.rules) :
    Rule.size ρ ≤ (maxBits P + 2) * (1 + ρ.headArgs.length + ρ.body.length + nSyms ρ) +
      nTerm q P ρ := by
  have hh : numSize ρ.headRel ≤ maxBits P :=
    le_maxBits (List.mem_append_right _ (headRel_mem_allSyms hρ))
  have ha : ∀ x ∈ ρ.headArgs, numSize x ≤ maxBits P := fun x hx =>
    le_maxBits (List.mem_append_left _ (head_mem_allVars hρ hx))
  have h1 := sum_mono ha
  rw [sum_const_mul] at h1
  have h2 := sum_mono fun φ hφ => atom_size_le q P hρ (φ := φ) hφ
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_add, sum_const_mul] at h2
  simp only [Rule.size, nSyms, nTerm]
  nlinarith

theorem rule_one_le (ρ : Rule) :
    1 + ρ.headArgs.length + ρ.body.length + nSyms ρ ≤ Rule.size ρ := by
  have h1 := length_le_sum_numSize ρ.headArgs
  have h2 := sum_mono fun φ (_ : φ ∈ ρ.body) => atom_one_le (φ := φ)
  rw [List.sum_map_add, sum_const_mul] at h2
  simp only [Rule.size, nSyms]
  omega


theorem rules_sum_le : (P.rules.map Rule.size).sum ≤ Problem.size P := by
  simp only [Problem.size]; omega

theorem decls_sum_le :
    (P.relations.map fun p => numSize p.1 + numSize p.2).sum ≤ Problem.size P := by
  simp only [Problem.size]; omega

theorem decl_numSize_le {p : ℕ × ℕ} (hp : p ∈ P.relations) :
    numSize p.1 + numSize p.2 ≤ Problem.size P :=
  (List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : ℕ × ℕ => numSize p.1 + numSize p.2)
    hp)).trans (decls_sum_le P)

omit q P in
theorem patVars_length_le (α : List Sym) : (patVars α).length ≤ α.length :=
  List.length_filterMap_le _ _

omit q in
theorem atomVars_le (φ : Atom) : φ.vars.length ≤ Atom.size φ := by
  have h1 := atom_one_le (φ := φ)
  cases φ with
  | eq x α =>
    have h2 := patVars_length_le α
    simp only [atomSyms] at h1
    simp only [Atom.vars, List.length_cons]
    omega
  | rel R ys => simp only [Atom.vars, atomSyms, List.length_map] at h1 ⊢; omega

theorem allVars_le : (allVars P).length ≤ Problem.size P := by
  have h : ∀ ρ ∈ P.rules, (ruleVarOcc ρ).length ≤ Rule.size ρ := by
    intro ρ _
    have h1 := length_le_sum_numSize ρ.headArgs
    have h2 := sum_mono fun φ (_ : φ ∈ ρ.body) => atomVars_le φ
    simp only [ruleVarOcc, List.length_append, List.length_flatMap, Rule.size]
    omega
  have := sum_mono h
  have h3 := numSize_pos P.univVar
  simp only [allVars, List.length_cons, List.length_flatMap]
  have := rules_sum_le P
  simp only [Problem.size] at this ⊢
  omega

theorem allSyms_le : (allSyms P).length ≤ Problem.size P := by
  have h : ∀ ρ ∈ P.rules, (ruleSymOcc ρ).length ≤ Rule.size ρ := by
    intro ρ _
    have h1 : ∀ φ ∈ ρ.body, (atomSymOcc φ).length ≤ 1 := fun φ _ => by
      cases φ <;> simp [atomSymOcc]
    have h2 := sum_mono h1
    rw [sum_const_mul] at h2
    have := rule_one_le ρ
    simp only [ruleSymOcc, List.length_cons, List.length_flatMap]
    omega
  have h4 := sum_mono h
  have h5 : ∀ p ∈ P.relations, 1 ≤ numSize p.1 + numSize p.2 := fun p _ => by
    have := numSize_pos p.1; omega
  have h6 := sum_mono h5
  rw [sum_const_mul] at h6
  have := numSize_pos P.ans
  simp only [allSyms, List.length_cons, List.length_append, List.length_map,
    List.length_flatMap]
  simp only [Problem.size]
  omega

theorem names_le {x : ℕ} (hx : x ∈ allVars P ++ allSyms P) : numSize x ≤ Problem.size P := by
  rcases List.mem_append.mp hx with hx | hx
  · simp only [allVars, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨ρ, hρ, hx⟩
    · simp only [Problem.size]; omega
    · refine le_trans ?_ (rule_le_size P hρ)
      simp only [ruleVarOcc, List.mem_append, List.mem_flatMap] at hx
      rcases hx with hx | ⟨φ, hφ, hx⟩
      · have := List.le_sum_of_mem (List.mem_map_of_mem (f := numSize) hx)
        simp only [Rule.size]; omega
      · refine le_trans ?_ (atom_le_rule hφ)
        cases φ with
        | eq y α =>
          simp only [Atom.vars, List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp only [Atom.size]; omega
          · obtain ⟨s, hs, hse⟩ := List.mem_filterMap.mp hx
            cases s with
            | term c => simp at hse
            | var z =>
              simp only [Option.some.injEq] at hse
              subst hse
              have := List.le_sum_of_mem (List.mem_map_of_mem (f := Sym.size) hs)
              simp only [Atom.size, Sym.size] at this ⊢; omega
        | rel R ys =>
          simp only [Atom.vars] at hx
          have := List.le_sum_of_mem (List.mem_map_of_mem (f := numSize) hx)
          simp only [Atom.size]; omega
  · simp only [allSyms, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨p, hp, rfl⟩ | ⟨ρ, hρ, hx⟩
    · simp only [Problem.size]; omega
    · have := decl_numSize_le P hp; omega
    · refine le_trans ?_ (rule_le_size P hρ)
      simp only [ruleSymOcc, List.mem_cons, List.mem_flatMap] at hx
      rcases hx with rfl | ⟨φ, hφ, hx⟩
      · simp only [Rule.size]; omega
      · refine le_trans ?_ (atom_le_rule hφ)
        cases φ with
        | eq y α => simp [atomSymOcc] at hx
        | rel R ys =>
          simp only [atomSymOcc, List.mem_singleton] at hx
          subst hx
          simp only [Atom.size]; omega

omit q P in
theorem foldr_max_le {l : List ℕ} {K : ℕ} (h : ∀ x ∈ l, numSize x ≤ K) :
    l.foldr (fun x m => max (numSize x) m) 0 ≤ K := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem maxBits_le : maxBits P ≤ Problem.size P :=
  foldr_max_le fun _ hx => names_le P hx

/-- No compression: the size of a program is bounded by the number of elements of its
encoding. -/
theorem size_le_numElems : Problem.size P ≤ 4 * (numElems q P + 1) ^ 2 := by
  have hN := numElems_eq q P
  have hu : numSize P.univVar ≤ maxBits P := le_maxBits (List.mem_append_left _ univ_mem_allVars)
  have ha : numSize P.ans ≤ maxBits P := le_maxBits (List.mem_append_right _ ans_mem_allSyms)
  have hd : ∀ p ∈ P.relations, numSize p.1 + numSize p.2 ≤ (maxBits P + 1) + capN q P p.2 := by
    intro p hp
    have h1 : numSize p.1 ≤ maxBits P := le_maxBits (List.mem_append_right _ (decl_mem_allSyms hp))
    have h2 := numSize_le_capN q P (c := p.2)
      (((decl_numSize_le P hp).trans' (by omega)).trans (size_le_bound q P))
    omega
  have hD : (P.relations.map fun p => numSize p.1 + numSize p.2).sum ≤
      (maxBits P + 1) * P.relations.length + (P.relations.map fun p => capN q P p.2).sum :=
    calc _ ≤ (P.relations.map fun p => (maxBits P + 1) + capN q P p.2).sum := sum_mono hd
      _ = _ := by rw [List.sum_map_add, sum_const_mul]
  have hR := sum_mono fun ρ hρ => rule_size_le q P (ρ := ρ) hρ
  simp only [List.sum_map_add, List.sum_map_mul_left, sum_const_mul] at hR
  set M := maxBits P
  set N := numElems q P
  set D := P.relations.length
  set C := (P.relations.map fun p => capN q P p.2).sum
  set A := 1 * P.rules.length + (P.rules.map fun i => i.headArgs.length).sum +
    (P.rules.map fun i => i.body.length).sum + (P.rules.map nSyms).sum
  set T := (P.rules.map (nTerm q P)).sum
  have hM : M ≤ N := by rw [hN]; omega
  have hNA : D + C + A + T + 2 ≤ N + 2 := by rw [hN]; omega
  have key : Problem.size P ≤ (M + 2) * (N + 2) := by
    have e1 : (M + 2) * (D + C + A + T + 2) ≤ (M + 2) * (N + 2) := Nat.mul_le_mul_left _ hNA
    have e2 : Problem.size P ≤ 1 + M + ((M + 1) * D + C) + M + ((M + 2) * A + T) := by
      simp only [Problem.size]; omega
    nlinarith
  calc Problem.size P ≤ (M + 2) * (N + 2) := key
    _ ≤ (N + 2) * (N + 2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 4 * (N + 1) ^ 2 := by nlinarith

/-- No padding: the number of elements of the encoding is bounded by the size of the
program. -/
theorem numElems_le_size :
    numElems q P ≤ (2 * q.alphabetSize + 7) * (Problem.size P + 1) ^ 2 := by
  have hN := numElems_eq q P
  have hV : (varList P).length ≤ Problem.size P :=
    (List.dedup_sublist _).length_le.trans (allVars_le P)
  have hS : (symList P).length ≤ Problem.size P :=
    (List.dedup_sublist _).length_le.trans (allSyms_le P)
  have hM := maxBits_le P
  have hD1 : ∀ p ∈ P.relations, 1 ≤ numSize p.1 + numSize p.2 := fun p _ => by
    have := numSize_pos p.1; omega
  have hD := sum_mono hD1
  rw [sum_const_mul] at hD
  have hDs := decls_sum_le P
  have hC : (P.relations.map fun p => capN q P p.2).sum ≤ bound q P * P.relations.length := by
    have := sum_mono fun p (_ : p ∈ P.relations) => (min_le_right p.2 (bound q P) :
      capN q P p.2 ≤ bound q P)
    rwa [sum_const_mul] at this
  have hR := sum_mono fun ρ (_ : ρ ∈ P.rules) => rule_one_le ρ
  simp only [List.sum_map_add, sum_const_mul] at hR
  have hRs := rules_sum_le P
  have hT : (P.rules.map (nTerm q P)).sum ≤ bound q P * (P.rules.map nSyms).sum := by
    rw [← List.sum_map_mul_left]
    refine sum_mono fun ρ _ => ?_
    simp only [nTerm, nSyms]
    rw [← List.sum_map_mul_left]
    exact sum_mono fun φ _ => termCount_sum_le q P _
  have hB : bound q P = Problem.size P + q.alphabetSize := rfl
  rw [hN]
  set s := Problem.size P
  set k := q.alphabetSize
  have e1 : bound q P * P.relations.length ≤ (s + k) * s := by
    rw [hB]; exact Nat.mul_le_mul_left _ (by omega)
  have e2 : bound q P * (P.rules.map nSyms).sum ≤ (s + k) * s := by
    rw [hB]; exact Nat.mul_le_mul_left _ (by omega)
  have e3 : 5 * s + 2 * ((s + k) * s) ≤ (2 * k + 7) * (s + 1) ^ 2 := by
    have r1 : (2 * k + 7) * (s + 1) ^ 2 = 2 * (k * s * s) + 4 * (k * s) + 2 * k + 7 * (s * s) +
        14 * s + 7 := by ring
    have r2 : 2 * ((s + k) * s) = 2 * (s * s) + 2 * (k * s) := by ring
    rw [r1, r2]
    have := Nat.zero_le (k * s * s)
    omega
  omega

end Sizes
/-! ## The encoding -/

/-- **The encoding** of a program: the structure on `Fin (numElems q P)` whose relations are
computed by `encRel`. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ P := Fin (numElems q P)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool P {_} R x := encRel q P R x
  card_le := ⟨2 * q.alphabetSize + 7, 2, fun P => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact numElems_le_size q P⟩
  le_card := ⟨4, 2, fun P => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact size_le_numElems q P⟩

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ## The well-formedness sentence -/

/-- The nine sorts of elements. -/
def sortRel : Fin 9 → Language.fcProgram.Relations 1 :=
  ![fcpVar, fcpSym, fcpBitPos, fcpDecl, fcpUnit, fcpRule, fcpEqAtom, fcpRelAtom, fcpPos]

/-- The sort of a kind of element. -/
def sortOf (P : Program) : Desc → Fin 9
  | .var _ => 0
  | .sym _ => 1
  | .bit _ => 2
  | .decl _ => 3
  | .aunit _ _ => 4
  | .tunit _ _ _ _ => 4
  | .rule _ => 5
  | .atom r j => if isEqAtom (atomAt P r j) then 6 else 7
  | .hpos _ _ => 8
  | .apos _ _ _ => 8

theorem descRel1_sortRel (P : Program) (i : Fin 9) (d : Desc) :
    descRel1 P (sortRel i) d = decide (sortOf P d = i) := by
  cases d <;> fin_cases i <;> simp [sortRel, sortOf, descRel1] <;> split <;> simp_all

section Enc

variable {q : Param} {P : Program}

/-- The index of an element of the encoding. -/
def ix (a : (encoding q).Univ P) : ℕ := Fin.val (n := numElems q P) a

theorem ix_lt (a : (encoding q).Univ P) : ix a < numElems q P := Fin.isLt (n := numElems q P) a

theorem ix_inj {a b : (encoding q).Univ P} (h : ix a = ix b) : a = b :=
  Fin.ext (n := numElems q P) h

/-- The element of a given index. -/
def ofIx (i : ℕ) (h : i < numElems q P) : (encoding q).Univ P := (⟨i, h⟩ : Fin (numElems q P))

@[simp] theorem ix_ofIx (i : ℕ) (h : i < numElems q P) : ix (ofIx (q := q) i h) = i := rfl

theorem enc_rel1 (R : Language.fcProgram.Relations 1) (a : (encoding q).Univ P) :
    RelMap R ![a] ↔ descRel1 P R (dAt q P (ix a)) = true := by
  cases R <;> exact Iff.rfl

theorem enc_rel2 (R : Language.fcProgram.Relations 2) (hR : R ≠ fcpLt)
    (a b : (encoding q).Univ P) :
    RelMap R ![a, b] ↔ descRel2 P R (dAt q P (ix a)) (dAt q P (ix b)) = true := by
  cases R <;> first | exact Iff.rfl | exact absurd rfl hR

theorem enc_lt (a b : (encoding q).Univ P) : RelMap fcpLt ![a, b] ↔ ix a < ix b := by
  show decide _ = true ↔ _
  simp only [decide_eq_true_eq]
  rfl

@[simp] theorem enc_relBool1 (R : Language.fcProgram.Relations 1) (a : (encoding q).Univ P) :
    (encoding q).relBool P R ![a] = descRel1 P R (dAt q P (ix a)) := by
  cases R <;> rfl

@[simp] theorem enc_relBool2 (R : Language.fcProgram.Relations 2) (hR : R ≠ fcpLt)
    (a b : (encoding q).Univ P) :
    (encoding q).relBool P R ![a, b] = descRel2 P R (dAt q P (ix a)) (dAt q P (ix b)) := by
  cases R <;> first | rfl | exact absurd rfl hR

@[simp] theorem enc_relBool_lt (a b : (encoding q).Univ P) :
    (encoding q).relBool P fcpLt ![a, b] = decide (ix a < ix b) := rfl

theorem dAt_mem_ix (a : (encoding q).Univ P) : dAt q P (ix a) ∈ validList q P := by
  rw [dAt_eq q P (ix_lt a)]; exact List.getElem_mem _

theorem eq_of_dAt {a b : (encoding q).Univ P} (h : dAt q P (ix a) = dAt q P (ix b)) : a = b := by
  rw [dAt_eq q P (ix_lt a), dAt_eq q P (ix_lt b)] at h
  exact ix_inj ((nodup_validList q P).getElem_inj_iff.mp h)

theorem exists_ix {d : Desc} (hd : d ∈ validList q P) :
    ∃ a : (encoding q).Univ P, dAt q P (ix a) = d :=
  ⟨ofIx _ (idxOf_lt q P hd), by rw [ix_ofIx, dAt_idxOf q P hd]⟩

theorem enc_unique {pd : Desc → Bool} {d' : Desc} (hd' : d' ∈ validList q P)
    (h : ∀ e ∈ validList q P, pd e = true ↔ e = d') :
    ∃ b : (encoding q).Univ P, pd (dAt q P (ix b)) = true ∧
      ∀ c : (encoding q).Univ P, pd (dAt q P (ix c)) = true → c = b := by
  obtain ⟨b, hb⟩ := exists_ix (q := q) hd'
  refine ⟨b, (h _ (dAt_mem_ix b)).mpr hb, fun c hc => eq_of_dAt ?_⟩
  rw [hb]
  exact (h _ (dAt_mem_ix c)).mp hc

end Enc

/-- `lt` is a strict linear order. -/
noncomputable def wfOrder : Language.fcProgram.Sentence :=
  fo% (∀ x, ¬ fcpLt(x, x)) ∧ (∀ x, ∀ y, ∀ z, fcpLt(x, y) ∧ fcpLt(y, z) → fcpLt(x, z)) ∧
    (∀ x, ∀ y, x ≐ y ∨ fcpLt(x, y) ∨ fcpLt(y, x))

/-- Every element has exactly one sort. -/
noncomputable def wfSorts : Language.fcProgram.Sentence :=
  fo% ∀ x, (⋁ i : Fin 9, (sortRel i)(x)) ∧
    (⋀ p : {p : Fin 9 × Fin 9 // p.1 < p.2}, ¬ ((sortRel p.1.1)(x) ∧ (sortRel p.1.2)(x)))

/-- There is exactly one universe variable, a variable, and exactly one output symbol, a
relation symbol. -/
noncomputable def wfMarks : Language.fcProgram.Sentence :=
  fo% (∃ x, fcpUniv(x) ∧ ∀ y, fcpUniv(y) → y ≐ x) ∧ (∀ x, fcpUniv(x) → fcpVar(x)) ∧
    (∃ x, fcpAns(x) ∧ ∀ y, fcpAns(y) → y ≐ x) ∧ (∀ x, fcpAns(x) → fcpSym(x))

/-- The binary relations relate elements of the right sorts. -/
noncomputable def wfTyping : Language.fcProgram.Sentence :=
  fo% (∀ x, ∀ y, fcpBit(x, y) → (fcpVar(x) ∨ fcpSym(x)) ∧ fcpBitPos(y)) ∧
    (∀ x, ∀ y, fcpDeclSym(x, y) → fcpDecl(x) ∧ fcpSym(y)) ∧
    (∀ x, ∀ y, fcpUnitOf(x, y) → fcpUnit(x) ∧ (fcpDecl(y) ∨ fcpPos(y))) ∧
    (∀ x, ∀ y, fcpHeadSym(x, y) → fcpRule(x) ∧ fcpSym(y)) ∧
    (∀ x, ∀ y, fcpInBody(x, y) → (fcpEqAtom(x) ∨ fcpRelAtom(x)) ∧ fcpRule(y)) ∧
    (∀ x, ∀ y, fcpEqLhs(x, y) → fcpEqAtom(x) ∧ fcpVar(y)) ∧
    (∀ x, ∀ y, fcpAtomSym(x, y) → fcpRelAtom(x) ∧ fcpSym(y)) ∧
    (∀ x, ∀ y, fcpPosOf(x, y) → fcpPos(x) ∧ (fcpRule(y) ∨ fcpEqAtom(y) ∨ fcpRelAtom(y))) ∧
    (∀ x, ∀ y, fcpPosVar(x, y) → fcpPos(x) ∧ fcpVar(y))

/-- The links that must exist and be unique: the symbol of a declaration, the owner of a
unit, the head symbol of a rule, the rule of an atom, the left-hand side of a pattern
equation, the symbol of a relation atom, the owner of a position. -/
noncomputable def wfFunctional : Language.fcProgram.Sentence :=
  fo% (∀ x, fcpDecl(x) → ∃ y, fcpDeclSym(x, y) ∧ ∀ z, fcpDeclSym(x, z) → z ≐ y) ∧
    (∀ x, fcpUnit(x) → ∃ y, fcpUnitOf(x, y) ∧ ∀ z, fcpUnitOf(x, z) → z ≐ y) ∧
    (∀ x, fcpRule(x) → ∃ y, fcpHeadSym(x, y) ∧ ∀ z, fcpHeadSym(x, z) → z ≐ y) ∧
    (∀ x, fcpEqAtom(x) ∨ fcpRelAtom(x) → ∃ y, fcpInBody(x, y) ∧ ∀ z, fcpInBody(x, z) → z ≐ y) ∧
    (∀ x, fcpEqAtom(x) → ∃ y, fcpEqLhs(x, y) ∧ ∀ z, fcpEqLhs(x, z) → z ≐ y) ∧
    (∀ x, fcpRelAtom(x) → ∃ y, fcpAtomSym(x, y) ∧ ∀ z, fcpAtomSym(x, z) → z ≐ y) ∧
    (∀ x, fcpPos(x) → ∃ y, fcpPosOf(x, y) ∧ ∀ z, fcpPosOf(x, z) → z ≐ y)

/-- Positions of heads and of relation atoms hold a variable; a position holds at most one
variable; units count towards positions of pattern equations only, and never towards a
position holding a variable. -/
noncomputable def wfPositions : Language.fcProgram.Sentence :=
  fo% (∀ p, ∀ o, fcpPosOf(p, o) ∧ (fcpRule(o) ∨ fcpRelAtom(o)) → ∃ v, fcpPosVar(p, v)) ∧
    (∀ p, ∀ v, ∀ w, fcpPosVar(p, v) ∧ fcpPosVar(p, w) → v ≐ w) ∧
    (∀ p, ∀ e, ∀ o, fcpUnitOf(e, p) ∧ fcpPosOf(p, o) → fcpEqAtom(o)) ∧
    (∀ p, ∀ e, ∀ v, fcpUnitOf(e, p) → ¬ fcpPosVar(p, v))

/-- Two distinct variables, or two distinct relation symbols, have distinct binary names. -/
noncomputable def wfNames : Language.fcProgram.Sentence :=
  fo% ∀ x, ∀ y, ((fcpVar(x) ∧ fcpVar(y)) ∨ (fcpSym(x) ∧ fcpSym(y))) ∧ ¬ x ≐ y →
    ∃ b, ¬ (fcpBit(x, b) ↔ fcpBit(y, b))

theorem exists_bit_ne {n n' M : ℕ} (h : n ≠ n') (hn : numSize n ≤ M) (hn' : numSize n' ≤ M) :
    ∃ m < M, n.testBit m ≠ n'.testBit m := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  apply h
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < M
  · exact hc m hm
  · have h1 : n < 2 ^ m := (Nat.size_le.mp ((le_max_right 1 _).trans hn)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : n' < 2 ^ m := (Nat.size_le.mp ((le_max_right 1 _).trans hn')).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem symAt_var_of_rel {P : Program} {r j l R : ℕ} {ys : List ℕ} (h : atomAt P r j = .rel R ys)
    (hl : l < (atomSyms (atomAt P r j)).length) : ∃ x, symAt P r j l = .var x := by
  rw [h] at hl
  simp only [atomSyms, List.length_map] at hl
  exact ⟨ys[l], by simp [symAt, h, atomSyms, List.getElem?_eq_getElem hl]⟩

section Proofs

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option linter.unusedSimpArgs false

variable (q : Param) (P : Program)

theorem enc_wfOrder : (encoding q).Univ P ⊨ wfOrder := by
  simp [wfOrder, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, enc_lt]
  refine ⟨fun a b c h1 h2 => h1.trans h2, fun a b => ?_⟩
  by_cases h : ix a = ix b
  · exact Or.inl (ix_inj h)
  · exact Or.inr h

theorem enc_wfSorts : (encoding q).Univ P ⊨ wfSorts := by
  simp [wfSorts, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, enc_rel1, descRel1_sortRel]
  intro i a b hab h1 h2
  exact absurd (h1.symm.trans h2) (ne_of_lt hab)

theorem enc_wfMarks : (encoding q).Univ P ⊨ wfMarks := by
  simp [wfMarks, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, enc_rel1]
  refine ⟨enc_unique (var_mem univ_mem_allVars) fun e _ => by cases e <;> simp [descRel1],
    fun a => ?_, enc_unique (sym_mem ans_mem_allSyms) fun e _ => by cases e <;> simp [descRel1],
    fun a => ?_⟩
  all_goals generalize dAt q P (ix a) = d; cases d <;> simp [descRel1]

theorem enc_wfTyping : (encoding q).Univ P ⊨ wfTyping := by
  simp [wfTyping, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a b
    generalize dAt q P (ix a) = d1
    generalize dAt q P (ix b) = d2
    cases d1 <;> cases d2 <;> simp [descRel1, descRel2] <;> split <;> simp_all [isEqAtom]

theorem enc_wfFunctional : (encoding q).Univ P ⊨ wfFunctional := by
  simp [wfFunctional, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a ha
    have hm := dAt_mem_ix a
    generalize dAt q P (ix a) = d at ha hm ⊢
    rw [mem_validList] at hm
  · cases d <;> simp [descRel1] at ha
    rename_i i
    refine enc_unique (sym_mem (decl_mem_allSyms (p := declAt P i) ?_)) fun e _ => by
      cases e <;> simp [descRel2] <;> omega
    simp only [declAt, List.getD_eq_getElem _ _ (show _ < P.relations.length from hm)]
    exact List.getElem_mem _
  · cases d <;> simp [descRel1] at ha
    · exact enc_unique (decl_mem hm.1) fun e _ => by cases e <;> simp [descRel2] <;> omega
    · exact enc_unique (apos_mem hm.1 hm.2.1 hm.2.2.1) fun e _ => by
        cases e <;> simp [descRel2] <;> omega
  · cases d <;> simp [descRel1] at ha
    exact enc_unique (sym_mem (headRel_mem_allSyms (ruleAt_mem hm))) fun e _ => by
      cases e <;> simp [descRel2] <;> omega
  · cases d <;> simp [descRel1] at ha
    exact enc_unique (rule_mem hm.1) fun e _ => by cases e <;> simp [descRel2] <;> omega
  · cases d <;> simp [descRel1] at ha
    rename_i r j
    cases h : atomAt P r j with
    | rel R ys => simp [h, isEqAtom] at ha
    | eq x α =>
      have hm' := atomAt_mem hm.2
      rw [h] at hm'
      exact enc_unique (var_mem (atom_mem_allVars (ruleAt_mem hm.1) hm' List.mem_cons_self))
        fun e _ => by cases e <;> simp [descRel2, h] <;> omega
  · cases d <;> simp [descRel1] at ha
    rename_i r j
    cases h : atomAt P r j with
    | eq x α => simp [h, isEqAtom] at ha
    | rel R ys =>
      have hm' := atomAt_mem hm.2
      rw [h] at hm'
      exact enc_unique (sym_mem (rel_mem_allSyms (ruleAt_mem hm.1) hm'))
        fun e _ => by cases e <;> simp [descRel2, h] <;> omega
  · cases d <;> simp [descRel1] at ha
    · exact enc_unique (rule_mem hm.1) fun e _ => by cases e <;> simp [descRel2] <;> omega
    · exact enc_unique (atom_mem hm.1 hm.2.1) fun e _ => by
        cases e <;> simp [descRel2] <;> omega

theorem enc_wfPositions : (encoding q).Univ P ⊨ wfPositions := by
  simp [wfPositions, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p o hpo hro
    have hm := dAt_mem_ix p
    generalize dAt q P (ix p) = dp at hpo hm ⊢
    generalize dAt q P (ix o) = d2 at hpo hro
    rw [mem_validList] at hm
    cases dp <;> cases d2 <;> simp [descRel2] at hpo <;> simp [descRel1] at hro
    · rename_i r j r'
      have hmem : (ruleAt P r).headArgs.getD j 0 ∈ (ruleAt P r).headArgs := by
        rw [List.getD_eq_getElem _ _ hm.2]; exact List.getElem_mem _
      obtain ⟨v, hv⟩ := exists_ix (q := q) (var_mem (head_mem_allVars (ruleAt_mem hm.1) hmem))
      exact ⟨v, by rw [hv]; simp [descRel2]⟩
    · rename_i r j l r' j'
      obtain ⟨rfl, rfl⟩ := hpo
      cases h : atomAt P r j with
      | eq x α => simp [h, isEqAtom] at hro
      | rel R ys =>
        obtain ⟨x, hx⟩ := symAt_var_of_rel h hm.2.2
        obtain ⟨v, hv⟩ := exists_ix (q := q) (var_mem (symAt_mem_vars hm.1 hm.2.1 hm.2.2 hx))
        exact ⟨v, by rw [hv]; simp [descRel2, hx]⟩
  · intro p v w h1 h2
    apply eq_of_dAt
    generalize dAt q P (ix p) = dp at h1 h2
    generalize dAt q P (ix v) = dv at h1 h2 ⊢
    generalize dAt q P (ix w) = dw at h1 h2 ⊢
    cases dp <;> try simp [descRel2] at h1
    · cases dv <;> cases dw <;> simp [descRel2] at h1 h2 ⊢ <;> omega
    · rename_i r j l
      cases hs : symAt P r j l <;>
        cases dv <;> cases dw <;> simp [descRel2, hs] at h1 h2 ⊢ <;> omega
  · intro p e o h1 h2
    have hm := dAt_mem_ix e
    generalize dAt q P (ix e) = de at h1 hm
    generalize dAt q P (ix p) = dp at h1 h2
    generalize dAt q P (ix o) = d2 at h2 ⊢
    rw [mem_validList] at hm
    cases de <;> cases dp <;> simp [descRel2] at h1
    · cases d2 <;> simp [descRel2] at h2
    · rename_i r j l m r' j' l'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      cases d2 <;> simp [descRel2] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [descRel1]
      cases h : atomAt P r j with
      | eq x α => rfl
      | rel R ys =>
        obtain ⟨x, hx⟩ := symAt_var_of_rel h hm.2.2.1
        have := hm.2.2.2
        simp [hx, termCount] at this
  · intro p e v h1
    rw [← Bool.not_eq_true]
    intro h2
    have hm := dAt_mem_ix e
    generalize dAt q P (ix e) = de at h1 hm
    generalize dAt q P (ix p) = dp at h1 h2
    generalize dAt q P (ix v) = dv at h2
    rw [mem_validList] at hm
    cases de <;> cases dp <;> simp [descRel2] at h1
    · cases dv <;> simp [descRel2] at h2
    · rename_i r j l m r' j' l'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      have := hm.2.2.2
      cases hs : symAt P r j l with
      | term a => cases dv <;> simp [descRel2, hs] at h2
      | var x => simp [hs, termCount] at this

theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

theorem getD_ne_of_ne {l : List ℕ} (hl : l.Nodup) {i i' : ℕ} (hi : i < l.length)
    (hi' : i' < l.length) (h : i ≠ i') : l.getD i 0 ≠ l.getD i' 0 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
  exact fun e => h (hl.getElem_inj_iff.mp e)

theorem enc_wfNames : (encoding q).Univ P ⊨ wfNames := by
  simp [wfNames, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero]
  intro x y hxy hne
  have hmx := dAt_mem_ix x
  have hmy := dAt_mem_ix y
  have hne' : dAt q P (ix x) ≠ dAt q P (ix y) := fun h => hne (eq_of_dAt h)
  generalize dAt q P (ix x) = dx at *
  generalize dAt q P (ix y) = dy at *
  rw [mem_validList] at hmx hmy
  cases dx <;> cases dy <;> simp [descRel1] at hxy
  · rename_i i i'
    have hn := getD_ne_of_ne (List.nodup_dedup (allVars P)) hmx hmy
      (fun h => hne' (h ▸ rfl))
    obtain ⟨m, hm, hbit⟩ := exists_bit_ne hn
      (le_maxBits (List.mem_append_left _ (List.mem_dedup.mp (getD_mem_of_lt hmx))))
      (le_maxBits (List.mem_append_left _ (List.mem_dedup.mp (getD_mem_of_lt hmy))))
    obtain ⟨b, hb⟩ := exists_ix (q := q)
      (show Desc.bit m ∈ validList q P from (mem_validList _ _ _).mpr hm)
    refine ⟨b, ?_⟩
    rw [hb]
    simpa [descRel2, varList] using hbit
  · rename_i i i'
    have hn := getD_ne_of_ne (List.nodup_dedup (allSyms P)) hmx hmy
      (fun h => hne' (h ▸ rfl))
    obtain ⟨m, hm, hbit⟩ := exists_bit_ne hn
      (le_maxBits (List.mem_append_right _ (List.mem_dedup.mp (getD_mem_of_lt hmx))))
      (le_maxBits (List.mem_append_right _ (List.mem_dedup.mp (getD_mem_of_lt hmy))))
    obtain ⟨b, hb⟩ := exists_ix (q := q)
      (show Desc.bit m ∈ validList q P from (mem_validList _ _ _).mpr hm)
    refine ⟨b, ?_⟩
    rw [hb]
    simpa [descRel2, symList] using hbit

end Proofs



/-! ## Well-formedness -/

/-- **The well-formedness condition**: the conjunction of the conditions above. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  wfOrder ⊓ wfSorts ⊓ wfMarks ⊓ wfTyping ⊓ wfFunctional ⊓ wfPositions ⊓ wfNames

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem wf_enc (q : Param) (P : Program) : wellFormed q ((encoding q).Univ P) := by
  simp only [wellFormed, DecisionProblem.ofSentence_holds, wfSentence, Sentence.Realize,
    Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨enc_wfOrder q P, enc_wfSorts q P⟩, enc_wfMarks q P⟩, enc_wfTyping q P⟩,
    enc_wfFunctional q P⟩, enc_wfPositions q P⟩, enc_wfNames q P⟩

/-! ## Faithfulness and decoding -/

/-- The encoded structure is the presented structure `pres q P`. -/
def encIso (q : Param) (P : Program) : (encoding q).Univ P ≃[L q] Fin (pres q P).card where
  toEquiv := Equiv.refl _
  map_fun' f := isEmptyElim f
  map_rel' _ _ := Iff.rfl

namespace Bound

/-- The number of bit positions of the encoding is at most the size of the program. -/
theorem maxBits_le_size (P : Program) : maxBits P ≤ Problem.size P :=
  Spec.maxBits_le P

end Bound

/-- **Faithfulness**: a program is a yes-instance exactly when its encoding is well formed
and a yes-instance of the problem on structures. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := by
  intro P
  rw [DecisionProblem.min_holds, (problem q).iso_invariant (encIso q P), problem_fin,
    isYes_read_pres]
  exact ⟨fun h => ⟨wf_enc q P, h⟩, And.right⟩

/-- **The decoding**: a presented structure decodes to the program read off it. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec S := some (read S)
  sound S P hP := by
    rw [Option.mem_def, Option.some.injEq] at hP
    subst hP
    exact (problem_fin S).symm
  total _ _ _ := rfl

end Spec

open DescriptiveComplexity

/-- **Theorem 3.5 (expression complexity)**: model checking of linear Boolean FC-Datalog,
with the word fixed and the program as input, is in PSPACE for every word and alphabet, and
PSPACE-hard for some. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.PSPACE) ∧
  (∃ q, DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q))
