import Mathlib

/-!
# The answering problem for a fixed connected, vertically unbounded datalog^○_lm query

Artale, Gnatenko, Ryzhikov, Zakharyaschev, *Deciding the Data Complexity of LTL Monadic
Datalog Queries*, Lemma 14 ("If a query is vertically unbounded, then it is L-hard").

The fixed part (`Param`) is a connected, linear, monadic temporal datalog query `(π, G)` using
only the operators ○ (next) and ○⁻ (previous) that is vertically unbounded (Section 5).
The measured part (`Instance`) is a temporal database `D` over `EDB(π)`, a timestamp `ℓ` and an
object `d` (the query is monadic, so its answers are single objects).  The question is whether
`⟨d, ℓ⟩` is a certain answer to `(π, G)` over `D`, i.e. whether `D, π, ℓ ⊨ G(d)`.

Relation symbols, variables and database objects are natural numbers.
-/

namespace Problem

open Classical

/-! ## Syntax of datalog^○ (Section 2.1) -/

/-- The temporal operators of the fragment: ○ ("at the next moment") and ○⁻ ("at the previous
moment"). -/
inductive TOp
  | next
  | prev
  deriving DecidableEq

/-- The time shift of one operator. -/
def TOp.shift : TOp → ℤ
  | .next => 1
  | .prev => -1

/-- A temporalised atom `O* R(Z₁, …, Zₘ)`: a finite sequence of temporal operators applied to an
atom whose relation symbol is `rel` and whose arguments are the variables `args`. -/
structure TAtom where
  ops : List TOp
  rel : ℕ
  args : List ℕ
  deriving DecidableEq

/-- The total time shift of the operator prefix of an atom: `O* R(Z)` is equivalent to
`○ᵏ R(Z)` for this `k` (`○○⁻φ ≡ ○⁻○φ ≡ φ`). -/
def TAtom.offset (a : TAtom) : ℤ := (a.ops.map TOp.shift).sum

/-- A rule `C(X) ← O* R₁(U₁) ∧ ⋯ ∧ O* Rₛ(Uₛ)` (rule form (11)): head relation `C`, head
variables `X`, and the list of body atoms. -/
structure Rule where
  headRel : ℕ
  headArgs : List ℕ
  body : List TAtom
  deriving DecidableEq

/-- A program is a finite set of rules (given as a list). -/
abbrev Program := List Rule

/-- `R ∈ IDB(π)`: `R` occurs in the head of some rule. -/
def Program.IsIDB (π : Program) (R : ℕ) : Prop := ∃ r ∈ π, r.headRel = R

/-- `R ∈ EDB(π)`: `R` occurs in `π` but in no rule head. -/
def Program.IsEDB (π : Program) (R : ℕ) : Prop :=
  (∃ r ∈ π, ∃ a ∈ r.body, a.rel = R) ∧ ¬ π.IsIDB R

/-- `R` is used in the body of a rule of `π` with arity `n`. -/
def Program.HasArity (π : Program) (R n : ℕ) : Prop :=
  ∃ r ∈ π, ∃ a ∈ r.body, a.rel = R ∧ a.args.length = n

/-- The relation symbols occurring in a rule (head and body), together with the number of
arguments of each occurrence. -/
def Rule.relOccs (r : Rule) : List (ℕ × ℕ) :=
  (r.headRel, r.headArgs.length) :: r.body.map (fun a => (a.rel, a.args.length))

/-- The variables of a rule body. -/
def Rule.BodyVar (r : Rule) (v : ℕ) : Prop := ∃ a ∈ r.body, v ∈ a.args

/-- Well-formedness of a datalog^○ program: every relation symbol has one arity throughout the
program (programs are over a schema), and all head variables occur in the body. -/
def Program.WellFormed (π : Program) : Prop :=
  (∀ r ∈ π, ∀ r' ∈ π, ∀ p ∈ r.relOccs, ∀ p' ∈ r'.relOccs, p.1 = p'.1 → p.2 = p'.2) ∧
  (∀ r ∈ π, ∀ v ∈ r.headArgs, r.BodyVar v)

/-- Linear: every rule body contains at most one IDB atom. -/
def Program.IsLinear (π : Program) : Prop :=
  ∀ r ∈ π, (r.body.filter (fun a => decide (π.IsIDB a.rel))).length ≤ 1

/-- Monadic: every rule head has arity 1. -/
def Program.IsMonadic (π : Program) : Prop := ∀ r ∈ π, r.headArgs.length = 1

/-- Two variables are adjacent in the Gaifman graph of a rule body if they occur in a common
atom of the body. -/
def Rule.GaifmanAdj (r : Rule) (u v : ℕ) : Prop := ∃ a ∈ r.body, u ∈ a.args ∧ v ∈ a.args

/-- Connected program: the Gaifman graph of every rule body is connected. -/
def Program.IsConnected (π : Program) : Prop :=
  ∀ r ∈ π, ∀ u v, r.BodyVar u → r.BodyVar v → Relation.ReflTransGen r.GaifmanAdj u v

/-- A datalog^○ query `(π, G)`: a program and a goal predicate. -/
structure Query where
  prog : Program
  goal : ℕ

/-! ## Semantics: models and certain answers (Section 2.1)

A (finite) temporal database is described by its set of facts `F t R ds` ("`R(ds) ∈ D_t`"),
over an arbitrary type of objects. An enrichment adds IDB atoms at arbitrary integer moments;
it is described by its IDB facts `E`, its EDB atoms being exactly those of the database. -/

section Semantics

variable {α : Type}

/-- `d ∈ Δ_D`: the object `d` occurs in some atom of the database. -/
def InDom (F : ℤ → ℕ → List α → Prop) (d : α) : Prop := ∃ t R ds, F t R ds ∧ d ∈ ds

/-- `E, t ⊨ O* R(ν(Z))` for the enrichment of `F` by the IDB facts `E`. -/
def AtomHolds (π : Program) (F E : ℤ → ℕ → List α → Prop) (t : ℤ) (ν : ℕ → α)
    (a : TAtom) : Prop :=
  (π.IsIDB a.rel ∧ E (t + a.offset) a.rel (a.args.map ν)) ∨
  (¬ π.IsIDB a.rel ∧ F (t + a.offset) a.rel (a.args.map ν))

/-- `E` (the IDB part of an enrichment of `F`) is an enrichment: only IDB atoms over objects of
`Δ_D` are added, so that `Δ_E = Δ_D`. -/
def IsEnrichment (π : Program) (F E : ℤ → ℕ → List α → Prop) : Prop :=
  ∀ t R ds, E t R ds → π.IsIDB R ∧ ∀ d ∈ ds, InDom F d

/-- `E` is a model of `π` and `F`: an enrichment satisfying every rule at every moment `t ∈ ℤ`,
for every assignment of objects of `Δ_E` to the variables of the rule. -/
def IsModel (π : Program) (F E : ℤ → ℕ → List α → Prop) : Prop :=
  IsEnrichment π F E ∧
  ∀ r ∈ π, ∀ t : ℤ, ∀ ν : ℕ → α,
    (∀ v, (v ∈ r.headArgs ∨ r.BodyVar v) → InDom F (ν v)) →
    (∀ a ∈ r.body, AtomHolds π F E t ν a) →
    E t r.headRel (r.headArgs.map ν)

/-- `D, π, t ⊨ G(d)`: `G(d)` holds at `t` in every model of `π` and `D`. -/
def CertainAnswer (π : Program) (F : ℤ → ℕ → List α → Prop) (G : ℕ) (t : ℤ) (d : α) : Prop :=
  ∀ E, IsModel π F E → E t G [d]

end Semantics

/-! ## Words over Ω and the language Accept(π, G) (Section 4) -/

/-- A rule body seen as a temporal CQ with one answer variable: the head variable `X` of the
rule and the body atoms. -/
abbrev Body := ℕ × List TAtom

/-- The rule bodies of `π` (`Γʳ_π ∪ Γⁱ_π`). -/
def Program.bodies (π : Program) : List Body := π.map fun r => (r.headArgs.headD 0, r.body)

/-- Symbols of `Γʳ_π ∪ Γⁱ_π ∪ {⊥, ⊤}`. -/
inductive Sym
  | body (B : Body)
  | bot
  | top
  deriving DecidableEq

/-- A letter of `Ω = 2^(Γʳ_π ∪ Γⁱ_π ∪ {⊥,⊤})`. -/
abbrev Letter := Finset Sym

/-- A word over `Ω`. -/
abbrev Word := List Letter

/-- The word only uses rule bodies of `π`, i.e. it is a word over `Ω` for `π`. -/
def OverOmega (π : Program) (w : Word) : Prop :=
  ∀ Λ ∈ w, ∀ B : Body, Sym.body B ∈ Λ → B ∈ π.bodies

/-- A vertical rule body (rule (29) with `X ≠ Y`): a body of `π` whose IDB atom `○ᵏE(Y)` has a
variable other than the answer variable `X`. -/
def IsVerticalBody (π : Program) (B : Body) : Prop :=
  B ∈ π.bodies ∧ ∃ a ∈ B.2, π.IsIDB a.rel ∧ a.args ≠ [B.1]

/-- A body allowed in a horizontal letter: a body of `π` which is not vertical, i.e. a
horizontal recursive body (rule (29) with `X = Y`) or an initialisation body. -/
def IsHorizontalBody (π : Program) (B : Body) : Prop :=
  B ∈ π.bodies ∧ ¬ IsVerticalBody π B

/-- Vertical letters: `{B}` for a vertical rule body `B`. -/
def VLetter (π : Program) (Λ : Letter) : Prop := ∃ B, IsVerticalBody π B ∧ Λ = {Sym.body B}

/-- Letters made of horizontal rule bodies, possibly with `⊥` and `⊤`. -/
def HLetter (π : Program) (Λ : Letter) : Prop :=
  ∀ s ∈ Λ, s = Sym.bot ∨ s = Sym.top ∨ ∃ B, s = Sym.body B ∧ IsHorizontalBody π B

/-- Boolean version of `VLetter`. -/
noncomputable def isV (π : Program) (Λ : Letter) : Bool := decide (VLetter π Λ)

/-- `height(α)`: the number of vertical letters of `α`. -/
noncomputable def height (π : Program) (w : Word) : ℕ := w.countP (isV π)

/-- Splitting a list into maximal blocks of consecutive elements with the same value of `p`. -/
def blocks {β : Type} (p : β → Bool) : List β → List (List β)
  | [] => []
  | a :: as =>
    match blocks p as with
    | [] => [[a]]
    | [] :: rest => [a] :: rest
    | (b :: bs) :: rest =>
      if p a = p b then (a :: b :: bs) :: rest else [a] :: (b :: bs) :: rest

/-- The maximal vertical / horizontal segments of a word, in order. -/
noncomputable def segments (π : Program) (w : Word) : List (List Letter) := blocks (isV π) w

/-- A segment is vertical if its letters are vertical. -/
noncomputable def segIsV (π : Program) (seg : List Letter) : Bool := seg.all (isV π)

/-- Number of letters of a segment containing a given symbol. -/
def countSym (s : Sym) (seg : List Letter) : ℕ := (seg.filter (fun Λ => decide (s ∈ Λ))).length

/-- Correct words: (i) every letter is a vertical letter or a horizontal letter; (ii) every
horizontal segment preceded by a vertical segment contains exactly one `⊥`, and every horizontal
segment followed by a vertical segment contains exactly one `⊤`. -/
def Correct (π : Program) (w : Word) : Prop :=
  (∀ Λ ∈ w, VLetter π Λ ∨ HLetter π Λ) ∧
  ∀ i seg, (segments π w)[i]? = some seg → segIsV π seg = false →
    (0 < i → countSym Sym.bot seg = 1) ∧
    (i + 1 < (segments π w).length → countSym Sym.top seg = 1)

/-- Objects of `D_α`: `none` is the answer variable `X` of `Q_α`; `some (i, j, B, v)` is the
copy of variable `v` of the body `B` placed by the `j`-th letter of the `i`-th segment
(each composition step renames the non-answer variables apart). -/
abbrev Obj := Option (ℕ × ℕ × Body × ℕ)

/-- A letter of a word together with its place in `Q_α`: the object to which the answer variable
of each body of the letter is mapped, and the moment of time at which the bodies of the letter
land. -/
structure Placement where
  seg : ℕ
  pos : ℕ
  letter : Letter
  anchor : Obj
  time : ℤ

/-- The IDB atom of a body (the first body atom with an IDB relation symbol). -/
noncomputable def idbAtom? (π : Program) (B : Body) : Option TAtom :=
  B.2.find? (fun a => decide (π.IsIDB a.rel))

/-- Where the composition continues after the vertical letter `Λ = {B}` with `B` of the form
`A(X, Y, U) ∧ ○ᵏ D(Y)` placed at object `a` and time `t`: at the copy of `Y`, at time `t + k`. -/
noncomputable def vNext (π : Program) (i j : ℕ) (Λ : Letter) (a : Obj) (t : ℤ) : Obj × ℤ :=
  if h : VLetter π Λ then
    match idbAtom? π (Classical.choose h) with
    | some at' => (some (i, j, Classical.choose h, at'.args.headD 0), t + at'.offset)
    | none => (a, t)
  else (a, t)

/-- Placing a vertical segment `{B₁}…{Bₙ}` (`Q_χ = B₁ ∘ ⋯ ∘ Bₙ`), starting at object `a` and
time `t`; returns the placements and the point where the IDB atom of `Bₙ` lands. -/
noncomputable def placeV (π : Program) (i : ℕ) : ℕ → List Letter → Obj → ℤ →
    List Placement × (Obj × ℤ)
  | _, [], a, t => ([], (a, t))
  | j, Λ :: rest, a, t =>
    let r := placeV π i (j + 1) rest (vNext π i j Λ a t).1 (vNext π i j Λ a t).2
    (⟨i, j, Λ, a, t⟩ :: r.1, r.2)

/-- The position `j⊥` of the letter containing `⊥` in a horizontal segment (the first one, and
`0` if there is none). -/
def botIdx (seg : List Letter) : ℕ :=
  if seg.any (fun Λ => decide (Sym.bot ∈ Λ)) then seg.findIdx (fun Λ => decide (Sym.bot ∈ Λ))
  else 0

/-- The position `j⊤` of the letter containing `⊤` in a horizontal segment (the first one). -/
def topIdx (seg : List Letter) : ℕ := seg.findIdx (fun Λ => decide (Sym.top ∈ Λ))

/-- Placing the segments of a word (`Q_α = Q_χ₁ ∘ Q_υ₁ ∘ ⋯ ∘ Q_χₙ ∘ Q_υₙ`). In a horizontal
segment `υ = Λ₀ … Λₛ`, every body of `Λⱼ` is placed at the current object, shifted by `j - j⊥`
in time, and the composition continues at the same object, shifted by `j⊤ - j⊥`. -/
noncomputable def place (π : Program) : ℕ → List (List Letter) → Obj → ℤ → List Placement
  | _, [], _, _ => []
  | i, seg :: rest, a, t =>
    if segIsV π seg then
      let r := placeV π i 0 seg a t
      r.1 ++ place π (i + 1) rest r.2.1 r.2.2
    else
      seg.mapIdx (fun j Λ => (⟨i, j, Λ, a, t + ((j : ℤ) - (botIdx seg : ℤ))⟩ : Placement)) ++
        place π (i + 1) rest a (t + ((topIdx seg : ℤ) - (botIdx seg : ℤ)))

/-- The temporal database `D_α` (over `EDB(π)`): the EDB atoms of `Q_α`, an atom `○ᵏR(Z)` of a
body `B` of a letter placed at object `a` and time `t` giving `R(Z') ∈ D_{t+k}`, where `Z'` maps
the answer variable of `B` to `a` and every other variable to its own copy. -/
noncomputable def wordDB (π : Program) (w : Word) : ℤ → ℕ → List Obj → Prop :=
  fun t R ds =>
    ∃ p ∈ place π 0 (segments π w) none 0, ∃ B : Body, Sym.body B ∈ p.letter ∧
      ∃ a ∈ B.2, ¬ π.IsIDB a.rel ∧ t = p.time + a.offset ∧ R = a.rel ∧
        ds = a.args.map (fun v => if v = B.1 then p.anchor else some (p.seg, p.pos, B, v))

/-- `Accept(π, G)`: correct words `α` with `D_α, π, 0 ⊨ G(X)`, where `X ∈ Δ_{D_α}`. -/
def Accept (q : Query) (w : Word) : Prop :=
  Correct q.prog w ∧ InDom (wordDB q.prog w) none ∧
    CertainAnswer q.prog (wordDB q.prog w) q.goal 0 none

/-- Vertically unbounded query: for every `k` there is a word `α ∈ Accept(π, G)` with
`height(α) > k` such that every prefix of `α` of height `k` is in
`NotAccept(π, G) = Ω* \ Accept(π, G)`. -/
def VerticallyUnbounded (q : Query) : Prop :=
  ∀ k : ℕ, ∃ w : Word, OverOmega q.prog w ∧ Accept q w ∧ k < height q.prog w ∧
    ∀ w' : Word, w' <+: w → height q.prog w' = k → ¬ Accept q w'

/-! ## The problem -/

/-- The fixed part: a connected linear monadic datalog^○ query `(π, G)` (operators ○, ○⁻ only),
`G` an IDB of `π`, which is vertically unbounded. -/
def Param : Type :=
  { q : Query // q.prog.WellFormed ∧ q.prog.IsLinear ∧ q.prog.IsMonadic ∧
      q.prog.IsConnected ∧ q.prog.IsIDB q.goal ∧ VerticallyUnbounded q }

/-- The measured part: a temporal database `D = ⟨D_l, …, D_r⟩` given by `l` and the list of
its slices (each a list of ground atoms `R(d₁, …, dₘ)` given as `(R, [d₁, …, dₘ])`), a
timestamp `ℓ` and an object `d`. -/
structure Instance where
  lo : ℤ
  slices : List (List (ℕ × List ℕ))
  time : ℤ
  obj : ℕ

/-- The facts of the temporal database of an instance: `R(ds) ∈ D_t`. -/
def Instance.facts (I : Instance) : ℤ → ℕ → List ℕ → Prop := fun t R ds =>
  ∃ i : ℕ, ∃ s, I.slices[i]? = some s ∧ t = I.lo + i ∧ (R, ds) ∈ s

/-- Length of the binary representation of a natural number. -/
def numLen (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Length of the binary representation of an integer (with a sign bit). -/
def intLen (z : ℤ) : ℕ := 1 + numLen z.natAbs

/-- Size of an instance: one unit per slice (the timeline `tem(D)` is listed slice by slice),
the binary length of every relation symbol and object in every atom (plus one unit per atom
and argument), and the binary lengths of `l`, `ℓ` and `d`. -/
def size (I : Instance) : ℕ :=
  I.slices.length +
    (I.slices.map (fun s => (s.map (fun x =>
      1 + numLen x.1 + (x.2.map (fun d => 1 + numLen d)).sum)).sum)).sum +
    intLen I.lo + intLen I.time + numLen I.obj

/-- Yes-instances: `D` is a temporal database over `EDB(π)` (with `l < r` and every atom of
an EDB relation of `π` with its arity), `ℓ ∈ tem(D)`, `d ∈ Δ_D`, and `⟨d, ℓ⟩` is a certain
answer to `(π, G)` over `D`, i.e. `D, π, ℓ ⊨ G(d)`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  1 < I.slices.length ∧
  (∀ s ∈ I.slices, ∀ x ∈ s, p.1.prog.IsEDB x.1 ∧ p.1.prog.HasArity x.1 x.2.length) ∧
  I.lo ≤ I.time ∧ I.time < I.lo + I.slices.length ∧
  InDom I.facts I.obj ∧
  CertainAnswer p.1.prog I.facts p.1.goal I.time I.obj

end Problem
