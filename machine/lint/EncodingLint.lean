import Spec
import Lean
/-!
Lint of the encoding of a statement file of the machine setting.

The statement file gives an injective encoding `Spec.enc` of the instances as
bit strings, and no decoder. Lean checks that the encoding is computable, not
that it is cheap to compute or to invert. This file reads the definition of
`Spec.enc`, through every definition of the modules `Spec` and `Problem`
(proofs, types, instances, and predicates being skipped), and accepts it when
it only *writes the instance down*: every step is one whose inverse is
evident and is computed in one pass, so that encoding and decoding are both
in polynomial time by an argument made once for each kind of step.

Output, one line per item, tab-separated, then `LINT DONE`:

  FLAG  <definition> <kind> <detail>   a step that is not of an accepted kind
  USES  <constant>                     an encoding of the library that is used

An *encoding* (an embedding or an equivalence) is accepted when it is

* one of the encodings of the library listed in `libraryEncodings`, applied
  to accepted encodings;
* a composition of accepted encodings (`Function.Embedding.trans`,
  `Equiv.toEmbedding`, `Equiv.trans`);
* an embedding or an equivalence given by a function (`Function.Embedding.mk`,
  `Equiv.mk`) that is a rearrangement;
* a definition of the task whose body is accepted.

A function is a *rearrangement* when its result is built from its argument by

* taking a field of a structure or the components of a pair, and applying a
  function that is a field of the instance;
* applying a constructor (of a pair, a sum, a list, a structure, an inductive
  type) or writing a constant;
* a case analysis on a constructor, and a structural recursion over an
  inductive type, whose branches are rearrangements; a recursion carries no
  value along: its result is not a function of a further argument, and its
  branches use only the parts of the value that the recursion is over and the
  results of the recursive calls (a recursion that puts its output in front of
  an argument is a concatenation, kind `recursion`);
* applying an accepted encoding;
* listing a finite set or a multiset in increasing order (`Finset.sort`,
  `Multiset.sort`), listing the values of a function on `Fin n`
  (`List.ofFn`), and applying a rearrangement to every element of a list, of
  a finite set, or of a multiset (`List.map`, `Finset.map`, `Finset.image`,
  `Multiset.map`);
* a definition of the task whose body is a rearrangement.

Arithmetic, tests (`if`), concatenation of lists (`++`), and every other
function of the library or of Mathlib are not accepted: kind `function`.

Every part of the argument has to be written (kind `unused`): a variable bound
by a function or by a branch of a case analysis is used, or, when it is a
structure, each of its fields that is not a proof is (a type with one
constructor and no field, such as `Unit`, has nothing to write). An encoding that left
out a part of the instance could be injective only because that part is
determined by the rest, and nothing bounds the cost of finding it again. This
is not checked for the variables of a recursion whose type is the type that
the recursion is over (the encoding of a subterm is what is used there).

The kinds of flags:

  function    a function that is not in the list above
  recursion   a recursion that carries a value along
  encoding    an encoding that is not of an accepted form
  unused      a part of the argument is not written
  opaque      an axiom, a theorem, or an opaque definition of the task
-/
open Lean Meta

namespace EncodingLint

structure St where
  out : Std.HashSet String := {}
  /-- The definition of the task that is being read. -/
  owner : Name := `Spec.enc
  /-- The paths (a variable, then field indices) that are used. -/
  used : Std.HashSet String := {}
  /-- The inductive types under a recursion. -/
  recTypes : List Name := []

abbrev M := StateRefT St MetaM

def clean (s : String) : String := (s.replace "\n" " ").replace "\t" " "

def pp (e : Expr) : M String := (do return clean (toString (← ppExpr e))) <|> pure "?"

def flag (kind detail : String) : M Unit :=
  modify fun s => { s with out := s.out.insert s!"FLAG\t{s.owner}\t{kind}\t{clean detail}" }

def isTask (n : Name) : MetaM Bool := do
  let env ← getEnv
  match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i.toNat]!; return m == `Spec || m == `Problem
  | none => return false

/-- The encodings of the library that are accepted, applied to accepted
encodings. Each has a decoder computed in one pass over the word. -/
def libraryEncodings : List Name := [
  `Turing.MultiTapeTM.encNat, `Turing.MultiTapeTM.encBits, `Turing.MultiTapeTM.encUnary,
  `Turing.MultiTapeTM.encBool, `Turing.MultiTapeTM.encUnit, `Turing.MultiTapeTM.encIntBin,
  `Turing.MultiTapeTM.encRat, `Turing.MultiTapeTM.encRatData, `Turing.MultiTapeTM.encNat3,
  `Turing.MultiTapeTM.encPair, `Turing.MultiTapeTM.encSum, `Turing.MultiTapeTM.encList,
  `Turing.MultiTapeTM.encOption, `Turing.MultiTapeTM.encOfEquiv, `Turing.MultiTapeTM.encFinEnum,
  `Cslib.Complexity.encBoolTable]

/-- Compositions of encodings, and equivalences that change nothing but the order used on a type. -/
def compositions : List Name := [``Function.Embedding.trans, ``Equiv.toEmbedding, ``Equiv.trans,
  ``Function.Embedding.refl, ``Equiv.refl, ``toLex, ``ofLex]

/-- Functions of Mathlib that list or map a collection. -/
def collections : List Name := [``Finset.sort, ``Multiset.sort, ``List.ofFn, ``List.map,
  ``Finset.map, ``Finset.image, ``Multiset.map, ``toLex, ``ofLex, ``id]

/-- Whether an argument carries no data: a proof, a type, a family of types, a
predicate, or an instance. -/
def noData (e : Expr) : MetaM Bool := do
  try
    if ← isProof e then return true
    if ← isType e then return true
    let t ← whnf (← inferType e)
    if (← isClass? t).isSome then return true
    forallTelescopeReducing t fun _ b => return b.isSort
  catch _ => return false

/-- Whether a type is that of an embedding or of an equivalence. -/
def isEncodingType (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  return t.isAppOf ``Function.Embedding || t.isAppOf ``Equiv

def isFunctionType (t : Expr) : MetaM Bool := do
  let t ← whnf t
  return t.isForall

/-- A path: a variable followed by projections. -/
partial def path? (e : Expr) : MetaM (Option String) := do
  match e.consumeMData with
  | .fvar x => return some (toString x.name)
  | .proj _ i b => return (← path? b).map (· ++ s!"/{i}")
  | e =>
    let .const n _ := e.getAppFn | return none
    let some info := (← getEnv).getProjectionFnInfo? n | return none
    if info.fromClass then return none
    unless e.getAppNumArgs == info.numParams + 1 do return none
    return (← path? e.appArg!).map (· ++ s!"/{info.i}")

def markUsed (p : String) : M Unit := modify fun s => { s with used := s.used.insert p }

def mentionsRec (t : Expr) : M Bool := do
  let rs := (← get).recTypes
  return (t.find? fun e => match e with
    | .const n _ => rs.any fun r => r == n || r.isPrefixOf n
    | _ => false).isSome

/-- Flags the parts of the variable at path `p`, of type `t`, that are not used. -/
partial def covered (x : Expr) (p : String) (fuel : Nat := 8) : M Unit := do
  if (← get).used.contains p then return
  if ← noData x then return
  let t ← whnf (← inferType x)
  if ← mentionsRec t then return
  let .const s _ := t.getAppFn | flag "unused" s!"{← pp x} : {← pp t}"
  let env ← getEnv
  -- A type with one constructor: its fields are looked at (there may be none,
  -- as for `Unit`, and then there is nothing to write).
  if let some (.inductInfo iv) := env.find? s then
    if fuel > 0 && !iv.isRec && iv.numIndices == 0 then
      if let [c] := iv.ctors then
        let some (.ctorInfo cv) := env.find? c | return
        for i in [0:cv.numFields] do
          covered (.proj s i x) (p ++ s!"/{i}") (fuel - 1)
        return
  flag "unused" s!"{← pp x} : {← pp t}"

/-- Reads the body of a function with its variables, then checks that every
variable is used. -/
def underBinders (f : Expr) (check : Bool) (k : Expr → M Unit) : M Unit :=
  lambdaTelescope f fun xs b => do
    k b
    if check then
      for x in xs do covered x (toString x.fvarId!.name)

/-- The value of a numeral, if the term is one. -/
def litValue? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).consumeMData.rawNatLit? else none

/-- Whether two outputs are told apart by their form: different
constructors, or different numerals, at the same position. -/
partial def distinctOut (a b : Expr) (fuel : Nat := 8) : MetaM Bool := do
  if fuel == 0 then return false
  let a ← whnfR (← instantiateMVars a); let b ← whnfR (← instantiateMVars b)
  if let (some x, some y) := (litValue? a, litValue? b) then return x != y
  let .const na _ := a.getAppFn | return false
  let .const nb _ := b.getAppFn | return false
  let env ← getEnv
  unless (env.find? na matches some (.ctorInfo _)) && (env.find? nb matches some (.ctorInfo _)) do
    return false
  if na != nb then return true
  for (x, y) in a.getAppArgs.zip b.getAppArgs do
    if ← distinctOut x y (fuel - 1) then return true
  return false

/-- Whether the alternatives of a case analysis write which one
was taken: their outputs are pairwise told apart by their form. Without this, a
case analysis looks at a value without writing it (`match b with | true => () |
false => ()`), and the value is left out. -/
def altsDistinct (alts : Array Expr) : MetaM Bool := do
  for i in [0:alts.size] do
    for j in [i+1:alts.size] do
      let ok ← lambdaTelescope alts[i]! fun _ bi => lambdaTelescope alts[j]! fun _ bj => distinctOut bi bj
      unless ok do return false
  return true

mutual

/-- An encoding: an embedding or an equivalence. -/
partial def encoding (e : Expr) (fuel : Nat := 200) : M Unit := do
  if fuel == 0 then flag "encoding" "too deep"; return
  let e := (← instantiateMVars e).consumeMData.headBeta
  if e.isFVar then markUsed (toString e.fvarId!.name); return
  let f := e.getAppFn; let args := e.getAppArgs
  let .const n ls := f | flag "encoding" (← pp e)
  if n == ``Function.Embedding.mk || n == ``Equiv.mk then
    function args[2]! true (fuel - 1)
  else if libraryEncodings.contains n || compositions.contains n then
    if libraryEncodings.contains n then
      modify fun s => { s with out := s.out.insert s!"USES\t{n}" }
    for a in args do
      if ← noData a then continue
      if ← isEncodingType (← inferType a) then encoding a (fuel - 1)
  else if ← isTask n then
    unfold n ls args (encoding · (fuel - 1))
  else
    flag "encoding" s!"{n}"

/-- A function that has to be a rearrangement. -/
partial def function (f : Expr) (check : Bool) (fuel : Nat) : M Unit := do
  let f := (← instantiateMVars f).consumeMData
  if f.isLambda then
    underBinders f check (term · fuel)
  else
    -- `f` is not written as a function: read `f x` for a variable `x`.
    let t ← whnf (← inferType f)
    let .forallE nm d _ _ := t | term f fuel
    withLocalDeclD nm d fun x => do
      term (mkApp f x).headBeta fuel
      if check then covered x (toString x.fvarId!.name)

/-- A term that has to be built by rearrangement from the variables. -/
partial def term (e : Expr) (fuel : Nat) : M Unit := do
  if fuel == 0 then flag "function" "too deep"; return
  if ← noData e then return
  let e ← whnfCore (← instantiateMVars e)
  if let some p ← path? e then markUsed p; return
  if e.isLambda then underBinders e true (term · (fuel - 1)); return
  if e.isRawNatLit || e.isStringLit then return
  if let .proj _ _ b := e then term b (fuel - 1); return
  if let some app ← matchMatcherApp? e then
    -- A value looked at by a case analysis is written only when
    -- the alternatives write which one was taken.
    let distinct ← altsDistinct app.alts
    for d in app.discrs do
      if distinct then term d (fuel - 1)
      else if (← path? d).isNone then term d (fuel - 1)
    for a in app.alts do underBinders a true (term · (fuel - 1))
    for a in app.remaining do term a (fuel - 1)
    return
  let f := e.getAppFn; let args := e.getAppArgs
  let .const n ls := f |
    -- A variable applied to arguments: a function that is a field of the instance.
    term f (fuel - 1); for a in args do term a (fuel - 1)
  let env ← getEnv
  if n == ``OfNat.ofNat then return
  if n == ``DFunLike.coe && args.size ≥ 5 then
    if ← isEncodingType (← inferType args[4]!) then
      encoding args[4]! (fuel - 1)
      for a in args[5:] do term a (fuel - 1)
      return
  if (env.find? n matches some (.ctorInfo _)) ||
      ((env.getProjectionFnInfo? n).map (!·.fromClass)).getD false then
    for a in args do term a (fuel - 1)
    return
  if n == ``Unit.unit then return
  if (n.getString! == "brecOn" || n.getString! == "go" || n.getString! == "recOn") &&
      (isAuxRecursor env n || isAuxRecursor env n.getPrefix) then
    -- Lean defines these from the recursor of the type.
    if let some (.defnInfo d) := env.find? n then
      let old := (← get).recTypes
      modify fun s => { s with recTypes := (if n.getString! == "go" then n.getPrefix.getPrefix else n.getPrefix) :: s.recTypes }
      term (mkAppN (d.value.instantiateLevelParams d.levelParams ls) args).headBeta (fuel - 1)
      modify fun s => { s with recTypes := old }
      return
  if (env.find? n matches some (.recInfo _)) || isAuxRecursor env n then
    -- Case analysis (`casesOn`) and structural recursion (`rec`, `brecOn`).
    let ind := n.getPrefix
    let isCases := isCasesOnRecursor env n
    -- As for a match: the major premise is written only when the
    -- minor premises (the alternatives) write which one was taken.
    let minors ← args.filterM fun a => do return a.isLambda && !(← noData a)
    let distinct ← altsDistinct minors
    let old := (← get).recTypes
    unless isCases do modify fun s => { s with recTypes := ind :: s.recTypes }
    for a in args do
      unless isCases do
        -- A recursion may not carry a value along: its result is not a function, and
        -- its branches use nothing but the parts of the value that it is over.
        if a.isLambda && (← noData a) then
          if ← lambdaTelescope a fun _ b => do
              return (← whnf b).isForall || ((← Core.betaReduce b).find? (·.isForall)).isSome then
            flag "recursion" "the result of the recursion is a function (a value is carried along)"
        else if a.isLambda && a.hasFVar then
          let xs ← (collectFVars {} a).fvarIds.filterM fun x => do return !(← noData (.fvar x))
          unless xs.isEmpty do
            flag "recursion" s!"a branch of the recursion uses {← pp (.fvar xs[0]!)}, which is not a part of the value that the recursion is over"
      if ← noData a then continue
      if a.isLambda then underBinders a isCases (term · (fuel - 1))
      else if distinct || (← path? a).isNone then term a (fuel - 1)
    modify fun s => { s with recTypes := old }
    return
  if collections.contains n then
    for a in args do
      if ← noData a then continue
      let t ← inferType a
      if ← isEncodingType t then encoding a (fuel - 1)
      else if ← isFunctionType t then function a true (fuel - 1)
      else term a (fuel - 1)
    return
  if ← isTask n then
    unfold n ls args (term · (fuel - 1))
    return
  flag "function" s!"{n}"
  for a in args do
    if ← noData a then continue
    if (← inferType a).isForall then continue
    term a (fuel - 1)

/-- Replaces a definition of the task by its body. -/
partial def unfold (n : Name) (ls : List Level) (args : Array Expr) (k : Expr → M Unit) :
    M Unit := do
  match (← getEnv).find? n with
  | some (.defnInfo d) =>
    let old := (← get).owner
    -- Auxiliary definitions (matchers, `_proof`, …) keep the owner that calls them.
    let owner := if n.isInternal || isAuxRecursor (← getEnv) n || isAuxRecursor (← getEnv) n.getPrefix then old else n
    modify fun s => { s with owner := owner }
    k (mkAppN (d.value.instantiateLevelParams d.levelParams ls) args).headBeta
    modify fun s => { s with owner := old }
  | _ => flag "opaque" s!"{n}"

end

run_meta do
  let some (.defnInfo d) := (← getEnv).find? `Spec.enc | IO.println "NO Spec.enc"
  unless ← isEncodingType d.type do IO.println "Spec.enc is not an embedding"; return
  let (_, s) ← (encoding d.value).run {}
  for l in s.out.toArray.qsort (· < ·) do IO.println l
  IO.println "LINT DONE"

end EncodingLint
