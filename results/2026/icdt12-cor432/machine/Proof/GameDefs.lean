import Proof.Enc

/-!
# Computable ingredients of the satisfiability game

For an input `x = ⟨Q, I, a⟩` and the fixed schema `Σ`:
* `cstList x`: the constants of `Q` and of `a`;
* `varList x`: the variables of the rules of `Q` (with repetitions), `nK x` of them;
* `dom x`: the constants followed by `nK x` fresh constants;
* `atomsX sch x`: all well-formed facts over `dom x`;
* a choice of the existential player is a bit word of length `Bsz sch x`, decoded into a rule
  (`decRule`), an assignment of the variables into `dom x` (`decNu`), and a set of facts
  (`decP`);
* `validB` checks that the choice derives a goal, and `premsOf` lists the goals it needs.
-/

namespace ProofDL

open Problem

/-- Look up a key in an association list, with default `0`. -/
def lookupD (l : List (ℕ × ℕ)) (v : ℕ) : ℕ := ((l.find? (fun p => p.1 == v)).map Prod.snd).getD 0

/-- Constants of a term. -/
def termConsts (t : Term) : List ℕ := Term.elim t (fun _ => []) (fun c => [c])

/-- Variables of a term. -/
def termVarsL (t : Term) : List ℕ := Term.elim t (fun v => [v]) (fun _ => [])

/-- Terms of a literal. -/
def litTerms (l : Literal) : List Term :=
  Literal.elim l (fun _ ts => ts) (fun _ ts => ts) (fun s t => [s, t]) (fun _ ts => ts)
    (fun s t => [s, t])

/-- Variables of a rule. -/
def ruleVarsL (r : Rule) : List ℕ :=
  r.headVars ++ r.body.flatMap (fun l => (litTerms l).flatMap termVarsL)

/-- Constants of a program. -/
def progConsts (Q : Program) : List ℕ :=
  Q.rules.flatMap (fun r => r.body.flatMap (fun l => (litTerms l).flatMap termConsts))

def cstList (x : Problem.Instance) : List ℕ := progConsts x.query ++ x.tuple

def varList (x : Problem.Instance) : List ℕ := x.query.rules.flatMap ruleVarsL

def nK (x : Problem.Instance) : ℕ := (varList x).length

def freshList (x : Problem.Instance) : List ℕ :=
  (List.range (nK x)).map (fun i => (cstList x).sum + 1 + i)

def dom (x : Problem.Instance) : List ℕ := cstList x ++ freshList x

/-- All lists of length `k` over `D`. -/
def tuples (D : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => D.flatMap (fun d => (tuples D k).map (fun t => d :: t))

/-- All well-formed facts over `D`. -/
def atoms (sch : Schema) (D : List ℕ) : List Fact :=
  (List.range sch.length).flatMap (fun R => (tuples D (sch.getD R 0)).map (fun t => (R, t)))

def atomsX (sch : Schema) (x : Problem.Instance) : List Fact := atoms sch (dom x)

/-- Index of the first `true` (the length if none). -/
def firstTrue (l : List Bool) : ℕ := (((l.zipIdx).find? (fun p => p.1)).map Prod.snd).getD l.length

def nR (x : Problem.Instance) : ℕ := x.query.rules.length

def nD (x : Problem.Instance) : ℕ := (dom x).length

/-- Number of bits of a choice. -/
def Bsz (sch : Schema) (x : Problem.Instance) : ℕ :=
  nR x + nK x * nD x + (atomsX sch x).length

def decRule (x : Problem.Instance) (buf : List Bool) : Option Rule :=
  x.query.rules[firstTrue (buf.take (nR x))]?

/-- The values chosen in the blocks of `D.length` bits starting at `off`. -/
def blockVals (D : List ℕ) (off K : ℕ) (buf : List Bool) : List ℕ :=
  (List.range K).map (fun i => D.getD (firstTrue ((buf.drop (off + i * D.length)).take D.length))
    (D.headD 0))

def decVals (x : Problem.Instance) (buf : List Bool) : List ℕ :=
  blockVals (dom x) (nR x) (nK x) buf

def decNu (x : Problem.Instance) (buf : List Bool) : List (ℕ × ℕ) :=
  (varList x).zip (decVals x buf)

/-- The elements of `A` selected by the bits. -/
def selectBits (A : List Fact) (bits : List Bool) : List Fact :=
  ((A.zip bits).filter (fun p => p.2)).map Prod.fst

def decP (sch : Schema) (x : Problem.Instance) (buf : List Bool) : List Fact :=
  selectBits (atomsX sch x) (buf.drop (nR x + nK x * nD x))

/-- Value of a term under an assignment given as an association list. -/
def evalT (al : List (ℕ × ℕ)) (t : Term) : ℕ := Term.elim t (lookupD al) id

/-- A goal: an IDB symbol, a tuple, and optionally the set of facts to agree with. -/
abbrev Goal : Type := IdbSym × List ℕ × Option (List Fact)

def litOK (al : List (ℕ × ℕ)) (P : List Fact) (l : Literal) : Bool :=
  Literal.elim l
    (fun R ts => decide ((R, ts.map (evalT al)) ∈ P))
    (fun _ _ => true)
    (fun s t => decide (evalT al s = evalT al t))
    (fun R ts => !decide ((R, ts.map (evalT al)) ∈ P))
    (fun s t => !decide (evalT al s = evalT al t))

def agreeB (A : List Fact) (H : List ℕ) (Pg : Option (List Fact)) (P : List Fact) : Bool :=
  Pg.elim true (fun Pg' => A.all (fun f =>
    !(f.2.all (fun c => decide (c ∈ H))) || (decide (f ∈ Pg') == decide (f ∈ P))))

def validB (sch : Schema) (x : Problem.Instance) (g : Goal) (r : Rule) (al : List (ℕ × ℕ))
    (P : List Fact) : Bool :=
  decide (r.headSym = g.1) && decide (r.headVars.map (lookupD al) = g.2.1) &&
    r.body.all (litOK al P) && agreeB (atomsX sch x) (g.2.1 ++ cstList x) g.2.2 P

def premsOf (r : Rule) (al : List (ℕ × ℕ)) (P : List Fact) : List Goal :=
  r.body.flatMap (fun l => Literal.elim l (fun _ _ => []) (fun S ts => [(S, ts.map (evalT al), some P)])
    (fun _ _ => []) (fun _ _ => []) (fun _ _ => []))


open Turing.MultiTapeTM Spec

/-- Encoding of goals. -/
def encGoal : Goal ↪ List Bool := encPair encIdb (encPair (encList encNat) (encOption (encList encFact)))

/-! ### Positions of the game -/

/-- The phase of a position: the existential player fills the choice buffer for a goal, or the
universal player fills the buffer selecting one of the premises. -/
abbrev Phase : Type := (Goal × List Bool) ⊕ (List Goal × List Bool)

/-- A position without its move cell: the input, the depth counter and the phase. -/
abbrev Rest : Type := Problem.Instance × ℕ × Phase

def encPhase : Phase ↪ List Bool :=
  encSum (encPair encGoal (encList encBool)) (encPair (encList encGoal) (encList encBool))

def encRest : Rest ↪ List Bool := encPair Spec.enc (encPair encNat encPhase)

/-- A typed position: the move cell and the rest. -/
abbrev Pos : Type := Bool × Rest

/-- The word of a position: the player, the move cell, then the encoded rest. -/
def posWord (b : Bool) (r : Rest) : List Bool := r.2.2.isRight :: b :: encRest r

def encPos : Pos ↪ List Bool :=
  ⟨fun p => posWord p.1 p.2, by
    rintro ⟨b, r⟩ ⟨b', r'⟩ h
    simp only [posWord, List.cons.injEq] at h
    rw [h.2.1, encRest.injective h.2.2]⟩

theorem encPos_apply (p : Pos) : encPos p = posWord p.1 p.2 := rfl

/-- After a full choice buffer: the existential player loses on an invalid choice, wins when
the choice has no premises, and otherwise the universal player selects a premise (if the
depth allows). -/
def stepE (sch : Schema) (x : Problem.Instance) (c : ℕ) (g : Goal) (buf : List Bool) :
    List Bool :=
  (decRule x buf).elim [false] (fun r =>
    if validB sch x g r (decNu x buf) (decP sch x buf) then
      (if (premsOf r (decNu x buf) (decP sch x buf)).isEmpty then [true]
       else if c = 0 then [false]
       else posWord false (x, c, Sum.inr (premsOf r (decNu x buf) (decP sch x buf), [])))
    else [false])

/-- After a full selection buffer: the premise at the first `true` (the universal player loses
if there is none). -/
def stepU (x : Problem.Instance) (c : ℕ) (ps : List Goal) (buf : List Bool) : List Bool :=
  (ps[firstTrue buf]?).elim [true] (fun g => posWord false (x, c - 1, Sum.inl (g, [])))

/-- The update of the game on typed positions. -/
def Fpos (sch : Schema) (p : Pos) : List Bool :=
  p.2.2.2.elim
    (fun q => if (q.2 ++ [p.1]).length < Bsz sch p.2.1 then
        posWord false (p.2.1, p.2.2.1, Sum.inl (q.1, q.2 ++ [p.1]))
      else stepE sch p.2.1 p.2.2.1 q.1 (q.2 ++ [p.1]))
    (fun q => if (q.2 ++ [p.1]).length < q.1.length then
        posWord false (p.2.1, p.2.2.1, Sum.inr (q.1, q.2 ++ [p.1]))
      else stepU p.2.1 p.2.2.1 q.1 (q.2 ++ [p.1]))

end ProofDL
