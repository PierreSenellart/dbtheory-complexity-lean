import Proof.Basic
import Spec
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography

/-!
# The game deciding model checking of linear FC-Datalog

The nondeterministic algorithm of Lemma 3.8/3.13 of the paper follows a derivation top down. For a
linear program, a derivation of a fact is a chain of facts of one strongly connected component,
each obtained from the next by a rule whose other relation atoms belong to lower components. We
play it as a game of polynomially many rounds: chains are split at midpoints (Savitch), and the
universal player chooses which lower fact to verify next.

Moves are bit strings of length `blockLen n` (for `n` the length of the encoded instance), read as
`slots n` numbers below `width n`, each the position of the first `true` bit of a block of
`width n` bits.
-/

open Problem

namespace Mem

/-- A fact: a relation symbol and a tuple of words. -/
abbrev Fact := ℕ × List Word

/-- A goal: a level, a source and a target (`none` is the end of a chain). -/
abbrev Goal := ℕ × Option Fact × Option Fact

/-- A play: the outcome once it is decided, and the current goal. -/
abbrev Play := Option Bool × Goal

/-! ### Views of symbols and atoms as sums -/

def symView : Sym → ℕ ⊕ ℕ
  | .term a => .inl a
  | .var x => .inr x

def atomView : Atom → (ℕ × Pattern) ⊕ (ℕ × List ℕ)
  | .eq x α => .inl (x, α)
  | .rel R ys => .inr (R, ys)

/-! ### Parameters -/

def width (n : ℕ) : ℕ := n + 1
def slots (n : ℕ) : ℕ := 2 * n + 4
def blockLen (n : ℕ) : ℕ := width n * slots n
def levels (n : ℕ) : ℕ := blockLen n
def fuel (n : ℕ) : ℕ := (n + 2) * (levels n + 2)

/-! ### Reading a move -/

/-- The `k`-th number of a move: the position of the first `true` bit of its `k`-th block. -/
def num (W : ℕ) (x : List Bool) (k : ℕ) : ℕ := ((x.drop (W * k)).take W).idxOf true

/-- The numbers of a move. -/
def nums (W L : ℕ) (x : List Bool) : List ℕ := (List.range L).map (num W x)

/-- The factor of `w` of length `l` from position `i`. -/
def fac (w : Word) (i l : ℕ) : Word := (w.drop i).take l

/-- The substitution named by the numbers `ns`: the universe variable is mapped to the word, and
the `j`-th body variable to the factor with position `ns[2j]` and length `ns[2j+1]`. -/
def substV (w : Word) (u : ℕ) (bv ns : List ℕ) (v : ℕ) : Word :=
  if v = u then w else fac w (ns.getD (2 * bv.idxOf v) 0) (ns.getD (2 * bv.idxOf v + 1) 0)

theorem fac_infix (w : Word) (i l : ℕ) : fac w i l <:+: w :=
  ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

theorem substV_infix (w : Word) (u : ℕ) (bv ns : List ℕ) (v : ℕ) : substV w u bv ns v <:+: w := by
  unfold substV; split
  · exact List.infix_refl _
  · exact fac_infix _ _ _

/-- The image of a symbol. -/
def symImg (w : Word) (u : ℕ) (bv ns : List ℕ) (s : Sym) : Word :=
  (symView s).elim (fun a => [a]) (fun x => substV w u bv ns x)

/-- The image of a pattern. -/
def applyS (w : Word) (u : ℕ) (bv ns : List ℕ) (α : Pattern) : Word :=
  α.flatMap (symImg w u bv ns)

/-- A pattern equation holds (relation atoms pass). -/
def eqOk (w : Word) (u : ℕ) (bv ns : List ℕ) (a : Atom) : Bool :=
  (atomView a).elim (fun p => decide (substV w u bv ns p.1 = applyS w u bv ns p.2)) (fun _ => true)

/-- The fact of a relation atom (none for a pattern equation). -/
def relFact (w : Word) (u : ℕ) (bv ns : List ℕ) (a : Atom) : List Fact :=
  (atomView a).elim (fun _ => []) (fun p => [(p.1, p.2.map (substV w u bv ns))])

/-- The facts of the relation atoms at positions other than `d`. -/
def sideFacts (w : Word) (u : ℕ) (bv ns : List ℕ) (body : List Atom) (d : ℕ) : List Fact :=
  body.zipIdx.flatMap fun p => if p.2 = d then [] else relFact w u bv ns p.1

/-- The default atom, a pattern equation. -/
def dfltAtom : Atom := .eq 0 []

/-- The default rule. -/
def dfltRule : Rule := ⟨0, [], []⟩

/-- The designated atom matches the target. -/
def desigOk (w : Word) (u : ℕ) (bv ns : List ℕ) (body : List Atom) (d : ℕ) (G : Option Fact) :
    Bool :=
  G.elim (decide (body.length ≤ d)) fun g => decide (relFact w u bv ns (body.getD d dfltAtom) = [g])

/-- The rule named by a move. -/
def moveRule (n : ℕ) (I : Instance) (x : List Bool) : Rule :=
  I.program.rules.getD ((nums (width n) (slots n) x).getD 0 0) dfltRule

/-- The designated position named by a move. -/
def moveDesig (n : ℕ) (x : List Bool) : ℕ := (nums (width n) (slots n) x).getD 1 0

/-- The numbers of the substitution named by a move. -/
def moveVals (n : ℕ) (x : List Bool) : List ℕ := (nums (width n) (slots n) x).drop 2

/-- The substitution named by a move. -/
def moveSubst (n : ℕ) (I : Instance) (x : List Bool) : ℕ → Word :=
  substV I.word I.program.univ (moveRule n I x).bodyVars (moveVals n x)

/-- **A move of a step is legal**: it names a rule, with head the source fact, whose pattern
equations hold, and whose designated atom is the target (or no atom, for the end of a chain). -/
def stepOk (n : ℕ) (I : Instance) (f : Fact) (G : Option Fact) (x : List Bool) : Bool :=
  decide ((nums (width n) (slots n) x).getD 0 0 < I.program.rules.length) &&
    decide ((moveRule n I x).headRel = f.1) &&
    decide ((moveRule n I x).headArgs.map
      (substV I.word I.program.univ (moveRule n I x).bodyVars (moveVals n x)) = f.2) &&
    (moveRule n I x).body.all (eqOk I.word I.program.univ (moveRule n I x).bodyVars
      (moveVals n x)) &&
    desigOk I.word I.program.univ (moveRule n I x).bodyVars (moveVals n x) (moveRule n I x).body
      (moveDesig n x) G

/-- The facts of the other relation atoms of a step. -/
def stepSide (n : ℕ) (I : Instance) (x : List Bool) : List Fact :=
  sideFacts I.word I.program.univ (moveRule n I x).bodyVars (moveVals n x) (moveRule n I x).body
    (moveDesig n x)

/-- The arguments of the fact named by a move: factors given by pairs of numbers. -/
def factArgs (w : Word) (ns : List ℕ) (a : ℕ) : List Word :=
  (List.range a).map fun k => fac w (ns.getD (2 * k + 1) 0) (ns.getD (2 * k + 2) 0)

/-- **The fact named by a move**: a rule and the factors of its head arguments, or `none` when no
rule is named. -/
def decodeFact (n : ℕ) (I : Instance) (x : List Bool) : Option Fact :=
  if (nums (width n) (slots n) x).getD 0 0 < I.program.rules.length then
    some ((moveRule n I x).headRel,
      factArgs I.word (nums (width n) (slots n) x) (moveRule n I x).headArgs.length)
  else none

/-- **A round of the game** on goal `(k, F, G)`, with the existential move `x` and the universal
move `y`. At a positive level, `x` names a midpoint and `y` chooses a half. At level `0`, the goal
is won if `F = G`; otherwise `x` must be a legal step from `F` to `G`, and `y` chooses one of the
facts of the other relation atoms, to be derived from the top level. -/
def next (n : ℕ) (I : Instance) (g : Goal) (x y : List Bool) : Play :=
  if g.1 = 0 then
    if g.2.1 = g.2.2 then (some true, g) else
    g.2.1.elim (some false, g) fun f =>
      if stepOk n I f g.2.2 x then
        if num (width n) y 0 < (stepSide n I x).length then
          (none, (levels n, some ((stepSide n I x).getD (num (width n) y 0) (0, [])), none))
        else (some true, g)
      else (some false, g)
  else if y.headD false then (none, (g.1 - 1, decodeFact n I x, g.2.2))
  else (none, (g.1 - 1, g.2.1, decodeFact n I x))

/-- **A round of `4 * B` single-bit moves**: a decided play stays decided; otherwise the
existential player's bits of the first half and the universal player's bits of the second half
are the moves of a round of the game. -/
def roundStep (n : ℕ) (I : Instance) (st : Play) (blk : List Bool) : Play :=
  if st.1.isSome then st
  else next n I st.2 (Cslib.Complexity.GeneralizedGeography.moverBits (blockLen n) true blk)
    (Cslib.Complexity.GeneralizedGeography.moverBits (blockLen n) false (blk.drop (2 * blockLen n)))

/-- The first `R` rounds of `4 * B` single-bit moves. -/
def rounds (B R : ℕ) (z : List Bool) : List (List Bool) :=
  (List.range R).map fun r => (z.drop (4 * B * r)).take (4 * B)

/-- The initial goal: derive `Ans()` from the top level. -/
def initGoal (n : ℕ) (I : Instance) : Goal := (levels n, some (I.program.ans, []), none)

/-- The replay of a play. -/
def replay (n : ℕ) (I : Instance) (z : List Bool) : Play :=
  (rounds (blockLen n) (fuel n) z).foldl (roundStep n I) (none, initGoal n I)

/-- The length of the encoded instance. -/
@[irreducible] def encLen (I : Instance) : ℕ := (Spec.enc I).length

theorem encLen_eq (I : Instance) : encLen I = (Spec.enc I).length := by unfold encLen; rfl

/-- The existential player wins the play `z` on instance `I`. -/
def gameValue (p : Instance × List Bool) : Bool :=
  (replay (encLen p.1) p.1 p.2).1.getD false

end Mem
