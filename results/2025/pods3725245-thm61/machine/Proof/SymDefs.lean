import Proof.Gadget

/-!
# Symbolic gadgets

A symbolic gadget is a small graph whose edges are labeled by sequences of symbols; a symbol
stands for a letter, a non-empty word or a possibly empty word. Its expansion, for an
interpretation `σ` of the symbols, replaces each edge by a path labeled by the corresponding
word. A Boolean checker, evaluated by the kernel, verifies the conditions of a gadget
symbolically, exhaustively enumerating the walks of the (acyclic) graph, in the style of the
verification program of the paper.
-/

namespace Res

/-- A symbolic gadget. `kind s` is `0` for a letter, `1` for a non-empty word, `2` for a possibly
empty word. `mid` lists the inner facts of the odd path as `(edge, isLast)`; `mt` gives, for each
pair of consecutive facts of the path, the edges of a match (and whether it is special, i.e. not
labeled by a known word); `phi` gives, for each edge, the index of the path fact dominating it. -/
structure MG where
  edges : List (ℕ × List ℕ × ℕ)
  kind : List ℕ
  fin : ℕ
  fout : ℕ
  mid : List (ℕ × Bool)
  known : List (List ℕ)
  noinf : List (List ℕ)
  mt : List (List ℕ × Bool)
  phi : List ℕ

namespace MG

variable (G : MG)

def E : ℕ := G.edges.length
def src (e : ℕ) : ℕ := (G.edges.getD e (0, [], 0)).1
def syms (e : ℕ) : List ℕ := (G.edges.getD e (0, [], 0)).2.1
def dst (e : ℕ) : ℕ := (G.edges.getD e (0, [], 0)).2.2
def isL (s : ℕ) : Bool := G.kind.getD s 2 == 0
def isNE (s : ℕ) : Bool := G.kind.getD s 2 == 0 || G.kind.getD s 2 == 1
def spath : List (ℕ × Bool) := (G.fin, false) :: (G.mid ++ [(G.fout, false)])

def consec : List ℕ → Bool
  | e :: f :: l => (G.dst e == G.src f) && consec (f :: l)
  | _ => true

/-- Extending a walk at the front. -/
def canPre (e : ℕ) : List ℕ → Bool
  | [] => true
  | f :: _ => G.dst e == G.src f

/-- All consecutive walks with exactly `n` edges. -/
def Wk : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (Wk n).flatMap (fun w => ((List.range G.E).filter (fun e => G.canPre e w)).map
      (fun e => e :: w))

def allW : List (List ℕ) := (List.range G.E).flatMap (fun n => G.Wk (n + 1))

/-- The path fact `p` is guaranteed to be in every real walk following `w` with the given
fullness of its ends. -/
def guar' (w : List ℕ) (f0 fr : Bool) (p : ℕ × Bool) : Bool :=
  if w.length = 1 then f0 && fr && (p.1 == w.headD 0)
  else ((w.drop 1).dropLast.contains p.1) || ((p.1 == w.headD 0) && (p.2 || f0)) ||
    ((p.1 == w.getLastD 0) && (!p.2 || fr))

def hasPair (w : List ℕ) (f0 fr : Bool) : Bool :=
  (List.range (G.spath.length - 1)).any (fun j =>
    guar' w f0 fr (G.spath.getD j (0, false)) && guar' w f0 fr (G.spath.getD (j + 1) (0, false)))

def seqOf (w : List ℕ) : List ℕ := w.flatMap G.syms

/-- Occurrences of `p` in `s`. -/
def occ (p s : List ℕ) : List ℕ :=
  (List.range (s.length + 1)).filter (fun o => (s.drop o).take p.length == p)

/-- Some symbol of `s` outside of `[o, o + len)` is non-empty. -/
def outNE (s : List ℕ) (o len : ℕ) : Bool :=
  (List.range s.length).any (fun i => (decide (i < o) || decide (o + len ≤ i)) && G.isNE (s.getD i 0))

def rule1 (w : List ℕ) (f0 fr : Bool) : Bool :=
  G.known.any (fun K => (occ (G.seqOf w) K).any (fun o =>
    (!f0 || !fr) || G.outNE K o (G.seqOf w).length))

def rule2 (w : List ℕ) : Bool :=
  G.noinf.any (fun N => !(occ (G.seqOf w) N).isEmpty)

/-- Guaranteed symbols of the first edge of a walk, and whether some real letters are known
before them. -/
def lpart (e : ℕ) (f0 : Bool) : List ℕ × Bool :=
  if f0 then (G.syms e, false) else
    if G.isL ((G.syms e).getLastD 0) then ([(G.syms e).getLastD 0], false) else ([], true)

/-- Guaranteed symbols of the last edge of a walk. -/
def rpart (e : ℕ) (fr : Bool) : List ℕ × Bool :=
  if fr then (G.syms e, false) else
    if G.isL ((G.syms e).headD 0) then ([(G.syms e).headD 0], false) else ([], true)

/-- Guaranteed symbols of the walk, and whether some real letters are known before / after. -/
def gs (w : List ℕ) (f0 fr : Bool) : List ℕ × Bool × Bool :=
  if w.length = 1 then (G.syms (w.headD 0), false, false) else
  ((G.lpart (w.headD 0) f0).1 ++ ((w.drop 1).dropLast.flatMap G.syms) ++
    (G.rpart (w.getLastD 0) fr).1, (G.lpart (w.headD 0) f0).2, (G.rpart (w.getLastD 0) fr).2)

def rule3 (w : List ℕ) (f0 fr : Bool) : Bool :=
  (w.length != 1 || (f0 && fr)) &&
    G.known.any (fun K => (occ K (G.gs w f0 fr).1).any (fun o =>
      (G.gs w f0 fr).2.1 || (G.gs w f0 fr).2.2 || G.outNE (G.gs w f0 fr).1 o K.length))

def flagOK (w : List ℕ) (f0 fr : Bool) : Bool :=
  G.hasPair w f0 fr || G.rule1 w f0 fr || G.rule2 w || G.rule3 w f0 fr

/-- The edge consists of a single letter. -/
def single (e : ℕ) : Bool :=
  match G.syms e with
  | [s] => G.isL s
  | _ => false

def walkOK (w : List ℕ) : Bool :=
  if w.length = 1 then G.flagOK w true true && (G.single (w.headD 0) || G.flagOK w false false)
  else [true, false].all (fun f0 => [true, false].all (fun fr =>
    (!f0 && G.single (w.headD 0)) || (!fr && G.single (w.getLastD 0)) || G.flagOK w f0 fr))

/-- All real facts of the edge are facts of the path. -/
def allPair (e : ℕ) : Bool :=
  match G.syms e with
  | [s] => G.isL s && G.spath.any (fun p => p.1 == e)
  | [s1, s2] => G.isL s1 && G.isL s2 && G.spath.contains (e, false) && G.spath.contains (e, true)
  | _ => false

def matchOK (j : ℕ) (P : List ℕ) (sp : Bool) : Bool :=
  !P.isEmpty && G.consec P && P.all (fun e => decide (e < G.E)) &&
    (sp || G.known.contains (G.seqOf P)) &&
    P.all (fun e => (List.range G.spath.length).all (fun k =>
        (G.spath.getD k (0, false)).1 != e || k == j || k == j + 1) &&
      (G.allPair e || G.phi.getD e 0 == j || G.phi.getD e 0 == j + 1))

def special : List ℕ := [G.src G.fin, G.dst G.fin, G.src G.fout, G.dst G.fout]

def structOK : Bool :=
  (List.range G.E).all (fun e => (G.syms e).any G.isNE) &&
  decide (G.fin < G.E) && decide (G.fout < G.E) && G.single G.fin &&
  (G.syms G.fout == G.syms G.fin) &&
  decide G.special.Nodup &&
  (List.range G.E).all (fun e => e == G.fin || e == G.fout ||
    (!G.special.contains (G.dst e) && G.src e != G.src G.fin && G.src e != G.src G.fout)) &&
  decide ((List.range G.E).map (fun e => (G.src e, G.dst e))).Nodup &&
  decide (G.spath.map Prod.fst).Nodup &&
  G.spath.all (fun p => decide (p.1 < G.E)) &&
  (G.mid.length % 2 == 0)

def check : Bool :=
  G.structOK && (G.Wk (G.E + 1)).isEmpty && G.allW.all G.walkOK &&
  (G.mt.length == G.spath.length - 1) &&
  (List.range G.mt.length).all (fun j => G.matchOK j (G.mt.getD j ([], false)).1
    (G.mt.getD j ([], false)).2)

/-! ### Expansion -/

variable (σ : ℕ → List ℕ)

def word (e : ℕ) : List ℕ := (G.syms e).flatMap σ
def m (e : ℕ) : ℕ := (G.word σ e).length
def node (e j : ℕ) : ℕ :=
  if j = 0 then 2 * G.src e else if j = G.m σ e then 2 * G.dst e else 2 * Nat.pair e j + 1
def rfact (e j : ℕ) : Problem.Fact := (G.node σ e j, (G.word σ e).getD j 0, G.node σ e (j + 1))
def rf (e : ℕ) : List Problem.Fact := (List.range (G.m σ e)).map (G.rfact σ e)
def RD : List Problem.Fact := (List.range G.E).flatMap (G.rf σ)
def pfact (p : ℕ × Bool) : Problem.Fact := if p.2 then G.rfact σ p.1 (G.m σ p.1 - 1) else G.rfact σ p.1 0
def bnd : ℕ := ((G.RD σ).map (fun f => max f.1 f.2.2)).foldr max 0 + 1
def phiR (f : Problem.Fact) : Problem.Fact :=
  match (List.range G.E).find? (fun e => (G.rf σ e).contains f) with
  | some e => G.pfact σ (G.spath.getD (G.phi.getD e 0) (0, false))
  | none => f

/-- The semantic gadget of the expansion. -/
def toSG : SG where
  D := G.RD σ
  sin := 2 * G.src G.fin
  tin := 2 * G.dst G.fin
  sout := 2 * G.src G.fout
  tout := 2 * G.dst G.fout
  a := (G.word σ G.fin).headD 0
  C := G.bnd σ
  mid := G.mid.map (G.pfact σ)
  phi := G.phiR σ

end MG

end Res
