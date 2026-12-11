import Proof.FrameMain

/-!
# The gadget for `∀∃`-CNF formulas

The query `δ₁ ∧ γ₂` built from a quantified CNF formula `∀ X ∃ Y φ` (the
library's `QBFPi 2`), with coordinates `(c, x, z)`.

Variables of `δ₁`:
* `n0`, `n1`: the two Boolean values (for the existential variables);
* `g x` (for `x` in the universal block): carries the choice atom
  `g x —t+f→ g x`, whose letter is the value of `x` in the expansion;
* `s m (c, x)`: the selector of the clause `c` saying that its literal on `x`
  is true, for the reason `m`: `pu` (positive, universal part true), `pe`
  (positive, existential part true), `ng` (negative, both parts false).

Variables of `γ₂`: `c c` (a clause), `y x` (the existential value of `x`),
`rp (c, x)` and `rn (c, x)` (readers of the universal value of `x`).

A homomorphism from `γ₂` to an expansion of `δ₁` maps `c c` to a selector of
`c`, and the atoms around it check that the selected literal is true.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PQ

open PF PF.Gadget

/-- The reasons for a literal to be true. -/
inductive Mode where
  | pu | pe | ng
  deriving DecidableEq

instance : Fintype Mode := ⟨{.pu, .pe, .ng}, fun x => by cases x <;> simp⟩

/-- Variable kinds. -/
inductive VK where
  | n0 | n1 | g | s (m : Mode) | c | y | rp | rn
  deriving DecidableEq

instance : Fintype VK :=
  ⟨{.n0, .n1, .g, .s .pu, .s .pe, .s .ng, .c, .y, .rp, .rn}, fun x => by
    cases x <;> (try rename_i m; cases m) <;> simp⟩

/-- Letter kinds. -/
inductive LK where
  | t | f | sel | ev | lp | ln
  deriving DecidableEq

instance : Fintype LK := ⟨{.t, .f, .sel, .ev, .lp, .ln}, fun x => by cases x <;> simp⟩

/-- Atom kinds. -/
inductive AK where
  | choice | n0t | n0f | sel (m : Mode) | ev1 (m : Mode) | ev0 (m : Mode) | lp (m : Mode) | lpg
  | ln (m : Mode) | lng
  | csel | cev | clp | rpt | cln | rnf
  deriving DecidableEq

instance : Fintype AK :=
  ⟨{.choice, .n0t, .n0f, .sel .pu, .sel .pe, .sel .ng, .ev1 .pu, .ev1 .pe, .ev1 .ng,
    .ev0 .pu, .ev0 .pe, .ev0 .ng, .lp .pu, .lp .pe, .lp .ng, .lpg, .ln .pu, .ln .pe, .ln .ng,
    .lng, .csel, .cev, .clp, .rpt, .cln, .rnf}, fun x => by
    cases x <;> (try rename_i m; cases m) <;> simp⟩

/-- The domain of a selector. -/
def sdom : Mode → Lq.Formula (Fin 3)
  | .pu => clF 0 ⊓ posF 0 1 ⊓ blkF 0 1
  | .pe => clF 0 ⊓ posF 0 1 ⊓ blkF 1 1
  | .ng => clF 0 ⊓ negF 0 1

/-- `z ≠ x` when the mode is `m`. -/
def neqIf (m m' : Mode) : Lq.Formula (Fin 3) := if m = m' then ∼(eqF 1 2) else ⊤

/-- The coordinate `2`. -/
def k2 : Sel := fun _ => 2
/-- The coordinate `1`. -/
def k1 : Sel := fun _ => 1

/-- The gadget. -/
def G : Gadget VK AK LK where
  var_ar
    | .n0 | .n1 => 0
    | .g | .c | .y => 1
    | .s _ | .rp | .rn => 2
  atom_ar
    | .choice | .csel => 1
    | .n0t | .n0f => 0
    | .sel _ | .lpg | .lng | .cev | .clp | .rpt | .cln | .rnf => 2
    | .ev1 _ | .ev0 _ | .lp _ | .ln _ => 3
  let_ar
    | .t | .f => 0
    | _ => 1
  vdom
    | .n0 | .n1 | .y => ⊤
    | .g => blkF 0 0
    | .s m => sdom m
    | .c => clF 0
    | .rp => clF 0 ⊓ posF 0 1 ⊓ blkF 0 1
    | .rn => clF 0 ⊓ negF 0 1 ⊓ blkF 0 1
  adom
    | .choice => blkF 0 0
    | .n0t | .n0f => ⊤
    | .sel m => sdom m
    | .ev1 m => sdom m ⊓ (posF 0 2 ⊔ negF 0 2) ⊓ blkF 1 2 ⊓ neqIf m .ng
    | .ev0 m => sdom m ⊓ (posF 0 2 ⊔ negF 0 2) ⊓ blkF 1 2 ⊓ neqIf m .pe
    | .lp m => sdom m ⊓ posF 0 2 ⊓ blkF 0 2 ⊓ neqIf m .pu
    | .lpg => sdom .pu
    | .ln m => sdom m ⊓ negF 0 2 ⊓ blkF 0 2 ⊓ neqIf m .ng
    | .lng => sdom .ng ⊓ blkF 0 1
    | .csel => clF 0
    | .cev => clF 0 ⊓ (posF 0 1 ⊔ negF 0 1) ⊓ blkF 1 1
    | .clp | .rpt => clF 0 ⊓ posF 0 1 ⊓ blkF 0 1
    | .cln | .rnf => clF 0 ⊓ negF 0 1 ⊓ blkF 0 1
  ldom _ := ⊤
  d1
    | .n0 | .n1 | .g | .s _ => true
    | _ => false
  src
    | .choice => (.g, id)
    | .n0t | .n0f => (.n0, id)
    | .sel m | .ev1 m | .ev0 m | .lp m | .ln m => (.s m, id)
    | .lpg => (.s .pu, id)
    | .lng => (.s .ng, id)
    | .csel | .cev | .clp | .cln => (.c, id)
    | .rpt => (.rp, id)
    | .rnf => (.rn, id)
  tgt
    | .choice => (.g, id)
    | .n0t | .n0f => (.n0, id)
    | .sel m => (.s m, id)
    | .ev1 _ => (.n1, id)
    | .ev0 _ | .lp _ | .ln _ => (.n0, id)
    | .lpg | .lng => (.g, k1)
    | .csel => (.c, id)
    | .cev => (.y, k1)
    | .clp | .rpt => (.rp, id)
    | .cln | .rnf => (.rn, id)
  l1
    | .choice | .n0t | .rpt => (.t, id)
    | .n0f | .rnf => (.f, id)
    | .sel _ | .csel => (.sel, id)
    | .ev1 _ | .ev0 _ => (.ev, k2)
    | .lp _ => (.lp, k2)
    | .ln _ => (.ln, k2)
    | .lpg | .clp => (.lp, k1)
    | .lng | .cln => (.ln, k1)
    | .cev => (.ev, k1)
  l2
    | .choice => some (.f, id)
    | _ => none

end PQ
