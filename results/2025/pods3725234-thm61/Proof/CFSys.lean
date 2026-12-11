import Proof.IPGenMain
import Proof.Grid2
import Spec

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The linear system certifying a counterfactual

The numbers of the system (all scaled by a common denominator `Δ`):

* `DEL`: `Δ`; `V (u, c, q)`, `V2 (u, c, q)`: `2^rank(q) · Δ / den(u,c)` (shifted copies);
  `E (u, c)`: `|num(u,c)| · Δ / den(u,c)`, the scaled absolute value of the entry — the entry
  `(x, x)` standing for `ℓ`;
* `YP c`, `YM c`: the positive and negative parts of `Δ · y_c`;
* for a slot `z` (a point, or the coordinate `c` itself for `y`), a point `u` and a coordinate
  `c`: `PP`, `QQ` with `PP − QQ = Δ (z_c − u_c)` and `PP · QQ = 0` (forced by the bit `s` and
  the slacks `SP`, `SQ`), and the auxiliary `H`;
* `TOT (z, u)`: `Δ · d(z, u)` (the slot `y` written `(u, u)`); `CS`, `DSS`, `SC`, `H2`: slacks;
* the bits `Z (u, w)`: the point `u` is the selected farthest point for `x` (`w = x`) or for
  `y` (`w = u`).
-/

namespace CF.Sys

open FirstOrder Language Structure DescriptiveComplexity IPGen

/-- Number families. -/
inductive NF : Type
  | DEL | V | V2 | E | YP | YM | PP | QQ | H | SP | SQ | TOT | CS | DSS | SC | H2
  deriving DecidableEq

instance : Fintype NF :=
  ⟨{.DEL, .V, .V2, .E, .YP, .YM, .PP, .QQ, .H, .SP, .SQ, .TOT, .CS, .DSS, .SC, .H2},
    by intro x; cases x <;> simp⟩

/-- Bit families. -/
inductive BF : Type
  | s | Z
  deriving DecidableEq

instance : Fintype BF := ⟨{.s, .Z}, by intro x; cases x <;> simp⟩

/-- Row families. -/
inductive RF : Type
  | wf | dup | chain | dprod | nprod | abs1 | abs2 | bndP | bndQ | tot | cost | dist
  | selx | sely | side | cmp1 | cmp2
  deriving DecidableEq

instance : Fintype RF :=
  ⟨{.wf, .dup, .chain, .dprod, .nprod, .abs1, .abs2, .bndP, .bndQ, .tot, .cost, .dist,
    .selx, .sely, .side, .cmp1, .cmp2}, by intro x; cases x <;> simp⟩

/-! ### Formula builders over the ordered expansion -/

/-- The ordered vocabulary. -/
abbrev LC : Language := LO Spec.cfLang

/-- The symbol `pos` in the ordered vocabulary. -/
abbrev sPos : LC.Relations 1 := Sum.inl Spec.cfPos
/-- The symbol `neg`. -/
abbrev sNeg : LC.Relations 1 := Sum.inl Spec.cfNeg
/-- The symbol `query`. -/
abbrev sQuery : LC.Relations 1 := Sum.inl Spec.cfQuery
/-- The symbol `coord`. -/
abbrev sCoord : LC.Relations 1 := Sum.inl Spec.cfCoord
/-- The symbol `bitpos`. -/
abbrev sBitpos : LC.Relations 1 := Sum.inl Spec.cfBitpos
/-- The symbol `le`. -/
abbrev sLe : LC.Relations 2 := Sum.inl Spec.cfLe
/-- The symbol `sgn`. -/
abbrev sSgn : LC.Relations 2 := Sum.inl Spec.cfSgn
/-- The symbol `numBit`. -/
abbrev sNumBit : LC.Relations 3 := Sum.inl Spec.cfNumBit
/-- The symbol `denBit`. -/
abbrev sDenBit : LC.Relations 3 := Sum.inl Spec.cfDenBit
/-- The symbol `ellNum`. -/
abbrev sEllNum : LC.Relations 1 := Sum.inl Spec.cfEllNum
/-- The symbol `ellDen`. -/
abbrev sEllDen : LC.Relations 1 := Sum.inl Spec.cfEllDen

section Builders

variable {α : Type}

/-- A unary symbol of the vocabulary. -/
def u1 (R : LC.Relations 1) (x : α) : LC.Formula α :=
  Relations.formula₁ R (Term.var x)
/-- A binary symbol. -/
def u2 (R : LC.Relations 2) (x y : α) : LC.Formula α :=
  Relations.formula₂ R (Term.var x) (Term.var y)
/-- A ternary symbol. -/
def u3 (R : LC.Relations 3) (x y z : α) : LC.Formula α :=
  Relations.formula R ![Term.var x, Term.var y, Term.var z]

/-- `x = y`. -/
def eqF (x y : α) : LC.Formula α := Term.equal (Term.var x) (Term.var y)

/-- A point. -/
def ptF (x : α) : LC.Formula α := u1 sPos x ⊔ (u1 sNeg x ⊔ u1 sQuery x)
/-- A point of `S⁺` or `S⁻`. -/
def pnF (x : α) : LC.Formula α := u1 sPos x ⊔ u1 sNeg x

/-- A bit position. -/
def bpF (x : α) : LC.Formula α := u1 sBitpos x
/-- The order of the bit positions. -/
def lecF (x y : α) : LC.Formula α := u2 sLe x y

/-- `q'` is the bit position right above `q`. -/
noncomputable def succPF (q q' : α) : LC.Formula α :=
  fo%[q, q'] bpF⟨q⟩ ∧ bpF⟨q'⟩ ∧ lecF⟨q, q'⟩ ∧ ¬ eqF⟨q, q'⟩ ∧
    ∀ r, bpF⟨r⟩ → lecF⟨q, r⟩ → lecF⟨r, q'⟩ → eqF⟨r, q⟩ ∨ eqF⟨r, q'⟩

/-- An entry: a point and a coordinate, or the pair `(x, x)` standing for `ℓ`. -/
def entF (u c : α) : LC.Formula α :=
  (ptF u ⊓ u1 sCoord c) ⊔ (u1 sQuery u ⊓ eqF c u)

/-- A numerator bit of an entry. -/
def nbF (u c q : α) : LC.Formula α :=
  (u1 sCoord c ⊓ u3 sNumBit u c q) ⊔
    (u1 sQuery u ⊓ (eqF c u ⊓ u1 sEllNum q))

/-- A denominator bit of an entry. -/
def dbF (u c q : α) : LC.Formula α :=
  (u1 sCoord c ⊓ u3 sDenBit u c q) ⊔
    (u1 sQuery u ⊓ (eqF c u ⊓ u1 sEllDen q))

/-- The entry sign. -/
def sgF (u c : α) : LC.Formula α := u2 sSgn u c
/-- A query. -/
def qF (x : α) : LC.Formula α := u1 sQuery x
/-- A coordinate. -/
def coF (x : α) : LC.Formula α := u1 sCoord x
/-- A positive point. -/
def poF (x : α) : LC.Formula α := u1 sPos x
/-- A negative point. -/
def neF (x : α) : LC.Formula α := u1 sNeg x
/-- A minimum. -/
noncomputable def mnF (x : α) : LC.Formula α := DescriptiveComplexity.minF x

end Builders

/-! ### The system -/

section Def

/-- Row index variables. -/
abbrev I (k : Fin 3) : Fin 2 × Fin 3 := (0, k)
/-- Number index variables. -/
abbrev J (k : Fin 3) : Fin 2 × Fin 3 := (1, k)

/-- The number index is the row index. -/
def sameF : LC.Formula (Fin 2 × Fin 3) :=
  eqF (J 0) (I 0) ⊓ (eqF (J 1) (I 1) ⊓ eqF (J 2) (I 2))

/-- The number index is `(a, b, ⊥)`. -/
noncomputable def atF (a b : Fin 2 × Fin 3) : LC.Formula (Fin 2 × Fin 3) :=
  eqF (J 0) a ⊓ (eqF (J 1) b ⊓ mnF (J 2))

/-- The number index is canonical. -/
noncomputable def canF : LC.Formula (Fin 2 × Fin 3) := mnF (J 0) ⊓ (mnF (J 1) ⊓ mnF (J 2))

/-- The row index is canonical. -/
noncomputable def canRF : LC.Formula (Fin 3) := mnF 0 ⊓ (mnF 1 ⊓ mnF 2)

/-- The two points lie on opposite sides. -/
def oppF (a b : Fin 3) : LC.Formula (Fin 3) := (poF a ⊓ neF b) ⊔ (neF a ⊓ poF b)

/-- Domains. -/
noncomputable def domS : RF → LC.Formula (Fin 3)
  | .wf | .cost | .selx | .sely | .side => canRF
  | .dup => entF 0 1 ⊓ bpF 2
  | .chain => entF 0 1 ⊓ (bpF 2 ⊓ Formula.iExs (Fin 1)
      (succPF (Sum.inl 2) (Sum.inr 0) : LC.Formula (Fin 3 ⊕ Fin 1)))
  | .dprod | .nprod => entF 0 1 ⊓ mnF 2
  | .abs1 | .abs2 | .bndP | .bndQ => ptF 1 ⊓ (coF 2 ⊓ (ptF 0 ⊔ eqF 0 2))
  | .tot => ptF 1 ⊓ ((ptF 0 ⊔ eqF 0 1) ⊓ mnF 2)
  | .dist => pnF 0 ⊓ (pnF 1 ⊓ (∼(eqF 0 1) ⊓ mnF 2))
  | .cmp1 | .cmp2 => pnF 0 ⊓ (pnF 1 ⊓ (oppF 0 1 ⊓ (qF 2 ⊔ eqF 2 0)))

/-- The slot sums of `tot`. -/
def totIncF : LC.Formula (Fin 2 × Fin 3) :=
  eqF (J 1) (I 1) ⊓ (coF (J 2) ⊓ ((∼(eqF (I 0) (I 1)) ⊓ eqF (J 0) (I 0)) ⊔
    (eqF (I 0) (I 1) ⊓ eqF (J 0) (J 2))))

/-- Coefficient-one incidences. -/
noncomputable def incS : RF → NF → LC.Formula (Fin 2 × Fin 3)
  | .dup, .V => sameF
  | .chain, .V => sameF
  | .chain, .V2 => sameF
  | .dprod, .V => eqF (J 0) (I 0) ⊓ (eqF (J 1) (I 1) ⊓ dbF (I 0) (I 1) (J 2))
  | .nprod, .V => eqF (J 0) (I 0) ⊓ (eqF (J 1) (I 1) ⊓ nbF (I 0) (I 1) (J 2))
  | .abs1, .E => (ptF (I 0) ⊓ (sgF (I 0) (I 2) ⊓ atF (I 0) (I 2))) ⊔
      (∼(sgF (I 1) (I 2)) ⊓ atF (I 1) (I 2))
  | .abs1, .YM => eqF (I 0) (I 2) ⊓ (eqF (J 0) (I 2) ⊓ (mnF (J 1) ⊓ mnF (J 2)))
  | .abs1, .PP => sameF
  | .abs2, .E => (ptF (I 0) ⊓ (∼(sgF (I 0) (I 2)) ⊓ atF (I 0) (I 2))) ⊔
      (sgF (I 1) (I 2) ⊓ atF (I 1) (I 2))
  | .abs2, .YP => eqF (I 0) (I 2) ⊓ (eqF (J 0) (I 2) ⊓ (mnF (J 1) ⊓ mnF (J 2)))
  | .abs2, .QQ => sameF
  | .bndP, .PP => sameF
  | .bndP, .SP => sameF
  | .bndQ, .QQ => sameF
  | .bndQ, .SQ => sameF
  | .tot, .PP => totIncF
  | .tot, .QQ => totIncF
  | .cost, .TOT => qF (J 0) ⊓ (eqF (J 1) (J 0) ⊓ mnF (J 2))
  | .cost, .CS => canF
  | .dist, .DSS => sameF
  | .cmp1, .TOT => eqF (J 1) (I 1) ⊓ (mnF (J 2) ⊓ ((qF (I 2) ⊓ eqF (J 0) (I 2)) ⊔
      (eqF (I 2) (I 0) ⊓ eqF (J 0) (I 1))))
  | .cmp1, .SC => sameF
  | .cmp2, .TOT => eqF (J 1) (I 0) ⊓ (mnF (J 2) ⊓ ((qF (I 2) ⊓ eqF (J 0) (I 2)) ⊔
      (eqF (I 2) (I 0) ⊓ eqF (J 0) (I 0))))
  | _, _ => ⊥

/-- Complement incidences (the result of the row). -/
noncomputable def incCS : RF → NF → LC.Formula (Fin 2 × Fin 3)
  | .dup, .V2 => sameF
  | .chain, .V => eqF (J 0) (I 0) ⊓ (eqF (J 1) (I 1) ⊓ succPF (I 2) (J 2))
  | .dprod, .DEL => canF
  | .nprod, .E => atF (I 0) (I 1)
  | .abs1, .H => sameF
  | .abs2, .H => sameF
  | .tot, .TOT => atF (I 0) (I 1)
  | .cost, .E => qF (J 0) ⊓ (eqF (J 1) (J 0) ⊓ mnF (J 2))
  | .dist, .TOT => atF (I 0) (I 1)
  | .cmp1, .H2 => sameF
  | .cmp2, .H2 => sameF
  | _, _ => ⊥

/-- Bits with coefficient `1`. -/
noncomputable def b1S : RF → BF → LC.Formula (Fin 2 × Fin 3)
  | .selx, .Z => pnF (J 0) ⊓ (qF (J 1) ⊓ mnF (J 2))
  | .sely, .Z => pnF (J 0) ⊓ (eqF (J 1) (J 0) ⊓ mnF (J 2))
  | .side, .Z => poF (J 0) ⊓ ((qF (J 1) ⊔ eqF (J 1) (J 0)) ⊓ mnF (J 2))
  | _, _ => ⊥

/-- Bits with coefficient `M`. -/
def bMS : RF → BF → LC.Formula (Fin 2 × Fin 3)
  | .bndQ, .s => sameF
  | _, _ => ⊥

/-- Complemented bits with coefficient `M`. -/
noncomputable def bCMS : RF → BF → LC.Formula (Fin 2 × Fin 3)
  | .bndP, .s => sameF
  | .cmp2, .Z => eqF (J 0) (I 0) ⊓ (eqF (J 1) (I 2) ⊓ mnF (J 2))
  | _, _ => ⊥

/-- Right-hand sides of the form `2^W − 1 − [r1]`. -/
def rWS : RF → Bool
  | .wf | .bndP | .bndQ | .selx | .sely | .side => false
  | _ => true

/-- The unit part of the right-hand sides. -/
def r1S (wfc : LC.Formula (Fin 3)) : RF → LC.Formula (Fin 3)
  | .wf => ∼wfc
  | .dist | .selx | .sely | .side => ⊤
  | .cmp1 => poF 0
  | _ => ⊥

/-- Right-hand sides containing `M`. -/
def rMS : RF → Bool
  | .bndP | .bndQ => true
  | _ => false

/-- **The system**, for a well-formedness condition `wfc` and `mN` blocks of positions. -/
noncomputable abbrev sys (wfc : LC.Formula (Fin 3)) (mN : ℕ) (hmN : 2 ≤ mN) : Sys Spec.cfLang where
  NF := NF
  BF := BF
  RF := RF
  mN := mN
  hmN := hmN
  dom := domS
  inc := incS
  incC := incCS
  b1 := b1S
  bM := bMS
  bCM := bCMS
  rW := rWS
  r1 := r1S wfc
  rM := rMS

end Def

end CF.Sys
