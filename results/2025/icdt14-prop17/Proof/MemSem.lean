import Spec
import Proof.Arith

/-!
# The certificate of membership in NP, semantically

The guessed relations (`RepairProof.Guess`) and what the first-order kernel says
of them (`RepairProof.KS`). Numbers of the instance are read on the bit
positions; arithmetic is done on the triples of elements, linearly ordered by a
guessed order `ow` whose lowest elements are the diagonal triples `(p, p, p)`
of the bit positions `p`, in their order.

For an element `r`, `N' r` is its numerator (or `0` if its denominator is `0`)
and `D' r` its denominator (or `1` if it is `0`); the rational it carries is
`± N' r / D' r`. Comparisons of rationals are comparisons of products:
`M2 r r' = N' r · D' r'` and `M3 a b c = M2 a b · D' c`, each computed by a
multiplication certificate, and the sum of two `M3` by a ripple-carry chain.
-/

open DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

namespace RepairProof

/-- Triples of elements, the positions of the wide numbers. -/
abbrev W3 (A : Type) := A × A × A

/-- The guessed relations, read as functions. -/
structure Guess (A : Type) where
  /-- The linear order of the triples. -/
  ow : W3 A → W3 A → Prop
  /-- The rows of the product `N' r · D' r'`. -/
  r2 : A → A → W3 A → W3 A → Prop
  /-- Their carries. -/
  c2 : A → A → W3 A → W3 A → Prop
  /-- The rows of the product `M2 a b · D' c`. -/
  r3 : A → A → A → W3 A → W3 A → Prop
  /-- Their carries. -/
  c3 : A → A → A → W3 A → W3 A → Prop
  /-- The sum `M3 r2 r1 r3 + M3 r3 r1 r2`. -/
  s3 : A → A → A → W3 A → Prop
  /-- Its carries. -/
  cs : A → A → A → W3 A → Prop
  /-- The repair: the new value of each cell. -/
  f : A → A → Prop
  /-- Bijections between the cells sent to a point with a label and the units
  of the chosen profile. -/
  bij : A → A → A → A → Prop
  /-- The direction of the cardinality inequality at a profile. -/
  dir : A → Prop
  /-- The injection witnessing it. -/
  inj : A → A → A → Prop

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- The diagonal triple of a position. -/
def diag (p : A) : W3 A := (p, p, p)

/-- The numerator carried by `r` is nonzero. -/
def HasNum (r : A) : Prop := ∃ p, RPPosn p ∧ RPNum r p
/-- The denominator carried by `r` is nonzero. -/
def HasDen (r : A) : Prop := ∃ p, RPPosn p ∧ RPDen r p

/-- The bits of `N' r`, on the triples. -/
def XN (r : A) (w : W3 A) : Prop := ∃ p, RPPosn p ∧ w = diag p ∧ RPNum r p ∧ HasDen r

/-- The bits of `D' r`, on the triples. -/
def YD (Le : W3 A → W3 A → Prop) (r : A) (w : W3 A) : Prop :=
  (∃ p, RPPosn p ∧ w = diag p ∧ RPDen r p) ∨ (MinPos Le (AllP _) w ∧ ¬ HasDen r)

/-- The bottom row of the product `N' r · D' r'`. -/
def Fin2 (Le : W3 A → W3 A → Prop) (R2 : A → A → W3 A → W3 A → Prop) (r r' : A)
    (w : W3 A) : Prop :=
  ∃ q, MinPos Le (AllP _) q ∧ R2 r r' q w

/-- The bottom row of the product `M2 a b · D' c`. -/
def Fin3 (Le : W3 A → W3 A → Prop) (R3 : A → A → A → W3 A → W3 A → Prop) (a b c : A)
    (w : W3 A) : Prop :=
  ∃ q, MinPos Le (AllP _) q ∧ R3 a b c q w

/-- The number `b` is smaller than `b'`, read by the highest differing bit. -/
def LtW (Le : W3 A → W3 A → Prop) (b b' : W3 A → Prop) : Prop :=
  ∃ w, ¬ b w ∧ b' w ∧ ∀ w', Le w w' → w' ≠ w → (b w' ↔ b' w')

/-- A ripple-carry addition `s = a + b` with carries `c`, without overflow. -/
def RippleSum (Le : W3 A → W3 A → Prop) (a b s c : W3 A → Prop) : Prop :=
  (∀ w, s w ↔ Xor (a w) (Xor (b w) (c w))) ∧
    (∀ w w', SuccPos Le (AllP _) w w' → (c w' ↔ maj (a w) (b w) (c w))) ∧
    (∀ w, MinPos Le (AllP _) w → ¬ c w) ∧
    (∀ w, MaxPos Le (AllP _) w → ¬ maj (a w) (b w) (c w))

variable (g : Guess A)

/-- `ratVal r ≤ ratVal r'`, by the products `N' r · D' r' ≤ N' r' · D' r`. -/
def LE2 (r r' : A) : Prop := ¬ LtW g.ow (Fin2 g.ow g.r2 r' r) (Fin2 g.ow g.r2 r r')

/-- The triangle inequality `ratVal r1 ≤ ratVal r2 + ratVal r3`, by products. -/
def Tri (r1 r2 r3 : A) : Prop := ¬ LtW g.ow (g.s3 r1 r2 r3) (Fin3 g.ow g.r3 r1 r2 r3)

/-- Moving the cell `c` to `v` stays within the threshold, by products. -/
def Within (c v : A) : Prop := ∀ x r t, RPVal c x → RPDist x v r → RPThr t → LE2 g r t

/-- The cells labelled `a` with value `v`. -/
def CV (a v c : A) : Prop := RPCell c ∧ RPLabel c a ∧ RPVal c v
/-- The cells labelled `a` that the repair sends to `v`. -/
def CF (a v c : A) : Prop := RPCell c ∧ RPLabel c a ∧ g.f c v
/-- The units of the profile `P` at `a`. -/
def UN (P a u : A) : Prop := RPUnit P a u

/-- **What the kernel says**, semantically. -/
def KS : Prop :=
  IsLinOrd g.ow ∧
  (∀ p q : A, RPPosn p → RPPosn q → (g.ow (diag p) (diag q) ↔ RPLe p q)) ∧
  (∀ (w : W3 A) (p : A), (∀ q, RPPosn q → w ≠ diag q) → RPPosn p → g.ow (diag p) w) ∧
  (∃ p, RPPosn (A := A) p) ∧
  (∀ r r' : A, MulCert g.ow (XN r) (YD g.ow r') (g.r2 r r') (g.c2 r r')) ∧
  (∀ a b c : A, MulCert g.ow (Fin2 g.ow g.r2 a b) (YD g.ow c) (g.r3 a b c) (g.c3 a b c)) ∧
  (∀ r1 r2 r3 : A, RippleSum g.ow (Fin3 g.ow g.r3 r2 r1 r3) (Fin3 g.ow g.r3 r3 r1 r2)
    (g.s3 r1 r2 r3) (g.cs r1 r2 r3)) ∧
  (∀ x y r : A, RPPoint x → RPPoint y → RPDist x y r →
    (RPNeg r → ¬ HasNum r ∨ ¬ HasDen r) ∧ ((¬ HasNum r ∨ ¬ HasDen r) ↔ x = y)) ∧
  (∀ t : A, RPThr t → ¬ RPNeg t ∧ HasNum t ∧ HasDen t) ∧
  (∀ x y rxy ryx : A, RPPoint x → RPPoint y → RPDist x y rxy → RPDist y x ryx →
    LE2 g rxy ryx ∧ LE2 g ryx rxy) ∧
  (∀ x y z rxy rxz ryz : A, RPPoint x → RPPoint y → RPPoint z → RPDist x y rxy →
    RPDist x z rxz → RPDist y z ryz → Tri g rxz rxy ryz) ∧
  (∃ v : A, RPPoint v ∧ ∀ P : A, RPProf v P → ∃ a : A, RPAttr a ∧
    ((g.dir P ∧ IsInjNS (g.inj P) (CV a v) (UN P a)) ∨
      (¬ g.dir P ∧ IsInjNS (g.inj P) (UN P a) (CV a v)))) ∧
  (∀ c : A, RPCell c → ∃ v : A, g.f c v ∧ RPPoint v ∧ Within g c v) ∧
  (∀ c v v' : A, RPCell c → g.f c v → g.f c v' → v = v') ∧
  (∀ v : A, RPPoint v → ∃ P : A, RPProf v P ∧ ∀ a : A, RPAttr a → IsBijRel (g.bij v a) (CF g a v) (UN P a))

end Defs

end RepairProof
