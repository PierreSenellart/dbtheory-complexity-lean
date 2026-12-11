import Proof.Basic
import DescriptiveComplexity.Numbers.Wide
import DescriptiveComplexity.Numbers.BinRel

/-!
# The certificate of membership in NP

The guessed relations encode a compact representation of an unambiguous proof tree: for
each intensional fact reached (`reach`), one rule instance (`choice`), a strict order on the
facts (`before`) making the representation acyclic, and for each pair of a reached fact and a
database fact the number of leaves labelled by the latter below the former (`cnt`), in
binary on the pairs of elements (wide positions), with the partial sums (`ps`) and carries
(`pc`) of the additions over the body atoms. The multiplicities of the bag are recomputed
from the structure (`acc`, `accC`), the place value of a bit position being certified by a
bijection (`rk`, `bij`) with an initial segment of a guessed linear order (`ord`).

`Cert` is the first-order kernel, stated semantically.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable (q : Param)

/-- The arity of a predicate of the fixed program. -/
abbrev ar (P : ℕ) : ℕ := q.query.program.arity P

/-- The extensional predicates. -/
abbrev EI := {P // P ∈ edbF q.query.program}

/-- The intensional predicates. -/
abbrev II := {P // P ∈ idbF q.query.program}

/-- The rules, by index. -/
abbrev RI := Fin q.query.program.rules.length

/-- The rule of an index. -/
def rl (r : RI q) : Rule := q.query.program.rules.get r

/-- The body length of a rule. -/
def bl (r : RI q) : ℕ := (rl q r).body.length

/-- The `j`-th body atom of a rule. -/
def atomAt (r : RI q) (j : Fin (bl q r)) : Atom := (rl q r).body.get j

/-- The variables of a rule are below `nv`. -/
def nv (r : RI q) : ℕ := (((rl q r).head :: (rl q r).body).flatMap Atom.args).foldr max 0 + 1

/-- A variable of a rule, as an index. -/
def toV (r : RI q) (v : ℕ) : Fin (nv q r) := ⟨min v (nv q r - 1), by unfold nv; omega⟩

/-- The tuple `h(x̄)` of an atom, `h` being given by the values `z` of the variables. -/
def gr {A : Type} (r : RI q) (z : Fin (nv q r) → A) (a : Atom) (m : ℕ) : Fin m → A :=
  fun i => z (toV q r (a.args.getD i 0))

/-- The answer predicate, as an intensional predicate. -/
abbrev Rq : II q := ⟨q.query.answerPred, by
  have := q.wf.2
  simp only [idbF, List.mem_toFinset, List.mem_map]
  obtain ⟨r, hr, he⟩ := this
  exact ⟨r, hr, he⟩⟩

/-- The relation variables of the certificate. -/
inductive Idx (q : Param) where
  | ord | rk | bij
  | acc (E : EI q) | accC (E : EI q)
  | reach (P : II q)
  | before (P Q : II q)
  | choice (r : RI q)
  | cnt (P : II q) (E : EI q)
  | ps (r : RI q) (j : Fin (bl q r)) (E : EI q)
  | pc (r : RI q) (j : Fin (bl q r)) (E : EI q)
  deriving Fintype

/-- The arities of the relation variables. -/
def arIdx : Idx q → ℕ
  | .ord => 2
  | .rk => 2
  | .bij => 3
  | .acc E => ar q E.1 + 3
  | .accC E => ar q E.1 + 3
  | .reach P => ar q P.1
  | .before P Q => ar q P.1 + ar q Q.1
  | .choice r => nv q r
  | .cnt P E => ar q P.1 + ar q E.1 + 2
  | .ps r _ E => nv q r + ar q E.1 + 2
  | .pc r _ E => nv q r + ar q E.1 + 2

/-- The second-order block. -/
def blk : SOBlock where
  ι := Idx q
  arity := arIdx q

/-! ## The relations of the structure -/

section Struct

variable {q} {A : Type} [(L q).Structure A]

variable (q) in
/-- A bit position. -/
def Pos (y : A) : Prop := RelMap (relPos q) ![y]

variable (q) in
/-- The order on bit positions. -/
def LeS (y p : A) : Prop := RelMap (relLe q) ![y, p]

/-- A database fact. -/
def FactS (E : EI q) (x : Fin (ar q E.1) → A) : Prop := RelMap (relFact q E.1 E.2) x

/-- A bit of a multiplicity. -/
def MultS (E : EI q) (x : Fin (ar q E.1) → A) (p : A) : Prop :=
  RelMap (relMult q E.1 E.2) (Fin.snoc (α := fun _ => A) x p)

/-- An entry of the answer tuple. -/
def TupS (j : Fin (ar q q.query.answerPred)) (y : A) : Prop := RelMap (relTup q j) ![y]

/-- The invalid-input flag. -/
def InvalidS (A : Type) [(L q).Structure A] : Prop := RelMap (relInvalid q) (![] : Fin 0 → A)

variable (q) in
/-- A constant of the active domain. -/
def Dom (y : A) : Prop :=
  ∃ E : EI q, ∃ x : Fin (ar q E.1) → A, (∀ i, ¬ Pos q (x i)) ∧ FactS E x ∧ ∃ i, x i = y

end Struct

/-! ## Orders and wide positions, first-order style -/

section Order

variable {A : Type} (O : A → A → Prop)

/-- The least element. -/
def isMinO (a : A) : Prop := ∀ y, O a y

/-- The greatest element. -/
def isMaxO (a : A) : Prop := ∀ y, O y a

/-- The immediate successor. -/
def succO (a a' : A) : Prop := O a a' ∧ a ≠ a' ∧ ∀ y, O a y → O y a' → y = a ∨ y = a'

/-- The least wide position. -/
def minW (w : A × A) : Prop := isMinO O w.1 ∧ isMinO O w.2

/-- The greatest wide position. -/
def maxW (w : A × A) : Prop := isMaxO O w.1 ∧ isMaxO O w.2

/-- The next wide position. -/
def succW (w w' : A × A) : Prop :=
  (w.1 = w'.1 ∧ succO O w.2 w'.2) ∨ (succO O w.1 w'.1 ∧ isMaxO O w.2 ∧ isMinO O w'.2)

/-- `s` is the sum of `x` and `y`, with carries `c`, on the wide positions. -/
def Ripple (x y s c : A × A → Prop) : Prop :=
  (∀ w, s w ↔ (x w ↔ (y w ↔ c w))) ∧
    (∀ w w', succW O w w' → (c w' ↔ maj (x w) (y w) (c w))) ∧
    (∀ w, minW O w → ¬ c w) ∧ (∀ w, maxW O w → ¬ maj (x w) (y w) (c w))

/-- The number written on the wide positions. -/
noncomputable def num (s : A × A → Prop) : ℕ := binNum (wideLe O) (fun _ => True) s

end Order

/-! ## The guessed relations -/

section Guess

variable {q} {A : Type} (ρ : (blk q).Assignment A)

/-- The guessed linear order. -/
def GOrd (a b : A) : Prop := ρ (Idx.ord (q := q)) ![a, b]

/-- `GRk p b`: the bit position `p` has rank the index of `b` in the guessed order. -/
def GRk (p b : A) : Prop := ρ (Idx.rk (q := q)) ![p, b]

/-- The bijections certifying the ranks. -/
def GBij (p y y' : A) : Prop := ρ (Idx.bij (q := q)) ![p, y, y']

/-- The running sum of the multiplicity of `E(x)`, up to the element `p`. -/
def GAcc (E : EI q) (x : Fin (ar q E.1) → A) (p : A) (w : A × A) : Prop :=
  ρ (Idx.acc E) (Fin.append x ![p, w.1, w.2])

/-- The carries of the running sums of multiplicities. -/
def GAccC (E : EI q) (x : Fin (ar q E.1) → A) (p : A) (w : A × A) : Prop :=
  ρ (Idx.accC E) (Fin.append x ![p, w.1, w.2])

/-- The reached facts. -/
def GReach (P : II q) (x : Fin (ar q P.1) → A) : Prop := ρ (Idx.reach P) x

/-- The strict order on facts. -/
def GBefore (P Q : II q) (x : Fin (ar q P.1) → A) (y : Fin (ar q Q.1) → A) : Prop :=
  ρ (Idx.before P Q) (Fin.append x y)

/-- The chosen rule instances. -/
def GChoice (r : RI q) (z : Fin (nv q r) → A) : Prop := ρ (Idx.choice r) z

/-- The leaf counts. -/
def GCnt (P : II q) (E : EI q) (x : Fin (ar q P.1) → A) (y : Fin (ar q E.1) → A)
    (w : A × A) : Prop :=
  ρ (Idx.cnt P E) (Fin.append (Fin.append x y) ![w.1, w.2])

/-- The partial sums over the body. -/
def GPS (r : RI q) (j : Fin (bl q r)) (E : EI q) (z : Fin (nv q r) → A)
    (y : Fin (ar q E.1) → A) (w : A × A) : Prop :=
  ρ (Idx.ps r j E) (Fin.append (Fin.append z y) ![w.1, w.2])

/-- The carries of the partial sums. -/
def GPC (r : RI q) (j : Fin (bl q r)) (E : EI q) (z : Fin (nv q r) → A)
    (y : Fin (ar q E.1) → A) (w : A × A) : Prop :=
  ρ (Idx.pc r j E) (Fin.append (Fin.append z y) ![w.1, w.2])

end Guess

/-! ## The kernel, semantically -/

section Cert

variable {q} {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A)

/-- The bit contributed to the multiplicity of `E(x)` by the position `p`. -/
def AddB (E : EI q) (x : Fin (ar q E.1) → A) (p : A) (w : A × A) : Prop :=
  Pos q p ∧ MultS E x p ∧ isMinO (GOrd ρ) w.1 ∧ GRk ρ p w.2

/-- The leaves contributed by the `j`-th body atom of a rule instance, at the database
fact `E(x)`. -/
def TermB (r : RI q) (z : Fin (nv q r) → A) (E : EI q) (x : Fin (ar q E.1) → A)
    (j : Fin (bl q r)) (w : A × A) : Prop :=
  (∃ P : II q, (atomAt q r j).pred = P.1 ∧ GCnt ρ P E (gr q r z (atomAt q r j) (ar q P.1)) x w) ∨
    ((atomAt q r j).pred = E.1 ∧ gr q r z (atomAt q r j) (ar q E.1) = x ∧ minW (GOrd ρ) w)

/-- The bijection `GBij p` between the positions below `p` and the elements below `b`. -/
def BijOK (p b : A) : Prop :=
  (∀ y y', GBij ρ p y y' → (Pos q y ∧ LeS q y p ∧ y ≠ p) ∧ (GOrd ρ y' b ∧ y' ≠ b)) ∧
    (∀ y, Pos q y → LeS q y p → y ≠ p → ∃ y', GBij ρ p y y') ∧
    (∀ y', GOrd ρ y' b → y' ≠ b → ∃ y, GBij ρ p y y') ∧
    (∀ y y1 y2, GBij ρ p y y1 → GBij ρ p y y2 → y1 = y2) ∧
    (∀ y1 y2 y', GBij ρ p y1 y' → GBij ρ p y2 y' → y1 = y2)

/-- The first-order kernel of the certificate, stated semantically. -/
structure Cert : Prop where
  valid : ¬ InvalidS (q := q) A
  lin : IsLinOrd (GOrd ρ)
  tupEx : ∀ j : Fin (ar q q.query.answerPred), ∃ y : A, ¬ Pos q y ∧ TupS j y
  tupUniq : ∀ (j : Fin (ar q q.query.answerPred)) (y y' : A), ¬ Pos q y → TupS j y → ¬ Pos q y' → TupS j y' → y = y'
  tupDom : ∀ (j : Fin (ar q q.query.answerPred)) (y : A), ¬ Pos q y → TupS j y → Dom q y
  bagFact : ∀ (E : EI q) (x : Fin (ar q E.1) → A), (∀ i, ¬ Pos q (x i)) →
    ∀ p, Pos q p → MultS E x p → FactS E x
  rkEx : ∀ p : A, Pos q p → ∃ b, GRk ρ p b
  rkUniq : ∀ p b b' : A, GRk ρ p b → GRk ρ p b' → b = b'
  rkBij : ∀ p b : A, GRk ρ p b → BijOK ρ p b
  accBase : ∀ (E : EI q) x (p : A), isMinO (GOrd ρ) p → ∀ w, GAcc ρ E x p w ↔ AddB ρ E x p w
  accStep : ∀ (E : EI q) x (p p' : A), succO (GOrd ρ) p p' →
    Ripple (GOrd ρ) (GAcc ρ E x p) (AddB ρ E x p') (GAcc ρ E x p') (GAccC ρ E x p')
  root : ∀ t : Fin (ar q q.query.answerPred) → A, (∀ j, ¬ Pos q (t j) ∧ TupS j (t j)) →
    GReach ρ (Rq q) t ∧ ∀ (E : EI q) x, (∀ i, ¬ Pos q (x i)) → ∀ p, isMaxO (GOrd ρ) p →
      ∀ w, GCnt ρ (Rq q) E t x w ↔ GAcc ρ E x p w
  reach : ∀ (P : II q) x, GReach ρ P x →
    ∃ r : RI q, (rl q r).head.pred = P.1 ∧ ∃ z, GChoice ρ r z ∧ gr q r z (rl q r).head (ar q P.1) = x
  chDom : ∀ (r : RI q) z, GChoice ρ r z → ∀ j (i : Fin (ar q (atomAt q r j).pred)),
    Dom q (gr q r z (atomAt q r j) _ i)
  chFact : ∀ (r : RI q) z, GChoice ρ r z → ∀ j (E : EI q), (atomAt q r j).pred = E.1 →
    FactS E (gr q r z (atomAt q r j) (ar q E.1))
  chReach : ∀ (r : RI q) z, GChoice ρ r z → ∀ j (P : II q), (atomAt q r j).pred = P.1 →
    GReach ρ P (gr q r z (atomAt q r j) (ar q P.1))
  chBefore : ∀ (r : RI q) z, GChoice ρ r z → ∀ j (P Q : II q), (atomAt q r j).pred = P.1 →
    Q.1 = (rl q r).head.pred →
    GBefore ρ P Q (gr q r z (atomAt q r j) (ar q P.1)) (gr q r z (rl q r).head (ar q Q.1))
  trans : ∀ (P Q S : II q) x y z, GBefore ρ P Q x y → GBefore ρ Q S y z → GBefore ρ P S x z
  irrefl : ∀ (P : II q) x, ¬ GBefore ρ P P x x
  psBase : ∀ (r : RI q) z, GChoice ρ r z → ∀ (E : EI q) x (j : Fin (bl q r)), j.1 = 0 →
    ∀ w, GPS ρ r j E z x w ↔ TermB ρ r z E x j w
  psStep : ∀ (r : RI q) z, GChoice ρ r z → ∀ (E : EI q) x (j j' : Fin (bl q r)),
    j'.1 = j.1 + 1 →
    Ripple (GOrd ρ) (GPS ρ r j E z x) (TermB ρ r z E x j') (GPS ρ r j' E z x) (GPC ρ r j' E z x)
  psLast : ∀ (r : RI q) z, GChoice ρ r z → ∀ (E : EI q) x (j : Fin (bl q r)),
    j.1 + 1 = bl q r → ∀ Q : II q, Q.1 = (rl q r).head.pred →
    ∀ w, GCnt ρ Q E (gr q r z (rl q r).head (ar q Q.1)) x w ↔ GPS ρ r j E z x w

end Cert

end ProofDC.Mem
