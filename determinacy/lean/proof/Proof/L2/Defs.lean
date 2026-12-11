import Proof.Green.L12
import Proof.Rainworm.Proof.Basic

/-!
# Level 2: labels, the rainworm rules `T_M` and the grid rules (Sections VII, VIII.C)
-/

set_option linter.unusedSectionVars false

namespace L2

open Green Rainworm RSym

/-! ## Rainworm symbols as labels -/

/-- Parity of a symbol (`true` = odd), Definition 19 (ω₀ is even). -/
def par : RSym → Bool
  | alpha | beta0 | gamma0 | eta0 | omega0 | a0 _ | qL0 _ | qR0 _ | qG0 _ => false
  | beta1 | gamma1 | eta1 | eta11 | a1 _ | qL1 _ | qR1 _ | qG1 _ => true

def tagOf : RSym → ℕ × ℕ
  | alpha => (0, 0) | beta0 => (1, 0) | beta1 => (2, 0) | gamma0 => (3, 0) | gamma1 => (4, 0)
  | omega0 => (5, 0) | a0 n => (6, n) | a1 n => (7, n) | eta11 => (8, 0) | eta0 => (9, 0)
  | eta1 => (10, 0) | qL0 n => (11, n) | qR0 n => (12, n) | qL1 n => (13, n) | qR1 n => (14, n)
  | qG0 n => (15, n) | qG1 n => (16, n)

theorem tagOf_inj : Function.Injective tagOf := by
  intro x y h
  cases x <;> cases y <;> simp_all [tagOf]

/-- The label of a rainworm symbol. -/
def rlab (x : RSym) : ℕ := 64 + Nat.pair (tagOf x).1 (tagOf x).2

theorem rlab_inj : Function.Injective rlab := by
  intro x y h
  simp only [rlab, Nat.add_left_cancel_iff] at h
  exact tagOf_inj (Prod.ext (Nat.pair_eq_pair.1 h).1 (Nat.pair_eq_pair.1 h).2)

theorem rlab_ge (x : RSym) : 64 ≤ rlab x := by simp [rlab]

/-! ## Grid labels -/

inductive Dir | n | e | s | w
  deriving DecidableEq, Repr

def Dir.code : Dir → ℕ
  | .n => 0 | .e => 1 | .s => 2 | .w => 3

/-- A grid label `⟨dir, α-tag, touches diagonal, touches border⟩`. -/
structure GLab where
  dir : Dir
  tag : Bool
  dg : Bool
  bd : Bool
  deriving DecidableEq, Repr

def GLab.code (g : GLab) : ℕ := 8 * g.dir.code + 4 * g.tag.toNat + 2 * g.dg.toNat + g.bd.toNat

theorem GLab.code_lt (g : GLab) : g.code < 32 := by
  obtain ⟨d, t, x, b⟩ := g
  cases d <;> cases t <;> cases x <;> cases b <;> decide

theorem GLab.code_inj : Function.Injective GLab.code := by
  intro g h e
  obtain ⟨d, t, x, b⟩ := g
  obtain ⟨d', t', x', b'⟩ := h
  cases d <;> cases t <;> cases x <;> cases b <;> cases d' <;> cases t' <;> cases x' <;>
    cases b' <;> simp_all [GLab.code, Dir.code]

def g1 : GLab := ⟨.n, true, false, false⟩
def g2 : GLab := ⟨.w, true, false, false⟩

/-- The label of a grid label: `g1 ↦ 1`, `g2 ↦ 2`. -/
def glab (g : GLab) : ℕ := if g = g1 then 1 else if g = g2 then 2 else 8 + g.code

theorem glab_inj : Function.Injective glab := by
  intro g h e
  unfold glab at e
  split_ifs at e <;> subst_vars <;> first | rfl | omega | exact GLab.code_inj (by omega)

theorem glab_lt (g : GLab) : glab g < 40 := by
  unfold glab; have := g.code_lt; split_ifs <;> omega

theorem glab_ne3 (g : GLab) : glab g ≠ 3 := by
  unfold glab; split_ifs <;> omega

theorem glab_ne_rlab (g : GLab) (x : RSym) : glab g ≠ rlab x := by
  have := glab_lt g; have := rlab_ge x; omega

/-! ## Edges along words -/

/-- An edge of the path of a word, from `u` to `v` in the parity glasses: the real edge
`H_x(u, v)` for even `x`, `H_x(v, u)` for odd `x`. -/
def EdgePG {V : Type} (G : GG V) (x : RSym) (u v : V) : Prop :=
  G (some (rlab x)) (ed (!par x) v u).1 (ed (!par x) v u).2

theorem ed_flip {X : Type} (b : Bool) (w u : X) : ed b w u = ed (!b) u w := by
  cases b <;> rfl

/-! ## The rainworm rules -/

/-- The rule of a two-letter instruction `x y ⇝ x' y'`. -/
def tw (x y x' y' : RSym) : GRule :=
  ⟨!par x, some (rlab x), some (rlab y), some (rlab x'), some (rlab y')⟩

/-- The green graph rule of an instruction (Section VIII.C). -/
def ruleOf : Instr → GRule
  | .d1 => ⟨false, some (rlab eta11), none, some (rlab gamma1), some (rlab eta0)⟩
  | .d2 b => ⟨true, some (rlab eta0), none, some (rlab (a0 b)), some (rlab eta1)⟩
  | .d3 q => ⟨false, some (rlab eta1), none, some (rlab (qL1 q)), some (rlab omega0)⟩
  | .d4 q q' b b' => tw (a1 b') (qL0 q) (qL1 q') (a0 b)
  | .d4' q q' b b' => tw (a0 b) (qL1 q') (qL0 q) (a1 b')
  | .d5 q q' => tw gamma1 (qL0 q) beta1 (qG0 q')
  | .d5' q q' => tw gamma0 (qL1 q) beta0 (qG1 q')
  | .d6 q q' b => tw (qG1 q) (a0 b) gamma1 (qR0 q')
  | .d6' q q' b => tw (qG0 q) (a1 b) gamma0 (qR1 q')
  | .d7 q q' b b' => tw (qR1 q') (a0 b) (a1 b') (qR0 q)
  | .d7' q q' b b' => tw (qR0 q) (a1 b') (a0 b) (qR1 q')
  | .d8 q b => tw (qR1 q) omega0 (a1 b) eta0

/-- `∅ &·· ∅ ⇔ α &·· η₁₁`. -/
def initRule : GRule := ⟨true, none, none, some (rlab alpha), some (rlab eta11)⟩

/-- Is the instruction a two-letter one (forms ♦₄ … ♦₈)? -/
def two : Instr → Bool
  | .d1 | .d2 _ | .d3 _ => false
  | _ => true

theorem ruleOf_two {i : Instr} (h : two i = true) :
    ∃ x y x' y', i.lhs = [x, y] ∧ i.rhs = [x', y'] ∧ ruleOf i = tw x y x' y' ∧
      par x' = par x ∧ par y = !par x ∧ par y' = par y := by
  cases i <;> simp_all [two, ruleOf, Instr.lhs, Instr.rhs, par]

/-! ## The grid -/

/-- Labels along an αβ-path: `α (β₁ β₀)*`. -/
def blab : ℕ → RSym
  | 0 => alpha
  | j + 1 => if j % 2 = 0 then beta1 else beta0

/-- Horizontal grid edge `(i,j)–(i+1,j)` (`j ≥ 1`) of a grid with south border length `m'`. -/
def hlab (m' i j : ℕ) : GLab :=
  ⟨if (i + j) % 2 = 0 then .e else .w, decide (i = m' - 1), decide (i = j ∨ i + 1 = j),
    decide (i = 0)⟩

/-- Vertical grid edge `(i,j)–(i,j+1)` (`i ≥ 1`) of a grid with east border length `m`. -/
def vlab (m i j : ℕ) : GLab :=
  ⟨if (i + j) % 2 = 0 then .s else .n, decide (j = m - 1), decide (i = j ∨ i = j + 1),
    decide (j = 0)⟩

def labS (m m' i j : ℕ) : ℕ := if j = 0 then rlab (blab (m' - 1 - i)) else glab (hlab m' i j)
def labE (m m' i j : ℕ) : ℕ := if i = 0 then rlab (blab (m - 1 - j)) else glab (vlab m i j)
def labW (m i j : ℕ) : ℕ := glab (vlab m (i + 1) j)
def labN (m' i j : ℕ) : ℕ := glab (hlab m' i (j + 1))

/-- The rule of the square `(i,j)` (south-east corner `(i,j)`). -/
def sqRule (m m' i j : ℕ) : GRule :=
  ⟨decide ((i + j) % 2 = 0), some (labS m m' i j), some (labE m m' i j), some (labW m i j),
    some (labN m' i j)⟩

def dS (k : Bool) : Dir := if k then .e else .w
def dE (k : Bool) : Dir := if k then .s else .n
def dW (k : Bool) : Dir := if k then .n else .s
def dN (k : Bool) : Dir := if k then .w else .e

/-- Interior squares. -/
def irule (k Θ Ω X Y : Bool) : GRule :=
  ⟨k, some (glab ⟨dS k, Θ, X, false⟩), some (glab ⟨dE k, Ω, Y, false⟩),
    some (glab ⟨dW k, Ω, X, false⟩), some (glab ⟨dN k, Θ, Y, false⟩)⟩

/-- Squares of the southern strip. -/
def srule (k a X : Bool) : GRule :=
  ⟨k, some (rlab (if k then (if a then alpha else beta0) else beta1)),
    some (glab ⟨dE k, false, X, true⟩), some (glab ⟨dW k, false, false, true⟩),
    some (glab ⟨dN k, a, X, false⟩)⟩

/-- Squares of the eastern strip. -/
def erule (k a X : Bool) : GRule :=
  ⟨k, some (glab ⟨dS k, false, X, true⟩),
    some (rlab (if k then (if a then alpha else beta0) else beta1)),
    some (glab ⟨dW k, a, X, false⟩), some (glab ⟨dN k, false, false, true⟩)⟩

/-- The grid triggering rule. -/
def trigger : GRule :=
  ⟨true, some (rlab beta0), some (rlab beta0), some (glab ⟨.n, false, true, true⟩),
    some (glab ⟨.w, false, true, true⟩)⟩

def bools : List Bool := [false, true]

def gridRules : List GRule :=
  trigger ::
  ((bools.flatMap fun k => bools.flatMap fun Θ => bools.flatMap fun Ω => bools.flatMap fun X =>
      bools.map fun Y => irule k Θ Ω X Y) ++
    ((bools.map fun a => srule true a false) ++ (bools.map fun X => srule false false X)) ++
    ((bools.map fun a => erule true a false) ++ (bools.map fun X => erule false false X)))

theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

end L2
