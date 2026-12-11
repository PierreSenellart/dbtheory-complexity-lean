import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinRel
import DescriptiveComplexity.Numbers.Binary
import DescriptiveComplexity.Numbers.Unary
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Existence of a (δ ≤ τ)-repair, single attribute, uniform Γ, on finite structures

The decision problem of `Problem.lean` (Proposition 17, case 1, of Kaminsky, Kimelfeld,
Livshits, Naumann, Wajc), stated over finite structures of a relational vocabulary `Spec.L`.

A structure carries:
* the *points* of the metric space (`pt`), with `entry x y` marking the positions of the
  distance matrix that are present (row `x`, column `y`);
* the *cells* of the database (`cell`), with `val c p` stating that cell `c` has value `p`;
* *bit positions* (`pos`), linearly ordered by `le`; the distances and the threshold are
  rationals written in binary over these positions: `dneg x y` is the sign of `δ(x, y)`,
  `dnum x y k` and `dden x y k` the bits of its numerator (in absolute value) and of its
  denominator; `tneg`, `tnum k`, `tden k` likewise for `τ`;
* the uniform coincidence constraint `Γ`: one element per allowed profile (`gam`), each
  allowed profile being written in unary as the number of its *units* (`gunit g u`).

`Spec.wfSentence` is the first-order well-formedness condition, `Spec.problem` the problem,
`Spec.encoding` the encoding of `Problem.Instance`s, and `Spec.decoding` the decoding of
well-formed structures.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ### The vocabulary -/

/-- The relational vocabulary of repair instances: points and the shape of the distance
matrix, cells and their values, ordered bit positions carrying the distances and the
threshold in binary, and the elements and units of the coincidence constraint. -/
fo_language L with rp where
  /-- `pt x`: `x` is a point of the metric space `M`. -/
  pt : 1
  /-- `entry x y`: the distance matrix has an entry in row `x` and column `y`. -/
  entry : 2
  /-- `cell c`: `c` is a cell of the database `D`. -/
  cell : 1
  /-- `val c p`: the value of cell `c` is the point `p`, i.e. `D(c) = p`. -/
  val : 2
  /-- `pos k`: `k` is a bit position. -/
  pos : 1
  /-- `le k k'`: the order of the bit positions (place values increase along it). -/
  le : 2
  /-- `dneg x y`: the distance `δ(x, y)` is negative. -/
  dneg : 2
  /-- `dnum x y k`: the absolute value of the numerator of `δ(x, y)` has bit 1 at `k`. -/
  dnum : 3
  /-- `dden x y k`: the denominator of `δ(x, y)` has bit 1 at `k`. -/
  dden : 3
  /-- `tneg`: the threshold `τ` is negative. -/
  tneg : 0
  /-- `tnum k`: the absolute value of the numerator of `τ` has bit 1 at `k`. -/
  tnum : 1
  /-- `tden k`: the denominator of `τ` has bit 1 at `k`. -/
  tden : 1
  /-- `gam g`: `g` stands for an allowed profile of the coincidence constraint `Γ`. -/
  gam : 1
  /-- `gunit g u`: `u` is one of the units of `g`; the profile `g` stands for is the
  number of its units. -/
  gunit : 2

/-! ### Reading the symbols off a structure -/

section Predicates

variable {A : Type} [Spec.L.Structure A]

/-- `x` is a point. -/
def Pt (x : A) : Prop := RelMap rpPt ![x]
/-- The distance matrix has an entry in row `x`, column `y`. -/
def Entry (x y : A) : Prop := RelMap rpEntry ![x, y]
/-- `c` is a cell. -/
def Cell (c : A) : Prop := RelMap rpCell ![c]
/-- The value of cell `c` is `p`. -/
def Val (c p : A) : Prop := RelMap rpVal ![c, p]
/-- `k` is a bit position. -/
def Pos (k : A) : Prop := RelMap rpPos ![k]
/-- The order of the bit positions. -/
def Le (k k' : A) : Prop := RelMap rpLe ![k, k']
/-- `δ(x, y)` is negative. -/
def DNeg (x y : A) : Prop := RelMap rpDneg ![x, y]
/-- Bit `k` of the absolute value of the numerator of `δ(x, y)`. -/
def DNum (x y k : A) : Prop := RelMap rpDnum ![x, y, k]
/-- Bit `k` of the denominator of `δ(x, y)`. -/
def DDen (x y k : A) : Prop := RelMap rpDden ![x, y, k]
/-- `τ` is negative. -/
def TNeg (A : Type) [Spec.L.Structure A] : Prop := RelMap rpTneg (![] : Fin 0 → A)
/-- Bit `k` of the absolute value of the numerator of `τ`. -/
def TNum (k : A) : Prop := RelMap rpTnum ![k]
/-- Bit `k` of the denominator of `τ`. -/
def TDen (k : A) : Prop := RelMap rpTden ![k]
/-- `g` stands for an allowed profile. -/
def Gam (g : A) : Prop := RelMap rpGam ![g]
/-- `u` is a unit of `g`. -/
def GUnit (g u : A) : Prop := RelMap rpGunit ![g, u]

end Predicates

/-! ### The numbers carried by a structure -/

/-- The rational number with sign `neg`, numerator (in absolute value) `a` and
denominator `b` (with Lean's convention `a / 0 = 0`). -/
def ratVal (neg : Prop) [Decidable neg] (a b : ℕ) : ℚ :=
  if neg then -((a : ℚ) / b) else (a : ℚ) / b

/-- `ratVal` only depends on the truth of its sign condition. -/
theorem ratVal_congr {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) (a b : ℕ) :
    ratVal p a b = ratVal q a b := by
  unfold ratVal
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.mp h1) h2
  · exact absurd (h.mpr h2) h1
  · rfl

section Numbers

variable {A : Type} [Spec.L.Structure A]

open Classical in
/-- The distance `δ(x, y)`: sign `dneg x y`, numerator and denominator read in binary
from `dnum x y ·` and `dden x y ·` along the order of the bit positions. -/
noncomputable def distA (x y : A) : ℚ :=
  ratVal (DNeg x y) (binNum (Le (A := A)) Pos (DNum x y)) (binNum (Le (A := A)) Pos (DDen x y))

variable (A) in
open Classical in
/-- The threshold `τ`, read like the distances from `tneg`, `tnum` and `tden`. -/
noncomputable def tauA : ℚ :=
  ratVal (TNeg A) (binNum (Le (A := A)) Pos TNum) (binNum (Le (A := A)) Pos TDen)

variable (A) in
/-- The coincidence constraint `Γ`: the numbers of units of the elements marked `gam`. -/
def gammaA : Set ℕ :=
  {m | ∃ g : A, Gam g ∧ {u : A | GUnit g u}.ncard = m}

end Numbers

/-! ### The problem -/

variable (A : Type) [Spec.L.Structure A] in
/-- A structure is a yes-instance when it is finite, its distances form a metric on its
points (`δ ≥ 0`, `δ(x, y) = 0 ↔ x = y`, symmetry, triangle inequality), its threshold is
positive, its database violates `Γ` (some point's number of cells is not in `Γ`), and some
`(δ ≤ τ)`-repair exists: a map `E` sending every cell to a point, under which every point
receives a number of cells in `Γ`, and moving every cell by distance at most `τ` from its
value. -/
def Holds : Prop :=
  Finite A ∧
  (∀ x y : A, Pt x → Pt y → 0 ≤ distA x y) ∧
  (∀ x y : A, Pt x → Pt y → (distA x y = 0 ↔ x = y)) ∧
  (∀ x y : A, Pt x → Pt y → distA x y = distA y x) ∧
  (∀ x y z : A, Pt x → Pt y → Pt z → distA x z ≤ distA x y + distA y z) ∧
  0 < tauA A ∧
  ¬ (∀ v : A, Pt v → {c : A | Cell c ∧ Val c v}.ncard ∈ gammaA A) ∧
  ∃ E : A → A, (∀ c, Cell c → Pt (E c)) ∧
    (∀ v, Pt v → {c : A | Cell c ∧ E c = v}.ncard ∈ gammaA A) ∧
    ∀ c d, Cell c → Pt d → Val c d → distA d (E c) ≤ tauA A

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B] (e : A ≃[Spec.L] B)
include e

private theorem rel_e1 (R : Spec.L.Relations 1) (a : A) : RelMap R ![e a] ↔ RelMap R ![a] := by
  have h : (![e a] : Fin 1 → B) = e ∘ ![a] := by funext i; fin_cases i; rfl
  rw [h]; exact StrongHomClass.map_rel e R _

private theorem rel_e2 (R : Spec.L.Relations 2) (a b : A) :
    RelMap R ![e a, e b] ↔ RelMap R ![a, b] := by
  have h : (![e a, e b] : Fin 2 → B) = e ∘ ![a, b] := by funext i; fin_cases i <;> rfl
  rw [h]; exact StrongHomClass.map_rel e R _

private theorem rel_e3 (R : Spec.L.Relations 3) (a b c : A) :
    RelMap R ![e a, e b, e c] ↔ RelMap R ![a, b, c] := by
  have h : (![e a, e b, e c] : Fin 3 → B) = e ∘ ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  rw [h]; exact StrongHomClass.map_rel e R _

private theorem rel_e0 (R : Spec.L.Relations 0) :
    RelMap R (![] : Fin 0 → B) ↔ RelMap R (![] : Fin 0 → A) := by
  have h : (![] : Fin 0 → B) = e ∘ ![] := by funext i; exact i.elim0
  rw [h]; exact StrongHomClass.map_rel e R _

private theorem distA_e (x y : A) : distA (e x) (e y) = distA x y := by
  have hle : ∀ a a' : A, Le a a' ↔ Le (e.toEquiv a) (e.toEquiv a') :=
    fun a a' => (rel_e2 e rpLe a a').symm
  have hpos : ∀ a : A, Pos a ↔ Pos (e.toEquiv a) := fun a => (rel_e1 e rpPos a).symm
  have h1 := binNum_equiv e.toEquiv hle hpos (bB := DNum x y) (bA := DNum (e x) (e y))
    (fun k => (rel_e3 e rpDnum x y k).symm)
  have h2 := binNum_equiv e.toEquiv hle hpos (bB := DDen x y) (bA := DDen (e x) (e y))
    (fun k => (rel_e3 e rpDden x y k).symm)
  have h3 : DNeg (e x) (e y) ↔ DNeg x y := rel_e2 e rpDneg x y
  unfold distA
  rw [← h1, ← h2]
  exact ratVal_congr h3 _ _

private theorem tauA_e : tauA B = tauA A := by
  have hle : ∀ a a' : A, Le a a' ↔ Le (e.toEquiv a) (e.toEquiv a') :=
    fun a a' => (rel_e2 e rpLe a a').symm
  have hpos : ∀ a : A, Pos a ↔ Pos (e.toEquiv a) := fun a => (rel_e1 e rpPos a).symm
  have h1 := binNum_equiv e.toEquiv hle hpos (bB := TNum) (bA := TNum)
    (fun k => (rel_e1 e rpTnum k).symm)
  have h2 := binNum_equiv e.toEquiv hle hpos (bB := TDen) (bA := TDen)
    (fun k => (rel_e1 e rpTden k).symm)
  have h3 : TNeg B ↔ TNeg A := rel_e0 e rpTneg
  unfold tauA
  rw [← h1, ← h2]
  exact ratVal_congr h3 _ _

private theorem ncard_e (KA : A → Prop) (KB : B → Prop) (h : ∀ a, KA a ↔ KB (e a)) :
    {b : B | KB b}.ncard = {a : A | KA a}.ncard :=
  (ncard_setOf_equiv e.toEquiv h).symm

private theorem gammaA_e : gammaA B = gammaA A := by
  ext m
  constructor
  · rintro ⟨g, hg, hc⟩
    refine ⟨e.symm g, ?_, ?_⟩
    · rw [Gam, ← rel_e1 e]; simpa [Gam] using hg
    · rw [← hc]
      refine (ncard_e e _ _ fun u => ?_).symm
      change RelMap _ _ ↔ RelMap _ _
      rw [← rel_e2 e]; simp
  · rintro ⟨g, hg, hc⟩
    refine ⟨e g, (rel_e1 e _ g).mpr hg, ?_⟩
    rw [← hc]
    exact ncard_e e _ _ fun u => (rel_e2 e rpGunit g u).symm

private theorem holds_of_equiv (h : Holds A) : Holds B := by
  obtain ⟨hfin, h1, h2, h3, h4, hτ, hinc, E, hE1, hE2, hE3⟩ := h
  have hpt : ∀ a : A, Pt (e a) ↔ Pt a := rel_e1 e rpPt
  have hcell : ∀ a : A, Cell (e a) ↔ Cell a := rel_e1 e rpCell
  have hval : ∀ a a' : A, Val (e a) (e a') ↔ Val a a' := rel_e2 e rpVal
  have hsurj : ∀ b : B, ∃ a, e a = b := fun b => ⟨e.symm b, e.apply_symm_apply b⟩
  refine ⟨Finite.of_equiv A e.toEquiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [distA_e]
    exact h1 _ _ ((hpt a).mp hx) ((hpt b).mp hy)
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [distA_e, h2 _ _ ((hpt a).mp hx) ((hpt b).mp hy)]
    exact ⟨fun h => by rw [h], fun h => e.injective h⟩
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [distA_e, distA_e]
    exact h3 _ _ ((hpt a).mp hx) ((hpt b).mp hy)
  · intro x y z hx hy hz
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := hsurj z
    rw [distA_e, distA_e, distA_e]
    exact h4 _ _ _ ((hpt a).mp hx) ((hpt b).mp hy) ((hpt c).mp hz)
  · rw [tauA_e e]; exact hτ
  · intro hall
    refine hinc fun v hv => ?_
    have := hall (e v) ((hpt v).mpr hv)
    rw [gammaA_e e] at this
    rwa [ncard_e e (fun c => Cell c ∧ Val c v) (fun c => Cell c ∧ Val c (e v))
      (fun c => by rw [hcell, hval])] at this
  · refine ⟨fun b => e (E (e.symm b)), fun c hc => ?_, fun v hv => ?_, fun c d hc hd hv => ?_⟩
    · obtain ⟨a, rfl⟩ := hsurj c
      rw [hpt, e.symm_apply_apply]
      exact hE1 _ ((hcell a).mp hc)
    · obtain ⟨w, rfl⟩ := hsurj v
      have := hE2 w ((hpt w).mp hv)
      rw [gammaA_e e]
      rwa [ncard_e e (fun c => Cell c ∧ E c = w)
        (fun c => Cell c ∧ e (E (e.symm c)) = e w) (fun c => by
          rw [hcell, e.symm_apply_apply]
          exact and_congr_right fun _ => ⟨fun h => by rw [h], fun h => e.injective h⟩)]
    · obtain ⟨a, rfl⟩ := hsurj c
      obtain ⟨b, rfl⟩ := hsurj d
      simp only [e.symm_apply_apply]
      rw [distA_e, tauA_e e]
      exact hE3 _ _ ((hcell a).mp hc) ((hpt b).mp hd) ((hval a b).mp hv)

/-- Being a yes-instance is isomorphism-invariant. -/
theorem holds_iso : Holds A ↔ Holds B :=
  ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

end Iso

/-- The problem, on finite structures of `Spec.L`: a metric on the points, a positive
threshold, a database violating `Γ`, and a `(δ ≤ τ)`-repair (see `Spec.Holds`). -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => holds_iso e

/-! ### Well-formedness -/

/-- Well-formedness: the bit positions are linearly ordered by `le`, the distance matrix
has an entry for every pair of points, and every cell has exactly one value, which is a
point. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∀ k, rpPos(k) → rpLe(k, k)) ∧
    (∀ k l, rpPos(k) → rpPos(l) → rpLe(k, l) → rpLe(l, k) → k ≐ l) ∧
    (∀ k l m, rpPos(k) → rpPos(l) → rpPos(m) → rpLe(k, l) → rpLe(l, m) → rpLe(k, m)) ∧
    (∀ k l, rpPos(k) → rpPos(l) → rpLe(k, l) ∨ rpLe(l, k)) ∧
    (∀ x y, rpPt(x) → rpPt(y) → rpEntry(x, y)) ∧
    (∀ c, rpCell(c) → ∃ p, rpPt(p) ∧ rpVal(c, p) ∧ ∀ q, rpPt(q) → rpVal(c, q) → q ≐ p)

/-- The well-formed structures: those satisfying `Spec.wfSentence`. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

variable (A : Type) [Spec.L.Structure A] in
/-- The meaning of `Spec.wfSentence`. -/
def WF : Prop :=
  (∀ k : A, Pos k → Le k k) ∧
  (∀ k l : A, Pos k → Pos l → Le k l → Le l k → k = l) ∧
  (∀ k l m : A, Pos k → Pos l → Pos m → Le k l → Le l m → Le k m) ∧
  (∀ k l : A, Pos k → Pos l → Le k l ∨ Le l k) ∧
  (∀ x y : A, Pt x → Pt y → Entry x y) ∧
  (∀ c : A, Cell c → ∃ p, Pt p ∧ Val c p ∧ ∀ q, Pt q → Val c q → q = p)

theorem wellFormed_iff (A : Type) [Spec.L.Structure A] : wellFormed A ↔ WF A := by
  change A ⊨ wfSentence ↔ _
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_inf, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]
  rfl

/-! ### Structures matching an instance -/

/-- A correspondence between a structure and a concrete instance: an enumeration of the
points and one of the cells, under which the structure carries the distances, the
threshold, the values of the cells and (on the profiles that can occur) the constraint of
the instance, whose matrix is square and whose database is over `M`. -/
structure Match (I : Problem.Instance) (A : Type) [Spec.L.Structure A] where
  /-- The `i`-th point. -/
  pt : Fin I.numPoints → A
  /-- The `j`-th cell. -/
  cell : Fin I.numCells → A
  pt_pt : ∀ i, Pt (pt i)
  pt_inj : Function.Injective pt
  pt_surj : ∀ x, Pt x → ∃ i, pt i = x
  cell_cell : ∀ j, Cell (cell j)
  cell_inj : Function.Injective cell
  cell_surj : ∀ c, Cell c → ∃ j, cell j = c
  square : I.DistIsSquare
  overM : I.DatabaseOverM
  dist : ∀ i j, distA (pt i) (pt j) = I.δ i j
  tau : tauA A = I.tau
  val : ∀ j i, Val (cell j) (pt i) ↔ I.D j = i
  gamma : ∀ m ≤ I.numCells, m ∈ gammaA A ↔ m ∈ I.gamma

namespace Match

variable {I : Problem.Instance} {A : Type} [Spec.L.Structure A] (M : Match I A)
include M

private theorem count (Q : A → Prop) [DecidablePred Q] :
    {c : A | Cell c ∧ Q c}.ncard = (Finset.univ.filter fun j => Q (M.cell j)).card := by
  have h : {c : A | Cell c ∧ Q c} = M.cell '' ↑(Finset.univ.filter fun j => Q (M.cell j)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨hc, hq⟩
      obtain ⟨j, rfl⟩ := M.cell_surj c hc
      exact ⟨j, hq, rfl⟩
    · rintro ⟨j, hq, rfl⟩
      exact ⟨M.cell_cell j, hq⟩
  rw [h, Set.ncard_image_of_injective _ M.cell_inj, Set.ncard_coe_finset]

private theorem D_lt (j : Fin I.numCells) : I.D j < I.numPoints :=
  M.overM _ (List.get_mem _ _)

omit M in
private theorem count_le (Q : Fin I.numCells → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card ≤ I.numCells := by
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin I.numCells)) Q

omit M in
private theorem profile_le (E : Fin I.numCells → ℕ) (v : ℕ) : I.profile E v ≤ I.numCells := by
  unfold Problem.Instance.profile
  exact count_le _

private theorem profile_D (i : Fin I.numPoints) :
    {c : A | Cell c ∧ Val c (M.pt i)}.ncard = I.profile I.D i := by
  classical
  rw [M.count, Problem.Instance.profile]
  congr 1
  ext j
  simp [M.val]

/-- On a structure matching an instance, the problem and the concrete question agree. -/
theorem holds_iff [Finite A] : Holds A ↔ Problem.IsYes I := by
  classical
  constructor
  · rintro ⟨-, h1, h2, h3, h4, hτ, hinc, E, hE1, hE2, hE3⟩
    refine ⟨M.square, ⟨?_, ?_, ?_, ?_⟩, M.overM, M.tau ▸ hτ, ?_, ?_⟩
    · intro x hx y hy
      have := h1 _ _ (M.pt_pt ⟨x, hx⟩) (M.pt_pt ⟨y, hy⟩)
      rwa [M.dist] at this
    · intro x hx y hy
      have := h2 _ _ (M.pt_pt ⟨x, hx⟩) (M.pt_pt ⟨y, hy⟩)
      rw [M.dist, M.pt_inj.eq_iff, Fin.mk.injEq] at this
      exact this
    · intro x hx y hy
      have := h3 _ _ (M.pt_pt ⟨x, hx⟩) (M.pt_pt ⟨y, hy⟩)
      rwa [M.dist, M.dist] at this
    · intro x hx y hy z hz
      have := h4 _ _ _ (M.pt_pt ⟨x, hx⟩) (M.pt_pt ⟨y, hy⟩) (M.pt_pt ⟨z, hz⟩)
      rwa [M.dist, M.dist, M.dist] at this
    · intro hall
      refine hinc fun v hv => ?_
      obtain ⟨i, rfl⟩ := M.pt_surj v hv
      rw [M.profile_D, M.gamma _ (profile_le _ _)]
      exact hall i i.2
    · have hpe : ∀ j, ∃ i, M.pt i = E (M.cell j) := fun j => M.pt_surj _ (hE1 _ (M.cell_cell j))
      let E' : Fin I.numCells → Fin I.numPoints := fun j => Classical.choose (hpe j)
      have hE' : ∀ j, M.pt (E' j) = E (M.cell j) := fun j => Classical.choose_spec (hpe j)
      refine ⟨fun j => E' j, fun j => (E' j).2, fun v hv => ?_, fun j => ?_⟩
      · have := hE2 (M.pt ⟨v, hv⟩) (M.pt_pt _)
        rw [M.count, M.gamma _ (count_le _)] at this
        convert this using 1
        unfold Problem.Instance.profile
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hE', M.pt_inj.eq_iff, Fin.ext_iff]
      · have := hE3 (M.cell j) (M.pt ⟨I.D j, M.D_lt j⟩) (M.cell_cell j) (M.pt_pt _)
          ((M.val _ _).mpr rfl)
        rw [← hE', M.dist, M.tau] at this
        exact this
  · rintro ⟨-, ⟨h1, h2, h3, h4⟩, -, hτ, hinc, E', hE1, hE2, hE3⟩
    refine ⟨inferInstance, ?_, ?_, ?_, ?_, M.tau ▸ hτ, ?_, ?_⟩
    · intro x y hx hy
      obtain ⟨i, rfl⟩ := M.pt_surj x hx
      obtain ⟨j, rfl⟩ := M.pt_surj y hy
      rw [M.dist]
      exact h1 i i.2 j j.2
    · intro x y hx hy
      obtain ⟨i, rfl⟩ := M.pt_surj x hx
      obtain ⟨j, rfl⟩ := M.pt_surj y hy
      rw [M.dist, M.pt_inj.eq_iff, Fin.ext_iff]
      exact h2 i i.2 j j.2
    · intro x y hx hy
      obtain ⟨i, rfl⟩ := M.pt_surj x hx
      obtain ⟨j, rfl⟩ := M.pt_surj y hy
      rw [M.dist, M.dist]
      exact h3 i i.2 j j.2
    · intro x y z hx hy hz
      obtain ⟨i, rfl⟩ := M.pt_surj x hx
      obtain ⟨j, rfl⟩ := M.pt_surj y hy
      obtain ⟨k, rfl⟩ := M.pt_surj z hz
      rw [M.dist, M.dist, M.dist]
      exact h4 i i.2 j j.2 k k.2
    · intro hall
      refine hinc fun v hv => ?_
      have := hall (M.pt ⟨v, hv⟩) (M.pt_pt _)
      rwa [M.profile_D, M.gamma _ (profile_le _ _)] at this
    · let E : A → A := fun c =>
        if h : ∃ j, M.cell j = c then M.pt ⟨E' (Classical.choose h), hE1 _⟩ else c
      have key : ∀ j, E (M.cell j) = M.pt ⟨E' j, hE1 j⟩ := by
        intro j
        have h : ∃ j', M.cell j' = M.cell j := ⟨j, rfl⟩
        simp only [E, h, ↓reduceDIte]
        exact congrArg (fun t => M.pt ⟨E' t, hE1 t⟩) (M.cell_inj (Classical.choose_spec h))
      refine ⟨E, fun c hc => ?_, fun v hv => ?_, fun c d hc hd hv => ?_⟩
      · obtain ⟨j, rfl⟩ := M.cell_surj c hc
        rw [key]
        exact M.pt_pt _
      · obtain ⟨i, rfl⟩ := M.pt_surj v hv
        rw [M.count, M.gamma _ (count_le _)]
        convert hE2 i i.2 using 1
        unfold Problem.Instance.profile
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [key, M.pt_inj.eq_iff, Fin.ext_iff]
      · obtain ⟨j, rfl⟩ := M.cell_surj c hc
        obtain ⟨i, rfl⟩ := M.pt_surj d hd
        rw [key, M.dist, M.tau]
        have hi : I.D j = i := (M.val j i).mp hv
        rw [← hi]
        exact hE3 j

end Match

/-! ### The encoding -/

/-- The length of the longest row of a matrix. -/
def maxLen : List (List ℚ) → ℕ
  | [] => 0
  | r :: rs => max r.length (maxLen rs)

/-- The number of point elements of the encoding: the number of rows of the distance matrix,
or the length of its longest row if that is larger (the two agree on a square matrix). -/
def numIdx (I : Problem.Instance) : ℕ := max I.dist.length (maxLen I.dist)

/-- The universe of the encoding of an instance: the point indices `0, …, numIdx - 1`, the
cells, `size I` bit positions, one element per member of `Γ`, and, for each member `g` of
`Γ`, `min g (numCells + 1)` units. -/
abbrev Univ (I : Problem.Instance) : Type :=
  Fin (numIdx I) ⊕ Fin I.numCells ⊕ Fin (Problem.size I) ⊕ {g : ℕ // g ∈ I.gamma} ⊕
    (Σ g : {g : ℕ // g ∈ I.gamma}, Fin (min g.1 (I.numCells + 1)))

set_option synthInstance.maxSize 1000 in
/-- Decidable equality on the universe of an encoding. -/
instance instDecidableEqUniv (I : Problem.Instance) : DecidableEq (Univ I) := inferInstance

/-- The encoder: the relations of the encoded structure, as computations. -/
def relBool (I : Problem.Instance) {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Univ I) :
    Bool :=
  match n, R with
  | _, .pt => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .entry => match x 0, x 1 with
    | .inl a, .inl b => decide (b.1 < (I.dist.getD a.1 []).length)
    | _, _ => false
  | _, .cell => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .val => match x 0, x 1 with
    | .inr (.inl c), .inl p => decide (I.D c = p.1)
    | _, _ => false
  | _, .pos => match x 0 with
    | .inr (.inr (.inl _)) => true
    | _ => false
  | _, .le => match x 0, x 1 with
    | .inr (.inr (.inl k)), .inr (.inr (.inl k')) => decide (k ≤ k')
    | _, _ => false
  | _, .dneg => match x 0, x 1 with
    | .inl a, .inl b => decide (I.δ a b < 0)
    | _, _ => false
  | _, .dnum => match x 0, x 1, x 2 with
    | .inl a, .inl b, .inr (.inr (.inl k)) => (I.δ a b).num.natAbs.testBit k
    | _, _, _ => false
  | _, .dden => match x 0, x 1, x 2 with
    | .inl a, .inl b, .inr (.inr (.inl k)) => (I.δ a b).den.testBit k
    | _, _, _ => false
  | _, .tneg => decide (I.tau < 0)
  | _, .tnum => match x 0 with
    | .inr (.inr (.inl k)) => I.tau.num.natAbs.testBit k
    | _ => false
  | _, .tden => match x 0 with
    | .inr (.inr (.inl k)) => I.tau.den.testBit k
    | _ => false
  | _, .gam => match x 0 with
    | .inr (.inr (.inr (.inl _))) => true
    | _ => false
  | _, .gunit => match x 0, x 1 with
    | .inr (.inr (.inr (.inl g))), .inr (.inr (.inr (.inr u))) => decide (u.1 = g)
    | _, _ => false

section SizeBounds

private theorem natBits_pos (n : ℕ) : 1 ≤ Problem.natBits n := le_max_left _ _

private theorem lt_two_pow_natBits (n : ℕ) : n < 2 ^ Problem.natBits n :=
  lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

private theorem ratBits_ge (q : ℚ) :
    Problem.natBits q.num.natAbs + 1 ≤ Problem.ratBits q ∧
      Problem.natBits q.den + 1 ≤ Problem.ratBits q ∧ 3 ≤ Problem.ratBits q := by
  have := natBits_pos q.num.natAbs
  have := natBits_pos q.den
  unfold Problem.ratBits
  omega

private theorem length_le_sum_map {α : Type} (f : α → ℕ) (hf : ∀ a, 1 ≤ f a) (l : List α) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := hf a; omega

/-- The part of the size counting the distance matrix. -/
private def distPart (l : List (List ℚ)) : ℕ :=
  (l.map (fun row => 1 + (row.map Problem.ratBits).sum)).sum

private theorem distPart_ge (l : List (List ℚ)) :
    l.length ≤ distPart l ∧ maxLen l ≤ distPart l := by
  induction l with
  | nil => simp [distPart, maxLen]
  | cons r l ih =>
    have hr := length_le_sum_map Problem.ratBits (fun q => le_trans (by norm_num)
      (ratBits_ge q).2.2) r
    simp only [distPart, List.length_cons, List.map_cons, List.sum_cons, maxLen] at ih ⊢
    omega

private theorem size_eq (I : Problem.Instance) :
    Problem.size I = distPart I.dist + I.gamma.sum Problem.natBits +
      (I.cells.map Problem.natBits).sum + Problem.ratBits I.tau + 1 := rfl

private theorem numIdx_le_size (I : Problem.Instance) : numIdx I ≤ Problem.size I := by
  have := distPart_ge I.dist
  rw [size_eq, numIdx]
  omega

private theorem numCells_le_size (I : Problem.Instance) : I.numCells ≤ Problem.size I := by
  have := length_le_sum_map Problem.natBits natBits_pos I.cells
  rw [size_eq, Problem.Instance.numCells]
  omega

private theorem card_gamma_le_size (I : Problem.Instance) : I.gamma.card ≤ Problem.size I := by
  have := Finset.card_nsmul_le_sum I.gamma Problem.natBits 1 (fun g _ => natBits_pos g)
  rw [smul_eq_mul, mul_one] at this
  rw [size_eq]
  omega

private theorem ratBits_tau_le_size (I : Problem.Instance) :
    Problem.ratBits I.tau ≤ Problem.size I := by
  rw [size_eq]; omega

private theorem ratBits_δ_le_size (I : Problem.Instance) (a b : ℕ) :
    Problem.ratBits (I.δ a b) ≤ Problem.size I := by
  have h3 := (ratBits_ge I.tau).2.2
  have hτ := ratBits_tau_le_size I
  unfold Problem.Instance.δ
  have h0 : Problem.ratBits 0 = 3 := by decide
  rcases hrow : I.dist[a]? with _ | row
  · have : I.dist.getD a [] = [] := by rw [List.getD_eq_getElem?_getD, hrow]; rfl
    rw [this, List.getD_nil, h0]
    omega
  · have : I.dist.getD a [] = row := by rw [List.getD_eq_getElem?_getD, hrow]; rfl
    rw [this, List.getD_eq_getElem?_getD]
    rcases hq : row[b]? with _ | q
    · rw [Option.getD_none, h0]
      omega
    · rw [Option.getD_some]
      have hrowmem : row ∈ I.dist := List.mem_of_getElem? hrow
      have hqmem : q ∈ row := List.mem_of_getElem? hq
      have h1 : Problem.ratBits q ≤ (row.map Problem.ratBits).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hqmem)
      have h2 : 1 + (row.map Problem.ratBits).sum ≤ distPart I.dist :=
        List.le_sum_of_mem (List.mem_map_of_mem (f := fun row =>
          1 + (row.map Problem.ratBits).sum) hrowmem)
      rw [size_eq]
      omega

private theorem num_lt (I : Problem.Instance) (q : ℚ) (hq : Problem.ratBits q ≤ Problem.size I) :
    q.num.natAbs < 2 ^ Problem.size I ∧ q.den < 2 ^ Problem.size I := by
  have h := ratBits_ge q
  constructor
  · exact lt_of_lt_of_le (lt_two_pow_natBits _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact lt_of_lt_of_le (lt_two_pow_natBits _) (Nat.pow_le_pow_right (by norm_num) (by omega))

end SizeBounds

/-- The encoding of instances: points, cells, bit positions, the members of `Γ`, and their
units, with the relations computed by `Spec.relBool`. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => relBool I R x
  card_le := ⟨5, 2, fun I => by
    have h1 := numIdx_le_size I
    have h2 := numCells_le_size I
    have h3 := card_gamma_le_size I
    have h4 : ∑ g : {g : ℕ // g ∈ I.gamma}, min g.1 (I.numCells + 1) ≤
        I.gamma.card * (I.numCells + 1) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset {g : ℕ // g ∈ I.gamma})
        (fun g => min g.1 (I.numCells + 1)) (I.numCells + 1) (fun g _ => min_le_right _ _)
      simpa using this
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_sigma, Fintype.card_coe]
    have h5 : I.gamma.card * (I.numCells + 1) ≤ Problem.size I * (Problem.size I + 1) :=
      Nat.mul_le_mul h3 (by omega)
    nlinarith⟩
  le_card := ⟨1, 1, fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, pow_one]
    omega⟩

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Reading an encoded instance -/

/-- `ratVal` reads a rational back from its sign, the absolute value of its numerator, and
its denominator. -/
theorem ratVal_rat (q : ℚ) : ratVal (q < 0) q.num.natAbs q.den = q := by
  unfold ratVal
  have hq := Rat.num_div_den q
  split_ifs with h
  · have hn : q.num < 0 := Rat.num_neg.mpr h
    have : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact abs_of_neg (by exact_mod_cast hn)
    rw [this, neg_div, neg_neg, hq]
  · have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (not_lt.mp h)
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact abs_of_nonneg (by exact_mod_cast hn)
    rw [this, hq]

namespace Enc

variable (I : Problem.Instance)

/-- The element of the encoding standing for the point index `a`. -/
def ptU (a : Fin (numIdx I)) : encoding.Univ I := Sum.inl a
/-- The element of the encoding standing for the cell `j`. -/
def cellU (j : Fin I.numCells) : encoding.Univ I := Sum.inr (Sum.inl j)
/-- The element of the encoding standing for the bit position `k`. -/
def posU (k : Fin (Problem.size I)) : encoding.Univ I := Sum.inr (Sum.inr (Sum.inl k))
/-- The element of the encoding standing for the member `g` of `Γ`. -/
def gamU (g : {g : ℕ // g ∈ I.gamma}) : encoding.Univ I :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl g)))
/-- A unit of the encoding. -/
def unitU (u : Σ g : {g : ℕ // g ∈ I.gamma}, Fin (min g.1 (I.numCells + 1))) :
    encoding.Univ I :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))

variable {I}

theorem univ_cases (x : encoding.Univ I) :
    (∃ a, x = ptU I a) ∨ (∃ j, x = cellU I j) ∨ (∃ k, x = posU I k) ∨ (∃ g, x = gamU I g) ∨
      ∃ u, x = unitU I u := by
  rcases x with a | j | k | g | u
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, rfl⟩)))

theorem ptU_injective : Function.Injective (ptU I) := fun _ _ h => Sum.inl_injective h
theorem posU_injective : Function.Injective (posU I) :=
  fun _ _ h => Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
theorem unitU_injective : Function.Injective (unitU I) :=
  fun _ _ h => Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))

theorem pt_iff (x : encoding.Univ I) : Pt x ↔ ∃ a, x = ptU I a := by
  rcases univ_cases x with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨g, rfl⟩ | ⟨u, rfl⟩ <;>
    first
    | exact iff_of_true rfl ⟨_, rfl⟩
    | exact iff_of_false (fun h => Bool.noConfusion h)
        (by rintro ⟨_, h⟩; cases h)

theorem cell_iff (x : encoding.Univ I) : Cell x ↔ ∃ j, x = cellU I j := by
  rcases univ_cases x with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨g, rfl⟩ | ⟨u, rfl⟩ <;>
    first
    | exact iff_of_true rfl ⟨_, rfl⟩
    | exact iff_of_false (fun h => Bool.noConfusion h)
        (by rintro ⟨_, h⟩; cases h)

theorem pos_iff (x : encoding.Univ I) : Pos x ↔ ∃ k, x = posU I k := by
  rcases univ_cases x with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨g, rfl⟩ | ⟨u, rfl⟩ <;>
    first
    | exact iff_of_true rfl ⟨_, rfl⟩
    | exact iff_of_false (fun h => Bool.noConfusion h)
        (by rintro ⟨_, h⟩; cases h)

theorem gam_iff (x : encoding.Univ I) : Gam x ↔ ∃ g, x = gamU I g := by
  rcases univ_cases x with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨g, rfl⟩ | ⟨u, rfl⟩ <;>
    first
    | exact iff_of_true rfl ⟨_, rfl⟩
    | exact iff_of_false (fun h => Bool.noConfusion h)
        (by rintro ⟨_, h⟩; cases h)

theorem le_posU (k k' : Fin (Problem.size I)) : Le (posU I k) (posU I k') ↔ k ≤ k' :=
  decide_eq_true_iff

theorem entry_ptU (a b : Fin (numIdx I)) :
    Entry (ptU I a) (ptU I b) ↔ b.1 < (I.dist.getD a.1 []).length :=
  decide_eq_true_iff

theorem val_cellU (j : Fin I.numCells) (x : encoding.Univ I) :
    Val (cellU I j) x ↔ ∃ a, x = ptU I a ∧ I.D j = a.1 := by
  rcases univ_cases x with ⟨a, rfl⟩ | ⟨j', rfl⟩ | ⟨k, rfl⟩ | ⟨g, rfl⟩ | ⟨u, rfl⟩
  · change decide _ = true ↔ _
    rw [decide_eq_true_iff]
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨a', h1, h2⟩ => by rw [ptU_injective h1]; exact h2⟩
  all_goals exact iff_of_false (fun h => by cases h) (by rintro ⟨_, h, -⟩; cases h)

theorem dneg_ptU (a b : Fin (numIdx I)) : DNeg (ptU I a) (ptU I b) ↔ I.δ a b < 0 :=
  decide_eq_true_iff

theorem dnum_ptU (a b : Fin (numIdx I)) (k : Fin (Problem.size I)) :
    DNum (ptU I a) (ptU I b) (posU I k) ↔ (I.δ a b).num.natAbs.testBit k = true := Iff.rfl

theorem dden_ptU (a b : Fin (numIdx I)) (k : Fin (Problem.size I)) :
    DDen (ptU I a) (ptU I b) (posU I k) ↔ (I.δ a b).den.testBit k = true := Iff.rfl

theorem tneg_iff : TNeg (encoding.Univ I) ↔ I.tau < 0 := decide_eq_true_iff

theorem tnum_posU (k : Fin (Problem.size I)) :
    TNum (posU I k) ↔ I.tau.num.natAbs.testBit k = true := Iff.rfl

theorem tden_posU (k : Fin (Problem.size I)) : TDen (posU I k) ↔ I.tau.den.testBit k = true :=
  Iff.rfl

theorem gunit_gamU (g : {g : ℕ // g ∈ I.gamma}) (x : encoding.Univ I) :
    GUnit (gamU I g) x ↔ ∃ t, x = unitU I ⟨g, t⟩ := by
  rcases univ_cases x with ⟨a, rfl⟩ | ⟨j', rfl⟩ | ⟨k, rfl⟩ | ⟨g', rfl⟩ | ⟨⟨g', t⟩, rfl⟩
  all_goals try exact iff_of_false (fun h => by cases h) (by rintro ⟨_, h⟩; cases h)
  change decide _ = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro rfl; exact ⟨t, rfl⟩
  · rintro ⟨t', h⟩
    have := unitU_injective h
    exact congrArg Sigma.fst this

theorem binNum_enc (b : encoding.Univ I → Prop) (m : ℕ) (hm : m < 2 ^ Problem.size I)
    (hb : ∀ k, b (posU I k) ↔ m.testBit k = true) :
    binNum (Le (A := encoding.Univ I)) Pos b = m := by
  have hset : {p | Pos p ∧ b p} = posU I '' {k | m.testBit k = true} := by
    ext p
    rw [Set.mem_ofPred_eq, pos_iff]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, (hb k).mp hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, (hb k).mpr hk⟩
  have hrank : ∀ k, bitRank (Le (A := encoding.Univ I)) Pos (posU I k) = k := by
    intro k
    have : {q | Pos q ∧ Le q (posU I k) ∧ q ≠ posU I k} = posU I '' ↑(Finset.Iio k) := by
      ext q
      rw [Set.mem_ofPred_eq, pos_iff]
      constructor
      · rintro ⟨⟨k', rfl⟩, hle, hne⟩
        refine ⟨k', ?_, rfl⟩
        rw [Finset.coe_Iio, Set.mem_Iio]
        exact lt_of_le_of_ne ((le_posU k' k).mp hle) (fun h => hne (by rw [h]))
      · rintro ⟨k', hk', rfl⟩
        rw [Finset.coe_Iio, Set.mem_Iio] at hk'
        exact ⟨⟨k', rfl⟩, (le_posU k' k).mpr hk'.le,
          fun h => (ne_of_lt hk') (posU_injective h)⟩
    unfold bitRank
    rw [this, Set.ncard_image_of_injective _ posU_injective, Set.ncard_coe_finset, Fin.card_Iio]
  unfold binNum
  rw [hset, finsum_mem_image posU_injective.injOn]
  simp_rw [hrank]
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  conv_rhs => rw [← binValue_binEncode (P := Fin (Problem.size I)) (k := m) (by simpa using hm)]
  unfold binValue binEncode
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, posRank_fin]

theorem distA_enc (a b : Fin (numIdx I)) : distA (ptU I a) (ptU I b) = I.δ a b := by
  have hb := num_lt I _ (ratBits_δ_le_size I a b)
  unfold distA
  rw [binNum_enc _ _ hb.1 (dnum_ptU a b), binNum_enc _ _ hb.2 (dden_ptU a b)]
  exact (ratVal_congr (dneg_ptU a b) _ _).trans (ratVal_rat _)

theorem tauA_enc : tauA (encoding.Univ I) = I.tau := by
  have hb := num_lt I _ (ratBits_tau_le_size I)
  unfold tauA
  rw [binNum_enc _ _ hb.1 tnum_posU, binNum_enc _ _ hb.2 tden_posU]
  exact (ratVal_congr tneg_iff _ _).trans (ratVal_rat _)

theorem ncard_units (g : {g : ℕ // g ∈ I.gamma}) :
    {u : encoding.Univ I | GUnit (gamU I g) u}.ncard = min g.1 (I.numCells + 1) := by
  have : {u : encoding.Univ I | GUnit (gamU I g) u} =
      (fun t => unitU I ⟨g, t⟩) '' Set.univ := by
    ext u
    rw [Set.mem_ofPred_eq, gunit_gamU]
    simp [eq_comm]
  rw [this, Set.ncard_image_of_injective _ (fun t t' h => by
    have := unitU_injective h
    simpa using this), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem gammaA_enc (m : ℕ) (hm : m ≤ I.numCells) :
    m ∈ gammaA (encoding.Univ I) ↔ m ∈ I.gamma := by
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨g, rfl⟩ := (gam_iff x).mp hx
    rw [ncard_units] at hc
    have : g.1 = m := by
      rcases le_total g.1 (I.numCells + 1) with h | h
      · rwa [min_eq_left h] at hc
      · rw [min_eq_right h] at hc; omega
    rw [← this]; exact g.2
  · intro h
    refine ⟨gamU I ⟨m, h⟩, (gam_iff _).mpr ⟨_, rfl⟩, ?_⟩
    rw [ncard_units]
    exact min_eq_left (Nat.le_succ_of_le hm)

private theorem maxLen_le (l : List (List ℚ)) (m : ℕ) (h : ∀ r ∈ l, r.length ≤ m) :
    maxLen l ≤ m := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons r l ih =>
    exact max_le (h r List.mem_cons_self) (ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

private theorem le_maxLen (l : List (List ℚ)) (r : List ℚ) (hr : r ∈ l) : r.length ≤ maxLen l := by
  induction l with
  | nil => simp at hr
  | cons r' l ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

private theorem numIdx_eq (hsq : I.DistIsSquare) : numIdx I = I.numPoints :=
  max_eq_left (maxLen_le _ _ fun r hr => (hsq r hr).le)

/-- The encoding of an instance with a square matrix and a database over `M` matches the
instance. -/
def matchEnc (hsq : I.DistIsSquare) (hov : I.DatabaseOverM) : Match I (encoding.Univ I) where
  pt i := ptU I ⟨i, lt_of_lt_of_le i.2 (le_max_left _ _)⟩
  cell j := cellU I j
  pt_pt _ := (pt_iff _).mpr ⟨_, rfl⟩
  pt_inj i i' h := Fin.ext (by simpa using congrArg Fin.val (ptU_injective h))
  pt_surj x hx := by
    obtain ⟨a, rfl⟩ := (pt_iff x).mp hx
    exact ⟨⟨a, by rw [← numIdx_eq hsq]; exact a.2⟩, rfl⟩
  cell_cell _ := (cell_iff _).mpr ⟨_, rfl⟩
  cell_inj _ _ h := Sum.inl_injective (Sum.inr_injective h)
  cell_surj c hc := ((cell_iff c).mp hc).imp fun _ h => h.symm
  square := hsq
  overM := hov
  dist _ _ := distA_enc _ _
  tau := tauA_enc
  val j i := by
    rw [val_cellU]
    constructor
    · rintro ⟨a, h, h'⟩
      rw [← ptU_injective h] at h'
      exact h'
    · intro h
      exact ⟨_, rfl, h⟩
  gamma m hm := gammaA_enc m hm

theorem wf_enc (hsq : I.DistIsSquare) (hov : I.DatabaseOverM) : WF (encoding.Univ I) := by
  refine ⟨fun k hk => ?_, fun k l hk hl hkl hlk => ?_, fun k l m hk hl hm hkl hlm => ?_,
    fun k l hk hl => ?_, fun x y hx hy => ?_, fun c hc => ?_⟩
  · obtain ⟨k, rfl⟩ := (pos_iff k).mp hk
    exact (le_posU k k).mpr le_rfl
  · obtain ⟨k, rfl⟩ := (pos_iff k).mp hk
    obtain ⟨l, rfl⟩ := (pos_iff l).mp hl
    exact congrArg (posU I) (le_antisymm ((le_posU _ _).mp hkl) ((le_posU _ _).mp hlk))
  · obtain ⟨k, rfl⟩ := (pos_iff k).mp hk
    obtain ⟨l, rfl⟩ := (pos_iff l).mp hl
    obtain ⟨m, rfl⟩ := (pos_iff m).mp hm
    exact (le_posU _ _).mpr (le_trans ((le_posU _ _).mp hkl) ((le_posU _ _).mp hlm))
  · obtain ⟨k, rfl⟩ := (pos_iff k).mp hk
    obtain ⟨l, rfl⟩ := (pos_iff l).mp hl
    rcases le_total k l with h | h
    · exact Or.inl ((le_posU _ _).mpr h)
    · exact Or.inr ((le_posU _ _).mpr h)
  · obtain ⟨a, rfl⟩ := (pt_iff x).mp hx
    obtain ⟨b, rfl⟩ := (pt_iff y).mp hy
    rw [entry_ptU]
    have ha : a.1 < I.dist.length := lt_of_lt_of_eq a.2 (numIdx_eq hsq)
    have hb : b.1 < I.numPoints := lt_of_lt_of_eq b.2 (numIdx_eq hsq)
    have : I.dist.getD a.1 [] = I.dist[a.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl
    rw [this, hsq _ (List.getElem_mem ha)]
    exact hb
  · obtain ⟨j, rfl⟩ := (cell_iff c).mp hc
    have hlt : I.D j < numIdx I :=
      lt_of_lt_of_le (hov _ (List.get_mem _ _)) (le_max_left _ _)
    refine ⟨ptU I ⟨I.D j, hlt⟩, (pt_iff _).mpr ⟨_, rfl⟩, (val_cellU j _).mpr ⟨_, rfl, rfl⟩,
      fun q _ hv => ?_⟩
    obtain ⟨a, rfl, h⟩ := (val_cellU j q).mp hv
    exact congrArg (ptU I) (Fin.ext h.symm)

theorem sq_ov_of_wf (h : WF (encoding.Univ I)) : I.DistIsSquare ∧ I.DatabaseOverM := by
  obtain ⟨-, -, -, -, hent, hval⟩ := h
  have hent' : ∀ a b : Fin (numIdx I), b.1 < (I.dist.getD a.1 []).length := fun a b =>
    (entry_ptU a b).mp (hent _ _ ((pt_iff _).mpr ⟨_, rfl⟩) ((pt_iff _).mpr ⟨_, rfl⟩))
  have hidx : numIdx I = I.numPoints := by
    by_contra hne
    have hlt : I.numPoints < numIdx I := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne)
    have := hent' ⟨I.numPoints, hlt⟩ ⟨I.numPoints, hlt⟩
    simp [List.getD_eq_getElem?_getD, Problem.Instance.numPoints] at this
  have hsq : I.DistIsSquare := by
    intro row hrow
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hrow
    apply le_antisymm
    · rw [Problem.Instance.numPoints, ← Problem.Instance.numPoints, ← hidx]
      exact le_trans (le_maxLen _ _ hrow) (le_max_right _ _)
    · by_contra hlt'
      have hlt := lt_of_not_ge hlt'
      have ha' : a < numIdx I := by rw [hidx]; exact ha
      have hb' : I.dist[a].length < numIdx I := by rw [hidx]; exact hlt
      have := hent' ⟨a, ha'⟩ ⟨_, hb'⟩
      have h2 : I.dist.getD a [] = I.dist[a] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl
      rw [h2] at this
      exact lt_irrefl _ this
  refine ⟨hsq, ?_⟩
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨p, -, hvp, -⟩ := hval (cellU I ⟨j, hj⟩) ((cell_iff _).mpr ⟨_, rfl⟩)
  obtain ⟨a, rfl, ha⟩ := (val_cellU _ _).mp hvp
  have : I.cells[j] = a.1 := ha
  rw [this, Problem.Instance.numPoints, ← Problem.Instance.numPoints, ← hidx]
  exact a.2

end Enc

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well-formed and a yes-instance of `Spec.problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  rw [DecisionProblem.min_holds, wellFormed_iff]
  change _ ↔ _ ∧ Holds _
  constructor
  · intro hy
    exact ⟨Enc.wf_enc hy.1 hy.2.2.1, (Enc.matchEnc hy.1 hy.2.2.1).holds_iff.mpr hy⟩
  · rintro ⟨hw, hh⟩
    obtain ⟨hsq, hov⟩ := Enc.sq_ov_of_wf hw
    exact (Enc.matchEnc hsq hov).holds_iff.mp hh

/-! ### The decoding -/

namespace Dec

variable (S : FinPresentation Spec.L)

/-- The points of a presented structure, in increasing order. -/
def ptList : List (Fin S.card) :=
  (Finset.univ.filter fun x => S.relBool rpPt ![x] = true).sort (· ≤ ·)

/-- The cells of a presented structure, in increasing order. -/
def cellList : List (Fin S.card) :=
  (Finset.univ.filter fun x => S.relBool rpCell ![x] = true).sort (· ≤ ·)

/-- The rank of a bit position: the number of positions strictly below it. -/
def rankD (k : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q =>
    S.relBool rpPos ![q] = true ∧ S.relBool rpLe ![q, k] = true ∧ q ≠ k).card

/-- The number written in binary by the bits `b` on the positions. -/
def numD (b : Fin S.card → Bool) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k => S.relBool rpPos ![k] = true ∧ b k = true), 2 ^ rankD S k

/-- The distance between two points of a presented structure. -/
def distD (x y : Fin S.card) : ℚ :=
  ratVal (S.relBool rpDneg ![x, y] = true) (numD S fun k => S.relBool rpDnum ![x, y, k])
    (numD S fun k => S.relBool rpDden ![x, y, k])

/-- The threshold of a presented structure. -/
def tauD : ℚ :=
  ratVal (S.relBool rpTneg ![] = true) (numD S fun k => S.relBool rpTnum ![k])
    (numD S fun k => S.relBool rpTden ![k])

/-- The coincidence constraint of a presented structure: the numbers of units of its
`gam` elements. -/
def gammaD : Finset ℕ :=
  (Finset.univ.filter fun g => S.relBool rpGam ![g] = true).image fun g =>
    (Finset.univ.filter fun u => S.relBool rpGunit ![g, u] = true).card

/-- The instance read off a presented structure: the `i`-th point (in increasing order)
is the point `i`, the `j`-th cell is the cell `j`, and its value is the index of the first
point it is related to by `val`. -/
def decodeInst : Problem.Instance where
  dist := (ptList S).map fun x => (ptList S).map fun y => distD S x y
  gamma := gammaD S
  cells := (cellList S).map fun c => (ptList S).findIdx fun p => S.relBool rpVal ![c, p]
  tau := tauD S

/-- The conditions the decoder checks: the distance matrix has an entry for every pair of
points, and every cell has exactly one value, which is a point. -/
def Checks : Prop :=
  (∀ x y : Fin S.card, S.relBool rpPt ![x] = true → S.relBool rpPt ![y] = true →
    S.relBool rpEntry ![x, y] = true) ∧
  (∀ c : Fin S.card, S.relBool rpCell ![c] = true → ∃ p, S.relBool rpPt ![p] = true ∧
    S.relBool rpVal ![c, p] = true ∧
    ∀ q, S.relBool rpPt ![q] = true → S.relBool rpVal ![c, q] = true → q = p)

instance : Decidable (Checks S) := by unfold Checks; infer_instance

/-- The decoder: the instance read off the structure, when the checks pass. -/
def decode : Option Problem.Instance :=
  if Checks S then some (decodeInst S) else none

variable {S}

private theorem mem_ptList (x : Fin S.card) : x ∈ ptList S ↔ Pt x := by
  rw [ptList, Finset.mem_sort, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem mem_cellList (x : Fin S.card) : x ∈ cellList S ↔ Cell x := by
  rw [cellList, Finset.mem_sort, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem nodup_ptList : (ptList S).Nodup := Finset.sort_nodup _ _
private theorem nodup_cellList : (cellList S).Nodup := Finset.sort_nodup _ _

private theorem binNum_fin (b : Fin S.card → Bool) :
    binNum (Le (A := Fin S.card)) Pos (fun k => b k = true) = numD S b := by
  have hset : {p : Fin S.card | Pos p ∧ b p = true} =
      ↑(Finset.univ.filter fun k => S.relBool rpPos ![k] = true ∧ b k = true) := by
    ext p
    simp [Pos]
  unfold binNum numD
  rw [hset, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold bitRank rankD
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp [Pos, Le]

private theorem distA_fin (x y : Fin S.card) : distA x y = distD S x y := by
  have h1 : binNum (Le (A := Fin S.card)) Pos (DNum x y) =
      numD S (fun k => S.relBool rpDnum ![x, y, k]) := binNum_fin _
  have h2 : binNum (Le (A := Fin S.card)) Pos (DDen x y) =
      numD S (fun k => S.relBool rpDden ![x, y, k]) := binNum_fin _
  unfold distA distD
  rw [h1, h2]
  exact ratVal_congr Iff.rfl _ _

private theorem tauA_fin : tauA (Fin S.card) = tauD S := by
  have h1 : binNum (Le (A := Fin S.card)) Pos TNum =
      numD S (fun k => S.relBool rpTnum ![k]) := binNum_fin _
  have h2 : binNum (Le (A := Fin S.card)) Pos TDen =
      numD S (fun k => S.relBool rpTden ![k]) := binNum_fin _
  unfold tauA tauD
  rw [h1, h2]
  exact ratVal_congr Iff.rfl _ _

private theorem gammaA_fin (m : ℕ) : m ∈ gammaA (Fin S.card) ↔ m ∈ gammaD S := by
  have hc : ∀ g : Fin S.card, {u : Fin S.card | GUnit g u}.ncard =
      (Finset.univ.filter fun u => S.relBool rpGunit ![g, u] = true).card := by
    intro g
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [GUnit]
  simp only [gammaA, Set.mem_ofPred_eq, gammaD, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, hc]
  rfl

private theorem numPoints_dec : (decodeInst S).numPoints = (ptList S).length := by
  simp [Problem.Instance.numPoints, decodeInst]

private theorem numCells_dec : (decodeInst S).numCells = (cellList S).length := by
  simp [Problem.Instance.numCells, decodeInst]

private theorem δ_dec (i j : ℕ) (hi : i < (ptList S).length) (hj : j < (ptList S).length) :
    (decodeInst S).δ i j = distD S (ptList S)[i] (ptList S)[j] := by
  simp [Problem.Instance.δ, decodeInst, List.getD_eq_getElem?_getD, hi, hj]

private theorem D_dec (j : Fin (decodeInst S).numCells) :
    (decodeInst S).D j = (ptList S).findIdx fun p => S.relBool rpVal
      ![(cellList S)[j.1]'(lt_of_lt_of_eq j.2 numCells_dec), p] := by
  have hj : j.1 < (cellList S).length := lt_of_lt_of_eq j.2 numCells_dec
  show ((cellList S).map fun c => (ptList S).findIdx fun p => S.relBool rpVal ![c, p])[j.1]'
    (by simpa using hj) = _
  rw [List.getElem_map]

/-- A presented structure passing the checks matches the instance read off it. -/
def matchDec (hc : Checks S) : Match (decodeInst S) (Fin S.card) where
  pt i := (ptList S)[i.1]'(lt_of_lt_of_eq i.2 numPoints_dec)
  cell j := (cellList S)[j.1]'(lt_of_lt_of_eq j.2 numCells_dec)
  pt_pt i := (mem_ptList _).mp (List.getElem_mem _)
  pt_inj i i' h := Fin.ext ((nodup_ptList.getElem_inj_iff).mp h)
  pt_surj x hx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_ptList x).mpr hx)
    exact ⟨⟨i, by rw [numPoints_dec]; exact hi⟩, rfl⟩
  cell_cell j := (mem_cellList _).mp (List.getElem_mem _)
  cell_inj j j' h := Fin.ext ((nodup_cellList.getElem_inj_iff).mp h)
  cell_surj c hc := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_cellList c).mpr hc)
    exact ⟨⟨j, by rw [numCells_dec]; exact hj⟩, rfl⟩
  square row hrow := by
    simp only [decodeInst, List.mem_map] at hrow
    obtain ⟨x, -, rfl⟩ := hrow
    simp [Problem.Instance.numPoints, decodeInst]
  overM v hv := by
    simp only [decodeInst, List.mem_map] at hv
    obtain ⟨c, hcmem, rfl⟩ := hv
    obtain ⟨p, hp, hvp, -⟩ := hc.2 c ((mem_cellList c).mp hcmem)
    rw [numPoints_dec]
    exact List.findIdx_lt_length.mpr ⟨p, (mem_ptList p).mpr hp, hvp⟩
  dist i j := by
    rw [δ_dec]
    exact distA_fin _ _
  tau := tauA_fin
  val j i := by
    rw [D_dec]
    set c := (cellList S)[j.1]'(lt_of_lt_of_eq j.2 numCells_dec)
    have hcc : Cell c := (mem_cellList _).mp (List.getElem_mem _)
    obtain ⟨p, hp, hvp, huniq⟩ := hc.2 c hcc
    have hlt : (ptList S).findIdx (fun p => S.relBool rpVal ![c, p]) < (ptList S).length :=
      List.findIdx_lt_length.mpr ⟨p, (mem_ptList p).mpr hp, hvp⟩
    have hf : (ptList S)[(ptList S).findIdx (fun p => S.relBool rpVal ![c, p])] = p :=
      huniq _ ((mem_ptList _).mp (List.getElem_mem _))
        (List.findIdx_getElem (p := fun p => S.relBool rpVal ![c, p]) (w := hlt))
    constructor
    · intro hv
      have hi : (ptList S)[i.1]'(lt_of_lt_of_eq i.2 numPoints_dec) = p :=
        huniq _ ((mem_ptList _).mp (List.getElem_mem _)) hv
      rw [← hf] at hi
      exact ((nodup_ptList.getElem_inj_iff).mp hi).symm
    · intro h
      have : (ptList S)[i.1]'(lt_of_lt_of_eq i.2 numPoints_dec) =
          (ptList S)[(ptList S).findIdx (fun p => S.relBool rpVal ![c, p])] := by
        simp only [h]
      change S.relBool rpVal ![c, _] = true
      rw [this]
      exact List.findIdx_getElem (p := fun p => S.relBool rpVal ![c, p]) (w := hlt)
  gamma m _ := gammaA_fin m

theorem decode_sound (I : Problem.Instance) (hI : I ∈ decode S) :
    Problem.IsYes I ↔ problem (Fin S.card) := by
  unfold decode at hI
  split_ifs at hI with hc
  · rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    exact ((matchDec hc).holds_iff).symm
  · simp at hI

theorem decode_total (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  obtain ⟨-, -, -, -, hent, hval⟩ := (wellFormed_iff _).mp hW
  have hc : Checks S := ⟨hent, hval⟩
  simp [decode, hc]

end Dec

/-- The decoding of well-formed structures into instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := Dec.decode
  sound _ I hI := Dec.decode_sound I hI
  total _ _ hW := Dec.decode_total hW

end Spec

/-- **Proposition 17, case 1**: deciding whether a `(δ ≤ τ)`-repair exists is NP-hard, for a
single attribute and a uniform coincidence constraint, on the well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
