import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Hierarchy

/-!
# Existence of a (δ ≤ τ)-repair, over finite structures

The decision problem of `Problem` (Proposition 17, first sentence, of Kaminsky,
Kimelfeld, Livshits, Naumann, Wajc, ICDT 2025) as a problem on finite
structures of the relational vocabulary `Spec.L`, with a faithful encoding of
the concrete instances and a computable decoding of the well-formed
structures.

## The vocabulary

* `attr a`, `point v`, `cell c`: the attributes of the signature, the points of
  the metric space, the cells of the database `D`;
* `label c a`, `val c v`: the label (attribute) and the value (point) of a cell;
* `prof v P`: the element `P` is a coincidence profile of `Γ(v)`;
* `unit P a u`: the element `u` is one unit of the entry of the profile `P` at the
  attribute `a`; that entry is the number of such units (unary);
* `dist x y r`: the element `r` carries the rational number `δ(x, y)`;
* `thr r`: the element `r` carries the threshold `τ`;
* `neg r`, `num r p`, `den r p`: the rational carried by `r` is negative, and
  the binary digits of the absolute value of its numerator and of its
  denominator (`p` a bit position);
* `posn p`, `le p p'`: the bit positions and their order (place values).

## The problem, the well-formed structures, the encoding and the decoding

* `Spec.problem` (`Spec.Holds`): the distances form a metric on the points,
  the threshold is positive, the values of the cells violate the constraint,
  and some assignment of a point to each cell, within the threshold of its
  value, satisfies the constraint.
* `Spec.wfSentence`: each cell has exactly one label, an attribute, and exactly
  one value, a point; each ordered pair of points has exactly one element
  carrying its distance; exactly one element carries the threshold; the order
  of the bit positions is linear.
* `Spec.encoding`: the instance is normalized (`Spec.normalize`: the profile
  entries are capped at `|D| + 1`, the number of attributes at the size of the
  instance, and a capped instance that is not well-formed is replaced by the
  empty instance), then written down on `Spec.Elem`: one element per
  attribute, point, cell, profile, unit of a profile entry, ordered pair of
  points, one for the threshold, and as many bit positions as the size of the
  instance. The elements are enumerated through the sum type
  `Spec.Elem.SumQ` (`Spec.Elem.fintypeOf`), whose numbers of attributes and of
  points are those of the normalized instance, bounded by the size of the
  instance (`Spec.Bound.numAttrs`, `Spec.Bound.numPoints`).
* `Spec.decoding`: a well-formed presented structure is read back as an
  instance (`Spec.dec`), its points, attributes and cells listed in the order
  of the presentation.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

namespace Spec

/-- The relational vocabulary of repair instances: attributes, points, cells
with their labels and values, the coincidence profiles of each point with their
entries in unary, the rational distances and the threshold in binary. -/
fo_language L with rp where
  /-- `attr a`: `a` is an attribute of the signature. -/
  attr : 1
  /-- `point v`: `v` is a point of the metric space. -/
  point : 1
  /-- `cell c`: `c` is a cell of the database. -/
  cell : 1
  /-- `label c a`: the cell `c` is labelled by the attribute `a`. -/
  label : 2
  /-- `val c v`: the value of the cell `c` is the point `v`. -/
  val : 2
  /-- `prof v P`: `P` is a coincidence profile allowed at the point `v`. -/
  prof : 2
  /-- `unit P a u`: `u` is a unit of the entry of the profile `P` at `a`. -/
  unit : 3
  /-- `dist x y r`: `r` carries the distance from `x` to `y`. -/
  dist : 3
  /-- `thr r`: `r` carries the threshold. -/
  thr : 1
  /-- `neg r`: the rational number carried by `r` is negative. -/
  neg : 1
  /-- `num r p`: the numerator of the number carried by `r`, in absolute
  value, has bit 1 at the position `p`. -/
  num : 2
  /-- `den r p`: the denominator of the number carried by `r` has bit 1 at the
  position `p`. -/
  den : 2
  /-- `posn p`: `p` is a bit position. -/
  posn : 1
  /-- `le p p'`: the order of the bit positions. -/
  le : 2

fo_predicates Spec.L rp

/-! ### The problem on structures -/

section Semantics

variable {A : Type} [Spec.L.Structure A]

open Classical in
/-- The rational number carried by an element: its sign, and the binary
numbers of its numerator (in absolute value) and of its denominator, read on
the bit positions. -/
noncomputable def ratVal (r : A) : ℚ :=
  (if RPNeg r then -1 else 1) *
    ((binNum RPLe RPPosn (RPNum r) : ℚ) / (binNum RPLe RPPosn (RPDen r) : ℚ))

variable (A) in
/-- The distances form a metric on the points: nonnegative, zero exactly on
equal points, symmetric, and satisfying the triangle inequality. -/
def IsMetricA : Prop :=
  ∀ x y : A, RPPoint x → RPPoint y → ∀ rxy ryx, RPDist x y rxy → RPDist y x ryx →
    0 ≤ ratVal rxy ∧ (ratVal rxy = 0 ↔ x = y) ∧ ratVal rxy = ratVal ryx ∧
    ∀ z, RPPoint z → ∀ rxz ryz, RPDist x z rxz → RPDist y z ryz →
      ratVal rxz ≤ ratVal rxy + ratVal ryz

variable (A) in
/-- The threshold is positive. -/
def ThresholdPos : Prop := ∀ t : A, RPThr t → 0 < ratVal t

/-- Moving the cell `c` to the point `v` moves it by at most the threshold:
the distance from the value of `c` to `v` is at most `τ`. -/
def WithinThreshold (c v : A) : Prop :=
  ∀ x r t : A, RPVal c x → RPDist x v r → RPThr t → ratVal r ≤ ratVal t

variable (A) in
/-- The assignment `F` of points to cells satisfies the coincidence
constraint: at every point `v`, some allowed profile of `v` has, at every
attribute `a`, as many units as there are cells labelled `a` that `F` sends
to `v`. -/
def SatisfiesA (F : A → A → Prop) : Prop :=
  ∀ v, RPPoint v → ∃ P, RPProf v P ∧ ∀ a, RPAttr a →
    {c | RPCell c ∧ RPLabel c a ∧ F c v}.ncard = {u | RPUnit P a u}.ncard

variable (A) in
/-- Some (δ ≤ τ)-repair exists: a new value for each cell, a point within the
threshold of its old value, such that the new database satisfies the
constraint. -/
def RepairExists : Prop :=
  ∃ f : A → A, (∀ c, RPCell c → RPPoint (f c) ∧ WithinThreshold c (f c)) ∧
    SatisfiesA A (fun c v => f c = v)

variable (A) in
/-- The yes-instances: the distances form a metric, the threshold is
positive, the database (the values `val`) violates the constraint, and some
(δ ≤ τ)-repair exists. -/
def Holds : Prop :=
  IsMetricA A ∧ ThresholdPos A ∧ ¬ SatisfiesA A (fun c v => RPVal c v) ∧ RepairExists A

end Semantics

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B] (e : A ≃[Spec.L] B)

private theorem rel3 (R : Spec.L.Relations 3) (a b c : A) :
    RelMap R ![a, b, c] ↔ RelMap R ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e R ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

private theorem esurj (b : B) : ∃ a, e a = b := ⟨e.symm b, by simp⟩

private theorem ratVal_e (r : A) : ratVal (e r) = ratVal r := by
  have hle : ∀ p p' : A, RPLe p p' ↔ RPLe (e p) (e p') := fun p p' => relMap_equiv₂ e _ p p'
  have hposn : ∀ p : A, RPPosn p ↔ RPPosn (e p) := fun p => relMap_equiv₁ e _ p
  have hnum : binNum RPLe RPPosn (RPNum r) = binNum RPLe RPPosn (RPNum (e r)) :=
    binNum_equiv e.toEquiv hle hposn fun p => relMap_equiv₂ e _ r p
  have hden : binNum RPLe RPPosn (RPDen r) = binNum RPLe RPPosn (RPDen (e r)) :=
    binNum_equiv e.toEquiv hle hposn fun p => relMap_equiv₂ e _ r p
  have hneg : RPNeg r ↔ RPNeg (e r) := relMap_equiv₁ e _ r
  unfold ratVal
  rw [← hnum, ← hden]
  by_cases h : RPNeg r
  · simp [h, hneg.mp h]
  · simp [h, mt hneg.mpr h]

private theorem point_e (x : A) : RPPoint x ↔ RPPoint (e x) := relMap_equiv₁ e _ x
private theorem attr_e (x : A) : RPAttr x ↔ RPAttr (e x) := relMap_equiv₁ e _ x
private theorem cell_e (x : A) : RPCell x ↔ RPCell (e x) := relMap_equiv₁ e _ x
private theorem thr_e (x : A) : RPThr x ↔ RPThr (e x) := relMap_equiv₁ e _ x
private theorem label_e (x y : A) : RPLabel x y ↔ RPLabel (e x) (e y) := relMap_equiv₂ e _ x y
private theorem val_e (x y : A) : RPVal x y ↔ RPVal (e x) (e y) := relMap_equiv₂ e _ x y
private theorem prof_e (x y : A) : RPProf x y ↔ RPProf (e x) (e y) := relMap_equiv₂ e _ x y
private theorem dist_e (x y z : A) : RPDist x y z ↔ RPDist (e x) (e y) (e z) := rel3 e _ x y z
private theorem unit_e (x y z : A) : RPUnit x y z ↔ RPUnit (e x) (e y) (e z) := rel3 e _ x y z

include e in
private theorem metric_e (h : IsMetricA A) : IsMetricA B := by
  intro x y hx hy rxy ryx hxy hyx
  obtain ⟨x, rfl⟩ := esurj e x
  obtain ⟨y, rfl⟩ := esurj e y
  obtain ⟨rxy, rfl⟩ := esurj e rxy
  obtain ⟨ryx, rfl⟩ := esurj e ryx
  rw [← point_e] at hx hy
  rw [← dist_e] at hxy hyx
  obtain ⟨h1, h2, h3, h4⟩ := h x y hx hy rxy ryx hxy hyx
  refine ⟨by rwa [ratVal_e], by rw [ratVal_e, h2, e.injective.eq_iff], by
    rw [ratVal_e, ratVal_e, h3], fun z hz rxz ryz hxz hyz => ?_⟩
  obtain ⟨z, rfl⟩ := esurj e z
  obtain ⟨rxz, rfl⟩ := esurj e rxz
  obtain ⟨ryz, rfl⟩ := esurj e ryz
  rw [← point_e] at hz
  rw [← dist_e] at hxz hyz
  rw [ratVal_e, ratVal_e, ratVal_e]
  exact h4 z hz rxz ryz hxz hyz

include e in
private theorem thresholdPos_e (h : ThresholdPos A) : ThresholdPos B := by
  intro t ht
  obtain ⟨t, rfl⟩ := esurj e t
  rw [ratVal_e]
  exact h t ((thr_e e t).mpr ht)

private theorem within_e (c v : A) : WithinThreshold c v ↔ WithinThreshold (e c) (e v) := by
  unfold WithinThreshold
  constructor
  · intro h x r t hx hr ht
    obtain ⟨x, rfl⟩ := esurj e x
    obtain ⟨r, rfl⟩ := esurj e r
    obtain ⟨t, rfl⟩ := esurj e t
    rw [ratVal_e, ratVal_e]
    exact h x r t ((val_e e _ _).mpr hx) ((dist_e e _ _ _).mpr hr) ((thr_e e _).mpr ht)
  · intro h x r t hx hr ht
    have := h (e x) (e r) (e t) ((val_e e _ _).mp hx) ((dist_e e _ _ _).mp hr) ((thr_e e _).mp ht)
    rwa [ratVal_e, ratVal_e] at this

private theorem satisfies_e (FA : A → A → Prop) (FB : B → B → Prop)
    (hF : ∀ c v, FA c v ↔ FB (e c) (e v)) (h : SatisfiesA A FA) : SatisfiesA B FB := by
  intro v hv
  obtain ⟨v, rfl⟩ := esurj e v
  obtain ⟨P, hP, hcount⟩ := h v ((point_e e v).mpr hv)
  refine ⟨e P, (prof_e e _ _).mp hP, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := esurj e a
  have h1 : {c | RPCell c ∧ RPLabel c a ∧ FA c v}.ncard =
      {c | RPCell c ∧ RPLabel c (e a) ∧ FB c (e v)}.ncard :=
    ncard_setOf_equiv e.toEquiv fun c => by
      change _ ↔ RPCell (e c) ∧ RPLabel (e c) (e a) ∧ FB (e c) (e v)
      rw [← cell_e, ← label_e, ← hF]
  have h2 : {u | RPUnit P a u}.ncard = {u | RPUnit (e P) (e a) u}.ncard :=
    ncard_setOf_equiv e.toEquiv fun u => by
      change _ ↔ RPUnit (e P) (e a) (e u)
      rw [← unit_e]
  rw [← h1, ← h2]
  exact hcount a ((attr_e e a).mpr ha)

include e in
private theorem repairExists_e (h : RepairExists A) : RepairExists B := by
  obtain ⟨f, hf, hsat⟩ := h
  refine ⟨fun b => e (f (e.symm b)), fun c hc => ?_, satisfies_e e _ _ (fun c v => ?_) hsat⟩
  · obtain ⟨c, rfl⟩ := esurj e c
    obtain ⟨h1, h2⟩ := hf c ((cell_e e c).mpr hc)
    simp only
    rw [show e.symm (e c) = c by simp]
    refine ⟨(point_e e _).mp h1, (within_e e _ _).mp h2⟩
  · simp only
    rw [show e.symm (e c) = c from e.symm_apply_apply c]
    exact e.injective.eq_iff.symm

include e in
private theorem holds_e (h : Holds A) : Holds B := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨metric_e e h1, thresholdPos_e e h2, fun h3' => h3 ?_, repairExists_e e h4⟩
  refine satisfies_e e.symm _ _ (fun c v => ?_) h3'
  rw [val_e e.symm]

end Iso

/-- The problem on structures: `Spec.Holds`, which is isomorphism-invariant. -/
def problem : DecisionProblem Spec.L where
  Holds A _ := Holds A
  iso_invariant e := ⟨holds_e e, holds_e e.symm⟩

/-! ### Structures indexed by a concrete instance

An `Indexing` of a structure `A` by a concrete instance `J` lists the points,
the attributes and the cells of `A` by the indices of `J`, and states that
every relation of `A` says what `J` says. On such a structure, `Spec.Holds`
is `Problem.IsYes` (`Spec.Indexing.holds_iff`); the encoding and the decoding
are both instances of it. -/

private theorem count_eq_sum {α : Type} [DecidableEq α] (E : List α) (a : α) :
    E.count a = ∑ k : Fin E.length, if E.get k = a then 1 else 0 := by
  have h1 : E.count a = (E.map (fun y => if y = a then 1 else 0)).sum := by
    induction E with
    | nil => simp
    | cons x E ih => simp [List.count_cons, ih, add_comm]
  have h2 : E.map (fun y => if y = a then 1 else 0) =
      List.ofFn (fun k => if E.get k = a then 1 else 0) := by
    conv_lhs => rw [← List.ofFn_get E]
    rw [List.map_ofFn]; rfl
  rw [h1, h2, List.sum_ofFn]

private theorem range_map_eq_ofFn (q : ℕ) (g : ℕ → ℕ) :
    (List.range q).map g = List.ofFn (fun j : Fin q => g j) := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl

/-- An indexing of the structure `A` by the instance `J`: the points, the
attributes and the cells of `A` are listed by the indices of `J`, and the
relations of `A` agree with the data of `J`. -/
structure Indexing (A : Type) [Spec.L.Structure A] (J : Problem.Instance) where
  /-- The point of index `v`. -/
  pt : Fin J.numPoints → A
  /-- The attribute of index `a`. -/
  att : Fin J.numAttrs → A
  /-- The cell at position `k`. -/
  cl : Fin J.cells.length → A
  /-- The instance is well-formed. -/
  wf : Problem.WellFormed J
  /-- Distinct indices are distinct points. -/
  pt_inj : Function.Injective pt
  /-- Distinct indices are distinct attributes. -/
  att_inj : Function.Injective att
  /-- Distinct positions are distinct cells. -/
  cl_inj : Function.Injective cl
  /-- The points are the listed ones. -/
  point_iff : ∀ x : A, RPPoint x ↔ ∃ v, pt v = x
  /-- The attributes are the listed ones. -/
  attr_iff : ∀ x : A, RPAttr x ↔ ∃ a, att a = x
  /-- The cells are the listed ones. -/
  cell_iff : ∀ x : A, RPCell x ↔ ∃ k, cl k = x
  /-- The labels of the cells are those of `J`. -/
  label_iff : ∀ k a, RPLabel (cl k) (att a) ↔ (J.cells.get k).1 = a.val
  /-- The values of the cells are points. -/
  val_point : ∀ k (x : A), RPVal (cl k) x → RPPoint x
  /-- The values of the cells are those of `J`. -/
  val_iff : ∀ k v, RPVal (cl k) (pt v) ↔ (J.cells.get k).2 = v.val
  /-- Every pair of points has an element carrying its distance. -/
  dist_ex : ∀ x y, ∃ r : A, RPDist (pt x) (pt y) r
  /-- The distances are those of `J`. -/
  dist_val : ∀ x y (r : A), RPDist (pt x) (pt y) r → ratVal r = Problem.δ J x y
  /-- Some element carries the threshold. -/
  thr_ex : ∃ t : A, RPThr t
  /-- The threshold is that of `J`. -/
  thr_val : ∀ t : A, RPThr t → ratVal t = J.threshold
  /-- The allowed profiles at each point are those of `Γ(v)` in `J`. -/
  prof_iff : ∀ v (g : Fin J.numAttrs → ℕ),
    (∃ P : A, RPProf (pt v) P ∧ ∀ a, {u : A | RPUnit P (att a) u}.ncard = g a) ↔
      List.ofFn g ∈ Problem.Γ J v

namespace Indexing

variable {A : Type} [Spec.L.Structure A] {J : Problem.Instance} (ix : Indexing A J)
include ix

private theorem val_lt (k : Fin J.cells.length) : (J.cells.get k).2 < J.numPoints :=
  (ix.wf.2.2.2.2 _ (List.get_mem _ _)).2

private theorem metric_iff : IsMetricA A ↔ Problem.IsMetric J := by
  constructor
  · intro h x hx y hy
    obtain ⟨rxy, hxy⟩ := ix.dist_ex ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨ryx, hyx⟩ := ix.dist_ex ⟨y, hy⟩ ⟨x, hx⟩
    obtain ⟨h1, h2, h3, h4⟩ := h _ _ ((ix.point_iff _).mpr ⟨_, rfl⟩)
      ((ix.point_iff _).mpr ⟨_, rfl⟩) rxy ryx hxy hyx
    rw [ix.dist_val _ _ _ hxy, ix.dist_val _ _ _ hyx] at *
    refine ⟨h1, ?_, h3, fun z hz => ?_⟩
    · rw [h2, ix.pt_inj.eq_iff, Fin.mk.injEq]
    · obtain ⟨rxz, hxz⟩ := ix.dist_ex ⟨x, hx⟩ ⟨z, hz⟩
      obtain ⟨ryz, hyz⟩ := ix.dist_ex ⟨y, hy⟩ ⟨z, hz⟩
      have := h4 _ ((ix.point_iff _).mpr ⟨⟨z, hz⟩, rfl⟩) rxz ryz hxz hyz
      rwa [ix.dist_val _ _ _ hxz, ix.dist_val _ _ _ hyz] at this
  · intro h x y hx hy rxy ryx hxy hyx
    obtain ⟨a, rfl⟩ := (ix.point_iff x).mp hx
    obtain ⟨b, rfl⟩ := (ix.point_iff y).mp hy
    obtain ⟨h1, h2, h3, h4⟩ := h a a.2 b b.2
    rw [ix.dist_val _ _ _ hxy, ix.dist_val _ _ _ hyx]
    refine ⟨h1, ?_, h3, fun z hz rxz ryz hxz hyz => ?_⟩
    · rw [h2, ix.pt_inj.eq_iff, Fin.ext_iff]
    · obtain ⟨c, rfl⟩ := (ix.point_iff z).mp hz
      rw [ix.dist_val _ _ _ hxz, ix.dist_val _ _ _ hyz]
      exact h4 c c.2

private theorem thresholdPos_iff : ThresholdPos A ↔ 0 < J.threshold := by
  obtain ⟨t, ht⟩ := ix.thr_ex
  constructor
  · intro h
    rw [← ix.thr_val t ht]
    exact h t ht
  · intro h t ht
    rwa [ix.thr_val t ht]

private theorem within_iff (k : Fin J.cells.length) (w : Fin J.numPoints) :
    WithinThreshold (ix.cl k) (ix.pt w) ↔ Problem.δ J (J.cells.get k).2 w ≤ J.threshold := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := ix.dist_ex ⟨_, ix.val_lt k⟩ w
    obtain ⟨t, ht⟩ := ix.thr_ex
    have := h _ r t ((ix.val_iff k _).mpr rfl) hr ht
    rwa [ix.dist_val _ _ _ hr, ix.thr_val t ht] at this
  · intro h x r t hx hr ht
    obtain ⟨v, rfl⟩ := (ix.point_iff x).mp (ix.val_point k x hx)
    have hv := (ix.val_iff k v).mp hx
    rw [ix.dist_val _ _ _ hr, ix.thr_val t ht, ← hv]
    exact h

/-- The number of cells labelled `j` that an assignment sends to the point `w`
is a count in the list of the new (label, value) pairs. -/
private theorem count_cells (F : A → A → Prop) (E : List (ℕ × ℕ))
    (hlen : E.length = J.cells.length)
    (hlab : ∀ k : Fin J.cells.length, (E.get (Fin.cast hlen.symm k)).1 = (J.cells.get k).1)
    (hF : ∀ (k : Fin J.cells.length) (w : Fin J.numPoints),
      F (ix.cl k) (ix.pt w) ↔ (E.get (Fin.cast hlen.symm k)).2 = w.val)
    (j : Fin J.numAttrs) (w : Fin J.numPoints) :
    {c | RPCell c ∧ RPLabel c (ix.att j) ∧ F c (ix.pt w)}.ncard = E.count (j.val, w.val) := by
  classical
  have hset : {c | RPCell c ∧ RPLabel c (ix.att j) ∧ F c (ix.pt w)} =
      ix.cl '' ↑(Finset.univ.filter fun k : Fin J.cells.length =>
        E.get (Fin.cast hlen.symm k) = (j.val, w.val)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc, hl, hf⟩
      obtain ⟨k, rfl⟩ := (ix.cell_iff c).mp hc
      refine ⟨k, ?_, rfl⟩
      rw [ix.label_iff, ← hlab] at hl
      rw [hF] at hf
      exact Prod.ext hl hf
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(ix.cell_iff _).mpr ⟨k, rfl⟩, ?_, ?_⟩
      · rw [ix.label_iff, ← hlab, hk]
      · rw [hF, hk]
  rw [hset, Set.ncard_image_of_injective _ ix.cl_inj, Set.ncard_coe_finset, Finset.card_filter,
    count_eq_sum]
  exact (Fintype.sum_equiv (finCongr hlen.symm) _ _ fun k => rfl)

private theorem satisfies_iff (F : A → A → Prop) (E : List (ℕ × ℕ))
    (hlen : E.length = J.cells.length)
    (hlab : ∀ k : Fin J.cells.length, (E.get (Fin.cast hlen.symm k)).1 = (J.cells.get k).1)
    (hF : ∀ (k : Fin J.cells.length) (w : Fin J.numPoints),
      F (ix.cl k) (ix.pt w) ↔ (E.get (Fin.cast hlen.symm k)).2 = w.val) :
    SatisfiesA A F ↔ Problem.Satisfies J E := by
  unfold SatisfiesA Problem.Satisfies Problem.profile
  constructor
  · intro h w hw
    obtain ⟨P, hP, hcount⟩ := h (ix.pt ⟨w, hw⟩) ((ix.point_iff _).mpr ⟨_, rfl⟩)
    rw [range_map_eq_ofFn]
    refine (ix.prof_iff ⟨w, hw⟩ (fun j => E.count (j.val, w))).mp ⟨P, hP, fun j => ?_⟩
    rw [← hcount _ ((ix.attr_iff _).mpr ⟨j, rfl⟩), ix.count_cells F E hlen hlab hF]
  · intro h v hv
    obtain ⟨w, rfl⟩ := (ix.point_iff v).mp hv
    have := h w w.2
    rw [range_map_eq_ofFn] at this
    obtain ⟨P, hP, hcount⟩ := (ix.prof_iff w (fun j => E.count (j.val, w.val))).mpr this
    refine ⟨P, hP, fun a ha => ?_⟩
    obtain ⟨j, rfl⟩ := (ix.attr_iff a).mp ha
    rw [hcount, ix.count_cells F E hlen hlab hF]

private theorem repair_iff : RepairExists A ↔ ∃ E, Problem.IsBoundedRepair J E := by
  classical
  constructor
  · rintro ⟨f, hf, hsat⟩
    have hpt : ∀ k, ∃ w, ix.pt w = f (ix.cl k) := fun k =>
      (ix.point_iff _).mp (hf _ ((ix.cell_iff _).mpr ⟨k, rfl⟩)).1
    let E : List (ℕ × ℕ) :=
      List.ofFn fun k : Fin J.cells.length => ((J.cells.get k).1, (Classical.choose (hpt k)).val)
    have hlen : E.length = J.cells.length := List.length_ofFn
    have hget : ∀ k : Fin J.cells.length, E.get (Fin.cast hlen.symm k) =
        ((J.cells.get k).1, (Classical.choose (hpt k)).val) := fun k => by
      simp [E]
    refine ⟨E, ?_, ?_⟩
    · rw [List.forall₂_iff_get]
      refine ⟨hlen.symm, fun i h₁ h₂ => ?_⟩
      have hk := hget ⟨i, h₁⟩
      simp only [Fin.cast_mk] at hk
      rw [hk]
      refine ⟨rfl, (Classical.choose (hpt ⟨i, h₁⟩)).2, ?_⟩
      have := (hf _ ((ix.cell_iff _).mpr ⟨⟨i, h₁⟩, rfl⟩)).2
      rw [← Classical.choose_spec (hpt ⟨i, h₁⟩), ix.within_iff] at this
      exact this
    · refine (ix.satisfies_iff _ E hlen (fun k => by rw [hget]) (fun k w => ?_)).mp hsat
      set c := Classical.choose (hpt k) with hc_def
      have hc : ix.pt c = f (ix.cl k) := Classical.choose_spec (hpt k)
      rw [hget]
      change f (ix.cl k) = ix.pt w ↔ c.val = w.val
      rw [← hc, ix.pt_inj.eq_iff, Fin.ext_iff]
  · rintro ⟨E, hrel, hsat⟩
    have hlen : E.length = J.cells.length := hrel.length_eq.symm
    have hrel' := (List.forall₂_iff_get.mp hrel).2
    have hE : ∀ k : Fin J.cells.length, (E.get (Fin.cast hlen.symm k)).2 < J.numPoints :=
      fun k => (hrel' k.1 k.2 (by rw [hlen]; exact k.2)).2.1
    let g : Fin J.cells.length → A := fun k => ix.pt ⟨_, hE k⟩
    let f : A → A := fun c => if h : ∃ k, ix.cl k = c then g (Classical.choose h) else c
    have hf : ∀ k, f (ix.cl k) = g k := fun k => by
      have h : ∃ k', ix.cl k' = ix.cl k := ⟨k, rfl⟩
      simp only [f, h, ↓reduceDIte]
      rw [ix.cl_inj (Classical.choose_spec h)]
    refine ⟨f, fun c hc => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := (ix.cell_iff c).mp hc
      rw [hf]
      refine ⟨(ix.point_iff _).mpr ⟨_, rfl⟩, ?_⟩
      rw [ix.within_iff]
      have := (hrel' k.1 k.2 (by rw [hlen]; exact k.2)).2.2
      exact this
    · refine (ix.satisfies_iff _ E hlen (fun k => ?_) (fun k w => ?_)).mpr hsat
      · exact (hrel' k.1 k.2 (by rw [hlen]; exact k.2)).1
      · rw [hf, ix.pt_inj.eq_iff, Fin.ext_iff]

/-- **The transfer lemma**: on a structure indexed by a concrete instance, the
problem on structures is the concrete problem. -/
theorem holds_iff : Holds A ↔ Problem.IsYes J := by
  unfold Holds Problem.IsYes
  rw [ix.metric_iff, ix.thresholdPos_iff, ix.repair_iff,
    ix.satisfies_iff _ J.cells rfl (fun _ => rfl) (fun k w => ix.val_iff k w)]
  exact ⟨fun h => ⟨ix.wf, h⟩, fun h => h.2⟩

end Indexing

/-! ### Well-formedness -/

/-- The well-formedness condition of the structures that represent
instances: every cell has exactly one label, an attribute, and exactly one
value, a point; every ordered pair of points has exactly one element carrying
its distance; exactly one element carries the threshold; and the order of the
bit positions is a linear order. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∀ c, rpCell(c) → ∃ a, rpAttr(a) ∧ rpLabel(c, a) ∧ ∀ b, rpLabel(c, b) → b ≐ a) ∧
    (∀ c, rpCell(c) → ∃ v, rpPoint(v) ∧ rpVal(c, v) ∧ ∀ w, rpVal(c, w) → w ≐ v) ∧
    (∀ x y, rpPoint(x) ∧ rpPoint(y) → ∃ r, rpDist(x, y, r) ∧ ∀ s, rpDist(x, y, s) → s ≐ r) ∧
    (∃ t, rpThr(t) ∧ ∀ s, rpThr(s) → s ≐ t) ∧
    (∀ p q r, rpPosn(p) ∧ rpPosn(q) ∧ rpPosn(r) →
      rpLe(p, p) ∧ (rpLe(p, q) ∧ rpLe(q, r) → rpLe(p, r)) ∧
        (rpLe(p, q) ∧ rpLe(q, p) → p ≐ q) ∧ (rpLe(p, q) ∨ rpLe(q, p)))

/-- The structures satisfying the well-formedness condition `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-- The meaning of `wfSentence`, as a Lean proposition. -/
def WF (A : Type) [Spec.L.Structure A] : Prop :=
  (∀ c : A, RPCell c → ∃ a, RPAttr a ∧ RPLabel c a ∧ ∀ b, RPLabel c b → b = a) ∧
    (∀ c : A, RPCell c → ∃ v, RPPoint v ∧ RPVal c v ∧ ∀ w, RPVal c w → w = v) ∧
    (∀ x y : A, RPPoint x ∧ RPPoint y → ∃ r, RPDist x y r ∧ ∀ s, RPDist x y s → s = r) ∧
    (∃ t : A, RPThr t ∧ ∀ s, RPThr s → s = t) ∧
    (∀ p q r : A, RPPosn p ∧ RPPosn q ∧ RPPosn r →
      RPLe p p ∧ (RPLe p q ∧ RPLe q r → RPLe p r) ∧
        (RPLe p q ∧ RPLe q p → p = q) ∧ (RPLe p q ∨ RPLe q p))

private theorem forall_fin1 {A : Type} (P : (Fin 1 → A) → Prop) : (∀ f, P f) ↔ ∀ a, P ![a] :=
  ⟨fun h a => h _, fun h f => by
    have := h (f 0); convert this using 2; ext i; fin_cases i; rfl⟩

private theorem exists_fin1 {A : Type} (P : (Fin 1 → A) → Prop) : (∃ f, P f) ↔ ∃ a, P ![a] :=
  ⟨fun ⟨f, h⟩ => ⟨f 0, by convert h using 2; ext i; fin_cases i; rfl⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

private theorem forall_fin2 {A : Type} (P : (Fin 2 → A) → Prop) :
    (∀ f, P f) ↔ ∀ a b, P ![a, b] :=
  ⟨fun h a b => h _, fun h f => by
    have := h (f 0) (f 1); convert this using 2; ext i; fin_cases i <;> rfl⟩

private theorem forall_fin3 {A : Type} (P : (Fin 3 → A) → Prop) :
    (∀ f, P f) ↔ ∀ a b c, P ![a, b, c] :=
  ⟨fun h a b c => h _, fun h f => by
    have := h (f 0) (f 1) (f 2); convert this using 2; ext i; fin_cases i <;> rfl⟩

theorem realize_wfSentence (A : Type) [Spec.L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁,
    Formula.realize_rel₂, realize_rel₃, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl, forall_fin1, exists_fin1, forall_fin2, forall_fin3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  rfl

/-! ### The encoded structure of an instance -/

/-- The entry at the attribute `a` of the profile at position `k` of `Γ(v)`
(`0` when there is none). -/
def rawEntry (J : Problem.Instance) (v k a : ℕ) : ℕ := ((Problem.Γ J v).getD k []).getD a 0

/-- The entry `rawEntry J v k a`, capped at the number of cells plus one (the
cap of `Spec.capConstraint`, which leaves the entries of a normalized
instance unchanged). -/
def entry (J : Problem.Instance) (v k a : ℕ) : ℕ := min (rawEntry J v k a) (J.cells.length + 1)

/-- The elements of the structure encoding the instance `J`, with `S` bit
positions: one per attribute, point and cell; one per profile of each `Γ(v)`;
one per unit of each entry of each profile; one per ordered pair of points
(carrying their distance); one carrying the threshold; and the bit positions. -/
inductive Elem (J : Problem.Instance) (S : ℕ) : Type
  /-- The attribute of index `a`. -/
  | attr (a : Fin J.numAttrs)
  /-- The point `v`. -/
  | point (v : Fin J.numPoints)
  /-- The cell at position `k` of the database. -/
  | cell (k : Fin J.cells.length)
  /-- The profile at position `k` of `Γ(v)`. -/
  | prof (v : Fin J.numPoints) (k : Fin (Problem.Γ J v).length)
  /-- The unit `t` of the entry at the attribute `a` of that profile. -/
  | unit (v : Fin J.numPoints) (k : Fin (Problem.Γ J v).length) (a : Fin J.numAttrs)
      (t : Fin (entry J v k a))
  /-- The element carrying `δ(x, y)`. -/
  | dist (x y : Fin J.numPoints)
  /-- The element carrying `τ`. -/
  | thr
  /-- The bit position `p` (place value `2 ^ p`). -/
  | posn (p : Fin S)
  deriving DecidableEq

namespace Elem

variable {J : Problem.Instance} {S : ℕ}

/-- The sum type that `Elem J S` is in bijection with, the number of
attributes and the number of points of `J` being given as the numbers `q`
and `n`. -/
abbrev SumQ (J : Problem.Instance) (S q n : ℕ) : Type :=
  Fin q ⊕ Fin n ⊕ Fin J.cells.length ⊕
    (Σ v : Fin n, Fin (Problem.Γ J v).length) ⊕
    (Σ v : Fin n, Σ k : Fin (Problem.Γ J v).length, Σ a : Fin q, Fin (entry J v k a)) ⊕
    (Fin n × Fin n) ⊕ Unit ⊕ Fin S

/-- The bijection between the elements and the sum type `SumQ J S q n`, for
`q` the number of attributes and `n` the number of points of `J`. -/
def equivSumQ (J : Problem.Instance) (S q n : ℕ) (hq : J.numAttrs = q) (hn : J.numPoints = n) :
    Elem J S ≃ SumQ J S q n where
  toFun
    | attr a => .inl (Fin.cast hq a)
    | point v => .inr (.inl (Fin.cast hn v))
    | cell k => .inr (.inr (.inl k))
    | prof v k => .inr (.inr (.inr (.inl ⟨Fin.cast hn v, k⟩)))
    | unit v k a t => .inr (.inr (.inr (.inr (.inl ⟨Fin.cast hn v, k, Fin.cast hq a, t⟩))))
    | dist x y => .inr (.inr (.inr (.inr (.inr (.inl (Fin.cast hn x, Fin.cast hn y))))))
    | thr => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | posn p => .inr (.inr (.inr (.inr (.inr (.inr (.inr p))))))
  invFun
    | .inl a => attr (Fin.cast hq.symm a)
    | .inr (.inl v) => point (Fin.cast hn.symm v)
    | .inr (.inr (.inl k)) => cell k
    | .inr (.inr (.inr (.inl ⟨v, k⟩))) => prof (Fin.cast hn.symm v) k
    | .inr (.inr (.inr (.inr (.inl ⟨v, k, a, t⟩)))) =>
      unit (Fin.cast hn.symm v) k (Fin.cast hq.symm a) t
    | .inr (.inr (.inr (.inr (.inr (.inl (x, y)))))) =>
      dist (Fin.cast hn.symm x) (Fin.cast hn.symm y)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => thr
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => posn p
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | v | k | ⟨v, k⟩ | ⟨v, k, a, t⟩ | ⟨x, y⟩ | ⟨⟩ | p <;> rfl

/-- The elements, enumerated through `SumQ J S q n`, for `q` the number of
attributes and `n` the number of points of `J`. -/
@[instance_reducible]
def fintypeOf (J : Problem.Instance) (S q n : ℕ) (hq : J.numAttrs = q) (hn : J.numPoints = n) :
    Fintype (Elem J S) :=
  Fintype.ofEquiv _ (equivSumQ J S q n hq hn).symm

instance (J : Problem.Instance) (S : ℕ) : Fintype (Elem J S) :=
  fintypeOf J S J.numAttrs J.numPoints rfl rfl

/-- The rational number carried by an element, if any. -/
def rat? : Elem J S → Option ℚ
  | dist x y => some (Problem.δ J x y)
  | thr => some J.threshold
  | _ => none

/-- The rational number carried by `r` is negative. -/
def negB (r : Elem J S) : Bool :=
  match rat? r with
  | some q => decide (q < 0)
  | none => false

/-- The numerator of the rational number carried by `r`, in absolute value,
has bit 1 at the position `p`. -/
def numB (r p : Elem J S) : Bool :=
  match rat? r, p with
  | some q, posn p => q.num.natAbs.testBit p.val
  | _, _ => false

/-- The denominator of the rational number carried by `r` has bit 1 at the
position `p`. -/
def denB (r p : Elem J S) : Bool :=
  match rat? r, p with
  | some q, posn p => q.den.testBit p.val
  | _, _ => false

/-- The relations of the encoded structure, as computations. -/
def rel (J : Problem.Instance) (S : ℕ) : ∀ {n}, Spec.L.Relations n → (Fin n → Elem J S) → Bool
  | _, .attr => fun x => match x 0 with
    | attr _ => true
    | _ => false
  | _, .point => fun x => match x 0 with
    | point _ => true
    | _ => false
  | _, .cell => fun x => match x 0 with
    | cell _ => true
    | _ => false
  | _, .label => fun x => match x 0, x 1 with
    | cell k, attr a => (J.cells.get k).1 == a.val
    | _, _ => false
  | _, .val => fun x => match x 0, x 1 with
    | cell k, point v => (J.cells.get k).2 == v.val
    | _, _ => false
  | _, .prof => fun x => match x 0, x 1 with
    | point v, prof v' _ => v == v'
    | _, _ => false
  | _, .unit => fun x => match x 0, x 1, x 2 with
    | prof v k, attr a, unit v' k' a' _ => v == v' && k.val == k'.val && a == a'
    | _, _, _ => false
  | _, .dist => fun x => match x 0, x 1, x 2 with
    | point x, point y, dist x' y' => x == x' && y == y'
    | _, _, _ => false
  | _, .thr => fun x => match x 0 with
    | thr => true
    | _ => false
  | _, .neg => fun x => negB (x 0)
  | _, .num => fun x => numB (x 0) (x 1)
  | _, .den => fun x => denB (x 0) (x 1)
  | _, .posn => fun x => match x 0 with
    | posn _ => true
    | _ => false
  | _, .le => fun x => match x 0, x 1 with
    | posn p, posn p' => decide (p ≤ p')
    | _, _ => false

/-- The structure on the elements: the relations `Spec.Elem.rel`. -/
instance str (J : Problem.Instance) (S : ℕ) : Spec.L.Structure (Elem J S) where
  funMap f := isEmptyElim f
  RelMap R x := rel J S R x = true

end Elem

/-! ### The encoded structure, read back -/

/-- The rational `r` fits in `S` bits: the absolute value of its numerator and
its denominator are below `2 ^ S`. -/
def Fits (r : ℚ) (S : ℕ) : Prop := r.num.natAbs < 2 ^ S ∧ r.den < 2 ^ S

private theorem rat_rebuild (r : ℚ) :
    (if r < 0 then -1 else 1) * ((r.num.natAbs : ℚ) / (r.den : ℚ)) = r := by
  have hd : (0:ℚ) < r.den := by exact_mod_cast r.den_pos
  have key : ((r.num.natAbs : ℚ)) / r.den = |r| := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos hd, ← abs_div, Rat.num_div_den]
  rw [key]
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

namespace Elem

variable {J : Problem.Instance} {S : ℕ}

@[simp] private theorem relMap_iff' {n} (R : Spec.L.Relations n) (x : Fin n → Elem J S) :
    RelMap R x ↔ rel J S R x = true := Iff.rfl

private theorem attr_iff (x : Elem J S) : RPAttr x ↔ ∃ a, attr a = x := by
  cases x <;> simp [RPAttr, rel]

private theorem point_iff (x : Elem J S) : RPPoint x ↔ ∃ v, point v = x := by
  cases x <;> simp [RPPoint, rel]

private theorem cell_iff (x : Elem J S) : RPCell x ↔ ∃ k, cell k = x := by
  cases x <;> simp [RPCell, rel]

private theorem posn_iff (x : Elem J S) : RPPosn x ↔ ∃ p, x = posn p := by
  cases x <;> simp [RPPosn, rel]

private theorem thr_iff (x : Elem J S) : RPThr x ↔ x = thr := by
  cases x <;> simp [RPThr, rel]

private theorem le_posn (p p' : Fin S) : RPLe (A := Elem J S) (posn p) (posn p') ↔ p ≤ p' := by
  simp [RPLe, rel]

private theorem label_cell (k) (x : Elem J S) :
    RPLabel (cell k) x ↔ ∃ a : Fin J.numAttrs, attr a = x ∧ (J.cells.get k).1 = a.val := by
  cases x <;> simp [RPLabel, rel]

private theorem val_cell (k) (x : Elem J S) :
    RPVal (cell k) x ↔ ∃ v : Fin J.numPoints, point v = x ∧ (J.cells.get k).2 = v.val := by
  cases x <;> simp [RPVal, rel]

private theorem dist_iff (x y) (r : Elem J S) : RPDist (point x) (point y) r ↔ dist x y = r := by
  cases r <;> simp [RPDist, rel]

private theorem prof_iff (v) (P : Elem J S) : RPProf (point v) P ↔ ∃ k, P = prof v k := by
  constructor
  · intro h
    cases P with
    | prof v' k =>
      simp [RPProf, rel] at h
      subst h
      exact ⟨k, rfl⟩
    | _ => simp [RPProf, rel] at h
  · rintro ⟨k, rfl⟩
    simp [RPProf, rel]

private theorem unit_iff (v k a) (u : Elem J S) :
    RPUnit (prof v k) (attr a) u ↔ ∃ t, unit v k a t = u := by
  constructor
  · intro h
    cases u with
    | unit v' k' a' t =>
      simp [RPUnit, rel] at h
      obtain ⟨⟨rfl, hk⟩, rfl⟩ := h
      obtain rfl : k = k' := Fin.ext hk
      exact ⟨t, rfl⟩
    | _ => simp [RPUnit, rel] at h
  · rintro ⟨t, rfl⟩
    simp [RPUnit, rel]

private theorem ncard_units (v k a) :
    {u : Elem J S | RPUnit (prof v k) (attr a) u}.ncard = entry J v k a := by
  have : {u : Elem J S | RPUnit (prof v k) (attr a) u} = unit v k a '' Set.univ := by
    ext u
    simp [unit_iff]
  rw [this, Set.ncard_image_of_injective _ (fun t t' h => by cases h; rfl), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem binEnum : BinEnum (RPLe (A := Elem J S)) RPPosn posn where
  injective _ _ h := by cases h; rfl
  posn_iff := posn_iff
  le_iff := le_posn

private theorem ratVal_of (r : Elem J S) (q : ℚ) (hr : rat? r = some q) (hq : Fits q S) :
    ratVal r = q := by
  have hneg : RPNeg r ↔ q < 0 := by
    change negB r = true ↔ _
    simp [negB, hr]
  have hnum : binNum RPLe RPPosn (RPNum r) = q.num.natAbs :=
    binEnum.binNum_eq_of_testBit _ hq.1 _ fun p => by
      change numB r (posn p) = true ↔ _
      simp [numB, hr]
  have hden : binNum RPLe RPPosn (RPDen r) = q.den :=
    binEnum.binNum_eq_of_testBit _ hq.2 _ fun p => by
      change denB r (posn p) = true ↔ _
      simp [denB, hr]
  unfold ratVal
  rw [hnum, hden]
  conv_rhs => rw [← rat_rebuild q]
  by_cases h : q < 0
  · simp [h, hneg.mpr h]
  · simp [h, mt hneg.mp h]

end Elem

/-- The bits available suffice for the rationals of the instance. -/
def FitsAll (J : Problem.Instance) (S : ℕ) : Prop :=
  (∀ x y : Fin J.numPoints, Fits (Problem.δ J x y) S) ∧ Fits J.threshold S

private theorem gamma_mem (J : Problem.Instance) (hwf : Problem.WellFormed J)
    (v : Fin J.numPoints) : Problem.Γ J v ∈ J.constraint := by
  unfold Problem.Γ
  rw [List.getD_eq_getElem _ _ (by rw [hwf.2.2.1]; exact v.2)]
  exact List.getElem_mem _

/-- The encoded structure of a well-formed instance is indexed by it. -/
def Elem.indexing (J : Problem.Instance) (S : ℕ) (hwf : Problem.WellFormed J)
    (hfit : FitsAll J S) (hcap : ∀ v k a, rawEntry J v k a ≤ J.cells.length + 1) : Indexing (Elem J S) J where
  pt := Elem.point
  att := Elem.attr
  cl := Elem.cell
  wf := hwf
  pt_inj _ _ h := by cases h; rfl
  att_inj _ _ h := by cases h; rfl
  cl_inj _ _ h := by cases h; rfl
  point_iff := Elem.point_iff
  attr_iff := Elem.attr_iff
  cell_iff := Elem.cell_iff
  label_iff k a := by
    rw [Elem.label_cell]
    exact ⟨fun ⟨a', h, h'⟩ => by cases h; exact h', fun h => ⟨a, rfl, h⟩⟩
  val_point k x h := by
    obtain ⟨v, rfl, -⟩ := (Elem.val_cell k x).mp h
    exact (Elem.point_iff _).mpr ⟨v, rfl⟩
  val_iff k v := by
    rw [Elem.val_cell]
    exact ⟨fun ⟨v', h, h'⟩ => by cases h; exact h', fun h => ⟨v, rfl, h⟩⟩
  dist_ex x y := ⟨Elem.dist x y, (Elem.dist_iff x y _).mpr rfl⟩
  dist_val x y r h := by
    rw [← (Elem.dist_iff x y r).mp h]
    exact Elem.ratVal_of _ _ rfl (hfit.1 x y)
  thr_ex := ⟨Elem.thr, (Elem.thr_iff _).mpr rfl⟩
  thr_val t h := by
    rw [(Elem.thr_iff t).mp h]
    exact Elem.ratVal_of _ _ rfl hfit.2
  prof_iff v g := by
    have hlen : ∀ k : Fin (Problem.Γ J v).length, ((Problem.Γ J v).get k).length = J.numAttrs :=
      fun k => hwf.2.2.2.1 _ (gamma_mem J hwf v) _ (List.get_mem _ _)
    have hentry : ∀ (k : Fin (Problem.Γ J v).length) (a : Fin J.numAttrs), entry J v k a =
        ((Problem.Γ J v).get k).get ⟨a, by rw [hlen]; exact a.2⟩ := fun k a => by
      unfold entry
      rw [min_eq_left (hcap _ _ _)]
      unfold rawEntry
      rw [List.getD_eq_getElem _ _ k.2, List.getD_eq_getElem]
      rfl
    constructor
    · rintro ⟨P, hP, hg⟩
      obtain ⟨k, rfl⟩ := (Elem.prof_iff v P).mp hP
      refine List.mem_iff_get.mpr ⟨k, List.ext_get (by rw [hlen, List.length_ofFn]) ?_⟩
      intro j h₁ h₂
      have := hg ⟨j, by rw [List.length_ofFn] at h₂; exact h₂⟩
      rw [Elem.ncard_units, hentry] at this
      simpa using this
    · intro h
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp h
      refine ⟨Elem.prof v k, (Elem.prof_iff v _).mpr ⟨k, rfl⟩, fun a => ?_⟩
      rw [Elem.ncard_units, hentry, List.get_of_eq hk]
      simp

/-- The encoded structure of a well-formed instance is well-formed. -/
theorem Elem.wf (J : Problem.Instance) (S : ℕ) (hwf : Problem.WellFormed J) :
    WF (Elem J S) := by
  have hcell := fun k : Fin J.cells.length => hwf.2.2.2.2 _ (List.get_mem J.cells k)
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun x y hxy => ?_, ⟨Elem.thr, ?_⟩, fun p q r hpqr => ?_⟩
  · obtain ⟨k, rfl⟩ := (Elem.cell_iff c).mp hc
    refine ⟨Elem.attr ⟨_, (hcell k).1⟩, (Elem.attr_iff _).mpr ⟨_, rfl⟩,
      (Elem.label_cell k _).mpr ⟨_, rfl, rfl⟩, fun b hb => ?_⟩
    obtain ⟨a, rfl, ha⟩ := (Elem.label_cell k b).mp hb
    exact congrArg Elem.attr (Fin.ext ha.symm)
  · obtain ⟨k, rfl⟩ := (Elem.cell_iff c).mp hc
    refine ⟨Elem.point ⟨_, (hcell k).2⟩, (Elem.point_iff _).mpr ⟨_, rfl⟩,
      (Elem.val_cell k _).mpr ⟨_, rfl, rfl⟩, fun b hb => ?_⟩
    obtain ⟨a, rfl, ha⟩ := (Elem.val_cell k b).mp hb
    exact congrArg Elem.point (Fin.ext ha.symm)
  · obtain ⟨x, rfl⟩ := (Elem.point_iff x).mp hxy.1
    obtain ⟨y, rfl⟩ := (Elem.point_iff y).mp hxy.2
    exact ⟨Elem.dist x y, (Elem.dist_iff x y _).mpr rfl, fun s hs => ((Elem.dist_iff x y s).mp hs).symm⟩
  · exact ⟨(Elem.thr_iff _).mpr rfl, fun s hs => (Elem.thr_iff s).mp hs⟩
  · obtain ⟨p, rfl⟩ := (Elem.posn_iff p).mp hpqr.1
    obtain ⟨q, rfl⟩ := (Elem.posn_iff q).mp hpqr.2.1
    obtain ⟨r, rfl⟩ := (Elem.posn_iff r).mp hpqr.2.2
    simp only [Elem.le_posn]
    refine ⟨le_rfl, fun h => h.1.trans h.2, fun h => ?_, le_total p q⟩
    rw [le_antisymm h.1 h.2]

/-! ### Capping the numbers of an instance

Before writing an instance down, the encoder caps two numbers, neither of
which changes the answer: every entry of a coincidence profile is replaced by
its minimum with `|D| + 1` (a coincidence profile of a database with `|D|`
cells has entries at most `|D|`), and the number of attributes `q` by its
minimum with the size of the instance (every profile of a well-formed
instance has length `q`, and a profile takes more room than its length, so a
larger `q` leaves `Γ` without any profile, and the instance is a
no-instance). A capped instance that is not well-formed is a no-instance; it
is replaced by the empty instance, another no-instance. -/

/-- A profile with its entries capped at `m + 1`. -/
def capProfile (m : ℕ) (p : List ℕ) : List ℕ := p.map (min · (m + 1))

/-- The profile entries capped at the number of cells plus one. -/
def capConstraint (i : Problem.Instance) : Problem.Instance :=
  { i with constraint := i.constraint.map (·.map (capProfile i.cells.length)) }

/-- The number of attributes capped at `B`. -/
def capAttrs (i : Problem.Instance) (B : ℕ) : Problem.Instance :=
  { i with numAttrs := min i.numAttrs B }

/-- Both caps: profile entries at the number of cells plus one, the number of
attributes at the size of the instance. -/
def capped (i : Problem.Instance) : Problem.Instance :=
  capAttrs (capConstraint i) (Problem.size i)

/-- The empty instance: no attribute, no point, no cell, threshold `0`. -/
def emptyInstance : Problem.Instance := ⟨0, 0, [], [], [], 0⟩

instance : DecidablePred Problem.WellFormed := fun I =>
  inferInstanceAs (Decidable (I.dist.length = I.numPoints ∧
    (∀ row ∈ I.dist, row.length = I.numPoints) ∧
    I.constraint.length = I.numPoints ∧
    (∀ Γv ∈ I.constraint, ∀ p ∈ Γv, p.length = I.numAttrs) ∧
    (∀ c ∈ I.cells, c.1 < I.numAttrs ∧ c.2 < I.numPoints)))

/-- The instance that the encoder writes down: the capped instance if it is
well-formed, and the empty instance otherwise. -/
def normalize (i : Problem.Instance) : Problem.Instance :=
  if Problem.WellFormed (capped i) then capped i else emptyInstance

private theorem getD_mem_or {α : Type} (l : List α) (n : ℕ) (d : α) :
    l.getD n d ∈ l ∨ l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[n]? with
  | none => exact Or.inr rfl
  | some a => exact Or.inl (List.mem_of_getElem? h)

private theorem gamma_nil (j : Problem.Instance) (h : ∀ Γv ∈ j.constraint, Γv = []) (v : ℕ) :
    Problem.Γ j v = [] := by
  unfold Problem.Γ
  rcases getD_mem_or j.constraint v [] with hm | hm
  · exact h _ hm
  · exact hm

/-- An instance whose constraint has no profile at all is a no-instance. -/
private theorem not_isYes_of_nil (j : Problem.Instance) (h : ∀ Γv ∈ j.constraint, Γv = []) :
    ¬ Problem.IsYes j := by
  rintro ⟨-, -, -, hns, E, -, hs⟩
  rcases Nat.eq_zero_or_pos j.numPoints with h0 | hpos
  · exact hns fun v hv => absurd hv (by omega)
  · have := hs 0 hpos
    rw [gamma_nil j h] at this
    exact List.not_mem_nil this

/-- An instance whose profiles are all shorter than its number of attributes
is a no-instance. -/
private theorem not_isYes_of_short (j : Problem.Instance)
    (h : ∀ Γv ∈ j.constraint, ∀ p ∈ Γv, p.length < j.numAttrs) : ¬ Problem.IsYes j := by
  intro hy
  refine not_isYes_of_nil j (fun Γv hΓv => ?_) hy
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
  have h1 := hy.1.2.2.2.1 Γv hΓv p hp
  have h2 := h Γv hΓv p hp
  omega

private theorem length_le_sum_map {α : Type} (l : List α) (f : α → ℕ) (hf : ∀ x, 1 ≤ f x) :
    l.length ≤ (l.map f).sum := by
  have := List.length_le_sum_of_one_le (l.map f) (List.forall_mem_map.mpr fun x _ => hf x)
  simpa using this

private theorem le_sum_map {α : Type} {l : List α} {x : α} (f : α → ℕ) (hx : x ∈ l) :
    f x ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem hx)

/-- A profile takes more room than its length. -/
private theorem profile_length_lt (i : Problem.Instance) :
    ∀ Γv ∈ i.constraint, ∀ p ∈ Γv, p.length < Problem.size i := by
  intro Γv hΓv p hp
  have h1 := le_sum_map (fun Γv : List (List ℕ) =>
    1 + (Γv.map fun p => 1 + (p.map fun i => 1 + Problem.natSize i).sum).sum) hΓv
  have h2 := le_sum_map (fun p : List ℕ => 1 + (p.map fun i => 1 + Problem.natSize i).sum) hp
  have h3 := length_le_sum_map p (fun i => 1 + Problem.natSize i) (fun _ => by omega)
  unfold Problem.size
  omega

private theorem capProfile_length (m : ℕ) (p : List ℕ) : (capProfile m p).length = p.length :=
  List.length_map _

private theorem capProfile_eq (m : ℕ) (p : List ℕ) (hp : ∀ x ∈ p, x ≤ m) : capProfile m p = p := by
  unfold capProfile
  conv_rhs => rw [← List.map_id p]
  exact List.map_congr_left fun x hx => by have := hp x hx; simp; omega

private theorem capProfile_inj (m : ℕ) :
    ∀ (p' p : List ℕ), capProfile m p' = p → (∀ x ∈ p, x ≤ m) → p' = p
  | [], p, h, _ => by simp [capProfile] at h; exact h.symm
  | x :: p', [], h, _ => by simp [capProfile] at h
  | x :: p', y :: p, h, hp => by
    simp only [capProfile, List.map_cons, List.cons.injEq] at h
    have hy := hp y (by simp)
    have hx : x = y := by omega
    rw [hx, capProfile_inj m p' p h.2 fun z hz => hp z (by simp [hz])]

private theorem gamma_capConstraint (i : Problem.Instance) (v : ℕ) :
    Problem.Γ (capConstraint i) v = (Problem.Γ i v).map (capProfile i.cells.length) := by
  unfold Problem.Γ capConstraint
  exact List.getD_map _ [] _

private theorem satisfies_capConstraint (i : Problem.Instance) (E : Problem.Database)
    (hE : E.length = i.cells.length) :
    Problem.Satisfies (capConstraint i) E ↔ Problem.Satisfies i E := by
  unfold Problem.Satisfies
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [gamma_capConstraint]
  have hprof : ∀ x ∈ Problem.profile i E v, x ≤ i.cells.length := by
    intro x hx
    simp only [Problem.profile, List.mem_map, List.mem_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    rw [← hE]
    exact List.count_le_length
  change Problem.profile i E v ∈ _ ↔ _
  constructor
  · intro h
    obtain ⟨p', hp', heq⟩ := List.mem_map.mp h
    rwa [capProfile_inj _ p' _ heq hprof] at hp'
  · intro h
    exact List.mem_map.mpr ⟨_, h, capProfile_eq _ _ hprof⟩

private theorem isYes_capConstraint (i : Problem.Instance) :
    Problem.IsYes (capConstraint i) ↔ Problem.IsYes i := by
  have hwf : Problem.WellFormed (capConstraint i) ↔ Problem.WellFormed i := by
    unfold Problem.WellFormed capConstraint
    simp [capProfile_length]
  unfold Problem.IsYes Problem.IsBoundedRepair
  refine and_congr hwf (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (not_congr (satisfies_capConstraint i i.cells rfl)) (exists_congr fun E => ?_))))
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (satisfies_capConstraint i E h1.length_eq.symm).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (satisfies_capConstraint i E h1.length_eq.symm).mpr h2⟩

private theorem capConstraint_short (i : Problem.Instance) :
    ∀ Γv ∈ (capConstraint i).constraint, ∀ p ∈ Γv, p.length < Problem.size i := by
  intro Γv hΓv p hp
  simp only [capConstraint, List.mem_map] at hΓv
  obtain ⟨Γv0, hΓv0, rfl⟩ := hΓv
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
  rw [capProfile_length]
  exact profile_length_lt i Γv0 hΓv0 p0 hp0

private theorem isYes_capped (i : Problem.Instance) : Problem.IsYes (capped i) ↔ Problem.IsYes i := by
  rw [← isYes_capConstraint i]
  by_cases hq : i.numAttrs ≤ Problem.size i
  · have : capped i = capConstraint i := by
      unfold capped capAttrs
      rw [show min (capConstraint i).numAttrs (Problem.size i) = (capConstraint i).numAttrs from
        min_eq_left hq]
    rw [this]
  · refine iff_of_false (not_isYes_of_short _ fun Γv hΓv p hp => ?_)
      (not_isYes_of_short _ fun Γv hΓv p hp => ?_)
    · have := capConstraint_short i Γv hΓv p hp
      change p.length < min i.numAttrs (Problem.size i)
      omega
    · have := capConstraint_short i Γv hΓv p hp
      change p.length < i.numAttrs
      omega

private theorem not_isYes_empty : ¬ Problem.IsYes emptyInstance :=
  not_isYes_of_nil _ fun _ h => absurd h List.not_mem_nil

/-- Normalizing does not change the answer. -/
theorem isYes_normalize (i : Problem.Instance) :
    Problem.IsYes (normalize i) ↔ Problem.IsYes i := by
  unfold normalize
  split_ifs with h
  · exact isYes_capped i
  · exact iff_of_false not_isYes_empty fun hy => h ((isYes_capped i).mpr hy).1

theorem wellFormed_normalize (i : Problem.Instance) : Problem.WellFormed (normalize i) := by
  unfold normalize
  split_ifs with h
  · exact h
  · simp [Problem.WellFormed, emptyInstance]

/-! ### Size bounds of the normalized instance -/

private theorem one_le_size (i : Problem.Instance) : 1 ≤ Problem.size i := by
  have : 1 ≤ Problem.natSize i.numAttrs := le_max_right _ _
  unfold Problem.size
  omega

private theorem fits_of_ratSize (d : ℚ) (S : ℕ) (h : Problem.ratSize d ≤ S) : Fits d S := by
  have key : ∀ n : ℕ, Problem.natSize n ≤ S → n < 2 ^ S := fun n hn =>
    lt_of_lt_of_le (Nat.lt_size_self n)
      (Nat.pow_le_pow_right (by norm_num) ((le_max_left _ _).trans hn))
  unfold Problem.ratSize at h
  exact ⟨key _ (by omega), key _ (by omega)⟩

private theorem fits_zero (S : ℕ) (hS : 1 ≤ S) : Fits 0 S := by
  refine ⟨by simp, ?_⟩
  change 1 < 2 ^ S
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS

private theorem fits_δ (i : Problem.Instance) (x y : ℕ) : Fits (Problem.δ i x y) (Problem.size i) := by
  unfold Problem.δ
  rcases getD_mem_or i.dist x [] with hrow | hrow
  · rcases getD_mem_or (i.dist.getD x []) y 0 with hd | hd
    · refine fits_of_ratSize _ _ ?_
      have h1 := le_sum_map (fun row : List ℚ =>
        1 + (row.map fun d => 1 + Problem.ratSize d).sum) hrow
      have h2 := le_sum_map (fun d : ℚ => 1 + Problem.ratSize d) hd
      unfold Problem.size
      omega
    · rw [hd]; exact fits_zero _ (one_le_size i)
  · rw [hrow]
    exact fits_zero _ (one_le_size i)

theorem fitsAll_normalize (i : Problem.Instance) : FitsAll (normalize i) (Problem.size i) := by
  unfold normalize
  split_ifs with h
  · refine ⟨fun x y => fits_δ i x y, fits_of_ratSize _ _ ?_⟩
    change Problem.ratSize i.threshold ≤ _
    unfold Problem.size
    omega
  · exact ⟨fun x => x.elim0, fits_zero _ (one_le_size i)⟩

/-- The bounds on the parts of the normalized instance that the encoder
writes in unary. -/
private structure Bounded (J : Problem.Instance) (S : ℕ) : Prop where
  /-- The number of attributes. -/
  attrs : J.numAttrs ≤ S
  /-- The number of points. -/
  points : J.numPoints ≤ S
  /-- The number of cells. -/
  cells : J.cells.length ≤ S
  /-- The number of profiles at each point. -/
  gamma : ∀ v, (Problem.Γ J v).length ≤ S
  /-- Each profile entry. -/
  entry : ∀ v k a, entry J v k a ≤ S + 1

private theorem bounded_normalize (i : Problem.Instance) :
    Bounded (normalize i) (Problem.size i) := by
  have hcells : i.cells.length ≤ Problem.size i := by
    have := length_le_sum_map i.cells (fun c => 1 + Problem.natSize c.1 + Problem.natSize c.2)
      (fun _ => by omega)
    unfold Problem.size
    omega
  unfold normalize
  split_ifs with h
  · refine ⟨min_le_right _ _, ?_, hcells, fun v => ?_, fun v k a => ?_⟩
    · rw [← h.1]
      have := length_le_sum_map i.dist (fun row => 1 + (row.map fun d => 1 + Problem.ratSize d).sum)
        (fun _ => by omega)
      change i.dist.length ≤ _
      unfold Problem.size
      omega
    · change (Problem.Γ (capConstraint i) v).length ≤ _
      rw [gamma_capConstraint, List.length_map]
      unfold Problem.Γ
      rcases getD_mem_or i.constraint v [] with hm | hm
      · have h1 := le_sum_map (fun Γv : List (List ℕ) =>
          1 + (Γv.map fun p => 1 + (p.map fun i => 1 + Problem.natSize i).sum).sum) hm
        have h2 := length_le_sum_map (i.constraint.getD v [])
          (fun p => 1 + (p.map fun i => 1 + Problem.natSize i).sum) (fun _ => by omega)
        unfold Problem.size
        omega
      · rw [hm]; exact Nat.zero_le _
    · exact le_trans (min_le_right _ _) (Nat.succ_le_succ hcells)
  · refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun v => ?_, fun v k a => ?_⟩
    · simp [Problem.Γ, emptyInstance]
    · simp [entry, rawEntry, Problem.Γ, emptyInstance]

/-- The profile entries of the normalized instance are at most its number of
cells plus one. -/
theorem rawEntry_normalize (i : Problem.Instance) (v k a : ℕ) :
    rawEntry (normalize i) v k a ≤ (normalize i).cells.length + 1 := by
  unfold normalize
  split_ifs with h
  · change ((Problem.Γ (capConstraint i) v).getD k []).getD a 0 ≤ i.cells.length + 1
    rw [gamma_capConstraint]
    rcases getD_mem_or ((Problem.Γ i v).map (capProfile i.cells.length)) k [] with hp | hp
    · obtain ⟨p, -, hp⟩ := List.mem_map.mp hp
      rw [← hp]
      rcases getD_mem_or (capProfile i.cells.length p) a 0 with hx | hx
      · obtain ⟨x, -, hx⟩ := List.mem_map.mp hx
        rw [← hx]
        exact min_le_right x (i.cells.length + 1)
      · rw [hx]; exact Nat.zero_le _
    · rw [hp]; simp
  · simp [rawEntry, Problem.Γ, emptyInstance]

private theorem card_elem (J : Problem.Instance) (S : ℕ) :
    Fintype.card (Elem J S) = J.numAttrs + (J.numPoints + (J.cells.length +
      ((∑ v : Fin J.numPoints, (Problem.Γ J v).length) +
      ((∑ v : Fin J.numPoints, ∑ k : Fin (Problem.Γ J v).length, ∑ a : Fin J.numAttrs,
        entry J v k a) + (J.numPoints * J.numPoints + (1 + S)))))) := by
  rw [Fintype.card_congr (Elem.equivSumQ J S _ _ rfl rfl)]
  simp [Fintype.card_sum, Fintype.card_sigma]

private theorem card_le_of_bounded (J : Problem.Instance) (S : ℕ) (hb : Bounded J S) :
    Fintype.card (Elem J S) ≤ 8 * (S + 1) ^ 4 := by
  rw [card_elem]
  have h1 : ∑ v : Fin J.numPoints, (Problem.Γ J v).length ≤ S * S := by
    calc _ ≤ Finset.univ.card • S := Finset.sum_le_card_nsmul Finset.univ
          (fun v : Fin J.numPoints => (Problem.Γ J v).length) S fun v _ => hb.gamma v
      _ = J.numPoints * S := by simp
      _ ≤ S * S := Nat.mul_le_mul_right _ hb.points
  have h2 : ∑ v : Fin J.numPoints, ∑ k : Fin (Problem.Γ J v).length, ∑ a : Fin J.numAttrs,
      entry J v k a ≤ S * (S * (S * (S + 1))) := by
    calc _ ≤ Finset.univ.card • (S * (S * (S + 1))) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
          calc _ ≤ Finset.univ.card • (S * (S + 1)) := by
                refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
                calc _ ≤ Finset.univ.card • (S + 1) :=
                      Finset.sum_le_card_nsmul _ _ _ fun a _ => hb.entry _ _ _
                  _ = J.numAttrs * (S + 1) := by simp
                  _ ≤ S * (S + 1) := Nat.mul_le_mul_right _ hb.attrs
            _ = (Problem.Γ J v).length * (S * (S + 1)) := by simp
            _ ≤ S * (S * (S + 1)) := Nat.mul_le_mul_right _ (hb.gamma v)
      _ = J.numPoints * (S * (S * (S + 1))) := by simp
      _ ≤ S * (S * (S * (S + 1))) := Nat.mul_le_mul_right _ hb.points
  have h3 : J.numPoints * J.numPoints ≤ S * S := Nat.mul_le_mul hb.points hb.points
  have hs1 : S ≤ (S + 1) ^ 4 := by
    calc S ≤ S + 1 := Nat.le_succ S
      _ = (S + 1) ^ 1 := (pow_one _).symm
      _ ≤ (S + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos S) (by norm_num)
  have hs2 : S * S ≤ (S + 1) ^ 4 := by
    calc S * S ≤ (S + 1) * (S + 1) := Nat.mul_le_mul (Nat.le_succ S) (Nat.le_succ S)
      _ = (S + 1) ^ 2 := (sq _).symm
      _ ≤ (S + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos S) (by norm_num)
  have hs4 : S * (S * (S * (S + 1))) ≤ (S + 1) ^ 4 := by
    calc S * (S * (S * (S + 1))) ≤ (S + 1) * ((S + 1) * ((S + 1) * (S + 1))) :=
          Nat.mul_le_mul (Nat.le_succ S) (Nat.mul_le_mul (Nat.le_succ S)
            (Nat.mul_le_mul (Nat.le_succ S) le_rfl))
      _ = (S + 1) ^ 4 := by ring
  have hf1 : 1 ≤ (S + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos S)
  have := hb.attrs
  have := hb.points
  have := hb.cells
  omega

/-! ### Size certificates of the encoder -/

namespace Bound

/-- The number of attributes of the normalized instance is at most the size of
the instance. -/
theorem numAttrs (i : Problem.Instance) : (normalize i).numAttrs ≤ Problem.size i :=
  (bounded_normalize i).attrs

/-- The number of points of the normalized instance is at most the size of the
instance. -/
theorem numPoints (i : Problem.Instance) : (normalize i).numPoints ≤ Problem.size i :=
  (bounded_normalize i).points

end Bound

/-! ### The encoding -/

/-- **The encoding** of a concrete instance: the structure `Spec.Elem` of its
normalized instance (`Spec.normalize`), with as many bit positions as the size
of the instance. The attributes, the points, the cells, the profiles and the
profile entries are written in unary (each entry as the number of its units);
the distances and the threshold in binary (sign, numerator and denominator).
-/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ i := Elem (normalize i) (Problem.size i)
  deceq _ := inferInstance
  fintype i := Elem.fintypeOf (normalize i) (Problem.size i) (normalize i).numAttrs
    (normalize i).numPoints rfl rfl
  relBool i := Elem.rel (normalize i) (Problem.size i)
  card_le := ⟨8, 4, fun i => by
    rw [Nat.card_eq_fintype_card]
    exact card_le_of_bounded _ _ (bounded_normalize i)⟩
  le_card := ⟨1, 1, fun i => by
    rw [Nat.card_eq_fintype_card, one_mul, pow_one]
    have := Fintype.card_le_of_injective (fun p : Fin (Problem.size i) =>
      (Elem.posn p : Elem (normalize i) (Problem.size i))) (fun _ _ h => by cases h; rfl)
    simp only [Fintype.card_fin] at this
    omega⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-- **Faithfulness**: a concrete instance is a yes-instance exactly when its
encoding is a well-formed yes-instance of the problem on structures. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro i
  have ix := Elem.indexing (normalize i) (Problem.size i) (wellFormed_normalize i)
    (fitsAll_normalize i) (rawEntry_normalize i)
  have hwf : WF (Elem (normalize i) (Problem.size i)) := Elem.wf _ _ (wellFormed_normalize i)
  rw [DecisionProblem.min_holds]
  change _ ↔ (Elem (normalize i) (Problem.size i) ⊨ wfSentence) ∧
    Holds (Elem (normalize i) (Problem.size i))
  rw [realize_wfSentence, ix.holds_iff, isYes_normalize]
  exact ⟨fun h => ⟨hwf, h⟩, fun h => h.2⟩

/-! ### The decoding -/

namespace Decode

variable (S : FinPresentation Spec.L)

/-! The relations of a presentation are tables of `Bool`s, hence decidable. -/

instance instAttr : DecidablePred (RPAttr (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool rpAttr ![a] = true))
instance instPoint : DecidablePred (RPPoint (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool rpPoint ![a] = true))
instance instCell : DecidablePred (RPCell (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool rpCell ![a] = true))
instance instThr : DecidablePred (RPThr (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool rpThr ![a] = true))
instance instNeg : DecidablePred (RPNeg (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool rpNeg ![a] = true))
instance instPosn : DecidablePred (RPPosn (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool rpPosn ![a] = true))
instance instLabel : DecidableRel (RPLabel (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool rpLabel ![a, b] = true))
instance instVal : DecidableRel (RPVal (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool rpVal ![a, b] = true))
instance instProf : DecidableRel (RPProf (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool rpProf ![a, b] = true))
instance instNum : DecidableRel (RPNum (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool rpNum ![a, b] = true))
instance instDen : DecidableRel (RPDen (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool rpDen ![a, b] = true))
instance instLe : DecidableRel (RPLe (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool rpLe ![a, b] = true))
instance instUnit (a b c : Fin S.card) : Decidable (RPUnit a b c) :=
  inferInstanceAs (Decidable (S.relBool rpUnit ![a, b, c] = true))
instance instDist (a b c : Fin S.card) : Decidable (RPDist a b c) :=
  inferInstanceAs (Decidable (S.relBool rpDist ![a, b, c] = true))

set_option synthInstance.maxSize 512 in
instance instWF : Decidable (WF (Fin S.card)) := by
  unfold WF
  infer_instance

/-- The points of a presentation, in increasing order. -/
def pts : List (Fin S.card) := (List.finRange S.card).filter fun x => decide (RPPoint x)

/-- The attributes of a presentation, in increasing order. -/
def ats : List (Fin S.card) := (List.finRange S.card).filter fun x => decide (RPAttr x)

/-- The cells of a presentation, in increasing order. -/
def cls : List (Fin S.card) := (List.finRange S.card).filter fun x => decide (RPCell x)

/-- The rank of a bit position: the number of positions strictly below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => RPPosn q ∧ RPLe q p ∧ q ≠ p).card

/-- The binary number carried by a set of positions. -/
def numVal (b : Fin S.card → Prop) [DecidablePred b] : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => RPPosn p ∧ b p), 2 ^ rankB S p

/-- The rational number carried by an element. -/
def ratB (r : Fin S.card) : ℚ :=
  (if RPNeg r then -1 else 1) * ((numVal S (RPNum r) : ℚ) / (numVal S (RPDen r) : ℚ))

/-- The distance from `x` to `y`: the number carried by the first element
carrying it (`0` if none). -/
def distB (x y : Fin S.card) : ℚ :=
  match (List.finRange S.card).find? (fun r => decide (RPDist x y r)) with
  | some r => ratB S r
  | none => 0

/-- The threshold: the number carried by the first element carrying it (`0` if
none). -/
def thrB : ℚ :=
  match (List.finRange S.card).find? (fun r => decide (RPThr r)) with
  | some r => ratB S r
  | none => 0

/-- The index of the first attribute labelling the cell `c`. -/
def labelB (c : Fin S.card) : ℕ := (ats S).findIdx fun a => decide (RPLabel c a)

/-- The index of the first point that is the value of the cell `c`. -/
def valB (c : Fin S.card) : ℕ := (pts S).findIdx fun v => decide (RPVal c v)

/-- The profiles allowed at the point `v`, in increasing order. -/
def profsB (v : Fin S.card) : List (Fin S.card) :=
  (List.finRange S.card).filter fun P => decide (RPProf v P)

/-- The entry of the profile `P` at the attribute `a`: its number of units. -/
def entryB (P a : Fin S.card) : ℕ := (Finset.univ.filter fun u => RPUnit P a u).card

/-- The concrete instance read off a presentation. -/
def readInst : Problem.Instance where
  numAttrs := (ats S).length
  numPoints := (pts S).length
  dist := (pts S).map fun x => (pts S).map fun y => distB S x y
  constraint := (pts S).map fun v => (profsB S v).map fun P => (ats S).map fun a => entryB S P a
  cells := (cls S).map fun c => (labelB S c, valB S c)
  threshold := thrB S

end Decode

/-- **The decoder**: a well-formed presentation is read as a concrete
instance; any other presentation is rejected. -/
def dec (S : FinPresentation Spec.L) : Option Problem.Instance :=
  if WF (Fin S.card) then some (Decode.readInst S) else none

namespace Decode

variable {S : FinPresentation Spec.L}

private theorem numVal_eq (b : Fin S.card → Prop) [DecidablePred b] :
    numVal S b = binNum RPLe RPPosn b := by
  unfold numVal binNum
  rw [show {p : Fin S.card | RPPosn p ∧ b p} = ↑(Finset.univ.filter fun p => RPPosn p ∧ b p) by
    ext p; simp, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold rankB bitRank
  rw [show {q : Fin S.card | RPPosn q ∧ RPLe q p ∧ q ≠ p} =
    ↑(Finset.univ.filter fun q => RPPosn q ∧ RPLe q p ∧ q ≠ p) by ext q; simp,
    Set.ncard_coe_finset]

private theorem ratB_eq (r : Fin S.card) : ratB S r = ratVal r := by
  unfold ratB ratVal
  rw [numVal_eq, numVal_eq]
  by_cases h : RPNeg r <;> simp [h]

private theorem mem_filter_iff {p : Fin S.card → Prop} [DecidablePred p] (x : Fin S.card) :
    x ∈ (List.finRange S.card).filter (fun x => decide (p x)) ↔ p x := by
  simp [List.mem_filter, List.mem_finRange]

private theorem nodup_filter (p : Fin S.card → Prop) [DecidablePred p] :
    ((List.finRange S.card).filter (fun x => decide (p x))).Nodup :=
  (List.nodup_finRange _).filter _

/-- In a list without duplicates, an element satisfying a predicate that at
most one element satisfies is at the first index where the predicate holds. -/
private theorem findIdx_iff {α : Type} {l : List α} (hl : l.Nodup) (p : α → Bool)
    (hu : ∀ x y, p x = true → p y = true → x = y) (j : Fin l.length) :
    p (l.get j) = true ↔ l.findIdx p = j := by
  rw [List.findIdx_eq j.2]
  constructor
  · intro h
    refine ⟨h, fun j' hj' => ?_⟩
    by_contra h'
    have := hu _ _ (Bool.not_eq_false _ ▸ h') h
    rw [List.get_eq_getElem, hl.getElem_inj_iff] at this
    omega
  · exact fun h => h.1

private theorem length_cells : (readInst S).cells.length = (cls S).length := List.length_map _

/-- The cell at position `k` of the decoded instance. -/
private def clB (k : Fin (readInst S).cells.length) : Fin S.card :=
  (cls S).get (Fin.cast length_cells k)

private theorem cells_get (k : Fin (readInst S).cells.length) :
    (readInst S).cells.get k = (labelB S (clB k), valB S (clB k)) := by
  rw [List.get_eq_getElem]
  simp only [readInst, List.getElem_map]
  rfl

private theorem gamma_read (v : Fin (readInst S).numPoints) :
    Problem.Γ (readInst S) v = (profsB S ((pts S).get v)).map fun P => (ats S).map fun a => entryB S P a := by
  unfold Problem.Γ
  simp only [readInst, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem v.2, Option.map_some, Option.getD_some]
  rfl

private theorem delta_read (x y : Fin (readInst S).numPoints) :
    Problem.δ (readInst S) x y = distB S ((pts S).get x) ((pts S).get y) := by
  unfold Problem.δ
  simp only [readInst, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem x.2, List.getElem?_eq_getElem y.2, Option.map_some, Option.getD_some]
  rfl

private theorem find_eq {p : Fin S.card → Prop} [DecidablePred p] (r : Fin S.card) (hr : p r)
    (hu : ∀ s, p s → s = r) :
    (List.finRange S.card).find? (fun r => decide (p r)) = some r := by
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun r : Fin S.card => decide (p r))).mpr
      ⟨r, List.mem_finRange r, decide_eq_true hr⟩)
  rw [hr', hu r' (of_decide_eq_true (List.find?_some (p := fun r => decide (p r)) hr'))]

private theorem ncard_eq_entryB (P a : Fin S.card) :
    {u : Fin S.card | RPUnit P a u}.ncard = entryB S P a := by
  unfold entryB
  rw [show {u : Fin S.card | RPUnit P a u} = ↑(Finset.univ.filter fun u => RPUnit P a u) by
    ext u; simp, Set.ncard_coe_finset]

/-- A well-formed presentation is indexed by the instance read off it. -/
def indexing (hw : WF (Fin S.card)) : Indexing (Fin S.card) (readInst S) where
  pt := (pts S).get
  att := (ats S).get
  cl := clB
  wf := by
    refine ⟨List.length_map _, fun row hrow => ?_, List.length_map _, fun Γv hΓv p hp => ?_,
      fun c' hc' => ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hrow
      exact List.length_map _
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hΓv
      obtain ⟨P, -, rfl⟩ := List.mem_map.mp hp
      exact List.length_map _
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have hcell : RPCell c := (mem_filter_iff c).mp hc
      obtain ⟨a, ha, hl, -⟩ := hw.1 c hcell
      obtain ⟨v, hv, hval, -⟩ := hw.2.1 c hcell
      exact ⟨List.findIdx_lt_length.mpr ⟨a, (mem_filter_iff a).mpr ha, by simpa using hl⟩,
        List.findIdx_lt_length.mpr ⟨v, (mem_filter_iff v).mpr hv, by simpa using hval⟩⟩
  pt_inj := List.nodup_iff_injective_get.mp (nodup_filter _)
  att_inj := List.nodup_iff_injective_get.mp (nodup_filter _)
  cl_inj k k' h := by
    have := (List.nodup_iff_injective_get.mp (nodup_filter _)) h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  point_iff x := by
    change _ ↔ ∃ v : Fin (pts S).length, (pts S).get v = x
    rw [← List.mem_iff_get]
    exact (mem_filter_iff x).symm
  attr_iff x := by
    change _ ↔ ∃ v : Fin (ats S).length, (ats S).get v = x
    rw [← List.mem_iff_get]
    exact (mem_filter_iff x).symm
  cell_iff x := by
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((mem_filter_iff (p := RPCell) x).mpr hx)
      exact ⟨Fin.cast length_cells.symm k, by rw [← hk]; rfl⟩
    · rintro ⟨k, rfl⟩
      exact (mem_filter_iff _).mp (List.get_mem _ _)
  label_iff k a := by
    rw [cells_get]
    have hcell : RPCell (clB k) := (mem_filter_iff _).mp (List.get_mem _ _)
    obtain ⟨a0, -, -, hu⟩ := hw.1 _ hcell
    have := findIdx_iff (nodup_filter (RPAttr (A := Fin S.card)))
      (fun b => decide (RPLabel (clB k) b))
      (fun x y hx hy => (hu x (by simpa using hx)).trans (hu y (by simpa using hy)).symm) a
    simp only [decide_eq_true_eq] at this
    exact this
  val_point k x hx := by
    have hcell : RPCell (clB k) := (mem_filter_iff _).mp (List.get_mem _ _)
    obtain ⟨v, hv, -, hu⟩ := hw.2.1 _ hcell
    rw [hu x hx]
    exact hv
  val_iff k v := by
    rw [cells_get]
    have hcell : RPCell (clB k) := (mem_filter_iff _).mp (List.get_mem _ _)
    obtain ⟨v0, -, -, hu⟩ := hw.2.1 _ hcell
    have := findIdx_iff (nodup_filter (RPPoint (A := Fin S.card)))
      (fun b => decide (RPVal (clB k) b))
      (fun x y hx hy => (hu x (by simpa using hx)).trans (hu y (by simpa using hy)).symm) v
    simp only [decide_eq_true_eq] at this
    exact this
  dist_ex x y := by
    obtain ⟨r, hr, -⟩ := hw.2.2.1 _ _ ⟨(mem_filter_iff _).mp (List.get_mem _ _),
      (mem_filter_iff _).mp (List.get_mem _ _)⟩
    exact ⟨r, hr⟩
  dist_val x y r hr := by
    obtain ⟨r0, -, hu⟩ := hw.2.2.1 _ _ ⟨(mem_filter_iff _).mp (List.get_mem _ _),
      (mem_filter_iff _).mp (List.get_mem _ _)⟩
    have hr' := hu r hr
    subst hr'
    rw [delta_read, distB, find_eq _ hr hu]
    exact (ratB_eq r).symm
  thr_ex := by
    obtain ⟨t, ht, -⟩ := hw.2.2.2.1
    exact ⟨t, ht⟩
  thr_val t ht := by
    obtain ⟨t0, -, hu⟩ := hw.2.2.2.1
    have ht' := hu t ht
    subst ht'
    change ratVal _ = thrB S
    rw [thrB, find_eq _ ht hu]
    exact (ratB_eq t).symm
  prof_iff v g := by
    rw [gamma_read, List.mem_map]
    have key : ∀ P, (∀ a, {u : Fin S.card | RPUnit P ((ats S).get a) u}.ncard = g a) ↔
        (ats S).map (fun a => entryB S P a) = List.ofFn g := by
      intro P
      rw [List.ext_get_iff]
      simp only [List.length_map, List.length_ofFn, List.get_eq_getElem, List.getElem_map,
        List.getElem_ofFn]
      constructor
      · intro h
        refine ⟨rfl, fun n h1 h2 => ?_⟩
        rw [← ncard_eq_entryB]
        exact h ⟨n, h1⟩
      · intro h a
        rw [ncard_eq_entryB]
        exact h.2 a a.2 a.2
    constructor
    · rintro ⟨P, hP, hg⟩
      exact ⟨P, (mem_filter_iff (p := RPProf ((pts S).get v)) P).mpr hP, (key P).mp hg⟩
    · rintro ⟨P, hP, hg⟩
      exact ⟨P, (mem_filter_iff (p := RPProf ((pts S).get v)) P).mp hP, (key P).mpr hg⟩

end Decode

/-- **The decoding**: well-formed presentations are read as concrete instances
(`Spec.dec`), with the same answer. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := dec
  sound S i hi := by
    unfold dec at hi
    split_ifs at hi with hw
    · rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact ((Decode.indexing hw).holds_iff).symm
    · simp at hi
  total S _ hW := by
    have hw : WF (Fin S.card) := (realize_wfSentence _).mp hW
    simp [dec, hw]

/-! ### A test of the encoder against the decoder -/

/-- All the elements of `Spec.Elem J S`, constructor by constructor. -/
def Elem.all (J : Problem.Instance) (S : ℕ) : List (Elem J S) :=
  (List.finRange J.numAttrs).map Elem.attr ++
  (List.finRange J.numPoints).map Elem.point ++
  (List.finRange J.cells.length).map Elem.cell ++
  (List.finRange J.numPoints).flatMap (fun v : Fin J.numPoints =>
    (List.finRange (Problem.Γ J v).length).map (Elem.prof v)) ++
  (List.finRange J.numPoints).flatMap (fun v : Fin J.numPoints =>
    (List.finRange (Problem.Γ J v).length).flatMap fun k : Fin (Problem.Γ J v).length =>
      (List.finRange J.numAttrs).flatMap fun a : Fin J.numAttrs =>
        (List.finRange (entry J v k a)).map (Elem.unit v k a)) ++
  (List.finRange J.numPoints).flatMap (fun x : Fin J.numPoints => (List.finRange J.numPoints).map (Elem.dist x)) ++
  [Elem.thr] ++ (List.finRange S).map Elem.posn

/-- The encoded structure of an instance, presented on `Fin` along
`Spec.Elem.all`. -/
def encodedPresentation (i : Problem.Instance) : FinPresentation Spec.L :=
  let l := Elem.all (normalize i) (Problem.size i)
  { card := l.length, relBool := fun R x => Elem.rel _ _ R (fun j => l.get (x j)) }

/-- The data of an instance, as a tuple. -/
def instanceTuple (J : Problem.Instance) :
    ℕ × ℕ × List (List ℚ) × List (List (List ℕ)) × List (ℕ × ℕ) × ℚ :=
  (J.numAttrs, J.numPoints, J.dist, J.constraint, J.cells, J.threshold)

/-- A yes-instance: two cells of the one attribute at the point `0`, the key
constraint at both points (with an extra profile `[7]` at the point `1`), and
the threshold `1`. -/
def exampleInstance : Problem.Instance :=
  { numAttrs := 1, numPoints := 2, dist := [ [0, 1], [1, 0] ],
    constraint := [ [ [1] ], [ [1], [7] ] ], cells := [(0, 0), (0, 0)], threshold := 1 }

/-- `exampleInstance` with a row of the distance matrix too short. -/
def exampleIllFormed : Problem.Instance := { exampleInstance with dist := [ [0], [1, 0] ] }

/-- `exampleInstance` with negative distances and a fractional threshold. -/
def exampleRationals : Problem.Instance :=
  { exampleInstance with dist := [ [0, -5/3], [-5/3, 0] ], threshold := 22/7 }

-- The decoder reads back the instance that the encoder wrote down: the
-- profile entry `7` is capped at `|D| + 1 = 3`.
#guard (dec (encodedPresentation exampleInstance)).map instanceTuple ==
  some (1, 2, [ [0, 1], [1, 0] ], [ [ [1] ], [ [1], [3] ] ], [(0, 0), (0, 0)], 1)
-- A row too short: not well-formed, written down as the empty instance.
#guard (dec (encodedPresentation exampleIllFormed)).map instanceTuple ==
  some (0, 0, [], [], [], 0)
-- Negative distances and a fractional threshold, in binary.
#guard (dec (encodedPresentation exampleRationals)).map instanceTuple ==
  some (1, 2, [ [0, -5/3], [-5/3, 0] ], [ [ [1] ], [ [1], [3] ] ], [(0, 0), (0, 0)], 22/7)

end Spec

/-- Proposition 17, first sentence: deciding whether a (δ ≤ τ)-repair exists is
NP-complete, on the well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
