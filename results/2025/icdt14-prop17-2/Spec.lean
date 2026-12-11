import Problem
import DescriptiveComplexity

/-!
# Bounded-movement repairs under `Γ_{A₁ ⊑ A₂}`, as a problem on finite structures

Statement of Proposition 17, case 2, of "Repairing Databases over Metric Spaces with
Coincidence Constraints" (ICDT 2025): deciding whether a `(δ ≤ τ)`-repair exists, for the
signature `(A₁, A₂)` and the inclusion constraint `Γ_{A₁ ⊑ A₂}`, is NP-hard.

The concrete problem is `Problem.IsYes` on `Problem.Instance`. This file gives

* the vocabulary `Spec.L` of the encoded instances;
* the problem `Spec.problem` on finite `Spec.L`-structures;
* the well-formedness sentence `Spec.wfSentence` and the problem `Spec.wellFormed`;
* the encoding `Spec.encoding` of concrete instances, with `Spec.encoding_size` and the
  faithfulness theorem `Spec.faithful`;
* the computable decoding `Spec.decoding` of well-formed structures;
* the statement `MainStatement`.

See `Spec.NOTES.md` for the encoding and the choices made in it.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ### The vocabulary -/

/-- The vocabulary of encoded instances. The universe has three sorts of elements:
*index* elements (the points of the metric space, which are also the row and column indices
of the distance matrix), *cells* (each carrying its attribute), and *bit positions*,
linearly ordered, on which the rational numbers of the instance are written in binary. -/
fo_language L with br where
  /-- `idx x`: `x` is an index element. -/
  idx : 1
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `le p q`: the bit position `p` is at most the bit position `q` (place values grow
  along this order). -/
  le : 2
  /-- `point x`: the index element `x` is a point of the metric space. -/
  point : 1
  /-- `row x`: the distance matrix has a row of index `x`. -/
  row : 1
  /-- `entry x y`: the row of index `x` of the distance matrix has an entry in the column
  of index `y`. -/
  entry : 2
  /-- `neg x y`: the matrix entry `(x, y)` is negative. -/
  neg : 2
  /-- `num x y p`: bit `p` of the absolute value of the numerator of the matrix entry
  `(x, y)` is set. -/
  num : 3
  /-- `den x y p`: bit `p` of the denominator of the matrix entry `(x, y)` is set. -/
  den : 3
  /-- `tauNeg`: the threshold `τ` is negative. -/
  tauNeg : 0
  /-- `tauNum p`: bit `p` of the absolute value of the numerator of `τ` is set. -/
  tauNum : 1
  /-- `tauDen p`: bit `p` of the denominator of `τ` is set. -/
  tauDen : 1
  /-- `cell1 c`: `c` is a cell with attribute `A₁`. -/
  cell1 : 1
  /-- `cell2 c`: `c` is a cell with attribute `A₂`. -/
  cell2 : 1
  /-- `val c x`: the value of the cell `c` is the index element `x`. -/
  val : 2

/-! ### Reading the vocabulary off a structure -/

section Predicates

variable {A : Type} [Language.Structure Spec.L A]

/-- Being an index element. -/
def BRIdx (x : A) : Prop := RelMap brIdx ![x]
/-- Being a bit position. -/
def BRPos (x : A) : Prop := RelMap brPos ![x]
/-- The order of the bit positions. -/
def BRLe (x y : A) : Prop := RelMap brLe ![x, y]
/-- Being a point of the metric space. -/
def BRPoint (x : A) : Prop := RelMap brPoint ![x]
/-- Being the index of a row of the distance matrix. -/
def BRRow (x : A) : Prop := RelMap brRow ![x]
/-- Being an entry of the distance matrix. -/
def BREntry (x y : A) : Prop := RelMap brEntry ![x, y]
/-- The sign of a matrix entry. -/
def BRNeg (x y : A) : Prop := RelMap brNeg ![x, y]
/-- The bits of the numerator of a matrix entry. -/
def BRNum (x y p : A) : Prop := RelMap brNum ![x, y, p]
/-- The bits of the denominator of a matrix entry. -/
def BRDen (x y p : A) : Prop := RelMap brDen ![x, y, p]
/-- The sign of the threshold. -/
def BRTauNeg (A : Type) [Language.Structure Spec.L A] : Prop := RelMap brTauNeg (![] : Fin 0 → A)
/-- The bits of the numerator of the threshold. -/
def BRTauNum (p : A) : Prop := RelMap brTauNum ![p]
/-- The bits of the denominator of the threshold. -/
def BRTauDen (p : A) : Prop := RelMap brTauDen ![p]
/-- Being a cell with attribute `A₁`. -/
def BRCell1 (c : A) : Prop := RelMap brCell1 ![c]
/-- Being a cell with attribute `A₂`. -/
def BRCell2 (c : A) : Prop := RelMap brCell2 ![c]
/-- The value of a cell. -/
def BRVal (c x : A) : Prop := RelMap brVal ![c, x]

end Predicates

/-- The rational number with sign `s` (negative when `s` holds), absolute value of the
numerator `a` and denominator `b`. A zero denominator gives `0`, as division in `ℚ` does. -/
noncomputable def ratOf (s : Prop) (a b : ℕ) : ℚ := by
  classical exact if s then -((a : ℚ) / b) else (a : ℚ) / b

section Numbers

variable (A : Type) [Language.Structure Spec.L A]

/-- The distance between two index elements, read off the structure: the rational number
whose sign is `neg`, and whose numerator and denominator are the binary numbers written by
`num` and `den` on the bit positions. -/
noncomputable def distOf (x y : A) : ℚ :=
  ratOf (BRNeg x y) (binNum BRLe BRPos (BRNum x y)) (binNum BRLe BRPos (BRDen x y))

/-- The threshold, read off the structure in the same way. -/
noncomputable def tauOf : ℚ :=
  ratOf (BRTauNeg A) (binNum BRLe BRPos (BRTauNum (A := A)))
    (binNum BRLe BRPos (BRTauDen (A := A)))

end Numbers

/-! ### The semantics

The problem is stated on a `View`: the points, the matrix shape, the cells with their
attributes and values, the distances and the threshold, as read off a structure. -/

/-- What the problem reads off a structure. -/
structure View (A : Type) where
  /-- The points of the metric space. -/
  pt : A → Prop
  /-- The row indices of the distance matrix. -/
  row : A → Prop
  /-- The cells with attribute `A₁`. -/
  cell1 : A → Prop
  /-- The cells with attribute `A₂`. -/
  cell2 : A → Prop
  /-- The entries of the distance matrix. -/
  ent : A → A → Prop
  /-- The values of the cells. -/
  val : A → A → Prop
  /-- The distances. -/
  dist : A → A → ℚ
  /-- The threshold. -/
  tau : ℚ

namespace View

variable {A B : Type} (V : View A)

/-- Being a cell. -/
def IsCell (c : A) : Prop := V.cell1 c ∨ V.cell2 c

/-- The distance matrix is square, with one row and one column per point. -/
def Shape : Prop :=
  (∀ x, V.row x ↔ V.pt x) ∧ ∀ x y, V.ent x y ↔ V.pt x ∧ V.pt y

/-- The distances form a metric on the points: positivity, symmetry, triangle
inequality. -/
def Metric : Prop :=
  ∀ x, V.pt x → ∀ y, V.pt y →
    0 ≤ V.dist x y ∧ (V.dist x y = 0 ↔ x = y) ∧ V.dist x y = V.dist y x ∧
      ∀ z, V.pt z → V.dist x z ≤ V.dist x y + V.dist y z

/-- The database is over the points: every value of a cell is a point. -/
def Over : Prop := ∀ c x, V.IsCell c → V.val c x → V.pt x

/-- The assignment `F` of values to cells satisfies `Γ_{A₁ ⊑ A₂}`: every point that is
the value of an `A₁`-cell is also the value of an `A₂`-cell. -/
def Consistent (F : A → A → Prop) : Prop :=
  ∀ v, V.pt v → (∃ c, V.cell1 c ∧ F c v) → ∃ c, V.cell2 c ∧ F c v

/-- `E` is a `(δ ≤ τ)`-repair: it moves every cell to a point at distance at most `τ` from
its value, and the moved database satisfies `Γ_{A₁ ⊑ A₂}`. -/
def IsRepair (E : A → A) : Prop :=
  (∀ c, V.IsCell c → V.pt (E c) ∧ ∀ x, V.val c x → V.dist x (E c) ≤ V.tau) ∧
    V.Consistent fun c v => E c = v

/-- The yes-instances: a square matrix defining a metric on the points, a positive
threshold, an inconsistent database over the points, and a `(δ ≤ τ)`-repair. -/
def Holds : Prop :=
  V.Shape ∧ V.Metric ∧ 0 < V.tau ∧ V.Over ∧ ¬ V.Consistent V.val ∧ ∃ E, V.IsRepair E

/-- Pulling a view back along an equivalence. -/
def comap (u : B ≃ A) : View B where
  pt b := V.pt (u b)
  row b := V.row (u b)
  cell1 b := V.cell1 (u b)
  cell2 b := V.cell2 (u b)
  ent b b' := V.ent (u b) (u b')
  val b b' := V.val (u b) (u b')
  dist b b' := V.dist (u b) (u b')
  tau := V.tau

variable (u : B ≃ A)

private theorem shape_comap : (V.comap u).Shape ↔ V.Shape := by
  simp only [Shape, comap]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a => by simpa using h1 (u.symm a), fun a a' => by simpa using h2 (u.symm a) (u.symm a')⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun b => h1 (u b), fun b b' => h2 (u b) (u b')⟩

private theorem metric_comap : (V.comap u).Metric ↔ V.Metric := by
  simp only [Metric, comap]
  constructor
  · intro h a ha a' ha'
    obtain ⟨h1, h2, h3, h4⟩ := h (u.symm a) (by simpa using ha) (u.symm a') (by simpa using ha')
    simp only [Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq] at h1 h2 h3 h4
    refine ⟨h1, by simpa using h2, h3, fun z hz => ?_⟩
    simpa using h4 (u.symm z) (by simpa using hz)
  · intro h b hb b' hb'
    obtain ⟨h1, h2, h3, h4⟩ := h (u b) hb (u b') hb'
    exact ⟨h1, by rw [h2]; simp, h3, fun z hz => h4 (u z) hz⟩

private theorem over_comap : (V.comap u).Over ↔ V.Over := by
  simp only [Over, IsCell, comap]
  constructor
  · intro h a x ha hx
    simpa using h (u.symm a) (u.symm x) (by simpa using ha) (by simpa using hx)
  · intro h b x hb hx
    exact h _ _ hb hx

private theorem consistent_comap {FB : B → B → Prop} {FA : A → A → Prop}
    (hF : ∀ b b', FB b b' ↔ FA (u b) (u b')) :
    (V.comap u).Consistent FB ↔ V.Consistent FA := by
  simp only [Consistent, comap]
  constructor
  · rintro h a ha ⟨c, hc1, hc⟩
    obtain ⟨c', hc2, hc'⟩ := h (u.symm a) (by simpa using ha)
      ⟨u.symm c, by simpa using hc1, by simpa [hF] using hc⟩
    exact ⟨u c', hc2, by simpa [hF] using hc'⟩
  · rintro h b hb ⟨c, hc1, hc⟩
    obtain ⟨c', hc2, hc'⟩ := h (u b) hb ⟨u c, hc1, (hF c b).mp hc⟩
    exact ⟨u.symm c', by simpa using hc2, (hF _ _).mpr (by simpa using hc')⟩

private theorem isRepair_comap (E : B → B) :
    (V.comap u).IsRepair E ↔ V.IsRepair (u.arrowCongr u E) := by
  simp only [IsRepair]
  refine and_congr ?_ (consistent_comap V u fun b b' => ?_)
  · simp only [IsCell, comap, Equiv.arrowCongr_apply, Function.comp_apply]
    constructor
    · intro h a ha
      obtain ⟨h1, h2⟩ := h (u.symm a) (by simpa using ha)
      exact ⟨h1, fun x hx => by simpa using h2 (u.symm x) (by simpa using hx)⟩
    · intro h b hb
      obtain ⟨h1, h2⟩ := h (u b) hb
      simp only [Equiv.symm_apply_apply] at h1 h2
      exact ⟨h1, fun x hx => h2 (u x) hx⟩
  · simp

/-- The semantics is invariant under pulling back along an equivalence. -/
theorem holds_comap : (V.comap u).Holds ↔ V.Holds := by
  simp only [Holds]
  refine and_congr (shape_comap V u) (and_congr (metric_comap V u) (and_congr Iff.rfl
    (and_congr (over_comap V u) (and_congr (not_congr (consistent_comap V u fun _ _ => ?_)) ?_))))
  · rfl
  · constructor
    · rintro ⟨E, hE⟩
      exact ⟨_, (isRepair_comap V u E).mp hE⟩
    · rintro ⟨E, hE⟩
      refine ⟨(u.arrowCongr u).symm E, (isRepair_comap V u _).mpr ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hE

end View

/-! ### The problem on structures -/

/-- The view of a structure: its points, rows, cells, entries and values, and its
distances and threshold read in binary. -/
noncomputable def view (A : Type) [Language.Structure Spec.L A] : View A where
  pt := BRPoint
  row := BRRow
  cell1 := BRCell1
  cell2 := BRCell2
  ent := BREntry
  val := BRVal
  dist := distOf A
  tau := tauOf A

section Iso

variable {A B : Type} [Language.Structure Spec.L A] [Language.Structure Spec.L B]

private theorem relMap_equiv₀ (e : A ≃[Spec.L] B) (r : Spec.L.Relations 0) :
    RelMap r (![] : Fin 0 → A) ↔ RelMap r (![] : Fin 0 → B) := by
  have h := StrongHomClass.map_rel e r ![]
  have hv : e ∘ (![] : Fin 0 → A) = ![] := funext fun j => j.elim0
  rw [hv] at h
  exact h.symm

private theorem relMap_equiv₃' (e : A ≃[Spec.L] B) (r : Spec.L.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

private theorem ratOf_congr {s s' : Prop} (h : s ↔ s') (a b : ℕ) : ratOf s a b = ratOf s' a b := by
  rw [propext h]

/-- The view of a structure is the pullback of the view of any isomorphic structure. -/
private theorem view_eq_comap (e : A ≃[Spec.L] B) : view A = (view B).comap e.toEquiv := by
  have hle : ∀ p q : A, BRLe p q ↔ BRLe (e.toEquiv p) (e.toEquiv q) :=
    fun p q => relMap_equiv₂ e brLe p q
  have hpos : ∀ p : A, BRPos p ↔ BRPos (e.toEquiv p) := fun p => relMap_equiv₁ e brPos p
  simp only [view, View.comap]
  congr 1
  · funext a; exact propext (relMap_equiv₁ e brPoint a)
  · funext a; exact propext (relMap_equiv₁ e brRow a)
  · funext a; exact propext (relMap_equiv₁ e brCell1 a)
  · funext a; exact propext (relMap_equiv₁ e brCell2 a)
  · funext a a'; exact propext (relMap_equiv₂ e brEntry a a')
  · funext a a'; exact propext (relMap_equiv₂ e brVal a a')
  · funext a a'
    simp only [distOf]
    have hn : BRNeg a a' ↔ BRNeg (e.toEquiv a) (e.toEquiv a') := relMap_equiv₂ e brNeg a a'
    have hnum : ∀ p, BRNum a a' p ↔ BRNum (e.toEquiv a) (e.toEquiv a') (e.toEquiv p) :=
      fun p => relMap_equiv₃' e brNum a a' p
    have hden : ∀ p, BRDen a a' p ↔ BRDen (e.toEquiv a) (e.toEquiv a') (e.toEquiv p) :=
      fun p => relMap_equiv₃' e brDen a a' p
    rw [ratOf_congr hn, binNum_equiv e.toEquiv hle hpos hnum,
      binNum_equiv e.toEquiv hle hpos hden]
  · simp only [tauOf]
    have hn : BRTauNeg A ↔ BRTauNeg B := relMap_equiv₀ e brTauNeg
    have hnum : ∀ p : A, BRTauNum p ↔ BRTauNum (e.toEquiv p) :=
      fun p => relMap_equiv₁ e brTauNum p
    have hden : ∀ p : A, BRTauDen p ↔ BRTauDen (e.toEquiv p) :=
      fun p => relMap_equiv₁ e brTauDen p
    rw [ratOf_congr hn, binNum_equiv e.toEquiv hle hpos hnum,
      binNum_equiv e.toEquiv hle hpos hden]

end Iso

/-- **The problem on finite structures**: the structure's distance matrix is square and
defines a metric on its points, its threshold is positive, its database is over the points
and violates `Γ_{A₁ ⊑ A₂}`, and some `(δ ≤ τ)`-repair exists (`View.Holds`). -/
def problem : DecisionProblem Spec.L where
  Holds A _ := (view A).Holds
  iso_invariant e := by
    rw [view_eq_comap e]
    exact View.holds_comap _ _

/-! ### Well-formedness -/

section WellFormed

variable (A : Type) [Language.Structure Spec.L A]

/-- Well-formedness of a structure: the universe is partitioned into index elements, bit
positions, `A₁`-cells and `A₂`-cells; the order is a linear order of the bit positions; the
points and rows are index elements, the entries are pairs of a row and an index element, the
signs and bits of the matrix entries are on entries and bit positions, and every entry, as
well as the threshold, has a nonzero denominator; the bits of the threshold are on bit
positions; every cell has exactly one value, which is an index element, and only cells have
values. -/
def WF : Prop :=
  (∀ x : A, BRIdx x ∨ BRPos x ∨ BRCell1 x ∨ BRCell2 x) ∧
  (∀ x : A, ¬ (BRIdx x ∧ BRPos x) ∧ ¬ (BRIdx x ∧ BRCell1 x) ∧ ¬ (BRIdx x ∧ BRCell2 x) ∧
    ¬ (BRPos x ∧ BRCell1 x) ∧ ¬ (BRPos x ∧ BRCell2 x) ∧ ¬ (BRCell1 x ∧ BRCell2 x)) ∧
  (∀ x y : A, BRLe x y → BRPos x ∧ BRPos y) ∧
  (∀ x : A, BRPos x → BRLe x x) ∧
  (∀ x y z : A, BRLe x y → BRLe y z → BRLe x z) ∧
  (∀ x y : A, BRLe x y → BRLe y x → x = y) ∧
  (∀ x y : A, BRPos x → BRPos y → BRLe x y ∨ BRLe y x) ∧
  (∀ x : A, BRPoint x → BRIdx x) ∧
  (∀ x : A, BRRow x → BRIdx x) ∧
  (∀ x y : A, BREntry x y → BRRow x ∧ BRIdx y) ∧
  (∀ x y : A, BRNeg x y → BREntry x y) ∧
  (∀ x y p : A, BRNum x y p → BREntry x y ∧ BRPos p) ∧
  (∀ x y p : A, BRDen x y p → BREntry x y ∧ BRPos p) ∧
  (∀ x y : A, BREntry x y → ∃ p, BRDen x y p) ∧
  (∀ p : A, BRTauNum p → BRPos p) ∧
  (∀ p : A, BRTauDen p → BRPos p) ∧
  (∃ p : A, BRTauDen p) ∧
  (∀ c x : A, BRVal c x → (BRCell1 c ∨ BRCell2 c) ∧ BRIdx x) ∧
  (∀ c : A, BRCell1 c ∨ BRCell2 c → ∃ x, BRVal c x) ∧
  (∀ c x y : A, BRVal c x → BRVal c y → x = y)

end WellFormed

/-- The well-formedness condition `WF`, as a first-order sentence. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∀ x, brIdx(x) ∨ brPos(x) ∨ brCell1(x) ∨ brCell2(x)) ∧
    (∀ x, ¬ (brIdx(x) ∧ brPos(x)) ∧ ¬ (brIdx(x) ∧ brCell1(x)) ∧ ¬ (brIdx(x) ∧ brCell2(x)) ∧
      ¬ (brPos(x) ∧ brCell1(x)) ∧ ¬ (brPos(x) ∧ brCell2(x)) ∧ ¬ (brCell1(x) ∧ brCell2(x))) ∧
    (∀ x y, brLe(x, y) → brPos(x) ∧ brPos(y)) ∧
    (∀ x, brPos(x) → brLe(x, x)) ∧
    (∀ x y z, brLe(x, y) → brLe(y, z) → brLe(x, z)) ∧
    (∀ x y, brLe(x, y) → brLe(y, x) → x ≐ y) ∧
    (∀ x y, brPos(x) → brPos(y) → brLe(x, y) ∨ brLe(y, x)) ∧
    (∀ x, brPoint(x) → brIdx(x)) ∧
    (∀ x, brRow(x) → brIdx(x)) ∧
    (∀ x y, brEntry(x, y) → brRow(x) ∧ brIdx(y)) ∧
    (∀ x y, brNeg(x, y) → brEntry(x, y)) ∧
    (∀ x y p, brNum(x, y, p) → brEntry(x, y) ∧ brPos(p)) ∧
    (∀ x y p, brDen(x, y, p) → brEntry(x, y) ∧ brPos(p)) ∧
    (∀ x y, brEntry(x, y) → ∃ p, brDen(x, y, p)) ∧
    (∀ p, brTauNum(p) → brPos(p)) ∧
    (∀ p, brTauDen(p) → brPos(p)) ∧
    (∃ p, brTauDen(p)) ∧
    (∀ c x, brVal(c, x) → (brCell1(c) ∨ brCell2(c)) ∧ brIdx(x)) ∧
    (∀ c, brCell1(c) ∨ brCell2(c) → ∃ x, brVal(c, x)) ∧
    (∀ c x y, brVal(c, x) → brVal(c, y) → x ≐ y)

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

private theorem cons_two {α : Type} (a b c : α) (f : Fin 0 → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f : Fin 1 → α) : Fin 2 → α) : Fin 3 → α) 2 = c := rfl

/-- The sentence `wfSentence` expresses `WF`. -/
theorem realize_wfSentence (A : Type) [Language.Structure Spec.L A] :
    wfSentence.Realize A ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₁,
    Formula.realize_rel₂, realize_rel₃, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons_two]
  rfl

theorem wellFormed_iff (A : Type) [Language.Structure Spec.L A] : wellFormed A ↔ WF A :=
  realize_wfSentence A

/-! ### Capping the number of points and the values

The number of points and the cell values are written in binary in a concrete instance; the
encoding writes them in unary, after capping them. -/

open Problem

/-- The number of points, capped at one more than the number of rows of the distance
matrix. -/
def capN (I : Instance) : ℕ := min I.numPoints (I.dist.length + 1)

/-- The instance with its number of points capped by `capN` and every cell value `v`
replaced by `min v (capN I)`. -/
def cap (I : Instance) : Instance :=
  { I with
    numPoints := capN I
    cells := I.cells.map fun c => (c.1, min c.2 (capN I)) }

private theorem cap_eq_self (I : Instance) (hn : I.numPoints ≤ I.dist.length + 1)
    (hov : IsOver I.numPoints I.cells) : cap I = I := by
  have hc : capN I = I.numPoints := min_eq_left hn
  have hcells : I.cells.map (fun c => (c.1, min c.2 (capN I))) = I.cells := by
    conv_rhs => rw [← List.map_id I.cells]
    refine List.map_congr_left fun c hc' => ?_
    rw [hc, min_eq_left (le_of_lt (hov c hc'))]
    rfl
  cases I
  simp only [cap, Instance.mk.injEq] at hc hcells ⊢
  exact ⟨hc, trivial, hcells, trivial⟩

/-- Capping does not change the answer. -/
theorem isYes_cap (I : Instance) : IsYes (cap I) ↔ IsYes I := by
  by_cases hn : I.numPoints ≤ I.dist.length + 1
  · have hc : capN I = I.numPoints := min_eq_left hn
    constructor
    · intro h
      have hov : IsOver I.numPoints I.cells := by
        intro c hc'
        have hm := h.2.2.1 (c.1, min c.2 (capN I)) (List.mem_map_of_mem hc')
        change min c.2 (capN I) < capN I at hm
        rw [hc] at hm
        exact (min_lt_iff.mp hm).resolve_right (lt_irrefl _)
      rwa [cap_eq_self I hn hov] at h
    · intro h
      rwa [cap_eq_self I hn h.2.2.1]
  · have hc : capN I = I.dist.length + 1 := min_eq_right (by omega)
    refine iff_of_false (fun h => ?_) (fun h => ?_)
    · have := h.1.1
      change I.dist.length = capN I at this
      omega
    · have := h.1.1
      omega

/-! ### Views of concrete instances

A view corresponds to a concrete instance when its points and cells are enumerated in the
order of the instance, with the same attributes, values, distances and threshold, and when
its matrix is square exactly when the instance's is. Corresponding views and instances are
equidecided (`transfer`). -/

section Transfer

variable {A : Type} (V : View A) (I : Instance)

private theorem countAt_pos_iff (db : List (Attr × ℕ)) (a : Attr) (v : ℕ) :
    0 < countAt db a v ↔ ∃ c ∈ db, c.1 = a ∧ c.2 = v := by
  simp [countAt, List.countP_pos_iff]

variable {V I} {φ : Fin I.numPoints → A} {ψ : Fin I.cells.length → A}

private theorem forall_lt_iff_fin {n : ℕ} {R : ℕ → Prop} :
    (∀ x < n, R x) ↔ ∀ i : Fin n, R i :=
  ⟨fun h i => h i i.2, fun h x hx => h ⟨x, hx⟩⟩

private theorem forall_pt (hφ : ∀ x, V.pt x ↔ ∃ i, φ i = x) (P : A → Prop) :
    (∀ x, V.pt x → P x) ↔ ∀ i, P (φ i) := by
  constructor
  · exact fun h i => h _ ((hφ _).mpr ⟨i, rfl⟩)
  · intro h x hx
    obtain ⟨i, rfl⟩ := (hφ x).mp hx
    exact h i

private theorem sat_iff (hφ : ∀ x, V.pt x ↔ ∃ i, φ i = x)
    (hψ : ∀ c, V.IsCell c ↔ ∃ k, ψ k = c)
    (hc1 : ∀ k, V.cell1 (ψ k) ↔ (I.cells.get k).1 = .A1)
    (hc2 : ∀ k, V.cell2 (ψ k) ↔ (I.cells.get k).1 = .A2)
    (db : List (Attr × ℕ)) (F : A → A → Prop) (f : Fin I.cells.length → ℕ)
    (hdb : ∀ c, c ∈ db ↔ ∃ k, ((I.cells.get k).1, f k) = c)
    (hF : ∀ k (v : Fin I.numPoints), F (ψ k) (φ v) ↔ f k = v) :
    Satisfies I.numPoints db ↔ V.Consistent F := by
  have hcnt : ∀ (a : Attr) (C : A → Prop), (∀ k, C (ψ k) ↔ (I.cells.get k).1 = a) →
      (∀ c, C c → V.IsCell c) → ∀ v : Fin I.numPoints,
      (∃ c, C c ∧ F c (φ v)) ↔ 0 < countAt db a v := by
    intro a C hC hCc v
    rw [countAt_pos_iff]
    constructor
    · rintro ⟨c, hc, hF'⟩
      obtain ⟨k, rfl⟩ := (hψ c).mp (hCc c hc)
      exact ⟨_, (hdb _).mpr ⟨k, rfl⟩, (hC k).mp hc, (hF k v).mp hF'⟩
    · rintro ⟨c, hc, ha, hv⟩
      obtain ⟨k, rfl⟩ := (hdb c).mp hc
      exact ⟨ψ k, (hC k).mpr ha, (hF k v).mpr hv⟩
  have h1 := hcnt .A1 V.cell1 hc1 (fun c h => Or.inl h)
  have h2 := hcnt .A2 V.cell2 hc2 (fun c h => Or.inr h)
  unfold Satisfies View.Consistent
  rw [forall_pt hφ]
  simp only [h1, h2, InclusionConstraint]
  rw [Fin.forall_iff]
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  rw [or_iff_not_imp_left]
  simp [Nat.pos_iff_ne_zero]

/-- **Corresponding views and instances are equidecided.** -/
theorem transfer (hφi : Function.Injective φ) (hφ : ∀ x, V.pt x ↔ ∃ i, φ i = x)
    (hψi : Function.Injective ψ) (hψ : ∀ c, V.IsCell c ↔ ∃ k, ψ k = c)
    (hc1 : ∀ k, V.cell1 (ψ k) ↔ (I.cells.get k).1 = .A1)
    (hc2 : ∀ k, V.cell2 (ψ k) ↔ (I.cells.get k).1 = .A2)
    (hval : ∀ k, (∀ h : (I.cells.get k).2 < I.numPoints, ∀ x, V.val (ψ k) x ↔ x = φ ⟨_, h⟩) ∧
      (I.numPoints ≤ (I.cells.get k).2 → ∃ x, V.val (ψ k) x ∧ ¬ V.pt x))
    (hshape : V.Shape ↔ (I.dist.length = I.numPoints ∧ ∀ row ∈ I.dist, row.length = I.numPoints))
    (hdist : ∀ i j : Fin I.numPoints, V.dist (φ i) (φ j) = I.δ i j)
    (htau : V.tau = I.tau) :
    IsYes I ↔ V.Holds := by
  classical
  -- the metric
  have hmetric : (∀ x < I.numPoints, ∀ y < I.numPoints,
      0 ≤ I.δ x y ∧ (I.δ x y = 0 ↔ x = y) ∧ I.δ x y = I.δ y x ∧
        ∀ z < I.numPoints, I.δ x z ≤ I.δ x y + I.δ y z) ↔ V.Metric := by
    unfold View.Metric
    simp only [forall_lt_iff_fin]
    rw [forall_pt hφ]
    refine forall_congr' fun i => ?_
    rw [forall_pt hφ]
    refine forall_congr' fun j => ?_
    rw [forall_pt hφ]
    simp only [hdist, hφi.eq_iff, Fin.ext_iff]
  -- the database is over the points
  have hover : IsOver I.numPoints I.cells ↔ V.Over := by
    unfold IsOver View.Over
    constructor
    · intro h c x hc hx
      obtain ⟨k, rfl⟩ := (hψ c).mp hc
      have hk := h _ (List.get_mem I.cells k)
      rw [(hval k).1 hk x] at hx
      exact (hφ _).mpr ⟨_, hx.symm⟩
    · intro h c hc
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hc
      by_contra hk
      obtain ⟨x, hx, hnx⟩ := (hval k).2 (not_lt.mp hk)
      exact hnx (h _ x ((hψ _).mpr ⟨k, rfl⟩) hx)
  -- under `IsOver`, the original values
  have hcons : IsOver I.numPoints I.cells →
      (Satisfies I.numPoints I.cells ↔ V.Consistent V.val) := by
    intro hov
    refine sat_iff hφ hψ hc1 hc2 _ _ (fun k => (I.cells.get k).2) (fun c => ?_) fun k v => ?_
    · rw [List.mem_iff_get]
    · have hk := hov _ (List.get_mem I.cells k)
      rw [(hval k).1 hk, hφi.eq_iff, Fin.ext_iff, eq_comm]
  -- under `IsOver`, the repairs
  have hrep : IsOver I.numPoints I.cells →
      ((∃ E, I.IsBoundedRepair E) ↔ ∃ E, V.IsRepair E) := by
    intro hov
    have hvk : ∀ k, (I.cells.get k).2 < I.numPoints := fun k => hov _ (List.get_mem I.cells k)
    constructor
    · rintro ⟨E, hE, hsat⟩
      have hlen : I.cells.length = E.length := hE.length_eq
      have hR := (List.forall₂_iff_get.mp hE).2
      let g : Fin I.cells.length → Fin I.numPoints := fun k =>
        ⟨(E.get (k.cast hlen)).2, (hR k.1 k.2 (by rw [← hlen]; exact k.2)).2.1⟩
      let E' : A → A := fun c => if h : ∃ k, ψ k = c then φ (g h.choose) else c
      have hE' : ∀ k, E' (ψ k) = φ (g k) := by
        intro k
        simp only [E']
        split
        · next h => rw [hψi h.choose_spec]
        · next h => exact absurd ⟨k, rfl⟩ h
      refine ⟨E', ⟨fun c hc => ?_, ?_⟩⟩
      · obtain ⟨k, rfl⟩ := (hψ c).mp hc
        refine ⟨by rw [hE']; exact (hφ _).mpr ⟨_, rfl⟩, fun x hx => ?_⟩
        rw [(hval k).1 (hvk k)] at hx
        subst hx
        rw [hE', hdist, htau]
        exact (hR k.1 k.2 (by rw [← hlen]; exact k.2)).2.2
      · refine (sat_iff hφ hψ hc1 hc2 E _ (fun k => (g k).1) (fun c => ?_) fun k v => ?_).mp
          hsat
        · rw [List.mem_iff_get]
          constructor
          · rintro ⟨k', rfl⟩
            refine ⟨k'.cast hlen.symm, ?_⟩
            have h1 := (hR k'.1 (by rw [hlen]; exact k'.2) k'.2).1
            exact Prod.ext h1 rfl
          · rintro ⟨k, rfl⟩
            refine ⟨k.cast hlen, ?_⟩
            have h1 := (hR k.1 k.2 (by rw [← hlen]; exact k.2)).1
            exact Prod.ext h1.symm rfl
        · simp only [hE', hφi.eq_iff, Fin.ext_iff]
    · rintro ⟨E', hpt, hsat⟩
      have hex : ∀ k, ∃ i, φ i = E' (ψ k) :=
        fun k => (hφ _).mp (hpt _ ((hψ _).mpr ⟨k, rfl⟩)).1
      let g : Fin I.cells.length → Fin I.numPoints := fun k => (hex k).choose
      have hg : ∀ k, E' (ψ k) = φ (g k) := fun k => (hex k).choose_spec.symm
      refine ⟨List.ofFn fun k => ((I.cells.get k).1, (g k).1), ?_, ?_⟩
      · refine List.forall₂_iff_get.mpr ⟨by simp, fun i h₁ h₂ => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        refine ⟨by simp, (g _).2, ?_⟩
        have hv := (hpt _ ((hψ _).mpr ⟨⟨i, h₁⟩, rfl⟩)).2 (φ ⟨_, hvk ⟨i, h₁⟩⟩)
          (((hval ⟨i, h₁⟩).1 (hvk _) _).mpr rfl)
        rw [hg, hdist, htau] at hv
        exact hv
      · refine (sat_iff hφ hψ hc1 hc2 _ _ (fun k => (g k).1) (fun c => ?_) fun k v => ?_).mpr
          hsat
        · rw [List.mem_ofFn]
        · simp only [hg, hφi.eq_iff, Fin.ext_iff]
  unfold IsYes Instance.IsFiniteMetric View.Holds
  rw [← htau, hover]
  constructor
  · rintro ⟨⟨hl, hr, hm⟩, ht, ho, hs, hE⟩
    have ho' := hover.mpr ho
    exact ⟨hshape.mpr ⟨hl, hr⟩, hmetric.mp hm, ht, ho, fun h => hs ((hcons ho').mpr h),
      (hrep ho').mp hE⟩
  · rintro ⟨hsh, hm, ht, ho, hs, hE⟩
    have ho' := hover.mpr ho
    obtain ⟨hl, hr⟩ := hshape.mp hsh
    exact ⟨⟨hl, hr, hmetric.mpr hm⟩, ht, ho, fun h => hs ((hcons ho').mp h), (hrep ho').mpr hE⟩

end Transfer

/-! ### The encoding -/

/-- The length of the longest row of the distance matrix. -/
def maxRowLen (I : Instance) : ℕ := (I.dist.map List.length).foldr max 0

/-- The number of index elements: enough for the (capped) points, for one more index
standing for the out-of-range cell values, and for every row and column index of the
distance matrix. -/
def numIdx (I : Instance) : ℕ := max (capN I + 1) (max I.dist.length (maxRowLen I))

/-- The universe of the encoding of an instance: the index elements, the cells (one per
position of the list of cells), and the bit positions, one per unit of `Problem.size`. -/
abbrev Univ (I : Instance) : Type := Fin (numIdx I) ⊕ (Fin I.cells.length ⊕ Fin (Problem.size I))

/-- The distance matrix has an entry at row `i`, column `j`. -/
def IsEntry (I : Instance) (i j : ℕ) : Prop := i < I.dist.length ∧ j < (I.dist.getD i []).length

instance (I : Instance) (i j : ℕ) : Decidable (IsEntry I i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The encoder. Index element `i` is a point when `i < capN I` and a row index when the
matrix has a row `i`; `entry`, `neg`, `num`, `den` give the existence, the sign and the
binary digits of the numerator's absolute value and of the denominator of each matrix entry;
`tauNeg`, `tauNum`, `tauDen` do the same for `τ`; the `k`-th cell carries its attribute and
the index element `min v (capN I)`, `v` being its value; bit position `p` has place value
`2 ^ p`. -/
def relBool (I : Instance) : ∀ {n : ℕ}, Spec.L.Relations n → (Fin n → Univ I) → Bool
  | _, .idx => fun x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .pos => fun x => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .le => fun x => match x 0, x 1 with
    | .inr (.inr p), .inr (.inr q) => decide (p ≤ q)
    | _, _ => false
  | _, .point => fun x => match x 0 with
    | .inl i => decide (i.1 < capN I)
    | _ => false
  | _, .row => fun x => match x 0 with
    | .inl i => decide (i.1 < I.dist.length)
    | _ => false
  | _, .entry => fun x => match x 0, x 1 with
    | .inl i, .inl j => decide (IsEntry I i j)
    | _, _ => false
  | _, .neg => fun x => match x 0, x 1 with
    | .inl i, .inl j => decide (IsEntry I i j ∧ (I.δ i j).num < 0)
    | _, _ => false
  | _, .num => fun x => match x 0, x 1, x 2 with
    | .inl i, .inl j, .inr (.inr p) => decide (IsEntry I i j) && (I.δ i j).num.natAbs.testBit p
    | _, _, _ => false
  | _, .den => fun x => match x 0, x 1, x 2 with
    | .inl i, .inl j, .inr (.inr p) => decide (IsEntry I i j) && (I.δ i j).den.testBit p
    | _, _, _ => false
  | _, .tauNeg => fun _ => decide (I.tau.num < 0)
  | _, .tauNum => fun x => match x 0 with
    | .inr (.inr p) => I.tau.num.natAbs.testBit p
    | _ => false
  | _, .tauDen => fun x => match x 0 with
    | .inr (.inr p) => I.tau.den.testBit p
    | _ => false
  | _, .cell1 => fun x => match x 0 with
    | .inr (.inl k) => decide ((I.cells.get k).1 = .A1)
    | _ => false
  | _, .cell2 => fun x => match x 0 with
    | .inr (.inl k) => decide ((I.cells.get k).1 = .A2)
    | _ => false
  | _, .val => fun x => match x 0, x 1 with
    | .inr (.inl k), .inl i => decide (i.1 = min (I.cells.get k).2 (capN I))
    | _, _ => false

section SizeBounds

private theorem length_le_sum_map {α : Type} (l : List α) (g : α → ℕ) :
    l.length ≤ (l.map fun a => 1 + g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem foldr_max_le (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

/-- The part of the size counting the distance matrix. -/
private def distSize (I : Instance) : ℕ := (I.dist.map fun row => 1 + (row.map ratSize).sum).sum

private theorem size_eq (I : Instance) : Problem.size I = bits I.numPoints + distSize I +
    (I.cells.map fun c => 1 + bits c.2).sum + ratSize I.tau := rfl

private theorem row_le_distSize (I : Instance) {row : List ℚ} (h : row ∈ I.dist) :
    1 + (row.map ratSize).sum ≤ distSize I :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun row : List ℚ => 1 + (row.map ratSize).sum) h)

private theorem ratSize_le_size (I : Instance) {row : List ℚ} (h : row ∈ I.dist) {q : ℚ}
    (hq : q ∈ row) : ratSize q ≤ Problem.size I := by
  have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := ratSize) hq)
  have h2 := row_le_distSize I h
  rw [size_eq]
  omega

private theorem length_row_le (I : Instance) {row : List ℚ} (h : row ∈ I.dist) :
    row.length ≤ distSize I := by
  have h1 : row.length ≤ (row.map ratSize).sum := by
    have hm : row.map ratSize = row.map fun q => 1 + (bits q.num.natAbs + bits q.den) :=
      List.map_congr_left fun q _ => by simp only [ratSize, Nat.add_assoc]
    rw [hm]
    exact length_le_sum_map _ _
  have h2 := row_le_distSize I h
  omega

private theorem maxRowLen_le (I : Instance) : maxRowLen I ≤ distSize I :=
  foldr_max_le _ _ fun x hx => by
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
    exact length_row_le I hrow

private theorem length_dist_le (I : Instance) : I.dist.length ≤ distSize I :=
  length_le_sum_map _ _

private theorem length_cells_le (I : Instance) :
    I.cells.length ≤ (I.cells.map fun c => 1 + bits c.2).sum :=
  length_le_sum_map _ _

private theorem card_univ (I : Instance) :
    Nat.card (Univ I) = numIdx I + I.cells.length + Problem.size I := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  omega

private theorem numIdx_le (I : Instance) : numIdx I ≤ 3 * Problem.size I + 2 := by
  have h1 := maxRowLen_le I
  have h2 := length_dist_le I
  have h3 : capN I ≤ I.dist.length + 1 := min_le_right _ _
  have h4 := size_eq I
  unfold numIdx
  refine max_le (by omega) (max_le (by omega) (by omega))

end SizeBounds

/-- **The encoding** of concrete instances by `Spec.L`-structures (see `relBool` and
`Spec.NOTES.md`). Its declared size is `Problem.size`. -/
def encoding : Encoding Spec.L Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 5) fun I => by
    rw [card_univ]
    have h1 := numIdx_le I
    have h2 := length_cells_le I
    have h3 := size_eq I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

/-- The declared size of the encoding is the size of the concrete problem. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The relations of an encoded instance -/

namespace Enc

variable {I : Instance}

/-- The index element `i`. -/
abbrev idxPt (I : Instance) (i : Fin (numIdx I)) : encoding.Univ I := Sum.inl i
/-- The `k`-th cell. -/
abbrev cellPt (I : Instance) (k : Fin I.cells.length) : encoding.Univ I := Sum.inr (Sum.inl k)
/-- The bit position `p`. -/
abbrev posPt (I : Instance) (p : Fin (Problem.size I)) : encoding.Univ I := Sum.inr (Sum.inr p)

theorem pt_cases (x : encoding.Univ I) :
    (∃ i, x = idxPt I i) ∨ (∃ k, x = cellPt I k) ∨ ∃ p, x = posPt I p := by
  rcases x with i | k | p
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨k, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

@[simp] theorem idxPt_inj {i i' : Fin (numIdx I)} : idxPt I i = idxPt I i' ↔ i = i' :=
  ⟨fun h => Sum.inl_injective h, fun h => h ▸ rfl⟩
@[simp] theorem cellPt_inj {k k' : Fin I.cells.length} : cellPt I k = cellPt I k' ↔ k = k' :=
  ⟨fun h => Sum.inl_injective (Sum.inr_injective h), fun h => h ▸ rfl⟩
@[simp] theorem posPt_inj {p p' : Fin (Problem.size I)} : posPt I p = posPt I p' ↔ p = p' :=
  ⟨fun h => Sum.inr_injective (Sum.inr_injective h), fun h => h ▸ rfl⟩
@[simp] theorem idxPt_ne_cellPt {i k} : idxPt I i ≠ cellPt I k := fun h => by
  simp [idxPt, cellPt] at h
@[simp] theorem idxPt_ne_posPt {i p} : idxPt I i ≠ posPt I p := fun h => by
  simp [idxPt, posPt] at h
@[simp] theorem cellPt_ne_idxPt {i k} : cellPt I k ≠ idxPt I i := fun h => by
  simp [idxPt, cellPt] at h
@[simp] theorem posPt_ne_idxPt {i p} : posPt I p ≠ idxPt I i := fun h => by
  simp [idxPt, posPt] at h
@[simp] theorem cellPt_ne_posPt {k p} : cellPt I k ≠ posPt I p := fun h => by
  change (Sum.inr (Sum.inl k) : Univ I) = Sum.inr (Sum.inr p) at h
  simp at h
@[simp] theorem posPt_ne_cellPt {k p} : posPt I p ≠ cellPt I k := fun h => by
  change (Sum.inr (Sum.inr p) : Univ I) = Sum.inr (Sum.inl k) at h
  simp at h

@[simp] theorem encoding_relBool {n} (R : Spec.L.Relations n) (x : Fin n → encoding.Univ I) :
    encoding.relBool I R x = relBool I R x := rfl

theorem idx_iff (x : encoding.Univ I) : BRIdx x ↔ ∃ i, x = idxPt I i := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simp [BRIdx, relBool]

theorem pos_iff (x : encoding.Univ I) : BRPos x ↔ ∃ p, x = posPt I p := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simp [BRPos, relBool]

theorem le_iff (x y : encoding.Univ I) :
    BRLe x y ↔ ∃ p q, x = posPt I p ∧ y = posPt I q ∧ p ≤ q := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;>
  rcases pt_cases y with ⟨i', rfl⟩ | ⟨k', rfl⟩ | ⟨p', rfl⟩ <;> simp [BRLe, relBool]

theorem point_iff (x : encoding.Univ I) : BRPoint x ↔ ∃ i, x = idxPt I i ∧ i.1 < capN I := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simp [BRPoint, relBool]

theorem row_iff (x : encoding.Univ I) :
    BRRow x ↔ ∃ i, x = idxPt I i ∧ i.1 < I.dist.length := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simp [BRRow, relBool]

theorem entry_iff (x y : encoding.Univ I) :
    BREntry x y ↔ ∃ i j, x = idxPt I i ∧ y = idxPt I j ∧ IsEntry I i j := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;>
  rcases pt_cases y with ⟨i', rfl⟩ | ⟨k', rfl⟩ | ⟨p', rfl⟩ <;> simp [BREntry, relBool]

theorem neg_iff (x y : encoding.Univ I) : BRNeg x y ↔
    ∃ i j, x = idxPt I i ∧ y = idxPt I j ∧ IsEntry I i j ∧ (I.δ i j).num < 0 := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;>
  rcases pt_cases y with ⟨i', rfl⟩ | ⟨k', rfl⟩ | ⟨p', rfl⟩ <;> simp [BRNeg, relBool]

theorem num_iff (x y z : encoding.Univ I) : BRNum x y z ↔ ∃ i j p, x = idxPt I i ∧ y = idxPt I j ∧
    z = posPt I p ∧ IsEntry I i j ∧ (I.δ i j).num.natAbs.testBit p := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;>
  rcases pt_cases y with ⟨i', rfl⟩ | ⟨k', rfl⟩ | ⟨p', rfl⟩ <;>
  rcases pt_cases z with ⟨i'', rfl⟩ | ⟨k'', rfl⟩ | ⟨p'', rfl⟩ <;> simp [BRNum, relBool]

theorem den_iff (x y z : encoding.Univ I) : BRDen x y z ↔ ∃ i j p, x = idxPt I i ∧ y = idxPt I j ∧
    z = posPt I p ∧ IsEntry I i j ∧ (I.δ i j).den.testBit p := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;>
  rcases pt_cases y with ⟨i', rfl⟩ | ⟨k', rfl⟩ | ⟨p', rfl⟩ <;>
  rcases pt_cases z with ⟨i'', rfl⟩ | ⟨k'', rfl⟩ | ⟨p'', rfl⟩ <;> simp [BRDen, relBool]

theorem tauNeg_iff : BRTauNeg (encoding.Univ I) ↔ I.tau.num < 0 := by
  simp [BRTauNeg, relBool]

theorem tauNum_iff (x : encoding.Univ I) :
    BRTauNum x ↔ ∃ p, x = posPt I p ∧ I.tau.num.natAbs.testBit p := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simp [BRTauNum, relBool]

theorem tauDen_iff (x : encoding.Univ I) :
    BRTauDen x ↔ ∃ p, x = posPt I p ∧ I.tau.den.testBit p := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simp [BRTauDen, relBool]

theorem cell1_iff (x : encoding.Univ I) :
    BRCell1 x ↔ ∃ k, x = cellPt I k ∧ (I.cells.get k).1 = .A1 := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simp [BRCell1, relBool]

theorem cell2_iff (x : encoding.Univ I) :
    BRCell2 x ↔ ∃ k, x = cellPt I k ∧ (I.cells.get k).1 = .A2 := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> simp [BRCell2, relBool]

theorem val_iff (x y : encoding.Univ I) : BRVal x y ↔
    ∃ k i, x = cellPt I k ∧ y = idxPt I i ∧ i.1 = min (I.cells.get k).2 (capN I) := by
  rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;>
  rcases pt_cases y with ⟨i', rfl⟩ | ⟨k', rfl⟩ | ⟨p', rfl⟩ <;> simp [BRVal, relBool]

end Enc

/-! ### Encoded instances are well formed -/

namespace Enc

variable {I : Instance}

theorem capN_lt_numIdx (I : Instance) : capN I < numIdx I :=
  lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private theorem δ_mem (h : IsEntry I i j) : ∃ row ∈ I.dist, I.δ i j ∈ row := by
  obtain ⟨hi, hj⟩ := h
  refine ⟨I.dist[i], List.getElem_mem hi, ?_⟩
  have hrow : I.dist.getD i [] = I.dist[i] := List.getD_eq_getElem _ _ hi
  rw [hrow] at hj
  unfold Instance.δ
  rw [hrow, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem δ_eq_zero (h : ¬ IsEntry I i j) : I.δ i j = 0 := by
  unfold IsEntry at h
  unfold Instance.δ
  by_cases hi : i < I.dist.length
  · exact List.getD_eq_default _ _ (not_lt.mp (h ⟨hi, ·⟩))
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    rfl

private theorem ratSize_δ_le (h : IsEntry I i j) : ratSize (I.δ i j) ≤ Problem.size I := by
  obtain ⟨row, hrow, hq⟩ := δ_mem h
  exact ratSize_le_size I hrow hq

private theorem ratSize_tau_le (I : Instance) : ratSize I.tau ≤ Problem.size I := by
  rw [size_eq]
  omega

private theorem num_lt {q : ℚ} (h : ratSize q ≤ Problem.size I) :
    q.num.natAbs < 2 ^ Problem.size I := by
  refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold ratSize bits at h
  omega

private theorem den_lt {q : ℚ} (h : ratSize q ≤ Problem.size I) :
    q.den < 2 ^ Problem.size I := by
  refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold ratSize bits at h
  omega

private theorem exists_bit {n : ℕ} (hn : n ≠ 0) (hlt : n < 2 ^ Problem.size I) :
    ∃ p : Fin (Problem.size I), n.testBit p := by
  obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero hn
  have h1 := Nat.ge_two_pow_of_testBit hb
  have h2 : b < Problem.size I :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (lt_of_le_of_lt h1 hlt)
  exact ⟨⟨b, h2⟩, hb⟩

private theorem cell_cases (k : Fin I.cells.length) :
    BRCell1 (cellPt I k) ∨ BRCell2 (cellPt I k) := by
  rw [cell1_iff, cell2_iff]
  cases h : (I.cells.get k).1
  · exact Or.inl ⟨k, rfl, h⟩
  · exact Or.inr ⟨k, rfl, h⟩

/-- Encoded instances are well formed. -/
theorem wf (I : Instance) : WF (encoding.Univ I) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ((idx_iff _).mpr ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (cell_cases k))
    · exact Or.inr (Or.inl ((pos_iff _).mpr ⟨p, rfl⟩))
  · rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;>
      simp [idx_iff, pos_iff, cell1_iff, cell2_iff]
    intro h
    simp [h]
  · simp only [le_iff, pos_iff]
    rintro x y ⟨p, q, rfl, rfl, -⟩
    exact ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
  · simp only [le_iff, pos_iff]
    rintro x ⟨p, rfl⟩
    exact ⟨p, p, rfl, rfl, le_rfl⟩
  · simp only [le_iff]
    rintro x y z ⟨p, q, rfl, rfl, hpq⟩ ⟨q', r, hq, rfl, hqr⟩
    rw [posPt_inj] at hq
    subst hq
    exact ⟨p, r, rfl, rfl, hpq.trans hqr⟩
  · simp only [le_iff]
    rintro x y ⟨p, q, rfl, rfl, hpq⟩ ⟨q', p', hq, hp, hqp⟩
    rw [posPt_inj] at hq hp
    subst hq hp
    rw [le_antisymm hpq hqp]
  · simp only [le_iff, pos_iff]
    rintro x y ⟨p, rfl⟩ ⟨q, rfl⟩
    rcases le_total p q with h | h
    · exact Or.inl ⟨p, q, rfl, rfl, h⟩
    · exact Or.inr ⟨q, p, rfl, rfl, h⟩
  · simp only [point_iff, idx_iff]
    rintro x ⟨i, rfl, -⟩
    exact ⟨i, rfl⟩
  · simp only [row_iff, idx_iff]
    rintro x ⟨i, rfl, -⟩
    exact ⟨i, rfl⟩
  · simp only [entry_iff, row_iff, idx_iff]
    rintro x y ⟨i, j, rfl, rfl, h⟩
    exact ⟨⟨i, rfl, h.1⟩, ⟨j, rfl⟩⟩
  · simp only [neg_iff, entry_iff]
    rintro x y ⟨i, j, rfl, rfl, h, -⟩
    exact ⟨i, j, rfl, rfl, h⟩
  · simp only [num_iff, entry_iff, pos_iff]
    rintro x y z ⟨i, j, p, rfl, rfl, rfl, h, -⟩
    exact ⟨⟨i, j, rfl, rfl, h⟩, ⟨p, rfl⟩⟩
  · simp only [den_iff, entry_iff, pos_iff]
    rintro x y z ⟨i, j, p, rfl, rfl, rfl, h, -⟩
    exact ⟨⟨i, j, rfl, rfl, h⟩, ⟨p, rfl⟩⟩
  · simp only [entry_iff, den_iff]
    rintro x y ⟨i, j, rfl, rfl, h⟩
    obtain ⟨p, hp⟩ := exists_bit (I.δ i j).den_ne_zero (den_lt (ratSize_δ_le h))
    exact ⟨posPt I p, i, j, p, rfl, rfl, rfl, h, hp⟩
  · simp only [tauNum_iff, pos_iff]
    rintro x ⟨p, rfl, -⟩
    exact ⟨p, rfl⟩
  · simp only [tauDen_iff, pos_iff]
    rintro x ⟨p, rfl, -⟩
    exact ⟨p, rfl⟩
  · obtain ⟨p, hp⟩ := exists_bit I.tau.den_ne_zero (den_lt (ratSize_tau_le I))
    exact ⟨posPt I p, (tauDen_iff _).mpr ⟨p, rfl, hp⟩⟩
  · simp only [val_iff, idx_iff]
    rintro c x ⟨k, i, rfl, rfl, -⟩
    exact ⟨cell_cases k, ⟨i, rfl⟩⟩
  · intro c hc
    obtain ⟨k, rfl⟩ : ∃ k, c = cellPt I k := by
      rcases hc with hc | hc
      · obtain ⟨k, rfl, -⟩ := (cell1_iff c).mp hc
        exact ⟨k, rfl⟩
      · obtain ⟨k, rfl, -⟩ := (cell2_iff c).mp hc
        exact ⟨k, rfl⟩
    have hlt : min (I.cells.get k).2 (capN I) < numIdx I :=
      lt_of_le_of_lt (min_le_right _ _) (capN_lt_numIdx I)
    exact ⟨idxPt I ⟨_, hlt⟩, (val_iff _ _).mpr ⟨k, ⟨_, hlt⟩, rfl, rfl, rfl⟩⟩
  · simp only [val_iff]
    rintro c x y ⟨k, i, rfl, rfl, hi⟩ ⟨k', i', hk, rfl, hi'⟩
    rw [cellPt_inj] at hk
    subst hk
    rw [idxPt_inj]
    exact Fin.ext (hi.trans hi'.symm)

end Enc

/-! ### Faithfulness -/

namespace Enc

variable {I : Instance}

private theorem binEnum : BinEnum (BRLe (A := encoding.Univ I)) BRPos (posPt I) where
  injective := fun _ _ h => posPt_inj.mp h
  posn_iff q := pos_iff q
  le_iff p q := by rw [le_iff]; simp

/-- A rational number is read back from its sign, numerator and denominator. -/
theorem ratOf_rat (q : ℚ) : ratOf (q.num < 0) q.num.natAbs q.den = q := by
  have habs : ((q.num.natAbs : ℕ) : ℚ) = |(q.num : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  unfold ratOf
  split_ifs with h
  · rw [habs, abs_of_neg (by exact_mod_cast h), neg_div, neg_neg, Rat.num_div_den]
  · rw [habs, abs_of_nonneg (by exact_mod_cast not_lt.mp h), Rat.num_div_den]

private theorem ratOf_zero (s : Prop) : ratOf s 0 0 = 0 := by
  unfold ratOf
  split_ifs <;> simp

theorem distOf_idxPt (i j : Fin (numIdx I)) :
    distOf (encoding.Univ I) (idxPt I i) (idxPt I j) = I.δ i j := by
  unfold distOf
  by_cases h : IsEntry I i j
  · have hn : binNum BRLe BRPos (BRNum (idxPt I i) (idxPt I j)) = (I.δ i j).num.natAbs :=
      binEnum.binNum_eq_of_testBit _ (num_lt (ratSize_δ_le h)) _ fun p => by simp [num_iff, h]
    have hd : binNum BRLe BRPos (BRDen (idxPt I i) (idxPt I j)) = (I.δ i j).den :=
      binEnum.binNum_eq_of_testBit _ (den_lt (ratSize_δ_le h)) _ fun p => by simp [den_iff, h]
    have hs : BRNeg (idxPt I i) (idxPt I j) ↔ (I.δ i j).num < 0 := by simp [neg_iff, h]
    rw [ratOf_congr hs, hn, hd, ratOf_rat]
  · have hn : binNum BRLe BRPos (BRNum (idxPt I i) (idxPt I j)) = 0 :=
      binEnum.binNum_eq_of_testBit 0 (by positivity) _ fun p => by simp [num_iff, h]
    have hd : binNum BRLe BRPos (BRDen (idxPt I i) (idxPt I j)) = 0 :=
      binEnum.binNum_eq_of_testBit 0 (by positivity) _ fun p => by simp [den_iff, h]
    rw [hn, hd, δ_eq_zero h, ratOf_zero]

theorem tauOf_eq : tauOf (encoding.Univ I) = I.tau := by
  unfold tauOf
  have hn : binNum BRLe BRPos (BRTauNum (A := encoding.Univ I)) = I.tau.num.natAbs :=
    binEnum.binNum_eq_of_testBit _ (num_lt (ratSize_tau_le I)) _ fun p => by simp [tauNum_iff]
  have hd : binNum BRLe BRPos (BRTauDen (A := encoding.Univ I)) = I.tau.den :=
    binEnum.binNum_eq_of_testBit _ (den_lt (ratSize_tau_le I)) _ fun p => by simp [tauDen_iff]
  rw [ratOf_congr tauNeg_iff, hn, hd, ratOf_rat]

private theorem forall_fin_lt_iff {K a b : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    (∀ i : Fin K, i.1 < a ↔ i.1 < b) ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hab | hab
    · exact lt_irrefl a ((h ⟨a, by omega⟩).mpr hab)
    · exact lt_irrefl b ((h ⟨b, by omega⟩).mp hab)
  · rintro rfl i
    exact Iff.rfl

private theorem length_getD_le (i : ℕ) : (I.dist.getD i []).length ≤ numIdx I := by
  by_cases hi : i < I.dist.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact le_trans (le_foldr_max _ _ (List.mem_map_of_mem (List.getElem_mem hi)))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact Nat.zero_le _

theorem shape_iff : (view (encoding.Univ I)).Shape ↔
    (I.dist.length = capN I ∧ ∀ row ∈ I.dist, row.length = capN I) := by
  have hN : capN I ≤ numIdx I := le_of_lt (capN_lt_numIdx I)
  have hL : I.dist.length ≤ numIdx I := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1 : (∀ x : encoding.Univ I, BRRow x ↔ BRPoint x) ↔
      ∀ i : Fin (numIdx I), i.1 < I.dist.length ↔ i.1 < capN I := by
    constructor
    · intro h i
      simpa [row_iff, point_iff] using h (idxPt I i)
    · intro h x
      rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩
      · simpa [row_iff, point_iff] using h i
      · simp [row_iff, point_iff]
      · simp [row_iff, point_iff]
  have h2 : (∀ x y : encoding.Univ I, BREntry x y ↔ BRPoint x ∧ BRPoint y) ↔
      ∀ i j : Fin (numIdx I), IsEntry I i j ↔ i.1 < capN I ∧ j.1 < capN I := by
    constructor
    · intro h i j
      simpa [entry_iff, point_iff] using h (idxPt I i) (idxPt I j)
    · intro h x y
      rcases pt_cases x with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases y with ⟨j, rfl⟩ | ⟨k', rfl⟩ | ⟨p', rfl⟩ <;>
        simp [entry_iff, point_iff, h]
  change ((∀ x : encoding.Univ I, BRRow x ↔ BRPoint x) ∧
    ∀ x y : encoding.Univ I, BREntry x y ↔ BRPoint x ∧ BRPoint y) ↔ _
  rw [h1, h2, forall_fin_lt_iff hL hN]
  refine and_congr_right fun hlen => ?_
  unfold IsEntry
  rw [hlen]
  constructor
  · intro h row hrow
    obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.mp hrow
    have hi' : i < capN I := hlen ▸ hi
    have := (forall_fin_lt_iff (length_getD_le i) hN).mp fun j => by
      have h' := h ⟨i, lt_of_lt_of_le hi' hN⟩ j
      simp only [hi', true_and] at h'
      exact h'
    rw [List.getD_eq_getElem _ _ hi] at this
    simpa using this
  · intro h i j
    by_cases hi : i.1 < capN I
    · have hrow := h _ (List.getElem_mem (hlen ▸ hi))
      rw [List.getD_eq_getElem _ _ (hlen ▸ hi), hrow]
    · simp [hi]

end Enc

private theorem length_cap_cells (I : Instance) : (cap I).cells.length = I.cells.length :=
  List.length_map _

private theorem cap_cells_get (I : Instance) (k : Fin (cap I).cells.length) :
    (cap I).cells.get k = ((I.cells.get (k.cast (length_cap_cells I))).1,
      min (I.cells.get (k.cast (length_cap_cells I))).2 (capN I)) := by
  rw [List.get_eq_getElem]
  simp only [cap, List.getElem_map]
  rfl

open Enc in
/-- **The encoding is faithful**: an instance is a yes-instance exactly when its encoding
is well formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  rw [DecisionProblem.min_holds, ← isYes_cap I]
  have hW : wellFormed (encoding.Univ I) := (wellFormed_iff _).mpr (Enc.wf I)
  rw [and_iff_right hW]
  have hN := capN_lt_numIdx I
  refine transfer (V := view (encoding.Univ I)) (I := cap I)
    (φ := fun i => idxPt I ⟨i.1, lt_trans i.2 hN⟩)
    (ψ := fun k => cellPt I (k.cast (length_cap_cells I))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j h
    simpa [Fin.ext_iff] using h
  · intro x
    change BRPoint x ↔ _
    rw [point_iff]
    constructor
    · rintro ⟨i, rfl, hi⟩
      exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl, i.2⟩
  · intro k k' h
    simpa [Fin.ext_iff] using h
  · intro c
    change BRCell1 c ∨ BRCell2 c ↔ _
    constructor
    · rintro (h | h)
      · obtain ⟨k, rfl, -⟩ := (cell1_iff c).mp h
        exact ⟨k.cast (length_cap_cells I).symm, rfl⟩
      · obtain ⟨k, rfl, -⟩ := (cell2_iff c).mp h
        exact ⟨k.cast (length_cap_cells I).symm, rfl⟩
    · rintro ⟨k, rfl⟩
      exact cell_cases _
  · intro k
    change BRCell1 _ ↔ _
    rw [cell1_iff, cap_cells_get]
    simp
  · intro k
    change BRCell2 _ ↔ _
    rw [cell2_iff, cap_cells_get]
    simp
  · intro k
    change (∀ h, ∀ x, BRVal _ x ↔ _) ∧ (_ → ∃ x, BRVal _ x ∧ ¬ BRPoint x)
    simp only [cap_cells_get]
    refine ⟨fun h x => ?_, fun h => ?_⟩
    · rw [val_iff]
      constructor
      · rintro ⟨k', i, hk, rfl, hi⟩
        rw [cellPt_inj] at hk
        subst hk
        rw [idxPt_inj]
        exact Fin.ext hi
      · rintro rfl
        exact ⟨_, _, rfl, rfl, rfl⟩
    · have hm : min (I.cells.get (k.cast (length_cap_cells I))).2 (capN I) = capN I :=
        le_antisymm (min_le_right _ _) h
      refine ⟨idxPt I ⟨capN I, hN⟩, (val_iff _ _).mpr ⟨_, _, rfl, rfl, hm.symm⟩, ?_⟩
      rw [point_iff]
      rintro ⟨i, hi, hlt⟩
      rw [idxPt_inj] at hi
      subst hi
      exact lt_irrefl _ hlt
  · exact shape_iff
  · intro i j
    exact distOf_idxPt _ _
  · exact tauOf_eq

/-! ### The decoding -/

namespace Dec

variable (S : FinPresentation Spec.L)

/-! The relations of a presented structure are tables of booleans, hence decidable. -/

instance : DecidablePred (BRIdx (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool brIdx ![a] = true))
instance : DecidablePred (BRPos (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool brPos ![a] = true))
instance : DecidableRel (BRLe (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool brLe ![a, b] = true))
instance : DecidablePred (BRPoint (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool brPoint ![a] = true))
instance : DecidablePred (BRRow (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool brRow ![a] = true))
instance : DecidableRel (BREntry (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool brEntry ![a, b] = true))
instance : DecidableRel (BRNeg (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool brNeg ![a, b] = true))
instance (a b : Fin S.card) : DecidablePred (BRNum a b) :=
  fun c => inferInstanceAs (Decidable (S.relBool brNum ![a, b, c] = true))
instance (a b : Fin S.card) : DecidablePred (BRDen a b) :=
  fun c => inferInstanceAs (Decidable (S.relBool brDen ![a, b, c] = true))
instance : Decidable (BRTauNeg (Fin S.card)) :=
  inferInstanceAs (Decidable (S.relBool brTauNeg ![] = true))
instance : DecidablePred (BRTauNum (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool brTauNum ![a] = true))
instance : DecidablePred (BRTauDen (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool brTauDen ![a] = true))
instance : DecidablePred (BRCell1 (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool brCell1 ![a] = true))
instance : DecidablePred (BRCell2 (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool brCell2 ![a] = true))
instance : DecidableRel (BRVal (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool brVal ![a, b] = true))

set_option synthInstance.maxSize 4096 in
instance : Decidable (WF (Fin S.card)) := by
  unfold WF
  infer_instance

/-- The distance matrix of a presented structure is square, with one row and one column
per point. -/
def ShapeOK : Prop :=
  (∀ x : Fin S.card, BRRow x ↔ BRPoint x) ∧ ∀ x y : Fin S.card, BREntry x y ↔ BRPoint x ∧ BRPoint y

instance : Decidable (ShapeOK S) := by
  unfold ShapeOK
  infer_instance

/-- The rank of a bit position, computed: the number of bit positions strictly below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => BRPos q ∧ BRLe q p ∧ q ≠ p).card

/-- The binary number written by `b` on the bit positions, computed. -/
def numB (b : Fin S.card → Prop) [DecidablePred b] : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => BRPos p ∧ b p), 2 ^ rankB S p

/-- The rational number with sign `s`, absolute value of the numerator `a` and denominator
`b`, computed. -/
def ratB (s : Bool) (a b : ℕ) : ℚ := if s then -((a : ℚ) / b) else (a : ℚ) / b

/-- The distance between two index elements, computed. -/
def distB (x y : Fin S.card) : ℚ :=
  ratB (decide (BRNeg x y)) (numB S (BRNum x y)) (numB S (BRDen x y))

/-- The threshold, computed. -/
def tauB : ℚ := ratB (decide (BRTauNeg (Fin S.card))) (numB S BRTauNum) (numB S BRTauDen)

/-- The points, in the order of the presentation. -/
def pts : List (Fin S.card) := (List.finRange S.card).filter fun x => decide (BRPoint x)

/-- The cells, in the order of the presentation. -/
def cellsL : List (Fin S.card) :=
  (List.finRange S.card).filter fun x => decide (BRCell1 x ∨ BRCell2 x)

/-- The value of a cell, as the position of its point in `pts`, or the number of points
when the value is not a point. -/
def valIdx (c : Fin S.card) : ℕ :=
  match (List.finRange S.card).find? (fun x => decide (BRVal c x)) with
  | some x => (pts S).idxOf x
  | none => (pts S).length

/-- The concrete instance read off a presented structure: its points, its distance matrix
restricted to the points, its cells with their attributes and values, and its threshold. -/
def decodeI : Instance where
  numPoints := (pts S).length
  dist := (pts S).map fun x => (pts S).map fun y => distB S x y
  cells := (cellsL S).map fun c => (if decide (BRCell1 c) then .A1 else .A2, valIdx S c)
  tau := tauB S

/-- A fixed no-instance (its threshold is not positive). -/
def junk : Instance := ⟨0, [], [], 0⟩

/-- The decoder: `none` on structures that are not well formed; on well-formed ones, the
instance read off the structure when its distance matrix is square, and the fixed
no-instance `junk` otherwise. -/
def dec : Option Instance :=
  if WF (Fin S.card) then (if ShapeOK S then some (decodeI S) else some junk) else none

variable {S}

private theorem rankB_eq (p : Fin S.card) : rankB S p = bitRank BRLe BRPos p := by
  rw [rankB, bitRank, ← Set.ncard_coe_finset]
  congr 1
  ext q
  simp

private theorem numB_eq (b : Fin S.card → Prop) [DecidablePred b] :
    numB S b = binNum BRLe BRPos b := by
  rw [numB, binNum, ← finsum_mem_coe_finset]
  have hset : ((Finset.univ.filter fun p => BRPos p ∧ b p : Finset (Fin S.card)) :
      Set (Fin S.card)) = {p | BRPos p ∧ b p} := by
    ext q
    simp
  rw [hset]
  exact finsum_mem_congr rfl fun p _ => by rw [rankB_eq]

private theorem ratB_eq (s : Prop) [Decidable s] (a b : ℕ) : ratB (decide s) a b = ratOf s a b := by
  unfold ratB ratOf
  by_cases h : s <;> simp [h]

private theorem distB_eq (x y : Fin S.card) : distB S x y = distOf (Fin S.card) x y := by
  rw [distB, distOf, ratB_eq, numB_eq, numB_eq]

private theorem tauB_eq : tauB S = tauOf (Fin S.card) := by
  rw [tauB, tauOf, ratB_eq, numB_eq, numB_eq]

private theorem junk_not_yes : ¬ IsYes junk := fun h => lt_irrefl _ h.2.1

private theorem mem_pts (x : Fin S.card) : x ∈ pts S ↔ BRPoint x := by
  simp [pts]

private theorem mem_cellsL (x : Fin S.card) : x ∈ cellsL S ↔ BRCell1 x ∨ BRCell2 x := by
  simp [cellsL]

private theorem length_cells : (decodeI S).cells.length = (cellsL S).length :=
  List.length_map _

private theorem cells_get (k : Fin (decodeI S).cells.length) :
    (decodeI S).cells.get k =
      (if decide (BRCell1 ((cellsL S).get (k.cast length_cells))) then .A1 else .A2,
        valIdx S ((cellsL S).get (k.cast length_cells))) := by
  rw [List.get_eq_getElem]
  simp only [decodeI, List.getElem_map]
  rfl

private theorem δ_decodeI (i j : Fin (pts S).length) :
    (decodeI S).δ i j = distB S ((pts S).get i) ((pts S).get j) := by
  unfold Instance.δ decodeI
  simp [List.getD_eq_getElem?_getD]

theorem dec_sound (i : Instance) (hi : i ∈ dec S) : IsYes i ↔ problem (Fin S.card) := by
  unfold dec at hi
  split_ifs at hi with hW hS
  · rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    obtain ⟨-, hdisj, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hex, huniq⟩ := hW
    have hnd : (pts S).Nodup := (List.nodup_finRange _).filter _
    have hndc : (cellsL S).Nodup := (List.nodup_finRange _).filter _
    -- the value of every cell
    have hval : ∀ c : Fin S.card, BRCell1 c ∨ BRCell2 c →
        ∃ x, BRVal c x ∧ (∀ y, BRVal c y ↔ y = x) ∧ valIdx S c = (pts S).idxOf x := by
      intro c hc
      obtain ⟨x₀, hx₀⟩ := hex c hc
      unfold valIdx
      split
      · next x hx =>
        have hcx : BRVal c x :=
          of_decide_eq_true (List.find?_some (p := fun x => decide (BRVal c x)) hx)
        exact ⟨x, hcx, fun y => ⟨fun hy => huniq c y x hy hcx, fun hy => hy ▸ hcx⟩, rfl⟩
      · next hx =>
        exact absurd (List.find?_eq_none.mp hx x₀ (List.mem_finRange _))
          (by simpa using hx₀)
    refine (transfer (V := view (Fin S.card)) (I := decodeI S) (φ := (pts S).get)
      (ψ := fun k => (cellsL S).get (k.cast length_cells))
      (List.nodup_iff_injective_get.mp hnd) (fun x => ?_)
      (fun k k' h => ?_) (fun c => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) ?_
      (fun i j => ?_) ?_).trans Iff.rfl
    · change BRPoint x ↔ _
      rw [← mem_pts, List.mem_iff_get]
      rfl
    · have := List.nodup_iff_injective_get.mp hndc h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · change BRCell1 c ∨ BRCell2 c ↔ _
      rw [← mem_cellsL, List.mem_iff_get]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k.cast length_cells.symm, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨_, rfl⟩
    · change BRCell1 _ ↔ _
      rw [cells_get]
      simp
    · change BRCell2 _ ↔ _
      rw [cells_get]
      have hc : BRCell1 ((cellsL S).get (k.cast length_cells)) ∨
          BRCell2 ((cellsL S).get (k.cast length_cells)) :=
        (mem_cellsL _).mp (List.get_mem _ _)
      by_cases h : BRCell1 ((cellsL S).get (k.cast length_cells))
      · have h2 := (hdisj ((cellsL S).get (k.cast length_cells))).2.2.2.2.2
        simp only [h, decide_true, ite_true]
        exact iff_of_false (fun h' => h2 ⟨h, h'⟩) (by simp)
      · simp only [h, decide_false]
        exact iff_of_true (hc.resolve_left h) rfl
    · rw [cells_get]
      dsimp only
      obtain ⟨x, hx, hxu, hv⟩ := hval _ ((mem_cellsL _).mp (List.get_mem _ _))
      rw [hv]
      refine ⟨fun h y => ?_, fun h => ⟨x, hx, ?_⟩⟩
      · change BRVal _ y ↔ _
        rw [hxu]
        have hget : ∀ h', (pts S).get ⟨(pts S).idxOf x, h'⟩ = x := fun h' => by
          rw [List.get_eq_getElem]
          exact List.getElem_idxOf h'
        exact ⟨fun h1 => h1.trans (hget h).symm, fun h1 => h1.trans (hget h)⟩
      · change ¬ BRPoint x
        rw [← mem_pts, ← List.idxOf_lt_length_iff]
        exact not_lt.mpr h
    · refine iff_of_true hS ⟨by simp [decodeI], fun row hrow => ?_⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hrow
      simp [decodeI]
    · change distOf (Fin S.card) ((pts S).get i) ((pts S).get j) = _
      rw [δ_decodeI i j, distB_eq]
    · exact tauB_eq.symm
  · rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact iff_of_false junk_not_yes fun h => hS h.1
  · exact absurd hi (by simp)

theorem dec_total (_ : 0 < S.card) (hW : wellFormed (Fin S.card)) : (dec S).isSome := by
  have hW' : WF (Fin S.card) := (wellFormed_iff _).mp hW
  unfold dec
  split_ifs <;> rfl

end Dec

/-- **The computable decoding** of well-formed structures into concrete instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := Dec.dec
  sound := fun _ => Dec.dec_sound
  total := fun _ => Dec.dec_total

end Spec

/-- **Proposition 17, case 2**: deciding whether a `(δ ≤ τ)`-repair exists, for the
signature `(A₁, A₂)` and the inclusion constraint `Γ_{A₁ ⊑ A₂}`, is NP-hard on well-formed
instances. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
