import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax

/-!
# The normal bound of degree constraints, on finite structures

Encoding of `Problem.Instance` (degree constraints `(X, Y, c)` over `n` variables, and a
threshold `B`; is `B ≤ DC[N_n]`?) as finite relational structures.

* The variables are universe elements (unary relation `var`).
* Each degree constraint is a universe element (unary relation `con`), linked to the variables
  of its sets `X` and `Y` by the binary relations `inX` and `inY`.
* Bit positions are universe elements (unary relation `pos`), linearly ordered by `le`. The
  numerator and denominator of the constant of a constraint are written in binary by the binary
  relations `cNum` and `cDen` (constraint, bit position); those of the threshold by the unary
  relations `bNum` and `bDen` on bit positions. A number is read by
  `DescriptiveComplexity.binNum`: the sum of `2 ^ rank` over its set bits, the rank of a
  position being the number of positions strictly below it.
-/

namespace FirstOrder

namespace Language

/-- The relational language of collections of degree constraints with a threshold. -/
fo_language normalDC with nd where
  /-- `var a`: `a` is a variable. -/
  var : 1
  /-- `con c`: `c` is a degree constraint. -/
  con : 1
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `inX c v`: the variable `v` belongs to the set `X` of the constraint `c`. -/
  inX : 2
  /-- `inY c v`: the variable `v` belongs to the set `Y` of the constraint `c`. -/
  inY : 2
  /-- `cNum c p`: bit `p` of the numerator of the constant of `c` is set. -/
  cNum : 2
  /-- `cDen c p`: bit `p` of the denominator of the constant of `c` is set. -/
  cDen : 2
  /-- `bNum p`: bit `p` of the numerator of the threshold is set. -/
  bNum : 1
  /-- `bDen p`: bit `p` of the denominator of the threshold is set. -/
  bDen : 1
  /-- `le p q`: the bit position `p` is at most the bit position `q`. -/
  le : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary: `Language.normalDC`. -/
abbrev L : Language := Language.normalDC

fo_predicates Language.normalDC nd

/-! ### The normal bound over an arbitrary finite set of variables -/

section Generic

variable (α : Type) [Fintype α] [DecidableEq α]

/-- The step function `s_W(X)`: `0` if `X ⊆ W`, and `1` otherwise. -/
def gStep (W X : Finset α) : ℝ := if X ⊆ W then 0 else 1

/-- A set function on the variables `α` is normal if it is a non-negative linear combination
of the step functions `s_W`, `W ≠ α`. -/
def GNormal (h : Finset α → ℝ) : Prop :=
  ∃ coef : Finset α → ℝ, (∀ W, 0 ≤ coef W) ∧
    ∀ X, h X = ∑ W ∈ (Finset.univ : Finset (Finset α)).filter (· ≠ Finset.univ),
      coef W * gStep α W X

/-- The normal bound over the variables `α`, for the degree constraints `(X i, Y i, c i)`
indexed by `ι`: the supremum of `h(α)` over the normal `h` with `h(Y i) - h(X i) ≤ c i` for
every `i`. -/
noncomputable def gBound {ι : Type} (X Y : ι → Finset α) (c : ι → ℝ) : EReal :=
  sSup {x : EReal | ∃ h : Finset α → ℝ, GNormal α h ∧ (∀ i, h (Y i) - h (X i) ≤ c i) ∧
    x = ((h Finset.univ : ℝ) : EReal)}

end Generic

section Transport

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
private theorem gStep_map (e : α ≃ β) (W X : Finset α) :
    gStep β (e.finsetCongr W) (e.finsetCongr X) = gStep α W X := by
  simp only [gStep, Equiv.finsetCongr_apply, Finset.map_subset_map]

omit [DecidableEq α] [DecidableEq β] in
private theorem finsetCongr_eq_univ (e : α ≃ β) (W : Finset α) :
    e.finsetCongr W = Finset.univ ↔ W = Finset.univ := by
  constructor
  · intro h
    have := congrArg e.finsetCongr.symm h
    simp only [Equiv.symm_apply_apply] at this
    rw [this, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Finset.map_univ_equiv]
  · rintro rfl
    rw [Equiv.finsetCongr_apply, Finset.map_univ_equiv]

private theorem gNormal_map (e : α ≃ β) {h : Finset α → ℝ} (hh : GNormal α h) :
    GNormal β (fun Z => h (e.finsetCongr.symm Z)) := by
  obtain ⟨coef, hpos, hsum⟩ := hh
  refine ⟨fun W => coef (e.finsetCongr.symm W), fun W => hpos _, fun Z => ?_⟩
  simp only []
  rw [hsum, Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv e.finsetCongr _ _ fun W => ?_)
  rw [Equiv.symm_apply_apply, ← gStep_map e W (e.finsetCongr.symm Z), Equiv.apply_symm_apply]
  exact if_congr (not_congr (finsetCongr_eq_univ e W).symm) rfl rfl

/-- One inclusion of the transport of the normal bound. -/
private theorem gBound_le_of_equiv (e : α ≃ β) {ι κ : Type} (X Y : ι → Finset α)
    (c : ι → ℝ) (X' Y' : κ → Finset β) (c' : κ → ℝ)
    (h2 : ∀ j, ∃ i, X' j = e.finsetCongr (X i) ∧ Y' j = e.finsetCongr (Y i) ∧ c' j = c i) :
    gBound α X Y c ≤ gBound β X' Y' c' := by
  refine sSup_le_sSup fun x ⟨h, hn, hc, hx⟩ => ⟨_, gNormal_map e hn, fun j => ?_, ?_⟩
  · obtain ⟨i, hX, hY, hc'⟩ := h2 j
    simp only [hX, hY, hc', Equiv.symm_apply_apply]
    exact hc i
  · rw [hx, ← finsetCongr_eq_univ e.symm Finset.univ |>.mpr rfl]
    simp only [Equiv.finsetCongr_symm]

/-- **Transport of the normal bound** along a renaming `e` of the variables, when the
constraints on both sides are the same up to `e` (each constraint of one side has a copy on the
other side). -/
theorem gBound_transport (e : α ≃ β) {ι κ : Type} (X Y : ι → Finset α) (c : ι → ℝ)
    (X' Y' : κ → Finset β) (c' : κ → ℝ)
    (h1 : ∀ i, ∃ j, X' j = e.finsetCongr (X i) ∧ Y' j = e.finsetCongr (Y i) ∧ c' j = c i)
    (h2 : ∀ j, ∃ i, X' j = e.finsetCongr (X i) ∧ Y' j = e.finsetCongr (Y i) ∧ c' j = c i) :
    gBound α X Y c = gBound β X' Y' c' := by
  refine le_antisymm (gBound_le_of_equiv e X Y c X' Y' c' h2)
    (gBound_le_of_equiv e.symm X' Y' c' X Y c fun i => ?_)
  obtain ⟨j, hX, hY, hc⟩ := h1 i
  refine ⟨j, ?_, ?_, hc.symm⟩
  · rw [hX, ← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]
  · rw [hY, ← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]

end Transport

/-! ### The normal bound of a structure -/

section Semantics

variable (A : Type) [L.Structure A]

/-- The variables of a structure: the elements marked by `var`. -/
abbrev VarT : Type := {a : A // NDVar a}

/-- The degree constraints of a structure: the elements marked by `con`. -/
abbrev ConT : Type := {a : A // NDCon a}

variable {A}

/-- The number written in binary by the set `b` of bit positions, the place value of a
position being `2 ^ r` with `r` the number of positions strictly below it. -/
noncomputable def numOf (b : A → Prop) : ℕ := binNum NDLe NDPos b

/-- The constant of the degree constraint `c`: the quotient of its numerator by its
denominator. -/
noncomputable def cOf (c : A) : ℝ := (numOf (NDCNum c) : ℝ) / (numOf (NDCDen c) : ℝ)

/-- The threshold of a structure: the quotient of its numerator by its denominator. -/
noncomputable def thresholdOf (A : Type) [L.Structure A] : ℝ :=
  (numOf (NDBNum (A := A)) : ℝ) / (numOf (NDBDen (A := A)) : ℝ)

variable (A)

open Classical in
/-- The normal bound of a finite structure: the normal bound over its variables, for the
constraints `(X_c, Y_c, c_c)` of its constraint elements `c`, where `X_c` (resp. `Y_c`) is the
set of variables `v` with `inX c v` (resp. `inY c v`). -/
noncomputable def boundOf [Finite A] : EReal :=
  letI := Fintype.ofFinite (VarT A)
  gBound (VarT A) (fun c : ConT A => Finset.univ.filter fun v : VarT A => NDInX c.1 v.1)
    (fun c : ConT A => Finset.univ.filter fun v : VarT A => NDInY c.1 v.1) (fun c => cOf c.1)

/-- A finite structure is a yes-instance if every constraint `c` has `X_c ⊆ Y_c` (as sets of
variables) and a nonzero denominator, the threshold has a nonzero denominator, and the
threshold is at most the normal bound. -/
def YesOf [Finite A] : Prop :=
  (∀ c : ConT A, (∀ v : VarT A, NDInX c.1 v.1 → NDInY c.1 v.1) ∧ numOf (NDCDen c.1) ≠ 0) ∧
    numOf (NDBDen (A := A)) ≠ 0 ∧ ((thresholdOf A : ℝ) : EReal) ≤ boundOf A

/-- The yes-instances: finite structures satisfying `YesOf`. -/
def Holds : Prop := ∃ _ : Finite A, YesOf A

end Semantics

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B]

private theorem numOf_map (e : A ≃[L] B) {bA : A → Prop} {bB : B → Prop}
    (h : ∀ a, bA a ↔ bB (e a)) : numOf bA = numOf bB :=
  binNum_equiv e.toEquiv (fun a a' => relMap_equiv₂ e ndLe a a')
    (fun a => relMap_equiv₁ e ndPos a) h

private theorem cOf_map (e : A ≃[L] B) (c : A) : cOf c = cOf (e c) := by
  unfold cOf
  rw [numOf_map e (bA := NDCNum c) (bB := NDCNum (e c)) fun a => relMap_equiv₂ e ndCNum c a,
    numOf_map e (bA := NDCDen c) (bB := NDCDen (e c)) fun a => relMap_equiv₂ e ndCDen c a]

/-- The variables of isomorphic structures, matched by the isomorphism. -/
private def varEquiv (e : A ≃[L] B) : VarT A ≃ VarT B :=
  e.toEquiv.subtypeEquiv fun a => relMap_equiv₁ e ndVar a

private theorem boundOf_map [Finite A] [Finite B] (e : A ≃[L] B) :
    boundOf A = boundOf B := by
  classical
  unfold boundOf
  have key : ∀ (iA : Fintype (VarT A)) (iB : Fintype (VarT B)) (c : A) (R : L.Relations 2),
      (∀ x y : A, RelMap R ![x, y] ↔ RelMap R ![e x, e y]) →
      (Finset.univ.filter fun v : VarT B => RelMap R ![e c, v.1]) =
        (varEquiv e).finsetCongr (Finset.univ.filter fun v : VarT A => RelMap R ![c, v.1]) := by
    intro iA iB c R hR
    ext v
    obtain ⟨v, rfl⟩ := (varEquiv e).surjective v
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact (hR c v.1).symm
  let iA := Fintype.ofFinite (VarT A)
  let iB := Fintype.ofFinite (VarT B)
  apply gBound_transport (varEquiv e)
  · intro c
    refine ⟨⟨e c.1, (relMap_equiv₁ e ndCon c.1).mp c.2⟩, ?_, ?_, (cOf_map e c.1).symm⟩
    · exact key _ _ c.1 ndInX (relMap_equiv₂ e ndInX)
    · exact key _ _ c.1 ndInY (relMap_equiv₂ e ndInY)
  · intro c
    refine ⟨⟨e.symm c.1, (relMap_equiv₁ e ndCon _).mpr (by rw [e.apply_symm_apply]; exact c.2)⟩,
      ?_, ?_, ?_⟩
    · have h := key iA iB (e.symm c.1) ndInX (relMap_equiv₂ e ndInX)
      rw [e.apply_symm_apply] at h
      exact h
    · have h := key iA iB (e.symm c.1) ndInY (relMap_equiv₂ e ndInY)
      rw [e.apply_symm_apply] at h
      exact h
    · rw [cOf_map e]
      simp

private theorem yesOf_map [Finite A] [Finite B] (e : A ≃[L] B) : YesOf A ↔ YesOf B := by
  unfold YesOf thresholdOf
  rw [boundOf_map e, numOf_map e (bA := NDBDen) (bB := NDBDen) fun a => relMap_equiv₁ e ndBDen a,
    numOf_map e (bA := NDBNum) (bB := NDBNum) fun a => relMap_equiv₁ e ndBNum a]
  refine and_congr ?_ Iff.rfl
  have hc : ∀ c : A, ((∀ v : VarT A, NDInX c v.1 → NDInY c v.1) ∧ numOf (NDCDen c) ≠ 0) ↔
      ((∀ v : VarT B, NDInX (e c) v.1 → NDInY (e c) v.1) ∧ numOf (NDCDen (e c)) ≠ 0) := by
    intro c
    rw [numOf_map e (bA := NDCDen c) (bB := NDCDen (e c)) fun a => relMap_equiv₂ e ndCDen c a]
    refine and_congr ?_ Iff.rfl
    refine (varEquiv e).forall_congr fun v => ?_
    exact imp_congr (relMap_equiv₂ e ndInX c v.1) (relMap_equiv₂ e ndInY c v.1)
  refine (Equiv.subtypeEquiv e.toEquiv fun a => relMap_equiv₁ e ndCon a).forall_congr
    fun c => hc c.1

theorem holds_map (e : A ≃[L] B) : Holds A ↔ Holds B := by
  constructor
  · rintro ⟨hA, h⟩
    have : Finite B := e.toEquiv.finite_iff.mp hA
    exact ⟨this, (yesOf_map e).mp h⟩
  · rintro ⟨hB, h⟩
    have : Finite A := e.toEquiv.finite_iff.mpr hB
    exact ⟨this, (yesOf_map e).mpr h⟩

end Iso

/-- **The problem**, on finite structures: every constraint `c` has `X_c ⊆ Y_c` and a nonzero
denominator, the threshold has a nonzero denominator, and the threshold is at most the normal
bound of the structure. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => holds_map e

/-! ### Structures presenting a concrete instance -/

/-- `Problem.normalBound` is the generic normal bound over `Fin n`, the constraints indexed by
their positions in the list. -/
theorem normalBound_eq (n : ℕ) (DC : List (Problem.DegreeConstraint n)) :
    Problem.normalBound n DC =
      gBound (Fin n) (fun j : Fin DC.length => (DC.get j).X) (fun j => (DC.get j).Y)
        (fun j => (DC.get j).c) := by
  unfold Problem.normalBound gBound
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun h => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [List.forall_mem_iff_getElem]
  simp only [Problem.SatisfiesDC, List.get_eq_getElem]
  exact ⟨fun H j => H j.1 j.2, fun H i hi => H ⟨i, hi⟩⟩

/-- A structure presents the concrete instance `I` when its variables are listed without
repetition by `f`, its constraints are listed by `g`, and the sets, numbers and threshold read
off the structure are those of `I`. -/
structure Presents (I : Problem.Instance) (A : Type) [L.Structure A] where
  /-- The listing of the variables. -/
  f : Fin I.n → A
  /-- The listing of the constraints. -/
  g : Fin I.DC.length → A
  f_injective : Function.Injective f
  var_f : ∀ v, NDVar (f v)
  f_surj : ∀ a, NDVar a → ∃ v, f v = a
  con_g : ∀ j, NDCon (g j)
  g_surj : ∀ a, NDCon a → ∃ j, g j = a
  inX : ∀ j v, NDInX (g j) (f v) ↔ v ∈ (I.DC.get j).X
  inY : ∀ j v, NDInY (g j) (f v) ↔ v ∈ (I.DC.get j).Y
  cNum : ∀ j, numOf (NDCNum (g j)) = (I.DC.get j).cNum
  cDen : ∀ j, numOf (NDCDen (g j)) = (I.DC.get j).cDen
  bNum : numOf (NDBNum (A := A)) = I.bNum
  bDen : numOf (NDBDen (A := A)) = I.bDen

namespace Presents

variable {I : Problem.Instance} {A : Type} [L.Structure A] (m : Presents I A)

/-- The variables of `I` and those of the structure, matched by the listing. -/
noncomputable def varEquiv : Fin I.n ≃ VarT A :=
  Equiv.ofBijective (fun v => ⟨m.f v, m.var_f v⟩)
    ⟨fun v w h => m.f_injective (congrArg Subtype.val h), fun a => by
      obtain ⟨v, hv⟩ := m.f_surj a.1 a.2
      exact ⟨v, Subtype.ext hv⟩⟩

@[simp] theorem varEquiv_apply (v : Fin I.n) : (m.varEquiv v).1 = m.f v := rfl

private theorem wf_iff (j : Fin I.DC.length) :
    (I.DC.get j).WellFormed ↔
      (∀ v : VarT A, NDInX (m.g j) v.1 → NDInY (m.g j) v.1) ∧ numOf (NDCDen (m.g j)) ≠ 0 := by
  unfold Problem.DegreeConstraint.WellFormed
  rw [m.cDen j]
  refine and_congr ?_ Iff.rfl
  rw [Finset.subset_iff, ← m.varEquiv.forall_congr_right]
  simp only [varEquiv_apply, m.inX, m.inY]

include m in
theorem bound_eq [Finite A] : Problem.normalBound I.n I.DC = boundOf A := by
  classical
  rw [normalBound_eq]
  unfold boundOf
  let iA := Fintype.ofFinite (VarT A)
  have key : ∀ (iA : Fintype (VarT A)) (R : L.Relations 2) (j : Fin I.DC.length)
      (Z : Finset (Fin I.n)), (∀ v, RelMap R ![m.g j, m.f v] ↔ v ∈ Z) →
      (Finset.univ.filter fun v : VarT A => RelMap R ![m.g j, v.1]) = m.varEquiv.finsetCongr Z := by
    intro iA R j Z hZ
    ext v
    obtain ⟨v, rfl⟩ := m.varEquiv.surjective v
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.symm_apply_apply, varEquiv_apply]
    exact hZ v
  have hc : ∀ j, cOf (m.g j) = (I.DC.get j).c := fun j => by
    rw [cOf, m.cNum, m.cDen]
    rfl
  apply gBound_transport m.varEquiv
  · intro j
    exact ⟨⟨m.g j, m.con_g j⟩, key iA ndInX j _ (m.inX j), key iA ndInY j _ (m.inY j), hc j⟩
  · intro c
    obtain ⟨j, hj⟩ := m.g_surj c.1 c.2
    obtain ⟨c, hc'⟩ := c
    subst hj
    exact ⟨j, key iA ndInX j _ (m.inX j), key iA ndInY j _ (m.inY j), hc j⟩

include m in
/-- **A presenting structure decides the instance**: it is a yes-instance of `problem`
exactly when `I` is a yes-instance. -/
theorem isYes_iff [Finite A] : Problem.IsYes I ↔ problem A := by
  change _ ↔ Holds A
  have hH : Holds A ↔ YesOf A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩
  rw [hH]
  unfold Problem.IsYes YesOf thresholdOf
  rw [m.bNum, m.bDen, m.bound_eq]
  refine and_congr ?_ Iff.rfl
  rw [List.forall_mem_iff_getElem]
  constructor
  · intro H c
    obtain ⟨j, hj⟩ := m.g_surj c.1 c.2
    have := (m.wf_iff j).mp (by simpa [List.get_eq_getElem] using H j.1 j.2)
    rw [hj] at this
    exact this
  · intro H i hi
    have := (m.wf_iff ⟨i, hi⟩).mpr (H ⟨m.g ⟨i, hi⟩, m.con_g _⟩)
    simpa [List.get_eq_getElem] using this

end Presents

/-! ### The encoding -/

/-- The universe of the encoding of an instance `I`: its variables, its degree constraints, and
`Problem.size I` bit positions. -/
abbrev EUniv (I : Problem.Instance) : Type :=
  Fin I.n ⊕ Fin I.DC.length ⊕ Fin (Problem.size I)

/-- The encoder: variables are marked `var`, constraints `con`, bit positions `pos`; `inX` and
`inY` link a constraint to the variables of its sets `X` and `Y`; `cNum`, `cDen`, `bNum` and
`bDen` mark the positions `p` where bit `p` (`Nat.testBit`) of the corresponding number is set;
`le` is the order of the bit positions by index. -/
def encRel (I : Problem.Instance) {k : ℕ} (R : L.Relations k) : (Fin k → EUniv I) → Bool :=
  match k, R with
  | _, .var => fun x =>
    match x 0 with
    | .inl _ => true
    | _ => false
  | _, .con => fun x =>
    match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .pos => fun x =>
    match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .inX => fun x =>
    match x 0, x 1 with
    | .inr (.inl j), .inl v => decide (v ∈ (I.DC.get j).X)
    | _, _ => false
  | _, .inY => fun x =>
    match x 0, x 1 with
    | .inr (.inl j), .inl v => decide (v ∈ (I.DC.get j).Y)
    | _, _ => false
  | _, .cNum => fun x =>
    match x 0, x 1 with
    | .inr (.inl j), .inr (.inr p) => (I.DC.get j).cNum.testBit p
    | _, _ => false
  | _, .cDen => fun x =>
    match x 0, x 1 with
    | .inr (.inl j), .inr (.inr p) => (I.DC.get j).cDen.testBit p
    | _, _ => false
  | _, .bNum => fun x =>
    match x 0 with
    | .inr (.inr p) => I.bNum.testBit p
    | _ => false
  | _, .bDen => fun x =>
    match x 0 with
    | .inr (.inr p) => I.bDen.testBit p
    | _ => false
  | _, .le => fun x =>
    match x 0, x 1 with
    | .inr (.inr p), .inr (.inr q) => decide (p ≤ q)
    | _, _ => false

private theorem one_le_size {n : ℕ} (d : Problem.DegreeConstraint n) : 1 ≤ d.size := by
  unfold Problem.DegreeConstraint.size Problem.bitLength
  have := le_max_left 1 (Nat.log 2 d.cNum + 1)
  omega

private theorem length_le_sum {n : ℕ} (DC : List (Problem.DegreeConstraint n)) :
    DC.length ≤ (DC.map Problem.DegreeConstraint.size).sum := by
  induction DC with
  | nil => simp
  | cons d DC ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := one_le_size d
    omega

/-- **The encoding** of instances: the universe has one element per variable, one per degree
constraint and one per unit of `Problem.size`, the latter being the bit positions. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := EUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 3) fun I => by
    have h := length_le_sum I.DC
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    unfold Problem.size at *
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Well-formedness -/

/-- Well-formedness, as a first-order sentence: every element is exactly one of a variable, a
constraint and a bit position; `inX` and `inY` relate constraints to variables; `cNum` and
`cDen` relate constraints to bit positions; `bNum` and `bDen` hold of bit positions only; and
`le` is a linear order on the bit positions, relating nothing else. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ x, (ndVar(x) ∨ ndCon(x) ∨ ndPos(x)) ∧ ¬ (ndVar(x) ∧ ndCon(x)) ∧
        ¬ (ndVar(x) ∧ ndPos(x)) ∧ ¬ (ndCon(x) ∧ ndPos(x))) ∧
    (∀ x y, ndInX(x, y) → ndCon(x) ∧ ndVar(y)) ∧
    (∀ x y, ndInY(x, y) → ndCon(x) ∧ ndVar(y)) ∧
    (∀ x y, ndCNum(x, y) → ndCon(x) ∧ ndPos(y)) ∧
    (∀ x y, ndCDen(x, y) → ndCon(x) ∧ ndPos(y)) ∧
    (∀ x, ndBNum(x) → ndPos(x)) ∧
    (∀ x, ndBDen(x) → ndPos(x)) ∧
    (∀ x y, ndLe(x, y) → ndPos(x) ∧ ndPos(y)) ∧
    (∀ x, ndPos(x) → ndLe(x, x)) ∧
    (∀ x y z, ndLe(x, y) ∧ ndLe(y, z) → ndLe(x, z)) ∧
    (∀ x y, ndLe(x, y) ∧ ndLe(y, x) → x ≐ y) ∧
    (∀ x y, ndPos(x) ∧ ndPos(y) → ndLe(x, y) ∨ ndLe(y, x))

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- The meaning of `wfSentence`. -/
def WF (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, (NDVar x ∨ NDCon x ∨ NDPos x) ∧ ¬ (NDVar x ∧ NDCon x) ∧
        ¬ (NDVar x ∧ NDPos x) ∧ ¬ (NDCon x ∧ NDPos x)) ∧
    (∀ x y : A, NDInX x y → NDCon x ∧ NDVar y) ∧
    (∀ x y : A, NDInY x y → NDCon x ∧ NDVar y) ∧
    (∀ x y : A, NDCNum x y → NDCon x ∧ NDPos y) ∧
    (∀ x y : A, NDCDen x y → NDCon x ∧ NDPos y) ∧
    (∀ x : A, NDBNum x → NDPos x) ∧
    (∀ x : A, NDBDen x → NDPos x) ∧
    (∀ x y : A, NDLe x y → NDPos x ∧ NDPos y) ∧
    (∀ x : A, NDPos x → NDLe x x) ∧
    (∀ x y z : A, NDLe x y ∧ NDLe y z → NDLe x z) ∧
    (∀ x y : A, NDLe x y ∧ NDLe y x → x = y) ∧
    (∀ x y : A, NDPos x ∧ NDPos y → NDLe x y ∨ NDLe y x)

private theorem cons_two {A : Type} (a b c : A) (v : Fin 0 → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c v)) : Fin 3 → A) 2 = c := rfl

theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, WF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    NDVar, NDCon, NDPos, NDInX, NDInY, NDCNum, NDCDen, NDBNum, NDBDen, NDLe,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons_two]

/-! ### Encoded instances -/

section Encoded

variable (I : Problem.Instance)

/-- The element of the encoding of `I` carrying the variable `v`. -/
def varPt (v : Fin I.n) : encoding.Univ I := Sum.inl v

/-- The element of the encoding of `I` carrying the `j`-th degree constraint. -/
def conPt (j : Fin I.DC.length) : encoding.Univ I := Sum.inr (Sum.inl j)

/-- The element of the encoding of `I` carrying the bit position `p`. -/
def posPt (p : Fin (Problem.size I)) : encoding.Univ I := Sum.inr (Sum.inr p)

variable {I}

theorem pt_cases (q : encoding.Univ I) :
    (∃ v, q = varPt I v) ∨ (∃ j, q = conPt I j) ∨ ∃ p, q = posPt I p := by
  rcases q with v | j | p
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

theorem relMap_enc {k : ℕ} (R : L.Relations k) (x : Fin k → encoding.Univ I) :
    RelMap R x ↔ encRel I R x = true := Iff.rfl

@[simp] theorem encoding_relBool {k : ℕ} (R : L.Relations k) (x : Fin k → encoding.Univ I) :
    encoding.relBool I R x = encRel I R x := rfl

private theorem posEnum : BinEnum (NDLe (A := encoding.Univ I)) NDPos (posPt I) where
  injective := fun _ _ h => Sum.inr_injective (Sum.inr_injective h)
  posn_iff := fun q => by
    rcases pt_cases q with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
    · simp [NDPos, varPt, posPt, encRel]
    · refine iff_of_false (by simp [NDPos, conPt, encRel]) ?_
      rintro ⟨p, h⟩
      cases h
    · exact iff_of_true (by simp [NDPos, posPt, encRel]) ⟨p, rfl⟩
  le_iff := fun p p' => by simp [NDLe, posPt, encRel]

private theorem lt_two_pow_of_bitLength_le {m N : ℕ} (h : Problem.bitLength m ≤ N) :
    m < 2 ^ N :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) m)
    (Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_right _ _) h))

private theorem size_get_le (j : Fin I.DC.length) :
    (I.DC.get j).size ≤ Problem.size I := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.DegreeConstraint.size)
    (List.get_mem I.DC j))
  unfold Problem.size
  omega

variable (I) in
/-- The encoding of `I` presents `I`, its variables and constraints being listed by `varPt`
and `conPt`. -/
def presents : Presents I (encoding.Univ I) where
  f := varPt I
  g := conPt I
  f_injective := fun _ _ h => Sum.inl_injective h
  var_f := fun v => by simp [NDVar, varPt, encRel]
  f_surj := fun a ha => by
    rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨v, rfl⟩
    · simp [NDVar, conPt, encRel] at ha
    · simp [NDVar, posPt, encRel] at ha
  con_g := fun j => by simp [NDCon, conPt, encRel]
  g_surj := fun a ha => by
    rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
    · simp [NDCon, varPt, encRel] at ha
    · exact ⟨j, rfl⟩
    · simp [NDCon, posPt, encRel] at ha
  inX := fun j v => by simp [NDInX, conPt, varPt, encRel]
  inY := fun j v => by simp [NDInY, conPt, varPt, encRel]
  cNum := fun j => posEnum.binNum_eq_of_testBit _
    (lt_two_pow_of_bitLength_le (le_trans (by unfold Problem.DegreeConstraint.size; omega)
      (size_get_le j))) _ fun p => by simp [NDCNum, conPt, posPt, encRel]
  cDen := fun j => posEnum.binNum_eq_of_testBit _
    (lt_two_pow_of_bitLength_le (le_trans (by unfold Problem.DegreeConstraint.size; omega)
      (size_get_le j))) _ fun p => by simp [NDCDen, conPt, posPt, encRel]
  bNum := posEnum.binNum_eq_of_testBit _
    (lt_two_pow_of_bitLength_le (by unfold Problem.size; omega)) _
    fun p => by simp [NDBNum, posPt, encRel]
  bDen := posEnum.binNum_eq_of_testBit _
    (lt_two_pow_of_bitLength_le (by unfold Problem.size; omega)) _
    fun p => by simp [NDBDen, posPt, encRel]

variable (I) in
/-- Encoded instances are well formed. -/
theorem wf_encoding : WF (encoding.Univ I) := by
  unfold WF
  simp only [NDVar, NDCon, NDPos, NDInX, NDInY, NDCNum, NDCDen, NDBNum, NDBDen, NDLe, relMap_enc]
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_,
    fun x => ?_, fun x y => ?_, fun x => ?_, fun x y z => ?_, fun x y => ?_, fun x y => ?_⟩
  all_goals rcases pt_cases x with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals try rcases pt_cases y with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals try rcases pt_cases z with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals simp [varPt, conPt, posPt, encRel]
  · exact le_trans
  · exact fun h1 h2 => by rw [le_antisymm h1 h2]
  · exact le_total _ _

end Encoded

/-- **Faithfulness**: an instance is a yes-instance exactly when its encoding is well formed
and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun I =>
  ((presents I).isYes_iff).trans
    ⟨fun h => ⟨realize_wfSentence.mpr (wf_encoding I), h⟩, And.right⟩

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- A unary relation of a presentation, as a computation. -/
def rel1 (R : L.Relations 1) (a : Fin S.card) : Bool := S.relBool R ![a]

/-- A binary relation of a presentation, as a computation. -/
def rel2 (R : L.Relations 2) (a b : Fin S.card) : Bool := S.relBool R ![a, b]

/-- The variables of a presentation, in increasing order. -/
def vars : List (Fin S.card) := (List.finRange S.card).filter (rel1 S ndVar)

/-- The degree constraints of a presentation, in increasing order. -/
def cons : List (Fin S.card) := (List.finRange S.card).filter (rel1 S ndCon)

/-- The rank of a bit position: the number of positions strictly below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => rel1 S ndPos q = true ∧ rel2 S ndLe q p = true ∧ q ≠ p).card

/-- The number written in binary by the set `b` of bit positions: `∑ 2 ^ rank`. -/
def numB (b : Fin S.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => rel1 S ndPos p = true ∧ b p = true), 2 ^ rankB S p

/-- The degree constraint carried by the element `c`, its variables being numbered by their
position in `vars S`. -/
def decodeCon (c : Fin S.card) : Problem.DegreeConstraint (vars S).length where
  X := Finset.univ.filter fun v => rel2 S ndInX c ((vars S).get v) = true
  Y := Finset.univ.filter fun v => rel2 S ndInY c ((vars S).get v) = true
  cNum := numB S (rel2 S ndCNum c)
  cDen := numB S (rel2 S ndCDen c)

/-- The instance read off a presentation: its variables, its degree constraints, and its
threshold. -/
def decodeInst : Problem.Instance where
  n := (vars S).length
  DC := (cons S).map (decodeCon S)
  bNum := numB S (rel1 S ndBNum)
  bDen := numB S (rel1 S ndBDen)

/-- **The decoder**: every presentation decodes to the instance read off it. -/
def decode : Option Problem.Instance := some (decodeInst S)

private theorem numB_eq (b : Fin S.card → Bool) :
    numB S b = numOf (fun p : Fin S.card => b p = true) := by
  classical
  unfold numB numOf binNum
  rw [show {p : Fin S.card | NDPos p ∧ b p = true} =
      ↑(Finset.univ.filter fun p => rel1 S ndPos p = true ∧ b p = true) by
    ext p; rw [Finset.coe_filter]; simp [NDPos, rel1], finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold rankB bitRank
  rw [show {q : Fin S.card | NDPos q ∧ NDLe q p ∧ q ≠ p} =
      ↑(Finset.univ.filter fun q => rel1 S ndPos q = true ∧ rel2 S ndLe q p = true ∧ q ≠ p) by
    ext q; rw [Finset.coe_filter]; simp [NDPos, NDLe, rel1, rel2], Set.ncard_coe_finset]

private theorem mem_vars {a : Fin S.card} : a ∈ vars S ↔ NDVar a := by
  simp [vars, rel1, NDVar]

private theorem mem_cons {a : Fin S.card} : a ∈ cons S ↔ NDCon a := by
  simp [cons, rel1, NDCon]

private theorem length_DC : (decodeInst S).DC.length = (cons S).length := by
  simp [decodeInst]

private theorem get_DC (j : Fin (decodeInst S).DC.length) :
    (decodeInst S).DC.get j = decodeCon S ((cons S).get (j.cast (length_DC S))) := by
  exact List.getElem_map _

/-- A presentation presents the instance read off it. -/
def presentsDecode : Presents (decodeInst S) (Fin S.card) where
  f := (vars S).get
  g := fun j => (cons S).get (j.cast (length_DC S))
  f_injective := List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _)
  var_f := fun v => (mem_vars S).mp (List.get_mem _ _)
  f_surj := fun a ha => by
    obtain ⟨v, hv⟩ := List.mem_iff_get.mp ((mem_vars S).mpr ha)
    exact ⟨v, hv⟩
  con_g := fun j => (mem_cons S).mp (List.get_mem _ _)
  g_surj := fun a ha => by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((mem_cons S).mpr ha)
    exact ⟨j.cast (length_DC S).symm, by simpa using hj⟩
  inX := fun j v => by
    rw [get_DC]
    exact (Finset.mem_filter (s := (Finset.univ : Finset (Fin (vars S).length)))
      (p := fun v => rel2 S ndInX ((cons S).get (j.cast (length_DC S))) ((vars S).get v) = true)
      (a := v)).trans (and_iff_right (Finset.mem_univ _)) |>.symm
  inY := fun j v => by
    rw [get_DC]
    exact (Finset.mem_filter (s := (Finset.univ : Finset (Fin (vars S).length)))
      (p := fun v => rel2 S ndInY ((cons S).get (j.cast (length_DC S))) ((vars S).get v) = true)
      (a := v)).trans (and_iff_right (Finset.mem_univ _)) |>.symm
  cNum := fun j => by
    rw [get_DC]
    simp only [decodeCon, numB_eq]
    rfl
  cDen := fun j => by
    rw [get_DC]
    simp only [decodeCon, numB_eq]
    rfl
  bNum := by
    simp only [decodeInst, numB_eq]
    rfl
  bDen := by
    simp only [decodeInst, numB_eq]
    rfl

theorem decode_sound (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes i ↔ problem (Fin S.card) := by
  rw [decode, Option.mem_def, Option.some.injEq] at hi
  subst hi
  exact (presentsDecode S).isYes_iff

end Decoder

/-- **The decoding** of structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := fun _ _ _ => rfl

end Spec

/-- The result (Theorem 1.4): computing the normal bound `DC[N_n]` is NP-hard, stated as the
NP-hardness of its decision version on well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
