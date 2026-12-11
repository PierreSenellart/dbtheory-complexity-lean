import Problem
import DescriptiveComplexity

/-!
# Membership in `Δ(DC)`, on finite structures

The problem of `Problem.lean` (is `δ̂ ∉ Δ(DC)`?) and its promise (`λ δ̂ ∈ Δ(DC)` for
some `λ > 1`), stated on finite structures of the relational vocabulary `Spec.L`,
together with an encoding of the concrete instances `Problem.Instance`, its faithfulness,
and a computable decoding of structures back into concrete instances.

A structure has three sorts of elements: *variables* (`var`), *entries* (`entry`, one per
degree constraint of `DC`, carrying its coordinate of `δ̂`) and *bit positions* (`posn`).
The sets `X` and `Y` of an entry are the binary relations `inX` and `inY` from the entry to
the variables. The three numbers of an entry (the bound `2^c`, the numerator and the
denominator of its coordinate of `δ̂`) are written in binary: `bitC e p`, `bitN e p` and
`bitD e p` say that the corresponding number of `e` has bit `1` at position `p`, the place
value of a position being `2 ^ r` where `r` is the number of positions strictly below it
in the order `le` (the library's `DescriptiveComplexity.binNum`).

See `Spec.NOTES.md` for the choices made in the encoding.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ### The vocabulary -/

/-- The relational vocabulary of degree-constraint instances. -/
fo_language L with dc where
  /-- `var v`: `v` is a variable of `[n]`. -/
  var : 1
  /-- `entry e`: `e` is a degree constraint of `DC`, with its coordinate of `δ̂`. -/
  entry : 1
  /-- `posn p`: `p` is a bit position. -/
  posn : 1
  /-- `le a b`: the order carrying the place values of the bit positions. -/
  le : 2
  /-- `inX e v`: the variable `v` is in the set `X` of the degree constraint `e`. -/
  inX : 2
  /-- `inY e v`: the variable `v` is in the set `Y` of the degree constraint `e`. -/
  inY : 2
  /-- `bitC e p`: the bound `2^c` of the degree constraint `e` has bit `1` at position `p`. -/
  bitC : 2
  /-- `bitN e p`: the numerator of the coordinate of `δ̂` at `e` has bit `1` at
  position `p`. -/
  bitN : 2
  /-- `bitD e p`: the denominator of the coordinate of `δ̂` at `e` has bit `1` at
  position `p`. -/
  bitD : 2

fo_predicates Spec.L dc

/-! ### The problem and the promise on structures -/

section Semantics

variable {A : Type} [Spec.L.Structure A]

/-- The bound `2^c` of an entry, read in binary. -/
noncomputable def boundOf (a : A) : ℕ := binNum DCLe DCPosn (DCBitC a)

/-- The numerator of the coordinate of `δ̂` at an entry, read in binary. -/
noncomputable def numOf (a : A) : ℕ := binNum DCLe DCPosn (DCBitN a)

/-- The denominator of the coordinate of `δ̂` at an entry, read in binary. -/
noncomputable def denOf (a : A) : ℕ := binNum DCLe DCPosn (DCBitD a)

/-- The coordinate of `δ̂` at an entry: numerator over denominator, as a real number. -/
noncomputable def deltaOf (a : A) : ℝ := (numOf a : ℝ) / (denOf a : ℝ)

variable (A)

/-- Well-formedness of the instance a structure carries (the analogue of
`Problem.WellFormed`): every entry has `X ⊆ Y` (among the variables), a bound `2^c ≥ 1` and
a positive denominator; and two distinct entries never carry the same degree constraint,
that is the same `X`, the same `Y` (among the variables) and the same bound. -/
def SWellFormed : Prop :=
  (∀ a : A, DCEntry a →
    (∀ v : A, DCVar v → DCInX a v → DCInY a v) ∧ 1 ≤ boundOf a ∧ 1 ≤ denOf a) ∧
  ∀ a b : A, DCEntry a → DCEntry b →
    (∀ v : A, DCVar v → (DCInX a v ↔ DCInX b v)) →
    (∀ v : A, DCVar v → (DCInY a v ↔ DCInY b v)) →
    boundOf a = boundOf b → a = b

/-- The region `Δ(DC)`, on a structure: a vector `δ`, indexed by the entries, is in it when
it is nonnegative on the entries and, for every set `V` of variables missing at least one
variable, the sum of `δ` over the entries `e` with `X_e ⊆ V` and `Y_e ⊈ V` is at least `1`. -/
def SDelta (δ : A → ℝ) : Prop :=
  (∀ a : A, DCEntry a → 0 ≤ δ a) ∧
  ∀ V : A → Prop, (∀ v, V v → DCVar v) → (∃ v, DCVar v ∧ ¬ V v) →
    1 ≤ ∑ᶠ a ∈ {a : A | DCEntry a ∧ (∀ v, DCVar v → DCInX a v → V v) ∧
        ¬ ∀ v, DCVar v → DCInY a v → V v}, δ a

/-- Yes-instances on structures: well-formed, with `δ̂ ∉ Δ(DC)`. -/
def SIsYes : Prop := SWellFormed A ∧ ¬ SDelta A deltaOf

/-- The promise on structures: `λ δ̂ ∈ Δ(DC)` for some real `λ > 1`. -/
def SPromise : Prop := ∃ lam : ℝ, 1 < lam ∧ SDelta A (fun a => lam * deltaOf a)

end Semantics

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]

private theorem iso_facts (e : A ≃[Spec.L] B) :
    (∀ a, DCVar a ↔ DCVar (e a)) ∧ (∀ a, DCEntry a ↔ DCEntry (e a)) ∧
    (∀ a b, DCInX a b ↔ DCInX (e a) (e b)) ∧ (∀ a b, DCInY a b ↔ DCInY (e a) (e b)) ∧
    (∀ a, boundOf a = boundOf (e a)) ∧ (∀ a, denOf a = denOf (e a)) ∧
    (∀ a, deltaOf a = deltaOf (e a)) := by
  have hle : ∀ a a' : A, DCLe a a' ↔ DCLe (e a) (e a') := fun a a' =>
    relMap_equiv₂ e dcLe a a'
  have hposn : ∀ a : A, DCPosn a ↔ DCPosn (e a) := fun a => relMap_equiv₁ e dcPosn a
  have hnum : ∀ a : A, numOf a = numOf (e a) := fun a =>
    binNum_equiv e.toEquiv hle hposn fun b => relMap_equiv₂ e dcBitN a b
  have hden : ∀ a : A, denOf a = denOf (e a) := fun a =>
    binNum_equiv e.toEquiv hle hposn fun b => relMap_equiv₂ e dcBitD a b
  refine ⟨fun a => relMap_equiv₁ e dcVar a, fun a => relMap_equiv₁ e dcEntry a,
    fun a b => relMap_equiv₂ e dcInX a b, fun a b => relMap_equiv₂ e dcInY a b,
    fun a => binNum_equiv e.toEquiv hle hposn fun b => relMap_equiv₂ e dcBitC a b,
    hden, fun a => ?_⟩
  simp only [deltaOf, hnum a, hden a]

private theorem swf_of_iso (e : A ≃[Spec.L] B) (h : SWellFormed A) : SWellFormed B := by
  obtain ⟨hv, he, hx, hy, hb, hd, -⟩ := iso_facts e
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun b hb' => ?_, fun b b' hb1 hb2 hX hY hB => ?_⟩
  · obtain ⟨a, rfl⟩ := e.toEquiv.surjective b
    obtain ⟨hxy, hbd, hdn⟩ := h1 a ((he a).mpr hb')
    refine ⟨fun v hv' hxv => ?_, (hb a) ▸ hbd, (hd a) ▸ hdn⟩
    obtain ⟨w, rfl⟩ := e.toEquiv.surjective v
    exact (hy _ _).mp (hxy w ((hv w).mpr hv') ((hx _ _).mpr hxv))
  · obtain ⟨a, rfl⟩ := e.toEquiv.surjective b
    obtain ⟨a', rfl⟩ := e.toEquiv.surjective b'
    have := h2 a a' ((he a).mpr hb1) ((he a').mpr hb2)
      (fun w hw => by
        exact (hx a w).trans ((hX (e w) ((hv w).mp hw)).trans (hx a' w).symm))
      (fun w hw => by
        exact (hy a w).trans ((hY (e w) ((hv w).mp hw)).trans (hy a' w).symm))
      (by rw [hb a, hb a']; exact hB)
    exact congrArg _ this

private theorem sdelta_of_iso (e : A ≃[Spec.L] B) (δ : B → ℝ) (h : SDelta A (fun a => δ (e a))) : SDelta B δ := by
  obtain ⟨hv, he, hx, hy, -, -, -⟩ := iso_facts e
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun b hb => ?_, fun W hW hne => ?_⟩
  · obtain ⟨a, rfl⟩ := e.toEquiv.surjective b
    exact h1 a ((he a).mpr hb)
  · have hW' : ∀ v : A, W (e v) → DCVar v := fun v hv' => (hv v).mpr (hW _ hv')
    have hne' : ∃ v : A, DCVar v ∧ ¬ W (e v) := by
      obtain ⟨b, hb, hnb⟩ := hne
      obtain ⟨a, rfl⟩ := e.toEquiv.surjective b
      exact ⟨a, (hv a).mpr hb, hnb⟩
    refine le_of_le_of_eq (h2 (fun v => W (e v)) hW' hne') ?_
    refine finsum_mem_eq_of_bijOn e ⟨fun a ha => ?_, e.toEquiv.injective.injOn, fun b hb => ?_⟩
      fun _ _ => rfl
    · obtain ⟨ha1, ha2, ha3⟩ := ha
      refine ⟨(he a).mp ha1, fun v hv' hxv => ?_, fun hY => ha3 fun w hw hyw => ?_⟩
      · obtain ⟨w, rfl⟩ := e.toEquiv.surjective v
        exact ha2 w ((hv w).mpr hv') ((hx _ _).mpr hxv)
      · exact hY (e w) ((hv w).mp hw) ((hy _ _).mp hyw)
    · obtain ⟨a, rfl⟩ := e.toEquiv.surjective b
      obtain ⟨hb1, hb2, hb3⟩ := hb
      refine ⟨a, ⟨(he a).mpr hb1, fun w hw hxw => hb2 (e w) ((hv w).mp hw) ((hx _ _).mp hxw),
        fun hY => hb3 fun v hv' hyv => ?_⟩, rfl⟩
      obtain ⟨w, rfl⟩ := e.toEquiv.surjective v
      exact hY w ((hv w).mpr hv') ((hy _ _).mpr hyv)

private theorem sdelta_iso (e : A ≃[Spec.L] B) (δ : A → ℝ) (δ' : B → ℝ) (hδ : ∀ a, δ a = δ' (e a)) :
    SDelta A δ ↔ SDelta B δ' := by
  constructor
  · intro h
    exact sdelta_of_iso e δ' (by simpa only [← hδ] using h)
  · intro h
    refine sdelta_of_iso e.symm δ ?_
    have : (fun b => δ (e.symm b)) = δ' := funext fun b => by
      rw [hδ]; simp
    rwa [this]

private theorem sIsYes_iso (e : A ≃[Spec.L] B) : SIsYes A ↔ SIsYes B := by
  have hd := (iso_facts e).2.2.2.2.2.2
  exact and_congr ⟨swf_of_iso e, fun h => by simpa using swf_of_iso e.symm h⟩
    (not_congr (sdelta_iso e _ _ hd))

private theorem sPromise_iso (e : A ≃[Spec.L] B) : SPromise A ↔ SPromise B := by
  have hd := (iso_facts e).2.2.2.2.2.2
  exact exists_congr fun lam => and_congr Iff.rfl
    (sdelta_iso e _ _ fun a => by rw [hd a])

end Iso

/-! ### Reading a concrete instance off a structure -/

section Reading

variable {A : Type} [Spec.L.Structure A]

/-- `fv` and `fe` list, without repetition, the variables and the entries of a structure,
and the concrete instance `I` is what the structure carries along these lists: the `j`-th
degree constraint of `I` has the sets `X` and `Y` and the three numbers of the entry
`fe j`, the variable `v` of `I` being `fv v`. -/
structure Reads (I : Problem.Instance) (fv : Fin I.n → A) (fe : Fin I.entries.length → A) :
    Prop where
  fv_inj : Function.Injective fv
  fe_inj : Function.Injective fe
  var_iff : ∀ a, DCVar a ↔ ∃ v, fv v = a
  entry_iff : ∀ a, DCEntry a ↔ ∃ j, fe j = a
  X_iff : ∀ j v, v ∈ (I.entries.get j).constraint.X ↔ DCInX (fe j) (fv v)
  Y_iff : ∀ j v, v ∈ (I.entries.get j).constraint.Y ↔ DCInY (fe j) (fv v)
  bound_eq : ∀ j, (I.entries.get j).constraint.bound = boundOf (fe j)
  num_eq : ∀ j, (I.entries.get j).num = numOf (fe j)
  den_eq : ∀ j, (I.entries.get j).den = denOf (fe j)

variable {I : Problem.Instance} {fv : Fin I.n → A} {fe : Fin I.entries.length → A}

private theorem Reads.sub_iff (h : Reads I fv fe) {S V : Finset (Fin I.n)} {R V' : A → Prop}
    (hS : ∀ w, w ∈ S ↔ R (fv w)) (hV : ∀ w, V' (fv w) ↔ w ∈ V) :
    S ⊆ V ↔ ∀ v, DCVar v → R v → V' v := by
  constructor
  · intro hs v hv hr
    obtain ⟨w, rfl⟩ := (h.var_iff v).mp hv
    exact (hV w).mpr (hs ((hS w).mpr hr))
  · intro hs w hw
    exact (hV w).mp (hs (fv w) ((h.var_iff _).mpr ⟨w, rfl⟩) ((hS w).mp hw))

private theorem Reads.eq_iff (h : Reads I fv fe) {S S' : Finset (Fin I.n)} {R R' : A → Prop}
    (hS : ∀ w, w ∈ S ↔ R (fv w)) (hS' : ∀ w, w ∈ S' ↔ R' (fv w)) :
    S = S' ↔ ∀ v, DCVar v → (R v ↔ R' v) := by
  rw [Finset.ext_iff]
  constructor
  · intro hs v hv
    obtain ⟨w, rfl⟩ := (h.var_iff v).mp hv
    rw [← hS, ← hS']
    exact hs w
  · intro hs w
    rw [hS, hS']
    exact hs (fv w) ((h.var_iff _).mpr ⟨w, rfl⟩)

private theorem degreeConstraint_eq_iff {n : ℕ} (d d' : Problem.DegreeConstraint n) :
    d = d' ↔ d.X = d'.X ∧ d.Y = d'.Y ∧ d.bound = d'.bound := by
  cases d
  cases d'
  simp

private theorem dc_length (I : Problem.Instance) : I.dc.length = I.entries.length := by
  simp [Problem.Instance.dc]

private theorem dc_get (I : Problem.Instance) (i : Fin I.dc.length) :
    I.dc.get i = (I.entries.get (Fin.cast (dc_length I) i)).constraint := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [Problem.Instance.dc, List.getElem_map]
  rfl

private theorem Reads.wellFormed_iff (h : Reads I fv fe) : Problem.WellFormed I ↔ SWellFormed A := by
  unfold Problem.WellFormed SWellFormed
  refine and_congr ?_ ?_
  · constructor
    · intro h1 a ha
      obtain ⟨j, rfl⟩ := (h.entry_iff a).mp ha
      obtain ⟨hxy, hb, hd⟩ := h1 _ (List.get_mem _ j)
      refine ⟨(h.sub_iff (h.X_iff j) (fun w => (h.Y_iff j w).symm)).mp hxy, ?_, ?_⟩
      · rwa [← h.bound_eq]
      · rwa [← h.den_eq]
    · intro h1 x hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
      obtain ⟨hxy, hb, hd⟩ := h1 (fe j) ((h.entry_iff _).mpr ⟨j, rfl⟩)
      refine ⟨(h.sub_iff (h.X_iff j) (fun w => (h.Y_iff j w).symm)).mpr hxy, ?_, ?_⟩
      · rwa [h.bound_eq]
      · rwa [h.den_eq]
  · rw [List.nodup_iff_injective_get]
    have hc : I.dc.get = (fun j => (I.entries.get j).constraint) ∘ (finCongr (dc_length I)) :=
      funext fun i => dc_get I i
    rw [hc, EquivLike.injective_comp]
    constructor
    · intro hinj a b ha hb hX hY hB
      obtain ⟨j, rfl⟩ := (h.entry_iff a).mp ha
      obtain ⟨j', rfl⟩ := (h.entry_iff b).mp hb
      refine congrArg fe (hinj ?_)
      rw [degreeConstraint_eq_iff]
      refine ⟨(h.eq_iff (h.X_iff j) (h.X_iff j')).mpr hX,
        (h.eq_iff (h.Y_iff j) (h.Y_iff j')).mpr hY, ?_⟩
      simp only [h.bound_eq]
      exact hB
    · intro hinj j j' hjj
      rw [degreeConstraint_eq_iff] at hjj
      obtain ⟨hX, hY, hB⟩ := hjj
      refine h.fe_inj (hinj _ _ ((h.entry_iff _).mpr ⟨j, rfl⟩) ((h.entry_iff _).mpr ⟨j', rfl⟩)
        ((h.eq_iff (h.X_iff j) (h.X_iff j')).mp hX) ((h.eq_iff (h.Y_iff j) (h.Y_iff j')).mp hY)
        ?_)
      rw [← h.bound_eq, ← h.bound_eq]
      exact hB

open Classical in
private theorem Reads.sum_eq (h : Reads I fv fe) (δ : A → ℝ) (V : Finset (Fin I.n))
    (V' : A → Prop) (hV : ∀ w, V' (fv w) ↔ w ∈ V) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin I.dc.length =>
        (I.dc.get i).X ⊆ V ∧ ¬ (I.dc.get i).Y ⊆ V), δ (fe (Fin.cast (dc_length I) i)) =
      ∑ᶠ a ∈ {a : A | DCEntry a ∧ (∀ v, DCVar v → DCInX a v → V' v) ∧
        ¬ ∀ v, DCVar v → DCInY a v → V' v}, δ a := by
  set g : Fin I.dc.length → A := fun i => fe (Fin.cast (dc_length I) i) with hg
  have ginj : Function.Injective g := fun i i' hii => by
    have := h.fe_inj hii
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hT : g '' ↑(Finset.univ.filter (fun i : Fin I.dc.length =>
        (I.dc.get i).X ⊆ V ∧ ¬ (I.dc.get i).Y ⊆ V)) =
      {a : A | DCEntry a ∧ (∀ v, DCVar v → DCInX a v → V' v) ∧
        ¬ ∀ v, DCVar v → DCInY a v → V' v} := by
    ext a
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq,
      dc_get]
    constructor
    · rintro ⟨i, ⟨hX, hY⟩, rfl⟩
      refine ⟨(h.entry_iff _).mpr ⟨_, rfl⟩, (h.sub_iff (h.X_iff _) hV).mp hX,
        fun hY' => hY ((h.sub_iff (h.Y_iff _) hV).mpr hY')⟩
    · rintro ⟨ha, hX, hY⟩
      obtain ⟨j, rfl⟩ := (h.entry_iff a).mp ha
      refine ⟨Fin.cast (dc_length I).symm j, ?_, by simp [g]⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact ⟨(h.sub_iff (h.X_iff _) hV).mpr hX, fun hY' => hY ((h.sub_iff (h.Y_iff _) hV).mp hY')⟩
  rw [← hT, finsum_mem_image ginj.injOn, finsum_mem_coe_finset]

private theorem Reads.delta_iff (h : Reads I fv fe) (δ : A → ℝ) :
    (fun i => δ (fe (Fin.cast (dc_length I) i))) ∈ Problem.Delta I.dc ↔ SDelta A δ := by
  classical
  unfold Problem.Delta SDelta
  refine (Iff.of_eq Set.mem_ofPred_eq).trans ?_
  refine and_congr ?_ ?_
  · constructor
    · intro h1 a ha
      obtain ⟨j, rfl⟩ := (h.entry_iff a).mp ha
      simpa using h1 (Fin.cast (dc_length I).symm j)
    · intro h1 i
      exact h1 _ ((h.entry_iff _).mpr ⟨_, rfl⟩)
  · constructor
    · intro h2 V' hV' hne
      have hV : ∀ w, V' (fv w) ↔ w ∈ Finset.univ.filter (fun w => V' (fv w)) := by simp
      rw [← h.sum_eq δ _ V' hV]
      refine h2 _ fun heq => ?_
      obtain ⟨v, hv, hnv⟩ := hne
      obtain ⟨w, rfl⟩ := (h.var_iff v).mp hv
      exact hnv ((hV w).mpr (by rw [heq]; exact Finset.mem_univ w))
    · intro h2 V hV
      have hV' : ∀ w, (fun a => ∃ u ∈ V, fv u = a) (fv w) ↔ w ∈ V := fun w =>
        ⟨fun ⟨u, hu, hu'⟩ => h.fv_inj hu' ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩
      rw [h.sum_eq δ V (fun a => ∃ u ∈ V, fv u = a) hV']
      refine h2 _ (fun v ⟨u, _, hu⟩ => (h.var_iff v).mpr ⟨u, hu⟩) ?_
      obtain ⟨w, hw⟩ : ∃ w, w ∉ V := by
        by_contra hc
        push Not at hc
        exact hV (Finset.eq_univ_iff_forall.mpr hc)
      exact ⟨fv w, (h.var_iff _).mpr ⟨w, rfl⟩, fun hw' => hw ((hV' w).mp hw')⟩

private theorem Reads.deltaHat_eq (h : Reads I fv fe) :
    I.deltaHat = fun i => deltaOf (fe (Fin.cast (dc_length I) i)) := by
  funext i
  simp only [Problem.Instance.deltaHat, deltaOf, h.num_eq, h.den_eq]

/-- Along lists of the variables and of the entries, the problem on structures is the
concrete problem. -/
theorem Reads.isYes_iff (h : Reads I fv fe) : Problem.IsYes I ↔ SIsYes A := by
  unfold Problem.IsYes SIsYes
  rw [h.wellFormed_iff, h.deltaHat_eq, h.delta_iff]

/-- Along lists of the variables and of the entries, the promise on structures is the
concrete promise. -/
theorem Reads.promise_iff (h : Reads I fv fe) : Problem.Promise I ↔ SPromise A := by
  unfold Problem.Promise SPromise
  refine exists_congr fun lam => and_congr Iff.rfl ?_
  have : lam • I.deltaHat = fun i => (fun a => lam * deltaOf a) (fe (Fin.cast (dc_length I) i)) := by
    rw [h.deltaHat_eq]
    rfl
  rw [this]
  exact h.delta_iff (fun a => lam * deltaOf a)

end Reading

/-- The problem on finite structures: is the vector `δ̂` carried by the structure outside
the region `Δ(DC)`, the instance being well-formed? -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => SIsYes A
  iso_invariant := fun e => sIsYes_iso e

/-- The promise on finite structures: `λ δ̂ ∈ Δ(DC)` for some real `λ > 1`. -/
def promise : DecisionProblem Spec.L where
  Holds := fun A _ => SPromise A
  iso_invariant := fun e => sPromise_iso e

/-! ### The encoding -/

/-- The universe of an encoded instance: its `n` variables, then its entries (one per
degree constraint of `DC`), then `Problem.size I` bit positions. -/
abbrev EncUniv (I : Problem.Instance) : Type :=
  Fin I.n ⊕ Fin I.entries.length ⊕ Fin (Problem.size I)

/-- The place of an element of an encoded universe in the order `le`: the variables first,
then the entries, then the bit positions, each in index order. -/
def encRank (I : Problem.Instance) : EncUniv I → ℕ
  | Sum.inl v => v
  | Sum.inr (Sum.inl j) => I.n + j
  | Sum.inr (Sum.inr p) => I.n + I.entries.length + p

/-- The relations of an encoded instance, as computations: the sorts, the order by
`encRank`, the sets `X` and `Y` of each entry, and the binary digits (`Nat.testBit`) of its
bound `2^c` and of the numerator and denominator of its coordinate of `δ̂`, the bit
position of index `p` carrying the digit of weight `2 ^ p`. -/
def encRel (I : Problem.Instance) : ∀ {m}, Spec.L.Relations m → (Fin m → EncUniv I) → Bool
  | _, .var, x => match x 0 with
    | Sum.inl _ => true
    | _ => false
  | _, .entry, x => match x 0 with
    | Sum.inr (Sum.inl _) => true
    | _ => false
  | _, .posn, x => match x 0 with
    | Sum.inr (Sum.inr _) => true
    | _ => false
  | _, .le, x => decide (encRank I (x 0) ≤ encRank I (x 1))
  | _, .inX, x => match x 0, x 1 with
    | Sum.inr (Sum.inl j), Sum.inl v => decide (v ∈ (I.entries.get j).constraint.X)
    | _, _ => false
  | _, .inY, x => match x 0, x 1 with
    | Sum.inr (Sum.inl j), Sum.inl v => decide (v ∈ (I.entries.get j).constraint.Y)
    | _, _ => false
  | _, .bitC, x => match x 0, x 1 with
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr p) => (I.entries.get j).constraint.bound.testBit p
    | _, _ => false
  | _, .bitN, x => match x 0, x 1 with
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr p) => (I.entries.get j).num.testBit p
    | _, _ => false
  | _, .bitD, x => match x 0, x 1 with
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr p) => (I.entries.get j).den.testBit p
    | _, _ => false

private theorem length_le_size (I : Problem.Instance) : I.entries.length ≤ Problem.size I := by
  have key : ∀ (l : List (Problem.Entry I.n)) (g : Problem.Entry I.n → ℕ),
      l.length ≤ (l.map fun e => 1 + g e).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := key I.entries fun e => (e.constraint.X.card + e.constraint.Y.card) * Nat.size I.n
      + Nat.size e.constraint.bound + Nat.size e.num + Nat.size e.den
  unfold Problem.size
  simp only [← add_assoc] at this
  omega

private theorem entry_size_le (I : Problem.Instance) (j : Fin I.entries.length) :
    Nat.size (I.entries.get j).constraint.bound ≤ Problem.size I ∧
    Nat.size (I.entries.get j).num ≤ Problem.size I ∧
    Nat.size (I.entries.get j).den ≤ Problem.size I := by
  have hmem := List.mem_map_of_mem (f := fun e : Problem.Entry I.n =>
    1 + (e.constraint.X.card + e.constraint.Y.card) * Nat.size I.n
      + Nat.size e.constraint.bound + Nat.size e.num + Nat.size e.den) (List.get_mem I.entries j)
  have := List.le_sum_of_mem hmem
  unfold Problem.size
  omega

/-- The encoding of concrete instances: variables in unary (one element each), one element
per degree constraint, and the three numbers of each degree constraint in binary over
`Problem.size I` bit positions. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := EncUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I => encRel I
  card_le := Encoding.linear_bound (c := 3) fun I => by
    have h1 := length_le_size I
    have h2 : I.n ≤ Problem.size I := by unfold Problem.size; omega
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

namespace Enc

variable {I : Problem.Instance}

/-- The element of an encoded universe carrying the variable `v`. -/
def varPt (I : Problem.Instance) (v : Fin I.n) : encoding.Univ I := Sum.inl v

/-- The element of an encoded universe carrying the `j`-th degree constraint. -/
def entryPt (I : Problem.Instance) (j : Fin I.entries.length) : encoding.Univ I :=
  Sum.inr (Sum.inl j)

/-- The element of an encoded universe carrying the bit position of index `p`. -/
def posPt (I : Problem.Instance) (p : Fin (Problem.size I)) : encoding.Univ I :=
  Sum.inr (Sum.inr p)

private theorem relBool_eq {m : ℕ} (R : Spec.L.Relations m) (x : Fin m → encoding.Univ I) :
    encoding.relBool I R x = encRel I R x := rfl

private theorem pt_cases (a : encoding.Univ I) :
    (∃ v, a = varPt I v) ∨ (∃ j, a = entryPt I j) ∨ ∃ p, a = posPt I p := by
  rcases a with v | j | p
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

private theorem var_iff (a : encoding.Univ I) : DCVar a ↔ ∃ v, varPt I v = a := by
  rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
  · exact iff_of_true rfl ⟨v, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h) (by rintro ⟨v, hv⟩; cases hv)
  · exact iff_of_false (fun h => Bool.noConfusion h) (by rintro ⟨v, hv⟩; cases hv)

private theorem entry_iff (a : encoding.Univ I) : DCEntry a ↔ ∃ j, entryPt I j = a := by
  rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h) (by rintro ⟨v, hv⟩; cases hv)
  · exact iff_of_true rfl ⟨j, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h) (by rintro ⟨v, hv⟩; cases hv)

private theorem posn_iff (a : encoding.Univ I) : DCPosn a ↔ ∃ p, a = posPt I p := by
  rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
  · exact iff_of_false (fun h => Bool.noConfusion h) (by rintro ⟨v, hv⟩; cases hv)
  · exact iff_of_false (fun h => Bool.noConfusion h) (by rintro ⟨v, hv⟩; cases hv)
  · exact iff_of_true rfl ⟨p, rfl⟩

private theorem le_iff (a b : encoding.Univ I) : DCLe a b ↔ encRank I a ≤ encRank I b :=
  decide_eq_true_iff

private theorem inX_iff (a b : encoding.Univ I) :
    DCInX a b ↔ ∃ j v, a = entryPt I j ∧ b = varPt I v ∧ v ∈ (I.entries.get j).constraint.X := by
  constructor
  · intro h
    rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨w, rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨_, _, rfl, rfl, decide_eq_true_iff.mp h⟩
  · rintro ⟨j, v, rfl, rfl, hv⟩
    exact decide_eq_true_iff.mpr hv

private theorem inY_iff (a b : encoding.Univ I) :
    DCInY a b ↔ ∃ j v, a = entryPt I j ∧ b = varPt I v ∧ v ∈ (I.entries.get j).constraint.Y := by
  constructor
  · intro h
    rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨w, rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨_, _, rfl, rfl, decide_eq_true_iff.mp h⟩
  · rintro ⟨j, v, rfl, rfl, hv⟩
    exact decide_eq_true_iff.mpr hv

private theorem bitC_iff (a b : encoding.Univ I) :
    DCBitC a b ↔ ∃ j v, a = entryPt I j ∧ b = posPt I v ∧ (I.entries.get j).constraint.bound.testBit v = true := by
  constructor
  · intro h
    rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨w, rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨_, _, rfl, rfl, h⟩
  · rintro ⟨j, v, rfl, rfl, hv⟩
    exact hv

private theorem bitN_iff (a b : encoding.Univ I) :
    DCBitN a b ↔ ∃ j v, a = entryPt I j ∧ b = posPt I v ∧ (I.entries.get j).num.testBit v = true := by
  constructor
  · intro h
    rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨w, rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨_, _, rfl, rfl, h⟩
  · rintro ⟨j, v, rfl, rfl, hv⟩
    exact hv

private theorem bitD_iff (a b : encoding.Univ I) :
    DCBitD a b ↔ ∃ j v, a = entryPt I j ∧ b = posPt I v ∧ (I.entries.get j).den.testBit v = true := by
  constructor
  · intro h
    rcases pt_cases a with ⟨v, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨w, rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨_, _, rfl, rfl, h⟩
  · rintro ⟨j, v, rfl, rfl, hv⟩
    exact hv

private theorem binEnum : BinEnum (DCLe (A := encoding.Univ I)) DCPosn (posPt I) where
  injective := fun _ _ h => Sum.inr_injective (Sum.inr_injective h)
  posn_iff := posn_iff
  le_iff p p' := by
    rw [le_iff, Fin.le_iff_val_le_val]
    show I.n + I.entries.length + (p : ℕ) ≤ I.n + I.entries.length + p' ↔ _
    omega

private theorem boundOf_entryPt (j : Fin I.entries.length) :
    boundOf (entryPt I j) = (I.entries.get j).constraint.bound :=
  binEnum.binNum_eq_of_testBit _ (Nat.size_le.mp (entry_size_le I j).1) _ fun _ => Iff.rfl

private theorem numOf_entryPt (j : Fin I.entries.length) :
    numOf (entryPt I j) = (I.entries.get j).num :=
  binEnum.binNum_eq_of_testBit _ (Nat.size_le.mp (entry_size_le I j).2.1) _ fun _ => Iff.rfl

private theorem denOf_entryPt (j : Fin I.entries.length) :
    denOf (entryPt I j) = (I.entries.get j).den :=
  binEnum.binNum_eq_of_testBit _ (Nat.size_le.mp (entry_size_le I j).2.2) _ fun _ => Iff.rfl

/-- An encoded structure carries its instance, along the variables and the entries listed
by index. -/
theorem reads (I : Problem.Instance) : Reads I (varPt I) (entryPt I) where
  fv_inj := fun _ _ h => Sum.inl_injective h
  fe_inj := fun _ _ h => Sum.inl_injective (Sum.inr_injective h)
  var_iff := var_iff
  entry_iff := entry_iff
  X_iff _ _ := decide_eq_true_iff.symm
  Y_iff _ _ := decide_eq_true_iff.symm
  bound_eq j := (boundOf_entryPt j).symm
  num_eq j := (numOf_entryPt j).symm
  den_eq j := (denOf_entryPt j).symm

end Enc

/-! ### Well-formed structures -/

/-- The well-formedness sentence: `le` is a linear order; every element is of exactly one of
the three sorts (variable, entry, bit position); `inX` and `inY` relate entries to
variables; `bitC`, `bitN` and `bitD` relate entries to bit positions. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∀ x, dcLe(x, x)) ∧
    (∀ x y z, dcLe(x, y) → dcLe(y, z) → dcLe(x, z)) ∧
    (∀ x y, dcLe(x, y) → dcLe(y, x) → x ≐ y) ∧
    (∀ x y, dcLe(x, y) ∨ dcLe(y, x)) ∧
    (∀ x, dcVar(x) ∨ dcEntry(x) ∨ dcPosn(x)) ∧
    (∀ x, ¬ (dcVar(x) ∧ dcEntry(x)) ∧ ¬ (dcVar(x) ∧ dcPosn(x)) ∧ ¬ (dcEntry(x) ∧ dcPosn(x))) ∧
    (∀ x y, dcInX(x, y) → dcEntry(x) ∧ dcVar(y)) ∧
    (∀ x y, dcInY(x, y) → dcEntry(x) ∧ dcVar(y)) ∧
    (∀ x y, dcBitC(x, y) → dcEntry(x) ∧ dcPosn(y)) ∧
    (∀ x y, dcBitN(x, y) → dcEntry(x) ∧ dcPosn(y)) ∧
    (∀ x y, dcBitD(x, y) → dcEntry(x) ∧ dcPosn(y))

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

private theorem wfSentence_of {A : Type} [Spec.L.Structure A] (hlin : IsLinOrd (DCLe (A := A)))
    (hsort : ∀ x : A, (DCVar x ∨ DCEntry x ∨ DCPosn x) ∧ ¬ (DCVar x ∧ DCEntry x) ∧
      ¬ (DCVar x ∧ DCPosn x) ∧ ¬ (DCEntry x ∧ DCPosn x))
    (hX : ∀ x y : A, DCInX x y → DCEntry x ∧ DCVar y)
    (hY : ∀ x y : A, DCInY x y → DCEntry x ∧ DCVar y)
    (hC : ∀ x y : A, DCBitC x y → DCEntry x ∧ DCPosn y)
    (hN : ∀ x y : A, DCBitN x y → DCEntry x ∧ DCPosn y)
    (hD : ∀ x y : A, DCBitD x y → DCEntry x ∧ DCPosn y) : A ⊨ wfSentence := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  exact ⟨fun _ => hlin.1 _, fun _ => hlin.2.1 _ _ _, fun _ => hlin.2.2.1 _ _,
    fun _ => hlin.2.2.2 _ _, fun _ => (hsort _).1, fun _ => (hsort _).2, fun _ => hX _ _,
    fun _ => hY _ _, fun _ => hC _ _, fun _ => hN _ _, fun _ => hD _ _⟩

private theorem encRank_injective (I : Problem.Instance) : Function.Injective (encRank I) := by
  intro a b h
  rcases a with v | j | p <;> rcases b with w | j' | p' <;> simp only [encRank] at h
  · exact congrArg _ (Fin.ext h)
  · have := v.isLt; omega
  · have := v.isLt; omega
  · have := w.isLt; omega
  · exact congrArg _ (congrArg _ (Fin.ext (by omega)))
  · have := j.isLt; omega
  · have := w.isLt; omega
  · have := j'.isLt; omega
  · exact congrArg _ (congrArg _ (Fin.ext (by omega)))

/-- Encoded instances are well-formed. -/
theorem encoding_wellFormed (I : Problem.Instance) : wellFormed (encoding.Univ I) := by
  refine wfSentence_of ⟨fun a => ?_, fun a b c hab hbc => ?_, fun a b hab hba => ?_,
    fun a b => ?_⟩ (fun x => ?_) (fun x y h => ?_) (fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => ?_) (fun x y h => ?_)
  · exact (Enc.le_iff a a).mpr le_rfl
  · rw [Enc.le_iff] at *
    exact le_trans hab hbc
  · rw [Enc.le_iff] at *
    exact encRank_injective I (le_antisymm hab hba)
  · rw [Enc.le_iff, Enc.le_iff]
    exact le_total _ _
  · rcases x with v | j | p
    · exact ⟨Or.inl rfl, fun h => Bool.noConfusion h.2, fun h => Bool.noConfusion h.2,
        fun h => Bool.noConfusion h.1⟩
    · exact ⟨Or.inr (Or.inl rfl), fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.1,
        fun h => Bool.noConfusion h.2⟩
    · exact ⟨Or.inr (Or.inr rfl), fun h => Bool.noConfusion h.1,
        fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.1⟩
  · obtain ⟨j, v, rfl, rfl, -⟩ := (Enc.inX_iff x y).mp h
    exact ⟨rfl, rfl⟩
  · obtain ⟨j, v, rfl, rfl, -⟩ := (Enc.inY_iff x y).mp h
    exact ⟨rfl, rfl⟩
  · obtain ⟨j, v, rfl, rfl, -⟩ := (Enc.bitC_iff x y).mp h
    exact ⟨rfl, rfl⟩
  · obtain ⟨j, v, rfl, rfl, -⟩ := (Enc.bitN_iff x y).mp h
    exact ⟨rfl, rfl⟩
  · obtain ⟨j, v, rfl, rfl, -⟩ := (Enc.bitD_iff x y).mp h
    exact ⟨rfl, rfl⟩

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun I =>
  (Enc.reads I).isYes_iff.trans ⟨fun h => ⟨encoding_wellFormed I, h⟩, And.right⟩

/-- The encoding is faithful for the promise: an instance satisfies the promise exactly when
its encoding is well-formed and satisfies `promise`. -/
theorem promise_faithful : encoding.Faithful Problem.Promise (wellFormed ⊓ promise) := fun I =>
  (Enc.reads I).promise_iff.trans ⟨fun h => ⟨encoding_wellFormed I, h⟩, And.right⟩

/-! ### The decoding -/

namespace Dec

variable (S : FinPresentation Spec.L)

/-- The variables of a presented structure, in index order. -/
def vars : List (Fin S.card) := (List.finRange S.card).filter fun a => S.relBool dcVar ![a]

/-- The entries of a presented structure, in index order. -/
def ents : List (Fin S.card) := (List.finRange S.card).filter fun a => S.relBool dcEntry ![a]

/-- The rank of a bit position: the number of bit positions strictly below it in `le`. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q =>
    S.relBool dcPosn ![q] = true ∧ S.relBool dcLe ![q, p] = true ∧ q ≠ p).card

/-- The number written in binary by the relation `r` at the element `a`: the sum of
`2 ^ rank` over the bit positions `p` with `r a p`. -/
def numB (r : Spec.L.Relations 2) (a : Fin S.card) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => S.relBool dcPosn ![p] = true ∧ S.relBool r ![a, p] = true),
    2 ^ rankB S p

/-- The degree constraint carried by an element, with its coordinate of `δ̂`: its sets `X`
and `Y` among the listed variables, and its three numbers read in binary. -/
def entryOf (a : Fin S.card) : Problem.Entry (vars S).length where
  constraint :=
    { X := Finset.univ.filter fun w => S.relBool dcInX ![a, (vars S).get w] = true
      Y := Finset.univ.filter fun w => S.relBool dcInY ![a, (vars S).get w] = true
      bound := numB S dcBitC a }
  num := numB S dcBitN a
  den := numB S dcBitD a

/-- The instance carried by a presented structure: as many variables as the structure has,
and one degree constraint per entry, in index order. -/
def decode : Problem.Instance := ⟨(vars S).length, (ents S).map (entryOf S)⟩

private theorem numB_eq (r : Spec.L.Relations 2) (a : Fin S.card) :
    numB S r a = binNum (DCLe (A := Fin S.card)) DCPosn (fun p => RelMap r ![a, p]) := by
  classical
  unfold binNum numB
  rw [show {p : Fin S.card | DCPosn p ∧ RelMap r ![a, p]} = ↑(Finset.univ.filter fun p =>
      S.relBool dcPosn ![p] = true ∧ S.relBool r ![a, p] = true) by
    ext p; simp [DCPosn], finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold bitRank rankB
  rw [show {q : Fin S.card | DCPosn q ∧ DCLe q p ∧ q ≠ p} = ↑(Finset.univ.filter fun q =>
      S.relBool dcPosn ![q] = true ∧ S.relBool dcLe ![q, p] = true ∧ q ≠ p) by
    ext q; simp [DCPosn, DCLe], Set.ncard_coe_finset]

private theorem ents_length : (decode S).entries.length = (ents S).length := by
  simp [decode]

private theorem decode_get (j : Fin (decode S).entries.length) :
    (decode S).entries.get j = entryOf S ((ents S).get (Fin.cast (ents_length S) j)) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [decode, List.getElem_map]
  rfl

private theorem mem_filter_finRange {p : Fin S.card → Bool} (a : Fin S.card) :
    (∃ v, ((List.finRange S.card).filter p).get v = a) ↔ p a = true := by
  rw [← List.mem_iff_get, List.mem_filter]
  simp

/-- A presented structure carries its decoded instance, along its variables and its entries
listed in index order. -/
theorem reads : Reads (decode S) (A := Fin S.card) (vars S).get
    (fun j => (ents S).get (Fin.cast (ents_length S) j)) where
  fv_inj := List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _)
  fe_inj := fun j j' h => by
    have := List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _) h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  var_iff a := (mem_filter_finRange S (p := fun a => S.relBool dcVar ![a]) a).symm
  entry_iff a := by
    refine (mem_filter_finRange S (p := fun a => S.relBool dcEntry ![a]) a).symm.trans ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ⟨_, hj⟩⟩
    exact ⟨Fin.cast (ents_length S).symm j, hj⟩
  X_iff j v := by
    rw [decode_get]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  Y_iff j v := by
    rw [decode_get]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  bound_eq j := by
    rw [decode_get]
    exact numB_eq S _ _
  num_eq j := by
    rw [decode_get]
    exact numB_eq S _ _
  den_eq j := by
    rw [decode_get]
    exact numB_eq S _ _

end Dec

/-- The decoding of structures into concrete instances: every presented structure decodes,
to the instance it carries (`Spec.Dec.decode`). -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec S := some (Dec.decode S)
  sound S i hi := by
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact (Dec.reads S).isYes_iff
  total _ _ _ := rfl

/-- The decoder respects the promise. -/
theorem promise_sound : ∀ (S : FinPresentation Spec.L) (i : Problem.Instance),
    i ∈ decoding.dec S → (Problem.Promise i ↔ promise (Fin S.card)) := by
  intro S i hi
  change i ∈ some (Dec.decode S) at hi
  rw [Option.mem_def, Option.some.injEq] at hi
  subst hi
  exact (Dec.reads S).promise_iff

/-! ### Running the encoder and the decoder -/

/-- The elements of an encoded universe, numbered in the order of `encRank`. -/
def encIndex (I : Problem.Instance) :
    Fin (I.n + (I.entries.length + Problem.size I)) ≃ EncUniv I :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

/-- The encoded structure of an instance, as a presentation on `Fin`. -/
def present (I : Problem.Instance) : FinPresentation Spec.L where
  card := I.n + (I.entries.length + Problem.size I)
  relBool R x := encoding.relBool I R fun j => encIndex I (x j)

/-- The components of an instance, for comparison. -/
def instView (I : Problem.Instance) : ℕ × List (List ℕ × List ℕ × ℕ × ℕ × ℕ) :=
  (I.n, I.entries.map fun e =>
    ((e.constraint.X.sort (· ≤ ·)).map Fin.val, (e.constraint.Y.sort (· ≤ ·)).map Fin.val,
      e.constraint.bound, e.num, e.den))

/-- A small instance over three variables. -/
def sample : Problem.Instance :=
  ⟨3, [⟨⟨{0}, {0, 1}, 2⟩, 1, 3⟩, ⟨⟨∅, {2}, 1⟩, 5, 2⟩, ⟨⟨{1}, {1, 2}, 8⟩, 0, 7⟩]⟩

set_option linter.hashCommand false in
#guard instView (Dec.decode (present sample)) == instView sample

end Spec

open DescriptiveComplexity

/-- The result, for the problem with its promise: some problem that agrees with `Spec.problem`
on the well-formed structures satisfying the promise is in NP, and every problem that agrees
with it on them is NP-hard. -/
def MainStatement : Prop :=
  (∃ P : DecisionProblem Spec.L, P ∈ DescriptiveComplexity.NP ∧
      Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem) ∧
  (∀ P : DecisionProblem Spec.L,
      Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem →
      DescriptiveComplexity.NP.Hard P)
