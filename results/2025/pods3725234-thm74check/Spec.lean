import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.Unary

/-!
# k-Check Sufficient Reason({0,1}, D_H) on finite structures

The problems `k-Check Sufficient Reason({0, 1}, D_H)` of `Problem.lean`, one for
each fixed odd integer `k ≥ 3`, stated as decision problems on finite
structures of a relational vocabulary, with a faithful, size-honest encoding of
the concrete instances, a first-order well-formedness sentence and a
computable decoding of well-formed structures.

A structure carries two kinds of elements: *positions* (the components
`1, …, n` of the vectors are the positions marked `comp`) and *vectors* (the
elements marked `isPos` or `isNeg`, i.e. the points of `S⁺ ∪ S⁻`). The bits of
a vector are given by the binary relation `one`, those of `x̄` by the unary
relation `xOne`, and `X` by the unary relation `inX`. The binary relation
`defd v p` says that position `p` is a coordinate of the vector `v` (it records
the length of each vector, so that inputs whose vectors have the wrong
dimension are represented faithfully).
-/

namespace FirstOrder

namespace Language

/-- The relational vocabulary of `k-Check Sufficient Reason({0,1}, D_H)`
inputs. -/
fo_language sufficientReason with sr where
  /-- `isPos v`: the vector `v` belongs to `S⁺`. -/
  isPos : 1
  /-- `isNeg v`: the vector `v` belongs to `S⁻`. -/
  isNeg : 1
  /-- `comp c`: the position `c` is one of the components `1, …, n`. -/
  comp : 1
  /-- `xOne c`: the input vector `x̄` has bit `1` at position `c`. -/
  xOne : 1
  /-- `inX c`: the position `c` belongs to the set `X` of components. -/
  inX : 1
  /-- `one v c`: the vector `v` has bit `1` at position `c`. -/
  one : 2
  /-- `defd v c`: the position `c` is a coordinate of the vector `v`. -/
  defd : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary, for the fixed odd integer `k` (it does not depend on it). -/
abbrev L (_q : Problem.Param) : Language := Language.sufficientReason

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.sufficientReason.IsRelational

/-! ### Semantics, on predicates -/

section Generic

variable {A : Type}

/-- The Hamming distance between a point `z` (a predicate, read on the
components) and the vector `v`: the number of components `c` at which the bit
of `z` differs from the bit `one v c` of `v`. -/
noncomputable def hdist (Comp : A → Prop) (One : A → A → Prop) (z : A → Prop) (v : A) : ℕ :=
  {c | Comp c ∧ ¬(z c ↔ One v c)}.ncard

/-- The optimistic `k`-NN classifier outputs `1` on the point `z`: some set `T`
of `k` vectors of `S⁺ ∪ S⁻`, a strict majority of which belong to `S⁺`, such
that every vector of `T` is at most as far from `z` as every vector of
`S⁺ ∪ S⁻` outside `T`. -/
def KnnPosOn (k : ℕ) (Pos Neg Comp : A → Prop) (One : A → A → Prop) (z : A → Prop) : Prop :=
  ∃ T : Set A, T ⊆ {a | Pos a ∨ Neg a} ∧ T.ncard = k ∧
    k < 2 * {a | a ∈ T ∧ Pos a}.ncard ∧
    ∀ y ∈ T, ∀ w, (Pos w ∨ Neg w) → w ∉ T → hdist Comp One z y ≤ hdist Comp One z w

/-- The components marked `inX` form a sufficient reason for `x̄` (the point
`xOne`): every point `z` agreeing with `x̄` on these components is classified
as `x̄` is. -/
def SufficientOn (k : ℕ) (Pos Neg Comp XOne InX : A → Prop) (One : A → A → Prop) : Prop :=
  ∀ z : A → Prop, (∀ c, Comp c → InX c → (z c ↔ XOne c)) →
    (KnnPosOn k Pos Neg Comp One XOne ↔ KnnPosOn k Pos Neg Comp One z)

/-- The yes-instances: a finite structure with at least `k` vectors, in which
the components marked `inX` form a sufficient reason for `x̄`. -/
def CheckOn (k : ℕ) (Pos Neg Comp XOne InX : A → Prop) (One : A → A → Prop) : Prop :=
  Finite A ∧ k ≤ {a | Pos a ∨ Neg a}.ncard ∧ SufficientOn k Pos Neg Comp XOne InX One

/-- Well-formedness: there is at least one component, every position of `X`
is a component, every vector has exactly the components as coordinates, and
two distinct vectors differ at some component. -/
def WFOn (Pos Neg Comp InX : A → Prop) (One Defd : A → A → Prop) : Prop :=
  (∃ c, Comp c) ∧ (∀ c, InX c → Comp c) ∧
    (∀ v c, (Pos v ∨ Neg v) → (Defd v c ↔ Comp c)) ∧
    (∀ v w, (Pos v ∨ Neg v) → (Pos w ∨ Neg w) → (∀ c, Comp c → (One v c ↔ One w c)) →
      v = w)

end Generic

section Transport

variable {A B : Type} (u : B ≃ A) {k : ℕ}
  {PB NB CB XB IB : B → Prop} {OB : B → B → Prop}
  {PA NA CA XA IA : A → Prop} {OA : A → A → Prop}
  (hP : ∀ b, PB b ↔ PA (u b)) (hN : ∀ b, NB b ↔ NA (u b)) (hC : ∀ b, CB b ↔ CA (u b))
  (hO : ∀ b b', OB b b' ↔ OA (u b) (u b'))

include hC hO in
theorem hdist_equiv {zB : B → Prop} {zA : A → Prop} (hz : ∀ b, zB b ↔ zA (u b)) (v : B) :
    hdist CB OB zB v = hdist CA OA zA (u v) :=
  ncard_setOf_equiv u fun b => by rw [hC, hz, hO]

include hP hN hC hO in
theorem knnPosOn_of_equiv {zB : B → Prop} {zA : A → Prop} (hz : ∀ b, zB b ↔ zA (u b)) :
    KnnPosOn k PB NB CB OB zB → KnnPosOn k PA NA CA OA zA := by
  rintro ⟨T, hT, hcard, hmaj, hd⟩
  refine ⟨u '' T, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    have := hT hb
    simp only [Set.mem_ofPred_eq, hP, hN] at this ⊢
    exact this
  · rw [ncard_image_equiv]; exact hcard
  · have : {a | a ∈ u '' T ∧ PA a}.ncard = {b | b ∈ T ∧ PB b}.ncard :=
      (ncard_setOf_equiv u fun b => by
        rw [hP]; simp).symm
    rw [this]; exact hmaj
  · rintro _ ⟨y, hy, rfl⟩ w hw hwT
    have hw' : PB (u.symm w) ∨ NB (u.symm w) := by
      rw [hP, hN]; simpa using hw
    have hwT' : u.symm w ∉ T := fun h => hwT ⟨_, h, by simp⟩
    have := hd y hy _ hw' hwT'
    rw [hdist_equiv u hC hO hz, hdist_equiv u hC hO hz] at this
    simpa using this

include hP hN hC hO in
theorem knnPosOn_equiv_iff {zB : B → Prop} {zA : A → Prop} (hz : ∀ b, zB b ↔ zA (u b)) :
    KnnPosOn k PB NB CB OB zB ↔ KnnPosOn k PA NA CA OA zA := by
  refine ⟨knnPosOn_of_equiv u hP hN hC hO hz, knnPosOn_of_equiv u.symm ?_ ?_ ?_ ?_ ?_⟩ <;>
    intros <;> simp [hP, hN, hC, hO, hz]

include hP hN hC hO in
theorem checkOn_equiv_iff (hX : ∀ b, XB b ↔ XA (u b)) (hI : ∀ b, IB b ↔ IA (u b)) :
    CheckOn k PB NB CB XB IB OB ↔ CheckOn k PA NA CA XA IA OA := by
  have hvec : {b | PB b ∨ NB b}.ncard = {a | PA a ∨ NA a}.ncard :=
    ncard_setOf_equiv u fun b => by rw [hP, hN]
  unfold CheckOn SufficientOn
  rw [hvec, u.finite_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h zA hzA => ?_, fun h zB hzB => ?_⟩)
  · have e1 := knnPosOn_equiv_iff (k := k) u hP hN hC hO hX
    have e2 := knnPosOn_equiv_iff (k := k) u hP hN hC hO (zB := fun b => zA (u b))
      (fun b => Iff.rfl)
    rw [← e1, ← e2]
    exact h _ fun c hc hi => hzA _ ((hC c).mp hc) ((hI c).mp hi) |>.trans (hX c).symm
  · have e1 := knnPosOn_equiv_iff (k := k) u hP hN hC hO hX
    have e2 := knnPosOn_equiv_iff (k := k) u hP hN hC hO (zB := zB) (zA := fun a => zB (u.symm a))
      (fun b => by simp)
    rw [e1, e2]
    refine h _ fun c hc hi => ?_
    have := hzB (u.symm c) (by rw [hC]; simpa using hc) (by rw [hI]; simpa using hi)
    rw [this, hX]; simp

end Transport

/-! ### The problem on structures -/

fo_predicates Language.sufficientReason sr

/-- `k-Check Sufficient Reason({0,1}, D_H)` on finite structures: the structure
has at least `k` vectors and the components marked `inX` form a sufficient
reason for `x̄` with respect to the optimistic `k`-NN classifier of the
vectors marked `isPos` (`S⁺`) and `isNeg` (`S⁻`), under the Hamming distance
on the components. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => CheckOn q.1 (SRIsPos (A := A)) SRIsNeg SRComp SRXOne SRInX SROne
  iso_invariant := fun {_ _} _ _ e =>
    (checkOn_equiv_iff e.symm.toEquiv
      (fun b => relMap_equiv₁ e.symm srIsPos b) (fun b => relMap_equiv₁ e.symm srIsNeg b)
      (fun b => relMap_equiv₁ e.symm srComp b) (fun b b' => relMap_equiv₂ e.symm srOne b b')
      (fun b => relMap_equiv₁ e.symm srXOne b) (fun b => relMap_equiv₁ e.symm srInX b)).symm

/-- The well-formedness sentence: some component exists, `X` consists of
components, every vector has exactly the components as coordinates, and
distinct vectors differ at some component. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  fo% (∃ c, srComp(c)) ∧ (∀ c, srInX(c) → srComp(c)) ∧
    (∀ v c, srIsPos(v) ∨ srIsNeg(v) → (srDefd(v, c) ↔ srComp(c))) ∧
    (∀ v w, srIsPos(v) ∨ srIsNeg(v) → srIsPos(w) ∨ srIsNeg(w) →
      (∀ c, srComp(c) → (srOne(v, c) ↔ srOne(w, c))) → v ≐ w)

/-- The well-formed structures, those satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence (q : Problem.Param) {A : Type} [(L q).Structure A] :
    A ⊨ wfSentence q ↔
      WFOn (SRIsPos (A := A)) SRIsNeg SRComp SRInX SROne SRDefd := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Formula.realize_sup, Formula.realize_iff,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, WFOn, SRIsPos, SRIsNeg, SRComp, SRInX,
    SROne, SRDefd]
  simp only [Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]

/-! ### Correspondence with the concrete semantics -/

theorem hamming_cons (a b : Bool) (y u : List Bool) :
    Problem.hamming (a :: y) (b :: u) = (if a ≠ b then 1 else 0) + Problem.hamming y u := by
  unfold Problem.hamming
  by_cases h : a = b <;> simp [h]; omega

theorem hamming_eq_card : ∀ (y u : List Bool), y.length = u.length →
    Problem.hamming y u = ((Finset.range y.length).filter fun j => y[j]? ≠ u[j]?).card
  | [], [], _ => by simp [Problem.hamming]
  | a :: y, b :: u, h => by
    rw [hamming_cons, hamming_eq_card y u (by simpa using h), Finset.card_filter,
      Finset.card_filter, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

section Correspondence

variable {A : Type} (Pos Neg Comp XOne InX : A → Prop) (One : A → A → Prop)
  (I : Problem.Instance) (ec : Fin I.x.length → A) (ev : A → List Bool)

/-- A correspondence between a structure (given by its predicates) and a
concrete instance: `ec` enumerates the components, `ev` reads the vectors as
lists of bits. -/
structure Corresp : Prop where
  ec_inj : Function.Injective ec
  comp_iff : ∀ a, Comp a ↔ ∃ j, ec j = a
  ev_inj : ∀ a b, (Pos a ∨ Neg a) → (Pos b ∨ Neg b) → ev a = ev b → a = b
  pos_iff : ∀ a, (Pos a ∨ Neg a) → (Pos a ↔ ev a ∈ I.pos)
  neg_iff : ∀ a, (Pos a ∨ Neg a) → (Neg a ↔ ev a ∈ I.neg)
  surj : ∀ u ∈ I.pos ∪ I.neg, ∃ a, (Pos a ∨ Neg a) ∧ ev a = u
  len : ∀ a, (Pos a ∨ Neg a) → (ev a).length = I.x.length
  one_iff : ∀ a, (Pos a ∨ Neg a) → ∀ j : Fin I.x.length,
    (One a (ec j) ↔ (ev a)[j.1]? = some true)
  xOne_iff : ∀ j : Fin I.x.length, XOne (ec j) ↔ I.x[j.1]? = some true
  inX_iff : ∀ j : Fin I.x.length, InX (ec j) ↔ j.1 + 1 ∈ I.X
  X_range : ∀ i ∈ I.X, 1 ≤ i ∧ i ≤ I.x.length

variable {Pos Neg Comp XOne InX One I ec ev}

theorem Corresp.injOn (hc : Corresp Pos Neg Comp XOne InX One I ec ev) :
    Set.InjOn ev {a | Pos a ∨ Neg a} :=
  fun a ha b hb h => hc.ev_inj a b ha hb h

theorem Corresp.image (hc : Corresp Pos Neg Comp XOne InX One I ec ev) :
    ev '' {a | Pos a ∨ Neg a} = ↑(I.pos ∪ I.neg) := by
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases (show Pos a ∨ Neg a from ha) with h | h
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ ((hc.pos_iff a ha).mp h))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ ((hc.neg_iff a ha).mp h))
  · intro hu
    obtain ⟨a, ha, rfl⟩ := hc.surj u (Finset.mem_coe.mp hu)
    exact ⟨a, ha, rfl⟩

theorem Corresp.mem_union (hc : Corresp Pos Neg Comp XOne InX One I ec ev) {a : A}
    (ha : Pos a ∨ Neg a) : ev a ∈ I.pos ∪ I.neg :=
  Finset.mem_coe.mp (hc.image ▸ Set.mem_image_of_mem ev ha)

theorem Corresp.vec_ncard (hc : Corresp Pos Neg Comp XOne InX One I ec ev) :
    {a | Pos a ∨ Neg a}.ncard = (I.pos ∪ I.neg).card := by
  rw [← Set.InjOn.ncard_image hc.injOn, hc.image, Set.ncard_coe_finset]

theorem Corresp.hdist_eq (hc : Corresp Pos Neg Comp XOne InX One I ec ev) {z : A → Prop}
    {y : List Bool} (hy : y.length = I.x.length)
    (hz : ∀ j : Fin I.x.length, z (ec j) ↔ y[j.1]? = some true) {a : A}
    (ha : Pos a ∨ Neg a) : hdist Comp One z a = Problem.hamming y (ev a) := by
  have hlen := hc.len a ha
  have hset : {c | Comp c ∧ ¬(z c ↔ One a c)} =
      ec '' ↑(Finset.univ.filter fun j : Fin I.x.length =>
        ¬(y[j.1]? = some true ↔ (ev a)[j.1]? = some true)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image]
    constructor
    · rintro ⟨hcomp, hne⟩
      obtain ⟨j, rfl⟩ := (hc.comp_iff c).mp hcomp
      exact ⟨j, by rwa [← hz, ← hc.one_iff a ha], rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(hc.comp_iff _).mpr ⟨j, rfl⟩, by rwa [hz, hc.one_iff a ha]⟩
  unfold hdist
  rw [hset, Set.ncard_image_of_injective _ hc.ec_inj, Set.ncard_coe_finset,
    hamming_eq_card y (ev a) (by omega), Finset.card_filter, Finset.card_filter]
  rw [Fin.sum_univ_eq_sum_range (fun i => if ¬(y[i]? = some true ↔ (ev a)[i]? = some true)
    then 1 else 0), hy]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i < I.x.length := Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  generalize y[i] = b1
  generalize (ev a)[i] = b2
  cases b1 <;> cases b2 <;> simp

theorem Corresp.knnPos_iff [Finite A] (hc : Corresp Pos Neg Comp XOne InX One I ec ev)
    (k : ℕ) {z : A → Prop} {y : List Bool} (hy : y.length = I.x.length)
    (hz : ∀ j : Fin I.x.length, z (ec j) ↔ y[j.1]? = some true) :
    KnnPosOn k Pos Neg Comp One z ↔ Problem.knnPos k I.pos I.neg y := by
  classical
  constructor
  · rintro ⟨T, hT, hcard, hmaj, hd⟩
    have hfin : (ev '' T).Finite := (Set.toFinite T).image ev
    refine ⟨hfin.toFinset, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [Set.Finite.mem_toFinset] at hu
      obtain ⟨a, ha, rfl⟩ := hu
      exact hc.mem_union (hT ha)
    · rw [← Set.ncard_eq_toFinset_card _ hfin, Set.InjOn.ncard_image (hc.injOn.mono hT),
        hcard]
    · have : ↑(hfin.toFinset.filter fun t => t ∈ I.pos) = ev '' {a | a ∈ T ∧ Pos a} := by
        ext u
        simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_image,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hu⟩
          exact ⟨a, ⟨ha, (hc.pos_iff a (hT ha)).mpr hu⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, (hc.pos_iff a (hT ha)).mp hp⟩
      rw [← Set.ncard_coe_finset, this,
        Set.InjOn.ncard_image (hc.injOn.mono (show {a | a ∈ T ∧ Pos a} ⊆ _ from fun _ ha => hT ha.1))]
      exact hmaj
    · intro y' hy' w' hw'
      rw [Set.Finite.mem_toFinset] at hy'
      obtain ⟨a, ha, rfl⟩ := hy'
      obtain ⟨hw'u, hw'T⟩ := Finset.mem_sdiff.mp hw'
      obtain ⟨b, hb, rfl⟩ := hc.surj w' hw'u
      have hbT : b ∉ T := fun h => hw'T ((Set.Finite.mem_toFinset hfin).mpr ⟨b, h, rfl⟩)
      rw [← hc.hdist_eq hy hz (hT ha), ← hc.hdist_eq hy hz hb]
      exact hd a ha b hb hbT
  · rintro ⟨T', hT', hcard, hmaj, hd⟩
    set T : Set A := {a | (Pos a ∨ Neg a) ∧ ev a ∈ T'} with hTdef
    have himg : ev '' T = ↑T' := by
      ext u
      constructor
      · rintro ⟨a, ⟨_, h⟩, rfl⟩
        exact h
      · intro hu
        obtain ⟨a, ha, rfl⟩ := hc.surj u (hT' hu)
        exact ⟨a, ⟨ha, hu⟩, rfl⟩
    have hTV : T ⊆ {a | Pos a ∨ Neg a} := fun a ha => ha.1
    refine ⟨T, hTV, ?_, ?_, ?_⟩
    · rw [← Set.InjOn.ncard_image (hc.injOn.mono hTV), himg, Set.ncard_coe_finset, hcard]
    · have : ev '' {a | a ∈ T ∧ Pos a} = ↑(T'.filter fun t => t ∈ I.pos) := by
        ext u
        simp only [Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq, hTdef]
        constructor
        · rintro ⟨a, ⟨⟨hv, ha⟩, hp⟩, rfl⟩
          exact ⟨ha, (hc.pos_iff a hv).mp hp⟩
        · rintro ⟨hu, hp⟩
          obtain ⟨a, ha, rfl⟩ := hc.surj u (hT' hu)
          exact ⟨a, ⟨⟨ha, hu⟩, (hc.pos_iff a ha).mpr hp⟩, rfl⟩
      rw [← Set.InjOn.ncard_image (hc.injOn.mono (show {a | a ∈ T ∧ Pos a} ⊆ _ from fun _ ha => hTV ha.1)), this,
        Set.ncard_coe_finset]
      exact hmaj
    · rintro a ⟨ha, haT⟩ w hw hwT
      rw [hc.hdist_eq hy hz ha, hc.hdist_eq hy hz hw]
      refine hd _ haT _ (Finset.mem_sdiff.mpr ⟨hc.mem_union hw, fun h => hwT ⟨hw, h⟩⟩)

theorem Corresp.sufficient_iff [Finite A] (hc : Corresp Pos Neg Comp XOne InX One I ec ev)
    (k : ℕ) :
    SufficientOn k Pos Neg Comp XOne InX One ↔
      Problem.IsSufficientReason k I.pos I.neg I.x I.X := by
  classical
  have hxx := hc.knnPos_iff k (z := XOne) (y := I.x) rfl hc.xOne_iff
  constructor
  · intro h y hy hagree
    let z : A → Prop := fun a => ∃ j : Fin I.x.length, ec j = a ∧ y[j.1]? = some true
    have hz : ∀ j : Fin I.x.length, z (ec j) ↔ y[j.1]? = some true := fun j =>
      ⟨fun ⟨j', hj', h'⟩ => hc.ec_inj hj' ▸ h', fun h' => ⟨j, rfl, h'⟩⟩
    rw [← hxx, ← hc.knnPos_iff k hy hz]
    refine h z fun c hcomp hin => ?_
    obtain ⟨j, rfl⟩ := (hc.comp_iff c).mp hcomp
    have hj := hagree (j.1 + 1) ((hc.inX_iff j).mp hin)
    simp only [Nat.add_sub_cancel] at hj
    rw [hz, hc.xOne_iff, hj]
  · intro h z hz
    let y : List Bool := List.ofFn fun j : Fin I.x.length => decide (z (ec j))
    have hy : y.length = I.x.length := List.length_ofFn
    have hzy : ∀ j : Fin I.x.length, z (ec j) ↔ y[j.1]? = some true := fun j => by
      simp [y]
    rw [hxx, hc.knnPos_iff k hy hzy]
    refine h y hy fun i hi => ?_
    obtain ⟨h1, h2⟩ := hc.X_range i hi
    let j : Fin I.x.length := ⟨i - 1, by omega⟩
    have hji : j.1 + 1 = i := by simp [j]; omega
    have hagree := hz (ec j) ((hc.comp_iff _).mpr ⟨j, rfl⟩) ((hc.inX_iff j).mpr (hji ▸ hi))
    have hx : I.x[i - 1]'(by omega) = true ↔ XOne (ec j) := by
      rw [hc.xOne_iff j]
      simp [j, List.getElem?_eq_getElem (show i - 1 < I.x.length by omega)]
    have hy' : y[i - 1]'(by omega) = true ↔ z (ec j) := by simp [y, j]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    exact Bool.eq_iff_iff.mpr (hx.trans (hagree.symm.trans hy'.symm))

theorem Corresp.checkOn_iff [Finite A] (hc : Corresp Pos Neg Comp XOne InX One I ec ev)
    (q : Problem.Param) (hn : 0 < I.x.length) :
    CheckOn q.1 Pos Neg Comp XOne InX One ↔ Problem.IsYes q I := by
  unfold CheckOn Problem.IsYes Problem.WellFormed
  rw [hc.vec_ncard, hc.sufficient_iff]
  have hlen : ∀ u ∈ I.pos ∪ I.neg, u.length = I.x.length := fun u hu => by
    obtain ⟨a, ha, rfl⟩ := hc.surj u hu
    exact hc.len a ha
  constructor
  · rintro ⟨-, hk, hs⟩
    exact ⟨⟨hn, fun v hv => hlen v (Finset.mem_union_left _ hv),
      fun v hv => hlen v (Finset.mem_union_right _ hv), hc.X_range, hk⟩, hs⟩
  · rintro ⟨⟨-, -, -, -, hk⟩, hs⟩
    exact ⟨inferInstance, hk, hs⟩

theorem Corresp.distinct (hc : Corresp Pos Neg Comp XOne InX One I ec ev) :
    ∀ v w, (Pos v ∨ Neg v) → (Pos w ∨ Neg w) → (∀ c, Comp c → (One v c ↔ One w c)) →
      v = w := by
  intro v w hv hw h
  refine hc.ev_inj v w hv hw (List.ext_getElem? fun i => ?_)
  by_cases hi : i < I.x.length
  · have e := (hc.one_iff v hv ⟨i, hi⟩).symm.trans
      ((h _ ((hc.comp_iff _).mpr ⟨_, rfl⟩)).trans (hc.one_iff w hw ⟨i, hi⟩))
    rw [List.getElem?_eq_getElem (by rw [hc.len v hv]; exact hi),
      List.getElem?_eq_getElem (by rw [hc.len w hw]; exact hi)] at e ⊢
    simp only [Option.some.injEq] at e ⊢
    exact Bool.eq_iff_iff.mpr e
  · rw [List.getElem?_eq_none (by rw [hc.len v hv]; omega),
      List.getElem?_eq_none (by rw [hc.len w hw]; omega)]

end Correspondence

/-! ### The encoding -/

/-- The largest position of the encoding of an instance: the maximum of the
dimension `|x̄|`, of the lengths of the vectors of `S⁺ ∪ S⁻`, and of the
indices of `X`, each index `i` being first capped to `min i (size I)`. -/
def bound (I : Problem.Instance) : ℕ :=
  max I.x.length
    (max ((I.pos ∪ I.neg).sup List.length) (I.X.sup fun i => min i (Problem.size I)))

/-- The universe of the encoding of an instance: the positions `0, …, bound I`
(on the left) and the vectors of `S⁺ ∪ S⁻` (on the right). -/
abbrev Univ (I : Problem.Instance) : Type :=
  Fin (bound I + 1) ⊕ {u : List Bool // u ∈ I.pos ∪ I.neg}

/-- `isPos`: the right elements whose vector is in `S⁺`. -/
def encIsPos (I : Problem.Instance) : Univ I → Bool
  | .inl _ => false
  | .inr u => decide (u.1 ∈ I.pos)

/-- `isNeg`: the right elements whose vector is in `S⁻`. -/
def encIsNeg (I : Problem.Instance) : Univ I → Bool
  | .inl _ => false
  | .inr u => decide (u.1 ∈ I.neg)

/-- `comp`: the positions `1, …, |x̄|`. -/
def encComp (I : Problem.Instance) : Univ I → Bool
  | .inl p => decide (1 ≤ p.1 ∧ p.1 ≤ I.x.length)
  | .inr _ => false

/-- `xOne`: the positions `p ≥ 1` at which `x̄` has bit `1` (component `p` is
the list entry at index `p - 1`). -/
def encXOne (I : Problem.Instance) : Univ I → Bool
  | .inl p => decide (1 ≤ p.1 ∧ I.x[p.1 - 1]? = some true)
  | .inr _ => false

/-- `inX`: the positions `min i (size I)` for `i ∈ X`. -/
def encInX (I : Problem.Instance) : Univ I → Bool
  | .inl p => decide (p.1 ∈ I.X.image fun i => min i (Problem.size I))
  | .inr _ => false

/-- `one v p`: the vector `v` has bit `1` at position `p ≥ 1`. -/
def encOne (I : Problem.Instance) : Univ I → Univ I → Bool
  | .inr u, .inl p => decide (1 ≤ p.1 ∧ u.1[p.1 - 1]? = some true)
  | _, _ => false

/-- `defd v p`: the position `p` is one of `1, …, |v|`. -/
def encDefd (I : Problem.Instance) : Univ I → Univ I → Bool
  | .inr u, .inl p => decide (1 ≤ p.1 ∧ p.1 ≤ u.1.length)
  | _, _ => false

/-- The encoder: the relations of the encoded structure, as computations. -/
def encRel (I : Problem.Instance) {n : ℕ} (R : Language.sufficientReason.Relations n)
    (x : Fin n → Univ I) : Bool :=
  match n, R with
  | _, .isPos => encIsPos I (x 0)
  | _, .isNeg => encIsNeg I (x 0)
  | _, .comp => encComp I (x 0)
  | _, .xOne => encXOne I (x 0)
  | _, .inX => encInX I (x 0)
  | _, .one => encOne I (x 0) (x 1)
  | _, .defd => encDefd I (x 0) (x 1)

theorem x_length_lt_size (I : Problem.Instance) : I.x.length < Problem.size I := by
  unfold Problem.size; omega

theorem length_le_size {I : Problem.Instance} {u : List Bool} (hu : u ∈ I.pos ∪ I.neg) :
    u.length + 1 ≤ Problem.size I := by
  unfold Problem.size
  rcases Finset.mem_union.mp hu with h | h
  · have := Finset.single_le_sum (f := fun v : List Bool => v.length + 1)
      (fun _ _ => Nat.zero_le _) h
    omega
  · have := Finset.single_le_sum (f := fun v : List Bool => v.length + 1)
      (fun _ _ => Nat.zero_le _) h
    omega

theorem natSize_le_size {I : Problem.Instance} {i : ℕ} (hi : i ∈ I.X) :
    Nat.size i + 1 ≤ Problem.size I := by
  unfold Problem.size
  have := Finset.single_le_sum (f := fun i : ℕ => Nat.size i + 1)
    (fun _ _ => Nat.zero_le _) hi
  omega

theorem length_le_bound {I : Problem.Instance} {u : List Bool} (hu : u ∈ I.pos ∪ I.neg) :
    u.length ≤ bound I :=
  le_trans (Finset.le_sup (f := List.length) hu) (le_trans (le_max_left _ _) (le_max_right _ _))

theorem cap_le_bound {I : Problem.Instance} {i : ℕ} (hi : i ∈ I.X) :
    min i (Problem.size I) ≤ bound I :=
  le_trans (Finset.le_sup (f := fun i => min i (Problem.size I)) hi)
    (le_trans (le_max_right _ _) (le_max_right _ _))

theorem x_length_le_bound (I : Problem.Instance) : I.x.length ≤ bound I := le_max_left _ _

theorem bound_le_size (I : Problem.Instance) : bound I ≤ Problem.size I := by
  unfold bound
  refine max_le (le_of_lt (x_length_lt_size I)) (max_le ?_ ?_)
  · exact Finset.sup_le fun u hu => by have := length_le_size hu; omega
  · exact Finset.sup_le fun i _ => min_le_right _ _

theorem card_union_le_size (I : Problem.Instance) :
    (I.pos ∪ I.neg).card ≤ Problem.size I := by
  have h1 : I.pos.card ≤ I.pos.sum fun v => v.length + 1 := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun _ _ => by omega
  have h2 : I.neg.card ≤ I.neg.sum fun v => v.length + 1 := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun _ _ => by omega
  have := Finset.card_union_le I.pos I.neg
  unfold Problem.size; omega

theorem card_X_le_bound (I : Problem.Instance) : I.X.card ≤ bound I + 1 := by
  by_cases h : Problem.size I ≤ bound I
  · have h1 : I.X.card ≤ I.X.sum fun i => Nat.size i + 1 := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun _ _ => by omega
    have : (I.X.sum fun i => Nat.size i + 1) ≤ Problem.size I := by
      unfold Problem.size; omega
    omega
  · have hsub : I.X ⊆ Finset.range (bound I + 1) := fun i hi => by
      have := cap_le_bound hi
      rw [Finset.mem_range]
      by_contra hc
      have : min i (Problem.size I) = Problem.size I := min_eq_right (by omega)
      omega
    simpa using Finset.card_le_card hsub

theorem natSize_le_bound {I : Problem.Instance} {i : ℕ} (hi : i ∈ I.X) :
    Nat.size i ≤ bound I := by
  have h1 : Nat.size i ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 := natSize_le_size hi
  have h3 := cap_le_bound hi
  have : Nat.size i ≤ min i (Problem.size I) := le_min h1 (by omega)
  omega

theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = bound I + 1 + (I.pos ∪ I.neg).card := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_coe]

theorem size_le_card (I : Problem.Instance) :
    Problem.size I ≤ 4 * (Nat.card (Univ I) + 1) ^ 2 := by
  rw [card_univ]
  set B := bound I
  set M := (I.pos ∪ I.neg).card
  have hp : (I.pos.sum fun v => v.length + 1) ≤ M * (B + 1) := by
    calc (I.pos.sum fun v => v.length + 1) ≤ I.pos.sum fun _ => B + 1 :=
          Finset.sum_le_sum fun v hv => by
            have := length_le_bound (Finset.mem_union_left I.neg hv); omega
      _ = I.pos.card * (B + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M * (B + 1) := Nat.mul_le_mul_right _
          (Finset.card_le_card Finset.subset_union_left)
  have hn : (I.neg.sum fun v => v.length + 1) ≤ M * (B + 1) := by
    calc (I.neg.sum fun v => v.length + 1) ≤ I.neg.sum fun _ => B + 1 :=
          Finset.sum_le_sum fun v hv => by
            have := length_le_bound (Finset.mem_union_right I.pos hv); omega
      _ = I.neg.card * (B + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M * (B + 1) := Nat.mul_le_mul_right _
          (Finset.card_le_card Finset.subset_union_right)
  have hX : (I.X.sum fun i => Nat.size i + 1) ≤ (B + 1) * (B + 1) := by
    calc (I.X.sum fun i => Nat.size i + 1) ≤ I.X.sum fun _ => B + 1 :=
          Finset.sum_le_sum fun i hi => by have := natSize_le_bound hi; omega
      _ = I.X.card * (B + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (B + 1) * (B + 1) := Nat.mul_le_mul_right _ (card_X_le_bound I)
  have hx := x_length_le_bound I
  have hs : Problem.size I ≤ M * (B + 1) + M * (B + 1) + (B + 1) + (B + 1) * (B + 1) := by
    unfold Problem.size; omega
  refine le_trans hs ?_
  nlinarith

/-- The encoding of instances by finite structures: positions `0, …, bound I`
and one element per vector of `S⁺ ∪ S⁻`, with the relations of `encRel`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encRel I R x
  card_le := Encoding.linear_bound (c := 2) fun I => by
    rw [card_univ]
    have := bound_le_size I
    have := card_union_le_size I
    omega
  le_card := ⟨4, 2, size_le_card⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ### Faithfulness -/

/-- The components of an encoded instance: index `j` is the position `j + 1`. -/
def encEc (I : Problem.Instance) (j : Fin I.x.length) : Univ I :=
  .inl ⟨j.1 + 1, by have := x_length_le_bound I; omega⟩

/-- The vector of an element of an encoded instance (`[]` for positions). -/
def encEv (I : Problem.Instance) : Univ I → List Bool
  | .inl _ => []
  | .inr u => u.1

theorem cap_eq_of_le {I : Problem.Instance} {i : ℕ} (hi : i ≤ I.x.length) :
    min i (Problem.size I) = i :=
  min_eq_left (by have := x_length_lt_size I; omega)

theorem enc_corresp {k : ℕ} (I : Problem.Instance) (hw : Problem.WellFormed k I) :
    Corresp (fun a => encIsPos I a = true) (fun a => encIsNeg I a = true)
      (fun a => encComp I a = true) (fun a => encXOne I a = true)
      (fun a => encInX I a = true) (fun a b => encOne I a b = true) I (encEc I) (encEv I) := by
  obtain ⟨hn, hpos, hneg, hX, -⟩ := hw
  refine
    { ec_inj := ?_, comp_iff := ?_, ev_inj := ?_, pos_iff := ?_, neg_iff := ?_, surj := ?_,
      len := ?_, one_iff := ?_, xOne_iff := ?_, inX_iff := ?_, X_range := hX }
  · intro j j' h
    simp only [encEc, Sum.inl.injEq, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · rintro (p | u)
    · simp only [encComp, decide_eq_true_eq, encEc, Sum.inl.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨p.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨j, rfl⟩
        exact ⟨by simp, by simp⟩
    · simp [encComp, encEc]
  · rintro (p | u) (p' | u') ha hb h
    · simp [encIsPos, encIsNeg] at ha
    · simp [encIsPos, encIsNeg] at ha
    · simp [encIsPos, encIsNeg] at hb
    · simp only [encEv] at h
      exact congrArg Sum.inr (Subtype.ext h)
  · rintro (p | u) ha
    · simp [encIsPos, encIsNeg] at ha
    · simp [encIsPos, encEv]
  · rintro (p | u) ha
    · simp [encIsPos, encIsNeg] at ha
    · simp [encIsNeg, encEv]
  · intro u hu
    refine ⟨.inr ⟨u, hu⟩, ?_, rfl⟩
    rcases Finset.mem_union.mp hu with h | h
    · left; simpa [encIsPos] using h
    · right; simpa [encIsNeg] using h
  · rintro (p | ⟨u, hu⟩) ha
    · simp [encIsPos, encIsNeg] at ha
    · rcases Finset.mem_union.mp hu with h | h
      · exact hpos u h
      · exact hneg u h
  · rintro (p | u) ha j
    · simp [encIsPos, encIsNeg] at ha
    · simp [encOne, encEc, encEv]
  · intro j
    simp [encXOne, encEc]
  · intro j
    simp only [encInX, encEc, decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, he⟩
      rw [cap_eq_of_le (hX i hi).2] at he
      exact he ▸ hi
    · intro h
      exact ⟨_, h, cap_eq_of_le (by omega)⟩

theorem enc_wf {k : ℕ} (I : Problem.Instance) (hw : Problem.WellFormed k I) :
    WFOn (fun a => encIsPos I a = true) (fun a => encIsNeg I a = true)
      (fun a => encComp I a = true) (fun a => encInX I a = true)
      (fun a b => encOne I a b = true) (fun a b => encDefd I a b = true) := by
  have hc := enc_corresp I hw
  obtain ⟨hn, hpos, hneg, hX, -⟩ := hw
  refine ⟨⟨encEc I ⟨0, hn⟩, (hc.comp_iff _).mpr ⟨_, rfl⟩⟩, ?_, ?_, hc.distinct⟩
  · rintro (p | u) h
    · simp only [encInX, decide_eq_true_eq, Finset.mem_image] at h
      obtain ⟨i, hi, he⟩ := h
      rw [cap_eq_of_le (hX i hi).2] at he
      simp only [encComp, decide_eq_true_eq, ← he]
      exact hX i hi
    · simp [encInX] at h
  · rintro (p | ⟨u, hu⟩) c hv
    · simp [encIsPos, encIsNeg] at hv
    · have hl : u.length = I.x.length := by
        rcases Finset.mem_union.mp hu with h | h
        · exact hpos u h
        · exact hneg u h
      rcases c with p | u'
      · simp [encDefd, encComp, hl]
      · simp [encDefd, encComp]

theorem enc_wellFormed_of {k : ℕ} (I : Problem.Instance)
    (h : WFOn (fun a => encIsPos I a = true) (fun a => encIsNeg I a = true)
      (fun a => encComp I a = true) (fun a => encInX I a = true)
      (fun a b => encOne I a b = true) (fun a b => encDefd I a b = true))
    (hk : k ≤ {a : Univ I | encIsPos I a = true ∨ encIsNeg I a = true}.ncard) :
    Problem.WellFormed k I := by
  obtain ⟨⟨c, hc⟩, hX, hD, -⟩ := h
  have hlen : ∀ u (hu : u ∈ I.pos ∪ I.neg), u.length = I.x.length := by
    intro u hu
    have hv : encIsPos I (.inr ⟨u, hu⟩) = true ∨ encIsNeg I (.inr ⟨u, hu⟩) = true := by
      rcases Finset.mem_union.mp hu with h | h
      · left; simpa [encIsPos] using h
      · right; simpa [encIsNeg] using h
    rcases Nat.lt_trichotomy u.length I.x.length with h | h | h
    · have hb := x_length_le_bound I
      have := (hD _ (.inl ⟨I.x.length, by omega⟩) hv)
      simp [encDefd, encComp] at this
      omega
    · exact h
    · have hb := length_le_bound hu
      have := (hD _ (.inl ⟨u.length, by omega⟩) hv)
      simp [encDefd, encComp] at this
      omega
  refine ⟨?_, fun u hu => hlen u (Finset.mem_union_left _ hu),
    fun u hu => hlen u (Finset.mem_union_right _ hu), ?_, ?_⟩
  · rcases c with p | u
    · simp [encComp] at hc; omega
    · simp [encComp] at hc
  · intro i hi
    have hb := cap_le_bound hi
    have := hX (.inl ⟨min i (Problem.size I), by omega⟩)
      (by simp only [encInX, decide_eq_true_eq, Finset.mem_image]; exact ⟨i, hi, rfl⟩)
    simp only [encComp, decide_eq_true_eq] at this
    have hs := x_length_lt_size I
    have : min i (Problem.size I) = i := by
      rcases le_total i (Problem.size I) with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at this; omega
    omega
  · have : {a : Univ I | encIsPos I a = true ∨ encIsNeg I a = true} = Set.range Sum.inr := by
      ext a
      rcases a with p | ⟨u, hu⟩
      · simp [encIsPos, encIsNeg]
      · simp only [encIsPos, encIsNeg, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_range,
          Sum.inr.injEq, exists_eq, iff_true]
        exact Finset.mem_union.mp hu
    rw [this, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_coe] at hk
    exact hk

theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  change Problem.IsYes q I ↔
    ((encoding q).Univ I ⊨ wfSentence q) ∧
      CheckOn q.1 (fun a => encIsPos I a = true) (fun a => encIsNeg I a = true)
      (fun a => encComp I a = true) (fun a => encXOne I a = true)
      (fun a => encInX I a = true) (fun a b => encOne I a b = true)
  rw [realize_wfSentence]
  change _ ↔ WFOn (fun a => encIsPos I a = true) (fun a => encIsNeg I a = true)
      (fun a => encComp I a = true) (fun a => encInX I a = true)
      (fun a b => encOne I a b = true) (fun a b => encDefd I a b = true) ∧ _
  constructor
  · intro h
    exact ⟨enc_wf I h.1, ((enc_corresp I h.1).checkOn_iff q h.1.1).mpr h⟩
  · rintro ⟨hW, hP⟩
    have hw := enc_wellFormed_of I hW hP.2.1
    exact ((enc_corresp I hw).checkOn_iff q hw.1).mp hP

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Language.sufficientReason)

/-- The components of a presented structure. -/
def decComps : Finset (Fin S.card) :=
  Finset.univ.filter fun c => S.relBool srComp ![c]

/-- The `j`-th component of a presented structure, in the order of
`Fin S.card`. -/
def decEc (j : Fin (decComps S).card) : Fin S.card :=
  (decComps S).orderEmbOfFin rfl j

/-- The bits of an element on the components, as a list. -/
def decBits (v : Fin S.card) : List Bool :=
  List.ofFn fun j => S.relBool srOne ![v, decEc S j]

/-- The instance read off a presented structure: `x̄` and the vectors are read
on the components in increasing order, `S⁺` and `S⁻` are the vectors of the
elements marked `isPos` and `isNeg`, and `X` is the set of indices (from `1`)
of the components marked `inX`. -/
def decodeInst : Problem.Instance where
  pos := (Finset.univ.filter fun v => S.relBool srIsPos ![v]).image (decBits S)
  neg := (Finset.univ.filter fun v => S.relBool srIsNeg ![v]).image (decBits S)
  x := List.ofFn fun j => S.relBool srXOne ![decEc S j]
  X := (Finset.univ.filter fun j : Fin (decComps S).card => S.relBool srInX ![decEc S j]).image
    fun j => j.1 + 1

/-- The well-formedness test of `wfSentence`, computed on the tables. -/
def wfCheck : Bool :=
  decide ((∃ c, S.relBool srComp ![c] = true) ∧
    (∀ c, S.relBool srInX ![c] = true → S.relBool srComp ![c] = true) ∧
    (∀ v c, (S.relBool srIsPos ![v] = true ∨ S.relBool srIsNeg ![v] = true) →
      (S.relBool srDefd ![v, c] = true ↔ S.relBool srComp ![c] = true)) ∧
    (∀ v w, (S.relBool srIsPos ![v] = true ∨ S.relBool srIsNeg ![v] = true) →
      (S.relBool srIsPos ![w] = true ∨ S.relBool srIsNeg ![w] = true) →
      (∀ c, S.relBool srComp ![c] = true →
        (S.relBool srOne ![v, c] = true ↔ S.relBool srOne ![w, c] = true)) → v = w))

/-- The decoder: `none` unless the presented structure is well formed. -/
def decode : Option Problem.Instance :=
  if wfCheck S then some (decodeInst S) else none

theorem wfCheck_iff : wfCheck S = true ↔
    WFOn (fun a => S.relBool srIsPos ![a] = true) (fun a => S.relBool srIsNeg ![a] = true)
      (fun a => S.relBool srComp ![a] = true) (fun a => S.relBool srInX ![a] = true)
      (fun a b => S.relBool srOne ![a, b] = true) (fun a b => S.relBool srDefd ![a, b] = true) := by
  unfold wfCheck WFOn
  exact decide_eq_true_iff

theorem decodeInst_x_length : (decodeInst S).x.length = (decComps S).card :=
  List.length_ofFn

/-- The components of the decoded instance, in the presented structure. -/
def decEc' (j : Fin (decodeInst S).x.length) : Fin S.card :=
  decEc S (Fin.cast (decodeInst_x_length S) j)

theorem dec_corresp
    (h : WFOn (fun a => S.relBool srIsPos ![a] = true) (fun a => S.relBool srIsNeg ![a] = true)
      (fun a => S.relBool srComp ![a] = true) (fun a => S.relBool srInX ![a] = true)
      (fun a b => S.relBool srOne ![a, b] = true)
      (fun a b => S.relBool srDefd ![a, b] = true)) :
    Corresp (fun a => S.relBool srIsPos ![a] = true) (fun a => S.relBool srIsNeg ![a] = true)
      (fun a => S.relBool srComp ![a] = true) (fun a => S.relBool srXOne ![a] = true)
      (fun a => S.relBool srInX ![a] = true) (fun a b => S.relBool srOne ![a, b] = true)
      (decodeInst S) (decEc' S) (decBits S) := by
  obtain ⟨-, -, -, hdist⟩ := h
  have hlen := decodeInst_x_length S
  have ev_inj : ∀ a b, (S.relBool srIsPos ![a] = true ∨ S.relBool srIsNeg ![a] = true) →
      (S.relBool srIsPos ![b] = true ∨ S.relBool srIsNeg ![b] = true) →
      decBits S a = decBits S b → a = b := by
    intro a b ha hb he
    refine hdist a b ha hb fun c hc => ?_
    have hc' : c ∈ (decComps S) := by simpa [decComps] using hc
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (decComps S) rfl] at hc'
    obtain ⟨j, rfl⟩ := hc'
    have := congrFun (List.ofFn_injective he) j
    simp only [decEc] at this
    show S.relBool srOne ![a, _] = true ↔ S.relBool srOne ![b, _] = true
    rw [this]
  refine
    { ec_inj := ?_, comp_iff := ?_, ev_inj := ev_inj, pos_iff := ?_, neg_iff := ?_,
      surj := ?_, len := ?_, one_iff := ?_, xOne_iff := ?_, inX_iff := ?_, X_range := ?_ }
  · intro j j' he
    exact Fin.cast_injective _ (((decComps S).orderEmbOfFin rfl).injective he)
  · intro a
    constructor
    · intro ha
      have ha' : a ∈ (decComps S) := by simpa [decComps] using ha
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (decComps S) rfl] at ha'
      obtain ⟨j, rfl⟩ := ha'
      exact ⟨Fin.cast hlen.symm j, by simp [decEc', decEc]⟩
    · rintro ⟨j, rfl⟩
      have : decEc' S j ∈ decComps S := by
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (decComps S) rfl]
        exact ⟨_, rfl⟩
      simpa [decComps] using this
  · intro a ha
    constructor
    · intro hp
      exact Finset.mem_image.mpr ⟨a, by simpa using hp, rfl⟩
    · intro hm
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
      have hb' : S.relBool srIsPos ![b] = true := by simpa using hb
      rw [← ev_inj b a (Or.inl hb') ha he]
      exact hb'
  · intro a ha
    constructor
    · intro hp
      exact Finset.mem_image.mpr ⟨a, by simpa using hp, rfl⟩
    · intro hm
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
      have hb' : S.relBool srIsNeg ![b] = true := by simpa using hb
      rw [← ev_inj b a (Or.inr hb') ha he]
      exact hb'
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact ⟨b, Or.inl (by simpa using hb), rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact ⟨b, Or.inr (by simpa using hb), rfl⟩
  · intro a _
    rw [hlen]
    exact List.length_ofFn
  · intro a _ j
    have hj : j.1 < (decComps S).card := hlen ▸ j.2
    simp only [decBits, List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq]
    rfl
  · intro j
    have hj : j.1 < (decComps S).card := hlen ▸ j.2
    change _ ↔ (List.ofFn fun j => S.relBool srXOne ![decEc S j])[j.1]? = some true
    simp only [List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq]
    rfl
  · intro j
    change _ ↔ j.1 + 1 ∈ (Finset.univ.filter fun j : Fin (decComps S).card =>
      S.relBool srInX ![decEc S j]).image fun j => j.1 + 1
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.add_right_cancel_iff]
    constructor
    · intro h
      exact ⟨Fin.cast hlen j, h, rfl⟩
    · rintro ⟨j', h, he⟩
      have : j' = Fin.cast hlen j := Fin.ext he
      subst this
      exact h
  · intro i hi
    change i ∈ (Finset.univ.filter fun j : Fin (decComps S).card =>
      S.relBool srInX ![decEc S j]).image (fun j => j.1 + 1) at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    have := j.2
    omega

theorem decode_sound (q : Problem.Param) (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split at hi
  · next hc =>
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    have hw := (wfCheck_iff S).mp hc
    have hn : 0 < (decodeInst S).x.length := by
      obtain ⟨c, hc⟩ := hw.1
      rw [decodeInst_x_length]
      exact Finset.card_pos.mpr ⟨c, by simpa [decComps] using hc⟩
    exact ((dec_corresp S hw).checkOn_iff q hn).symm
  · exact absurd hi (by simp)

theorem decode_total (q : Problem.Param) (hW : wellFormed q (Fin S.card)) :
    (decode S).isSome := by
  have h := (realize_wfSentence q).mp hW
  have hc : wfCheck S = true := (wfCheck_iff S).mpr h
  simp [decode, hc]

end Decoder

/-- The computable decoding of well-formed structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := fun S i hi => decode_sound S q i hi
  total := fun S _ hW => decode_total S q hW

end Spec

/-- `k-Check Sufficient Reason({0,1}, D_H)`, restricted to well-formed structures,
is coNP-hard for every odd integer `k ≥ 3`. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.coNP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
