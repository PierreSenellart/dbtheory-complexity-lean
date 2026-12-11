import Problem
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Numbers.Unary

/-!
# k-Counterfactual Explanation({0,1}, D_H) on finite structures

The decision problems `k-Counterfactual Explanation({0, 1}, D_H)` of `Problem.lean`
(one for each fixed odd `k`), stated on finite structures of the library, with a
faithful, size-honest, computable encoding of the concrete instances and a computable
decoding of well-formed structures back into concrete instances.

## Representation

An instance `(S⁺, S⁻, x̄, ℓ)` is encoded as a structure with three kinds of elements:

* one *vector element* per vector of `S⁺ ∪ S⁻` (a vector lying in both sets is a
  single element carrying both marks `plus` and `minus`);
* one *coordinate element* per coordinate `0, …, N - 1`, where `N` is the largest
  length of a vector of the instance (`x̄` included), marked `pos`;
* *padding elements*, one per bit of `ellNum` and of `ellDen` plus one each, carrying
  no relation: they only make the universe as large as the declared size.

The bits of a vector `v̄` are the binary relation `one(v, p)`, and its length the binary
relation `coord(v, p)` (`p < |v̄|`); the bits of `x̄` are the unary relation `xone`, and
its length the unary relation `xcoord`. The bound `ℓ = ellNum / ellDen` enters through
the integer `⌊ℓ⌋` capped at `N`, written in unary as the marked set `ell` of the
coordinates `p < ⌊ℓ⌋`.

The problem on structures reads `x̄`, the candidate `ȳ` and the training vectors as
subsets of the coordinates and measures Hamming distances as cardinalities of sets of
coordinates; the bound is the cardinality of the set marked `ell`.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of counterfactual-explanation instances over `{0,1}`:
vector elements (marked `plus` and/or `minus`), coordinate elements (marked `pos`),
the bits and lengths of the vectors and of `x̄`, and a marked set of coordinates whose
cardinality is the (capped) distance bound. -/
fo_language counterfactual with cf where
  /-- `plus v`: the vector element `v` belongs to `S⁺`. -/
  plus : 1
  /-- `minus v`: the vector element `v` belongs to `S⁻`. -/
  minus : 1
  /-- `pos p`: `p` is a coordinate element. -/
  pos : 1
  /-- `one v p`: the vector `v` has bit `1` at coordinate `p`. -/
  one : 2
  /-- `coord v p`: the coordinate `p` is below the length of the vector `v`. -/
  coord : 2
  /-- `xone p`: the vector `x̄` has bit `1` at coordinate `p`. -/
  xone : 1
  /-- `xcoord p`: the coordinate `p` is below the length of `x̄`. -/
  xcoord : 1
  /-- `ell p`: the coordinate `p` belongs to the marked set whose cardinality is the
  distance bound. -/
  ell : 1

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the problem for the parameter `q`; it does not depend on `q`. -/
abbrev L (_ : Problem.Param) : FirstOrder.Language.{0, 0} := Language.counterfactual

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.counterfactual.IsRelational

/-! ### The relations of a structure, as predicates -/

/-- The eight relations of a `counterfactual`-structure, as plain predicates. -/
structure Rels (A : Type) where
  /-- Membership in `S⁺`. -/
  plus : A → Prop
  /-- Membership in `S⁻`. -/
  minus : A → Prop
  /-- Being a coordinate. -/
  pos : A → Prop
  /-- Bit `1` of a vector at a coordinate. -/
  one : A → A → Prop
  /-- A coordinate below the length of a vector. -/
  coord : A → A → Prop
  /-- Bit `1` of `x̄` at a coordinate. -/
  xone : A → Prop
  /-- A coordinate below the length of `x̄`. -/
  xcoord : A → Prop
  /-- The marked set carrying the distance bound. -/
  ell : A → Prop

/-- The relations of a structure, read as predicates. -/
def relsOf (A : Type) [Language.counterfactual.Structure A] : Rels A where
  plus a := RelMap cfPlus ![a]
  minus a := RelMap cfMinus ![a]
  pos a := RelMap cfPos ![a]
  one a b := RelMap cfOne ![a, b]
  coord a b := RelMap cfCoord ![a, b]
  xone a := RelMap cfXone ![a]
  xcoord a := RelMap cfXcoord ![a]
  ell a := RelMap cfEll ![a]

namespace Rels

variable {A B : Type}

/-- Being a vector element, i.e. a vector of `S⁺ ∪ S⁻`. -/
def IsVec (r : Rels A) (a : A) : Prop := r.plus a ∨ r.minus a

/-- The Hamming distance between the vector `z` (a set of coordinates, those at which
it has bit `1`) and the vector element `t`: the number of coordinates at which they
differ. -/
noncomputable def dist (r : Rels A) (z : A → Prop) (t : A) : ℕ :=
  {p | r.pos p ∧ ¬(r.one t p ↔ z p)}.ncard

/-- The optimistic `k`-NN classifier classifies the vector `z` positively: some set `T`
of `k` vector elements, a strict majority of which belong to `S⁺`, is such that every
element of `T` is at most as far from `z` as every vector element outside `T`. -/
def Classif (r : Rels A) (k : ℕ) (z : A → Prop) : Prop :=
  ∃ T : A → Prop, (∀ a, T a → r.IsVec a) ∧ {a | T a}.ncard = k ∧
    k < 2 * {a | T a ∧ r.plus a}.ncard ∧
    ∀ t, T t → ∀ u, r.IsVec u → ¬T u → r.dist z t ≤ r.dist z u

/-- The yes-instances: the universe is finite and some vector `y` (a set of
coordinates) is classified differently from `x̄` and differs from `x̄` on at most as
many coordinates as there are coordinates marked `ell`. -/
def Yes (r : Rels A) (k : ℕ) : Prop :=
  Finite A ∧ ∃ y : A → Prop, ¬(r.Classif k r.xone ↔ r.Classif k y) ∧
    {p | r.pos p ∧ ¬(r.xone p ↔ y p)}.ncard ≤ {p | r.pos p ∧ r.ell p}.ncard

/-- Well-formedness: coordinates are not vector elements; `one` relates vector
elements to coordinates; every vector element and `x̄` have exactly the coordinates
as their positions (`coord` and `xcoord` are full); `xone` and `ell` mark coordinates;
and distinct vector elements differ at some coordinate. -/
def WF (r : Rels A) : Prop :=
  (∀ a, r.pos a → ¬r.plus a ∧ ¬r.minus a) ∧
  (∀ a b, r.one a b → r.IsVec a ∧ r.pos b) ∧
  (∀ a b, r.coord a b ↔ r.IsVec a ∧ r.pos b) ∧
  (∀ a, r.xone a → r.pos a) ∧
  (∀ a, r.xcoord a ↔ r.pos a) ∧
  (∀ a, r.ell a → r.pos a) ∧
  (∀ a b, r.IsVec a → r.IsVec b → a ≠ b → ∃ p, r.pos p ∧ ¬(r.one a p ↔ r.one b p))

/-- Two families of relations correspond along an equivalence of universes. -/
def Corr (u : B ≃ A) (r : Rels B) (s : Rels A) : Prop :=
  (∀ b, r.plus b ↔ s.plus (u b)) ∧ (∀ b, r.minus b ↔ s.minus (u b)) ∧
  (∀ b, r.pos b ↔ s.pos (u b)) ∧ (∀ b b', r.one b b' ↔ s.one (u b) (u b')) ∧
  (∀ b b', r.coord b b' ↔ s.coord (u b) (u b')) ∧ (∀ b, r.xone b ↔ s.xone (u b)) ∧
  (∀ b, r.xcoord b ↔ s.xcoord (u b)) ∧ (∀ b, r.ell b ↔ s.ell (u b))

theorem Corr.symm {u : B ≃ A} {r : Rels B} {s : Rels A} (h : Corr u r s) :
    Corr u.symm s r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a a' => ?_, fun a a' => ?_,
    fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

theorem Corr.isVec {u : B ≃ A} {r : Rels B} {s : Rels A} (h : Corr u r s) (b : B) :
    r.IsVec b ↔ s.IsVec (u b) := by
  unfold IsVec
  rw [h.1, h.2.1]

theorem Corr.dist {u : B ≃ A} {r : Rels B} {s : Rels A} (h : Corr u r s)
    {z : B → Prop} {z' : A → Prop} (hz : ∀ b, z b ↔ z' (u b)) (t : B) :
    r.dist z t = s.dist z' (u t) := by
  unfold Rels.dist
  apply ncard_setOf_equiv u
  intro b
  rw [h.2.2.1, h.2.2.2.1, hz]

theorem Corr.classif {u : B ≃ A} {r : Rels B} {s : Rels A} (h : Corr u r s) (k : ℕ)
    {z : B → Prop} {z' : A → Prop} (hz : ∀ b, z b ↔ z' (u b)) :
    r.Classif k z → s.Classif k z' := by
  rintro ⟨T, hT, hcard, hmaj, hd⟩
  refine ⟨fun a => T (u.symm a), fun a ha => ?_, ?_, ?_, ?_⟩
  · simpa [h.isVec] using hT _ ha
  · rw [← ncard_setOf_symm u T]
    exact hcard
  · have : {a | T a ∧ r.plus a}.ncard = {a | T (u.symm a) ∧ s.plus a}.ncard :=
      ncard_setOf_equiv u fun b => by simp [h.1]
    rw [← this]
    exact hmaj
  · intro t ht w hw hnw
    have := hd (u.symm t) ht (u.symm w) (by simpa [h.isVec] using hw) hnw
    rwa [h.dist hz, h.dist hz, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem Corr.classif_iff {u : B ≃ A} {r : Rels B} {s : Rels A} (h : Corr u r s) (k : ℕ)
    {z : B → Prop} {z' : A → Prop} (hz : ∀ b, z b ↔ z' (u b)) :
    r.Classif k z ↔ s.Classif k z' :=
  ⟨h.classif k hz, h.symm.classif k fun a => by simp [hz]⟩

theorem Corr.yes {u : B ≃ A} {r : Rels B} {s : Rels A} (h : Corr u r s) (k : ℕ) :
    r.Yes k → s.Yes k := by
  rintro ⟨hfin, y, hne, hle⟩
  refine ⟨u.finite_iff.mp hfin, fun a => y (u.symm a), ?_, ?_⟩
  · rwa [← h.classif_iff k h.2.2.2.2.2.1, ← h.classif_iff (z := y) (z' := fun a => y (u.symm a)) k (fun b => by simp)]
  · have e1 : {p | r.pos p ∧ ¬(r.xone p ↔ y p)}.ncard =
        {p | s.pos p ∧ ¬(s.xone p ↔ y (u.symm p))}.ncard :=
      ncard_setOf_equiv u fun b => by simp [h.2.2.1, h.2.2.2.2.2.1]
    have e2 : {p | r.pos p ∧ r.ell p}.ncard = {p | s.pos p ∧ s.ell p}.ncard :=
      ncard_setOf_equiv u fun b => by simp [h.2.2.1, h.2.2.2.2.2.2.2]
    rwa [← e1, ← e2]

end Rels

/-- The relations of isomorphic structures correspond along the isomorphism. -/
theorem corr_of_iso {A B : Type} [Language.counterfactual.Structure A]
    [Language.counterfactual.Structure B] (e : A ≃[Language.counterfactual] B) :
    Rels.Corr e.toEquiv (relsOf A) (relsOf B) :=
  ⟨fun a => relMap_equiv₁ e _ a, fun a => relMap_equiv₁ e _ a, fun a => relMap_equiv₁ e _ a,
    fun a b => relMap_equiv₂ e _ a b, fun a b => relMap_equiv₂ e _ a b,
    fun a => relMap_equiv₁ e _ a, fun a => relMap_equiv₁ e _ a, fun a => relMap_equiv₁ e _ a⟩

/-- `k-Counterfactual Explanation({0, 1}, D_H)` on finite structures, for `k = q.1`:
is there a vector `ȳ` over the coordinates, classified by the optimistic `k`-NN
classifier differently from `x̄`, at Hamming distance from `x̄` at most the number of
coordinates marked `ell`? -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => (relsOf A).Yes q.1
  iso_invariant := fun e =>
    ⟨(corr_of_iso e).yes q.1, (corr_of_iso e).symm.yes q.1⟩

/-- The well-formedness sentence (see `Spec.Rels.WF`). -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% (∀ a, cfPos(a) → ¬ cfPlus(a) ∧ ¬ cfMinus(a)) ∧
    (∀ a b, cfOne(a, b) → (cfPlus(a) ∨ cfMinus(a)) ∧ cfPos(b)) ∧
    (∀ a b, cfCoord(a, b) ↔ (cfPlus(a) ∨ cfMinus(a)) ∧ cfPos(b)) ∧
    (∀ a, cfXone(a) → cfPos(a)) ∧
    (∀ a, cfXcoord(a) ↔ cfPos(a)) ∧
    (∀ a, cfEll(a) → cfPos(a)) ∧
    (∀ a b, (cfPlus(a) ∨ cfMinus(a)) ∧ (cfPlus(b) ∨ cfMinus(b)) ∧ ¬ a ≐ b →
      ∃ p, cfPos(p) ∧ ¬ (cfOne(a, p) ↔ cfOne(b, p)))

/-- The well-formed structures: those satisfying `Spec.wfSentence`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence (q : Problem.Param) (A : Type) [(L q).Structure A] :
    A ⊨ wfSentence q ↔ (relsOf A).WF := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one,
    Rels.WF, relsOf, Rels.IsVec, and_imp, ne_eq]

/-! ### Lists of bits and sets of coordinates -/

section Lists

theorem hamming_map {α : Type} (ps : List α) (hnd : ps.Nodup) (f g : α → Bool) :
    Problem.hamming (ps.map f) (ps.map g) = {p | p ∈ ps ∧ f p ≠ g p}.ncard := by
  classical
  unfold Problem.hamming
  rw [List.zip_map', List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (hnd.filter _), ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

theorem hamming_le_length (u v : List Bool) : Problem.hamming u v ≤ u.length := by
  unfold Problem.hamming
  exact (List.length_filter_le _ _).trans (by simp)

theorem eq_of_hamming_eq_zero {u v : List Bool} (hl : u.length = v.length)
    (h : Problem.hamming u v = 0) : u = v := by
  unfold Problem.hamming at h
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  apply List.ext_getElem hl
  intro i h1 h2
  have hi : i < (u.zip v).length := by simp [List.length_zip, h1, h2]
  have hm := List.getElem_mem hi
  rw [List.getElem_zip] at hm
  simpa using h _ hm

theorem map_getD_idxOf {α : Type} [DecidableEq α] (ps : List α) (hnd : ps.Nodup)
    (z : List Bool) (hz : z.length = ps.length) :
    ps.map (fun p => z.getD (ps.idxOf p) false) = z := by
  apply List.ext_getElem (by simp [hz])
  intro i h1 h2
  rw [List.getElem_map, hnd.idxOf_getElem, List.getD_eq_getElem]

end Lists

/-- The list of bits of the element `v`, read at the coordinates listed in `ps`. -/
def readVec {A : Type} (ps : List A) (ob : A → A → Bool) (v : A) : List Bool :=
  ps.map (ob v)

section Core

variable {A : Type} (r : Rels A) (ps : List A) (ob : A → A → Bool)

theorem hamming_dist (hnd : ps.Nodup) (hps : ∀ p, p ∈ ps ↔ r.pos p)
    (hob : ∀ v p, r.one v p ↔ ob v p = true) (z : A → Prop) [DecidablePred z] (t : A) :
    Problem.hamming (ps.map fun p => decide (z p)) (readVec ps ob t) = r.dist z t := by
  rw [readVec, hamming_map ps hnd, Rels.dist]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, hps, hob]
  cases ob t p <;> by_cases z p <;> simp [*]

theorem hamming_decide (hnd : ps.Nodup) (hps : ∀ p, p ∈ ps ↔ r.pos p)
    (z z' : A → Prop) [DecidablePred z] [DecidablePred z'] :
    Problem.hamming (ps.map fun p => decide (z p)) (ps.map fun p => decide (z' p)) =
      {p | r.pos p ∧ ¬(z p ↔ z' p)}.ncard := by
  rw [hamming_map ps hnd]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, hps]
  by_cases z p <;> by_cases z' p <;> simp [*]

theorem classif_iff [Finite A] (k : ℕ) (hnd : ps.Nodup) (hps : ∀ p, p ∈ ps ↔ r.pos p)
    (hob : ∀ v p, r.one v p ↔ ob v p = true)
    (hinj : ∀ v w, r.IsVec v → r.IsVec w → (∀ p, r.pos p → (r.one v p ↔ r.one w p)) → v = w)
    (Sp Sm : Finset (List Bool))
    (hSp : ∀ l, l ∈ Sp ↔ ∃ v, r.plus v ∧ readVec ps ob v = l)
    (hSm : ∀ l, l ∈ Sm ↔ ∃ v, r.minus v ∧ readVec ps ob v = l)
    (z : A → Prop) [DecidablePred z] :
    Problem.classifiesPositive k Sp Sm (ps.map fun p => decide (z p)) ↔ r.Classif k z := by
  classical
  have inj : ∀ v w, r.IsVec v → r.IsVec w → readVec ps ob v = readVec ps ob w → v = w := by
    intro v w hv hw h
    apply hinj v w hv hw
    intro p hp
    rw [hob, hob]
    have := (List.map_inj_left.mp h) p ((hps p).mpr hp)
    rw [this]
  have hU : ∀ l, l ∈ Sp ∪ Sm ↔ ∃ v, r.IsVec v ∧ readVec ps ob v = l := by
    intro l
    rw [Finset.mem_union, hSp, hSm]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      exacts [⟨v, Or.inl hv, rfl⟩, ⟨v, Or.inr hv, rfl⟩]
    · rintro ⟨v, hv | hv, rfl⟩
      exacts [Or.inl ⟨v, hv, rfl⟩, Or.inr ⟨v, hv, rfl⟩]
  have hP : ∀ v, r.IsVec v → (readVec ps ob v ∈ Sp ↔ r.plus v) := by
    intro v hv
    rw [hSp]
    constructor
    · rintro ⟨w, hw, h⟩
      rwa [inj w v (Or.inl hw) hv h] at hw
    · intro h
      exact ⟨v, h, rfl⟩
  have hd : ∀ t, Problem.hamming (ps.map fun p => decide (z p)) (readVec ps ob t) =
      r.dist z t := hamming_dist r ps ob hnd hps hob z
  unfold Problem.classifiesPositive Rels.Classif
  constructor
  · rintro ⟨T, hTsub, hTcard, hmaj, hdist⟩
    have hT : ∀ l, l ∈ T → ∃ v, r.IsVec v ∧ readVec ps ob v = l :=
      fun l hl => (hU l).mp (hTsub hl)
    have hinjs : Set.InjOn (readVec ps ob) {a | r.IsVec a ∧ readVec ps ob a ∈ T} :=
      fun a ha b hb h => inj a b ha.1 hb.1 h
    have himg : readVec ps ob '' {a | r.IsVec a ∧ readVec ps ob a ∈ T} = ↑T := by
      ext l
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha.2
      · intro hl
        obtain ⟨v, hv, rfl⟩ := hT l hl
        exact ⟨v, ⟨hv, hl⟩, rfl⟩
    refine ⟨fun a => r.IsVec a ∧ readVec ps ob a ∈ T, fun a ha => ha.1, ?_, ?_, ?_⟩
    · change {a | r.IsVec a ∧ readVec ps ob a ∈ T}.ncard = k
      rw [← hinjs.ncard_image, himg, Set.ncard_coe_finset, hTcard]
    · have himg2 : readVec ps ob '' {a | (r.IsVec a ∧ readVec ps ob a ∈ T) ∧ r.plus a} =
          ↑(T.filter fun t => t ∈ Sp) := by
        rw [Finset.coe_filter]
        ext l
        constructor
        · rintro ⟨a, ⟨⟨hv, hT'⟩, hp⟩, rfl⟩
          exact ⟨hT', (hP a hv).mpr hp⟩
        · rintro ⟨hl, hlp⟩
          obtain ⟨v, hv, rfl⟩ := hT l hl
          exact ⟨v, ⟨⟨hv, hl⟩, (hP v hv).mp hlp⟩, rfl⟩
      have hinj2 : Set.InjOn (readVec ps ob)
          {a | (r.IsVec a ∧ readVec ps ob a ∈ T) ∧ r.plus a} :=
        fun a ha b hb h => inj a b ha.1.1 hb.1.1 h
      rw [← hinj2.ncard_image, himg2, Set.ncard_coe_finset]
      exact hmaj
    · rintro t ⟨-, htT⟩ u hu hnu
      have hnuT : readVec ps ob u ∉ T := fun h => hnu ⟨hu, h⟩
      have := hdist (readVec ps ob t) htT (readVec ps ob u)
        (Finset.mem_sdiff.mpr ⟨(hU _).mpr ⟨u, hu, rfl⟩, hnuT⟩)
      rwa [hd, hd] at this
  · rintro ⟨T', hvec, hcard, hmaj, hdist⟩
    have hfin : {a | T' a}.Finite := Set.toFinite _
    have hmemT : ∀ l, l ∈ (hfin.image (readVec ps ob)).toFinset ↔
        ∃ a, T' a ∧ readVec ps ob a = l := fun l => by simp
    have hinjs : Set.InjOn (readVec ps ob) {a | T' a} :=
      fun a ha b hb h => inj a b (hvec a ha) (hvec b hb) h
    refine ⟨(hfin.image (readVec ps ob)).toFinset, ?_, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨a, ha, rfl⟩ := (hmemT l).mp hl
      exact (hU _).mpr ⟨a, hvec a ha, rfl⟩
    · rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hinjs.ncard_image, hcard]
    · have himg2 : (↑((hfin.image (readVec ps ob)).toFinset.filter fun t => t ∈ Sp) :
          Set (List Bool)) = readVec ps ob '' {a | T' a ∧ r.plus a} := by
        rw [Finset.coe_filter]
        ext l
        constructor
        · rintro ⟨hl, hlp⟩
          obtain ⟨a, ha, rfl⟩ := (hmemT l).mp hl
          exact ⟨a, ⟨ha, (hP a (hvec a ha)).mp hlp⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
          exact ⟨(hmemT _).mpr ⟨a, ha, rfl⟩, (hP a (hvec a ha)).mpr hp⟩
      have hinj2 : Set.InjOn (readVec ps ob) {a | T' a ∧ r.plus a} :=
        fun a ha b hb h => inj a b (hvec a ha.1) (hvec b hb.1) h
      rw [← Set.ncard_coe_finset, himg2, hinj2.ncard_image]
      exact hmaj
    · intro y hy w hw
      obtain ⟨t, ht, rfl⟩ := (hmemT y).mp hy
      rw [Finset.mem_sdiff] at hw
      obtain ⟨u, hu, rfl⟩ := (hU w).mp hw.1
      have hnu : ¬T' u := fun h => hw.2 ((hmemT _).mpr ⟨u, h, rfl⟩)
      rw [hd, hd]
      exact hdist t ht u hu hnu

/-- The problem on a finite structure, read through an enumeration `ps` of its
coordinates: it is the list form of the concrete question, for the training sets
`Sp`, `Sm` read off the vector elements and the vector `x̄` read off `xone`. -/
theorem yes_iff_lists [Finite A] (k : ℕ) (hnd : ps.Nodup) (hps : ∀ p, p ∈ ps ↔ r.pos p)
    (hob : ∀ v p, r.one v p ↔ ob v p = true) (xb : A → Bool)
    (hxb : ∀ p, r.xone p ↔ xb p = true)
    (hinj : ∀ v w, r.IsVec v → r.IsVec w → (∀ p, r.pos p → (r.one v p ↔ r.one w p)) → v = w)
    (Sp Sm : Finset (List Bool))
    (hSp : ∀ l, l ∈ Sp ↔ ∃ v, r.plus v ∧ readVec ps ob v = l)
    (hSm : ∀ l, l ∈ Sm ↔ ∃ v, r.minus v ∧ readVec ps ob v = l) :
    r.Yes k ↔ ∃ y : List Bool, y.length = ps.length ∧
      ¬(Problem.classifiesPositive k Sp Sm (ps.map xb) ↔
        Problem.classifiesPositive k Sp Sm y) ∧
      Problem.hamming (ps.map xb) y ≤ {p | r.pos p ∧ r.ell p}.ncard := by
  classical
  have hx : ps.map xb = ps.map fun p => decide (r.xone p) :=
    List.map_congr_left fun p _ => by simp [hxb]
  rw [hx]
  have hc := classif_iff r ps ob k hnd hps hob hinj Sp Sm hSp hSm
  constructor
  · rintro ⟨-, y, hne, hle⟩
    refine ⟨ps.map fun p => decide (y p), by simp, ?_, ?_⟩
    · rwa [hc, hc]
    · rwa [hamming_decide r ps hnd hps]
  · rintro ⟨y, hy, hne, hle⟩
    have hY : (ps.map fun p => decide (y.getD (ps.idxOf p) false = true)) = y := by
      simp only [Bool.decide_eq_true]
      exact map_getD_idxOf ps hnd y hy
    refine ⟨inferInstance, fun p => y.getD (ps.idxOf p) false = true, ?_, ?_⟩
    · rw [← hc, ← hc, hY]
      exact hne
    · rw [← hamming_decide r ps hnd hps, hY]
      exact hle

end Core

/-! ### The concrete side -/

/-- On an instance whose training vectors all have the length of `x̄`, the concrete
question compares the Hamming distance with `⌊ℓ⌋ = ellNum / ellDen`. -/
theorem isYes_iff (q : Problem.Param) (I : Problem.Instance)
    (hlen : ∀ v ∈ I.Splus ∪ I.Sminus, v.length = I.x.length) :
    Problem.IsYes q I ↔ ∃ y : List Bool, y.length = I.x.length ∧
      ¬(Problem.classifiesPositive q.1 I.Splus I.Sminus I.x ↔
        Problem.classifiesPositive q.1 I.Splus I.Sminus y) ∧
      Problem.hamming I.x y ≤ I.ellNum / I.ellDen := by
  constructor
  · rintro ⟨⟨-, -, -, hden, -⟩, y, hy, hne, hle⟩
    exact ⟨y, hy, hne, (Nat.le_div_iff_mul_le hden).mpr hle⟩
  · rintro ⟨y, hy, hne, hle⟩
    have h1 : 1 ≤ Problem.hamming I.x y := by
      rcases Nat.eq_zero_or_pos (Problem.hamming I.x y) with h | h
      · exact absurd (by rw [eq_of_hamming_eq_zero hy.symm h]) hne
      · exact h
    have hden : 0 < I.ellDen := by
      rcases Nat.eq_zero_or_pos I.ellDen with h | h
      · rw [h, Nat.div_zero] at hle
        omega
      · exact h
    have hnum : I.ellDen ≤ I.ellNum := by
      have := (Nat.le_div_iff_mul_le hden).mp (h1.trans hle)
      omega
    have hk : q.1 ≤ (I.Splus ∪ I.Sminus).card := by
      by_contra hk
      have hno : ∀ z, ¬Problem.classifiesPositive q.1 I.Splus I.Sminus z := by
        rintro z ⟨T, hT, hTc, -⟩
        exact hk (hTc ▸ Finset.card_le_card hT)
      exact hne (iff_of_false (hno _) (hno _))
    refine ⟨⟨?_, hlen, hk, hden, by omega⟩, y, hy, hne,
      (Nat.le_div_iff_mul_le hden).mp hle⟩
    exact lt_of_lt_of_le h1 (hamming_le_length _ _)

/-! ### The encoding -/

/-- The number of coordinate elements: the largest length of a vector of the
instance. -/
def dim (I : Problem.Instance) : ℕ :=
  max I.x.length ((I.Splus ∪ I.Sminus).sup List.length)

/-- The number of padding elements: one per bit of `ellNum` and of `ellDen`, plus one
each, as in `Problem.size`. -/
def padCount (I : Problem.Instance) : ℕ :=
  (Nat.size I.ellNum + 1) + (Nat.size I.ellDen + 1)

/-- The universe of the encoded instance: the vectors of `S⁺ ∪ S⁻`, the coordinates
`0, …, dim I - 1`, and the padding elements. -/
abbrev Univ (I : Problem.Instance) : Type :=
  {v // v ∈ I.Splus ∪ I.Sminus} ⊕ (Fin (dim I) ⊕ Fin (padCount I))

/-- `plus`: the vector elements of `S⁺`. -/
def plusB (I : Problem.Instance) : Univ I → Bool
  | .inl v => decide (v.1 ∈ I.Splus)
  | _ => false

/-- `minus`: the vector elements of `S⁻`. -/
def minusB (I : Problem.Instance) : Univ I → Bool
  | .inl v => decide (v.1 ∈ I.Sminus)
  | _ => false

/-- `pos`: the coordinate elements. -/
def posB (I : Problem.Instance) : Univ I → Bool
  | .inr (.inl _) => true
  | _ => false

/-- `one`: the bit of a vector at a coordinate (`false` beyond its length). -/
def oneB (I : Problem.Instance) : Univ I → Univ I → Bool
  | .inl v, .inr (.inl p) => v.1.getD p false
  | _, _ => false

/-- `coord`: a coordinate below the length of a vector. -/
def coordB (I : Problem.Instance) : Univ I → Univ I → Bool
  | .inl v, .inr (.inl p) => decide (p.1 < v.1.length)
  | _, _ => false

/-- `xone`: the bit of `x̄` at a coordinate (`false` beyond its length). -/
def xoneB (I : Problem.Instance) : Univ I → Bool
  | .inr (.inl p) => I.x.getD p false
  | _ => false

/-- `xcoord`: a coordinate below the length of `x̄`. -/
def xcoordB (I : Problem.Instance) : Univ I → Bool
  | .inr (.inl p) => decide (p.1 < I.x.length)
  | _ => false

/-- `ell`: the coordinates `p < ⌊ellNum / ellDen⌋`; there are
`min ⌊ellNum / ellDen⌋ (dim I)` of them. -/
def ellB (I : Problem.Instance) : Univ I → Bool
  | .inr (.inl p) => decide (p.1 < I.ellNum / I.ellDen)
  | _ => false

/-- The encoder: the relations of the encoded instance, as computations. -/
def relBool (I : Problem.Instance) {n : ℕ} (R : Language.counterfactual.Relations n) :
    (Fin n → Univ I) → Bool :=
  match n, R with
  | _, .plus => fun x => plusB I (x 0)
  | _, .minus => fun x => minusB I (x 0)
  | _, .pos => fun x => posB I (x 0)
  | _, .one => fun x => oneB I (x 0) (x 1)
  | _, .coord => fun x => coordB I (x 0) (x 1)
  | _, .xone => fun x => xoneB I (x 0)
  | _, .xcoord => fun x => xcoordB I (x 0)
  | _, .ell => fun x => ellB I (x 0)

theorem length_le_dim (I : Problem.Instance) {v : List Bool} (hv : v ∈ I.Splus ∪ I.Sminus) :
    v.length ≤ dim I :=
  le_max_of_le_right (Finset.le_sup (f := List.length) hv)

theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = (I.Splus ∪ I.Sminus).card + (dim I + padCount I) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_fin]

theorem sum_length_eq (s : Finset (List Bool)) :
    (s.sum fun v => v.length + 1) = (s.sum fun v => v.length) + s.card := by
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

theorem card_le_size (I : Problem.Instance) : Nat.card (Univ I) ≤ 3 * (Problem.size I + 1) := by
  rw [card_univ]
  have hS := Finset.card_union_le I.Splus I.Sminus
  have hdim : dim I ≤ Problem.size I := by
    unfold dim Problem.size
    rw [sum_length_eq, sum_length_eq]
    apply max_le (by omega)
    apply Finset.sup_le
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · have := Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hv
      omega
    · have := Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hv
      omega
  have hsz : (I.Splus ∪ I.Sminus).card + padCount I ≤ Problem.size I := by
    unfold padCount Problem.size
    rw [sum_length_eq, sum_length_eq]
    omega
  omega

theorem size_le_card (I : Problem.Instance) :
    Problem.size I ≤ 3 * (Nat.card (Univ I) + 1) ^ 2 := by
  rw [card_univ]
  set m := (I.Splus ∪ I.Sminus).card
  set N := dim I
  have hsum : ∀ s : Finset (List Bool), s ⊆ I.Splus ∪ I.Sminus →
      (s.sum fun v => v.length + 1) ≤ m * (N + 1) := by
    intro s hs
    calc (s.sum fun v => v.length + 1) ≤ s.card • (N + 1) :=
          Finset.sum_le_card_nsmul _ _ _ fun v hv => by
            have := length_le_dim I (hs hv)
            omega
      _ ≤ m * (N + 1) := by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_le_card hs)
  have h1 := hsum I.Splus Finset.subset_union_left
  have h2 := hsum I.Sminus Finset.subset_union_right
  have hx : I.x.length ≤ N := le_max_left _ _
  have hsz : Problem.size I ≤ 2 * (m * (N + 1)) + (N + 1) + padCount I := by
    unfold Problem.size padCount
    omega
  refine hsz.trans ?_
  set P := padCount I
  nlinarith

/-- The encoding of concrete instances: vector elements, coordinate elements and
padding elements, with the relations computed by `Spec.relBool`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound card_le_size
  le_card := ⟨3, 2, size_le_card⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ### Faithfulness -/

theorem Rels.WF.inj {A : Type} {r : Rels A} (h : r.WF) (v w : A) (hv : r.IsVec v)
    (hw : r.IsVec w) (hvw : ∀ p, r.pos p → (r.one v p ↔ r.one w p)) : v = w := by
  by_contra hne
  obtain ⟨p, hp, hd⟩ := h.2.2.2.2.2.2 v w hv hw hne
  exact hd (hvw p hp)

/-- The relations of an encoded instance, as predicates. -/
def encRels (I : Problem.Instance) : Rels (Univ I) where
  plus a := plusB I a = true
  minus a := minusB I a = true
  pos a := posB I a = true
  one a b := oneB I a b = true
  coord a b := coordB I a b = true
  xone a := xoneB I a = true
  xcoord a := xcoordB I a = true
  ell a := ellB I a = true

theorem relsOf_encoding (q : Problem.Param) (I : Problem.Instance) :
    relsOf ((encoding q).Univ I) = encRels I := rfl

/-- The coordinate elements of an encoded instance, in increasing order. -/
def coords (I : Problem.Instance) : List (Univ I) :=
  (List.finRange (dim I)).map fun p => .inr (.inl p)

theorem coords_nodup (I : Problem.Instance) : (coords I).Nodup :=
  (List.nodup_finRange _).map fun a b h => by simpa using h

theorem mem_coords (I : Problem.Instance) (a : Univ I) :
    a ∈ coords I ↔ (encRels I).pos a := by
  rcases a with v | p | p <;> simp [coords, encRels, posB]

theorem length_coords (I : Problem.Instance) : (coords I).length = dim I := by
  simp [coords]

theorem readVec_coords (I : Problem.Instance) (v : {v // v ∈ I.Splus ∪ I.Sminus})
    (hv : v.1.length = dim I) : readVec (coords I) (oneB I) (.inl v) = v.1 := by
  apply List.ext_getElem (by simp [readVec, coords, hv])
  intro i h1 h2
  simp [readVec, coords, oneB, List.getElem?_eq_getElem h2]

theorem map_xoneB_coords (I : Problem.Instance) (hx : I.x.length = dim I) :
    (coords I).map (xoneB I) = I.x := by
  apply List.ext_getElem (by simp [coords, hx])
  intro i h1 h2
  simp [coords, xoneB, List.getElem?_eq_getElem h2]

theorem ncard_ell (I : Problem.Instance) :
    {p | (encRels I).pos p ∧ (encRels I).ell p}.ncard = min (I.ellNum / I.ellDen) (dim I) := by
  have : {p | (encRels I).pos p ∧ (encRels I).ell p} =
      (fun i : Fin (dim I) => (Sum.inr (Sum.inl i) : Univ I)) ''
        initSeg (dim I) (min (I.ellNum / I.ellDen) (dim I)) := by
    ext a
    rcases a with v | p | p <;> simp [encRels, posB, ellB, initSeg]
  rw [this, Set.ncard_image_of_injective _ (fun a b h => by simpa using h),
    ncard_initSeg _ _ (min_le_right _ _)]

theorem dim_eq (I : Problem.Instance)
    (hlen : ∀ v ∈ I.Splus ∪ I.Sminus, v.length = I.x.length) : dim I = I.x.length :=
  max_eq_left (Finset.sup_le fun v hv => (hlen v hv).le)

theorem wf_encRels (I : Problem.Instance)
    (hlen : ∀ v ∈ I.Splus ∪ I.Sminus, v.length = I.x.length) : (encRels I).WF := by
  have hd := dim_eq I hlen
  have hvec : ∀ v : {v // v ∈ I.Splus ∪ I.Sminus}, (encRels I).IsVec (.inl v) := fun v => by
    simpa [Rels.IsVec, encRels, plusB, minusB] using Finset.mem_union.mp v.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | p | p) <;> simp [encRels, posB, plusB, minusB]
  · intro a b h
    rcases a with v | p | p <;> rcases b with w | p' | p' <;> simp [encRels, oneB] at h
    exact ⟨hvec _, by simp [encRels, posB]⟩
  · intro a b
    rcases a with v | p | p <;> rcases b with w | p' | p' <;>
      simp [encRels, coordB, posB, Rels.IsVec, plusB, minusB]
    rw [hlen v.1 v.2, ← hd]
    exact iff_of_true p'.isLt (Finset.mem_union.mp v.2)
  · rintro (v | p | p) <;> simp [encRels, posB, xoneB]
  · intro a
    rcases a with v | p | p <;> simp [encRels, posB, xcoordB]
    rw [← hd]
    exact p.isLt
  · rintro (v | p | p) <;> simp [encRels, posB, ellB]
  · intro a b hv hw hne
    rcases a with v | p | p <;> rcases b with w | p' | p' <;>
      simp only [Rels.IsVec, encRels, plusB, minusB, Bool.false_eq_true, or_self] at hv hw
    by_contra hall
    push Not at hall
    apply hne
    have h1 := readVec_coords I v (by rw [hd, hlen v.1 v.2])
    have h2 := readVec_coords I w (by rw [hd, hlen w.1 w.2])
    have : readVec (coords I) (oneB I) (.inl v) = readVec (coords I) (oneB I) (.inl w) :=
      List.map_congr_left fun p hp => by
        have := hall p ((mem_coords I p).mp hp)
        simp only [encRels] at this
        cases h : oneB I (.inl v) p <;> cases h' : oneB I (.inl w) p <;> simp_all
    rw [h1, h2] at this
    exact congrArg Sum.inl (Subtype.ext this)

theorem not_wf_encRels (I : Problem.Instance)
    (hlen : ¬∀ v ∈ I.Splus ∪ I.Sminus, v.length = I.x.length) : ¬(encRels I).WF := by
  intro hwf
  push Not at hlen
  obtain ⟨v, hv, hne⟩ := hlen
  have hvN := length_le_dim I hv
  have hxN : I.x.length ≤ dim I := le_max_left _ _
  rcases lt_or_eq_of_le hvN with hlt | heq
  · have := (hwf.2.2.1 (.inl ⟨v, hv⟩) (.inr (.inl ⟨v.length, hlt⟩))).mpr
      ⟨by simp [Rels.IsVec, encRels, plusB, minusB, ← Finset.mem_union, hv],
        by simp [encRels, posB]⟩
    simp [encRels, coordB] at this
  · have hlt : I.x.length < dim I := by omega
    have := (hwf.2.2.2.2.1 (.inr (.inl ⟨I.x.length, hlt⟩))).mpr (by simp [encRels, posB])
    simp [encRels, xcoordB] at this

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding
is well formed and satisfies `Spec.problem`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  rw [DecisionProblem.min_holds]
  change Problem.IsYes q I ↔ ((encoding q).Univ I ⊨ wfSentence q) ∧
    (relsOf ((encoding q).Univ I)).Yes q.1
  rw [realize_wfSentence]
  change _ ↔ (encRels I).WF ∧ (encRels I).Yes q.1
  by_cases hlen : ∀ v ∈ I.Splus ∪ I.Sminus, v.length = I.x.length
  · have hd := dim_eq I hlen
    have hwf := wf_encRels I hlen
    have hSp : ∀ l, l ∈ I.Splus ↔
        ∃ v, (encRels I).plus v ∧ readVec (coords I) (oneB I) v = l := by
      intro l
      constructor
      · intro hl
        have hu : l ∈ I.Splus ∪ I.Sminus := Finset.mem_union_left _ hl
        exact ⟨.inl ⟨l, hu⟩, by simp [encRels, plusB, hl],
          readVec_coords I ⟨l, hu⟩ (by rw [hd, hlen l hu])⟩
      · rintro ⟨v | p | p, hv, rfl⟩ <;> simp [encRels, plusB] at hv
        rw [readVec_coords I v (by rw [hd, hlen v.1 v.2])]
        exact hv
    have hSm : ∀ l, l ∈ I.Sminus ↔
        ∃ v, (encRels I).minus v ∧ readVec (coords I) (oneB I) v = l := by
      intro l
      constructor
      · intro hl
        have hu : l ∈ I.Splus ∪ I.Sminus := Finset.mem_union_right _ hl
        exact ⟨.inl ⟨l, hu⟩, by simp [encRels, minusB, hl],
          readVec_coords I ⟨l, hu⟩ (by rw [hd, hlen l hu])⟩
      · rintro ⟨v | p | p, hv, rfl⟩ <;> simp [encRels, minusB] at hv
        rw [readVec_coords I v (by rw [hd, hlen v.1 v.2])]
        exact hv
    rw [isYes_iff q I hlen, and_iff_right hwf,
      yes_iff_lists (encRels I) (coords I) (oneB I) q.1 (coords_nodup I) (mem_coords I)
        (fun _ _ => Iff.rfl) (xoneB I) (fun _ => Iff.rfl) hwf.inj I.Splus I.Sminus hSp hSm,
      map_xoneB_coords I hd.symm, length_coords, ncard_ell, hd]
    refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => ?_
    have := hamming_le_length I.x y
    rw [le_min_iff]
    exact ⟨fun h => ⟨h, this⟩, fun h => h.1⟩
  · exact iff_of_false (fun h => hlen h.1.2.1) (fun h => not_wf_encRels I hlen h.1)

/-! ### The decoding -/

section Decoding

variable {q : Problem.Param}

/-- `plus` in a presented structure. -/
def pPlus (S : FinPresentation (L q)) (a : Fin S.card) : Bool := S.relBool cfPlus ![a]

/-- `minus` in a presented structure. -/
def pMinus (S : FinPresentation (L q)) (a : Fin S.card) : Bool := S.relBool cfMinus ![a]

/-- `pos` in a presented structure. -/
def pPos (S : FinPresentation (L q)) (a : Fin S.card) : Bool := S.relBool cfPos ![a]

/-- `one` in a presented structure. -/
def pOne (S : FinPresentation (L q)) (a b : Fin S.card) : Bool := S.relBool cfOne ![a, b]

/-- `coord` in a presented structure. -/
def pCoord (S : FinPresentation (L q)) (a b : Fin S.card) : Bool := S.relBool cfCoord ![a, b]

/-- `xone` in a presented structure. -/
def pXone (S : FinPresentation (L q)) (a : Fin S.card) : Bool := S.relBool cfXone ![a]

/-- `xcoord` in a presented structure. -/
def pXcoord (S : FinPresentation (L q)) (a : Fin S.card) : Bool := S.relBool cfXcoord ![a]

/-- `ell` in a presented structure. -/
def pEll (S : FinPresentation (L q)) (a : Fin S.card) : Bool := S.relBool cfEll ![a]

/-- The coordinate elements of a presented structure, in increasing order. -/
def presCoords (S : FinPresentation (L q)) : List (Fin S.card) := (List.finRange S.card).filter (pPos S)

/-- Well-formedness of a presented structure (`Spec.Rels.WF`), computed. -/
def wfB (S : FinPresentation (L q)) : Bool :=
  decide (∀ a, pPos S a = true → ¬pPlus S a = true ∧ ¬pMinus S a = true) &&
  decide (∀ a b, pOne S a b = true → (pPlus S a = true ∨ pMinus S a = true) ∧
    pPos S b = true) &&
  decide (∀ a b, pCoord S a b = true ↔ (pPlus S a = true ∨ pMinus S a = true) ∧
    pPos S b = true) &&
  decide (∀ a, pXone S a = true → pPos S a = true) &&
  decide (∀ a, pXcoord S a = true ↔ pPos S a = true) &&
  decide (∀ a, pEll S a = true → pPos S a = true) &&
  decide (∀ a b, (pPlus S a = true ∨ pMinus S a = true) → (pPlus S b = true ∨ pMinus S b = true) →
    a ≠ b → ∃ p, pPos S p = true ∧ ¬(pOne S a p = true ↔ pOne S b p = true))

theorem wfB_iff (S : FinPresentation (L q)) : wfB S = true ↔ (relsOf (Fin S.card)).WF := by
  simp only [wfB, Bool.and_eq_true, decide_eq_true_iff, and_assoc]
  rfl

/-- The instance read off a presented structure: the coordinates in increasing order,
each vector element read as the list of its bits at the coordinates, `x̄` read off
`xone`, and `ℓ = c / 1` where `c` is the number of coordinates marked `ell`. -/
def decodeInst (S : FinPresentation (L q)) : Problem.Instance where
  Splus := (((List.finRange S.card).filter (pPlus S)).map
    (readVec (presCoords S) (pOne S))).toFinset
  Sminus := (((List.finRange S.card).filter (pMinus S)).map
    (readVec (presCoords S) (pOne S))).toFinset
  x := (presCoords S).map (pXone S)
  ellNum := (Finset.univ.filter fun p => pPos S p && pEll S p).card
  ellDen := 1

/-- The decoder: `none` on structures that are not well formed. -/
def decode (S : FinPresentation (L q)) : Option Problem.Instance :=
  if wfB S then some (decodeInst S) else none

theorem decode_sound (S : FinPresentation (L q)) (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split at hi
  case isFalse => exact absurd hi (by simp)
  case isTrue hw =>
  rw [Option.mem_def, Option.some.injEq] at hi
  subst hi
  have hwf := (wfB_iff S).mp hw
  have hlen : ∀ v ∈ (decodeInst S).Splus ∪ (decodeInst S).Sminus,
      v.length = (decodeInst S).x.length := by
    intro v hv
    simp only [decodeInst, Finset.mem_union, List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp [decodeInst, readVec]
  have hnd : (presCoords S).Nodup := (List.nodup_finRange _).filter _
  have hps : ∀ p, p ∈ presCoords S ↔ (relsOf (Fin S.card)).pos p := fun p => by
    simp only [presCoords, List.mem_filter, List.mem_finRange, true_and]
    rfl
  have hSp : ∀ l, l ∈ (decodeInst S).Splus ↔
      ∃ v, (relsOf (Fin S.card)).plus v ∧ readVec (presCoords S) (pOne S) v = l := fun l => by
    simp only [decodeInst, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and]
    rfl
  have hSm : ∀ l, l ∈ (decodeInst S).Sminus ↔
      ∃ v, (relsOf (Fin S.card)).minus v ∧ readVec (presCoords S) (pOne S) v = l := fun l => by
    simp only [decodeInst, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and]
    rfl
  have hell : (decodeInst S).ellNum =
      {p | (relsOf (Fin S.card)).pos p ∧ (relsOf (Fin S.card)).ell p}.ncard := by
    change (Finset.univ.filter fun p => pPos S p && pEll S p).card = _
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    congr 1
    ext p
    simp only [Finset.mem_univ, true_and, Bool.and_eq_true, Set.mem_ofPred_eq]
    rfl
  rw [isYes_iff q _ hlen]
  change _ ↔ (relsOf (Fin S.card)).Yes q.1
  rw [yes_iff_lists (relsOf (Fin S.card)) (presCoords S) (pOne S) q.1 hnd hps
    (fun _ _ => Iff.rfl) (pXone S) (fun _ => Iff.rfl) hwf.inj _ _ hSp hSm, ← hell]
  simp only [decodeInst, Nat.div_one, List.length_map]

theorem decode_total (S : FinPresentation (L q)) (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  have hwf : (relsOf (Fin S.card)).WF := (realize_wfSentence q (Fin S.card)).mp hW
  have hw : wfB S = true := (wfB_iff S).mpr hwf
  simp [decode, hw]

end Decoding

/-- The decoding of well-formed structures into concrete instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := decode_sound
  total := fun S _ hW => decode_total S hW

end Spec

/-- Theorem 7.1: `k-Counterfactual Explanation({0, 1}, D_H)` is NP-complete for every
fixed odd `k ≥ 1`, on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Complete (Spec.wellFormed q ⊓ Spec.problem q)
