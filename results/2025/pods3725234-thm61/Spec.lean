import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Theorem 6.1 on finite structures

`k`-Counterfactual Explanation(ℝ, D₁) restricted to `|S⁺| = |S⁻| = (k + 1)/2` (Barceló,
Kozachinskiy, Romero, Subercaseaux, Verschae, PODS 2025, Theorem 6.1), stated with the
DescriptiveComplexity library.

* `Spec.L q`: the vocabulary. A structure has points (of `S⁺`, of `S⁻`, and `x̄`),
  coordinates, and bit positions linearly ordered by `le`. An entry of a vector is a rational
  given by a sign and the binary digits of its numerator (in absolute value) and of its
  denominator; so is `ℓ`.
* `Spec.problem q`: the yes-instances, read off a structure (`Spec.CFHolds`).
* `Spec.wfSentence q`, `Spec.wellFormed q`: the first-order well-formedness condition.
* `Spec.encoding q`, `Spec.faithful q`: the encoding of `Problem.Instance` and its
  faithfulness for `Problem.IsYes q`.
* `Spec.decoding q`: the computable decoding of well-formed structures.
* `MainStatement`: the claim of the paper, NP-completeness for every odd `k`.

See `Spec.NOTES.md` for the encoding and the choices made in it.
-/

namespace Spec
open FirstOrder Language Structure DescriptiveComplexity

/-- The relational vocabulary of counterfactual-explanation instances. -/
fo_language cfLang with cf where
  /-- `pos p`: `p` is a point of `S⁺`. -/
  pos : 1
  /-- `neg p`: `p` is a point of `S⁻`. -/
  neg : 1
  /-- `query p`: `p` is the point `x̄`. -/
  query : 1
  /-- `coord c`: `c` is a coordinate (a dimension index). -/
  coord : 1
  /-- `bitpos b`: `b` is a bit position. -/
  bitpos : 1
  /-- `le b b'`: the linear order of the bit positions, carrying place values. -/
  le : 2
  /-- `entry p c`: the vector of the point `p` has an entry at the coordinate `c`. -/
  entry : 2
  /-- `sgn p c`: the entry of `p` at `c` is negative. -/
  sgn : 2
  /-- `numBit p c b`: the absolute value of the numerator of the entry of `p` at `c`
  has bit 1 at the position `b`. -/
  numBit : 3
  /-- `denBit p c b`: the denominator of the entry of `p` at `c` has bit 1 at the
  position `b`. -/
  denBit : 3
  /-- `ellSgn`: the bound `ℓ` is negative (a nullary relation). -/
  ellSgn : 0
  /-- `ellNum b`: the absolute value of the numerator of `ℓ` has bit 1 at `b`. -/
  ellNum : 1
  /-- `ellDen b`: the denominator of `ℓ` has bit 1 at `b`. -/
  ellDen : 1

/-- The vocabulary of the problem with parameter `q` (it does not depend on `q`). -/
abbrev L (_q : Problem.Param) : Language := Spec.cfLang

instance (q : Problem.Param) : (L q).IsRelational := inferInstanceAs Spec.cfLang.IsRelational

/-! ### Reading the vocabulary off a structure -/

section Preds

variable {A : Type} [Spec.cfLang.Structure A]

/-- `a` is a point of `S⁺`. -/
def CFPos (a : A) : Prop := RelMap cfPos ![a]
/-- `a` is a point of `S⁻`. -/
def CFNeg (a : A) : Prop := RelMap cfNeg ![a]
/-- `a` is the point `x̄`. -/
def CFQuery (a : A) : Prop := RelMap cfQuery ![a]
/-- `a` is a coordinate. -/
def CFCoord (a : A) : Prop := RelMap cfCoord ![a]
/-- `a` is a bit position. -/
def CFBitpos (a : A) : Prop := RelMap cfBitpos ![a]
/-- The order of the bit positions. -/
def CFLe (a b : A) : Prop := RelMap cfLe ![a, b]
/-- The vector of `p` has an entry at `c`. -/
def CFEntry (p c : A) : Prop := RelMap cfEntry ![p, c]
/-- The entry of `p` at `c` is negative. -/
def CFSgn (p c : A) : Prop := RelMap cfSgn ![p, c]
/-- Bit `b` of the absolute value of the numerator of the entry of `p` at `c`. -/
def CFNumBit (p c b : A) : Prop := RelMap cfNumBit ![p, c, b]
/-- Bit `b` of the denominator of the entry of `p` at `c`. -/
def CFDenBit (p c b : A) : Prop := RelMap cfDenBit ![p, c, b]
/-- Bit `b` of the absolute value of the numerator of `ℓ`. -/
def CFEllNum (b : A) : Prop := RelMap cfEllNum ![b]
/-- Bit `b` of the denominator of `ℓ`. -/
def CFEllDen (b : A) : Prop := RelMap cfEllDen ![b]

/-- The bound `ℓ` is negative. -/
def CFEllSgn (A : Type) [Spec.cfLang.Structure A] : Prop := RelMap (M := A) cfEllSgn ![]

/-- The number written in binary by a set of bit positions. -/
noncomputable def natVal (b : A → Prop) : ℕ := binNum (CFLe (A := A)) CFBitpos b

open Classical in
/-- The rational number of a sign and a numerator and denominator in binary. -/
noncomputable def ratVal (neg : Prop) (num den : A → Prop) : ℚ :=
  (if neg then -1 else 1) * (natVal num : ℚ) / (natVal den : ℚ)

/-- The entry of the vector of the point `p` at the coordinate `c`. -/
noncomputable def entryVal (p c : A) : ℚ := ratVal (CFSgn p c) (CFNumBit p c) (CFDenBit p c)

/-- The bound `ℓ`. -/
noncomputable def ellVal (A : Type) [Spec.cfLang.Structure A] : ℚ :=
  ratVal (CFEllSgn A) (CFEllNum (A := A)) CFEllDen

/-- The coordinates of a structure: the index set of its real vector space. -/
abbrev Coords (A : Type) [Spec.cfLang.Structure A] : Type := {c : A // CFCoord c}

/-- The real vector of a point, indexed by the coordinates. -/
noncomputable def vecOf (p : A) : Coords A → ℝ := fun c => (entryVal p c.1 : ℝ)

/-- The set `S⁺` of real vectors. -/
def posSet (A : Type) [Spec.cfLang.Structure A] : Set (Coords A → ℝ) :=
  {v | ∃ p, CFPos p ∧ vecOf p = v}

/-- The set `S⁻` of real vectors. -/
def negSet (A : Type) [Spec.cfLang.Structure A] : Set (Coords A → ℝ) :=
  {v | ∃ p, CFNeg p ∧ vecOf p = v}

end Preds

/-! ### `k`-NN classification over an arbitrary index set -/

section Knn

variable {ι : Type}

/-- The ℓ₁ distance between two real vectors indexed by `ι`. -/
noncomputable def dist1 (u v : ι → ℝ) : ℝ := ∑ᶠ i, |u i - v i|

/-- `f^k_{S⁺,S⁻}(x̄) = 1` under the ℓ₁ distance, with optimistic tie-breaking, over the
index set `ι` (the definition of `Problem.knnPositive`). -/
def knnPos (k : ℕ) (Sp Sn : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  ∃ T : Set (ι → ℝ), T ⊆ Sp ∪ Sn ∧ T.ncard = k ∧ k < 2 * (T ∩ Sp).ncard ∧
    ∀ y ∈ T, ∀ z ∈ (Sp ∪ Sn) \ T, dist1 x y ≤ dist1 x z

variable {ι' : Type}

/-- A distance-preserving bijection of vector spaces preserves the classifier. -/
theorem knnPos_image (Φ : (ι → ℝ) ≃ (ι' → ℝ)) (hΦ : ∀ u v, dist1 (Φ u) (Φ v) = dist1 u v)
    {k : ℕ} {Sp Sn : Set (ι → ℝ)} {x : ι → ℝ} (h : knnPos k Sp Sn x) :
    knnPos k (Φ '' Sp) (Φ '' Sn) (Φ x) := by
  obtain ⟨T, hT, hcard, hmaj, hd⟩ := h
  refine ⟨Φ '' T, ?_, ?_, ?_, ?_⟩
  · rw [← Set.image_union]
    exact Set.image_mono hT
  · rw [Set.ncard_image_of_injective _ Φ.injective, hcard]
  · rw [← Set.image_inter Φ.injective, Set.ncard_image_of_injective _ Φ.injective]
    exact hmaj
  · rintro _ ⟨y, hy, rfl⟩ z hz
    rw [← Set.image_union, ← Set.image_sdiff Φ.injective] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    rw [hΦ, hΦ]
    exact hd y hy z hz

theorem knnPos_image_iff (Φ : (ι → ℝ) ≃ (ι' → ℝ)) (hΦ : ∀ u v, dist1 (Φ u) (Φ v) = dist1 u v)
    {k : ℕ} {Sp Sn : Set (ι → ℝ)} {x : ι → ℝ} :
    knnPos k (Φ '' Sp) (Φ '' Sn) (Φ x) ↔ knnPos k Sp Sn x := by
  refine ⟨fun h => ?_, knnPos_image Φ hΦ⟩
  have hΦ' : ∀ u v, dist1 (Φ.symm u) (Φ.symm v) = dist1 u v := fun u v => by
    rw [← hΦ, Φ.apply_symm_apply, Φ.apply_symm_apply]
  have := knnPos_image Φ.symm hΦ' h
  simpa only [Equiv.symm_image_image, Equiv.symm_apply_apply] using this

/-- Reindexing real vectors along a bijection of index sets. -/
def reindex (e : ι ≃ ι') : (ι → ℝ) ≃ (ι' → ℝ) := e.arrowCongr (Equiv.refl ℝ)

theorem reindex_apply (e : ι ≃ ι') (u : ι → ℝ) (i : ι') : reindex e u i = u (e.symm i) := rfl

theorem dist1_reindex (e : ι ≃ ι') (u v : ι → ℝ) :
    dist1 (reindex e u) (reindex e v) = dist1 u v := by
  unfold dist1
  simp only [reindex_apply]
  exact finsum_comp_equiv e.symm (f := fun i => |u i - v i|)

/-- The whole counterfactual question transports along a reindexing. -/
theorem exists_counterfactual_reindex (e : ι ≃ ι') (k : ℕ) (Sp Sn : Set (ι → ℝ)) (x : ι → ℝ)
    (r : ℝ) :
    (∃ y, dist1 (reindex e x) y ≤ r ∧ ¬ (knnPos k (reindex e '' Sp) (reindex e '' Sn)
        (reindex e x) ↔ knnPos k (reindex e '' Sp) (reindex e '' Sn) y)) ↔
      ∃ y, dist1 x y ≤ r ∧ ¬ (knnPos k Sp Sn x ↔ knnPos k Sp Sn y) := by
  have hd := dist1_reindex e
  constructor
  · rintro ⟨y, hy, hc⟩
    refine ⟨(reindex e).symm y, ?_, ?_⟩
    · rwa [← hd, Equiv.apply_symm_apply]
    · have h2 := knnPos_image_iff (reindex e) hd (k := k) (Sp := Sp) (Sn := Sn)
        (x := (reindex e).symm y)
      rw [Equiv.apply_symm_apply] at h2
      rwa [h2, knnPos_image_iff (reindex e) hd] at hc
  · rintro ⟨y, hy, hc⟩
    refine ⟨reindex e y, by rwa [hd], ?_⟩
    rwa [knnPos_image_iff (reindex e) hd, knnPos_image_iff (reindex e) hd]

end Knn

/-! ### The problem on finite structures -/

/-- The yes-instances: `|S⁺| = |S⁻| = (k + 1)/2` (points counted as elements), the points of
`S⁺` carry distinct vectors and so do those of `S⁻`, `|S⁺ ∪ S⁻| ≥ k` (as sets of vectors),
`ℓ > 0`, and some `ȳ` within ℓ₁ distance `ℓ` of `x̄` is classified differently from `x̄`. -/
def CFHolds (k : ℕ) (A : Type) [Spec.cfLang.Structure A] : Prop :=
  Nat.card {a : A // CFPos a} = (k + 1) / 2 ∧ Nat.card {a : A // CFNeg a} = (k + 1) / 2 ∧
  (∀ a b : A, CFPos a → CFPos b → vecOf a = vecOf b → a = b) ∧
  (∀ a b : A, CFNeg a → CFNeg b → vecOf a = vecOf b → a = b) ∧
  k ≤ (posSet A ∪ negSet A).ncard ∧ 0 < ellVal A ∧
  ∃ x : A, CFQuery x ∧ ∃ y : Coords A → ℝ, dist1 (vecOf x) y ≤ (ellVal A : ℝ) ∧
    ¬ (knnPos k (posSet A) (negSet A) (vecOf x) ↔ knnPos k (posSet A) (negSet A) y)

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Spec.cfLang.Structure A] [Spec.cfLang.Structure B]

private theorem relMap_equiv₀ (g : A ≃[Spec.cfLang] B) (r : Spec.cfLang.Relations 0) :
    RelMap r (![] : Fin 0 → A) ↔ RelMap r (![] : Fin 0 → B) := by
  have h := StrongHomClass.map_rel g r ![]
  have hv : g ∘ (![] : Fin 0 → A) = ![] := funext fun j => j.elim0
  rw [hv] at h
  exact h.symm

private theorem relMap_equiv₃' (g : A ≃[Spec.cfLang] B) (r : Spec.cfLang.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![g a, g b, g c] := by
  have h := StrongHomClass.map_rel g r ![a, b, c]
  have hv : g ∘ ![a, b, c] = ![g a, g b, g c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

private theorem ellSgn_iso (g : A ≃[Spec.cfLang] B)
    : CFEllSgn B ↔ CFEllSgn A :=
  (relMap_equiv₀ g cfEllSgn).symm

private theorem pos_iso (g : A ≃[Spec.cfLang] B)
    (a : A) : CFPos (g a) ↔ CFPos a :=
  (relMap_equiv₁ g cfPos a).symm
private theorem neg_iso (g : A ≃[Spec.cfLang] B)
    (a : A) : CFNeg (g a) ↔ CFNeg a :=
  (relMap_equiv₁ g cfNeg a).symm
private theorem query_iso (g : A ≃[Spec.cfLang] B)
    (a : A) : CFQuery (g a) ↔ CFQuery a :=
  (relMap_equiv₁ g cfQuery a).symm
private theorem coord_iso (g : A ≃[Spec.cfLang] B)
    (a : A) : CFCoord (g a) ↔ CFCoord a :=
  (relMap_equiv₁ g cfCoord a).symm

private theorem natVal_iso (g : A ≃[Spec.cfLang] B)
    (b : A → Prop) (b' : B → Prop) (h : ∀ a, b a ↔ b' (g a)) :
    natVal b = natVal b' :=
  binNum_equiv g.toEquiv (fun a a' => relMap_equiv₂ g cfLe a a')
    (fun a => relMap_equiv₁ g cfBitpos a) h

private theorem ratVal_iso (g : A ≃[Spec.cfLang] B)
    {n : Prop} {n' : Prop} (hn : n ↔ n') (num den : A → Prop)
    (num' den' : B → Prop) (h1 : ∀ a, num a ↔ num' (g a)) (h2 : ∀ a, den a ↔ den' (g a)) :
    ratVal n num den = ratVal n' num' den' := by
  unfold ratVal
  rw [natVal_iso g num num' h1, natVal_iso g den den' h2, propext hn]

private theorem entryVal_iso (g : A ≃[Spec.cfLang] B)
    (p c : A) : entryVal (g p) (g c) = entryVal p c :=
  (ratVal_iso g (relMap_equiv₂ g cfSgn p c) _ _ _ _ (fun b => relMap_equiv₃' g cfNumBit p c b)
    (fun b => relMap_equiv₃' g cfDenBit p c b)).symm

private theorem ellVal_iso (g : A ≃[Spec.cfLang] B) : ellVal B = ellVal A :=
  (ratVal_iso g (ellSgn_iso g).symm _ _ _ _ (fun b => relMap_equiv₁ g cfEllNum b)
    (fun b => relMap_equiv₁ g cfEllDen b)).symm

/-- The bijection of coordinates induced by an isomorphism. -/
private def coordEquiv (g : A ≃[Spec.cfLang] B) : Coords A ≃ Coords B :=
  g.toEquiv.subtypeEquiv fun c => (coord_iso g c).symm

private theorem vecOf_iso (g : A ≃[Spec.cfLang] B)
    (p : A) : vecOf (g p) = reindex (coordEquiv g) (vecOf p) := by
  funext c
  rw [reindex_apply]
  have hc : c.1 = g ((coordEquiv g).symm c).1 := by
    conv_lhs => rw [← (coordEquiv g).apply_symm_apply c]
    rfl
  simp only [vecOf]
  rw [hc, entryVal_iso]

private theorem posSet_iso (g : A ≃[Spec.cfLang] B)
    : posSet B = reindex (coordEquiv g) '' posSet A := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨p, rfl⟩ := g.toEquiv.surjective p
    exact ⟨vecOf p, ⟨p, (pos_iso g p).mp hp, rfl⟩, (vecOf_iso g p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨g p, (pos_iso g p).mpr hp, vecOf_iso g p⟩

private theorem negSet_iso (g : A ≃[Spec.cfLang] B)
    : negSet B = reindex (coordEquiv g) '' negSet A := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨p, rfl⟩ := g.toEquiv.surjective p
    exact ⟨vecOf p, ⟨p, (neg_iso g p).mp hp, rfl⟩, (vecOf_iso g p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨g p, (neg_iso g p).mpr hp, vecOf_iso g p⟩

private theorem cfHolds_of_iso (g : A ≃[Spec.cfLang] B)
    (k : ℕ) (h : CFHolds k A) : CFHolds k B := by
  obtain ⟨hp, hn, hip, hin, hk, hl, x, hx, hy⟩ := h
  have hinj : Function.Injective (reindex (coordEquiv g)) := (reindex _).injective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, g x, (query_iso g x).mpr hx, ?_⟩
  · rw [← hp]
    exact (Nat.card_congr (g.toEquiv.subtypeEquiv fun a => (pos_iso g a).symm)).symm
  · rw [← hn]
    exact (Nat.card_congr (g.toEquiv.subtypeEquiv fun a => (neg_iso g a).symm)).symm
  · intro a b ha hb hv
    obtain ⟨a, rfl⟩ := g.toEquiv.surjective a
    obtain ⟨b, rfl⟩ := g.toEquiv.surjective b
    have hv' : vecOf (g a) = vecOf (g b) := hv
    rw [vecOf_iso, vecOf_iso] at hv'
    exact congrArg _ (hip a b ((pos_iso g a).mp ha) ((pos_iso g b).mp hb) (hinj hv'))
  · intro a b ha hb hv
    obtain ⟨a, rfl⟩ := g.toEquiv.surjective a
    obtain ⟨b, rfl⟩ := g.toEquiv.surjective b
    have hv' : vecOf (g a) = vecOf (g b) := hv
    rw [vecOf_iso, vecOf_iso] at hv'
    exact congrArg _ (hin a b ((neg_iso g a).mp ha) ((neg_iso g b).mp hb) (hinj hv'))
  · rw [posSet_iso g, negSet_iso g, ← Set.image_union, Set.ncard_image_of_injective _ hinj]
    exact hk
  · rwa [ellVal_iso g]
  · rw [posSet_iso g, negSet_iso g, ellVal_iso g, vecOf_iso g]
    exact (exists_counterfactual_reindex _ _ _ _ _ _).mpr hy

theorem cfHolds_iso (g : A ≃[Spec.cfLang] B) (k : ℕ) : CFHolds k A ↔ CFHolds k B :=
  ⟨cfHolds_of_iso g k, cfHolds_of_iso g.symm k⟩

end Iso

/-- The problem on finite structures: `k`-Counterfactual Explanation(ℝ, D₁) restricted to
`|S⁺| = |S⁻| = (k + 1)/2`, read on an encoded structure. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A inst => @CFHolds q.val A inst
  iso_invariant := fun g => cfHolds_iso g q.val

/-! ### Reading a concrete instance off a structure -/

section Bridge

variable {A : Type} [Spec.cfLang.Structure A]

/-- The list of the entries of the point `p` along the list of coordinates `cs`. -/
noncomputable def vecList (cs : List A) (p : A) : List ℚ := cs.map (entryVal p)

/-- The concrete instance read off a structure along lists of its coordinates, of the points
of `S⁺` and of `S⁻`, and the point `x̄`. -/
noncomputable def readInstance (cs ps ns : List A) (x0 : A) : Problem.Instance :=
  ⟨ps.map (vecList cs), ns.map (vecList cs), vecList cs x0, ellVal A⟩

theorem l1Dist_eq_dist1 {n : ℕ} (u v : Fin n → ℝ) : Problem.l1Dist u v = dist1 u v :=
  (finsum_eq_sum_of_fintype _).symm

theorem knnPositive_iff {n : ℕ} (k : ℕ) (Sp Sn : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    Problem.knnPositive k Sp Sn x ↔ knnPos k Sp Sn x := by
  simp only [Problem.knnPositive, knnPos, l1Dist_eq_dist1]

open Classical in
/-- The enumeration of the coordinates given by a list without repetitions of all of them. -/
noncomputable def coordEnum (cs : List A) (hcs : cs.Nodup) (hcsm : ∀ a, a ∈ cs ↔ CFCoord a) :
    Fin cs.length ≃ Coords A :=
  (hcs.getEquiv cs).trans (Equiv.subtypeEquivRight hcsm)

theorem coordEnum_apply (cs : List A) (hcs : cs.Nodup) (hcsm : ∀ a, a ∈ cs ↔ CFCoord a)
    (i : Fin cs.length) : (coordEnum cs hcs hcsm i).1 = cs.get i := rfl

omit [Spec.cfLang.Structure A] in
private theorem nat_card_of_list (P : A → Prop) (ps : List A) (hps : ps.Nodup)
    (hpsm : ∀ a, a ∈ ps ↔ P a) : Nat.card {a // P a} = ps.length := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => (hpsm a).symm),
    ← Nat.card_congr (hps.getEquiv ps), Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem vecList_eq_iff (cs : List A) (hcsm : ∀ a, a ∈ cs ↔ CFCoord a) (a b : A) :
    vecList cs a = vecList cs b ↔ vecOf a = vecOf b := by
  rw [vecList, vecList, List.map_inj_left, funext_iff]
  constructor
  · intro h c
    simp only [vecOf]
    rw [h c.1 ((hcsm c.1).mpr c.2)]
  · intro h c hc
    have := h ⟨c, (hcsm c).mp hc⟩
    simp only [vecOf] at this
    exact_mod_cast this

/-- **The bridge.** Along lists without repetitions of the coordinates (at least one), of the
points of `S⁺`, of the points of `S⁻`, and the unique point `x̄`, a structure is a
yes-instance exactly when the concrete instance read off it is. -/
theorem isYes_readInstance_iff (q : Problem.Param) (cs ps ns : List A) (x0 : A)
    (hcs : cs.Nodup) (hcsm : ∀ a, a ∈ cs ↔ CFCoord a) (hcne : cs ≠ [])
    (hps : ps.Nodup) (hpsm : ∀ a, a ∈ ps ↔ CFPos a)
    (hns : ns.Nodup) (hnsm : ∀ a, a ∈ ns ↔ CFNeg a)
    (hx : ∀ a, CFQuery a ↔ a = x0) :
    Problem.IsYes q (readInstance cs ps ns x0) ↔ CFHolds q.val A := by
  set I := readInstance cs ps ns x0 with hI
  have hdim : I.dim = cs.length := List.length_map _
  let e : Fin I.dim ≃ Coords A := (finCongr hdim).trans (coordEnum cs hcs hcsm)
  let Ψ := reindex e.symm
  have hΨ : Function.Injective Ψ := Ψ.injective
  have hvec : ∀ p, Problem.toVec I.dim (vecList cs p) = Ψ (vecOf p) := by
    intro p
    funext i
    rw [reindex_apply, Equiv.symm_symm]
    have hi : (i : ℕ) < cs.length := hdim ▸ i.2
    simp only [Problem.toVec, vecOf, vecList, e, Equiv.trans_apply, coordEnum_apply, finCongr_apply]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    rfl
  have hset : ∀ (P : A → Prop) (l : List A), (∀ a, a ∈ l ↔ P a) →
      Problem.toSet I.dim (l.map (vecList cs)) = Ψ '' {v | ∃ p, P p ∧ vecOf p = v} := by
    intro P l hl
    ext w
    simp only [Problem.toSet, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨vecOf p, ⟨p, (hl p).mp hp, rfl⟩, (hvec p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨vecList cs p, ⟨p, (hl p).mpr hp, rfl⟩, hvec p⟩
  have hpos : Problem.toSet I.dim I.Spos = Ψ '' posSet A := hset _ ps hpsm
  have hneg : Problem.toSet I.dim I.Sneg = Ψ '' negSet A := hset _ ns hnsm
  have hxv : Problem.toVec I.dim I.x = Ψ (vecOf x0) := hvec x0
  have hnodup : ∀ (P : A → Prop) (l : List A), l.Nodup → (∀ a, a ∈ l ↔ P a) →
      ((l.map (vecList cs)).Nodup ↔ ∀ a b : A, P a → P b → vecOf a = vecOf b → a = b) := by
    intro P l hl hlm
    rw [List.nodup_map_iff_inj_on hl]
    constructor
    · intro h a b ha hb hv
      exact h a ((hlm a).mpr ha) b ((hlm b).mpr hb) ((vecList_eq_iff cs hcsm a b).mpr hv)
    · intro h a ha b hb hv
      exact h a b ((hlm a).mp ha) ((hlm b).mp hb) ((vecList_eq_iff cs hcsm a b).mp hv)
  have hlen : ∀ l : List A, ∀ v ∈ l.map (vecList cs), v.length = I.dim := by
    intro l v hv
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hv
    rw [hdim, vecList, List.length_map]
  have hdimpos : 0 < I.dim := by
    rw [hdim]
    exact List.length_pos_iff.mpr hcne
  have hSp : I.Spos = ps.map (vecList cs) := rfl
  have hSn : I.Sneg = ns.map (vecList cs) := rfl
  unfold Problem.IsYes Problem.WellFormed CFHolds
  rw [hpos, hneg, hxv, ← Set.image_union, Set.ncard_image_of_injective _ hΨ, hSp, hSn,
    hnodup _ ps hps hpsm, hnodup _ ns hns hnsm]
  have hcp : (ps.map (vecList cs)).length = Nat.card {a : A // CFPos a} := by
    rw [nat_card_of_list _ ps hps hpsm]
    exact List.length_map _
  have hcn : (ns.map (vecList cs)).length = Nat.card {a : A // CFNeg a} := by
    rw [nat_card_of_list _ ns hns hnsm]
    exact List.length_map _
  rw [hcp, hcn]
  have hell : I.ell = ellVal A := rfl
  have hex : (∃ y : Fin I.dim → ℝ, Problem.l1Dist (Ψ (vecOf x0)) y ≤ (I.ell : ℝ) ∧
      Problem.IsCounterfactual q.val (Ψ '' posSet A) (Ψ '' negSet A) (Ψ (vecOf x0)) y) ↔
      ∃ x : A, CFQuery x ∧ ∃ y : Coords A → ℝ, dist1 (vecOf x) y ≤ (ellVal A : ℝ) ∧
        ¬ (knnPos q.val (posSet A) (negSet A) (vecOf x) ↔
          knnPos q.val (posSet A) (negSet A) y) := by
    simp only [Problem.IsCounterfactual, knnPositive_iff, l1Dist_eq_dist1, hell]
    rw [exists_counterfactual_reindex]
    constructor
    · exact fun h => ⟨x0, (hx x0).mpr rfl, h⟩
    · rintro ⟨x, hxq, h⟩
      rwa [(hx x).mp hxq] at h
  rw [hex]
  constructor
  · rintro ⟨⟨-, -, -, h1, h2, h3, h4, h5, h6⟩, h7⟩
    exact ⟨h3, h4, h1, h2, h5, h6, h7⟩
  · rintro ⟨h3, h4, h1, h2, h5, h6, h7⟩
    exact ⟨⟨hdimpos, hlen ps, hlen ns, h1, h2, h3, h4, h5, h6⟩, h7⟩

end Bridge

/-! ### Well-formedness -/

/-- The core of well-formedness: there is exactly one point `x̄`, at least one coordinate, and
every point has an entry at every coordinate. -/
noncomputable def coreSentence : Spec.cfLang.Sentence :=
  (fo% ∃ x, cfQuery(x) ∧ ∀ y, cfQuery(y) → y ≐ x) ⊓
  ((fo% ∃ c, cfCoord(c)) ⊓
  (fo% ∀ p c, (cfPos(p) ∨ cfNeg(p) ∨ cfQuery(p)) ∧ cfCoord(c) → cfEntry(p, c)))

/-- The shape of an encoded instance: every element has exactly one sort among points of `S⁺`,
points of `S⁻`, the point `x̄`, coordinates and bit positions; the order is a linear order of
the bit positions; every relation holds only between elements of the expected sorts; and
every denominator (of an entry, and of `ℓ`) is nonzero. -/
noncomputable def shapeSentence : Spec.cfLang.Sentence :=
  (fo% ∀ a, cfPos(a) ∨ cfNeg(a) ∨ cfQuery(a) ∨ cfCoord(a) ∨ cfBitpos(a)) ⊓
  ((fo% ∀ a, (cfPos(a) → ¬ cfNeg(a) ∧ ¬ cfQuery(a) ∧ ¬ cfCoord(a) ∧ ¬ cfBitpos(a)) ∧
      (cfNeg(a) → ¬ cfQuery(a) ∧ ¬ cfCoord(a) ∧ ¬ cfBitpos(a)) ∧
      (cfQuery(a) → ¬ cfCoord(a) ∧ ¬ cfBitpos(a)) ∧ (cfCoord(a) → ¬ cfBitpos(a))) ⊓
  ((fo% ∀ a b, cfLe(a, b) → cfBitpos(a) ∧ cfBitpos(b)) ⊓
  ((fo% ∀ a, cfBitpos(a) → cfLe(a, a)) ⊓
  ((fo% ∀ a b c, cfLe(a, b) ∧ cfLe(b, c) → cfLe(a, c)) ⊓
  ((fo% ∀ a b, cfLe(a, b) ∧ cfLe(b, a) → a ≐ b) ⊓
  ((fo% ∀ a b, cfBitpos(a) ∧ cfBitpos(b) → cfLe(a, b) ∨ cfLe(b, a)) ⊓
  ((fo% ∀ p c, cfEntry(p, c) → (cfPos(p) ∨ cfNeg(p) ∨ cfQuery(p)) ∧ cfCoord(c)) ⊓
  ((fo% ∀ p c, cfSgn(p, c) → cfEntry(p, c)) ⊓
  ((fo% ∀ p c b, cfNumBit(p, c, b) → cfEntry(p, c) ∧ cfBitpos(b)) ⊓
  ((fo% ∀ p c b, cfDenBit(p, c, b) → cfEntry(p, c) ∧ cfBitpos(b)) ⊓
  ((fo% ∀ b, cfEllNum(b) → cfBitpos(b)) ⊓
  ((fo% ∀ b, cfEllDen(b) → cfBitpos(b)) ⊓
  ((fo% ∀ p c, cfEntry(p, c) → ∃ b, cfDenBit(p, c, b)) ⊓
  (fo% ∃ b, cfEllDen(b)))))))))))))))

/-- The well-formedness sentence: the core and the shape. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  coreSentence ⊓ shapeSentence

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

section WF

variable (A : Type) [Spec.cfLang.Structure A]

/-- The meaning of `coreSentence`. -/
def CoreWF : Prop :=
  (∃ x : A, CFQuery x ∧ ∀ y : A, CFQuery y → y = x) ∧ (∃ c : A, CFCoord c) ∧
  ∀ p c : A, (CFPos p ∨ CFNeg p ∨ CFQuery p) ∧ CFCoord c → CFEntry p c

/-- The meaning of `shapeSentence`. -/
def ShapeWF : Prop :=
  (∀ a : A, CFPos a ∨ CFNeg a ∨ CFQuery a ∨ CFCoord a ∨ CFBitpos a) ∧
  (∀ a : A, (CFPos a → ¬ CFNeg a ∧ ¬ CFQuery a ∧ ¬ CFCoord a ∧ ¬ CFBitpos a) ∧
      (CFNeg a → ¬ CFQuery a ∧ ¬ CFCoord a ∧ ¬ CFBitpos a) ∧
      (CFQuery a → ¬ CFCoord a ∧ ¬ CFBitpos a) ∧ (CFCoord a → ¬ CFBitpos a)) ∧
  (∀ a b : A, CFLe a b → CFBitpos a ∧ CFBitpos b) ∧
  (∀ a : A, CFBitpos a → CFLe a a) ∧
  (∀ a b c : A, CFLe a b ∧ CFLe b c → CFLe a c) ∧
  (∀ a b : A, CFLe a b ∧ CFLe b a → a = b) ∧
  (∀ a b : A, CFBitpos a ∧ CFBitpos b → CFLe a b ∨ CFLe b a) ∧
  (∀ p c : A, CFEntry p c → (CFPos p ∨ CFNeg p ∨ CFQuery p) ∧ CFCoord c) ∧
  (∀ p c : A, CFSgn p c → CFEntry p c) ∧
  (∀ p c b : A, CFNumBit p c b → CFEntry p c ∧ CFBitpos b) ∧
  (∀ p c b : A, CFDenBit p c b → CFEntry p c ∧ CFBitpos b) ∧
  (∀ b : A, CFEllNum b → CFBitpos b) ∧
  (∀ b : A, CFEllDen b → CFBitpos b) ∧
  (∀ p c : A, CFEntry p c → ∃ b, CFDenBit p c b) ∧
  (∃ b : A, CFEllDen b)

theorem realize_coreSentence : A ⊨ coreSentence ↔ CoreWF A := by
  simp only [coreSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_sup, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi]
  exact Iff.rfl

theorem realize_shapeSentence : A ⊨ shapeSentence ↔ ShapeWF A := by
  simp only [shapeSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, Formula.realize_not, Formula.realize_sup, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi]
  exact Iff.rfl

theorem wellFormed_iff (q : Problem.Param) : wellFormed q A ↔ CoreWF A ∧ ShapeWF A := by
  change A ⊨ coreSentence ⊓ shapeSentence ↔ _
  rw [Sentence.realize_inf, realize_coreSentence, realize_shapeSentence]

end WF

/-! ### The encoding -/

section Encoder

open Problem

/-- The points of an instance: those of `S⁺`, those of `S⁻` (in list order), and `x̄`. -/
abbrev PtIdx (i : Instance) : Type := Fin i.Spos.length ⊕ Fin i.Sneg.length ⊕ Unit

/-- The vector (list of entries) of a point. -/
def ptVec (i : Instance) : PtIdx i → List ℚ
  | .inl j => i.Spos.get j
  | .inr (.inl j) => i.Sneg.get j
  | .inr (.inr _) => i.x

/-- The number of coordinates of the encoding: the largest length of a vector. -/
def dimBound (i : Instance) : ℕ := ((i.x :: (i.Spos ++ i.Sneg)).map List.length).foldr max 0

/-- The universe of the encoding of an instance: its points, `dimBound i` coordinates, and
`size i` bit positions. -/
abbrev EncUniv (i : Instance) : Type := PtIdx i ⊕ Fin (dimBound i) ⊕ Fin (Problem.size i)

/-- The entry of a point at a coordinate (`0` beyond the length of its vector). -/
def entryAt (i : Instance) (p : PtIdx i) (c : ℕ) : ℚ := (ptVec i p).getD c 0

/-- The relations of the encoding. An entry `r` is written as its sign (`sgn`), the binary
digits of `|num r|` (`numBit`) and those of `den r` (`denBit`), `r` in lowest terms; the bit of
place value `2 ^ m` is at the `m`-th bit position. The same for `ℓ`. -/
def encRel (i : Instance) : ∀ {n}, Spec.cfLang.Relations n → (Fin n → EncUniv i) → Bool
  | _, .pos => fun x => match x 0 with
    | .inl (.inl _) => true
    | _ => false
  | _, .neg => fun x => match x 0 with
    | .inl (.inr (.inl _)) => true
    | _ => false
  | _, .query => fun x => match x 0 with
    | .inl (.inr (.inr _)) => true
    | _ => false
  | _, .coord => fun x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .bitpos => fun x => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .le => fun x => match x 0, x 1 with
    | .inr (.inr b), .inr (.inr b') => decide (b ≤ b')
    | _, _ => false
  | _, .entry => fun x => match x 0, x 1 with
    | .inl p, .inr (.inl c) => decide (c.1 < (ptVec i p).length)
    | _, _ => false
  | _, .sgn => fun x => match x 0, x 1 with
    | .inl p, .inr (.inl c) => decide (c.1 < (ptVec i p).length) && decide (entryAt i p c < 0)
    | _, _ => false
  | _, .numBit => fun x => match x 0, x 1, x 2 with
    | .inl p, .inr (.inl c), .inr (.inr b) =>
      decide (c.1 < (ptVec i p).length) && (entryAt i p c).num.natAbs.testBit b
    | _, _, _ => false
  | _, .denBit => fun x => match x 0, x 1, x 2 with
    | .inl p, .inr (.inl c), .inr (.inr b) =>
      decide (c.1 < (ptVec i p).length) && (entryAt i p c).den.testBit b
    | _, _, _ => false
  | _, .ellSgn => fun _ => decide (i.ell < 0)
  | _, .ellNum => fun x => match x 0 with
    | .inr (.inr b) => i.ell.num.natAbs.testBit b
    | _ => false
  | _, .ellDen => fun x => match x 0 with
    | .inr (.inr b) => i.ell.den.testBit b
    | _ => false

/-! Size bounds. -/

theorem le_foldr_max {l : List ℕ} {m : ℕ} (h : m ∈ l) : m ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {s : ℕ} (h : ∀ m ∈ l, m ≤ s) : l.foldr max 0 ≤ s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact max_le (h a List.mem_cons_self) (ih fun m hm => h m (List.mem_cons_of_mem _ hm))

theorem ratSize_le_vecSize {v : List ℚ} {r : ℚ} (h : r ∈ v) : ratSize r + 1 ≤ vecSize v := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => ratSize q + 1) h)
  simp only [vecSize]
  omega

theorem length_le_vecSize (v : List ℚ) : v.length + 1 ≤ vecSize v := by
  have := List.length_le_sum_of_one_le (v.map fun q => ratSize q + 1) (by simp)
  simp only [List.length_map] at this
  simp only [vecSize]
  omega

theorem vecSize_le_vecListSize {S : List (List ℚ)} {v : List ℚ} (h : v ∈ S) :
    vecSize v + 1 ≤ vecListSize S := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := vecSize) h)
  simp only [vecListSize]
  omega

theorem length_le_vecListSize (S : List (List ℚ)) : S.length + 1 ≤ vecListSize S := by
  have := List.length_le_sum_of_one_le (S.map vecSize)
    (by simp only [List.mem_map]; rintro _ ⟨v, -, rfl⟩; have := length_le_vecSize v; omega)
  simp only [List.length_map] at this
  simp only [vecListSize]
  omega

theorem vecSize_ptVec_le (i : Instance) (p : PtIdx i) : vecSize (ptVec i p) ≤ size i := by
  rcases p with j | j | u
  · have := vecSize_le_vecListSize (List.get_mem i.Spos j)
    simp only [ptVec, size]
    omega
  · have := vecSize_le_vecListSize (List.get_mem i.Sneg j)
    simp only [ptVec, size]
    omega
  · simp only [ptVec, size]
    omega

theorem length_ptVec_le_dimBound (i : Instance) (p : PtIdx i) :
    (ptVec i p).length ≤ dimBound i := by
  apply le_foldr_max
  rcases p with j | j | u
  · exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_append_left _ (List.get_mem _ j)))
  · exact List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_append_right _ (List.get_mem _ j)))
  · exact List.mem_map_of_mem List.mem_cons_self

theorem dimBound_le_size (i : Instance) : dimBound i ≤ size i := by
  apply foldr_max_le
  intro m hm
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  have h1 := length_le_vecSize v
  rcases List.mem_cons.mp hv with rfl | hv
  · simp only [size]
    omega
  · rcases List.mem_append.mp hv with hv | hv
    · have := vecSize_le_vecListSize hv
      simp only [size]
      omega
    · have := vecSize_le_vecListSize hv
      simp only [size]
      omega

theorem card_encUniv (i : Instance) :
    Nat.card (EncUniv i) = i.Spos.length + (i.Sneg.length + 1) + (dimBound i + size i) := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]

/-- The encoding of instances. -/
def enc : Encoding Spec.cfLang Instance where
  size := Problem.size
  Univ := EncUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i => encRel i
  card_le := Encoding.linear_bound (c := 5) fun i => by
    rw [card_encUniv]
    have h1 := length_le_vecListSize i.Spos
    have h2 := length_le_vecListSize i.Sneg
    have h3 := dimBound_le_size i
    simp only [size] at h3 ⊢
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    rw [card_encUniv]
    omega

/-- The encoding, for the problem with parameter `q`. -/
def encoding (q : Param) : Encoding (L q) Instance := enc

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

end Encoder

/-! ### The encoded structures -/

section EncSem

open Problem

variable {i : Instance}

theorem enc_relBool {n} (R : Spec.cfLang.Relations n) (x : Fin n → enc.Univ i) :
    enc.relBool i R x = encRel i R (x : Fin n → EncUniv i) := rfl

/-- The element of a point. -/
def ptE (i : Instance) (p : PtIdx i) : enc.Univ i := Sum.inl p
/-- The element of a coordinate. -/
def coordE (i : Instance) (c : Fin (dimBound i)) : enc.Univ i := Sum.inr (Sum.inl c)
/-- The element of a bit position. -/
def bitE (i : Instance) (b : Fin (size i)) : enc.Univ i := Sum.inr (Sum.inr b)
/-- The element of `x̄`. -/
def xE (i : Instance) : enc.Univ i := ptE i (.inr (.inr ()))

theorem ratSize_entryAt_le (p : PtIdx i) (c : ℕ) (hc : c < (ptVec i p).length) :
    ratSize (entryAt i p c) ≤ size i := by
  have hmem : entryAt i p c ∈ ptVec i p := by
    rw [entryAt, List.getD_eq_getElem _ _ hc]
    exact List.getElem_mem hc
  have := ratSize_le_vecSize hmem
  have := vecSize_ptVec_le i p
  omega

theorem ratSize_ell_le : ratSize i.ell ≤ size i := by
  simp only [size]
  omega

theorem natAbs_lt_of_ratSize_le {r : ℚ} {B : ℕ} (h : ratSize r ≤ B) : r.num.natAbs < 2 ^ B :=
  Nat.size_le.mp (by unfold ratSize intSize at h; omega)

theorem den_lt_of_ratSize_le {r : ℚ} {B : ℕ} (h : ratSize r ≤ B) : r.den < 2 ^ B :=
  Nat.size_le.mp (by unfold ratSize at h; omega)

theorem lt_of_testBit {w B m : ℕ} (hw : w < 2 ^ B) (hm : w.testBit m = true) : m < B := by
  by_contra h
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num)
    (Nat.le_of_not_lt h)))] at hm
  exact absurd hm (by simp)

theorem shapeWF_enc (i : Instance) : ShapeWF (enc.Univ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ((j | j | u) | c | b) <;>
      simp [CFPos, CFNeg, CFQuery, CFCoord, CFBitpos, enc_relBool, encRel]
  · rintro ((j | j | u) | c | b) <;>
      simp [CFPos, CFNeg, CFQuery, CFCoord, CFBitpos, enc_relBool, encRel]
  · rintro (p | c | b) (p' | c' | b') h <;> simp_all [CFLe, CFBitpos, enc_relBool, encRel]
  · rintro (p | c | b) h <;> simp_all [CFLe, CFBitpos, enc_relBool, encRel]
  · rintro (p | c | b) (p' | c' | b') (p'' | c'' | b'') ⟨h, h'⟩ <;>
      simp_all [CFLe, enc_relBool, encRel]
    exact le_trans h h'
  · rintro (p | c | b) (p' | c' | b') ⟨h, h'⟩ <;> simp_all [CFLe, enc_relBool, encRel]
    exact congrArg (fun x : Fin (size i) => (Sum.inr (Sum.inr x) : EncUniv i)) (le_antisymm h h')
  · rintro (p | c | b) (p' | c' | b') ⟨h, h'⟩ <;> simp_all [CFLe, CFBitpos, enc_relBool, encRel]
    exact le_total b b'
  · rintro ((j | j | u) | c | b) (p' | c' | b') h <;>
      simp_all [CFEntry, CFPos, CFNeg, CFQuery, CFCoord, enc_relBool, encRel]
  · rintro (p | c | b) (p' | c' | b') h <;> simp_all [CFSgn, CFEntry, enc_relBool, encRel]
  · rintro (p | c | b) (p' | c' | b') (p'' | c'' | b'') h <;>
      simp_all [CFNumBit, CFEntry, CFBitpos, enc_relBool, encRel]
  · rintro (p | c | b) (p' | c' | b') (p'' | c'' | b'') h <;>
      simp_all [CFDenBit, CFEntry, CFBitpos, enc_relBool, encRel]
  · rintro (p | c | b) h <;> simp_all [CFEllNum, CFBitpos, enc_relBool, encRel]
  · rintro (p | c | b) h <;> simp_all [CFEllDen, CFBitpos, enc_relBool, encRel]
  · rintro (p | c | b) (p' | c' | b') h <;> simp [CFEntry, enc_relBool, encRel] at h
    have hr := ratSize_entryAt_le p c' h
    obtain ⟨m, hm⟩ := Nat.exists_testBit_of_ne_zero (entryAt i p c').den_nz
    refine ⟨bitE i ⟨m, lt_of_testBit (den_lt_of_ratSize_le hr) hm⟩, ?_⟩
    simp [CFDenBit, enc_relBool, encRel, bitE, h, hm]
  · obtain ⟨m, hm⟩ := Nat.exists_testBit_of_ne_zero i.ell.den_nz
    refine ⟨bitE i ⟨m, lt_of_testBit (den_lt_of_ratSize_le ratSize_ell_le) hm⟩, ?_⟩
    simp [CFEllDen, enc_relBool, encRel, bitE, hm]

theorem binEnum_enc (i : Instance) :
    BinEnum (CFLe (A := enc.Univ i)) CFBitpos (bitE i) where
  injective := fun b b' h => Sum.inr_injective (Sum.inr_injective h)
  posn_iff q := by
    rcases q with p | c | b <;> simp [CFBitpos, enc_relBool, encRel, bitE]
    all_goals first
      | exact ⟨_, rfl⟩
      | (intro x h; cases h)
  le_iff b b' := by simp [CFLe, enc_relBool, encRel, bitE]

theorem natVal_enc (w : ℕ) (hw : w < 2 ^ size i) (b : enc.Univ i → Prop)
    (hb : ∀ p : Fin (size i), b (bitE i p) ↔ w.testBit (p : ℕ)) : natVal b = w :=
  (binEnum_enc i).binNum_eq_of_testBit w hw b hb

theorem ratVal_formula (r : ℚ) :
    (if r < 0 then (-1 : ℚ) else 1) * (r.num.natAbs : ℚ) / (r.den : ℚ) = r := by
  have key : ((r.num.natAbs : ℕ) : ℚ) = ((r.num.natAbs : ℤ) : ℚ) := rfl
  by_cases h : r < 0
  · have hn : r.num ≤ 0 := le_of_lt (Rat.num_neg.mpr h)
    simp only [h, ↓reduceIte]
    rw [key, Int.ofNat_natAbs_of_nonpos hn]
    push_cast
    rw [neg_one_mul, neg_neg, Rat.num_div_den]
  · have hn : 0 ≤ r.num := Rat.num_nonneg.mpr (not_lt.mp h)
    simp only [h, ↓reduceIte]
    rw [key, Int.natAbs_of_nonneg hn, one_mul,
      Rat.num_div_den]

theorem entryVal_enc (p : PtIdx i) (c : Fin (dimBound i)) (hc : c.1 < (ptVec i p).length) :
    entryVal (ptE i p) (coordE i c) = entryAt i p c := by
  have hr := ratSize_entryAt_le p c hc
  have hnum : natVal (CFNumBit (ptE i p) (coordE i c)) = (entryAt i p c).num.natAbs :=
    natVal_enc _ (natAbs_lt_of_ratSize_le hr) _ fun b => by
      simp [CFNumBit, enc_relBool, encRel, ptE, coordE, bitE, hc]
  have hden : natVal (CFDenBit (ptE i p) (coordE i c)) = (entryAt i p c).den :=
    natVal_enc _ (den_lt_of_ratSize_le hr) _ fun b => by
      simp [CFDenBit, enc_relBool, encRel, ptE, coordE, bitE, hc]
  have hsgn : CFSgn (ptE i p) (coordE i c) ↔ entryAt i p c < 0 := by
    simp [CFSgn, enc_relBool, encRel, ptE, coordE, hc]
  rw [entryVal, ratVal, hnum, hden]
  refine Eq.trans ?_ (ratVal_formula _)
  by_cases h : entryAt i p c < 0
  · simp [h, hsgn]
  · simp [h, hsgn]

theorem ellVal_enc (i : Instance) : ellVal (enc.Univ i) = i.ell := by
  have hnum : natVal (CFEllNum (A := enc.Univ i)) = i.ell.num.natAbs :=
    natVal_enc _ (natAbs_lt_of_ratSize_le ratSize_ell_le) _ fun b => by
      simp [CFEllNum, enc_relBool, encRel, bitE]
  have hden : natVal (CFEllDen (A := enc.Univ i)) = i.ell.den :=
    natVal_enc _ (den_lt_of_ratSize_le ratSize_ell_le) _ fun b => by
      simp [CFEllDen, enc_relBool, encRel, bitE]
  have hsgn : CFEllSgn (enc.Univ i) ↔ i.ell < 0 := by
    simp [CFEllSgn, enc_relBool, encRel]
  rw [ellVal, ratVal, hnum, hden]
  refine Eq.trans ?_ (ratVal_formula _)
  by_cases h : i.ell < 0
  · simp [h, hsgn]
  · simp [h, hsgn]

/-! The lists of the elements of each sort, along which the encoded structure is read. -/

/-- The coordinates of an encoding, in order. -/
def encCoords (i : Instance) : List (enc.Univ i) := (List.finRange (dimBound i)).map (coordE i)
/-- The points of `S⁺` of an encoding, in order. -/
def encPos (i : Instance) : List (enc.Univ i) :=
  (List.finRange i.Spos.length).map fun j => ptE i (.inl j)
/-- The points of `S⁻` of an encoding, in order. -/
def encNeg (i : Instance) : List (enc.Univ i) :=
  (List.finRange i.Sneg.length).map fun j => ptE i (.inr (.inl j))

theorem encCoords_nodup (i : Instance) : (encCoords i).Nodup :=
  (List.nodup_finRange _).map fun _ _ h => Sum.inl_injective (Sum.inr_injective h)

theorem encPos_nodup (i : Instance) : (encPos i).Nodup :=
  (List.nodup_finRange _).map fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem encNeg_nodup (i : Instance) : (encNeg i).Nodup :=
  (List.nodup_finRange _).map fun _ _ h =>
    Sum.inl_injective (Sum.inr_injective (Sum.inl_injective h))

theorem mem_encCoords (a : enc.Univ i) : a ∈ encCoords i ↔ CFCoord a := by
  rw [encCoords, List.mem_map]
  constructor
  · rintro ⟨c, -, rfl⟩
    rfl
  · intro h
    rcases a with p | c | b
    · exact Bool.noConfusion h
    · exact ⟨c, List.mem_finRange _, rfl⟩
    · exact Bool.noConfusion h

theorem mem_encPos (a : enc.Univ i) : a ∈ encPos i ↔ CFPos a := by
  rw [encPos, List.mem_map]
  constructor
  · rintro ⟨c, -, rfl⟩
    rfl
  · intro h
    rcases a with (j | j | u) | c | b
    · exact ⟨j, List.mem_finRange _, rfl⟩
    all_goals exact Bool.noConfusion h

theorem mem_encNeg (a : enc.Univ i) : a ∈ encNeg i ↔ CFNeg a := by
  rw [encNeg, List.mem_map]
  constructor
  · rintro ⟨c, -, rfl⟩
    rfl
  · intro h
    rcases a with (j | j | u) | c | b
    · exact Bool.noConfusion h
    · exact ⟨j, List.mem_finRange _, rfl⟩
    all_goals exact Bool.noConfusion h

theorem query_enc_iff (a : enc.Univ i) : CFQuery a ↔ a = xE i := by
  constructor
  · intro h
    rcases a with (j | j | u) | c | b
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · rfl
    all_goals exact Bool.noConfusion h
  · rintro rfl
    rfl

theorem vecList_enc (p : PtIdx i) (hp : (ptVec i p).length = dimBound i) :
    vecList (encCoords i) (ptE i p) = ptVec i p := by
  rw [vecList, encCoords, List.map_map]
  apply List.ext_getElem
  · simp [hp]
  · intro m h1 h2
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
    rw [entryVal_enc p _ (by simpa using h2), entryAt]
    simp [List.getElem?_eq_getElem h2]

theorem readInstance_enc (hU : ∀ p, (ptVec i p).length = dimBound i) :
    readInstance (encCoords i) (encPos i) (encNeg i) (xE i) = i := by
  have h1 : (encPos i).map (vecList (encCoords i)) = i.Spos := by
    rw [encPos, List.map_map]
    conv_rhs => rw [← List.ofFn_get i.Spos, List.ofFn_eq_map]
    exact List.map_congr_left fun j _ => vecList_enc (.inl j) (hU _)
  have h2 : (encNeg i).map (vecList (encCoords i)) = i.Sneg := by
    rw [encNeg, List.map_map]
    conv_rhs => rw [← List.ofFn_get i.Sneg, List.ofFn_eq_map]
    exact List.map_congr_left fun j _ => vecList_enc (.inr (.inl j)) (hU _)
  have h3 : vecList (encCoords i) (xE i) = i.x := vecList_enc (.inr (.inr ())) (hU _)
  simp only [readInstance, h1, h2, h3, ellVal_enc]

/-- The encoded structure is well formed exactly when all vectors have the same length, which
is positive. -/
theorem coreWF_enc_iff (i : Instance) :
    CoreWF (enc.Univ i) ↔ (∀ p, (ptVec i p).length = dimBound i) ∧ 0 < dimBound i := by
  constructor
  · rintro ⟨-, ⟨c, hc⟩, htot⟩
    have hD : 0 < dimBound i := by
      rcases c with p | c | b
      · exact Bool.noConfusion hc
      · exact lt_of_le_of_lt (Nat.zero_le _) c.2
      · exact Bool.noConfusion hc
    refine ⟨fun p => le_antisymm (length_ptVec_le_dimBound i p) ?_, hD⟩
    have hpt : CFPos (ptE i p) ∨ CFNeg (ptE i p) ∨ CFQuery (ptE i p) := by
      rcases p with j | j | u
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h := htot (ptE i p) (coordE i ⟨dimBound i - 1, by omega⟩) ⟨hpt, rfl⟩
    have h' : dimBound i - 1 < (ptVec i p).length := by
      simpa [CFEntry, enc_relBool, encRel, ptE, coordE] using h
    omega
  · rintro ⟨hU, hD⟩
    refine ⟨⟨xE i, rfl, fun y hy => (query_enc_iff y).mp hy⟩, ⟨coordE i ⟨0, hD⟩, rfl⟩, ?_⟩
    rintro a c ⟨ha, hc⟩
    rcases c with p' | c | b
    · exact Bool.noConfusion hc
    · rcases a with p | c' | b'
      · show encRel i .entry ![Sum.inl p, Sum.inr (Sum.inl c)] = true
        simp [encRel, hU p]
      · rcases ha with h | h | h <;> exact Bool.noConfusion h
      · rcases ha with h | h | h <;> exact Bool.noConfusion h
    · exact Bool.noConfusion hc

/-- A yes-instance has vectors all of the same positive length. -/
theorem uniform_of_isYes (q : Param) (h : IsYes q i) :
    (∀ p, (ptVec i p).length = dimBound i) ∧ 0 < dimBound i := by
  obtain ⟨⟨hdim, hSp, hSn, -⟩, -⟩ := h
  have hD : dimBound i = i.x.length := by
    refine le_antisymm (foldr_max_le ?_) (le_foldr_max (List.mem_map_of_mem List.mem_cons_self))
    intro m hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_rfl
    · rcases List.mem_append.mp hv with hv | hv
      · exact (hSp v hv).le
      · exact (hSn v hv).le
  refine ⟨fun p => ?_, hD ▸ hdim⟩
  rw [hD]
  rcases p with j | j | u
  · exact hSp _ (List.get_mem _ _)
  · exact hSn _ (List.get_mem _ _)
  · rfl

/-- **Faithfulness** of the encoding. -/
theorem faithful_enc (q : Param) (i : Instance) :
    IsYes q i ↔ (CoreWF (enc.Univ i) ∧ ShapeWF (enc.Univ i)) ∧ CFHolds q.val (enc.Univ i) := by
  by_cases hU : (∀ p, (ptVec i p).length = dimBound i) ∧ 0 < dimBound i
  · have hb := isYes_readInstance_iff q (encCoords i) (encPos i) (encNeg i) (xE i)
      (encCoords_nodup i) mem_encCoords
      (fun h => by
        have := List.length_eq_zero_iff.mpr h
        simp [encCoords] at this
        omega)
      (encPos_nodup i) mem_encPos (encNeg_nodup i) mem_encNeg query_enc_iff
    rw [readInstance_enc hU.1] at hb
    rw [hb]
    exact ⟨fun h => ⟨⟨(coreWF_enc_iff i).mpr hU, shapeWF_enc i⟩, h⟩, fun h => h.2⟩
  · refine iff_of_false (fun h => hU (uniform_of_isYes q h)) ?_
    rintro ⟨⟨hc, -⟩, -⟩
    exact hU ((coreWF_enc_iff i).mp hc)

end EncSem

theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun i => by
  rw [DecisionProblem.min_holds, wellFormed_iff]
  exact faithful_enc q i

/-! ### The decoding -/

section Decoder

open Problem

variable (S : FinPresentation Spec.cfLang)

/-- The elements of a presentation in a unary relation, in increasing order. -/
def decList (R : Spec.cfLang.Relations 1) : List (Fin S.card) :=
  (List.finRange S.card).filter fun a => S.relBool R ![a]

/-- The rank of a bit position of a presentation, as a computation. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun r => S.relBool cfBitpos ![r] = true ∧ S.relBool cfLe ![r, p] = true ∧
    r ≠ p).card

/-- The number written in binary by a set of bit positions of a presentation, as a
computation. -/
def numB (b : Fin S.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => S.relBool cfBitpos ![p] = true ∧ b p = true),
    2 ^ rankB S p

/-- The rational number of a sign and a numerator and denominator in binary, as a
computation. -/
def ratB (neg : Bool) (num den : Fin S.card → Bool) : ℚ :=
  (if neg then -1 else 1) * (numB S num : ℚ) / (numB S den : ℚ)

/-- The entry of a point at a coordinate of a presentation, as a computation. -/
def entryB (p c : Fin S.card) : ℚ :=
  ratB S (S.relBool cfSgn ![p, c]) (fun b => S.relBool cfNumBit ![p, c, b])
    (fun b => S.relBool cfDenBit ![p, c, b])

/-- The bound `ℓ` of a presentation, as a computation. -/
def ellB : ℚ :=
  ratB S (S.relBool cfEllSgn ![]) (fun b => S.relBool cfEllNum ![b])
    (fun b => S.relBool cfEllDen ![b])

/-- The vector of a point of a presentation, along its coordinates in increasing order. -/
def vecB (p : Fin S.card) : List ℚ := (decList S cfCoord).map (entryB S p)

/-- The core of well-formedness, as a computation. -/
def coreB : Bool :=
  decide ((∃ x : Fin S.card, S.relBool cfQuery ![x] = true ∧
      ∀ y : Fin S.card, S.relBool cfQuery ![y] = true → y = x) ∧
    (∃ c : Fin S.card, S.relBool cfCoord ![c] = true) ∧
    ∀ p c : Fin S.card, (S.relBool cfPos ![p] = true ∨ S.relBool cfNeg ![p] = true ∨
      S.relBool cfQuery ![p] = true) ∧ S.relBool cfCoord ![c] = true →
        S.relBool cfEntry ![p, c] = true)

/-- The decoder: on a presentation satisfying the core of well-formedness, the instance whose
`S⁺` (resp. `S⁻`) lists the vectors of the points of `S⁺` (resp. `S⁻`), whose `x̄` is the
vector of the point `x̄`, all vectors along the coordinates in increasing order, and whose
`ℓ` is the bound; `none` otherwise. -/
def decode : Option Instance :=
  if coreB S then
    match (decList S cfQuery).head? with
    | some x0 => some ⟨(decList S cfPos).map (vecB S), (decList S cfNeg).map (vecB S),
        vecB S x0, ellB S⟩
    | none => none
  else none

variable {S}

theorem mem_decList (R : Spec.cfLang.Relations 1) (a : Fin S.card) :
    a ∈ decList S R ↔ S.relBool R ![a] = true := by
  simp [decList]

theorem decList_nodup (R : Spec.cfLang.Relations 1) : (decList S R).Nodup :=
  (List.nodup_finRange _).filter _

theorem coreB_iff : coreB S = true ↔ CoreWF (Fin S.card) := by
  rw [coreB, decide_eq_true_iff]
  exact Iff.rfl

theorem rankB_eq (p : Fin S.card) : rankB S p = bitRank (CFLe (A := Fin S.card)) CFBitpos p := by
  rw [rankB, bitRank, ← Set.ncard_coe_finset]
  congr 1
  ext r
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact Iff.rfl

theorem numB_eq (b : Fin S.card → Bool) : numB S b = natVal (fun p => b p = true) := by
  rw [numB, natVal, binNum]
  have hset : {p : Fin S.card | CFBitpos p ∧ b p = true} =
      ↑(Finset.univ.filter fun p => S.relBool cfBitpos ![p] = true ∧ b p = true) := by
    ext p
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [hset, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun p _ => by rw [rankB_eq]

theorem ratB_eq (neg : Bool) (num den : Fin S.card → Bool) :
    ratB S neg num den = ratVal (neg = true) (fun p => num p = true) (fun p => den p = true) := by
  rw [ratB, ratVal, numB_eq, numB_eq]
  cases neg <;> simp

theorem entryB_eq (p c : Fin S.card) : entryB S p c = entryVal p c := by
  rw [entryB, ratB_eq]
  rfl

theorem ellB_eq : ellB S = ellVal (Fin S.card) := by
  rw [ellB, ratB_eq]
  rfl

theorem vecB_eq : vecB S = vecList (decList S cfCoord) := by
  funext p
  rw [vecB, vecList]
  exact List.map_congr_left fun c _ => entryB_eq p c

theorem decode_sound (q : Param) (I : Instance) (hI : I ∈ decode S) :
    IsYes q I ↔ problem q (Fin S.card) := by
  unfold decode at hI
  split at hI
  · next hcore =>
    split at hI
    · next x0 hx0 =>
      rw [Option.mem_def, Option.some.injEq] at hI
      subst hI
      obtain ⟨⟨x, hx, hxu⟩, ⟨c, hc⟩, -⟩ := (coreB_iff (S := S)).mp hcore
      have hx0m : x0 ∈ decList S cfQuery := by
        obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hx0
        rw [hys]
        exact List.mem_cons_self
      have hx0x : x0 = x := hxu x0 ((mem_decList _ _).mp hx0m)
      have hquery : ∀ a : Fin S.card, CFQuery a ↔ a = x0 := fun a => by
        rw [hx0x]
        exact ⟨hxu a, fun h => h ▸ hx⟩
      have hb := isYes_readInstance_iff q (decList S cfCoord) (decList S cfPos) (decList S cfNeg)
        x0 (decList_nodup _) (mem_decList _) (List.ne_nil_of_mem ((mem_decList _ c).mpr hc))
        (decList_nodup _) (mem_decList _) (decList_nodup _) (mem_decList _) hquery
      rw [readInstance, ← vecB_eq, ← ellB_eq] at hb
      exact hb
    · exact absurd hI (by simp)
  · exact absurd hI (by simp)

theorem decode_total (q : Param) (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  have hcore := ((wellFormed_iff (Fin S.card) q).mp hW).1
  obtain ⟨⟨x, hx, -⟩, -⟩ := id hcore
  have hne : decList S cfQuery ≠ [] := List.ne_nil_of_mem ((mem_decList _ x).mpr hx)
  unfold decode
  simp only [(coreB_iff (S := S)).mpr hcore, ↓reduceIte]
  split
  · rfl
  · next h =>
    exact absurd (List.head?_eq_none_iff.mp h) hne

end Decoder

/-- The decoding of well-formed structures into concrete instances. -/
def decoding (q : Problem.Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := fun _ => decode_sound q
  total := fun _ _ hW => decode_total q hW

end Spec

/-- **Theorem 6.1**: for every odd `k ≥ 1`, `k`-Counterfactual Explanation(ℝ, D₁) restricted to
`|S⁺| = |S⁻| = (k + 1)/2` is NP-complete, on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Complete (Spec.wellFormed q ⊓ Spec.problem q)
