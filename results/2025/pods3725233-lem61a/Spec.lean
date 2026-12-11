import Problem
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinRel
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax

/-!
# Non-membership in `Δ(DC)`, on finite structures

Lemma 6.1 (first sentence) of Im, Moseley, Ngo, Pruhs, *Efficient Algorithms for Cardinality
Estimation and Conjunctive Query Evaluation With Simple Degree Constraints*: given a list `DC`
of degree constraints and a vector `δ̂`, deciding whether `δ̂ ∉ Δ(DC)` is NP-complete.

This file states it with the `DescriptiveComplexity` library:

* `Spec.L`, the vocabulary of encoded instances. Variables are elements of the structure, and
  the set `[n]` is a marked set of variables. Each index of the lists `DC` and `δ̂` is a *slot*
  element, which carries the sets `X` and `Y` of its constraint. The entries of `δ̂` are written
  over one common denominator: each slot carries the numerator of its entry in binary, and the
  denominator is written once, in binary, on the same bit positions. A linear order of the whole
  universe gives the bit positions their place values.
* `Spec.problem`, the problem on structures: some proper subset `V` of the marked variables has
  a sum of numerators, over the constraints with `X ⊆ V` and `Y ⊈ V`, below the denominator.
* `Spec.wfSentence` and `Spec.wellFormed`, the first-order sentence cutting out the structures
  that encode well-formed instances: sorts, typing of the relations, a linear order, every slot
  carrying both a constraint and an entry, `X ⊆ Y ⊆ [n]`, and a nonzero denominator.
* `Spec.encoding`, the encoding of `Problem.Instance`, with `Spec.encoding_size` and
  `Spec.faithful`.
* `Spec.decoding`, the computable decoding of structures into `Problem.Instance`.
* `MainStatement`, the claim of the paper.

The design of the encoding is described in `Spec.NOTES.md`.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ### The vocabulary -/

/-- The vocabulary of encoded instances of the membership problem for `Δ(DC)`. Every element
is a slot (an index of the lists `DC` and `δ̂`), a variable, or a bit position. -/
fo_language L with dc where
  /-- `slot s`: `s` is an index of the lists `DC` and `δ̂`. -/
  slot : 1
  /-- `hasC s`: the list `DC` has an entry at index `s`. -/
  hasC : 1
  /-- `hasD s`: the list `δ̂` has an entry at index `s`. -/
  hasD : 1
  /-- `var v`: `v` is a variable. -/
  var : 1
  /-- `inN v`: the variable `v` belongs to the set `[n]` of variables of the instance. -/
  inN : 1
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `le a b`: a linear order of the universe; on the bit positions it fixes the place
  values. -/
  le : 2
  /-- `inX s v`: the variable `v` belongs to the set `X` of the constraint at index `s`. -/
  inX : 2
  /-- `inY s v`: the variable `v` belongs to the set `Y` of the constraint at index `s`. -/
  inY : 2
  /-- `num s p`: the numerator of the entry of `δ̂` at index `s`, over the common
  denominator, has bit 1 at position `p`. -/
  num : 2
  /-- `den p`: the common denominator of the entries of `δ̂` has bit 1 at position `p`. -/
  den : 1

fo_predicates Spec.L dc

/-! ### The problem on structures -/

section Semantics

variable {A : Type} [Spec.L.Structure A]

/-- The number written in binary by a set `b` of bit positions: the sum of `2 ^ rank p` over
the positions `p` in `b`, the rank of a position being the number of positions below it. -/
noncomputable def value (b : A → Prop) : ℕ := binNum DCLe DCPos b

/-- The numerator of the entry of `δ̂` at slot `s`, over the common denominator. -/
noncomputable def numValue (s : A) : ℕ := value (DCNum s)

/-- The common denominator of the entries of `δ̂`. -/
noncomputable def denValue (A : Type) [Spec.L.Structure A] : ℕ := value (DCDen (A := A))

/-- The constraint at slot `s` is cut by the set `W` of variables: `X ⊆ W` and `Y ⊈ W`. -/
def Cut (W : A → Prop) (s : A) : Prop :=
  (∀ v, DCInX s v → W v) ∧ ∃ v, DCInY s v ∧ ¬ W v

/-- The left-hand side of the constraint of `Δ(DC)` for the set `W` of variables, scaled by the
common denominator: the sum of the numerators over the slots whose constraint is cut by `W`. -/
noncomputable def cutSum (A : Type) [Spec.L.Structure A] (W : A → Prop) : ℕ :=
  ∑ᶠ s ∈ {s : A | DCSlot s ∧ Cut W s}, numValue s

/-- Yes-instances on structures: some proper subset `W` of the variables of `[n]` violates the
constraint of `Δ(DC)`, i.e. the sum of the entries of `δ̂` over the constraints it cuts is
below `1`, that is, `δ̂ ∉ Δ(DC)`. -/
def NotInDelta (A : Type) [Spec.L.Structure A] : Prop :=
  ∃ W : A → Prop, (∀ v, W v → DCInN v) ∧ (∃ v, DCInN v ∧ ¬ W v) ∧ cutSum A W < denValue A

end Semantics

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]

private theorem notInDelta_of_iso (e : A ≃[Spec.L] B) (h : NotInDelta A) : NotInDelta B := by
  have hle : ∀ a a' : A, DCLe a a' ↔ DCLe (e a) (e a') := fun a a' => relMap_equiv₂ e dcLe a a'
  have hpos : ∀ a : A, DCPos a ↔ DCPos (e a) := fun a => relMap_equiv₁ e dcPos a
  have hval : ∀ (b : A → Prop) (b' : B → Prop), (∀ a, b a ↔ b' (e a)) → value b = value b' :=
    fun b b' hb => binNum_equiv e.toEquiv hle hpos hb
  have hslot : ∀ a : A, DCSlot a ↔ DCSlot (e a) := fun a => relMap_equiv₁ e dcSlot a
  have hinN : ∀ a : A, DCInN a ↔ DCInN (e a) := fun a => relMap_equiv₁ e dcInN a
  have hX : ∀ a a' : A, DCInX a a' ↔ DCInX (e a) (e a') := fun a a' => relMap_equiv₂ e dcInX a a'
  have hY : ∀ a a' : A, DCInY a a' ↔ DCInY (e a) (e a') := fun a a' => relMap_equiv₂ e dcInY a a'
  have hnum : ∀ s : A, numValue s = numValue (e s) := fun s =>
    hval _ _ fun a => relMap_equiv₂ e dcNum s a
  have hden : denValue A = denValue B := hval _ _ fun a => relMap_equiv₁ e dcDen a
  have hsurj : ∀ b : B, e (e.symm b) = b := fun b => e.apply_symm_apply b
  obtain ⟨W, hW, ⟨v, hv, hnv⟩, hsum⟩ := h
  let W' : B → Prop := fun b => W (e.symm b)
  have hcut : ∀ s : A, Cut W s ↔ Cut W' (e s) := fun s => by
    unfold Cut
    constructor
    · rintro ⟨h1, u, hu, hnu⟩
      refine ⟨fun b hb => ?_, e u, (hY s u).mp hu, by simpa [W'] using hnu⟩
      rw [← hsurj b] at hb
      simpa [W'] using h1 _ ((hX _ _).mpr hb)
    · rintro ⟨h1, u, hu, hnu⟩
      refine ⟨fun a ha => by simpa [W'] using h1 (e a) ((hX _ _).mp ha), e.symm u, ?_, hnu⟩
      rw [← hsurj u] at hu
      exact (hY _ _).mpr hu
  refine ⟨W', fun b hb => ?_, ⟨e v, (hinN v).mp hv, by simpa [W'] using hnv⟩, ?_⟩
  · rw [← hsurj b]
    exact (hinN _).mp (hW _ hb)
  · rw [← hden]
    convert hsum using 1
    unfold cutSum
    refine (finsum_mem_eq_of_bijOn e.toEquiv ⟨fun a ha => ?_, e.toEquiv.injective.injOn,
      fun b hb => ⟨e.symm b, ?_, hsurj b⟩⟩ fun a _ => hnum a).symm
    · exact ⟨(hslot a).mp ha.1, (hcut a).mp ha.2⟩
    · obtain ⟨h1, h2⟩ := hb
      rw [← hsurj b] at h1 h2
      exact ⟨(hslot _).mpr h1, (hcut _).mpr h2⟩

/-- Being a yes-instance is invariant under isomorphism. -/
theorem notInDelta_iso (e : A ≃[Spec.L] B) : NotInDelta A ↔ NotInDelta B :=
  ⟨notInDelta_of_iso e, notInDelta_of_iso e.symm⟩

end Iso

/-- The problem on finite structures: `δ̂ ∉ Δ(DC)` for the instance the structure describes. -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => NotInDelta A
  iso_invariant := fun e => notInDelta_iso e

/-! ### Well-formed structures -/

/-- The well-formedness condition, as a Lean proposition (`realize_wfSentence` relates it to
`wfSentence`):
* every element is exactly one of a slot, a variable, or a bit position;
* `le` is a linear order of the universe (reflexive, transitive, antisymmetric, total);
* `hasC` and `hasD` hold of slots, `inN` of variables, `inX` and `inY` relate a slot to a
  variable, `num` relates a slot to a bit position, and `den` holds of bit positions;
* every slot carries both a constraint and an entry of `δ̂` (`|δ̂| = |DC|`);
* `X ⊆ Y` and `Y ⊆ [n]` for every constraint;
* the common denominator is nonzero. -/
def WF (A : Type) [Spec.L.Structure A] : Prop :=
  (∀ x : A, DCSlot x ∨ DCVar x ∨ DCPos x) ∧
  (∀ x : A, ¬ (DCSlot x ∧ DCVar x)) ∧
  (∀ x : A, ¬ (DCSlot x ∧ DCPos x)) ∧
  (∀ x : A, ¬ (DCVar x ∧ DCPos x)) ∧
  (∀ x : A, DCLe x x) ∧
  (∀ x y z : A, DCLe x y → DCLe y z → DCLe x z) ∧
  (∀ x y : A, DCLe x y → DCLe y x → x = y) ∧
  (∀ x y : A, DCLe x y ∨ DCLe y x) ∧
  (∀ x : A, DCHasC x → DCSlot x) ∧
  (∀ x : A, DCHasD x → DCSlot x) ∧
  (∀ x : A, DCInN x → DCVar x) ∧
  (∀ x y : A, DCInX x y → DCSlot x ∧ DCVar y) ∧
  (∀ x y : A, DCInY x y → DCSlot x ∧ DCVar y) ∧
  (∀ x y : A, DCNum x y → DCSlot x ∧ DCPos y) ∧
  (∀ x : A, DCDen x → DCPos x) ∧
  (∀ x : A, DCSlot x → DCHasC x ∧ DCHasD x) ∧
  (∀ x y : A, DCInX x y → DCInY x y) ∧
  (∀ x y : A, DCInY x y → DCInN y) ∧
  (∃ x : A, DCDen x)

/-- The first-order sentence cutting out the structures that encode a well-formed instance:
the conjunction of the clauses of `WF`, in the same order. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  (fo% ∀ x, dcSlot(x) ∨ dcVar(x) ∨ dcPos(x)) ⊓
  (fo% ∀ x, ¬ (dcSlot(x) ∧ dcVar(x))) ⊓
  (fo% ∀ x, ¬ (dcSlot(x) ∧ dcPos(x))) ⊓
  (fo% ∀ x, ¬ (dcVar(x) ∧ dcPos(x))) ⊓
  (fo% ∀ x, dcLe(x, x)) ⊓
  (fo% ∀ x y z, dcLe(x, y) → dcLe(y, z) → dcLe(x, z)) ⊓
  (fo% ∀ x y, dcLe(x, y) → dcLe(y, x) → x ≐ y) ⊓
  (fo% ∀ x y, dcLe(x, y) ∨ dcLe(y, x)) ⊓
  (fo% ∀ x, dcHasC(x) → dcSlot(x)) ⊓
  (fo% ∀ x, dcHasD(x) → dcSlot(x)) ⊓
  (fo% ∀ x, dcInN(x) → dcVar(x)) ⊓
  (fo% ∀ x y, dcInX(x, y) → dcSlot(x) ∧ dcVar(y)) ⊓
  (fo% ∀ x y, dcInY(x, y) → dcSlot(x) ∧ dcVar(y)) ⊓
  (fo% ∀ x y, dcNum(x, y) → dcSlot(x) ∧ dcPos(y)) ⊓
  (fo% ∀ x, dcDen(x) → dcPos(x)) ⊓
  (fo% ∀ x, dcSlot(x) → dcHasC(x) ∧ dcHasD(x)) ⊓
  (fo% ∀ x y, dcInX(x, y) → dcInY(x, y)) ⊓
  (fo% ∀ x y, dcInY(x, y) → dcInN(y)) ⊓
  (fo% ∃ x, dcDen(x))

/-- The meaning of `wfSentence`. -/
theorem realize_wfSentence {A : Type} [Spec.L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not,
    Formula.realize_sup, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, and_assoc]
  exact Iff.rfl

/-- Well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-! ### Reading a structure as a concrete instance -/

section Bridge

variable {A : Type} [Spec.L.Structure A]

/-- A well-formed instance `J` and a structure `A` describe the same question when: the slots
of `A` are indexed injectively by the positions of `J.dc` (`f`); the variables of `[n]` in `A`
are sent injectively into `range J.n` by `g`, reaching every variable of every `Y_j`; the
sets `X_j` and `Y_j` are read through `g`; the entries of `δ̂` are the numerators over the
denominator; and either `g` reaches all of `range J.n`, or both sides have a variable of `[n]`
outside every `Y_j`. -/
theorem notInDelta_iff_isYes (J : Problem.Instance) (hJ : Problem.WellFormed J)
    (f : Fin J.dc.length → A) (hf : Function.Injective f)
    (hslot : ∀ a, DCSlot a ↔ ∃ j, f j = a)
    (g : A → ℕ) (hg : ∀ v w, DCInN v → DCInN w → g v = g w → v = w)
    (hgN : ∀ v, DCInN v → g v < J.n)
    (hX : ∀ j v, DCInX (f j) v ↔ DCInN v ∧ g v ∈ (J.dc[j]).X)
    (hY : ∀ j v, DCInY (f j) v ↔ DCInN v ∧ g v ∈ (J.dc[j]).Y)
    (hYs : ∀ (j : Fin J.dc.length), ∀ y ∈ (J.dc[j]).Y, ∃ v, DCInN v ∧ g v = y)
    (hR : (∀ x < J.n, ∃ v, DCInN v ∧ g v = x) ∨
      ((∃ v, DCInN v ∧ ∀ j : Fin J.dc.length, g v ∉ (J.dc[j]).Y) ∧
        ∃ x < J.n, ∀ j : Fin J.dc.length, x ∉ (J.dc[j]).Y))
    (hD : 0 < denValue A)
    (hw : ∀ j, Problem.deltaHat J j = (numValue (f j) : ℝ) / (denValue A : ℝ)) :
    Problem.IsYes J ↔ NotInDelta A := by
  classical
  obtain ⟨hJc, hJl, hJd⟩ := hJ
  have hXY : ∀ j : Fin J.dc.length, (J.dc[j]).X ⊆ (J.dc[j]).Y ∧
      (J.dc[j]).Y ⊆ Finset.range J.n := fun j => hJc _ (List.getElem_mem _)
  -- the sum of `δ̂` over a filter of the indices, as a quotient of naturals
  have hsumR : ∀ F : Finset (Fin J.dc.length),
      (∑ i ∈ F, Problem.deltaHat J i) = ((∑ i ∈ F, numValue (f i) : ℕ) : ℝ) / denValue A :=
    fun F => by
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => hw i
  have hlt : ∀ F : Finset (Fin J.dc.length),
      (∑ i ∈ F, Problem.deltaHat J i) < 1 ↔ (∑ i ∈ F, numValue (f i)) < denValue A :=
    fun F => by
      have hD' : (0 : ℝ) < denValue A := by exact_mod_cast hD
      rw [hsumR, div_lt_one hD']
      exact_mod_cast Iff.rfl
  -- the yes-instances of `J`, in terms of naturals
  have hyes : Problem.IsYes J ↔ ∃ V : Finset ℕ, V ⊂ Finset.range J.n ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin J.dc.length =>
        (J.dc[i]).X ⊆ V ∧ ¬ (J.dc[i]).Y ⊆ V), numValue (f i)) < denValue A := by
    have hnn : ∀ i, 0 ≤ Problem.deltaHat J i := fun i => by
      unfold Problem.deltaHat
      positivity
    unfold Problem.IsYes Problem.Delta
    simp only [Set.mem_ofPred_eq, hnn, implies_true, true_and, not_forall, not_le,
      exists_prop, hlt]
    exact ⟨fun h => h.2, fun h => ⟨⟨hJc, hJl, hJd⟩, h⟩⟩
  rw [hyes]
  -- the cuts of `A` and of `J` correspond
  have hcut : ∀ (W : A → Prop) (V : Finset ℕ), (∀ v, DCInN v → (W v ↔ g v ∈ V)) →
      ∀ j, Cut W (f j) ↔ ((J.dc[j]).X ⊆ V ∧ ¬ (J.dc[j]).Y ⊆ V) := by
    intro W V hWV j
    unfold Cut
    refine and_congr ⟨fun h x hx => ?_, fun h v hv => ?_⟩ ⟨?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := hYs j x ((hXY j).1 hx)
      exact (hWV v hv).mp (h v ((hX j v).mpr ⟨hv, hx⟩))
    · obtain ⟨hvN, hvX⟩ := (hX j v).mp hv
      exact (hWV v hvN).mpr (h hvX)
    · rintro ⟨v, hv, hnv⟩ hsub
      obtain ⟨hvN, hvY⟩ := (hY j v).mp hv
      exact hnv ((hWV v hvN).mpr (hsub hvY))
    · intro hns
      obtain ⟨y, hy, hyV⟩ := Finset.not_subset.mp hns
      obtain ⟨v, hv, rfl⟩ := hYs j y hy
      exact ⟨v, (hY j v).mpr ⟨hv, hy⟩, fun hW => hyV ((hWV v hv).mp hW)⟩
  -- the sum of the structure, over the indices of `J`
  have hcs : ∀ W : A → Prop, cutSum A W =
      ∑ i ∈ Finset.univ.filter (fun i => Cut W (f i)), numValue (f i) := by
    intro W
    have hset : {s : A | DCSlot s ∧ Cut W s} =
        f '' ↑(Finset.univ.filter (fun i => Cut W (f i))) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, hc⟩
        obtain ⟨j, rfl⟩ := (hslot a).mp ha
        exact ⟨j, hc, rfl⟩
      · rintro ⟨j, hc, rfl⟩
        exact ⟨(hslot _).mpr ⟨j, rfl⟩, hc⟩
    rw [cutSum, hset, finsum_mem_image hf.injOn, finsum_mem_coe_finset]
  have hsumEq : ∀ (W : A → Prop) (V : Finset ℕ), (∀ v, DCInN v → (W v ↔ g v ∈ V)) →
      cutSum A W = ∑ i ∈ Finset.univ.filter (fun i : Fin J.dc.length =>
        (J.dc[i]).X ⊆ V ∧ ¬ (J.dc[i]).Y ⊆ V), numValue (f i) := by
    intro W V hWV
    rw [hcs]
    exact Finset.sum_congr (Finset.filter_congr fun j _ => hcut W V hWV j) fun _ _ => rfl
  rcases hR with hfull | ⟨⟨v₀, hv₀, hv₀Y⟩, x₀, hx₀, hx₀Y⟩
  · constructor
    · rintro ⟨V, hV, hsum⟩
      refine ⟨fun v => DCInN v ∧ g v ∈ V, fun v h => h.1, ?_, ?_⟩
      · obtain ⟨x, hx, hxV⟩ := Finset.exists_of_ssubset hV
        obtain ⟨v, hv, rfl⟩ := hfull x (Finset.mem_range.mp hx)
        exact ⟨v, hv, fun h => hxV h.2⟩
      · rwa [hsumEq _ V (fun v hv => ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩)]
    · rintro ⟨W, hW, ⟨v₁, hv₁, hnv₁⟩, hsum⟩
      let V := (Finset.range J.n).filter (fun x => ∃ v, W v ∧ g v = x)
      have hWV : ∀ v, DCInN v → (W v ↔ g v ∈ V) := fun v hv => by
        simp only [V, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro h
          exact ⟨hgN v hv, v, h, rfl⟩
        · rintro ⟨-, u, hu, hgu⟩
          rwa [← hg u v (hW u hu) hv hgu]
      refine ⟨V, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩,
        by rwa [← hsumEq W V hWV]⟩
      have : g v₁ ∈ V := h ▸ Finset.mem_range.mpr (hgN v₁ hv₁)
      exact hnv₁ ((hWV v₁ hv₁).mpr this)
  · refine iff_of_true ⟨(Finset.range J.n).erase x₀,
      Finset.erase_ssubset (Finset.mem_range.mpr hx₀), ?_⟩
      ⟨fun v => DCInN v ∧ v ≠ v₀, fun v h => h.1, ⟨v₀, hv₀, fun h => h.2 rfl⟩, ?_⟩
    · rw [Finset.filter_false_of_mem, Finset.sum_empty]
      · exact hD
      · rintro i - ⟨-, h⟩
        refine h fun y hy => Finset.mem_erase.mpr ⟨fun hyx => hx₀Y i (hyx ▸ hy), (hXY i).2 hy⟩
    · rw [hcs, Finset.filter_false_of_mem, Finset.sum_empty]
      · exact hD
      · rintro i - ⟨-, v, hv, hnv⟩
        obtain ⟨hvN, hvY⟩ := (hY i v).mp hv
        have hvv : v = v₀ := by
          by_contra hne
          exact hnv ⟨hvN, hne⟩
        exact hv₀Y i (hvv ▸ hvY)

end Bridge

/-! ### The encoding -/

/-- The variables occurring in the sets `X` and `Y` of the constraints of an instance. -/
def mentioned (I : Problem.Instance) : Finset ℕ :=
  I.dc.foldr (fun c acc => c.X ∪ c.Y ∪ acc) ∅

/-- The number `n` of variables, capped at `Problem.size I + 1`. -/
def varCap (I : Problem.Instance) : ℕ := min I.n (Problem.size I + 1)

/-- The variables carried by elements of the encoding: the first `varCap I` variables
`0, …, varCap I - 1`, and the variables occurring in the constraints. -/
def varSet (I : Problem.Instance) : Finset ℕ := Finset.range (varCap I) ∪ mentioned I

/-- The number of slots: one per index of the longer of the two lists `DC` and `δ̂`. -/
def numSlots (I : Problem.Instance) : ℕ := max I.dc.length I.delta.length

/-- The number of bit positions. -/
def numPos (I : Problem.Instance) : ℕ := 2 * Problem.size I + 1

/-- The common denominator of the entries of `δ̂`: the product of their denominators. -/
def commonDen (I : Problem.Instance) : ℕ := (I.delta.map Prod.snd).prod

/-- The numerator of the entry `q = (num, den)` of `δ̂` over the common denominator:
`num · (commonDen I / den)`. -/
def scaledNum (I : Problem.Instance) (q : ℕ × ℕ) : ℕ := q.1 * (commonDen I / q.2)

/-- The universe of an encoded instance: the slots, the variables of `varSet I`, and
`numPos I` bit positions. -/
abbrev EncUniv (I : Problem.Instance) : Type :=
  Fin (numSlots I) ⊕ ({x // x ∈ varSet I} ⊕ Fin (numPos I))

/-- The place of an element in the linear order `le` of an encoded instance: first the slots by
index, then the bit positions by index, then the variables by value. -/
def key (I : Problem.Instance) : EncUniv I → ℕ
  | .inl s => s
  | .inr (.inr p) => numSlots I + p
  | .inr (.inl v) => numSlots I + numPos I + v.1

/-- The relations of an encoded instance. The slot of index `s` carries the constraint
`I.dc[s]` and the entry `I.delta[s]`, when they exist. The variable `x` is in `[n]` when
`x < I.n`. Numbers have bit 1 at position `p` when `Nat.testBit` says so. -/
def encRel (I : Problem.Instance) :
    ∀ {n}, Spec.L.Relations n → (Fin n → EncUniv I) → Bool
  | _, .slot => fun x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .hasC => fun x => match x 0 with
    | .inl s => decide (s.1 < I.dc.length)
    | _ => false
  | _, .hasD => fun x => match x 0 with
    | .inl s => decide (s.1 < I.delta.length)
    | _ => false
  | _, .var => fun x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .inN => fun x => match x 0 with
    | .inr (.inl v) => decide (v.1 < I.n)
    | _ => false
  | _, .pos => fun x => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .le => fun x => decide (key I (x 0) ≤ key I (x 1))
  | _, .inX => fun x => match x 0, x 1 with
    | .inl s, .inr (.inl v) => decide (∃ h : s.1 < I.dc.length, v.1 ∈ (I.dc[s.1]'h).X)
    | _, _ => false
  | _, .inY => fun x => match x 0, x 1 with
    | .inl s, .inr (.inl v) => decide (∃ h : s.1 < I.dc.length, v.1 ∈ (I.dc[s.1]'h).Y)
    | _, _ => false
  | _, .num => fun x => match x 0, x 1 with
    | .inl s, .inr (.inr p) =>
      decide (∃ h : s.1 < I.delta.length, (scaledNum I (I.delta[s.1]'h)).testBit p = true)
    | _, _ => false
  | _, .den => fun x => match x 0 with
    | .inr (.inr p) => (commonDen I).testBit p
    | _ => false

section Bounds

private theorem length_le_sum {α : Type} (l : List α) (g : α → ℕ) :
    l.length ≤ (l.map fun a => g a + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem card_le_finsetSize (X : Finset ℕ) : X.card ≤ Problem.finsetSize X := by
  rw [Finset.card_eq_sum_ones, Problem.finsetSize]
  exact Finset.sum_le_sum fun x _ => by omega

private theorem mentioned_foldr_card (l : List Problem.DegreeConstraint) :
    (l.foldr (fun (c : Problem.DegreeConstraint) acc => c.X ∪ c.Y ∪ acc) ∅).card ≤
      (l.map fun c => Problem.finsetSize c.X + Problem.finsetSize c.Y + 1).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have h1 := Finset.card_union_le (c.X ∪ c.Y)
      (l.foldr (fun (c : Problem.DegreeConstraint) acc => c.X ∪ c.Y ∪ acc) ∅)
    have h2 := Finset.card_union_le c.X c.Y
    have h3 := card_le_finsetSize c.X
    have h4 := card_le_finsetSize c.Y
    omega

private theorem mem_mentioned_foldr (l : List Problem.DegreeConstraint) (x : ℕ) :
    x ∈ l.foldr (fun (c : Problem.DegreeConstraint) acc => c.X ∪ c.Y ∪ acc) ∅ ↔
      ∃ c ∈ l, x ∈ c.X ∨ x ∈ c.Y := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem mem_mentioned {I : Problem.Instance} {x : ℕ} :
    x ∈ mentioned I ↔ ∃ c ∈ I.dc, x ∈ c.X ∨ x ∈ c.Y :=
  mem_mentioned_foldr I.dc x

theorem numSlots_le (I : Problem.Instance) : numSlots I ≤ Problem.size I := by
  have h1 := length_le_sum I.dc fun c => Problem.finsetSize c.X + Problem.finsetSize c.Y
  have h2 := length_le_sum I.delta fun p => Problem.bitLength p.1 + Problem.bitLength p.2
  unfold numSlots Problem.size
  omega

theorem card_mentioned_le (I : Problem.Instance) : (mentioned I).card ≤ Problem.size I := by
  have := mentioned_foldr_card I.dc
  unfold mentioned Problem.size
  omega

theorem card_varSet_le (I : Problem.Instance) : (varSet I).card ≤ 2 * Problem.size I + 1 := by
  have h1 := Finset.card_union_le (Finset.range (varCap I)) (mentioned I)
  have h2 := card_mentioned_le I
  have h3 : varCap I ≤ Problem.size I + 1 := min_le_right _ _
  rw [Finset.card_range] at h1
  unfold varSet
  omega

/-- A number whose bit length is at most `m` is below `2 ^ m`. -/
theorem lt_two_pow_of_bitLength_le {x m : ℕ} (h : Problem.bitLength x ≤ m) : x < 2 ^ m :=
  lt_of_lt_of_le (Nat.lt_size_self x)
    (Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_right _ _) h))

theorem delta_le_size {I : Problem.Instance} {q : ℕ × ℕ} (hq : q ∈ I.delta) :
    Problem.bitLength q.1 + Problem.bitLength q.2 + 1 ≤ Problem.size I := by
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun q : ℕ × ℕ => Problem.bitLength q.1 + Problem.bitLength q.2 + 1) hq)
  unfold Problem.size
  omega

private theorem prod_snd_lt (l : List (ℕ × ℕ)) :
    (l.map Prod.snd).prod < 2 ^ ((l.map fun q => Problem.bitLength q.2).sum + 1) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hq : q.2 < 2 ^ Problem.bitLength q.2 := lt_two_pow_of_bitLength_le le_rfl
    calc q.2 * (l.map Prod.snd).prod
        < 2 ^ Problem.bitLength q.2 * 2 ^ ((l.map fun q => Problem.bitLength q.2).sum + 1) :=
          mul_lt_mul'' hq ih (Nat.zero_le _) (Nat.zero_le _)
      _ = _ := by rw [← pow_add, add_assoc]

private theorem sum_den_le (l : List (ℕ × ℕ)) :
    (l.map fun q => Problem.bitLength q.2).sum ≤
      (l.map fun p => Problem.bitLength p.1 + Problem.bitLength p.2 + 1).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons]; omega

theorem commonDen_lt (I : Problem.Instance) : commonDen I < 2 ^ (Problem.size I + 1) := by
  refine lt_of_lt_of_le (prod_snd_lt I.delta) (Nat.pow_le_pow_right (by norm_num) ?_)
  have := sum_den_le I.delta
  unfold Problem.size
  omega

theorem commonDen_lt' (I : Problem.Instance) : commonDen I < 2 ^ numPos I :=
  lt_of_lt_of_le (commonDen_lt I) (Nat.pow_le_pow_right (by norm_num) (by unfold numPos; omega))

theorem scaledNum_lt {I : Problem.Instance} {q : ℕ × ℕ} (hq : q ∈ I.delta) :
    scaledNum I q < 2 ^ numPos I := by
  have h1 : q.1 < 2 ^ Problem.size I :=
    lt_two_pow_of_bitLength_le (by have := delta_le_size hq; omega)
  calc scaledNum I q ≤ q.1 * commonDen I := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    _ < 2 ^ Problem.size I * 2 ^ (Problem.size I + 1) :=
        mul_lt_mul'' h1 (commonDen_lt I) (Nat.zero_le _) (Nat.zero_le _)
    _ = 2 ^ numPos I := by rw [← pow_add]; unfold numPos; ring_nf

end Bounds

/-- The encoding of an instance: one element per slot (index of `DC` or `δ̂`), one per variable
of `varSet I`, and `numPos I` bit positions; the numerators of `δ̂` over the common
denominator, and the common denominator, are written in binary on the positions. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := EncUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I => encRel I
  card_le := Encoding.linear_bound (c := 5) fun I => by
    have h1 := numSlots_le I
    have h2 := card_varSet_le I
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_coe]
    unfold numPos
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    unfold numPos
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

namespace Enc

variable {I : Problem.Instance}

/-- The slot of index `s`. -/
def slotPt (I : Problem.Instance) (s : Fin (numSlots I)) : encoding.Univ I := Sum.inl s

/-- The element carrying the variable `v`. -/
def varPt (I : Problem.Instance) (v : {x // x ∈ varSet I}) : encoding.Univ I :=
  Sum.inr (Sum.inl v)

/-- The bit position of index `p`. -/
def posPt (I : Problem.Instance) (p : Fin (numPos I)) : encoding.Univ I := Sum.inr (Sum.inr p)

@[simp] theorem slotPt_inj {s s' : Fin (numSlots I)} : slotPt I s = slotPt I s' ↔ s = s' :=
  ⟨fun h => Sum.inl_injective h, fun h => h ▸ rfl⟩

@[simp] theorem varPt_inj {v v' : {x // x ∈ varSet I}} : varPt I v = varPt I v' ↔ v = v' :=
  ⟨fun h => Sum.inl_injective (Sum.inr_injective h), fun h => h ▸ rfl⟩

@[simp] theorem posPt_inj {p p' : Fin (numPos I)} : posPt I p = posPt I p' ↔ p = p' :=
  ⟨fun h => Sum.inr_injective (Sum.inr_injective h), fun h => h ▸ rfl⟩

@[simp] theorem slotPt_ne_varPt (s v) : slotPt I s ≠ varPt I v := Sum.inl_ne_inr
@[simp] theorem slotPt_ne_posPt (s p) : slotPt I s ≠ posPt I p := Sum.inl_ne_inr
@[simp] theorem varPt_ne_slotPt (v s) : varPt I v ≠ slotPt I s := Sum.inr_ne_inl
@[simp] theorem posPt_ne_slotPt (p s) : posPt I p ≠ slotPt I s := Sum.inr_ne_inl
@[simp] theorem varPt_ne_posPt (v p) : varPt I v ≠ posPt I p :=
  fun h => Sum.inl_ne_inr (Sum.inr_injective h)
@[simp] theorem posPt_ne_varPt (p v) : posPt I p ≠ varPt I v :=
  fun h => Sum.inr_ne_inl (Sum.inr_injective h)

/-! The relations of an encoded instance, on the three kinds of element. -/

set_option linter.unusedSimpArgs false

theorem slot_iff (x : encoding.Univ I) : DCSlot x ↔ ∃ s, x = slotPt I s := by
  rcases x with s | v | p <;> simp only [DCSlot, Encoding.relMap_iff] <;>
    simp [encoding, encRel, slotPt, varPt, posPt]

theorem var_iff (x : encoding.Univ I) : DCVar x ↔ ∃ v, x = varPt I v := by
  rcases x with s | v | p <;> simp only [DCVar, Encoding.relMap_iff] <;>
    simp [encoding, encRel, slotPt, varPt, posPt]

theorem pos_iff (x : encoding.Univ I) : DCPos x ↔ ∃ p, x = posPt I p := by
  rcases x with s | v | p <;> simp only [DCPos, Encoding.relMap_iff] <;>
    simp [encoding, encRel, slotPt, varPt, posPt]

theorem hasC_iff (x : encoding.Univ I) :
    DCHasC x ↔ ∃ s, x = slotPt I s ∧ s.1 < I.dc.length := by
  rcases x with s | v | p <;> simp only [DCHasC, Encoding.relMap_iff] <;>
    simp [encoding, encRel, slotPt, varPt, posPt]

theorem hasD_iff (x : encoding.Univ I) :
    DCHasD x ↔ ∃ s, x = slotPt I s ∧ s.1 < I.delta.length := by
  rcases x with s | v | p <;> simp only [DCHasD, Encoding.relMap_iff] <;>
    simp [encoding, encRel, slotPt, varPt, posPt]

theorem inN_iff (x : encoding.Univ I) : DCInN x ↔ ∃ v, x = varPt I v ∧ v.1 < I.n := by
  rcases x with s | v | p <;> simp only [DCInN, Encoding.relMap_iff] <;>
    simp [encoding, encRel, slotPt, varPt, posPt]

theorem le_iff (x y : encoding.Univ I) : DCLe x y ↔ key I x ≤ key I y := by
  simp only [DCLe, Encoding.relMap_iff]
  exact decide_eq_true_iff

theorem inX_iff (x y : encoding.Univ I) :
    DCInX x y ↔ ∃ s v, x = slotPt I s ∧ y = varPt I v ∧
      ∃ h : s.1 < I.dc.length, v.1 ∈ (I.dc[s.1]'h).X := by
  rcases x with s | v | p <;> rcases y with s' | v' | p' <;>
    simp only [DCInX, Encoding.relMap_iff] <;> simp [encoding, encRel, slotPt, varPt, posPt]

theorem inY_iff (x y : encoding.Univ I) :
    DCInY x y ↔ ∃ s v, x = slotPt I s ∧ y = varPt I v ∧
      ∃ h : s.1 < I.dc.length, v.1 ∈ (I.dc[s.1]'h).Y := by
  rcases x with s | v | p <;> rcases y with s' | v' | p' <;>
    simp only [DCInY, Encoding.relMap_iff] <;> simp [encoding, encRel, slotPt, varPt, posPt]

theorem num_iff (x y : encoding.Univ I) :
    DCNum x y ↔ ∃ s p, x = slotPt I s ∧ y = posPt I p ∧
      ∃ h : s.1 < I.delta.length, (scaledNum I (I.delta[s.1]'h)).testBit p = true := by
  rcases x with s | v | p <;> rcases y with s' | v' | p' <;>
    simp only [DCNum, Encoding.relMap_iff] <;> simp [encoding, encRel, slotPt, varPt, posPt]

theorem den_iff (x : encoding.Univ I) :
    DCDen x ↔ ∃ p, x = posPt I p ∧ (commonDen I).testBit p = true := by
  rcases x with s | v | p <;> simp only [DCDen, Encoding.relMap_iff] <;>
    simp [encoding, encRel, slotPt, varPt, posPt]

theorem key_injective : Function.Injective (key I) := by
  intro x y h
  rcases x with s | v | p <;> rcases y with s' | v' | p' <;> simp only [key] at h
  · exact congrArg _ (Fin.ext h)
  · have := s.2; omega
  · have := s.2; omega
  · have := s'.2; omega
  · exact congrArg _ (congrArg _ (Subtype.ext (by omega)))
  · have := p'.2; omega
  · have := s'.2; omega
  · have := p.2; omega
  · exact congrArg _ (congrArg _ (Fin.ext (by omega)))

/-- The bit positions of an encoded instance, enumerated in increasing order by `posPt`. -/
theorem binEnum : BinEnum (DCLe (A := encoding.Univ I)) DCPos (posPt I) where
  injective := fun _ _ h => posPt_inj.mp h
  posn_iff q := pos_iff q
  le_iff p p' := by
    rw [le_iff]
    simp only [posPt, key, Fin.le_def]
    omega

/-- A set of bit positions carrying the binary digits of a number below `2 ^ numPos I` decodes
to that number. -/
theorem value_eq (w : ℕ) (hw : w < 2 ^ numPos I) (b : encoding.Univ I → Prop)
    (hb : ∀ p, b (posPt I p) ↔ w.testBit p = true) : value b = w :=
  binEnum.binNum_eq_of_testBit w hw b hb

theorem denValue_eq : denValue (encoding.Univ I) = commonDen I :=
  value_eq _ (commonDen_lt' I) _ fun p => by rw [den_iff]; simp

theorem numValue_eq (s : Fin (numSlots I)) (h : s.1 < I.delta.length) :
    numValue (slotPt I s) = scaledNum I (I.delta[s.1]'h) :=
  value_eq _ (scaledNum_lt (List.getElem_mem h)) _ fun p => by rw [num_iff]; simp [h]

theorem commonDen_ne_zero_iff : commonDen I ≠ 0 ↔ ∀ q ∈ I.delta, q.2 ≠ 0 := by
  unfold commonDen
  rw [Ne, List.prod_eq_zero_iff, List.mem_map]
  constructor
  · intro h q hq hq0
    exact h ⟨q, hq, hq0⟩
  · rintro h ⟨q, hq, hq0⟩
    exact h q hq hq0

/-- An encoded structure is well-formed exactly when the instance is. -/
theorem wf_iff (I : Problem.Instance) : WF (encoding.Univ I) ↔ Problem.WellFormed I := by
  have hmemV : ∀ {c : Problem.DegreeConstraint} {x : ℕ}, c ∈ I.dc → (x ∈ c.X ∨ x ∈ c.Y) →
      x ∈ varSet I := fun hc hx =>
    Finset.mem_union_right _ (mem_mentioned.mpr ⟨_, hc, hx⟩)
  constructor
  · intro h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCD, hXY, hYN, hden⟩ := h
    refine ⟨fun c hc => ?_, ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hs : i < numSlots I := by unfold numSlots; omega
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have := hXY (slotPt I ⟨i, hs⟩) (varPt I ⟨x, hmemV hc (Or.inl hx)⟩)
          ((inX_iff _ _).mpr ⟨_, _, rfl, rfl, hi, hx⟩)
        rw [inY_iff] at this
        obtain ⟨s, v, h1, h2, _, h3⟩ := this
        rw [slotPt_inj] at h1
        rw [varPt_inj] at h2
        subst h1 h2
        exact h3
      · have := hYN (slotPt I ⟨i, hs⟩) (varPt I ⟨y, hmemV hc (Or.inr hy)⟩)
          ((inY_iff _ _).mpr ⟨_, _, rfl, rfl, hi, hy⟩)
        rw [inN_iff] at this
        obtain ⟨v, h1, h2⟩ := this
        rw [varPt_inj] at h1
        subst h1
        exact Finset.mem_range.mpr h2
    · by_contra hne
      have hm : min I.dc.length I.delta.length < numSlots I := by unfold numSlots; omega
      obtain ⟨hC, hD⟩ := hCD (slotPt I ⟨_, hm⟩) ((slot_iff _).mpr ⟨_, rfl⟩)
      obtain ⟨s, hs, hsC⟩ := (hasC_iff _).mp hC
      obtain ⟨s', hs', hsD⟩ := (hasD_iff _).mp hD
      rw [slotPt_inj] at hs hs'
      subst hs hs'
      simp only at hsC hsD
      omega
    · obtain ⟨x, hx⟩ := hden
      obtain ⟨p, -, hp⟩ := (den_iff x).mp hx
      refine commonDen_ne_zero_iff.mp fun h0 => ?_
      rw [h0, Nat.zero_testBit] at hp
      exact Bool.false_ne_true hp
  · rintro ⟨hc, hlen, hd⟩
    have hlin : ∀ x y : encoding.Univ I, DCLe x y ↔ key I x ≤ key I y := le_iff
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
      fun x => (hlin x x).mpr le_rfl,
      fun x y z h1 h2 => (hlin x z).mpr (le_trans ((hlin x y).mp h1) ((hlin y z).mp h2)),
      fun x y h1 h2 => key_injective (le_antisymm ((hlin x y).mp h1) ((hlin y x).mp h2)),
      fun x y => (le_total (key I x) (key I y)).imp (hlin x y).mpr (hlin y x).mpr,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x y hxy => ?_, fun x y hxy => ?_,
      fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_, fun x y hxy => ?_, fun x y hxy => ?_,
      ?_⟩
    · rcases x with s | v | p
      · exact Or.inl ((slot_iff _).mpr ⟨s, rfl⟩)
      · exact Or.inr (Or.inl ((var_iff _).mpr ⟨v, rfl⟩))
      · exact Or.inr (Or.inr ((pos_iff _).mpr ⟨p, rfl⟩))
    · rw [slot_iff, var_iff]
      rintro ⟨⟨s, rfl⟩, ⟨v, hv⟩⟩
      exact slotPt_ne_varPt s v hv
    · rw [slot_iff, pos_iff]
      rintro ⟨⟨s, rfl⟩, ⟨v, hv⟩⟩
      exact slotPt_ne_posPt s v hv
    · rw [var_iff, pos_iff]
      rintro ⟨⟨s, rfl⟩, ⟨v, hv⟩⟩
      exact varPt_ne_posPt s v hv
    · obtain ⟨s, rfl, -⟩ := (hasC_iff x).mp hx
      exact (slot_iff _).mpr ⟨s, rfl⟩
    · obtain ⟨s, rfl, -⟩ := (hasD_iff x).mp hx
      exact (slot_iff _).mpr ⟨s, rfl⟩
    · obtain ⟨v, rfl, -⟩ := (inN_iff x).mp hx
      exact (var_iff _).mpr ⟨v, rfl⟩
    · obtain ⟨s, v, rfl, rfl, -⟩ := (inX_iff x y).mp hxy
      exact ⟨(slot_iff _).mpr ⟨s, rfl⟩, (var_iff _).mpr ⟨v, rfl⟩⟩
    · obtain ⟨s, v, rfl, rfl, -⟩ := (inY_iff x y).mp hxy
      exact ⟨(slot_iff _).mpr ⟨s, rfl⟩, (var_iff _).mpr ⟨v, rfl⟩⟩
    · obtain ⟨s, p, rfl, rfl, -⟩ := (num_iff x y).mp hxy
      exact ⟨(slot_iff _).mpr ⟨s, rfl⟩, (pos_iff _).mpr ⟨p, rfl⟩⟩
    · obtain ⟨p, rfl, -⟩ := (den_iff x).mp hx
      exact (pos_iff _).mpr ⟨p, rfl⟩
    · obtain ⟨s, rfl⟩ := (slot_iff x).mp hx
      have := s.2
      unfold numSlots at this
      exact ⟨(hasC_iff _).mpr ⟨s, rfl, by omega⟩, (hasD_iff _).mpr ⟨s, rfl, by omega⟩⟩
    · obtain ⟨s, v, rfl, rfl, hs, hv⟩ := (inX_iff x y).mp hxy
      exact (inY_iff _ _).mpr ⟨s, v, rfl, rfl, hs, (hc _ (List.getElem_mem hs)).1 hv⟩
    · obtain ⟨s, v, rfl, rfl, hs, hv⟩ := (inY_iff x y).mp hxy
      exact (inN_iff _).mpr ⟨v, rfl,
        Finset.mem_range.mp ((hc _ (List.getElem_mem hs)).2 hv)⟩
    · have h0 : commonDen I ≠ 0 := commonDen_ne_zero_iff.mpr hd
      by_contra hno
      simp only [not_exists] at hno
      have : denValue (encoding.Univ I) = 0 := by
        rw [denValue, value, binNum_congr (b' := fun _ => False) fun p =>
          ⟨fun h => hno p h, False.elim⟩, binNum_bot]
      rw [denValue_eq] at this
      exact h0 this

/-- The value of an element carrying a variable, and `0` on the other elements. -/
def valOf : encoding.Univ I → ℕ
  | .inr (.inl v) => v.1
  | _ => 0

/-- The encoded structure of an instance is a well-formed yes-instance exactly when the
instance is a yes-instance. -/
theorem isYes_iff (I : Problem.Instance) :
    Problem.IsYes I ↔ (wellFormed ⊓ problem) (encoding.Univ I) := by
  rw [DecisionProblem.min_holds]
  by_cases hI : Problem.WellFormed I
  swap
  · exact iff_of_false (fun h => hI h.1) fun h => hI ((wf_iff I).mp (realize_wfSentence.mp h.1))
  have hwf : wellFormed (encoding.Univ I) := realize_wfSentence.mpr ((wf_iff I).mpr hI)
  rw [and_iff_right hwf]
  change _ ↔ NotInDelta _
  obtain ⟨hc, hlen, hd⟩ := hI
  have hns : numSlots I = I.dc.length := by unfold numSlots; omega
  have hlt : ∀ j : Fin I.dc.length, (j : ℕ) < numSlots I := fun j => by have := j.2; omega
  have hmemV : ∀ {c : Problem.DegreeConstraint} {x : ℕ}, c ∈ I.dc → (x ∈ c.X ∨ x ∈ c.Y) →
      x ∈ varSet I := fun hc hx =>
    Finset.mem_union_right _ (mem_mentioned.mpr ⟨_, hc, hx⟩)
  refine notInDelta_iff_isYes I ⟨hc, hlen, hd⟩ (fun j => slotPt I ⟨j, hlt j⟩) ?_ ?_ valOf
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j j' h
    exact Fin.ext (Fin.mk.inj_iff.mp (slotPt_inj.mp h))
  · intro a
    rw [slot_iff]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨⟨s, hns ▸ s.2⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, rfl⟩
  · intro v w hv hw h
    obtain ⟨x, rfl, -⟩ := (inN_iff v).mp hv
    obtain ⟨y, rfl, -⟩ := (inN_iff w).mp hw
    exact varPt_inj.mpr (Subtype.ext h)
  · intro v hv
    obtain ⟨x, rfl, hx⟩ := (inN_iff v).mp hv
    exact hx
  · intro j v
    constructor
    · intro h
      obtain ⟨s, x, hs, rfl, hsl, hx⟩ := (inX_iff _ _).mp h
      rw [slotPt_inj] at hs
      subst hs
      refine ⟨(inN_iff _).mpr ⟨x, rfl, ?_⟩, hx⟩
      exact Finset.mem_range.mp ((hc _ (List.getElem_mem hsl)).2
        ((hc _ (List.getElem_mem hsl)).1 hx))
    · rintro ⟨hv, hx⟩
      obtain ⟨x, rfl, -⟩ := (inN_iff v).mp hv
      exact (inX_iff _ _).mpr ⟨_, x, rfl, rfl, j.2, hx⟩
  · intro j v
    constructor
    · intro h
      obtain ⟨s, x, hs, rfl, hsl, hx⟩ := (inY_iff _ _).mp h
      rw [slotPt_inj] at hs
      subst hs
      exact ⟨(inN_iff _).mpr ⟨x, rfl, Finset.mem_range.mp ((hc _ (List.getElem_mem hsl)).2 hx)⟩,
        hx⟩
    · rintro ⟨hv, hx⟩
      obtain ⟨x, rfl, -⟩ := (inN_iff v).mp hv
      exact (inY_iff _ _).mpr ⟨_, x, rfl, rfl, j.2, hx⟩
  · intro j y hy
    have hyV := hmemV (List.getElem_mem j.2) (Or.inr hy)
    exact ⟨varPt I ⟨y, hyV⟩, (inN_iff _).mpr ⟨_, rfl,
      Finset.mem_range.mp ((hc _ (List.getElem_mem j.2)).2 hy)⟩, rfl⟩
  · by_cases hn : I.n ≤ Problem.size I + 1
    · left
      intro x hx
      have hxV : x ∈ varSet I := Finset.mem_union_left _ (Finset.mem_range.mpr (by
        unfold varCap; omega))
      exact ⟨varPt I ⟨x, hxV⟩, (inN_iff _).mpr ⟨_, rfl, hx⟩, rfl⟩
    · right
      obtain ⟨x, hx, hxm⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := mentioned I) (t := Finset.range (Problem.size I + 1))
        (by rw [Finset.card_range]; have := card_mentioned_le I; omega)
      rw [Finset.mem_range] at hx
      have hxV : x ∈ varSet I := Finset.mem_union_left _ (Finset.mem_range.mpr (by
        unfold varCap; omega))
      have hxY : ∀ j : Fin I.dc.length, x ∉ (I.dc[j]).Y := fun j hy =>
        hxm (mem_mentioned.mpr ⟨_, List.getElem_mem j.2, Or.inr hy⟩)
      exact ⟨⟨varPt I ⟨x, hxV⟩, (inN_iff _).mpr ⟨_, rfl, show x < I.n by omega⟩, hxY⟩, x, by omega,
        hxY⟩
  · rw [denValue_eq]
    exact Nat.pos_of_ne_zero (commonDen_ne_zero_iff.mpr hd)
  · intro j
    have hj : (j : ℕ) < I.delta.length := by have := j.2; omega
    unfold Problem.deltaHat
    simp only
    rw [List.getD_eq_getElem _ _ hj, numValue_eq _ hj, denValue_eq]
    have hq : I.delta[(j : ℕ)] ∈ I.delta := List.getElem_mem hj
    have hq2 : I.delta[(j : ℕ)].2 ≠ 0 := hd _ hq
    have hdvd : I.delta[(j : ℕ)].2 ∣ commonDen I := List.dvd_prod (List.mem_map_of_mem hq)
    have hD0 : (commonDen I : ℝ) ≠ 0 := by exact_mod_cast commonDen_ne_zero_iff.mpr hd
    have hq2' : (I.delta[(j : ℕ)].2 : ℝ) ≠ 0 := by exact_mod_cast hq2
    unfold scaledNum
    rw [Nat.cast_mul, Nat.cast_div hdvd hq2']
    field_simp

end Enc

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) :=
  fun I => Enc.isYes_iff I

/-! ### The decoding -/

namespace Dec

section Decoder

variable (S : FinPresentation Spec.L)

/-! The relations of a presentation are tables of booleans, hence decidable. -/

instance : DecidablePred (DCSlot (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool dcSlot ![a] = true))

instance : DecidablePred (DCHasC (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool dcHasC ![a] = true))

instance : DecidablePred (DCHasD (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool dcHasD ![a] = true))

instance : DecidablePred (DCVar (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool dcVar ![a] = true))

instance : DecidablePred (DCInN (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool dcInN ![a] = true))

instance : DecidablePred (DCPos (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool dcPos ![a] = true))

instance : DecidableRel (DCLe (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool dcLe ![a, b] = true))

instance : DecidableRel (DCInX (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool dcInX ![a, b] = true))

instance : DecidableRel (DCInY (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool dcInY ![a, b] = true))

instance : DecidableRel (DCNum (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool dcNum ![a, b] = true))

instance : DecidablePred (DCDen (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool dcDen ![a] = true))

/-- The rank of a bit position: the number of positions strictly below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => DCPos q ∧ DCLe q p ∧ q ≠ p).card

/-- The number written in binary by a set `b` of bit positions, as a computation. -/
def numB (b : Fin S.card → Prop) [DecidablePred b] : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => DCPos p ∧ b p), 2 ^ rankB S p

/-- The slots of a presentation, in increasing order. -/
def slots : List (Fin S.card) := (List.finRange S.card).filter fun a => decide (DCSlot a)

/-- The variables of `[n]` of a presentation, in increasing order. -/
def inNs : List (Fin S.card) := (List.finRange S.card).filter fun a => decide (DCInN a)

/-- The number `n` of variables: the number of elements marked `inN`. -/
def nB : ℕ := (inNs S).length

/-- The number given to an element as a variable: its index in `inNs S` if it is marked `inN`,
so that these get `0, …, nB S - 1`, and `nB S` plus its index in the universe otherwise. -/
def gB (v : Fin S.card) : ℕ := if DCInN v then (inNs S).idxOf v else nB S + v.1

/-- The numbers of the elements satisfying `b`. -/
def setB (b : Fin S.card → Prop) [DecidablePred b] : Finset ℕ :=
  (Finset.univ.filter b).image (gB S)

/-- The constraint at slot `s`. -/
def constraintAt (s : Fin S.card) : Problem.DegreeConstraint :=
  ⟨setB S (DCInX s), setB S (DCInY s)⟩

/-- The entry of `δ̂` at slot `s`: its numerator over the common denominator, and the common
denominator. -/
def entryAt (s : Fin S.card) : ℕ × ℕ := (numB S (DCNum s), numB S DCDen)

/-- The conditions under which the decoded instance is well-formed: `X ⊆ Y ⊆ [n]` for every
constraint, and a nonzero common denominator. -/
def checkB : Bool :=
  decide ((∀ s v : Fin S.card, DCInX s v → DCInY s v) ∧
    (∀ s v : Fin S.card, DCInY s v → DCInN v) ∧ 0 < numB S DCDen)

end Decoder

/-- The decoder. When `X ⊆ Y ⊆ [n]` holds for every constraint and the common denominator is
nonzero, it lists the slots in increasing order and reads off them the constraints, with
variables numbered by `gB`, and the entries of `δ̂`; otherwise it returns `none`. -/
def decode (S : FinPresentation Spec.L) : Option Problem.Instance :=
  if checkB S then
    some ⟨nB S, (slots S).map (constraintAt S), (slots S).map (entryAt S)⟩
  else none

section Sound

variable (S : FinPresentation Spec.L)

theorem numB_eq (b : Fin S.card → Prop) [DecidablePred b] : numB S b = value b := by
  rw [value, binNum, show {p | DCPos p ∧ b p} = ↑(Finset.univ.filter fun p => DCPos p ∧ b p) by
    ext p; simp, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bitRank, show {q | DCPos q ∧ DCLe q p ∧ q ≠ p}
    = ↑(Finset.univ.filter fun q => DCPos q ∧ DCLe q p ∧ q ≠ p) by ext q; simp,
    Set.ncard_coe_finset]
  rfl

theorem mem_slots {a : Fin S.card} : a ∈ slots S ↔ DCSlot a := by
  simp [slots, List.mem_filter]

theorem slots_nodup : (slots S).Nodup := (List.nodup_finRange _).filter _

theorem mem_inNs {a : Fin S.card} : a ∈ inNs S ↔ DCInN a := by
  simp [inNs, List.mem_filter]

theorem inNs_nodup : (inNs S).Nodup := (List.nodup_finRange _).filter _

theorem gB_lt {v : Fin S.card} (hv : DCInN v) : gB S v < nB S := by
  rw [gB, ite_eq_left hv, nB]
  exact List.idxOf_lt_length_of_mem ((mem_inNs S).mpr hv)

theorem gB_injective : Function.Injective (gB S) := by
  intro v w h
  by_cases hv : DCInN v <;> by_cases hw : DCInN w
  · rw [gB, ite_eq_left hv, gB, ite_eq_left hw] at h
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem_inNs S).mpr hv)),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem_inNs S).mpr hw))]
    simp only [h]
  · have h1 := gB_lt S hv
    rw [h, gB, ite_eq_right hw] at h1
    omega
  · have h1 := gB_lt S hw
    rw [← h, gB, ite_eq_right hv] at h1
    omega
  · rw [gB, ite_eq_right hv, gB, ite_eq_right hw] at h
    exact Fin.ext (by omega)

theorem gB_surj {x : ℕ} (hx : x < nB S) : ∃ v, DCInN v ∧ gB S v = x := by
  refine ⟨(inNs S)[x]'hx, (mem_inNs S).mp (List.getElem_mem hx), ?_⟩
  rw [gB, ite_eq_left ((mem_inNs S).mp (List.getElem_mem hx))]
  exact (inNs_nodup S).idxOf_getElem x hx

theorem mem_setB (b : Fin S.card → Prop) [DecidablePred b] (v : Fin S.card) :
    gB S v ∈ setB S b ↔ b v := by
  simp only [setB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [← gB_injective S h]
  · intro h
    exact ⟨v, h, rfl⟩

/-- A decoded instance is a yes-instance exactly when the presented structure is. -/
theorem decode_sound (I : Problem.Instance) (hI : I ∈ decode S) :
    Problem.IsYes I ↔ problem (Fin S.card) := by
  change _ ↔ NotInDelta (Fin S.card)
  unfold decode at hI
  split at hI
  swap
  · exact absurd hI (by simp)
  next hchk =>
  rw [Option.mem_def, Option.some.injEq] at hI
  subst hI
  obtain ⟨hXY, hYN, hD⟩ := of_decide_eq_true hchk
  have hDv : 0 < denValue (Fin S.card) := by rw [denValue, ← numB_eq]; exact hD
  have hlen : ∀ j : Fin ((slots S).map (constraintAt S)).length, (j : ℕ) < (slots S).length :=
    fun j => by simpa using j.2
  have hdc : ∀ j : Fin ((slots S).map (constraintAt S)).length,
      ((slots S).map (constraintAt S))[j] = constraintAt S ((slots S)[j.1]'(hlen j)) :=
    fun j => by simp
  refine notInDelta_iff_isYes _ ⟨?_, by simp, ?_⟩ (fun j => (slots S)[j.1]'(hlen j)) ?_ ?_
    (gB S) (fun v w _ _ h => gB_injective S h) (fun v hv => gB_lt S hv) ?_ ?_ ?_
    (Or.inl fun x hx => gB_surj S hx) hDv ?_
  · intro c hc
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_setB S _ v).mpr (hXY s v (Finset.mem_filter.mp hv).2)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (gB_lt S (hYN s v (Finset.mem_filter.mp hv).2))
  · intro p hp
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
    exact Nat.pos_iff_ne_zero.mp hD
  · intro j j' h
    exact Fin.ext ((slots_nodup S).getElem_inj_iff.mp h)
  · intro a
    rw [← mem_slots, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa using hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, _, rfl⟩
  · intro j v
    rw [hdc j, constraintAt, mem_setB]
    exact ⟨fun h => ⟨hYN _ v (hXY _ v h), h⟩, fun h => h.2⟩
  · intro j v
    rw [hdc j, constraintAt, mem_setB]
    exact ⟨fun h => ⟨hYN _ v h, h⟩, fun h => h.2⟩
  · intro j y hy
    rw [hdc j] at hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨v, hYN _ v (Finset.mem_filter.mp hv).2, rfl⟩
  · intro j
    have hj : (j : ℕ) < ((slots S).map (entryAt S)).length := by simpa using hlen j
    unfold Problem.deltaHat
    simp only
    rw [List.getD_eq_getElem _ _ hj, List.getElem_map]
    simp only [entryAt, numValue, denValue, numB_eq]

/-- Well-formed nonempty presentations always decode. -/
theorem decode_isSome (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  have h := realize_wfSentence.mp hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hdenPos, -, hXY, hYN, ⟨x, hx⟩⟩ := h
  have hchk : checkB S = true := by
    refine decide_eq_true ⟨hXY, hYN, ?_⟩
    refine Finset.sum_pos (fun p _ => by positivity) ⟨x, ?_⟩
    simp [hdenPos x hx, hx]
  unfold decode
  rw [ite_eq_left hchk]
  rfl

end Sound

end Dec

/-- The computable decoding of well-formed structures into concrete instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := Dec.decode
  sound := Dec.decode_sound
  total := fun S _ hW => Dec.decode_isSome S hW

end Spec

/-- **Lemma 6.1** (first sentence): deciding `δ̂ ∉ Δ(DC)` is NP-complete. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
