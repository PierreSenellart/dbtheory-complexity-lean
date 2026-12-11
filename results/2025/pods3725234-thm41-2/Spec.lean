import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# `k`-Minimum Sufficient Reason({0,1}, D_H) on finite structures

The statement of Theorem 4.1, item (2), of Barceló, Kozachinskiy, Romero, Subercaseaux,
Verschae, *Explaining k-Nearest Neighbors: Abductive and Counterfactual Explanations*
(PODS 2025), in the vocabulary of the `DescriptiveComplexity` library.

* `Spec.L q`: the relational vocabulary (`coord`, `pos`, `neg`, `query`, `bit`, `budget`,
  `pad`); it is the same for every `q`.
* `Spec.problem q`: the problem on finite structures, `Spec.Holds`.
* `Spec.wfSentence q`, `Spec.wellFormed q`: the first-order well-formedness condition.
* `Spec.encoding q`: the encoding of `Problem.Instance`, with `Spec.encoding_size` and
  `Spec.faithful`.
* `Spec.decoding q`: the computable decoding of well-formed presented structures.
* `MainStatement`: NP-hardness of `Spec.wellFormed q ⊓ Spec.problem q` for every odd `k`.

See `Spec.NOTES.md` for the encoding and the choices made in it.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The relation symbols of the vocabulary. -/
inductive Rel : ℕ → Type
  /-- `coord a`: `a` is a component index (an element of `{1,…,n}`). -/
  | coord : Rel 1
  /-- `pos a`: `a` is a vector of `S⁺`. -/
  | pos : Rel 1
  /-- `neg a`: `a` is a vector of `S⁻`. -/
  | neg : Rel 1
  /-- `query a`: `a` is the input vector `x`. -/
  | query : Rel 1
  /-- `bit v i`: component `i` of the vector `v` is `1`. -/
  | bit : Rel 2
  /-- `budget a`: `a` belongs to the marked set whose size is the bound `ℓ`
  (capped at `n`). -/
  | budget : Rel 1
  /-- `pad a`: `a` is one of the elements standing for the binary digits of `ℓ`. -/
  | pad : Rel 1
  deriving DecidableEq

/-- The relational vocabulary of the instances (the same for every value of `k`). -/
abbrev L (_q : Problem.Param) : Language := ⟨fun _ => Empty, Rel⟩

/-- The vocabulary is relational. -/
instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

section Preds
variable (q : Problem.Param) {A : Type} [(L q).Structure A]
/-- Being a component index. -/
def IsCoord (a : A) : Prop := RelMap (L := L q) Rel.coord ![a]
/-- Being a vector of `S⁺`. -/
def IsPos (a : A) : Prop := RelMap (L := L q) Rel.pos ![a]
/-- Being a vector of `S⁻`. -/
def IsNeg (a : A) : Prop := RelMap (L := L q) Rel.neg ![a]
/-- Being the input vector `x`. -/
def IsQuery (a : A) : Prop := RelMap (L := L q) Rel.query ![a]
/-- Component `b` of the vector `a` is `1`. -/
def IsBit (a b : A) : Prop := RelMap (L := L q) Rel.bit ![a, b]
/-- Belonging to the marked set whose size is the bound `ℓ`. -/
def IsBudget (a : A) : Prop := RelMap (L := L q) Rel.budget ![a]
/-- Being a padding element (a binary digit of `ℓ`). -/
def IsPad (a : A) : Prop := RelMap (L := L q) Rel.pad ![a]
/-- Being an example, i.e. a vector of `S⁺ ∪ S⁻`. -/
def IsEx (a : A) : Prop := IsPos q a ∨ IsNeg q a
end Preds
/-! ### The semantics, over arbitrary types of components and of examples -/

/-- The Hamming distance between two Boolean vectors indexed by a type `C` of components. -/
noncomputable def gdist {C : Type} (u v : C → Bool) : ℕ := Nat.card {i // u i ≠ v i}

open Classical in
/-- The optimistic `k`-NN classifier classifies `z` positively: some set `T` of `k` examples,
a strict majority of which are positive, has every example of `T` at most as far from `z` as
every example outside `T`. The examples form the type `E`, the vector of an example is given by
`val`, and its being positive by `isPos`. -/
def GKnn (k : ℕ) {C E : Type} (val : E → C → Bool) (isPos : E → Prop) (z : C → Bool) : Prop :=
  ∃ T : Finset E, T.card = k ∧ k < 2 * (T.filter isPos).card ∧
    ∀ t ∈ T, ∀ w, w ∉ T → gdist z (val t) ≤ gdist z (val w)

/-- The question of `k`-Minimum Sufficient Reason, over a type `C` of components and a type `E`
of examples, with the input requirements `n > 0`, `|S⁺ ∪ S⁻| ≥ k` and `ℓ > 0`: some set `X` of at
most `ℓ` components is a sufficient reason for `x`. -/
def GYes (k : ℕ) {C E : Type} (val : E → C → Bool) (isPos : E → Prop) (x : C → Bool)
    (ℓ : ℕ) : Prop :=
  0 < Nat.card C ∧ k ≤ Nat.card E ∧ 0 < ℓ ∧
    ∃ X : Finset C, X.card ≤ ℓ ∧
      ∀ y : C → Bool, (∀ i ∈ X, y i = x i) → (GKnn k val isPos y ↔ GKnn k val isPos x)

section Transport

variable {k : ℕ} {C C' E E' : Type} (eC : C ≃ C') (eE : E ≃ E')
  {val : E → C → Bool} {val' : E' → C' → Bool} {isPos : E → Prop} {isPos' : E' → Prop}

/-- The distance is invariant under a renaming of the components. -/
theorem gdist_comp (z v : C' → Bool) : gdist (z ∘ eC) (v ∘ eC) = gdist z v :=
  Nat.card_congr (eC.subtypeEquiv fun _ => Iff.rfl)

include eE in
/-- The classifier is invariant under renamings of the components and of the examples. -/
theorem gKnn_congr (hval : ∀ e i, val' (eE e) (eC i) = val e i)
    (hpos : ∀ e, isPos' (eE e) ↔ isPos e) (z : C' → Bool) :
    GKnn k val' isPos' z ↔ GKnn k val isPos (z ∘ eC) := by
  classical
  have hd : ∀ e, gdist (z ∘ eC) (val e) = gdist z (val' (eE e)) := fun e => by
    rw [← gdist_comp eC z (val' (eE e))]
    congr 1
    funext i
    exact (hval e i).symm
  constructor
  · rintro ⟨T, hc, hp, hT⟩
    refine ⟨T.map eE.symm.toEmbedding, by simp [hc], ?_, ?_⟩
    · rw [Finset.filter_map, Finset.card_map]
      convert hp using 3
      refine Finset.filter_congr fun t _ => ?_
      simp [← hpos (eE.symm t)]
    · intro t ht w hw
      simp only [Finset.mem_map_equiv, Equiv.symm_symm] at ht hw
      rw [hd, hd]
      simpa using hT (eE t) ht (eE w) hw
  · rintro ⟨T, hc, hp, hT⟩
    refine ⟨T.map eE.toEmbedding, by simp [hc], ?_, ?_⟩
    · rw [Finset.filter_map, Finset.card_map]
      convert hp using 3
      refine Finset.filter_congr fun t _ => ?_
      simp [hpos t]
    · intro t ht w hw
      simp only [Finset.mem_map_equiv] at ht hw
      have := hT (eE.symm t) ht (eE.symm w) hw
      rwa [hd, hd, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

include eE in
/-- `GYes` transports along renamings of the components and of the examples. -/
theorem gYes_of_equiv {x : C → Bool} {x' : C' → Bool} {ℓ : ℕ}
    (hval : ∀ e i, val' (eE e) (eC i) = val e i)
    (hpos : ∀ e, isPos' (eE e) ↔ isPos e) (hx : ∀ i, x' (eC i) = x i) :
    GYes k val isPos x ℓ → GYes k val' isPos' x' ℓ := by
  rintro ⟨hC, hE, hℓ, X, hX, hsuf⟩
  have hx' : x' ∘ eC = x := funext hx
  refine ⟨by rwa [← Nat.card_congr eC], by rwa [← Nat.card_congr eE], hℓ,
    X.map eC.toEmbedding, by simpa using hX, fun y hy => ?_⟩
  rw [gKnn_congr eC eE hval hpos, gKnn_congr eC eE hval hpos, hx']
  refine hsuf _ fun i hi => ?_
  rw [Function.comp_apply, ← hx i]
  exact hy (eC i) (Finset.mem_map_of_mem _ hi)

include eE in
/-- `GYes` is invariant under renamings of the components and of the examples. -/
theorem gYes_congr {x : C → Bool} {x' : C' → Bool} {ℓ : ℕ}
    (hval : ∀ e i, val' (eE e) (eC i) = val e i)
    (hpos : ∀ e, isPos' (eE e) ↔ isPos e) (hx : ∀ i, x' (eC i) = x i) :
    GYes k val isPos x ℓ ↔ GYes k val' isPos' x' ℓ := by
  refine ⟨gYes_of_equiv eC eE hval hpos hx, gYes_of_equiv eC.symm eE.symm ?_ ?_ ?_⟩
  · intro e i
    simpa using (hval (eE.symm e) (eC.symm i)).symm
  · intro e
    simpa using (hpos (eE.symm e)).symm
  · intro i
    simpa using (hx (eC.symm i)).symm

end Transport

/-- Replacing `ℓ` by its minimum with the number of components does not change `GYes`. -/
theorem gYes_cap {k : ℕ} {C E : Type} [Fintype C] (val : E → C → Bool) (isPos : E → Prop)
    (x : C → Bool) (ℓ : ℕ) :
    GYes k val isPos x ℓ ↔ GYes k val isPos x (min ℓ (Nat.card C)) := by
  have hX : ∀ X : Finset C, X.card ≤ Nat.card C := fun X => by
    rw [Nat.card_eq_fintype_card]
    exact X.card_le_univ
  unfold GYes
  constructor
  · rintro ⟨hC, hE, hℓ, X, hXl, hsuf⟩
    exact ⟨hC, hE, lt_min hℓ hC, X, le_min hXl (hX X), hsuf⟩
  · rintro ⟨hC, hE, hℓ, X, hXl, hsuf⟩
    exact ⟨hC, hE, lt_of_lt_of_le hℓ (min_le_left _ _), X, le_trans hXl (min_le_left _ _), hsuf⟩

/-- `Problem.dist` is `gdist`. -/
theorem dist_eq {n : ℕ} (u v : Fin n → Bool) : Problem.dist u v = gdist u v := by
  classical
  simp [Problem.dist, gdist, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `Problem.knnPos` is `GKnn` with the examples `S⁺ ∪ S⁻`. -/
theorem knnPos_iff (k : ℕ) {n : ℕ} (Sp Sm : Finset (Fin n → Bool)) (z : Fin n → Bool) :
    Problem.knnPos k Sp Sm z ↔
      GKnn k (fun e : ↥(Sp ∪ Sm) => e.1) (fun e => e.1 ∈ Sp) z := by
  classical
  constructor
  · rintro ⟨T, hTU, hc, hp, hT⟩
    have hmap : (T.subtype (· ∈ Sp ∪ Sm)).map (Function.Embedding.subtype _) = T :=
      Finset.subtype_map_of_mem fun x hx => hTU hx
    refine ⟨T.subtype (· ∈ Sp ∪ Sm), ?_, ?_, ?_⟩
    · rw [← Finset.card_map (Function.Embedding.subtype _), hmap, hc]
    · rw [← hmap, Finset.filter_map, Finset.card_map] at hp
      convert hp using 4
      exact Iff.rfl
    · intro t ht w hw
      rw [Finset.mem_subtype] at ht hw
      rw [← dist_eq, ← dist_eq]
      exact hT t.1 ht w.1 (Finset.mem_sdiff.mpr ⟨w.2, hw⟩)
  · rintro ⟨T, hc, hp, hT⟩
    refine ⟨T.map (Function.Embedding.subtype _), ?_, by rw [Finset.card_map, hc], ?_, ?_⟩
    · intro y hy
      obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp hy
      exact e.2
    · rw [Finset.filter_map, Finset.card_map]
      convert hp using 4
      exact Iff.rfl
    · intro y hy w hw
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hwU, hwT⟩ := Finset.mem_sdiff.mp hw
      rw [dist_eq, dist_eq]
      refine hT e he ⟨w, hwU⟩ fun h => hwT ?_
      exact Finset.mem_map.mpr ⟨_, h, rfl⟩

/-- `Problem.IsYes` is `GYes` with the components `Fin n` and the examples `S⁺ ∪ S⁻`. -/
theorem isYes_iff (q : Problem.Param) (I : Problem.Instance) :
    Problem.IsYes q I ↔
      GYes q.val (fun e : ↥(I.pos ∪ I.neg) => e.1) (fun e => e.1 ∈ I.pos) I.x I.ℓ := by
  unfold Problem.IsYes GYes Problem.IsSufficientReason
  simp only [knnPos_iff, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_coe]


/-! ### The problem on finite structures -/

open Classical in
/-- The problem on a structure: the structure is finite, and for some element `x₀` marked
`query`, `GYes` holds with the components the elements marked `coord`, the examples the elements
marked `pos` or `neg` (positive when marked `pos`), the vectors read off `bit`, `x` the vector of
`x₀`, and `ℓ` the number of elements marked `budget`. Elements marked `pad` play no role. -/
def Holds (q : Problem.Param) (A : Type) [(L q).Structure A] : Prop :=
  Finite A ∧ ∃ x₀ : A, IsQuery q x₀ ∧
    GYes q.val
      (fun (e : {a : A // IsEx q a}) (i : {a : A // IsCoord q a}) => decide (IsBit q e.1 i.1))
      (fun e => IsPos q e.1) (fun i => decide (IsBit q x₀ i.1))
      (Nat.card {a : A // IsBudget q a})

/-- `Holds` transports along isomorphisms. -/
theorem holds_of_equiv (q : Problem.Param) {A B : Type} [(L q).Structure A]
    [(L q).Structure B] (e : A ≃[L q] B) : Holds q A → Holds q B := by
  rintro ⟨hfin, x₀, hq, hy⟩
  have hC : ∀ a, IsCoord q a ↔ IsCoord q (e a) := fun a => relMap_equiv₁ e _ a
  have hP : ∀ a, IsPos q a ↔ IsPos q (e a) := fun a => relMap_equiv₁ e _ a
  have hN : ∀ a, IsNeg q a ↔ IsNeg q (e a) := fun a => relMap_equiv₁ e _ a
  have hB : ∀ a b, IsBit q a b ↔ IsBit q (e a) (e b) := fun a b => relMap_equiv₂ e _ a b
  have hU : ∀ a, IsBudget q a ↔ IsBudget q (e a) := fun a => relMap_equiv₁ e _ a
  have hE : ∀ a, IsEx q a ↔ IsEx q (e a) := fun a => or_congr (hP a) (hN a)
  refine ⟨e.toEquiv.finite_iff.mp hfin, e x₀, (relMap_equiv₁ e _ x₀).mp hq, ?_⟩
  rw [← Nat.card_congr (e.toEquiv.subtypeEquiv hU)]
  refine (gYes_congr (e.toEquiv.subtypeEquiv hC) (e.toEquiv.subtypeEquiv hE) ?_ ?_ ?_).mp hy
  · intro a i
    exact decide_eq_decide.mpr (hB a.1 i.1).symm
  · intro a
    exact (hP a.1).symm
  · intro i
    exact decide_eq_decide.mpr (hB x₀ i.1).symm

/-- `k`-Minimum Sufficient Reason({0,1}, D_H) on finite `L q`-structures. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => ⟨holds_of_equiv q e, holds_of_equiv q e.symm⟩

/-- The well-formedness sentence: every element has exactly one of the four sorts component
(`coord`), example (`pos` or `neg`), input vector (`query`) and padding (`pad`); exactly one
element is marked `query`; `bit` relates only an example or the input vector to a component;
the `budget` elements are components; and two distinct examples differ on some component. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% (∀ a, ((Rel.coord)(a) ∨ (Rel.pos)(a) ∨ (Rel.neg)(a) ∨ (Rel.query)(a) ∨ (Rel.pad)(a)) ∧
        ¬ ((Rel.coord)(a) ∧ ((Rel.pos)(a) ∨ (Rel.neg)(a))) ∧
        ¬ ((Rel.coord)(a) ∧ (Rel.query)(a)) ∧
        ¬ ((Rel.coord)(a) ∧ (Rel.pad)(a)) ∧
        ¬ (((Rel.pos)(a) ∨ (Rel.neg)(a)) ∧ (Rel.query)(a)) ∧
        ¬ (((Rel.pos)(a) ∨ (Rel.neg)(a)) ∧ (Rel.pad)(a)) ∧
        ¬ ((Rel.query)(a) ∧ (Rel.pad)(a))) ∧
    (∃ a, (Rel.query)(a) ∧ ∀ b, (Rel.query)(b) → b ≐ a) ∧
    (∀ a b, (Rel.bit)(a, b) → ((Rel.pos)(a) ∨ (Rel.neg)(a) ∨ (Rel.query)(a)) ∧ (Rel.coord)(b)) ∧
    (∀ a, (Rel.budget)(a) → (Rel.coord)(a)) ∧
    (∀ a b, ((Rel.pos)(a) ∨ (Rel.neg)(a)) → ((Rel.pos)(b) ∨ (Rel.neg)(b)) →
      (∀ c, (Rel.coord)(c) → ((Rel.bit)(a, c) ↔ (Rel.bit)(b, c))) → a ≐ b)

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The well-formedness condition, as a Lean predicate. -/
def WF (q : Problem.Param) (A : Type) [(L q).Structure A] : Prop :=
  (∀ a : A, (IsCoord q a ∨ IsPos q a ∨ IsNeg q a ∨ IsQuery q a ∨ IsPad q a) ∧
      ¬(IsCoord q a ∧ IsEx q a) ∧ ¬(IsCoord q a ∧ IsQuery q a) ∧ ¬(IsCoord q a ∧ IsPad q a) ∧
      ¬(IsEx q a ∧ IsQuery q a) ∧ ¬(IsEx q a ∧ IsPad q a) ∧ ¬(IsQuery q a ∧ IsPad q a)) ∧
    (∃ a : A, IsQuery q a ∧ ∀ b, IsQuery q b → b = a) ∧
    (∀ a b : A, IsBit q a b → (IsPos q a ∨ IsNeg q a ∨ IsQuery q a) ∧ IsCoord q b) ∧
    (∀ a : A, IsBudget q a → IsCoord q a) ∧
    (∀ a b : A, IsEx q a → IsEx q b →
      (∀ c, IsCoord q c → (IsBit q a c ↔ IsBit q b c)) → a = b)

/-- The well-formedness sentence expresses `WF`. -/
theorem wellFormed_iff (q : Problem.Param) (A : Type) [(L q).Structure A] :
    wellFormed q A ↔ WF q A := by
  simp only [wellFormed, DecisionProblem.ofSentence_holds, wfSentence, Sentence.Realize,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_not, Formula.realize_iff, Formula.realize_equal,
    Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]
  rfl


/-! ### The encoding -/

/-- The universe of the encoding of an instance: the components `Fin n`, one element per vector
of `S⁺ ∪ S⁻`, one element for `x`, and one padding element per binary digit of `ℓ`. -/
abbrev Univ (I : Problem.Instance) : Type :=
  Fin I.n ⊕ (↥(I.pos ∪ I.neg) ⊕ (Unit ⊕ Fin (Nat.size I.ℓ)))

/-- The encoder: the relations of the encoded structure. A component `j` is marked `budget` when
`j < ℓ`, so that the number of `budget` elements is `min ℓ n`. -/
def encRel (I : Problem.Instance) {m : ℕ} (R : Rel m) (v : Fin m → Univ I) : Bool :=
  match m, R with
  | _, .coord => (v 0).isLeft
  | _, .pos =>
    match v 0 with
    | .inr (.inl e) => decide (e.1 ∈ I.pos)
    | _ => false
  | _, .neg =>
    match v 0 with
    | .inr (.inl e) => decide (e.1 ∈ I.neg)
    | _ => false
  | _, .query =>
    match v 0 with
    | .inr (.inr (.inl _)) => true
    | _ => false
  | _, .bit =>
    match v 0, v 1 with
    | .inr (.inl e), .inl j => e.1 j
    | .inr (.inr (.inl _)), .inl j => I.x j
    | _, _ => false
  | _, .budget =>
    match v 0 with
    | .inl j => decide (j.1 < I.ℓ)
    | _ => false
  | _, .pad =>
    match v 0 with
    | .inr (.inr (.inr _)) => true
    | _ => false

/-- The structure on the encoded universe, read off `encRel`. -/
instance encStr (q : Problem.Param) (I : Problem.Instance) : (L q).Structure (Univ I) where
  funMap f := isEmptyElim f
  RelMap R v := encRel I R v = true

/-- The size of the encoded universe. -/
theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = I.n + ((I.pos ∪ I.neg).card + (1 + Nat.size I.ℓ)) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_unit]

/-- The encoding of the instances of `k`-Minimum Sufficient Reason({0,1}, D_H). -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R v => encRel I R v
  card_le := Encoding.linear_bound (c := 3) fun I => by
    rw [card_univ]
    have hU := Finset.card_union_le I.pos I.neg
    have hp : I.pos.card ≤ 2 ^ I.n := by
      simpa [Fintype.card_fun] using I.pos.card_le_univ
    have hm : I.neg.card ≤ 2 ^ I.n := by
      simpa [Fintype.card_fun] using I.neg.card_le_univ
    unfold Problem.size
    generalize I.pos.card = p at *
    generalize I.neg.card = m at *
    generalize (I.pos ∪ I.neg).card = u at *
    generalize I.n = n at *
    have key : n + (p + m + 1) ≤ 2 * ((p + m + 1) * n) + 3 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hp hm ⊢
        omega
      · nlinarith
    generalize (p + m + 1) * n = P at key ⊢
    omega
  le_card := ⟨4, 2, fun I => by
    rw [card_univ]
    have hp : I.pos.card ≤ (I.pos ∪ I.neg).card :=
      Finset.card_le_card Finset.subset_union_left
    have hm : I.neg.card ≤ (I.pos ∪ I.neg).card :=
      Finset.card_le_card Finset.subset_union_right
    have hn : Nat.size I.n ≤ I.n := Nat.size_le.mpr (Nat.lt_two_pow_self)
    unfold Problem.size
    generalize (I.pos ∪ I.neg).card = u at hp hm
    have h1 : (I.pos.card + I.neg.card + 1) * I.n ≤ (2 * u + 1) * I.n :=
      Nat.mul_le_mul_right _ (by omega)
    generalize Nat.size I.ℓ = s
    nlinarith⟩

/-- The size of the encoding is the size of `Problem.Instance`. -/
theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

section Enc

variable (q : Problem.Param) (I : Problem.Instance)

/-- The components of the encoded structure. -/
@[simp] theorem isCoord_univ (a : Univ I) : IsCoord q a ↔ a.isLeft = true := Iff.rfl

/-- The `pos` elements of the encoded structure. -/
@[simp] theorem isPos_univ (a : Univ I) :
    IsPos q a ↔ ∃ e : ↥(I.pos ∪ I.neg), a = .inr (.inl e) ∧ e.1 ∈ I.pos := by
  rcases a with j | e | u | p <;> simp [IsPos, RelMap, encRel]

/-- The `neg` elements of the encoded structure. -/
@[simp] theorem isNeg_univ (a : Univ I) :
    IsNeg q a ↔ ∃ e : ↥(I.pos ∪ I.neg), a = .inr (.inl e) ∧ e.1 ∈ I.neg := by
  rcases a with j | e | u | p <;> simp [IsNeg, RelMap, encRel]

/-- The `query` element of the encoded structure. -/
@[simp] theorem isQuery_univ (a : Univ I) : IsQuery q a ↔ a = .inr (.inr (.inl ())) := by
  rcases a with j | e | u | p <;> simp [IsQuery, RelMap, encRel]

/-- The `pad` elements of the encoded structure. -/
@[simp] theorem isPad_univ (a : Univ I) : IsPad q a ↔ ∃ p, a = .inr (.inr (.inr p)) := by
  rcases a with j | e | u | p <;> simp [IsPad, RelMap, encRel]

/-- The `budget` elements of the encoded structure. -/
@[simp] theorem isBudget_univ (a : Univ I) :
    IsBudget q a ↔ ∃ j : Fin I.n, a = .inl j ∧ j.1 < I.ℓ := by
  rcases a with j | e | u | p <;> simp [IsBudget, RelMap, encRel]

/-- The `bit` relation of the encoded structure. -/
theorem isBit_univ (a b : Univ I) :
    IsBit q a b ↔ ∃ j : Fin I.n, b = .inl j ∧
      ((∃ e : ↥(I.pos ∪ I.neg), a = .inr (.inl e) ∧ e.1 j = true) ∨
        (a = .inr (.inr (.inl ())) ∧ I.x j = true)) := by
  rcases a with j | e | u | p <;> rcases b with j' | e' | u' | p' <;>
    simp [IsBit, RelMap, encRel]

/-- The examples of the encoded structure. -/
theorem isEx_univ (a : Univ I) :
    IsEx q a ↔ ∃ e : ↥(I.pos ∪ I.neg), a = .inr (.inl e) := by
  rcases a with j | e | u | p <;> simp [IsEx]
  exact Finset.mem_union.mp e.2

end Enc


section Faithful

variable (q : Problem.Param) (I : Problem.Instance)

/-- The components of the encoded structure are `Fin n`. -/
noncomputable def coordEquiv : Fin I.n ≃ {a : Univ I // IsCoord q a} :=
  Equiv.ofBijective (fun j => ⟨.inl j, rfl⟩)
    ⟨fun _ _ h => Sum.inl_injective (congrArg Subtype.val h), by
    rintro ⟨a, ha⟩
    rcases a with j | e | u | p
    · exact ⟨j, rfl⟩
    all_goals simp at ha⟩

/-- The examples of the encoded structure are the vectors of `S⁺ ∪ S⁻`. -/
noncomputable def exEquiv : ↥(I.pos ∪ I.neg) ≃ {a : Univ I // IsEx q a} :=
  Equiv.ofBijective (fun e => ⟨.inr (.inl e), (isEx_univ q I _).mpr ⟨e, rfl⟩⟩)
    ⟨fun e e' h => by simpa using h, by
      rintro ⟨a, ha⟩
      obtain ⟨e, rfl⟩ := (isEx_univ q I a).mp ha
      exact ⟨e, rfl⟩⟩

/-- The encoded bound is `min ℓ n`. -/
theorem card_budget : Nat.card {a : Univ I // IsBudget q a} = min I.ℓ I.n := by
  have e : Fin (min I.ℓ I.n) ≃ {a : Univ I // IsBudget q a} :=
    Equiv.ofBijective (fun j => ⟨.inl ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩,
        (isBudget_univ q I _).mpr ⟨_, rfl, lt_of_lt_of_le j.2 (min_le_left _ _)⟩⟩)
      ⟨fun j j' h => by simpa [Fin.ext_iff] using h, by
        rintro ⟨a, ha⟩
        obtain ⟨j, rfl, hj⟩ := (isBudget_univ q I a).mp ha
        exact ⟨⟨j.1, lt_min hj j.2⟩, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

open Classical in
/-- The problem holds on the encoding of an instance exactly when the instance is a
yes-instance. -/
theorem holds_univ : Holds q (Univ I) ↔ Problem.IsYes q I := by
  rw [isYes_iff, gYes_cap (C := Fin I.n)]
  have hn : Nat.card (Fin I.n) = I.n := by simp
  rw [hn, ← card_budget q I]
  rw [gYes_congr (k := q.val) (coordEquiv q I) (exEquiv q I)
    (val' := fun (e : {a : Univ I // IsEx q a}) (i : {a : Univ I // IsCoord q a}) =>
      decide (IsBit q e.1 i.1))
    (isPos' := fun e => IsPos q e.1)
    (x' := fun i => decide (IsBit q (.inr (.inr (.inl ())) : Univ I) i.1))]
  · constructor
    · rintro ⟨-, x₀, hx₀, h⟩
      rw [isQuery_univ] at hx₀
      subst hx₀
      exact h
    · intro h
      exact ⟨inferInstance, _, (isQuery_univ q I _).mpr rfl, h⟩
  · intro e i
    show decide (IsBit q (.inr (.inl e) : Univ I) (.inl i)) = e.1 i
    simp [isBit_univ]
  · intro e
    show IsPos q (.inr (.inl e) : Univ I) ↔ e.1 ∈ I.pos
    simp
  · intro i
    show decide (IsBit q (.inr (.inr (.inl ())) : Univ I) (.inl i)) = I.x i
    simp [isBit_univ]

/-- Encoded instances are well-formed. -/
theorem wf_univ : WF q (Univ I) := by
  refine ⟨fun a => ?_, ⟨.inr (.inr (.inl ())), by simp, fun b hb => by simpa using hb⟩,
    fun a b h => ?_, fun a h => ?_, fun a b ha hb h => ?_⟩
  · rcases a with j | e | u | p
    · simp [isEx_univ]
    · have := Finset.mem_union.mp e.2
      simp [isEx_univ]
      tauto
    · simp [isEx_univ]
    · simp [isEx_univ]
  · rw [isBit_univ] at h
    obtain ⟨j, rfl, ⟨e, rfl, -⟩ | ⟨rfl, -⟩⟩ := h
    · simp
      exact Finset.mem_union.mp e.2
    · simp
  · obtain ⟨j, rfl, -⟩ := (isBudget_univ q I a).mp h
    simp
  · obtain ⟨e, rfl⟩ := (isEx_univ q I a).mp ha
    obtain ⟨e', rfl⟩ := (isEx_univ q I b).mp hb
    have : e = e' := by
      apply Subtype.ext
      funext j
      have hj := h (.inl j) rfl
      simp only [isBit_univ] at hj
      simp at hj
      cases h1 : e.1 j <;> cases h2 : e'.1 j <;> simp_all
    rw [this]

end Faithful

/-- The encoding is faithful for the problem restricted to well-formed structures. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  change Problem.IsYes q I ↔ wellFormed q (Univ I) ∧ Holds q (Univ I)
  rw [wellFormed_iff, holds_univ]
  exact ⟨fun h => ⟨wf_univ q I, h⟩, And.right⟩


section Decoder

variable {q : Problem.Param} (S : FinPresentation (L q))

/-! ### The decoding -/

/-- The components of a presented structure, in increasing order. -/
def coordList : List (Fin S.card) :=
  (Finset.univ.filter fun a => S.relBool Rel.coord ![a] = true).sort (· ≤ ·)

/-- The vector of an element: its `bit` row over the components, in increasing order. -/
def vecOf (a : Fin S.card) : Fin (coordList S).length → Bool :=
  fun j => S.relBool Rel.bit ![a, (coordList S).get j]

/-- Being an example (marked `pos` or `neg`), computed. -/
def exB (a : Fin S.card) : Bool :=
  S.relBool Rel.pos ![a] || S.relBool Rel.neg ![a]

/-- The instance read off a presented structure, with `x₀` as the input vector: `n` is the
number of components, `S⁺` (resp. `S⁻`) the vectors of the elements marked `pos` (resp. `neg`),
and `ℓ` the number of elements marked `budget`. -/
def decodeAt (x₀ : Fin S.card) : Problem.Instance where
  n := (coordList S).length
  pos := (Finset.univ.filter fun a => S.relBool Rel.pos ![a] = true).image (vecOf S)
  neg := (Finset.univ.filter fun a => S.relBool Rel.neg ![a] = true).image (vecOf S)
  x := vecOf S x₀
  ℓ := (Finset.univ.filter fun a => S.relBool Rel.budget ![a] = true).card

/-- Distinct examples have distinct vectors, computed. -/
def extensional : Bool :=
  decide (∀ a b : Fin S.card, exB S a = true → exB S b = true → vecOf S a = vecOf S b → a = b)

/-- The elements marked `query`, in increasing order. -/
def queryList : List (Fin S.card) :=
  (Finset.univ.filter fun a => S.relBool Rel.query ![a] = true).sort (· ≤ ·)

/-- The decoder: `none` unless exactly one element is marked `query` and distinct examples
have distinct vectors. -/
def dec : Option Problem.Instance :=
  match queryList S with
  | [x₀] => if extensional S then some (decodeAt S x₀) else none
  | _ => none

/-- The members of `coordList` are the components. -/
theorem mem_coordList (c : Fin S.card) : c ∈ coordList S ↔ IsCoord q c := by
  simp [coordList, IsCoord]

/-- The members of `queryList` are the `query` elements. -/
theorem mem_queryList (c : Fin S.card) : c ∈ queryList S ↔ IsQuery q c := by
  simp [queryList, IsQuery]

/-- `exB` computes `IsEx`. -/
theorem isEx_iff_exB (a : Fin S.card) : IsEx q a ↔ exB S a = true := by
  simp [IsEx, IsPos, IsNeg, exB]

/-- The components of the decoded instance are those of the presented structure. -/
noncomputable def decCoordEquiv : Fin (coordList S).length ≃ {a : Fin S.card // IsCoord q a} :=
  Equiv.ofBijective (fun j => ⟨(coordList S).get j, (mem_coordList S _).mp (List.get_mem _ _)⟩)
    ⟨fun j j' h => List.nodup_iff_injective_get.mp (Finset.sort_nodup _ _)
        (congrArg Subtype.val h), by
      rintro ⟨c, hc⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((mem_coordList S c).mpr hc)
      exact ⟨j, Subtype.ext hj⟩⟩

/-- The vector of an example belongs to `S⁺ ∪ S⁻` of the decoded instance. -/
theorem vecOf_mem (x₀ : Fin S.card) (a : {a : Fin S.card // IsEx q a}) :
    vecOf S a.1 ∈ (decodeAt S x₀).pos ∪ (decodeAt S x₀).neg := by
  have h := a.2
  simp only [IsEx, IsPos, IsNeg, FinPresentation.relMap_iff] at h
  rcases h with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simpa using h))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa using h))

/-- The examples of the decoded instance are those of the presented structure. -/
noncomputable def decExEquiv (x₀ : Fin S.card) (hext : extensional S = true) :
    ↥((decodeAt S x₀).pos ∪ (decodeAt S x₀).neg) ≃ {a : Fin S.card // IsEx q a} :=
  (Equiv.ofBijective (fun a => ⟨vecOf S a.1, vecOf_mem S x₀ a⟩) ⟨fun a b h => by
      have hinj := of_decide_eq_true hext
      exact Subtype.ext (hinj a.1 b.1 ((isEx_iff_exB S _).mp a.2) ((isEx_iff_exB S _).mp b.2)
        (congrArg Subtype.val h)), by
      rintro ⟨v, hv⟩
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        refine ⟨⟨a, Or.inl ?_⟩, rfl⟩
        simpa [IsPos] using ha
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        refine ⟨⟨a, Or.inr ?_⟩, rfl⟩
        simpa [IsNeg] using ha⟩).symm

open Classical in
/-- The decoded instance is a yes-instance exactly when the problem holds on the presented
structure. -/
theorem holds_decodeAt (x₀ : Fin S.card) (hq : ∀ a, IsQuery q a ↔ a = x₀)
    (hext : extensional S = true) :
    Problem.IsYes q (decodeAt S x₀) ↔ Holds q (Fin S.card) := by
  have hℓ : Nat.card {a : Fin S.card // IsBudget q a} = (decodeAt S x₀).ℓ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [decodeAt, IsBudget]
  have he : ∀ e, e.1 = vecOf S (decExEquiv S x₀ hext e).1 := fun e => by
    conv_lhs => rw [← (decExEquiv S x₀ hext).symm_apply_apply e]
    rfl
  have hval : ∀ e i, decide (IsBit q (decExEquiv S x₀ hext e).1 (decCoordEquiv S i).1) =
      (e.1 : Fin (decodeAt S x₀).n → Bool) i := fun e i => by
    rw [he]
    simp [IsBit, vecOf, decCoordEquiv]
  have hpos : ∀ e, IsPos q (decExEquiv S x₀ hext e).1 ↔ e.1 ∈ (decodeAt S x₀).pos := fun e => by
    rw [he]
    generalize decExEquiv S x₀ hext e = b
    constructor
    · intro hb
      exact Finset.mem_image_of_mem _ (by simpa [IsPos] using hb)
    · intro hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
      have ha' : S.relBool Rel.pos ![a] = true := by simpa using ha
      have := of_decide_eq_true hext a b.1 (by simp [exB, ha']) ((isEx_iff_exB S _).mp b.2) hab
      subst this
      exact ha'
  have hx : ∀ i, decide (IsBit q x₀ (decCoordEquiv S i).1) = (decodeAt S x₀).x i := fun i => by
    simp [IsBit, vecOf, decCoordEquiv, decodeAt]
  rw [isYes_iff, ← hℓ]
  refine (gYes_congr (k := q.val) (C := Fin (decodeAt S x₀).n) (decCoordEquiv S)
    (decExEquiv S x₀ hext)
    (val' := fun (e : {a : Fin S.card // IsEx q a}) (i : {a : Fin S.card // IsCoord q a}) =>
      decide (IsBit q e.1 i.1))
    (isPos' := fun e => IsPos q e.1)
    (x' := fun i => decide (IsBit q x₀ i.1)) hval hpos hx).trans ?_
  constructor
  · intro h
    exact ⟨inferInstance, x₀, (hq x₀).mpr rfl, h⟩
  · rintro ⟨-, x₁, hx₁, h⟩
    rw [hq] at hx₁
    subst hx₁
    exact h

/-- Soundness of the decoder. -/
theorem dec_sound (I : Problem.Instance) (hI : I ∈ dec S) :
    Problem.IsYes q I ↔ problem q (Fin S.card) := by
  unfold dec at hI
  split at hI
  · next x₀ hx =>
    by_cases hext : extensional S = true
    swap
    · simp [hext] at hI
    simp only [hext, ite_true, Option.mem_def, Option.some.injEq] at hI
    subst hI
    refine holds_decodeAt S x₀ (fun a => ?_) hext
    rw [← mem_queryList, hx, List.mem_singleton]
  · exact absurd hI (by simp)

/-- The decoder succeeds on well-formed structures. -/
theorem dec_total (_hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (dec S).isSome := by
  obtain ⟨-, ⟨x₀, hx₀, hu⟩, -, -, hinj⟩ := (wellFormed_iff q _).mp hW
  have hset : (Finset.univ.filter fun a => S.relBool Rel.query ![a] = true) = {x₀} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy => hu y hy, fun hy => hy ▸ hx₀⟩
  have hext : extensional S = true := by
    refine decide_eq_true fun a b ha hb hab => hinj a b ((isEx_iff_exB S _).mpr ha)
      ((isEx_iff_exB S _).mpr hb) fun c hc => ?_
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((mem_coordList S c).mpr hc)
    have := congrFun hab j
    simp only [vecOf] at this
    simp only [IsBit, FinPresentation.relMap_iff, this]
  unfold dec
  rw [queryList, hset, Finset.sort_singleton]
  simp [hext]

end Decoder

/-- The computable decoding of well-formed structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := dec
  sound := dec_sound
  total := dec_total


/-! ### A worked instance, run through the encoder and the decoder -/

/-- A small instance: `n = 2`, `S⁺ = {(1,0)}`, `S⁻ = {(0,1)}`, `x = (1,1)`, `ℓ = 5`. -/
def exampleInstance : Problem.Instance :=
  ⟨2, {![true, false]}, {![false, true]}, ![true, true], 5⟩

/-- The structure of `exampleInstance` presented as tables on `Fin 7`: components `0, 1`,
the vector of `S⁺` at `2`, the vector of `S⁻` at `3`, `x` at `4`, `budget = {0, 1}`
(`min 5 2 = 2`), and padding `5, 6` (`5` has three binary digits; one padding element is
dropped here, which the decoder ignores). -/
def examplePres : FinPresentation (L ⟨1, odd_one⟩) where
  card := 7
  relBool := fun {m} R =>
    match m, R with
    | _, .coord => fun v => v 0 == 0 || v 0 == 1
    | _, .pos => fun v => v 0 == 2
    | _, .neg => fun v => v 0 == 3
    | _, .query => fun v => v 0 == 4
    | _, .bit => fun v => (v 0 == 2 && v 1 == 0) || (v 0 == 3 && v 1 == 1) ||
        (v 0 == 4 && (v 1 == 0 || v 1 == 1))
    | _, .budget => fun v => v 0 == 0 || v 0 == 1
    | _, .pad => fun v => v 0 == 5 || v 0 == 6

#guard encRel exampleInstance Rel.coord ![(.inl ⟨1, by decide⟩ : Univ exampleInstance)]
#guard encRel exampleInstance Rel.budget ![(.inl ⟨1, by decide⟩ : Univ exampleInstance)]
#guard encRel exampleInstance Rel.query ![(.inr (.inr (.inl ())) : Univ exampleInstance)]
#guard encRel exampleInstance Rel.bit
  ![(.inr (.inr (.inl ())) : Univ exampleInstance), (.inl ⟨0, by decide⟩ : Univ exampleInstance)]
#guard encRel exampleInstance Rel.pad ![(.inr (.inr (.inr ⟨2, by decide⟩)) : Univ exampleInstance)]
#guard Fintype.card (Univ exampleInstance) = 8
#guard (dec examplePres).map (fun I => (I.n, I.pos.card, I.neg.card, List.ofFn I.x, I.ℓ)) =
  some (2, 1, 1, [true, true], 2)
#guard (dec examplePres).map (fun I => (I.pos.image List.ofFn, I.neg.image List.ofFn)) =
  some ({[true, false]}, {[false, true]})

end Spec

/-- Theorem 4.1 (2): `k`-Minimum Sufficient Reason({0,1}, D_H) is NP-hard for every fixed odd
`k ≥ 1`, on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
