import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Hierarchy

/-!
# D-3GMOP on finite structures

The decision problem D-3GMOP of `Problem.lean` (Definition 3.12 of the paper), stated on
finite structures of the library, with a faithful encoding of `Problem.Instance`, a
first-order well-formedness sentence, and a computable decoding.

## The vocabulary `Spec.L`

A structure has three sorts of elements, each marked by a unary relation:

* `v1`, `v2`: the nodes of `V₁(G)` and of `V₂(G)`;
* `pos`: the bit positions, along which every number is written in binary.

and the relations

* `le p q`: the order of the bit positions, which fixes the place values;
* `edge a b`: `{a, b}` is an edge of `G`, with `a ∈ V₁(G)` and `b ∈ V₂(G)`;
* `wbit a b p`: the numerator of the weight of the edge `{a, b}` has bit `1` at `p`;
* `den p`, `qnum p`, `qden p`: the bits of the common denominator `d` of the weights, and
  of the numerator and the denominator of the threshold `q`.

A set of positions `b` stands for the number `∑_{p ∈ b} 2 ^ rank(p)`, the rank of `p` being
the number of positions strictly below `p` (`DescriptiveComplexity.binNum`).
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary of D-3GMOP instances: the two sides of the bipartite graph, the bit
positions and their order, the edges, the bits of the edge weight numerators, of the common
denominator, and of the numerator and denominator of the threshold. -/
fo_language L with gm where
  /-- `v1 a`: `a` is a node of `V₁(G)`. -/
  v1 : 1
  /-- `v2 a`: `a` is a node of `V₂(G)`. -/
  v2 : 1
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `le p q`: the bit position `p` is at most the bit position `q`. -/
  le : 2
  /-- `edge a b`: `{a, b}` is an edge of `G`, with `a ∈ V₁(G)` and `b ∈ V₂(G)`. -/
  edge : 2
  /-- `wbit a b p`: the numerator of the weight of the edge `{a, b}` has bit `1` at `p`. -/
  wbit : 3
  /-- `den p`: the common denominator of the edge weights has bit `1` at `p`. -/
  den : 1
  /-- `qnum p`: the numerator of the threshold `q` has bit `1` at `p`. -/
  qnum : 1
  /-- `qden p`: the denominator of the threshold `q` has bit `1` at `p`. -/
  qden : 1

fo_predicates Spec.L gm

/-! ### Numbers read off a structure -/

section Numbers

variable {A : Type} [Spec.L.Structure A]

/-- The number written on the positions marked by `b`, place values given by `le`. -/
noncomputable def num (b : A → Prop) : ℕ := binNum GMLe GMPos b

/-- The numerator of the weight of the pair `(a, b)`. -/
noncomputable def wnum (a b : A) : ℕ := num (GMWbit a b)

/-- The common denominator of the edge weights. -/
noncomputable def denom (A : Type) [Spec.L.Structure A] : ℕ := num (GMDen (A := A))

/-- The numerator of the threshold. -/
noncomputable def qnum (A : Type) [Spec.L.Structure A] : ℕ := num (GMQnum (A := A))

/-- The denominator of the threshold. -/
noncomputable def qden (A : Type) [Spec.L.Structure A] : ℕ := num (GMQden (A := A))

end Numbers

/-! ### The paper's definitions, for any finite node sets

The definitions of `Problem.lean`, written for arbitrary finite types `V₁` and `V₂` of nodes
instead of `Fin n₁` and `Fin n₂`: an edge set `E ⊆ V₁ × V₂`, a weight numerator for every
pair, a common denominator, and the threshold `qn / qd`. On `Fin n₁` and `Fin n₂` they are
literally the definitions of `Problem.lean`. -/

section Generic

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- `E(G_Q)` (Definition 3.1): the edges with both endpoints in one block of `Q`. -/
def gInduced (E : Finset (V₁ × V₂)) (Q : Finset (Finset (V₁ ⊕ V₂))) : Finset (V₁ × V₂) :=
  E.filter fun p => ∃ Y ∈ Q, Sum.inl p.1 ∈ Y ∧ Sum.inr p.2 ∈ Y

/-- The average weight of a set of edges (Definition 3.2), `0` when it is empty. -/
def gAvg (w : V₁ × V₂ → ℚ) (F : Finset (V₁ × V₂)) : ℚ :=
  if F = ∅ then 0 else (∑ e ∈ F, w e) / (F.card : ℚ)

/-- Condition (1) of Definition 3.3: `G_X` is complete bipartite and `X` meets both sides. -/
def gBlock (E : Finset (V₁ × V₂)) (X : Finset (V₁ ⊕ V₂)) : Prop :=
  (∀ (i : V₁) (j : V₂), Sum.inl i ∈ X → Sum.inr j ∈ X → (i, j) ∈ E) ∧
  (∃ i : V₁, Sum.inl i ∈ X) ∧ (∃ j : V₂, Sum.inr j ∈ X)

/-- `P ∈ Sol(G, w)` (Definition 3.3), conditions (1) and (2) written out. -/
def gInSol (E : Finset (V₁ × V₂)) (w : V₁ × V₂ → ℚ)
    (P : Finpartition (Finset.univ : Finset (V₁ ⊕ V₂))) : Prop :=
  ∀ X ∈ P.parts,
    gBlock E X ∧
    ¬ ∃ Q : Finpartition X,
        2 ≤ Q.parts.card ∧
        gAvg w (gInduced E {X}) ≤ gAvg w (gInduced E Q.parts) ∧
        ∀ Y ∈ Q.parts, gBlock E Y

/-- The conditions making the data an input of D-3GMOP: a positive denominator, every edge
weight in `(0, 1]`, no isolated node, every node of degree at most `3`, and `q > 0`. -/
def gValid (E : Finset (V₁ × V₂)) (num : V₁ × V₂ → ℕ) (den qn qd : ℕ) : Prop :=
  0 < den ∧
  (∀ p ∈ E, 0 < num p ∧ num p ≤ den) ∧
  (∀ i : V₁, ∃ j : V₂, (i, j) ∈ E) ∧
  (∀ j : V₂, ∃ i : V₁, (i, j) ∈ E) ∧
  (∀ i : V₁, (E.filter fun p => p.1 = i).card ≤ 3) ∧
  (∀ j : V₂, (E.filter fun p => p.2 = j).card ≤ 3) ∧
  0 < qn ∧ 0 < qd

/-- Yes-instances of D-3GMOP: valid data for which some `P ∈ Sol(G, w)` has
`w(G_P) ≥ qn / qd`, the weight of an edge `e` being `num e / den`. -/
def gYes (E : Finset (V₁ × V₂)) (num : V₁ × V₂ → ℕ) (den qn qd : ℕ) : Prop :=
  gValid E num den qn qd ∧
  ∃ P : Finpartition (Finset.univ : Finset (V₁ ⊕ V₂)),
    gInSol E (fun p => (num p : ℚ) / (den : ℚ)) P ∧
    (qn : ℚ) / (qd : ℚ) ≤ gAvg (fun p => (num p : ℚ) / (den : ℚ)) (gInduced E P.parts)

end Generic

/-! ### Relabeling the nodes

The definitions above do not depend on the names of the nodes: relabeling `V₁` and `V₂` along
two bijections, with the edges and their weights following, preserves `gYes`. -/

section Transport

/-- Mapping finsets along a bijection, as an order isomorphism. -/
def finsetOrderIso {α β : Type} (σ : α ≃ β) : Finset α ≃o Finset β where
  toEquiv := Equiv.finsetCongr σ
  map_rel_iff' := by
    intro a b
    simp [Equiv.finsetCongr_apply]

/-- A finpartition of `s` mapped along a bijection `σ` to a finpartition of `t = σ(s)`. -/
def fpMap {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α ≃ β) {s : Finset α}
    {t : Finset β} (h : s.map σ.toEmbedding = t) (P : Finpartition s) : Finpartition t :=
  (P.map (finsetOrderIso σ)).copy (by simpa [finsetOrderIso, Equiv.finsetCongr_apply] using h)

theorem fpMap_parts {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α ≃ β) {s : Finset α}
    {t : Finset β} (h : s.map σ.toEmbedding = t) (P : Finpartition s) :
    (fpMap σ h P).parts = P.parts.map (Equiv.finsetCongr σ).toEmbedding := by
  rw [fpMap, Finpartition.copy_parts, Finpartition.parts_map]
  rfl

/-- Every finpartition of `σ(s)` is the image of a finpartition of `s`. -/
theorem fpMap_surj {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α ≃ β) (s : Finset α)
    (Q' : Finpartition (s.map σ.toEmbedding)) :
    ∃ Q : Finpartition s, Q'.parts = Q.parts.map (Equiv.finsetCongr σ).toEmbedding := by
  have h : (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
    simp [Finset.map_map]
  refine ⟨fpMap σ.symm h Q', ?_⟩
  rw [fpMap_parts, Finset.map_map]
  ext Y
  simp [Equiv.finsetCongr_apply, Finset.map_map]

variable {V₁ V₂ W₁ W₂ : Type} (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂)

theorem sumCongr_inl (i : V₁) :
    (Sum.inl (e₁ i) : W₁ ⊕ W₂) = Equiv.sumCongr e₁ e₂ (Sum.inl i) := rfl

theorem sumCongr_inr (j : V₂) :
    (Sum.inr (e₂ j) : W₁ ⊕ W₂) = Equiv.sumCongr e₁ e₂ (Sum.inr j) := rfl

theorem mem_map_sumCongr_inl (X : Finset (V₁ ⊕ V₂)) (i : V₁) :
    Sum.inl (e₁ i) ∈ X.map (Equiv.sumCongr e₁ e₂).toEmbedding ↔ Sum.inl i ∈ X := by
  rw [Finset.mem_map_equiv]
  simp

theorem mem_map_sumCongr_inr (X : Finset (V₁ ⊕ V₂)) (j : V₂) :
    Sum.inr (e₂ j) ∈ X.map (Equiv.sumCongr e₁ e₂).toEmbedding ↔ Sum.inr j ∈ X := by
  rw [Finset.mem_map_equiv]
  simp

theorem mem_map_prodCongr (E : Finset (V₁ × V₂)) (i : V₁) (j : V₂) :
    ((e₁ i, e₂ j) : W₁ × W₂) ∈ E.map (Equiv.prodCongr e₁ e₂).toEmbedding ↔ (i, j) ∈ E := by
  rw [Finset.mem_map_equiv]
  simp

variable [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]

theorem gInduced_map (E : Finset (V₁ × V₂)) (Q : Finset (Finset (V₁ ⊕ V₂))) :
    gInduced (E.map (Equiv.prodCongr e₁ e₂).toEmbedding)
        (Q.map (Equiv.finsetCongr (Equiv.sumCongr e₁ e₂)).toEmbedding) =
      (gInduced E Q).map (Equiv.prodCongr e₁ e₂).toEmbedding := by
  unfold gInduced
  rw [Finset.filter_map]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  simp only [Function.comp_apply, Finset.mem_map, Equiv.finsetCongr_apply,
    Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  constructor
  · rintro ⟨Y', ⟨Y, hY, rfl⟩, h1, h2⟩
    exact ⟨Y, hY, (mem_map_sumCongr_inl e₁ e₂ Y p.1).mp h1,
      (mem_map_sumCongr_inr e₁ e₂ Y p.2).mp h2⟩
  · rintro ⟨Y, hY, h1, h2⟩
    exact ⟨_, ⟨Y, hY, rfl⟩, (mem_map_sumCongr_inl e₁ e₂ Y p.1).mpr h1,
      (mem_map_sumCongr_inr e₁ e₂ Y p.2).mpr h2⟩

theorem gAvg_map (w : V₁ × V₂ → ℚ) (w' : W₁ × W₂ → ℚ) (F : Finset (V₁ × V₂))
    (hw : ∀ p ∈ F, w' (Equiv.prodCongr e₁ e₂ p) = w p) :
    gAvg w' (F.map (Equiv.prodCongr e₁ e₂).toEmbedding) = gAvg w F := by
  unfold gAvg
  rw [Finset.sum_map, Finset.card_map]
  simp only [Finset.map_eq_empty]
  congr 2
  exact Finset.sum_congr rfl fun p hp => hw p hp

omit [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂] in
theorem gBlock_map (E : Finset (V₁ × V₂)) (X : Finset (V₁ ⊕ V₂)) :
    gBlock (E.map (Equiv.prodCongr e₁ e₂).toEmbedding)
        (X.map (Equiv.sumCongr e₁ e₂).toEmbedding) ↔ gBlock E X := by
  unfold gBlock
  constructor
  · rintro ⟨h1, ⟨i', hi'⟩, ⟨j', hj'⟩⟩
    refine ⟨fun i j hi hj => ?_, ⟨e₁.symm i', ?_⟩, ⟨e₂.symm j', ?_⟩⟩
    · have := h1 (e₁ i) (e₂ j) ((mem_map_sumCongr_inl e₁ e₂ X i).mpr hi)
        ((mem_map_sumCongr_inr e₁ e₂ X j).mpr hj)
      exact (mem_map_prodCongr e₁ e₂ E i j).mp this
    · rw [← mem_map_sumCongr_inl e₁ e₂, Equiv.apply_symm_apply]
      exact hi'
    · rw [← mem_map_sumCongr_inr e₁ e₂, Equiv.apply_symm_apply]
      exact hj'
  · rintro ⟨h1, ⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨fun i' j' hi' hj' => ?_, ⟨e₁ i, (mem_map_sumCongr_inl e₁ e₂ X i).mpr hi⟩,
      ⟨e₂ j, (mem_map_sumCongr_inr e₁ e₂ X j).mpr hj⟩⟩
    rw [← Equiv.apply_symm_apply e₁ i', mem_map_sumCongr_inl] at hi'
    rw [← Equiv.apply_symm_apply e₂ j', mem_map_sumCongr_inr] at hj'
    have := h1 _ _ hi' hj'
    rw [← Equiv.apply_symm_apply e₁ i', ← Equiv.apply_symm_apply e₂ j',
      mem_map_prodCongr]
    exact this

variable [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]

theorem gYes_of_equiv {E : Finset (V₁ × V₂)} {E' : Finset (W₁ × W₂)}
    (hE : ∀ i j, (i, j) ∈ E ↔ (e₁ i, e₂ j) ∈ E') {num : V₁ × V₂ → ℕ} {num' : W₁ × W₂ → ℕ}
    (hnum : ∀ i j, (i, j) ∈ E → num' (e₁ i, e₂ j) = num (i, j)) {den qn qd : ℕ}
    (h : gYes E num den qn qd) : gYes E' num' den qn qd := by
  have hE' : E' = E.map (Equiv.prodCongr e₁ e₂).toEmbedding := by
    ext ⟨i', j'⟩
    rw [← Equiv.apply_symm_apply e₁ i', ← Equiv.apply_symm_apply e₂ j', mem_map_prodCongr, hE]
  subst hE'
  have hw : ∀ p ∈ E, (fun p => (num' p : ℚ) / den) (Equiv.prodCongr e₁ e₂ p)
      = (fun p => (num p : ℚ) / den) p := by
    rintro ⟨i, j⟩ hp
    simp only [Equiv.prodCongr_apply, Prod.map]
    rw [hnum i j hp]
  obtain ⟨⟨hden, hw0, hiso1, hiso2, hdeg1, hdeg2, hqn, hqd⟩, P, hP, hq⟩ := h
  refine ⟨⟨hden, ?_, ?_, ?_, ?_, ?_, hqn, hqd⟩, ?_⟩
  · intro p' hp'
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_map.mp hp'
    have := hnum i j hp
    simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map]
    rw [this]
    exact hw0 _ hp
  · intro i'
    obtain ⟨j, hj⟩ := hiso1 (e₁.symm i')
    refine ⟨e₂ j, ?_⟩
    have := (mem_map_prodCongr e₁ e₂ E (e₁.symm i') j).mpr hj
    rwa [Equiv.apply_symm_apply] at this
  · intro j'
    obtain ⟨i, hi⟩ := hiso2 (e₂.symm j')
    refine ⟨e₁ i, ?_⟩
    have := (mem_map_prodCongr e₁ e₂ E i (e₂.symm j')).mpr hi
    rwa [Equiv.apply_symm_apply] at this
  · intro i'
    rw [Finset.filter_map, Finset.card_map]
    refine le_trans (le_of_eq ?_) (hdeg1 (e₁.symm i'))
    congr 1
    refine Finset.filter_congr fun p _ => ?_
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map]
    exact (Equiv.eq_symm_apply e₁).symm
  · intro j'
    rw [Finset.filter_map, Finset.card_map]
    refine le_trans (le_of_eq ?_) (hdeg2 (e₂.symm j'))
    congr 1
    refine Finset.filter_congr fun p _ => ?_
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map]
    exact (Equiv.eq_symm_apply e₂).symm
  · have huniv : (Finset.univ : Finset (V₁ ⊕ V₂)).map (Equiv.sumCongr e₁ e₂).toEmbedding
        = Finset.univ := Finset.map_univ_equiv _
    refine ⟨fpMap (Equiv.sumCongr e₁ e₂) huniv P, ?_, ?_⟩
    · intro X' hX'
      rw [fpMap_parts] at hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hX'
      rw [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
      obtain ⟨hb, hno⟩ := hP X hX
      refine ⟨(gBlock_map e₁ e₂ E X).mpr hb, ?_⟩
      rintro ⟨Q', hcard, havg, hblocks⟩
      obtain ⟨Q, hQ⟩ := fpMap_surj (Equiv.sumCongr e₁ e₂) X Q'
      apply hno
      refine ⟨Q, ?_, ?_, ?_⟩
      · rw [hQ, Finset.card_map] at hcard
        exact hcard
      · have hX1 : ({X.map (Equiv.sumCongr e₁ e₂).toEmbedding} : Finset (Finset (W₁ ⊕ W₂)))
            = ({X} : Finset (Finset (V₁ ⊕ V₂))).map
                (Equiv.finsetCongr (Equiv.sumCongr e₁ e₂)).toEmbedding := by
          rw [Finset.map_singleton]
          rfl
        rw [hX1, hQ, gInduced_map, gInduced_map, gAvg_map, gAvg_map] at havg
        · exact havg
        · exact fun p hp => hw p (Finset.filter_subset _ _ hp)
        · exact fun p hp => hw p (Finset.filter_subset _ _ hp)
      · intro Y hY
        have := hblocks (Y.map (Equiv.sumCongr e₁ e₂).toEmbedding)
          (by rw [hQ]; exact Finset.mem_map_of_mem _ hY)
        exact (gBlock_map e₁ e₂ E Y).mp this
    · rw [fpMap_parts, gInduced_map, gAvg_map]
      · exact hq
      · exact fun p hp => hw p (Finset.filter_subset _ _ hp)

/-- **Relabeling the nodes preserves `gYes`.** -/
theorem gYes_iff_of_equiv {E : Finset (V₁ × V₂)} {E' : Finset (W₁ × W₂)}
    (hE : ∀ i j, (i, j) ∈ E ↔ (e₁ i, e₂ j) ∈ E') {num : V₁ × V₂ → ℕ} {num' : W₁ × W₂ → ℕ}
    (hnum : ∀ i j, (i, j) ∈ E → num' (e₁ i, e₂ j) = num (i, j)) {den qn qd : ℕ} :
    gYes E num den qn qd ↔ gYes E' num' den qn qd := by
  refine ⟨gYes_of_equiv e₁ e₂ hE hnum, gYes_of_equiv e₁.symm e₂.symm ?_ ?_⟩
  · intro i' j'
    rw [hE]
    simp
  · intro i' j' h
    have h' : (e₁.symm i', e₂.symm j') ∈ E := by
      rw [hE]
      simpa using h
    have := hnum _ _ h'
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

end Transport

/-! ### The problem on structures

The graph of a structure has the elements marked `v1` and `v2` as nodes, the pairs related
by `edge` as edges, and the weight `wnum a b / denom` on the edge `{a, b}`; the threshold
is `qnum / qden`. The structure is a yes-instance when these data are a yes-instance of
D-3GMOP. -/

open Classical in
/-- Yes-instances of D-3GMOP on structures: the structure is finite, and its graph, weights
and threshold are a yes-instance (`gYes`): the data are an input of D-3GMOP (positive
denominator, weights in `(0, 1]`, no isolated node, degrees at most `3`, `q > 0`) and some
`P ∈ Sol(G, w)` has `w(G_P) ≥ q`. -/
def Holds (A : Type) [Spec.L.Structure A] : Prop :=
  ∃ _ : Fintype A,
    gYes (V₁ := {a : A // GMV1 a}) (V₂ := {a : A // GMV2 a})
      (Finset.univ.filter fun p => GMEdge p.1.1 p.2.1)
      (fun p => wnum p.1.1 p.2.1) (denom A) (qnum A) (qden A)

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]

theorem relMap_equiv₃ (e : A ≃[Spec.L] B) (r : Spec.L.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

theorem num_equiv (e : A ≃[Spec.L] B) (bA : A → Prop) (bB : B → Prop)
    (hb : ∀ a, bA a ↔ bB (e a)) : num bA = num bB :=
  binNum_equiv e.toEquiv (fun a a' => relMap_equiv₂ e gmLe a a')
    (fun a => relMap_equiv₁ e gmPos a) hb

theorem holds_of_equiv (e : A ≃[Spec.L] B) (h : Holds A) : Holds B := by
  classical
  obtain ⟨_, h⟩ := h
  let : Fintype B := Fintype.ofEquiv A e.toEquiv
  refine ⟨inferInstance, ?_⟩
  have hden : denom A = denom B := num_equiv e _ _ fun a => relMap_equiv₁ e gmDen a
  have hqn : qnum A = qnum B := num_equiv e _ _ fun a => relMap_equiv₁ e gmQnum a
  have hqd : qden A = qden B := num_equiv e _ _ fun a => relMap_equiv₁ e gmQden a
  rw [← hden, ← hqn, ← hqd]
  let e₁ : {a : A // GMV1 a} ≃ {b : B // GMV1 b} :=
    e.toEquiv.subtypeEquiv fun a => relMap_equiv₁ e gmV1 a
  let e₂ : {a : A // GMV2 a} ≃ {b : B // GMV2 b} :=
    e.toEquiv.subtypeEquiv fun a => relMap_equiv₁ e gmV2 a
  refine (gYes_iff_of_equiv e₁ e₂ ?_ ?_).mp h
  · intro i j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact relMap_equiv₂ e gmEdge i.1 j.1
  · intro i j _
    exact (num_equiv e _ _ fun p => relMap_equiv₃ e gmWbit i.1 j.1 p).symm

end Iso

/-- **D-3GMOP on finite structures** (`Holds`). -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => ⟨holds_of_equiv e, holds_of_equiv e.symm⟩

/-! ### The concrete instances in the generic form -/

/-- The weight numerator of the pair `(i, j)` in an instance: the numerator of the first
entry of `edges` for this pair, `0` if there is none. -/
def numAt (I : Problem.Instance) (i j : ℕ) : ℕ :=
  match I.edges.find? (fun t => t.1 == i && t.2.1 == j) with
  | some t => t.2.2
  | none => 0

/-- Some entry of `edges` is for the pair `(i, j)`. -/
def hasEdge (I : Problem.Instance) (i j : ℕ) : Bool :=
  I.edges.any fun t => t.1 == i && t.2.1 == j

/-- The listing conditions of an instance: every entry of `edges` refers to existing nodes,
and no pair of nodes is listed twice. -/
def listingOK (I : Problem.Instance) : Bool :=
  I.edges.all (fun t => decide (t.1 < I.n₁) && decide (t.2.1 < I.n₂)) &&
    decide (I.edges.map fun t => (t.1, t.2.1)).Nodup

theorem listingOK_iff (I : Problem.Instance) :
    listingOK I = true ↔
      (∀ t ∈ I.edges, t.1 < I.n₁ ∧ t.2.1 < I.n₂) ∧ (I.edges.map fun t => (t.1, t.2.1)).Nodup := by
  simp [listingOK, List.all_eq_true]

theorem weight_eq (I : Problem.Instance) :
    Problem.weight I = fun p => (numAt I p.1 p.2 : ℚ) / (I.den : ℚ) := by
  funext p
  simp only [Problem.weight, numAt]
  cases I.edges.find? (fun t => t.1 == p.1.val && t.2.1 == p.2.val) <;> simp

theorem numAt_spec (I : Problem.Instance) (i j : ℕ) :
    (∃ t ∈ I.edges, t.1 = i ∧ t.2.1 = j ∧ numAt I i j = t.2.2) ∨ numAt I i j = 0 := by
  unfold numAt
  split
  · next t ht =>
    have hmem := List.mem_of_find?_eq_some ht
    have hp := List.find?_some ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact Or.inl ⟨t, hmem, hp.1, hp.2, rfl⟩
  · exact Or.inr rfl

theorem numAt_of_mem (I : Problem.Instance) (hnd : (I.edges.map fun t => (t.1, t.2.1)).Nodup)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ I.edges) : numAt I t.1 t.2.1 = t.2.2 := by
  have hsome : (I.edges.find? (fun t' => t'.1 == t.1 && t'.2.1 == t.2.1)).isSome := by
    rw [List.find?_isSome]
    exact ⟨t, ht, by simp⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hsome
  unfold numAt
  rw [ht']
  have hmem := List.mem_of_find?_eq_some ht'
  have hp := List.find?_some ht'
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have := List.inj_on_of_nodup_map hnd hmem ht (by simp [hp.1, hp.2])
  rw [this]

theorem entries_iff (I : Problem.Instance) (hr : ∀ t ∈ I.edges, t.1 < I.n₁ ∧ t.2.1 < I.n₂)
    (hnd : (I.edges.map fun t => (t.1, t.2.1)).Nodup) :
    (∀ t ∈ I.edges, 0 < t.2.2 ∧ t.2.2 ≤ I.den) ↔
      ∀ p ∈ Problem.edgeSet I, 0 < numAt I p.1 p.2 ∧ numAt I p.1 p.2 ≤ I.den := by
  constructor
  · intro he p hp
    simp only [Problem.edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨t, ht, h1, h2⟩ := hp
    rw [← h1, ← h2, numAt_of_mem I hnd ht]
    exact he t ht
  · intro he t ht
    have hp : ((⟨t.1, (hr t ht).1⟩, ⟨t.2.1, (hr t ht).2⟩) : Fin I.n₁ × Fin I.n₂)
        ∈ Problem.edgeSet I := by
      simp only [Problem.edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨t, ht, rfl, rfl⟩
    have := he _ hp
    simp only at this
    rwa [numAt_of_mem I hnd ht] at this

/-- **The concrete problem in the generic form**: a yes-instance of `Problem.lean` is an
instance whose listing is correct and whose data are a yes-instance of `gYes`. -/
theorem isYes_iff (I : Problem.Instance) :
    Problem.IsYes I ↔ listingOK I = true ∧
      gYes (Problem.edgeSet I) (fun p => numAt I p.1 p.2) I.den I.qNum I.qDen := by
  rw [listingOK_iff]
  have hsol : ∀ P, Problem.InSol I P ↔
      gInSol (Problem.edgeSet I) (fun p => (numAt I p.1 p.2 : ℚ) / I.den) P := by
    intro P
    rw [← weight_eq]
    exact Iff.rfl
  have havg : ∀ P : Finpartition (Finset.univ : Finset (Problem.Vertex I)),
      Problem.avgWeight I (Problem.inducedEdges I P.parts) =
        gAvg (fun p : Fin I.n₁ × Fin I.n₂ => (numAt I p.1 p.2 : ℚ) / I.den)
          (gInduced (Problem.edgeSet I) P.parts) := by
    intro P
    rw [← weight_eq]
    rfl
  constructor
  · rintro ⟨⟨hr, hnd, hden, he, hi1, hi2, hd1, hd2, hqn, hqd⟩, P, hP, hq⟩
    exact ⟨⟨hr, hnd⟩, ⟨hden, (entries_iff I hr hnd).mp he, hi1, hi2, hd1, hd2, hqn, hqd⟩,
      P, (hsol P).mp hP, by rwa [havg] at hq⟩
  · rintro ⟨⟨hr, hnd⟩, ⟨hden, he, hi1, hi2, hd1, hd2, hqn, hqd⟩, P, hP, hq⟩
    exact ⟨⟨hr, hnd, hden, (entries_iff I hr hnd).mpr he, hi1, hi2, hd1, hd2, hqn, hqd⟩,
      P, (hsol P).mpr hP, by rwa [havg]⟩

/-! ### The encoding -/

/-- The universe of the encoding of an instance `I`: the `n₁` nodes of `V₁(G)`, the `n₂`
nodes of `V₂(G)`, and `size I` bit positions, enough for every number of `I`. -/
abbrev Univ (I : Problem.Instance) : Type := (Fin I.n₁ ⊕ Fin I.n₂) ⊕ Fin (Problem.size I)

/-- The encoder. Nodes are `inl (inl i)` for `V₁(G)` and `inl (inr j)` for `V₂(G)`, bit
positions are `inr p`, ordered by index, the position of index `p` carrying the place value
`2 ^ p`. `edge` holds between the nodes `i` and `j` when some entry of `edges` is for the
pair `(i, j)`, and `wbit` writes the binary digits of the numerator of that entry; `den`,
`qnum` and `qden` write the binary digits of `den`, `qNum` and `qDen`. An instance whose
listing is incorrect (an entry for a missing node, or a pair listed twice) gets the
denominator `0`, which makes it a no-instance as it should be. -/
def relBool (I : Problem.Instance) {n : ℕ} (R : Spec.L.Relations n) :
    (Fin n → Univ I) → Bool :=
  match n, R with
  | _, .v1 => fun x =>
    match x 0 with
    | .inl (.inl _) => true
    | _ => false
  | _, .v2 => fun x =>
    match x 0 with
    | .inl (.inr _) => true
    | _ => false
  | _, .pos => fun x => (x 0).isRight
  | _, .le => fun x =>
    match x 0, x 1 with
    | .inr p, .inr q => decide (p ≤ q)
    | _, _ => false
  | _, .edge => fun x =>
    match x 0, x 1 with
    | .inl (.inl i), .inl (.inr j) => hasEdge I i j
    | _, _ => false
  | _, .wbit => fun x =>
    match x 0, x 1, x 2 with
    | .inl (.inl i), .inl (.inr j), .inr p => hasEdge I i j && (numAt I i j).testBit p
    | _, _, _ => false
  | _, .den => fun x =>
    match x 0 with
    | .inr p => listingOK I && I.den.testBit p
    | _ => false
  | _, .qnum => fun x =>
    match x 0 with
    | .inr p => I.qNum.testBit p
    | _ => false
  | _, .qden => fun x =>
    match x 0 with
    | .inr p => I.qDen.testBit p
    | _ => false

theorem nodes_le_size (I : Problem.Instance) : I.n₁ + I.n₂ ≤ Problem.size I := by
  unfold Problem.size
  omega

/-- **The encoding** of D-3GMOP instances: nodes as elements, numbers in binary on
`size I` bit positions. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 2) fun I => by
    have := nodes_le_size I
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The encoded structures -/

section Encoded

variable (I : Problem.Instance)

/-- The element of the encoding of `I` carrying the node `i` of `V₁(G)`. -/
def v1Pt (i : Fin I.n₁) : encoding.Univ I := Sum.inl (Sum.inl i)

/-- The element of the encoding of `I` carrying the node `j` of `V₂(G)`. -/
def v2Pt (j : Fin I.n₂) : encoding.Univ I := Sum.inl (Sum.inr j)

/-- The element of the encoding of `I` carrying the bit position `p`. -/
def posPt (p : Fin (Problem.size I)) : encoding.Univ I := Sum.inr p

variable {I}

theorem pt_cases (a : encoding.Univ I) :
    (∃ i, a = v1Pt I i) ∨ (∃ j, a = v2Pt I j) ∨ ∃ p, a = posPt I p := by
  rcases a with ((i | j) | p)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

@[simp] theorem v1Pt_inj {i i' : Fin I.n₁} : v1Pt I i = v1Pt I i' ↔ i = i' :=
  ⟨fun h => Sum.inl_injective (Sum.inl_injective h), fun h => h ▸ rfl⟩
@[simp] theorem v2Pt_inj {j j' : Fin I.n₂} : v2Pt I j = v2Pt I j' ↔ j = j' :=
  ⟨fun h => Sum.inr_injective (Sum.inl_injective h), fun h => h ▸ rfl⟩
@[simp] theorem posPt_inj {p p' : Fin (Problem.size I)} : posPt I p = posPt I p' ↔ p = p' :=
  ⟨fun h => Sum.inr_injective h, fun h => h ▸ rfl⟩

@[simp] theorem v1_v1Pt (i : Fin I.n₁) : GMV1 (v1Pt I i) := rfl
@[simp] theorem v1_v2Pt (j : Fin I.n₂) : ¬ GMV1 (v2Pt I j) := fun h => Bool.noConfusion h
@[simp] theorem v1_posPt (p : Fin (Problem.size I)) : ¬ GMV1 (posPt I p) :=
  fun h => Bool.noConfusion h
@[simp] theorem v2_v1Pt (i : Fin I.n₁) : ¬ GMV2 (v1Pt I i) := fun h => Bool.noConfusion h
@[simp] theorem v2_v2Pt (j : Fin I.n₂) : GMV2 (v2Pt I j) := rfl
@[simp] theorem v2_posPt (p : Fin (Problem.size I)) : ¬ GMV2 (posPt I p) :=
  fun h => Bool.noConfusion h
@[simp] theorem pos_v1Pt (i : Fin I.n₁) : ¬ GMPos (v1Pt I i) := fun h => Bool.noConfusion h
@[simp] theorem pos_v2Pt (j : Fin I.n₂) : ¬ GMPos (v2Pt I j) := fun h => Bool.noConfusion h
@[simp] theorem pos_posPt (p : Fin (Problem.size I)) : GMPos (posPt I p) := rfl

@[simp] theorem le_posPt (p q : Fin (Problem.size I)) :
    GMLe (posPt I p) (posPt I q) ↔ p ≤ q := decide_eq_true_iff
@[simp] theorem le_v1Pt (i : Fin I.n₁) (b : encoding.Univ I) : ¬ GMLe (v1Pt I i) b :=
  fun h => Bool.noConfusion h
@[simp] theorem le_v2Pt (j : Fin I.n₂) (b : encoding.Univ I) : ¬ GMLe (v2Pt I j) b :=
  fun h => Bool.noConfusion h
@[simp] theorem le_posPt_v1Pt (p : Fin (Problem.size I)) (i : Fin I.n₁) :
    ¬ GMLe (posPt I p) (v1Pt I i) := fun h => Bool.noConfusion h
@[simp] theorem le_posPt_v2Pt (p : Fin (Problem.size I)) (j : Fin I.n₂) :
    ¬ GMLe (posPt I p) (v2Pt I j) := fun h => Bool.noConfusion h

@[simp] theorem edge_v1Pt_v2Pt (i : Fin I.n₁) (j : Fin I.n₂) :
    GMEdge (v1Pt I i) (v2Pt I j) ↔ hasEdge I i j = true := Iff.rfl
@[simp] theorem edge_v1Pt_v1Pt (i i' : Fin I.n₁) : ¬ GMEdge (v1Pt I i) (v1Pt I i') :=
  fun h => Bool.noConfusion h
@[simp] theorem edge_v1Pt_posPt (i : Fin I.n₁) (p : Fin (Problem.size I)) :
    ¬ GMEdge (v1Pt I i) (posPt I p) := fun h => Bool.noConfusion h
@[simp] theorem edge_v2Pt (j : Fin I.n₂) (b : encoding.Univ I) : ¬ GMEdge (v2Pt I j) b :=
  fun h => Bool.noConfusion h
@[simp] theorem edge_posPt (p : Fin (Problem.size I)) (b : encoding.Univ I) :
    ¬ GMEdge (posPt I p) b := fun h => Bool.noConfusion h

@[simp] theorem wbit_v1Pt_v2Pt_posPt (i : Fin I.n₁) (j : Fin I.n₂) (p : Fin (Problem.size I)) :
    GMWbit (v1Pt I i) (v2Pt I j) (posPt I p) ↔
      hasEdge I i j = true ∧ (numAt I i j).testBit p = true := by
  change (hasEdge I i j && (numAt I i j).testBit p) = true ↔ _
  rw [Bool.and_eq_true]
@[simp] theorem wbit_v1Pt_v2Pt_v1Pt (i : Fin I.n₁) (j : Fin I.n₂) (i' : Fin I.n₁) :
    ¬ GMWbit (v1Pt I i) (v2Pt I j) (v1Pt I i') := fun h => Bool.noConfusion h
@[simp] theorem wbit_v1Pt_v2Pt_v2Pt (i : Fin I.n₁) (j : Fin I.n₂) (j' : Fin I.n₂) :
    ¬ GMWbit (v1Pt I i) (v2Pt I j) (v2Pt I j') := fun h => Bool.noConfusion h
@[simp] theorem wbit_v1Pt_v1Pt (i i' : Fin I.n₁) (c : encoding.Univ I) :
    ¬ GMWbit (v1Pt I i) (v1Pt I i') c := fun h => Bool.noConfusion h
@[simp] theorem wbit_v1Pt_posPt (i : Fin I.n₁) (p : Fin (Problem.size I)) (c : encoding.Univ I) :
    ¬ GMWbit (v1Pt I i) (posPt I p) c := fun h => Bool.noConfusion h
@[simp] theorem wbit_v2Pt (j : Fin I.n₂) (b c : encoding.Univ I) : ¬ GMWbit (v2Pt I j) b c :=
  fun h => Bool.noConfusion h
@[simp] theorem wbit_posPt (p : Fin (Problem.size I)) (b c : encoding.Univ I) :
    ¬ GMWbit (posPt I p) b c := fun h => Bool.noConfusion h

@[simp] theorem den_posPt (p : Fin (Problem.size I)) :
    GMDen (posPt I p) ↔ listingOK I = true ∧ I.den.testBit p = true := by
  change (listingOK I && I.den.testBit p) = true ↔ _
  rw [Bool.and_eq_true]
@[simp] theorem den_v1Pt (i : Fin I.n₁) : ¬ GMDen (v1Pt I i) := fun h => Bool.noConfusion h
@[simp] theorem den_v2Pt (j : Fin I.n₂) : ¬ GMDen (v2Pt I j) := fun h => Bool.noConfusion h
@[simp] theorem qnum_posPt (p : Fin (Problem.size I)) :
    GMQnum (posPt I p) ↔ I.qNum.testBit p = true := Iff.rfl
@[simp] theorem qnum_v1Pt (i : Fin I.n₁) : ¬ GMQnum (v1Pt I i) := fun h => Bool.noConfusion h
@[simp] theorem qnum_v2Pt (j : Fin I.n₂) : ¬ GMQnum (v2Pt I j) := fun h => Bool.noConfusion h
@[simp] theorem qden_posPt (p : Fin (Problem.size I)) :
    GMQden (posPt I p) ↔ I.qDen.testBit p = true := Iff.rfl
@[simp] theorem qden_v1Pt (i : Fin I.n₁) : ¬ GMQden (v1Pt I i) := fun h => Bool.noConfusion h
@[simp] theorem qden_v2Pt (j : Fin I.n₂) : ¬ GMQden (v2Pt I j) := fun h => Bool.noConfusion h

end Encoded

section EncodedNumbers

variable {I : Problem.Instance}

theorem binEnum : BinEnum (GMLe (A := encoding.Univ I)) GMPos (posPt I) where
  injective := fun _ _ h => posPt_inj.mp h
  posn_iff q := by
    rcases pt_cases q with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
    · simp only [pos_v1Pt, false_iff]
      rintro ⟨p, hp⟩
      exact absurd hp (fun h => Bool.noConfusion (congrArg Sum.isRight h))
    · simp only [pos_v2Pt, false_iff]
      rintro ⟨p, hp⟩
      exact absurd hp (fun h => Bool.noConfusion (congrArg Sum.isRight h))
    · exact iff_of_true (pos_posPt p) ⟨p, rfl⟩
  le_iff := le_posPt

theorem lt_two_pow_size {n : ℕ} (h : Problem.bitLength n ≤ Problem.size I) :
    n < 2 ^ Problem.size I :=
  lt_of_lt_of_le (Nat.lt_size_self n)
    (Nat.pow_le_pow_right two_pos (le_trans (le_max_right _ _) h))

theorem numAt_lt (i j : ℕ) : numAt I i j < 2 ^ Problem.size I := by
  rcases numAt_spec I i j with ⟨t, ht, -, -, h⟩ | h
  · rw [h]
    refine lt_two_pow_size ?_
    have hmem : Problem.bitLength t.1 + Problem.bitLength t.2.1 + Problem.bitLength t.2.2 ∈
        I.edges.map fun t => Problem.bitLength t.1 + Problem.bitLength t.2.1 +
          Problem.bitLength t.2.2 := List.mem_map_of_mem ht
    have := List.le_sum_of_mem hmem
    unfold Problem.size
    omega
  · rw [h]
    exact pow_pos two_pos _

theorem denom_enc (h : listingOK I = true) : denom (encoding.Univ I) = I.den :=
  binEnum.binNum_eq_of_testBit _ (lt_two_pow_size (by unfold Problem.size; omega)) _
    fun p => by simp [h]

theorem denom_enc_zero (h : listingOK I = false) : denom (encoding.Univ I) = 0 := by
  unfold denom num
  rw [binNum_congr (b' := fun _ => False), binNum_bot]
  intro a
  rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;> simp [h]

theorem qnum_enc : qnum (encoding.Univ I) = I.qNum :=
  binEnum.binNum_eq_of_testBit _ (lt_two_pow_size (by unfold Problem.size; omega)) _
    fun p => by simp

theorem qden_enc : qden (encoding.Univ I) = I.qDen :=
  binEnum.binNum_eq_of_testBit _ (lt_two_pow_size (by unfold Problem.size; omega)) _
    fun p => by simp

theorem wnum_enc (i : Fin I.n₁) (j : Fin I.n₂) (h : hasEdge I i j = true) :
    wnum (v1Pt I i) (v2Pt I j) = numAt I i j :=
  binEnum.binNum_eq_of_testBit _ (numAt_lt _ _) _ fun p => by simp [h]

/-- The nodes of `V₁(G)` in the encoding. -/
noncomputable def encV1 : Fin I.n₁ ≃ {a : encoding.Univ I // GMV1 a} :=
  Equiv.ofBijective (fun i => ⟨v1Pt I i, v1_v1Pt i⟩)
    ⟨fun _ _ h => v1Pt_inj.mp (congrArg Subtype.val h), fun ⟨a, ha⟩ => by
      rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨i, rfl⟩
      · exact absurd ha (v1_v2Pt j)
      · exact absurd ha (v1_posPt p)⟩

/-- The nodes of `V₂(G)` in the encoding. -/
noncomputable def encV2 : Fin I.n₂ ≃ {a : encoding.Univ I // GMV2 a} :=
  Equiv.ofBijective (fun j => ⟨v2Pt I j, v2_v2Pt j⟩)
    ⟨fun _ _ h => v2Pt_inj.mp (congrArg Subtype.val h), fun ⟨a, ha⟩ => by
      rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
      · exact absurd ha (v2_v1Pt i)
      · exact ⟨j, rfl⟩
      · exact absurd ha (v2_posPt p)⟩

theorem hasEdge_iff (i : Fin I.n₁) (j : Fin I.n₂) :
    hasEdge I i j = true ↔ (i, j) ∈ Problem.edgeSet I := by
  simp [hasEdge, Problem.edgeSet, List.any_eq_true]

/-- **The encoding is faithful to `Holds`.** -/
theorem holds_enc_iff : Holds (encoding.Univ I) ↔ Problem.IsYes I := by
  classical
  rw [isYes_iff]
  cases hOK : listingOK I
  · simp only [Bool.false_eq_true, false_and, iff_false]
    rintro ⟨_, hv, -⟩
    have := hv.1
    rw [denom_enc_zero hOK] at this
    exact lt_irrefl 0 this
  · simp only [true_and]
    have hE : ∀ i j, (i, j) ∈ Problem.edgeSet I ↔
        (encV1 i, encV2 j) ∈ (Finset.univ.filter fun p : {a : encoding.Univ I // GMV1 a} ×
          {a : encoding.Univ I // GMV2 a} => GMEdge p.1.1 p.2.1) := by
      intro i j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hasEdge_iff i j).symm
    have hnum : ∀ i j, (i, j) ∈ Problem.edgeSet I →
        (fun p : {a : encoding.Univ I // GMV1 a} × {a : encoding.Univ I // GMV2 a} =>
          wnum p.1.1 p.2.1) (encV1 i, encV2 j) = numAt I i j := by
      intro i j hij
      exact wnum_enc i j ((hasEdge_iff i j).mpr hij)
    have key := gYes_iff_of_equiv encV1 encV2 hE (num := fun p => numAt I p.1 p.2)
      (num' := fun p => wnum p.1.1 p.2.1) hnum
      (den := I.den) (qn := I.qNum) (qd := I.qDen)
    constructor
    · rintro ⟨_, h⟩
      rw [denom_enc hOK, qnum_enc, qden_enc] at h
      exact key.mpr (by convert h)
    · intro h
      refine ⟨inferInstance, ?_⟩
      rw [denom_enc hOK, qnum_enc, qden_enc]
      convert key.mp h

end EncodedNumbers

/-! ### Well-formedness

A structure represents an instance when its elements are sorted into nodes of `V₁(G)`, nodes
of `V₂(G)` and bit positions, the edges join a node of `V₁(G)` to a node of `V₂(G)`, the bits
of numbers sit on positions, and `le` is a linear order of the positions. -/

/-- Every element is exactly one of: a node of `V₁(G)`, a node of `V₂(G)`, a bit position. -/
noncomputable def wfSorts : Spec.L.Sentence :=
  fo% ∀ a, (gmV1(a) ∨ gmV2(a) ∨ gmPos(a)) ∧ ¬ (gmV1(a) ∧ gmV2(a)) ∧
    ¬ (gmV1(a) ∧ gmPos(a)) ∧ ¬ (gmV2(a) ∧ gmPos(a))

/-- Edges join a node of `V₁(G)` to a node of `V₂(G)`. -/
noncomputable def wfEdges : Spec.L.Sentence :=
  fo% ∀ a b, gmEdge(a, b) → gmV1(a) ∧ gmV2(b)

/-- Weight bits belong to edges and sit on positions. -/
noncomputable def wfWbits : Spec.L.Sentence :=
  fo% ∀ a b p, gmWbit(a, b, p) → gmEdge(a, b) ∧ gmPos(p)

/-- The bits of the denominator and of the threshold sit on positions. -/
noncomputable def wfBits : Spec.L.Sentence :=
  fo% ∀ p, (gmDen(p) ∨ gmQnum(p) ∨ gmQden(p)) → gmPos(p)

/-- `le` relates positions only, and is a linear order of the positions. -/
noncomputable def wfOrder : Spec.L.Sentence :=
  (fo% ∀ p q, gmLe(p, q) → gmPos(p) ∧ gmPos(q)) ⊓
  (fo% ∀ p, gmPos(p) → gmLe(p, p)) ⊓
  (fo% ∀ p q r, (gmLe(p, q) ∧ gmLe(q, r)) → gmLe(p, r)) ⊓
  (fo% ∀ p q, (gmLe(p, q) ∧ gmLe(q, p)) → p ≐ q) ⊓
  (fo% ∀ p q, (gmPos(p) ∧ gmPos(q)) → gmLe(p, q) ∨ gmLe(q, p))

/-- **The well-formedness sentence**: the conjunction of the five conditions above. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  wfSorts ⊓ wfEdges ⊓ wfWbits ⊓ wfBits ⊓ wfOrder

/-- The structures satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-- What `wfSentence` says, as a proposition. -/
def WF (A : Type) [Spec.L.Structure A] : Prop :=
  (∀ a : A, (GMV1 a ∨ GMV2 a ∨ GMPos a) ∧ ¬ (GMV1 a ∧ GMV2 a) ∧
    ¬ (GMV1 a ∧ GMPos a) ∧ ¬ (GMV2 a ∧ GMPos a)) ∧
  (∀ a b : A, GMEdge a b → GMV1 a ∧ GMV2 b) ∧
  (∀ a b p : A, GMWbit a b p → GMEdge a b ∧ GMPos p) ∧
  (∀ p : A, (GMDen p ∨ GMQnum p ∨ GMQden p) → GMPos p) ∧
  ((∀ p q : A, GMLe p q → GMPos p ∧ GMPos q) ∧
    (∀ p : A, GMPos p → GMLe p p) ∧
    (∀ p q r : A, (GMLe p q ∧ GMLe q r) → GMLe p r) ∧
    (∀ p q : A, (GMLe p q ∧ GMLe q p) → p = q) ∧
    (∀ p q : A, (GMPos p ∧ GMPos q) → GMLe p q ∨ GMLe q p))

theorem realize_wfSentence (A : Type) [Spec.L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, wfSorts, wfEdges, wfWbits, wfBits, wfOrder, Sentence.Realize,
    Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, WF, GMV1, GMV2, GMPos, GMLe,
    GMEdge, GMWbit, GMDen, GMQnum, GMQden, and_assoc]
  refine and_congr ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩ <| and_congr
    ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩ <| and_congr
    ⟨fun h a b p => h ![a, b, p], fun h i => h (i 0) (i 1) (i 2)⟩ <| and_congr
    ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩ <| and_congr
    ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩ <| and_congr
    ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩ <| and_congr
    ⟨fun h a b c => h ![a, b, c], fun h i => h (i 0) (i 1) (i 2)⟩ <| and_congr
    ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩
    ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩

/-- Every encoded instance is well-formed. -/
theorem wf_enc (I : Problem.Instance) : WF (encoding.Univ I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;> simp
  · intro a b h
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨i', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;> simp_all
  · intro a b c h
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨i', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      rcases pt_cases c with ⟨i'', rfl⟩ | ⟨j'', rfl⟩ | ⟨p'', rfl⟩ <;> simp_all
  · intro a h
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;> simp_all
  · intro a b h
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨i', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;> simp_all
  · intro a h
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;> simp_all
  · rintro a b c ⟨h1, h2⟩
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨i', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      rcases pt_cases c with ⟨i'', rfl⟩ | ⟨j'', rfl⟩ | ⟨p'', rfl⟩ <;> simp_all
    exact le_trans h1 h2
  · rintro a b ⟨h1, h2⟩
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨i', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;> simp_all
    exact le_antisymm h1 h2
  · rintro a b ⟨h1, h2⟩
    rcases pt_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases b with ⟨i', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;> simp_all
    exact le_total p p'

/-- **Faithfulness**: an instance is a yes-instance of D-3GMOP exactly when its encoding is
well-formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun I => by
  rw [DecisionProblem.min_holds]
  change Problem.IsYes I ↔ encoding.Univ I ⊨ wfSentence ∧ Holds (encoding.Univ I)
  rw [realize_wfSentence, holds_enc_iff]
  exact ⟨fun h => ⟨wf_enc I, h⟩, fun h => h.2⟩

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Spec.L)

/-- The nodes of `V₁(G)` of a presented structure, in increasing order. -/
def dV1 : List (Fin S.card) := (List.finRange S.card).filter fun a => S.relBool gmV1 ![a]

/-- The nodes of `V₂(G)` of a presented structure, in increasing order. -/
def dV2 : List (Fin S.card) := (List.finRange S.card).filter fun a => S.relBool gmV2 ![a]

/-- The rank of a bit position: the number of positions strictly below it. -/
def dRank (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q =>
    S.relBool gmPos ![q] = true ∧ S.relBool gmLe ![q, p] = true ∧ q ≠ p).card

/-- The number written on the positions marked by `b`. -/
def dNum (b : Fin S.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => S.relBool gmPos ![p] = true ∧ b p = true), 2 ^ dRank S p

/-- The pairs of indices `(k, l)` such that the `k`-th node of `V₁(G)` and the `l`-th node
of `V₂(G)` are joined by an edge. -/
def dPairs : List (Fin (dV1 S).length × Fin (dV2 S).length) :=
  (List.finRange (dV1 S).length ×ˢ List.finRange (dV2 S).length).filter fun kl =>
    S.relBool gmEdge ![(dV1 S).get kl.1, (dV2 S).get kl.2]

/-- The weight numerator of the edge between the `k`-th node of `V₁(G)` and the `l`-th node of
`V₂(G)`. -/
def dWeight (kl : Fin (dV1 S).length × Fin (dV2 S).length) : ℕ :=
  dNum S fun p => S.relBool gmWbit ![(dV1 S).get kl.1, (dV2 S).get kl.2, p]

/-- The instance read off a presented structure: nodes numbered in increasing order, one
entry per edge, and the numbers read off the positions. -/
def decodeInst : Problem.Instance where
  n₁ := (dV1 S).length
  n₂ := (dV2 S).length
  edges := (dPairs S).map fun kl => (kl.1.val, kl.2.val, dWeight S kl)
  den := dNum S fun p => S.relBool gmDen ![p]
  qNum := dNum S fun p => S.relBool gmQnum ![p]
  qDen := dNum S fun p => S.relBool gmQden ![p]

/-- **The decoder**: every presented structure decodes. -/
def decode : Option Problem.Instance := some (decodeInst S)

variable {S}

theorem dRank_eq (p : Fin S.card) : dRank S p = bitRank GMLe GMPos p := by
  unfold bitRank dRank
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp [GMPos, GMLe]

theorem dNum_eq (b : Fin S.card → Bool) :
    dNum S b = binNum GMLe GMPos fun p => b p = true := by
  unfold binNum dNum
  have hset : {p : Fin S.card | GMPos p ∧ b p = true} =
      ↑(Finset.univ.filter fun p => S.relBool gmPos ![p] = true ∧ b p = true) := by
    ext q
    simp [GMPos]
  rw [hset, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun p _ => by rw [dRank_eq]

theorem mem_dV1 (a : Fin S.card) : a ∈ dV1 S ↔ GMV1 a := by
  simp [dV1, GMV1]

theorem mem_dV2 (a : Fin S.card) : a ∈ dV2 S ↔ GMV2 a := by
  simp [dV2, GMV2]

theorem dV1_nodup : (dV1 S).Nodup := (List.nodup_finRange _).filter _

theorem dV2_nodup : (dV2 S).Nodup := (List.nodup_finRange _).filter _

/-- The nodes of `V₁(G)` of the decoded instance are those of the structure. -/
noncomputable def decV1 : Fin (decodeInst S).n₁ ≃ {a : Fin S.card // GMV1 a} :=
  Equiv.ofBijective (fun k => ⟨(dV1 S).get k, (mem_dV1 _).mp (List.get_mem _ _)⟩)
    ⟨fun _ _ h => (List.nodup_iff_injective_get.mp dV1_nodup) (congrArg Subtype.val h),
      fun ⟨a, ha⟩ => by
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((mem_dV1 a).mpr ha)
        exact ⟨k, Subtype.ext hk⟩⟩

/-- The nodes of `V₂(G)` of the decoded instance are those of the structure. -/
noncomputable def decV2 : Fin (decodeInst S).n₂ ≃ {a : Fin S.card // GMV2 a} :=
  Equiv.ofBijective (fun k => ⟨(dV2 S).get k, (mem_dV2 _).mp (List.get_mem _ _)⟩)
    ⟨fun _ _ h => (List.nodup_iff_injective_get.mp dV2_nodup) (congrArg Subtype.val h),
      fun ⟨a, ha⟩ => by
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((mem_dV2 a).mpr ha)
        exact ⟨k, Subtype.ext hk⟩⟩

theorem mem_dPairs (k : Fin (dV1 S).length) (l : Fin (dV2 S).length) :
    (k, l) ∈ dPairs S ↔ GMEdge ((dV1 S).get k) ((dV2 S).get l) := by
  simp [dPairs, GMEdge, List.mem_filter, List.mem_product]

theorem mem_decodeEdges (t : ℕ × ℕ × ℕ) :
    t ∈ (decodeInst S).edges ↔ ∃ kl ∈ dPairs S, (kl.1.val, kl.2.val, dWeight S kl) = t := by
  simp [decodeInst]

theorem decode_listingOK : listingOK (decodeInst S) = true := by
  rw [listingOK_iff]
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨kl, -, rfl⟩ := (mem_decodeEdges t).mp ht
    exact ⟨kl.1.isLt, kl.2.isLt⟩
  · simp only [decodeInst, List.map_map]
    refine List.Nodup.map ?_ (((List.nodup_finRange _).product (List.nodup_finRange _)).filter _)
    intro kl kl' h
    simp only [Function.comp_apply, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem mem_decode_edgeSet (k : Fin (decodeInst S).n₁) (l : Fin (decodeInst S).n₂) :
    (k, l) ∈ Problem.edgeSet (decodeInst S) ↔ GMEdge ((dV1 S).get k) ((dV2 S).get l) := by
  have hmem : (k, l) ∈ Problem.edgeSet (decodeInst S) ↔
      ∃ t ∈ (decodeInst S).edges, t.1 = k.val ∧ t.2.1 = l.val := by
    simp [Problem.edgeSet]
  rw [hmem]
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    obtain ⟨kl, hkl, rfl⟩ := (mem_decodeEdges t).mp ht
    have hkl' : kl = (k, l) := Prod.ext (Fin.ext h1) (Fin.ext h2)
    subst hkl'
    exact (mem_dPairs _ _).mp hkl
  · intro h
    exact ⟨_, (mem_decodeEdges _).mpr ⟨(k, l), (mem_dPairs k l).mpr h, rfl⟩, rfl, rfl⟩

theorem numAt_decode (k : Fin (decodeInst S).n₁) (l : Fin (decodeInst S).n₂)
    (h : GMEdge ((dV1 S).get k) ((dV2 S).get l)) :
    numAt (decodeInst S) k l = dWeight S (k, l) := by
  have hnd := ((listingOK_iff _).mp (decode_listingOK (S := S))).2
  exact numAt_of_mem _ hnd ((mem_decodeEdges _).mpr ⟨(k, l), (mem_dPairs k l).mpr h, rfl⟩)

/-- **The decoder is sound**: the decoded instance is a yes-instance of D-3GMOP exactly when
the presented structure is a yes-instance of `problem`. -/
theorem decode_sound : Problem.IsYes (decodeInst S) ↔ Holds (Fin S.card) := by
  classical
  rw [isYes_iff, and_iff_right decode_listingOK]
  have hE : ∀ k l, (k, l) ∈ Problem.edgeSet (decodeInst S) ↔
      (decV1 k, decV2 l) ∈ (Finset.univ.filter fun p : {a : Fin S.card // GMV1 a} ×
        {a : Fin S.card // GMV2 a} => GMEdge p.1.1 p.2.1) := by
    intro k l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_decode_edgeSet k l
  have hnum : ∀ k l, (k, l) ∈ Problem.edgeSet (decodeInst S) →
      (fun p : {a : Fin S.card // GMV1 a} × {a : Fin S.card // GMV2 a} =>
        wnum p.1.1 p.2.1) (decV1 k, decV2 l) = numAt (decodeInst S) k l := by
    intro k l hkl
    rw [numAt_decode k l ((mem_decode_edgeSet k l).mp hkl), dWeight, dNum_eq]
    rfl
  have key := gYes_iff_of_equiv decV1 decV2 hE
    (num := fun p => numAt (decodeInst S) p.1 p.2)
    (num' := fun p => wnum p.1.1 p.2.1) hnum
    (den := denom (Fin S.card)) (qn := qnum (Fin S.card)) (qd := qden (Fin S.card))
  have hden : (decodeInst S).den = denom (Fin S.card) := dNum_eq _
  have hqn : (decodeInst S).qNum = qnum (Fin S.card) := dNum_eq _
  have hqd : (decodeInst S).qDen = qden (Fin S.card) := dNum_eq _
  rw [hden, hqn, hqd]
  constructor
  · intro h
    exact ⟨inferInstance, by convert key.mp h⟩
  · rintro ⟨_, h⟩
    exact key.mpr (by convert h)

end Decoder

/-- **The decoding** of presented structures into D-3GMOP instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun S i hi => by
    rw [decode, Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact decode_sound
  total := fun _ _ _ => rfl

/-! ### Running the encoder and the decoder -/

/-- A small instance: one node on each side, joined by an edge of weight `1 / 2`, and the
threshold `q = 1 / 2`. -/
def exampleInst : Problem.Instance := ⟨1, 1, [(0, 0, 1)], 2, 1, 2⟩

/-- A presented structure with the same content: element `0` in `V₁(G)`, element `1` in
`V₂(G)`, elements `2` and `3` bit positions with `2` the low one. -/
def examplePres : FinPresentation Spec.L where
  card := 4
  relBool := fun {n} R =>
    match n, R with
    | _, .v1 => fun x => decide (x 0 = 0)
    | _, .v2 => fun x => decide (x 0 = 1)
    | _, .pos => fun x => decide (2 ≤ x 0)
    | _, .le => fun x => decide (2 ≤ x 0 ∧ x 0 ≤ x 1)
    | _, .edge => fun x => decide (x 0 = 0 ∧ x 1 = 1)
    | _, .wbit => fun x => decide (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 2)
    | _, .den => fun x => decide (x 0 = 3)
    | _, .qnum => fun x => decide (x 0 = 2)
    | _, .qden => fun x => decide (x 0 = 3)

section
set_option linter.hashCommand false

#guard relBool exampleInst gmEdge ![v1Pt exampleInst ⟨0, by decide⟩, v2Pt exampleInst ⟨0, by decide⟩]
#guard relBool exampleInst gmDen ![posPt exampleInst ⟨1, lt_of_lt_of_le (by decide) (nodes_le_size _)⟩]
#guard !relBool exampleInst gmDen ![posPt exampleInst ⟨0, lt_of_lt_of_le (by decide) (nodes_le_size _)⟩]
#guard relBool exampleInst gmWbit ![v1Pt exampleInst ⟨0, by decide⟩, v2Pt exampleInst ⟨0, by decide⟩,
  posPt exampleInst ⟨0, lt_of_lt_of_le (by decide) (nodes_le_size _)⟩]
#guard listingOK exampleInst

#guard (decode examplePres).map (fun I => (I.n₁, I.n₂, I.edges, I.den, I.qNum, I.qDen)) ==
  some (1, 1, [(0, 0, 1)], 2, 1, 2)

end

end Spec

/-- **Theorem 3.13** (the hardness half): the decision problem D-3GMOP, on well-formed
structures, is NP-hard. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
