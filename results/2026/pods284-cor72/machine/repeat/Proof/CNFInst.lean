import Proof.Construction
import Proof.Interp
import CslibFrontier.Logics.Propositional.CNF.ModelCount

/-!
# The databases built from a CNF formula

For a formula `φ` and a number `M` of "blocking" facts, `cnfInput φ M` is the bipartite
database with
* `R`-side (values of `x`): three vertices `p_v, n_v, e_v` per variable `v`;
* `T`-side (values of `y`): three vertices `z_v, a_v, b_v` per variable and one vertex `c_j` per
  clause, together with the fact `f = T(0)` and `M` blocking vertices `T(-1), …, T(-M)`;
* edges `p_v z_v, n_v z_v, p_v a_v, e_v a_v, n_v b_v, e_v b_v`, an edge from the vertex of each
  literal of clause `j` to `c_j`, edges from every `R`-vertex to `f`, and edges from the
  exogenous fact `R(0)` to the blocking vertices.

The fact `f` is pivotal for a coalition exactly when the coalition contains no blocking vertex,
contains some `R`-vertex, and is an independent set (`pivot_eq`).
-/

namespace Problem

open Finset Cslib.Logic.PL

/-! ### Vertex values -/

def pv (v : ℕ) : ℚ := ((3 * v + 1 : ℕ) : ℚ)
def nv (v : ℕ) : ℚ := ((3 * v + 2 : ℕ) : ℚ)
def ev (v : ℕ) : ℚ := ((3 * v + 3 : ℕ) : ℚ)
def zv (v : ℕ) : ℚ := ((4 * v + 1 : ℕ) : ℚ)
def av (v : ℕ) : ℚ := ((4 * v + 2 : ℕ) : ℚ)
def bv (v : ℕ) : ℚ := ((4 * v + 3 : ℕ) : ℚ)
def cv (j : ℕ) : ℚ := ((4 * j + 4 : ℕ) : ℚ)
def fbv (i : ℕ) : ℚ := -((i + 1 : ℕ) : ℚ)

/-- The `R`-vertex of a literal. -/
def litVal (l : Literal ℕ) : ℚ := if l.2 then pv l.1 else nv l.1

def xsOf (φ : CNF ℕ) : List ℚ := φ.vars.flatMap fun v => [pv v, nv v, ev v]

def ybOf (φ : CNF ℕ) : List ℚ :=
  φ.vars.flatMap (fun v => [zv v, av v, bv v]) ++ φ.zipIdx.map fun cj => cv cj.2

def fbOf (M : ℕ) : List ℚ := (List.range M).map fbv

def gEdges (φ : CNF ℕ) : List (ℚ × ℚ) :=
  φ.vars.flatMap (fun v =>
      [(pv v, zv v), (nv v, zv v), (pv v, av v), (ev v, av v), (nv v, bv v), (ev v, bv v)]) ++
    φ.zipIdx.flatMap fun cj => cj.1.map fun l => (litVal l, cv cj.2)

def edgesOf (φ : CNF ℕ) (M : ℕ) : List (ℚ × ℚ) :=
  (xsOf φ).map (fun u => (u, 0)) ++ gEdges φ ++ (fbOf M).map fun w => (0, w)

/-- The bipartite input built from `φ`, with `M` blocking vertices. -/
def cnfInput (φ : CNF ℕ) (M : ℕ) : BInput where
  xs := xsOf φ
  x0 := 0
  ys := ybOf φ ++ fbOf M
  yf := 0
  edges := edgesOf φ M

/-! ### Elementary facts about the values -/

theorem cast_pos_of_succ {n : ℕ} (h : 0 < n) : (0 : ℚ) < (n : ℚ) := by exact_mod_cast h

theorem pos_of_mem_xsOf {φ : CNF ℕ} {u : ℚ} (hu : u ∈ xsOf φ) : 0 < u := by
  simp only [xsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
  obtain ⟨v, -, h | h | h⟩ := hu <;> subst h <;> exact cast_pos_of_succ (by omega)

theorem pos_of_mem_ybOf {φ : CNF ℕ} {w : ℚ} (hw : w ∈ ybOf φ) : 0 < w := by
  simp only [ybOf, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hw
  rcases hw with ⟨v, -, h | h | h⟩ | ⟨cj, -, h⟩ <;> subst h <;> exact cast_pos_of_succ (by omega)

theorem neg_of_mem_fbOf {M : ℕ} {w : ℚ} (hw : w ∈ fbOf M) : w < 0 := by
  simp only [fbOf, List.mem_map, List.mem_range] at hw
  obtain ⟨i, -, rfl⟩ := hw
  simp only [fbv, Left.neg_neg_iff]
  exact cast_pos_of_succ (by omega)

theorem litVal_mem_xsOf {φ : CNF ℕ} {l : Literal ℕ} (hl : l.1 ∈ φ.vars) : litVal l ∈ xsOf φ := by
  simp only [xsOf, List.mem_flatMap]
  refine ⟨l.1, hl, ?_⟩
  unfold litVal; split_ifs <;> simp

theorem mem_vars_of_mem {φ : CNF ℕ} {c : Clause ℕ} {l : Literal ℕ} (hc : c ∈ φ) (hl : l ∈ c) :
    l.1 ∈ φ.vars := by
  simp only [CNF.vars, List.mem_map, List.mem_flatten]
  exact ⟨l, ⟨c, hc, hl⟩, rfl⟩

theorem gEdges_mem {φ : CNF ℕ} {e : ℚ × ℚ} (he : e ∈ gEdges φ) :
    e.1 ∈ xsOf φ ∧ e.2 ∈ ybOf φ := by
  simp only [gEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at he
  rcases he with ⟨v, hv, h | h | h | h | h | h⟩ | ⟨cj, hcj, l, hl, rfl⟩
  all_goals try
    (subst h; constructor <;>
        simp only [xsOf, ybOf, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] <;>
        first | exact ⟨v, hv, by simp⟩ | exact Or.inl ⟨v, hv, by simp⟩)
  refine ⟨litVal_mem_xsOf (mem_vars_of_mem (List.fst_mem_of_mem_zipIdx hcj) hl), ?_⟩
  simp only [ybOf, List.mem_append, List.mem_map]
  exact Or.inr ⟨cj, hcj, rfl⟩

/-! ### Membership in coalitions -/

section Pivot

variable {P : Param} (pt : Pattern P.query) (φ : CNF ℕ) (M : ℕ)

theorem cnfInput_x0_not_mem : (cnfInput φ M).x0 ∉ (cnfInput φ M).xs :=
  fun h => (pos_of_mem_xsOf h).ne rfl

theorem cnfInput_valid : ((cnfInput φ M).inst pt).Valid P :=
  (cnfInput φ M).valid P pt (cnfInput_x0_not_mem φ M)

/-- The endogenous facts other than `f`. -/
def others' : Finset Fact :=
  ((xsOf φ).map pt.Rf ++ (ybOf φ ++ fbOf M).map pt.Tf).toFinset

/-- The endogenous `R`- and `T`-facts, without the blocking ones. -/
def baseSet : Finset Fact := ((xsOf φ).map pt.Rf ++ (ybOf φ).map pt.Tf).toFinset

/-- The blocking facts. -/
def blockSet : Finset Fact := ((fbOf M).map pt.Tf).toFinset

theorem endo_toFinset :
    ((cnfInput φ M).inst pt).endo.toFinset = insert (pt.Tf 0) (others' pt φ M) := by
  ext F
  simp only [BInput.inst, cnfInput, others', List.mem_toFinset, List.mem_append, List.mem_map,
    List.mem_cons, Finset.mem_insert]
  constructor
  · rintro (h | ⟨w, hw | hw, rfl⟩)
    · exact Or.inr (Or.inl h)
    · subst hw; exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨w, hw, rfl⟩)
  · rintro (rfl | h | ⟨w, hw, rfl⟩)
    · exact Or.inr ⟨0, Or.inl rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, Or.inr hw, rfl⟩

theorem Tf_zero_not_mem_others' : pt.Tf 0 ∉ others' pt φ M := by
  simp only [others', List.mem_toFinset, List.mem_append, List.mem_map, not_or, not_exists,
    not_and]
  refine ⟨fun u _ h => BInput.Rf_ne_Tf P pt _ _ h, fun w hw h => ?_⟩
  have := pt.Tf_injective h
  subst this
  rcases hw with hw | hw
  · exact (pos_of_mem_ybOf hw).ne rfl
  · exact (neg_of_mem_fbOf hw).ne rfl

theorem erase_fact :
    ((cnfInput φ M).inst pt).endo.toFinset.erase ((cnfInput φ M).inst pt).fact =
      others' pt φ M := by
  rw [endo_toFinset]
  exact Finset.erase_insert (Tf_zero_not_mem_others' pt φ M)

theorem others'_eq : others' pt φ M = baseSet pt φ ∪ blockSet pt M := by
  ext F
  simp [others', baseSet, blockSet]

theorem disjoint_base_block : Disjoint (baseSet pt φ) (blockSet pt M) := by
  rw [Finset.disjoint_left]
  intro F hF hF'
  simp only [baseSet, blockSet, List.mem_toFinset, List.mem_append, List.mem_map] at hF hF'
  obtain ⟨w, hw, rfl⟩ := hF'
  rcases hF with ⟨u, -, h⟩ | ⟨w', hw', h⟩
  · exact BInput.Rf_ne_Tf P pt _ _ h
  · have := pt.Tf_injective h
    subst this
    exact (pos_of_mem_ybOf hw').not_gt (neg_of_mem_fbOf hw)

theorem Rf_mem_exo_iff (u : ℚ) :
    pt.Rf u ∈ ((cnfInput φ M).inst pt).exo.toFinset ↔ u = 0 := by
  simp only [BInput.inst, cnfInput, List.mem_toFinset, List.mem_cons]
  constructor
  · rintro (h | h)
    · exact pt.Rf_injective h
    · obtain ⟨β, hβ, e, -, he⟩ := pt.mem_edgeFacts.1 h
      have hβ' := pt.mem_others.1 hβ
      exact absurd (P.atom_eq_of_rel_eq hβ'.1 pt.ax_mem (congrArg Fact.rel he).symm) hβ'.2.1
  · rintro rfl; exact Or.inl rfl

theorem Tf_not_mem_exo (w : ℚ) : pt.Tf w ∉ ((cnfInput φ M).inst pt).exo.toFinset := by
  simp only [BInput.inst, cnfInput, List.mem_toFinset, List.mem_cons, not_or]
  refine ⟨fun h => BInput.Rf_ne_Tf P pt _ _ h.symm, fun h => ?_⟩
  obtain ⟨β, hβ, e, -, he⟩ := pt.mem_edgeFacts.1 h
  have hβ' := pt.mem_others.1 hβ
  exact absurd (P.atom_eq_of_rel_eq hβ'.1 pt.ay_mem (congrArg Fact.rel he).symm) hβ'.2.2

/-- The pivotality condition. -/
def piv (C : Finset Fact) : Prop :=
  (∀ w ∈ fbOf M, pt.Tf w ∉ C) ∧ (∃ u ∈ xsOf φ, pt.Rf u ∈ C) ∧
    ¬ ∃ e ∈ gEdges φ, pt.Rf e.1 ∈ C ∧ pt.Tf e.2 ∈ C

theorem subset_db {C : Finset Fact} (hC : C ⊆ others' pt φ M) (hf : Bool) :
    (if hf then insert (pt.Tf 0) C else C) ∪ ((cnfInput φ M).inst pt).exo.toFinset ⊆
      (cnfInput φ M).db pt := by
  intro F hF
  simp only [BInput.db, List.mem_toFinset, List.mem_append]
  rcases Finset.mem_union.1 hF with h | h
  · left
    rw [← List.mem_toFinset, endo_toFinset]
    split_ifs at h
    · exact Finset.insert_subset_insert _ hC h
    · exact Finset.mem_insert_of_mem (hC h)
  · exact Or.inr (List.mem_toFinset.1 h)

open Classical in
/-- **Pivotality.** -/
theorem pivot_eq {C : Finset Fact} (hC : C ⊆ others' pt φ M) :
    P.qb (insert (pt.Tf 0) C ∪ ((cnfInput φ M).inst pt).exo.toFinset) -
        P.qb (C ∪ ((cnfInput φ M).inst pt).exo.toFinset) =
      if piv pt φ M C then 1 else 0 := by
  have hf0 : pt.Tf 0 ∉ C := fun h => Tf_zero_not_mem_others' pt φ M (hC h)
  have h1 := (cnfInput φ M).qb_eq P pt (subset_db pt φ M hC true)
    Finset.subset_union_right
  have h2 := (cnfInput φ M).qb_eq P pt (subset_db pt φ M hC false)
    Finset.subset_union_right
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  rw [h1, h2]
  have hR : ∀ u, pt.Rf u = pt.Tf 0 ↔ False := fun u => ⟨BInput.Rf_ne_Tf P pt u 0, False.elim⟩
  have hT : ∀ w, pt.Tf w = pt.Tf 0 ↔ w = 0 := fun w => pt.Tf_injective.eq_iff
  have hedge : ∀ (Pe : ℚ × ℚ → Prop),
      (∃ e ∈ (cnfInput φ M).edges, Pe e) ↔ (∃ u ∈ xsOf φ, Pe (u, 0)) ∨ (∃ e ∈ gEdges φ, Pe e) ∨
        (∃ w ∈ fbOf M, Pe (0, w)) := by
    intro Pe
    simp only [cnfInput, edgesOf, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨e, (⟨u, hu, rfl⟩ | he) | ⟨w, hw, rfl⟩, h⟩
      · exact Or.inl ⟨u, hu, h⟩
      · exact Or.inr (Or.inl ⟨e, he, h⟩)
      · exact Or.inr (Or.inr ⟨w, hw, h⟩)
    · rintro (⟨u, hu, h⟩ | ⟨e, he, h⟩ | ⟨w, hw, h⟩)
      · exact ⟨_, Or.inl (Or.inl ⟨u, hu, rfl⟩), h⟩
      · exact ⟨e, Or.inl (Or.inr he), h⟩
      · exact ⟨_, Or.inr ⟨w, hw, rfl⟩, h⟩
  have hxne : ∀ u ∈ xsOf φ, u ≠ 0 := fun u hu => (pos_of_mem_xsOf hu).ne'
  have hgne : ∀ e ∈ gEdges φ, e.1 ≠ 0 ∧ e.2 ≠ 0 := fun e he =>
    ⟨(pos_of_mem_xsOf (gEdges_mem he).1).ne', (pos_of_mem_ybOf (gEdges_mem he).2).ne'⟩
  have hbne : ∀ w ∈ fbOf M, w ≠ 0 := fun w hw => (neg_of_mem_fbOf hw).ne
  set X := ∃ u ∈ xsOf φ, pt.Rf u ∈ C
  set G := ∃ e ∈ gEdges φ, pt.Rf e.1 ∈ C ∧ pt.Tf e.2 ∈ C
  set B := ∃ w ∈ fbOf M, pt.Tf w ∈ C
  have hA : (∃ e ∈ (cnfInput φ M).edges,
      pt.Rf e.1 ∈ insert (pt.Tf 0) C ∪ ((cnfInput φ M).inst pt).exo.toFinset ∧
        pt.Tf e.2 ∈ insert (pt.Tf 0) C ∪ ((cnfInput φ M).inst pt).exo.toFinset) ↔ X ∨ G ∨ B := by
    simp only [Finset.mem_union, Finset.mem_insert, Rf_mem_exo_iff, Tf_not_mem_exo, or_false,
      hR, false_or, hT]
    rw [hedge]
    refine or_congr ⟨fun ⟨u, hu, h, _⟩ => ⟨u, hu, h.resolve_right (hxne u hu)⟩,
      fun ⟨u, hu, h⟩ => ⟨u, hu, Or.inl h, Or.inl rfl⟩⟩ (or_congr
      ⟨fun ⟨e, he, h1, h2⟩ => ⟨e, he, h1.resolve_right (hgne e he).1,
        h2.resolve_left (hgne e he).2⟩, fun ⟨e, he, h1, h2⟩ => ⟨e, he, Or.inl h1, Or.inr h2⟩⟩
      ⟨fun ⟨w, hw, _, h⟩ => ⟨w, hw, h.resolve_left (hbne w hw)⟩,
        fun ⟨w, hw, h⟩ => ⟨w, hw, Or.inr rfl, Or.inr h⟩⟩)
  have hB : (∃ e ∈ (cnfInput φ M).edges,
      pt.Rf e.1 ∈ C ∪ ((cnfInput φ M).inst pt).exo.toFinset ∧
        pt.Tf e.2 ∈ C ∪ ((cnfInput φ M).inst pt).exo.toFinset) ↔ G ∨ B := by
    simp only [Finset.mem_union, Rf_mem_exo_iff, Tf_not_mem_exo, or_false]
    rw [hedge]
    constructor
    · rintro (⟨u, hu, -, h⟩ | ⟨e, he, h1, h2⟩ | ⟨w, hw, -, h⟩)
      · exact absurd h hf0
      · exact Or.inl ⟨e, he, h1.resolve_right (hgne e he).1, h2⟩
      · exact Or.inr ⟨w, hw, h⟩
    · rintro (⟨e, he, h1, h2⟩ | ⟨w, hw, h⟩)
      · exact Or.inr (Or.inl ⟨e, he, Or.inl h1, h2⟩)
      · exact Or.inr (Or.inr ⟨w, hw, Or.inr rfl, h⟩)
  have hpiv : piv pt φ M C ↔ ¬ B ∧ X ∧ ¬ G := by
    simp only [piv, B, G, X, not_exists, not_and]
  rw [if_congr hA rfl rfl, if_congr hB rfl rfl, if_congr hpiv rfl rfl]
  by_cases hX : X <;> by_cases hG : G <;> by_cases hB' : B <;> simp [hX, hG, hB']

end Pivot

end Problem
