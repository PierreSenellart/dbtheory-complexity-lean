import Proof.Comb
import DescriptiveComplexity.Problems.CliqueFamily.Pendant

/-!
# Hypergraphs given by functions, and the hypergraph of a graph

`MCSProof.card_MISL_eq` turns the list-level maximal independent sets of
`Proof.Comb` into maximal independent sets `U : V → Bool` of a hypergraph whose
vertex set `V` is enumerated by a duplicate-free list.

The hypergraph of a graph `G` on `A` (`MCSProof.gEdges`) has the vertices
`(w, false)`, `(w, true)` for `w ∈ A` and an extra vertex `none`; its hyperedges
are `{none}` and, for each pair `(u, v)`, `{(u, false), (v, false)}` together
with `(u, true)` when `u = v` or `u` is not adjacent to `v`. Its maximal
independent sets are in bijection with the independent sets of `G`
(`MCSProof.card_MISF_eq`).
-/

namespace MCSProof

open List

section Translate

variable {V : Type} [DecidableEq V] (vs : List V) (edges : List (V → Bool))

/-- Independence of a set of vertices `U`: it contains no hyperedge. -/
def IndepF (U : V → Bool) : Prop := ∀ e ∈ edges, ¬ ∀ x, e x ≤ U x

/-- Maximal independence. -/
def MISF (U : V → Bool) : Prop :=
  IndepF edges U ∧ ∀ x, U x = false → ¬ IndepF edges (Function.update U x true)

variable {vs edges}

theorem forall₂_map_le (hall : ∀ x, x ∈ vs) (e U : V → Bool) :
    Forall₂ (· ≤ ·) (vs.map e) (vs.map U) ↔ ∀ x, e x ≤ U x := by
  rw [forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]
  exact ⟨fun h x => h x (hall x), fun h x _ => h x⟩

theorem indepL_map (hall : ∀ x, x ∈ vs) (U : V → Bool) :
    IndepL (edges.map fun e => vs.map e) (vs.map U) ↔ IndepF edges U := by
  simp only [IndepL, IndepF, mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    forall₂_map_le hall]

theorem map_set_eq (hnd : vs.Nodup) (U : V → Bool) (a : ℕ) (ha : a < vs.length) (b : Bool) :
    (vs.map U).set a b = vs.map (Function.update U vs[a] b) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [getElem_set]
  simp only [getElem_map, Function.update_apply]
  have : vs[i]'(by simpa using h2) = vs[a] ↔ a = i := by
    rw [hnd.getElem_inj_iff]; exact eq_comm
  by_cases hai : a = i
  · simp [hai]
  · simp [hai, this]

theorem misl_map_iff (hnd : vs.Nodup) (hall : ∀ x, x ∈ vs) (U : V → Bool) :
    MISL vs.length (edges.map fun e => vs.map e) (vs.map U) ↔ MISF edges U := by
  unfold MISL MISF
  simp only [length_map, true_and, indepL_map hall]
  refine and_congr Iff.rfl ⟨fun h x hx => ?_, fun h a ha hfa => ?_⟩
  · have hi : vs.idxOf x < vs.length := idxOf_lt_length_iff.mpr (hall x)
    have := h (vs.idxOf x) (by simpa using hi) (by simpa [getElem_idxOf] using hx)
    rwa [map_set_eq hnd U _ hi, indepL_map hall, getElem_idxOf] at this
  · have ha' : a < vs.length := by simpa using ha
    rw [map_set_eq hnd U _ ha', indepL_map hall]
    exact h _ (by simpa using hfa)

/-- The number of list-level maximal independent sets is the number of
function-level ones. -/
theorem card_MISL_eq (hnd : vs.Nodup) (hall : ∀ x, x ∈ vs) :
    Nat.card {u // MISL vs.length (edges.map fun e => vs.map e) u} =
      Nat.card {U : V → Bool // MISF edges U} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun U => ⟨vs.map U.1, (misl_map_iff hnd hall _).mpr U.2⟩)
    ⟨fun U U' h => ?_, fun u => ?_⟩)
  · have h' : vs.map U.1 = vs.map U'.1 := congrArg Subtype.val h
    refine Subtype.ext (funext fun x => ?_)
    have hi : vs.idxOf x < vs.length := idxOf_lt_length_iff.mpr (hall x)
    have := congrArg (fun l => l[vs.idxOf x]?) h'
    simpa [hi, getElem_idxOf] using this
  · obtain ⟨u, hu⟩ := u
    let U : V → Bool := fun x => u.getD (vs.idxOf x) false
    have hmap : vs.map U = u := by
      refine List.ext_getElem (by simp [hu.1]) fun i h1 h2 => ?_
      simp only [getElem_map, U]
      simp only [length_map] at h1
      rw [hnd.idxOf_getElem]
      simp [h2]
    refine ⟨⟨U, (misl_map_iff hnd hall U).mp (hmap ▸ hu)⟩, Subtype.ext hmap⟩

end Translate

/-! ### The hypergraph of a graph -/

section Graph

open Classical

variable {A : Type} [DecidableEq A] (Adj : A → A → Prop)

/-- The hyperedge of the pair `(u, v)`. -/
noncomputable def euv (u v : A) : Option (A × Bool) → Bool
  | none => false
  | some (w, false) => decide (w = u ∨ w = v)
  | some (w, true) => decide (w = u ∧ (u = v ∨ ¬ Adj u v))

/-- The hyperedge `{none}`. -/
def ez : Option (A × Bool) → Bool
  | none => true
  | some _ => false

/-- The hyperedges of the hypergraph of the graph, for an enumeration of the
pairs of vertices. -/
noncomputable def gEdges (pairs : List (A × A)) : List (Option (A × Bool) → Bool) :=
  ez :: pairs.map fun p => euv Adj p.1 p.2

/-- The maximal independent set of the hypergraph of an independent set. -/
noncomputable def ofIndep (W : A → Prop) : Option (A × Bool) → Bool
  | none => false
  | some (w, b) => decide (W w) != b

variable {Adj}

theorem euv_le_iff (u v : A) (U : Option (A × Bool) → Bool) :
    (∀ x, euv Adj u v x ≤ U x) ↔
      U (some (u, false)) = true ∧ U (some (v, false)) = true ∧
        ((u = v ∨ ¬ Adj u v) → U (some (u, true)) = true) := by
  constructor
  · intro h
    have h1 := h (some (u, false))
    have h2 := h (some (v, false))
    have h3 := h (some (u, true))
    simp only [euv, true_or, or_true, true_and, decide_true] at h1 h2 h3
    refine ⟨?_, ?_, fun hc => ?_⟩
    · revert h1; cases U (some (u, false)) <;> decide
    · revert h2; cases U (some (v, false)) <;> decide
    · rw [decide_eq_true hc] at h3
      revert h3; cases U (some (u, true)) <;> decide
  · rintro ⟨h1, h2, h3⟩ x
    rcases x with _ | ⟨w, _ | _⟩
    · exact Bool.false_le _
    · simp only [euv]
      by_cases hw : w = u ∨ w = v
      · rcases hw with rfl | rfl
        · rw [h1]; exact Bool.le_true _
        · rw [h2]; exact Bool.le_true _
      · rw [decide_eq_false hw]; exact Bool.false_le _
    · simp only [euv]
      by_cases hw : w = u ∧ (u = v ∨ ¬ Adj u v)
      · obtain ⟨rfl, hc⟩ := hw
        rw [h3 hc]; exact Bool.le_true _
      · rw [decide_eq_false hw]; exact Bool.false_le _

theorem ez_le_iff (U : Option (A × Bool) → Bool) : (∀ x, ez x ≤ U x) ↔ U none = true := by
  constructor
  · intro h
    have := h none
    simp only [ez] at this
    revert this; cases U none <;> decide
  · intro h x
    rcases x with _ | _
    · rw [h]; exact le_rfl
    · exact Bool.false_le _

variable {pairs : List (A × A)} (hpairs : ∀ p, p ∈ pairs)
include hpairs

theorem indepF_gEdges_iff (U : Option (A × Bool) → Bool) :
    IndepF (gEdges Adj pairs) U ↔ U none = false ∧
      (∀ u, ¬ (U (some (u, false)) = true ∧ U (some (u, true)) = true)) ∧
      (∀ u v, u ≠ v → Adj u v → ¬ (U (some (u, false)) = true ∧ U (some (v, false)) = true)) := by
  unfold IndepF gEdges
  constructor
  · intro h
    have h0 := h ez mem_cons_self
    have hp : ∀ u v, ¬ ∀ x, euv Adj u v x ≤ U x := fun u v =>
      h _ (mem_cons_of_mem _ (mem_map.mpr ⟨(u, v), hpairs _, rfl⟩))
    rw [ez_le_iff] at h0
    refine ⟨by simpa using h0, fun u hu => hp u u ((euv_le_iff u u U).mpr ⟨hu.1, hu.1, fun _ => hu.2⟩),
      fun u v huv hadj huv' => hp u v ((euv_le_iff u v U).mpr
        ⟨huv'.1, huv'.2, fun hc => (hc.resolve_left huv hadj).elim⟩)⟩
  · rintro ⟨h0, h1, h2⟩ e he hc
    rcases mem_cons.mp he with rfl | he
    · rw [ez_le_iff] at hc; simp [h0] at hc
    · obtain ⟨p, -, rfl⟩ := mem_map.mp he
      obtain ⟨hu, hv, hc'⟩ := (euv_le_iff _ _ U).mp hc
      by_cases huv : p.1 = p.2
      · exact h1 p.1 ⟨hu, hc' (Or.inl huv)⟩
      · by_cases hadj : Adj p.1 p.2
        · exact h2 p.1 p.2 huv hadj ⟨hu, hv⟩
        · exact h1 p.1 ⟨hu, hc' (Or.inr hadj)⟩

theorem misF_gEdges_iff (U : Option (A × Bool) → Bool) :
    MISF (gEdges Adj pairs) U ↔ ∃ W, DescriptiveComplexity.IndepSet Adj W ∧ U = ofIndep W := by
  rw [MISF, indepF_gEdges_iff hpairs]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hmax⟩
    -- exactly one of the two copies of each vertex
    have hone : ∀ w, U (some (w, true)) = !U (some (w, false)) := by
      intro w
      cases hf : U (some (w, false)) <;> cases ht : U (some (w, true))
      · exfalso
        apply hmax (some (w, true)) ht
        rw [indepF_gEdges_iff hpairs]
        refine ⟨by simp [h0], fun u hu => ?_, fun u v huv hadj hc => ?_⟩
        · by_cases hw : u = w
          · subst hw; simp [Function.update_apply, hf] at hu
          · simp [Function.update_apply, hw] at hu
            exact h1 u hu
        · simp [Function.update_apply] at hc
          exact h2 u v huv hadj hc
      · rfl
      · rfl
      · exact absurd ⟨hf, ht⟩ (h1 w)
    refine ⟨fun w => U (some (w, false)) = true, fun x y hx hy hxy hadj => h2 x y hxy hadj ⟨hx, hy⟩,
      funext fun x => ?_⟩
    rcases x with _ | ⟨w, _ | _⟩
    · simp [ofIndep, h0]
    · simp [ofIndep]
    · simp [ofIndep, hone]
  · rintro ⟨W, hW, rfl⟩
    refine ⟨⟨rfl, fun u => ?_, fun u v huv hadj hc => ?_⟩, fun x hx hi => ?_⟩
    · by_cases h : W u <;> simp [ofIndep, h]
    · simp [ofIndep] at hc
      exact hW u v hc.1 hc.2 huv hadj
    · rw [indepF_gEdges_iff hpairs] at hi
      obtain ⟨h0, h1, _⟩ := hi
      rcases x with _ | ⟨w, b⟩
      · simp at h0
      · apply h1 w
        by_cases h : W w <;> cases b <;> simp_all [ofIndep, Function.update_apply]

/-- **The maximal independent sets of the hypergraph of a graph are in bijection
with the independent sets of the graph.** -/
theorem card_MISF_eq :
    Nat.card {U // MISF (gEdges Adj pairs) U} =
      Nat.card {W : A → Prop // DescriptiveComplexity.IndepSet Adj W} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun W => ⟨ofIndep W.1, (misF_gEdges_iff hpairs _).mpr ⟨W.1, W.2, rfl⟩⟩)
    ⟨fun W W' h => ?_, fun U => ?_⟩)
  · have h' := congrArg Subtype.val h
    refine Subtype.ext (funext fun w => propext ?_)
    have := congrFun h' (some (w, false))
    simpa [ofIndep] using this
  · obtain ⟨W, hW, hU⟩ := (misF_gEdges_iff hpairs U.1).mp U.2
    exact ⟨⟨W, hW⟩, Subtype.ext hU.symm⟩

end Graph

end MCSProof
