import Proof.Net

/-! # Cuts of the integral network and cuts of the instance -/

open Finset Cslib.Algorithms.Lean.MaxFlow

namespace MNMF
open Problem

variable {I : Instance} {hW : WellFormed I} {K : ℕ} {P : Fin I.edges.length → Prop}
  [DecidablePred P]

/-- The nodes of the instance in a vertex set of the network. -/
def SS (S' : Finset (VV I)) : Finset ℕ :=
  (univ.filter (fun x : Fin I.numNodes => Sum.inl x ∈ S')).image Fin.val

theorem mem_SS {S' : Finset (VV I)} {v : ℕ} :
    v ∈ SS S' ↔ ∃ h : v < I.numNodes, Sum.inl ⟨v, h⟩ ∈ S' := by
  simp only [SS, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨⟨v, h⟩, hx, rfl⟩

/-- An arc of the midpoint of edge `i` crossing `S'`. -/
def arc (hW : WellFormed I) (S' : Finset (VV I)) (i : Fin I.edges.length) : VV I × VV I :=
  if Sum.inr i ∈ S' then (Sum.inr i, Sum.inl ⟨_, tgt_lt hW i⟩)
  else (Sum.inl ⟨_, src_lt hW i⟩, Sum.inr i)

theorem sum_capK_le_cutCapacity (S' : Finset (VV I)) (T : Finset (Fin I.edges.length))
    (hT : ∀ i ∈ T, (I.edges.get i).1 ∈ SS S' ∧ (I.edges.get i).2.1 ∉ SS S') :
    ∑ i ∈ T, capK I K P i ≤ (net I hW K P).cutCapacity S' := by
  have hinj : Set.InjOn (arc hW S') T := by
    intro i _ j _ h
    simp only [arc] at h
    split_ifs at h <;> simp_all [Prod.ext_iff]
  have hcap : ∀ i ∈ T, (net I hW K P).cap (arc hW S' i).1 (arc hW S' i).2 = capK I K P i := by
    intro i _; simp only [arc]; split_ifs <;> simp [net]
  calc ∑ i ∈ T, capK I K P i
      = ∑ i ∈ T, (net I hW K P).cap (arc hW S' i).1 (arc hW S' i).2 := (sum_congr rfl hcap).symm
    _ = ∑ p ∈ T.image (arc hW S'), (net I hW K P).cap p.1 p.2 := (sum_image (f := fun p => (net I hW K P).cap p.1 p.2) hinj).symm
    _ ≤ ∑ p ∈ S' ×ˢ (univ \ S'), (net I hW K P).cap p.1 p.2 := by
        apply sum_le_sum_of_subset
        intro p hp
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
        obtain ⟨h1, h2⟩ := hT i hi
        simp only [arc]
        split_ifs with h
        · simp only [mem_product, h, mem_sdiff, mem_univ, true_and]
          exact fun hc => h2 (mem_SS.2 ⟨_, hc⟩)
        · simp only [mem_product, h, mem_sdiff, mem_univ, not_false_eq_true, and_true]
          obtain ⟨_, hx⟩ := mem_SS.1 h1; exact hx
    _ = (net I hW K P).cutCapacity S' := by rw [Network.cutCapacity, sum_product]

theorem source_mem_SS {S' : Finset (VV I)} (hS' : (net I hW K P).IsCut S') :
    I.source ∈ SS S' := mem_SS.2 ⟨hW.1, hS'.1⟩

theorem sink_not_mem_SS {S' : Finset (VV I)} (hS' : (net I hW K P).IsCut S') :
    I.sink ∉ SS S' := fun h => by
  obtain ⟨_, hx⟩ := mem_SS.1 h; exact hS'.2 hx

/-- Every cut of the network restricted to the support of a flow `h` has capacity at least the
value of `h`, provided `K` exceeds this value. -/
theorem value_le_cutCapacity_of_support {h : Flow I} (hh : IsFlow I h)
    (hsupp : ∀ i, 0 < h i → P i) (hK : value I h < K) {S' : Finset (VV I)}
    (hS' : (net I hW K P).IsCut S') :
    value I h ≤ ((net I hW K P).cutCapacity S' : ℝ) := by
  classical
  set T := univ.filter (fun i => (I.edges.get i).1 ∈ SS S' ∧ (I.edges.get i).2.1 ∉ SS S' ∧ P i)
    with hTdef
  have hT := sum_capK_le_cutCapacity (hW := hW) (K := K) (P := P) S' T
    (fun i hi => by simp only [hTdef, mem_filter, mem_univ, true_and] at hi; exact ⟨hi.1, hi.2.1⟩)
  by_cases hinf : ∃ i ∈ T, (I.edges.get i).2.2 = none
  · obtain ⟨i, hi, hn⟩ := hinf
    have hc : capK I K P i = K := by
      simp only [hTdef, mem_filter, mem_univ, true_and] at hi; simp only [capK, hi.2.2, ↓reduceIte, hn, Option.getD_none]
    have h1 : K ≤ (net I hW K P).cutCapacity S' :=
      calc K = capK I K P i := hc.symm
        _ ≤ ∑ j ∈ T, capK I K P j := single_le_sum (f := fun j => capK I K P j)
            (fun _ _ => Nat.zero_le _) hi
        _ ≤ _ := hT
    have : (K : ℝ) ≤ (net I hW K P).cutCapacity S' := by exact_mod_cast h1
    linarith
  · push Not at hinf
    refine (weak_duality hW hh (source_mem_SS hS') (sink_not_mem_SS hS')).trans ?_
    calc (∑ i, if (I.edges.get i).1 ∈ SS S' ∧ (I.edges.get i).2.1 ∉ SS S' then h i else 0)
        ≤ ∑ i, if i ∈ T then (capK I K P i : ℝ) else 0 := sum_le_sum fun i _ => ?_
      _ = ((∑ i ∈ T, capK I K P i : ℕ) : ℝ) := by
          rw [Nat.cast_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter]
      _ ≤ _ := by exact_mod_cast hT
    have hi0 := hh.1 i
    split_ifs with hc hiT hiT
    · obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.1 (hinf i hiT)
      have hP : P i := by simp only [hTdef, mem_filter, mem_univ, true_and] at hiT; exact hiT.2.2
      simp only [capK, hP, ite_true, hc', Option.getD_some]
      exact hh.2.1 i c hc'
    · have hP : ¬ P i := fun hP => hiT (by
        simp only [List.get_eq_getElem] at hc; simp [hTdef, hc.1, hc.2, hP])
      have : ¬ 0 < h i := fun hpos => hP (hsupp i hpos)
      linarith
    · positivity
    · exact le_rfl

/-- A cut of small capacity in the full network gives a cut of the instance with no infinite
edge leaving it, whose capacity is at most that of the network cut. -/
theorem cut_of_small {S' : Finset (VV I)}
    (hsmall : (net I hW K (fun _ => True)).cutCapacity S' < K) :
    (∀ i, (I.edges.get i).1 ∈ SS S' → (I.edges.get i).2.1 ∉ SS S' →
      (I.edges.get i).2.2.isSome) ∧
    (∑ i, if (I.edges.get i).1 ∈ SS S' ∧ (I.edges.get i).2.1 ∉ SS S' then
      (I.edges.get i).2.2.getD 0 else 0) ≤ (net I hW K (fun _ => True)).cutCapacity S' := by
  classical
  have ha : ∀ i, (I.edges.get i).1 ∈ SS S' → (I.edges.get i).2.1 ∉ SS S' →
      (I.edges.get i).2.2.isSome := by
    intro i h1 h2
    by_contra hn
    have hn' : (I.edges.get i).2.2 = none := by simpa using hn
    have := sum_capK_le_cutCapacity (hW := hW) (K := K) (P := fun _ => True) S' {i}
      (fun j hj => by rw [mem_singleton.1 hj]; exact ⟨h1, h2⟩)
    simp only [List.get_eq_getElem] at hn'
    simp [capK, hn'] at this
    omega
  refine ⟨ha, ?_⟩
  set T := univ.filter (fun i => (I.edges.get i).1 ∈ SS S' ∧ (I.edges.get i).2.1 ∉ SS S')
    with hTdef
  have hT := sum_capK_le_cutCapacity (hW := hW) (K := K) (P := fun _ => True) S' T
    (fun i hi => by simpa [hTdef] using hi)
  refine le_trans (le_of_eq ?_) hT
  rw [← Finset.sum_filter]
  refine sum_congr rfl fun i hi => ?_
  simp only [hTdef, mem_filter, mem_univ, true_and] at hi
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (ha i hi.1 hi.2)
  simp only [List.get_eq_getElem] at hc
  simp [capK, hc]

end MNMF
