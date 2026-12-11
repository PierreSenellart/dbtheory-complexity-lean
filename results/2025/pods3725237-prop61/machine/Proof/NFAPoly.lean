import Proof.NFA
import Spec
import CslibFrontier.Tactic.PolyTime

/-! # Well-formedness and polynomial-time certificates of the NFA combinators -/

namespace Proof

open Problem Turing.MultiTapeTM

attribute [fun_prop] Spec.encNFA_mk_polyTime Spec.encNFA_numStates_polyTime
  Spec.encNFA_transitions_polyTime Spec.encNFA_initial_polyTime Spec.encNFA_final_polyTime
  Spec.encInstance_mk_polyTime

@[fun_prop] theorem chain_polyTime :
    ComputableInPolyTime chain (encList (encList encNat)) Spec.encNFA := by
  unfold chain; polytime

@[fun_prop] theorem loopThen_polyTime :
    ComputableInPolyTime (fun p : List ℕ × ℕ => loopThen p.1 p.2)
      (encPair (encList encNat) encNat) Spec.encNFA := by
  unfold loopThen
  refine Spec.encNFA_mk_polyTime ?_ ?_ ?_ ?_ <;> polytime

@[fun_prop] theorem union_polyTime :
    ComputableInPolyTime union (encList Spec.encNFA) Spec.encNFA := by
  unfold union; polytime

@[fun_prop] theorem concat_polyTime :
    ComputableInPolyTime (fun p : NFAData × NFAData => concat p.1 p.2)
      (encPair Spec.encNFA Spec.encNFA) Spec.encNFA := by
  unfold concat; polytime

@[fun_prop] theorem plus_polyTime :
    ComputableInPolyTime plus Spec.encNFA Spec.encNFA := by
  unfold plus; polytime

variable {k : ℕ}

theorem chain_wf (pat : List (List ℕ)) (h : ∀ S ∈ pat, ∀ a ∈ S, a < k) :
    (chain pat).WellFormed k := by
  refine ⟨fun t ht => ?_, by simp [chain], by simp [chain]⟩
  obtain ⟨s, a, s'⟩ := t
  obtain ⟨hs, ha, rfl⟩ := (mem_chain_transitions pat s a s').1 ht
  exact ⟨by simp [chain]; omega, h _ (List.getElem_mem hs) a ha, by simp [chain]; omega⟩

theorem loopThen_wf (S : List ℕ) (a : ℕ) (hS : ∀ c ∈ S, c < k) (ha : a < k) :
    (loopThen S a).WellFormed k := by
  refine ⟨fun t ht => ?_, by simp [loopThen], by simp [loopThen]⟩
  obtain ⟨s, c, s'⟩ := t
  obtain ⟨rfl, ⟨hc, rfl⟩ | ⟨rfl, rfl⟩⟩ := (loopThen_trans S a s c s').1 ht
  · exact ⟨by simp [loopThen], hS c hc, by simp [loopThen]⟩
  · exact ⟨by simp [loopThen], ha, by simp [loopThen]⟩

theorem le_sum_of_mem {l : List NFAData} {A : NFAData} (h : A ∈ l) :
    A.numStates ≤ (l.map NFAData.numStates).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem lt_mul_of_lt {s n i m S : ℕ} (hs : s < n) (hn : n ≤ S) (hi : i < m) :
    s * m + i < S * m := by
  have : (s + 1) * m ≤ S * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem union_wf (As : List NFAData) (h : ∀ A ∈ As, A.WellFormed k) :
    (union As).WellFormed k := by
  refine ⟨fun t ht => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [union, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨⟨B, i⟩, hB, t', ht', rfl⟩ := ht
    obtain ⟨hi, rfl⟩ := mem_zipIdx'.1 hB
    obtain ⟨h1, h2, h3⟩ := (h _ (List.getElem_mem hi)).1 t' ht'
    exact ⟨lt_mul_of_lt h1 (le_sum_of_mem (List.getElem_mem hi)) hi, h2,
      lt_mul_of_lt h3 (le_sum_of_mem (List.getElem_mem hi)) hi⟩
  · simp only [union, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨⟨B, i⟩, hB, q', hq', rfl⟩ := hq
    obtain ⟨hi, rfl⟩ := mem_zipIdx'.1 hB
    exact lt_mul_of_lt ((h _ (List.getElem_mem hi)).2.1 q' hq')
      (le_sum_of_mem (List.getElem_mem hi)) hi
  · simp only [union, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨⟨B, i⟩, hB, q', hq', rfl⟩ := hq
    obtain ⟨hi, rfl⟩ := mem_zipIdx'.1 hB
    exact lt_mul_of_lt ((h _ (List.getElem_mem hi)).2.2 q' hq')
      (le_sum_of_mem (List.getElem_mem hi)) hi

theorem concat_wf (A B : NFAData) (hA : A.WellFormed k) (hB : B.WellFormed k) :
    (concat A B).WellFormed k := by
  refine ⟨fun t ht => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [concat, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at ht
    rcases ht with (⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩) | ⟨t', ⟨ht', -⟩, i, hi, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hA.1 t' ht'
      exact ⟨by simp [concat]; omega, h2, by simp [concat]; omega⟩
    · obtain ⟨h1, h2, h3⟩ := hB.1 t' ht'
      exact ⟨by simp [concat]; omega, h2, by simp [concat]; omega⟩
    · obtain ⟨h1, h2, h3⟩ := hA.1 t' ht'
      have := hB.2.1 i hi
      exact ⟨by simp [concat]; omega, h2, by simp [concat]; omega⟩
  · simp only [concat, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    have := hA.2.1 q' hq'
    simp [concat]; omega
  · simp only [concat, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    have := hB.2.2 q' hq'
    simp [concat]; omega

theorem plus_wf (A : NFAData) (hA : A.WellFormed k) : (plus A).WellFormed k := by
  refine ⟨fun t ht => ?_, hA.2.1, hA.2.2⟩
  simp only [plus, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map] at ht
  rcases ht with ht | ⟨t', ⟨ht', -⟩, i, hi, rfl⟩
  · exact hA.1 t ht
  · obtain ⟨h1, h2, -⟩ := hA.1 t' ht'
    exact ⟨h1, h2, hA.2.1 i hi⟩

end Proof
