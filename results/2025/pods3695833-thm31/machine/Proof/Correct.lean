import Proof.Reduction
import Proof.Weitzman

open Cslib.Complexity Problem

namespace ProofW

variable (x : IndependentSetInstance)

theorem card_toInst (h : x.graph.distinctVertices.length ≠ 0) :
    (toInst x).card = x.graph.distinctVertices.length := by
  unfold toInst; rw [if_neg h]; simp [Instance.card]

theorem th_toInst (h : x.graph.distinctVertices.length ≠ 0) :
    (toInst x).th = ((x.graph.distinctVertices.length + x.m - 2 : ℕ) : ℚ) := by
  unfold toInst; rw [if_neg h]; simp [Instance.th]

theorem entry_toInst (h : x.graph.distinctVertices.length ≠ 0) {i j : ℕ}
    (hi : i < x.graph.distinctVertices.length) (hj : j < x.graph.distinctVertices.length) :
    (toInst x).entry i j = entryOf x.graph (x.graph.distinctVertices.getD i 0)
      (x.graph.distinctVertices.getD j 0) := by
  unfold toInst; rw [if_neg h]
  simp only [Instance.entry, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

theorem getD_inj {i j : ℕ}
    (hi : i < x.graph.distinctVertices.length) (hj : j < x.graph.distinctVertices.length) :
    x.graph.distinctVertices.getD i 0 = x.graph.distinctVertices.getD j 0 ↔ i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact x.graph.nodup_distinctVertices.getElem_inj_iff

theorem dist_toInst (h : x.graph.distinctVertices.length ≠ 0) (i j : Fin (toInst x).card) :
    (toInst x).dist i j =
      if x.graph.adjBool (x.graph.distinctVertices.getD i 0)
        (x.graph.distinctVertices.getD j 0) then 1 else if i = j then 0 else 2 := by
  have hi : (i : ℕ) < x.graph.distinctVertices.length := card_toInst x h ▸ i.2
  have hj : (j : ℕ) < x.graph.distinctVertices.length := card_toInst x h ▸ j.2
  unfold Instance.dist
  rw [entry_toInst x h hi hj]
  unfold entryOf
  by_cases ha : x.graph.adjBool (x.graph.distinctVertices.getD i 0)
      (x.graph.distinctVertices.getD j 0) = true
  · rw [if_pos ha, if_pos ha]; norm_num
  · rw [if_neg ha, if_neg ha]
    by_cases hij : i = j
    · have : x.graph.distinctVertices.getD i 0 = x.graph.distinctVertices.getD j 0 := by
        rw [hij]
      rw [if_pos this, if_pos hij]; norm_num
    · have : ¬ (x.graph.distinctVertices.getD i 0 = x.graph.distinctVertices.getD j 0) := by
        rw [getD_inj x hi hj]; exact fun h' => hij (Fin.ext h')
      rw [if_neg this, if_neg hij]; norm_num

theorem adjBool_comm (G : Graph) (u v : ℕ) : G.adjBool u v = G.adjBool v u := by
  rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff,
    SimpleGraph.adj_comm]

theorem adjBool_self (G : Graph) (u : ℕ) : G.adjBool u u = false := by
  rw [Graph.adjBool_eq_false_iff]; exact SimpleGraph.irrefl _

theorem dist_self (h : x.graph.distinctVertices.length ≠ 0) (i : Fin (toInst x).card) :
    (toInst x).dist i i = 0 := by
  rw [dist_toInst x h, adjBool_self]; simp

theorem dist_ne (h : x.graph.distinctVertices.length ≠ 0) {i j : Fin (toInst x).card}
    (hij : i ≠ j) : (toInst x).dist i j = 1 ∨ (toInst x).dist i j = 2 := by
  rw [dist_toInst x h]; split_ifs <;> simp_all

theorem dist_comm (h : x.graph.distinctVertices.length ≠ 0) (i j : Fin (toInst x).card) :
    (toInst x).dist i j = (toInst x).dist j i := by
  rw [dist_toInst x h, dist_toInst x h, adjBool_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

theorem isMetric (h : x.graph.distinctVertices.length ≠ 0) : IsMetric (toInst x).dist := by
  have h12 : ∀ i j, i ≠ j → 1 ≤ (toInst x).dist i j ∧ (toInst x).dist i j ≤ 2 := fun i j hij => by
    rcases dist_ne x h hij with e | e <;> rw [e] <;> norm_num
  refine ⟨fun a b => ?_, fun a b => ⟨fun e => ?_, fun e => e ▸ dist_self x h a⟩,
    dist_comm x h, fun a b c => ?_⟩
  · by_cases hab : a = b
    · subst hab; rw [dist_self x h]
    · linarith [h12 a b hab]
  · by_contra hab; linarith [h12 a b hab]
  · by_cases hac : a = c
    · subst hac; rw [dist_self x h]
      by_cases hab : a = b
      · subst hab; rw [dist_self x h]; norm_num
      · linarith [h12 a b hab, h12 b a (Ne.symm hab)]
    by_cases hab : a = b
    · subst hab; rw [dist_self x h]; simp
    by_cases hbc : b = c
    · subst hbc; rw [dist_self x h]; simp
    linarith [h12 a c hac, h12 a b hab, h12 b c hbc]

theorem wellFormed (h : x.graph.distinctVertices.length ≠ 0) : (toInst x).WellFormed := by
  refine ⟨by rw [card_toInst x h]; omega, ?_, ?_, ?_⟩
  · rw [card_toInst x h]
    unfold toInst; rw [if_neg h]
    simp
  · unfold toInst; rw [if_neg h]
    intro row hrow e he
    simp only [List.mem_map] at hrow
    obtain ⟨u, -, rfl⟩ := hrow
    simp only [List.mem_map] at he
    obtain ⟨v, -, rfl⟩ := he
    simp [entryOf]
  · unfold toInst; rw [if_neg h]; simp

theorem indep_iff (h : x.graph.distinctVertices.length ≠ 0) (I : Finset (Fin (toInst x).card)) :
    Indep (toInst x).dist I ↔ ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
      ¬ x.graph.toSimpleGraph.Adj (x.graph.distinctVertices.getD a 0)
        (x.graph.distinctVertices.getD b 0) := by
  unfold Indep
  refine forall₂_congr fun a _ => forall₂_congr fun b _ => imp_congr_right fun hab => ?_
  rw [dist_toInst x h, ← Graph.adjBool_eq_true_iff]
  split_ifs <;> simp_all

theorem exists_indep_iff (h : x.graph.distinctVertices.length ≠ 0) :
    (∃ I : Finset (Fin (toInst x).card), I.card = x.m ∧ Indep (toInst x).dist I) ↔
      x ∈ IndependentSet := by
  rw [mem_IndependentSet_iff]
  set V := x.graph.distinctVertices with hVdef
  set f : Fin (toInst x).card → ℕ := fun i => V.getD i 0 with hf
  have hlt : ∀ i : Fin (toInst x).card, (i : ℕ) < V.length := fun i => card_toInst x h ▸ i.2
  have hinj : Function.Injective f := fun i j e =>
    Fin.ext ((getD_inj x (hlt i) (hlt j)).1 e)
  constructor
  · rintro ⟨I, hI, hind⟩
    rw [indep_iff x h] at hind
    refine ⟨I.image f, fun v hv => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      rw [← Graph.mem_distinctVertices, hf]
      simp only
      rw [List.getD_eq_getElem _ _ (hlt i)]
      exact List.getElem_mem _
    · rw [SimpleGraph.isNIndepSet_iff, Finset.card_image_of_injective _ hinj, hI]
      refine ⟨?_, rfl⟩
      intro u hu v hv huv
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      exact hind a ha b hb (fun e => huv (e ▸ rfl))
  · rintro ⟨S, hSV, hS⟩
    rw [SimpleGraph.isNIndepSet_iff] at hS
    obtain ⟨hSind, hScard⟩ := hS
    have himg : (Finset.univ.filter fun i => f i ∈ S).image f = S := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        have hvV : v ∈ V := Graph.mem_distinctVertices.2 (hSV v hv)
        obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hvV
        refine ⟨⟨k, (card_toInst x h).symm ▸ hk⟩, ?_, ?_⟩
        · simp only [hf]; rw [List.getD_eq_getElem _ _ hk, hkv]; exact hv
        · simp only [hf]; rw [List.getD_eq_getElem _ _ hk, hkv]
    refine ⟨Finset.univ.filter fun i => f i ∈ S, ?_, ?_⟩
    · have := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ hinj] at this
      rw [this, hScard]
    · rw [indep_iff x h]
      intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hSind ha hb (fun e => hab (hinj e))

theorem toInst_mem_iff : x ∈ IndependentSet ↔ IsYes (toInst x) := by
  by_cases h : x.graph.distinctVertices.length = 0
  · have hv : x.graph.vertices.toFinset.card = 0 := by
      rw [← Graph.length_distinctVertices]; exact h
    rw [Finset.card_eq_zero, List.toFinset_eq_empty_iff] at hv
    rw [mem_IndependentSet_iff]
    unfold toInst; rw [if_pos h]
    have hw : ∀ d, weitzman d (Finset.univ :
        Finset (Fin (Instance.card ⟨[[(0, 1)]], (x.m : ℤ), 1⟩))) = 0 :=
      fun d => weitzman_of_card_le d (by rw [Finset.card_univ, Fintype.card_fin]; simp [Instance.card])
    constructor
    · rintro ⟨S, hS, hSn⟩
      have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv' => by
        simpa [hv] using hS v hv'
      rw [SimpleGraph.isNIndepSet_iff, hS0] at hSn
      have hm : x.m = 0 := by simpa using hSn.2.symm
      have hab : ∀ a b : Fin (Instance.card ⟨[[(0, 1)]], (x.m : ℤ), 1⟩), a = b :=
        fun a b => Subsingleton.elim (α := Fin 1) a b
      have hd : ∀ a b : Fin (Instance.card ⟨[[(0, 1)]], (x.m : ℤ), 1⟩),
          Instance.dist _ a b = 0 := by
        intro a b
        have ha : a = ⟨0, by simp [Instance.card]⟩ := hab _ _
        have hb : b = ⟨0, by simp [Instance.card]⟩ := hab _ _
        subst ha hb
        simp [Instance.dist, Instance.entry]
      refine ⟨⟨by simp [Instance.card], by simp [Instance.card], by simp, by norm_num⟩,
        ⟨fun a b => by rw [hd], fun a b => by simp [hd, hab a b], fun a b => by rw [hd, hd],
          fun a b c => by simp [hd]⟩, ?_⟩
      rw [hw]; simp [Instance.th, hm]
    · rintro ⟨-, -, hth⟩
      rw [hw] at hth
      simp [Instance.th] at hth
      exact ⟨∅, by simp, by rw [SimpleGraph.isNIndepSet_iff]; simp [hth]⟩
  · rw [← exists_indep_iff x h, IsYes, and_iff_right (wellFormed x h),
      and_iff_right (isMetric x h), th_toInst x h, ← card_toInst x h]
    exact (key (fun a b hab => dist_ne x h hab) (dist_comm x h)
      (by rw [card_toInst x h]; omega) x.m).symm

end ProofW
