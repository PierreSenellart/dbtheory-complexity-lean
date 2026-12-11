import Proof.Gadget2

/-!
# The gadget of an arc: `2 ^ L` simple walks, labelled by powers of `β`
-/

namespace Proof

open Problem

namespace DB

variable {M0 : ℕ} {βs : List ℕ} {u v L : ℕ} (hβ : βs ≠ []) (hu : NotInt M0 u) (hv : NotInt M0 v)
  (huv : u ≠ v)

variable (M0 u v L) in
/-- The chain fact of layer `ℓ`. -/
def cf (ℓ : ℕ) : Fact := (0, chX M0 u v L ℓ, chX M0 u v L (ℓ + 1))

variable (M0 u v L) in
/-- The chain of the gadget. -/
def chainList : List Fact := pathFacts (List.replicate L 0) (chX M0 u v L)

lemma mem_chainList {f : Fact} : f ∈ chainList M0 u v L ↔ ∃ ℓ < L, f = cf M0 u v L ℓ := by
  rw [chainList, mem_pathFacts, List.length_replicate]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [cf, List.getD_eq_getElem?_getD, hi]⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [cf, List.getD_eq_getElem?_getD, hi]⟩

include hu hv huv in
lemma cf_inj {ℓ ℓ' : ℕ} (hℓ : ℓ < L) (hℓ' : ℓ' < L) (h : cf M0 u v L ℓ = cf M0 u v L ℓ') :
    ℓ = ℓ' := by
  simp only [cf, Prod.mk.injEq, true_and] at h
  exact chX_inj hu hv huv (by omega) (by omega) h.1

lemma chX_zero : chX M0 u v L 0 = u := by simp [chX]

lemma chX_L (hL : 1 ≤ L) : chX M0 u v L L = v := by simp [chX, show L ≠ 0 by omega]

include hu hv huv in
lemma sw_chainList (hL : 1 ≤ L) : SW u (chainList M0 u v L) v := by
  have := sw_pathFacts (ls := List.replicate L 0) (vtx := chX M0 u v L)
    (by simp; omega)
    (fun i j hi hj h => chX_inj hu hv huv (by simpa using hi) (by simpa using hj) h)
  simpa [chainList, chX_zero, chX_L hL] using this

open Classical in
include hβ hu hv huv in
/-- The gadget substitution of the chain. -/
noncomputable def gChain : Gadgets :=
  Gadgets.ofTouch (chainList M0 u v L).toFinset
    (fun f => (Finset.range L).biUnion fun ℓ =>
      if f = cf M0 u v L ℓ then (layer M0 βs u v L ℓ).toFinset else ∅)
    (fun f => {z | ∃ ℓ < L, f = cf M0 u v L ℓ ∧ ∃ b i, b < 2 ∧ 0 < i ∧ i < 2 * βs.length ∧
      z = vY M0 (Nat.pair u v) ℓ b i})
    (by
      intro e he g hg
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_chainList.1 (List.mem_toFinset.1 he)
      simp only [Finset.mem_biUnion, Finset.mem_range] at hg
      obtain ⟨ℓ', hℓ', hg⟩ := hg
      split_ifs at hg with h
      · obtain rfl := cf_inj hu hv huv hℓ hℓ' h
        rw [List.mem_toFinset, layer, List.mem_flatMap] at hg
        obtain ⟨b, hb, hg⟩ := hg
        rw [List.mem_range] at hb
        have := dPath_facts hβ hg
        refine ⟨?_, ?_⟩
        · rcases this.1 with h1 | ⟨i, h1, h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨ℓ, hℓ, rfl, b, i, hb, h1, h2, h3⟩
        · rcases this.2.1 with h1 | ⟨i, h1, h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨ℓ, hℓ, rfl, b, i, hb, h1, h2, h3⟩
      · simp at hg)
    (by
      intro e he e' he'
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_chainList.1 (List.mem_toFinset.1 he')
      exact ⟨fun ⟨_, _, _, _, _, _, _, _, h⟩ => chX_ne_vY (L := L) (ℓ := ℓ) hu hv h,
        fun ⟨_, _, _, _, _, _, _, _, h⟩ => chX_ne_vY (L := L) (ℓ := ℓ + 1) hu hv h⟩)
    (by
      intro e he e' he' x hx hx'
      obtain ⟨ℓ, hℓ, rfl, b, i, -, -, -, rfl⟩ := hx
      obtain ⟨ℓ', hℓ', rfl, b', i', -, -, -, h⟩ := hx'
      simp only [vY_inj] at h
      rw [h.2.1])
    (by
      intro e he g hg
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_chainList.1 (List.mem_toFinset.1 he)
      simp only [Finset.mem_biUnion, Finset.mem_range] at hg
      obtain ⟨ℓ', hℓ', hg⟩ := hg
      split_ifs at hg with h
      · obtain rfl := cf_inj hu hv huv hℓ hℓ' h
        rw [List.mem_toFinset, layer, List.mem_flatMap] at hg
        obtain ⟨b, hb, hg⟩ := hg
        rw [List.mem_range] at hb
        rcases (dPath_facts hβ hg).2.2 with ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩
        · exact Or.inl ⟨ℓ, hℓ, rfl, b, i, hb, h1, h2, h3⟩
        · exact Or.inr (Or.inl ⟨ℓ, hℓ, rfl, b, i, hb, h1, h2, h3⟩)
      · simp at hg)
    (by
      intro e he
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_chainList.1 (List.mem_toFinset.1 he)
      exact fun h => by
        have := chX_inj (L := L) (ℓ := ℓ) (ℓ' := ℓ + 1) hu hv huv (by omega) (by omega) h; omega)

include hβ hu hv huv in
lemma gChain_F {ℓ : ℕ} (hℓ : ℓ < L) :
    (gChain hβ hu hv huv (L := L)).F (cf M0 u v L ℓ) = (layer M0 βs u v L ℓ).toFinset := by
  classical
  ext g
  simp only [gChain, Gadgets.ofTouch, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ℓ', hℓ', hg⟩
    split_ifs at hg with h
    · obtain rfl := cf_inj hu hv huv hℓ hℓ' h; exact hg
    · simp at hg
  · intro hg
    exact ⟨ℓ, hℓ, by simp [hg]⟩

include hβ hu hv huv in
lemma gChain_D : (gChain hβ hu hv huv (L := L)).D = (gadget M0 βs u v L).toFinset := by
  classical
  ext g
  rw [Gadgets.D, Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hg⟩
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_chainList.1 (List.mem_toFinset.1 he)
    rw [gChain_F hβ hu hv huv hℓ, List.mem_toFinset] at hg
    exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨ℓ, List.mem_range.2 hℓ, hg⟩)
  · intro hg
    obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hg)
    rw [List.mem_range] at hℓ
    refine ⟨cf M0 u v L ℓ, List.mem_toFinset.2 (mem_chainList.2 ⟨ℓ, hℓ, rfl⟩), ?_⟩
    rw [gChain_F hβ hu hv huv hℓ]
    exact List.mem_toFinset.2 hg

include hβ hu hv huv in
lemma mem_V_gChain (hL : 1 ≤ L) : u ∈ (gChain hβ hu hv huv (L := L)).V ∧
    v ∈ (gChain hβ hu hv huv (L := L)).V := by
  refine ⟨⟨cf M0 u v L 0, List.mem_toFinset.2 (mem_chainList.2 ⟨0, by omega, rfl⟩),
    Or.inl (by simp [cf, Fact.src, chX_zero])⟩,
    ⟨cf M0 u v L (L - 1), List.mem_toFinset.2 (mem_chainList.2 ⟨L - 1, by omega, rfl⟩),
    Or.inr (by simp [cf, Fact.tgt, show L - 1 + 1 = L by omega, chX_L hL])⟩⟩

include hβ hu hv huv in
/-- **The gadget of an arc with `L` layers has `2 ^ L` simple walks.** -/
theorem card_gadget (hL : 1 ≤ L) :
    (swFin (gadget M0 βs u v L).toFinset u v).card = 2 ^ L := by
  set G := gChain hβ hu hv huv (L := L)
  rw [← gChain_D hβ hu hv huv, G.card_swFin (mem_V_gChain hβ hu hv huv hL).1
    (mem_V_gChain hβ hu hv huv hL).2]
  have hS : G.S = (chainList M0 u v L).toFinset := rfl
  rw [hS, swFin_of_sw (sw_chainList hu hv huv hL), Finset.sum_singleton]
  have : (chainList M0 u v L).map (fun e => (swFin (G.F e) e.src e.tgt).card) =
      List.replicate L 2 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [chainList, length_pathFacts], fun x hx => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_chainList.1 hf
    rw [gChain_F hβ hu hv huv hℓ]
    simp only [cf, Fact.src, Fact.tgt]
    rw [swFin_layer hβ hu hv huv hℓ, Finset.card_pair (dPath_ne hβ hu hv huv)]
  rw [this, List.prod_replicate]

include hβ hu hv huv in
/-- **The simple walks of the gadget are labelled by powers of `β`.** -/
theorem lab_gadget (hL : 1 ≤ L) {Q : List Fact} (hQ : Q ∈ swFin (gadget M0 βs u v L).toFinset u v) :
    lab Q = wpow (lsB βs) L := by
  set G := gChain hβ hu hv huv (L := L)
  rw [← gChain_D hβ hu hv huv, mem_swFin] at hQ
  obtain ⟨zs, hdec, hsk, rfl⟩ := G.dec_exists (mem_V_gChain hβ hu hv huv hL).1
    (mem_V_gChain hβ hu hv huv hL).2 Q.length _ le_rfl hQ
  have hS : G.S = (chainList M0 u v L).toFinset := rfl
  have hsk' := mem_swFin.2 hsk
  rw [hS, swFin_of_sw (sw_chainList hu hv huv hL), Finset.mem_singleton] at hsk'
  rw [lab_flatten, List.map_map]
  have : zs.map (lab ∘ Prod.snd) = List.replicate L (lsB βs) := by
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, ← List.length_map (f := Prod.fst), hsk']; simp [chainList,
      length_pathFacts], fun x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have hz1 : z.1 ∈ chainList M0 u v L := hsk' ▸ List.mem_map.2 ⟨z, hz, rfl⟩
    obtain ⟨ℓ, hℓ, he⟩ := mem_chainList.1 hz1
    have hw := mem_swFin.2 (hdec z hz).2
    rw [he, gChain_F hβ hu hv huv hℓ] at hw
    simp only [cf, Fact.src, Fact.tgt] at hw
    rw [swFin_layer hβ hu hv huv hℓ, Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Function.comp]
    rcases hw with hw | hw <;> rw [hw] <;> exact rel_pathFacts _ _
  rw [this]
  rfl

/-- The facts of the gadget. -/
theorem gadget_facts {g : Fact} (hg : g ∈ gadget M0 βs u v L) :
    (g.src = u ∨ g.src ∈ Igad M0 βs u v L) ∧ (g.tgt = v ∨ g.tgt ∈ Igad M0 βs u v L) ∧
      (g.src ∈ Igad M0 βs u v L ∨ g.tgt ∈ Igad M0 βs u v L) ∧ g.rel ∈ βs := by
  obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.1 hg
  rw [List.mem_range] at hℓ
  obtain ⟨b, hb, hg⟩ := List.mem_flatMap.1 hg
  rw [List.mem_range] at hb
  have hβ : βs ≠ [] := by
    rintro rfl
    simp [dPath, pathFacts, lsB] at hg
  have h := dPath_facts hβ hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h.1 with h1 | ⟨i, h1, h2, h3⟩
    · rw [h1]
      by_cases h0 : ℓ = 0
      · left; simp [chX, h0]
      · right; left; exact ⟨ℓ, by omega, hℓ, by simp [chX, h0, show ℓ ≠ L by omega]⟩
    · exact Or.inr (Or.inr ⟨ℓ, b, i, hℓ, hb, h1, h2, h3⟩)
  · rcases h.2.1 with h1 | ⟨i, h1, h2, h3⟩
    · rw [h1]
      by_cases hL' : ℓ + 1 = L
      · left; simp [chX, ← hL']
      · right; left; exact ⟨ℓ + 1, by omega, by omega, by simp [chX, hL']⟩
    · exact Or.inr (Or.inr ⟨ℓ, b, i, hℓ, hb, h1, h2, h3⟩)
  · rcases h.2.2 with ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩
    · exact Or.inl (Or.inr ⟨ℓ, b, i, hℓ, hb, h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨ℓ, b, i, hℓ, hb, h1, h2, h3⟩)
  · rw [mem_dPath] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    simp only [Fact.rel, lsB]

    have hi' : i < (βs ++ βs).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hi']
    have := List.getElem_mem hi'
    rw [List.mem_append, or_self] at this
    exact this

end DB

end Proof
