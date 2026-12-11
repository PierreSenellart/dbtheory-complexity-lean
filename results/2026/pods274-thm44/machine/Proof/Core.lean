import Proof.Reduction

/-!
# The combinatorial core of the reduction

The reduced instance is a yes-instance exactly when there are a set `U₁` of vertices and a set
`U₂` of edge codes with `|U₁| + |U₂| ≤ θ` and at least `τ` incidences `(u, c)` with `u ∈ U₁` and
`c ∈ U₂` (`CoreYes`). This file shows that `CoreYes G k` holds exactly when `G` has a `k`-clique.
-/

open Cslib.Complexity

namespace Proof

/-! ### Codes of edges -/

theorem code_comm (x y : ℕ) : code (x, y) = code (y, x) := by
  simp [code, max_comm, min_comm]

theorem code_eq_of_le {x y : ℕ} (h : x ≤ y) : code (x, y) = y * y + x := by
  simp [code, max_eq_right h, min_eq_left h]

theorem code_inj_aux {M m M' m' : ℕ} (hm : m ≤ M) (hm' : m' ≤ M')
    (h : M * M + m = M' * M' + m') : M = M' ∧ m = m' := by
  have hM : M = M' := by
    rcases lt_trichotomy M M' with hlt | heq | hgt
    · have : (M + 1) * (M + 1) ≤ M' * M' := Nat.mul_le_mul hlt hlt
      nlinarith
    · exact heq
    · have : (M' + 1) * (M' + 1) ≤ M * M := Nat.mul_le_mul hgt hgt
      nlinarith
  subst hM
  exact ⟨rfl, by omega⟩

theorem code_inj {x y x' y' : ℕ} (h : code (x, y) = code (x', y')) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rcases le_total x y with hxy | hxy <;> rcases le_total x' y' with hxy' | hxy'
  · rw [code_eq_of_le hxy, code_eq_of_le hxy'] at h
    have := code_inj_aux hxy hxy' (by linarith)
    omega
  · rw [code_eq_of_le hxy, code_comm x' y', code_eq_of_le hxy'] at h
    have := code_inj_aux hxy hxy' (by linarith)
    omega
  · rw [code_comm x y, code_eq_of_le hxy, code_eq_of_le hxy'] at h
    have := code_inj_aux hxy hxy' (by linarith)
    omega
  · rw [code_comm x y, code_eq_of_le hxy, code_comm x' y', code_eq_of_le hxy'] at h
    have := code_inj_aux hxy hxy' (by linarith)
    omega

/-! ### Good edges and incidences -/

variable {G : Graph}

theorem mem_goodEdges {e : ℕ × ℕ} :
    e ∈ goodEdges G ↔ e ∈ G.edges ∧ e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  simp [goodEdges]

theorem mem_incid {p : ℕ × ℕ} :
    p ∈ incid G ↔ ∃ e ∈ goodEdges G, p = (e.1, code e) ∨ p = (e.2, code e) := by
  simp [incid]

theorem adj_of_mem_goodEdges {e : ℕ × ℕ} (he : e ∈ goodEdges G) :
    G.toSimpleGraph.Adj e.1 e.2 := by
  rw [mem_goodEdges] at he
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  exact ⟨he.2.1, Or.inl he.1⟩

theorem exists_goodEdge_of_adj {x y : ℕ} (hx : x ∈ G.vertices) (hy : y ∈ G.vertices)
    (h : G.toSimpleGraph.Adj x y) : ∃ e ∈ goodEdges G, e = (x, y) ∨ e = (y, x) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at h
  obtain ⟨hne, h | h⟩ := h
  · exact ⟨(x, y), mem_goodEdges.2 ⟨h, hne, hx, hy⟩, Or.inl rfl⟩
  · exact ⟨(y, x), mem_goodEdges.2 ⟨h, Ne.symm hne, hy, hx⟩, Or.inr rfl⟩

/-- The endpoints of the edge with code `c`. -/
def ends (G : Graph) (c : ℕ) : Finset ℕ :=
  ((incid G).toFinset.filter (fun p => p.2 = c)).image Prod.fst

theorem mem_ends {c u : ℕ} : u ∈ ends G c ↔ (u, c) ∈ incid G := by
  simp only [ends, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩; exact hp
  · intro h; exact ⟨(u, c), ⟨h, rfl⟩, rfl⟩

theorem ends_code {e : ℕ × ℕ} (he : e ∈ goodEdges G) : ends G (code e) = {e.1, e.2} := by
  ext u
  rw [mem_ends, mem_incid, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e', he', h⟩
    obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'
    simp only [Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases code_inj h.symm with h' | h' <;> omega
  · rintro (rfl | rfl)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩

/-- The codes of the good edges. -/
def codes (G : Graph) : Finset ℕ := ((goodEdges G).map code).toFinset

theorem mem_codes {c : ℕ} : c ∈ codes G ↔ ∃ e ∈ goodEdges G, code e = c := by
  simp [codes]

/-- The number of incidences between `U₁` and `U₂`. -/
def Nc (G : Graph) (U₁ U₂ : Finset ℕ) : ℕ :=
  ((incid G).toFinset.filter (fun p => p.1 ∈ U₁ ∧ p.2 ∈ U₂)).card

/-- The combinatorial form of the reduced instance being a yes-instance. -/
def CoreYes (G : Graph) (k : ℕ) : Prop :=
  ∃ U₁ U₂ : Finset ℕ, U₁ ⊆ G.vertices.toFinset ∧ U₂ ⊆ codes G ∧
    U₁.card + U₂.card ≤ theta k ∧ tau G k ≤ Nc G U₁ U₂

/-! ### From a clique to the combinatorial form -/

theorem mem_incid_of_adj {x y : ℕ} (hx : x ∈ G.vertices) (hy : y ∈ G.vertices)
    (h : G.toSimpleGraph.Adj x y) : (x, code (x, y)) ∈ incid G := by
  obtain ⟨e, he, rfl | rfl⟩ := exists_goodEdge_of_adj hx hy h
  · exact mem_incid.2 ⟨_, he, Or.inl rfl⟩
  · exact mem_incid.2 ⟨_, he, Or.inr (by rw [code_comm])⟩

theorem code_mem_codes_of_adj {x y : ℕ} (hx : x ∈ G.vertices) (hy : y ∈ G.vertices)
    (h : G.toSimpleGraph.Adj x y) : code (x, y) ∈ codes G := by
  obtain ⟨e, he, rfl | rfl⟩ := exists_goodEdge_of_adj hx hy h
  · exact mem_codes.2 ⟨_, he, rfl⟩
  · exact mem_codes.2 ⟨_, he, code_comm _ _⟩

theorem two_mul_card_filter_lt (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = S.card * S.card - S.card := by
  classical
  rw [← Finset.offDiag_card]
  have hsplit : S.offDiag = ((S ×ˢ S).filter (fun p => p.1 < p.2)) ∪
      ((S ×ˢ S).filter (fun p => p.1 < p.2)).image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, hab⟩
      rcases lt_or_gt_of_ne hab with h | h
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, h⟩, rfl, rfl⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨c, d, ⟨⟨hc, hd⟩, h⟩, rfl, rfl⟩)
      · exact ⟨ha, hb, ne_of_lt h⟩
      · exact ⟨hd, hc, ne_of_gt h⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Prod.swap_injective]
  · ring
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
    obtain ⟨c, d, ⟨_, h⟩, rfl, rfl⟩ := h2
    exact absurd h1.2 (not_lt.2 h.le)

theorem coreYes_of_clique {k : ℕ} {S : Finset ℕ} (hS : ∀ v ∈ S, v ∈ G.vertices)
    (hc : G.toSimpleGraph.IsNClique k S) : CoreYes G k := by
  classical
  set L := (S ×ˢ S).filter (fun p => p.1 < p.2) with hL
  have hadj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.toSimpleGraph.Adj x y :=
    fun x hx y hy hxy => hc.1 hx hy hxy
  have hcard : S.card = k := hc.2
  have hcodeL : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → code (x, y) ∈ L.image code := by
    intro x hx y hy hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact Finset.mem_image.2 ⟨(x, y), by simp [hL, hx, hy, h], rfl⟩
    · exact Finset.mem_image.2 ⟨(y, x), by simp [hL, hx, hy, h], code_comm _ _⟩
  refine ⟨S, L.image code, ?_, ?_, ?_, ?_⟩
  · intro v hv; simpa using hS v hv
  · intro c hc'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc'
    simp only [hL, Finset.mem_filter, Finset.mem_product] at hp
    exact code_mem_codes_of_adj (hS _ hp.1.1) (hS _ hp.1.2) (hadj _ hp.1.1 _ hp.1.2 (ne_of_lt hp.2))
  · have h2 : 2 * L.card = S.card * S.card - S.card := two_mul_card_filter_lt S
    have h3 : (L.image code).card ≤ L.card := Finset.card_image_le
    rw [hcard] at h2
    have h4 : L.card ≤ k * (k - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      rw [Nat.mul_sub_one]; omega
    unfold theta; omega
  · have htau : tau G k = k * (k - 1) := by
      unfold tau
      rw [ite_eq_right_iff.2]
      intro h
      exfalso
      revert h
      rintro ⟨rfl, hV⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      simpa [hV] using hS v hv
    rw [htau, Nc, ← hcard, Nat.mul_sub_one, ← Finset.offDiag_card]
    refine Finset.card_le_card_of_injOn (fun p => (p.1, code p)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_offDiag] at hp
      simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset]
      exact ⟨mem_incid_of_adj (hS _ hp.1) (hS _ hp.2.1) (hadj _ hp.1 _ hp.2.1 hp.2.2), hp.1,
        hcodeL _ hp.1 _ hp.2.1 hp.2.2⟩
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_offDiag] at hp hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
      simp only at hp hq hpq ⊢
      rcases code_inj hpq.2 with h | h
      · rw [h.1, h.2]
      · exact absurd (hpq.1.symm.trans h.1) hq.2.2

/-! ### From the combinatorial form to a clique -/

theorem arith {k a m p N C : ℕ} (hk : 3 ≤ k) (hC : 2 * C + k = k * k) (hcost : a + m ≤ k + C)
    (hN : 2 * C ≤ N) (hNmp : N ≤ m + p) (hpm : p ≤ m) (hpa : 2 * p + a ≤ a * a)
    (hNam : N ≤ a * m) : a = k ∧ C ≤ p := by
  rcases lt_trichotomy a k with h | h | h
  · exfalso
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at hNam; nlinarith
    · have h1 : a + 1 ≤ k := h
      have h2 : 4 ≤ k + a := by omega
      nlinarith [Nat.mul_le_mul h1 h2]
  · exact ⟨h, by omega⟩
  · exfalso; omega

theorem two_mul_choose_two_add (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  rw [Nat.choose_two_right]
  have := Nat.even_mul_pred_self a
  rw [Nat.two_mul_div_two_of_even this]
  cases a <;> simp; ring

theorem two_mul_half (k : ℕ) : 2 * (k * (k - 1) / 2) + k = k * k := by
  have := two_mul_choose_two_add k
  rwa [Nat.choose_two_right] at this

theorem Nc_eq_sum (U₁ U₂ : Finset ℕ) :
    Nc G U₁ U₂ = ∑ c ∈ U₂, (ends G c ∩ U₁).card := by
  classical
  rw [Nc, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := U₂)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have : ((incid G).toFinset.filter (fun p => p.1 ∈ U₁ ∧ p.2 ∈ U₂)).filter
        (fun p => p.2 = c) = (ends G c ∩ U₁).image (fun u => (u, c)) := by
      ext ⟨u, d⟩
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_inter,
        mem_ends, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2, -⟩, rfl⟩; exact ⟨u, ⟨h1, h2⟩, rfl, rfl⟩
      · rintro ⟨u', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨h1, h2, hc⟩, rfl⟩
    rw [this, Finset.card_image_of_injective]
    intro u v h; simpa using h
  · intro p hp
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2.2

theorem card_ends {c : ℕ} (hc : c ∈ codes G) : (ends G c).card = 2 := by
  obtain ⟨e, he, rfl⟩ := mem_codes.1 hc
  rw [ends_code he, Finset.card_pair (mem_goodEdges.1 he).2.1]

theorem ends_injOn {c d : ℕ} (hc : c ∈ codes G) (hd : d ∈ codes G)
    (h : ends G c = ends G d) : c = d := by
  obtain ⟨e, he, rfl⟩ := mem_codes.1 hc
  obtain ⟨e', he', rfl⟩ := mem_codes.1 hd
  rw [ends_code he, ends_code he'] at h
  have h1 : e.1 ∈ ({e'.1, e'.2} : Finset ℕ) := h ▸ Finset.mem_insert_self _ _
  have h2 : e.2 ∈ ({e'.1, e'.2} : Finset ℕ) := h ▸ by simp
  have hne := (mem_goodEdges.1 he).2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'
  simp only at h1 h2 hne ⊢
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact code_comm _ _
  · exact absurd rfl hne

theorem clique_of_coreYes {k : ℕ} (h : CoreYes G k) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧ G.toSimpleGraph.IsNClique k S := by
  classical
  obtain ⟨U₁, U₂, hU₁, hU₂, hcost, htau⟩ := h
  have hU₁' : ∀ v ∈ U₁, v ∈ G.vertices := fun v hv => by simpa using hU₁ hv
  -- small `k`
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · exact ⟨∅, by simp, by simp [SimpleGraph.isNClique_iff]⟩
    · by_cases hV : G.vertices = []
      · exfalso
        have hU : U₁ = ∅ := by
          ext v; simp only [Finset.notMem_empty, iff_false]; intro hv; simpa [hV] using hU₁' v hv
        have : tau G 1 = 1 := by simp [tau, hV]
        rw [this, Nc_eq_sum, hU] at htau
        simp at htau
      · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hV
        exact ⟨{v}, by simpa using hv, by simp [SimpleGraph.isNClique_iff]⟩
    · have : tau G 2 = 2 := by simp [tau]
      rw [this, Nc] at htau
      obtain ⟨p, hp⟩ := Finset.card_pos.1
        (by omega : 0 < ((incid G).toFinset.filter (fun p => p.1 ∈ U₁ ∧ p.2 ∈ U₂)).card)
      simp only [Finset.mem_filter, List.mem_toFinset] at hp
      obtain ⟨e, he, -⟩ := mem_incid.1 hp.1
      have he' := mem_goodEdges.1 he
      refine ⟨{e.1, e.2}, by simp [he'.2.2.1, he'.2.2.2], ?_⟩
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, Finset.card_pair he'.2.1⟩
      rw [Finset.coe_pair]
      exact SimpleGraph.isClique_pair.2 fun _ => adj_of_mem_goodEdges he
  -- `k ≥ 3`
  set P := U₂.filter (fun c => ends G c ⊆ U₁) with hP
  have hsum := Nc_eq_sum (G := G) U₁ U₂
  have hNmp : Nc G U₁ U₂ ≤ U₂.card + P.card := by
    rw [hsum, ← Finset.sum_filter_add_sum_filter_not U₂ (fun c => ends G c ⊆ U₁)]
    have h1 : ∑ c ∈ P, (ends G c ∩ U₁).card ≤ P.card * 2 := by
      refine Finset.sum_le_card_nsmul _ _ _ fun c hc => ?_
      rw [Finset.mem_filter] at hc
      exact (Finset.card_le_card Finset.inter_subset_left).trans (card_ends (hU₂ hc.1)).le
    have h2 : ∑ c ∈ U₂.filter (fun c => ¬ ends G c ⊆ U₁), (ends G c ∩ U₁).card ≤
        (U₂.filter (fun c => ¬ ends G c ⊆ U₁)).card * 1 := by
      refine Finset.sum_le_card_nsmul _ _ _ fun c hc => ?_
      rw [Finset.mem_filter] at hc
      have hlt : (ends G c ∩ U₁).card < (ends G c).card := by
        refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsub => hc.2 ?_⟩
        exact fun x hx => (Finset.mem_inter.1 (hsub hx)).2
      rw [card_ends (hU₂ hc.1)] at hlt
      omega
    have h3 := Finset.card_filter_add_card_filter_not (s := U₂)
      (fun c => ends G c ⊆ U₁)
    rw [← hP] at h3 ⊢
    omega
  have hNam : Nc G U₁ U₂ ≤ U₁.card * U₂.card := by
    rw [hsum, mul_comm]
    exact Finset.sum_le_card_nsmul _ _ _ fun c _ => Finset.card_le_card Finset.inter_subset_right
  have hpm : P.card ≤ U₂.card := Finset.card_filter_le _ _
  have hPsub : ∀ c ∈ P, ends G c ∈ U₁.powersetCard 2 := by
    intro c hc
    rw [Finset.mem_filter] at hc
    exact Finset.mem_powersetCard.2 ⟨hc.2, card_ends (hU₂ hc.1)⟩
  have hinj : Set.InjOn (ends G) P := fun c hc d hd h =>
    ends_injOn (hU₂ (Finset.mem_filter.1 hc).1) (hU₂ (Finset.mem_filter.1 hd).1) h
  have hpa : P.card ≤ U₁.card.choose 2 := by
    rw [← Finset.card_powersetCard]
    exact Finset.card_le_card_of_injOn _ (fun c hc => hPsub c hc) hinj
  have htau' : tau G k = k * (k - 1) := by simp [tau]; omega
  have hC := two_mul_half k
  have hpa' := two_mul_choose_two_add U₁.card
  obtain ⟨ha, hp⟩ := arith (m := U₂.card) (p := P.card) (N := Nc G U₁ U₂) hk hC
    (by unfold theta at hcost; omega) (by rw [htau'] at htau; rw [Nat.mul_sub_one]; omega)
    hNmp hpm (by omega) hNam
  -- every pair of `U₁` is the pair of ends of some code in `P`
  have himage : P.image (ends G) = U₁.powersetCard 2 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
      exact hPsub c hc
    · rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, ha, Nat.choose_two_right]
      exact hp
  refine ⟨U₁, hU₁', ?_⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨fun x hx y hy hxy => ?_, ha⟩
  have hxy' : ({x, y} : Finset ℕ) ∈ U₁.powersetCard 2 :=
    Finset.mem_powersetCard.2 ⟨by simp [Finset.insert_subset_iff, Finset.mem_coe.1 hx, Finset.mem_coe.1 hy], Finset.card_pair hxy⟩
  rw [← himage] at hxy'
  obtain ⟨c, hc, hends⟩ := Finset.mem_image.1 hxy'
  obtain ⟨e, he, rfl⟩ := mem_codes.1 (hU₂ (Finset.mem_filter.1 hc).1)
  rw [ends_code he] at hends
  have hadj := adj_of_mem_goodEdges he
  have h1 : x ∈ ({e.1, e.2} : Finset ℕ) := hends ▸ Finset.mem_insert_self _ _
  have h2 : y ∈ ({e.1, e.2} : Finset ℕ) := hends ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hxy
  · exact hadj
  · exact hadj.symm
  · exact absurd rfl hxy

theorem coreYes_iff (x : CliqueInstance) : CoreYes x.graph x.m ↔ x ∈ Clique := by
  rw [mem_Clique_iff]
  constructor
  · exact clique_of_coreYes
  · rintro ⟨S, hS, hc⟩; exact coreYes_of_clique hS hc

end Proof
