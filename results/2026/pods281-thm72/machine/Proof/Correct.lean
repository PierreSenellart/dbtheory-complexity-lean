import Proof.ACQ

/-! # Correctness of the reduction from `DirHamPathAny` -/

namespace Proof

open Problem Cslib.Complexity Turing.MultiTapeTM

/-- The fixed schema: a binary relation `E` (name `0`) and a unary relation `V` (name `1`). -/
def sigma : Schema := ⟨{0, 1}, fun r => if r = 0 then 2 else 1⟩

theorem length_le_card_toFinset_iff {l : List ℕ} : l.length ≤ l.toFinset.card ↔ l.Nodup := by
  constructor
  · intro h
    rw [List.card_toFinset] at h
    exact List.nodup_iff_le_length_dedup.mpr h
  · intro h
    rw [List.toFinset_card_of_nodup h]

theorem length_le_card_toFinset_iff' {l : List Fact} : l.length ≤ l.toFinset.card ↔ l.Nodup := by
  constructor
  · intro h
    rw [List.card_toFinset] at h
    exact List.nodup_iff_le_length_dedup.mpr h
  · intro h
    rw [List.toFinset_card_of_nodup h]

section
variable (G : Graph)

theorem mem_mkDb_E {u v : ℕ} : (⟨0, [u, v]⟩ : Fact) ∈ mkDb G ↔ (u, v) ∈ G.edges := by
  simp [mkDb]

theorem mem_mkDb_V {v : ℕ} : (⟨1, [v]⟩ : Fact) ∈ mkDb G ↔ v ∈ G.vertices := by
  simp [mkDb, Graph.mem_distinctVertices]

theorem databaseOver_mkDb : DatabaseOver sigma (mkDb G) := by
  intro f hf
  simp only [mkDb, List.mem_append, List.mem_map] at hf
  rcases hf with ⟨e, -, rfl⟩ | ⟨v, -, rfl⟩ <;> simp [sigma]

theorem cqOver_mkQuery (k : ℕ) : CQOver sigma (mkQuery k) := by
  refine ⟨fun a ha => ?_, fun x hx => ?_⟩
  · simp only [mkQuery, List.mem_append, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> simp [sigma]
  · simp only [mkQuery, List.mem_range] at hx
    exact mem_vars_mkQuery.mpr hx

theorem isHom_iff (k : ℕ) (h : ℕ → ℕ) : IsHom (mkQuery k) (mkDb G) h ↔
    (∀ i < k, (h i, h (i + 1)) ∈ G.edges) ∧ (∀ i < k + 1, h i ∈ G.vertices) := by
  unfold IsHom
  simp only [mkQuery, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · intro H
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [mem_mkDb_E] using H _ (Or.inl ⟨i, hi, rfl⟩)
    · simpa [mem_mkDb_V] using H _ (Or.inr ⟨i, hi, rfl⟩)
  · rintro ⟨HE, HV⟩ a (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · simpa [mem_mkDb_E] using HE i hi
    · simpa [mem_mkDb_V] using HV i hi

theorem eq_of_head_map {k : ℕ} {h : ℕ → ℕ} {t : List ℕ} (ht : (List.range (k + 1)).map h = t)
    {i : ℕ} (hi : i < k + 1) : h i = t.getD i 0 := by
  subst ht
  simp [hi]

theorem map_getD_eq {k : ℕ} {t : List ℕ} (hl : t.length = k + 1) :
    (List.range (k + 1)).map (fun i => t.getD i 0) = t := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

/-- The answers of `mkQuery k` over `mkDb G` are the walks with `k + 1` vertices. -/
theorem mem_answers_iff (k : ℕ) (t : List ℕ) : t ∈ answers (mkQuery k) (mkDb G) ↔
    t.length = k + 1 ∧ t.IsChain (fun u v => (u, v) ∈ G.edges) ∧ ∀ v ∈ t, v ∈ G.vertices := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [isHom_iff] at hh
    simp only [mkQuery]
    refine ⟨by simp, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      simpa using hh.1 i (by omega)
    · simp only [List.mem_map, List.mem_range]
      rintro v ⟨i, hi, rfl⟩
      exact hh.2 i hi
  · rintro ⟨hl, hc, hv⟩
    refine ⟨fun i => t.getD i 0, ?_, (map_getD_eq hl).symm⟩
    rw [isHom_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [List.isChain_iff_getElem] at hc
      have := hc i (by omega)
      simpa [List.getElem?_eq_getElem (show i < t.length by omega),
        List.getElem?_eq_getElem (show i + 1 < t.length by omega)] using this
    · rw [List.getD_eq_getElem _ _ (show i < t.length by omega)]
      exact hv _ (List.getElem_mem _)

/-- The ball `β_{Q,D}(t)` of an answer `t` is the image of the body under `t`. -/
theorem betaQD_eq {k : ℕ} {t : List ℕ} (ht : t ∈ answers (mkQuery k) (mkDb G)) :
    betaQD (mkQuery k) (mkDb G) t =
      ↑((mkQuery k).body.map (fun a => (⟨a.rel, a.vars.map (fun i => t.getD i 0)⟩ : Fact))).toFinset := by
  have hl := ((mem_answers_iff G k t).mp ht).1
  ext f
  simp only [betaQD, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨h, -, hh, a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx' : x < k + 1 := mem_vars_mkQuery.mp (by
      simp only [CQ.vars, List.mem_toFinset, List.mem_flatten, List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, hx⟩)
    exact (eq_of_head_map hh hx').symm
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h, hh, he⟩ := ht
    refine ⟨fun i => t.getD i 0, ?_, map_getD_eq hl, a, ha, rfl⟩
    have hh' := (isHom_iff G k h).mp hh
    rw [isHom_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [← eq_of_head_map he.symm (by omega : i < k + 1),
        ← eq_of_head_map he.symm (by omega : i + 1 < k + 1)]
      exact hh'.1 i hi
    · rw [← eq_of_head_map he.symm hi]
      exact hh'.2 i hi

theorem body_image_eq {k : ℕ} {t : List ℕ} (hl : t.length = k + 1) :
    (mkQuery k).body.map (fun a => (⟨a.rel, a.vars.map (fun i => t.getD i 0)⟩ : Fact)) =
      (List.range k).map (fun i => (⟨0, [t.getD i 0, t.getD (i + 1) 0]⟩ : Fact)) ++
        t.map (fun v => (⟨1, [v]⟩ : Fact)) := by
  simp only [mkQuery, List.map_append, List.map_map]
  congr 1
  conv_rhs => rw [← map_getD_eq hl, List.map_map]
  rfl

theorem nodup_body_image_iff {k : ℕ} {t : List ℕ} (hl : t.length = k + 1) :
    ((List.range k).map (fun i => (⟨0, [t.getD i 0, t.getD (i + 1) 0]⟩ : Fact)) ++
        t.map (fun v => (⟨1, [v]⟩ : Fact))).Nodup ↔ t.Nodup := by
  rw [List.nodup_append]
  constructor
  · rintro ⟨-, h, -⟩
    exact List.Nodup.of_map _ h
  · intro ht
    refine ⟨?_, ht.map (fun a b h => by simpa using h), ?_⟩
    · refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
      simp only [List.mem_range] at hi hj
      simp only [Fact.mk.injEq, List.cons.injEq, true_and] at hij
      rw [List.getD_eq_getElem _ _ (show i < t.length by omega),
        List.getD_eq_getElem _ _ (show j < t.length by omega)] at hij
      exact (List.Nodup.getElem_inj_iff ht).mp hij.1
    · intro a ha b hb
      simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      simp

/-- The volume of the ball of an answer reaches `2k + 1` exactly for injective walks. -/
theorem ncard_betaQD_iff {k : ℕ} {t : List ℕ} (ht : t ∈ answers (mkQuery k) (mkDb G)) :
    2 * k + 1 ≤ (betaQD (mkQuery k) (mkDb G) t).ncard ↔ t.Nodup := by
  have hl := ((mem_answers_iff G k t).mp ht).1
  rw [betaQD_eq G ht, Set.ncard_coe_finset, body_image_eq hl, ← nodup_body_image_iff hl,
    ← length_le_card_toFinset_iff']
  simp [hl]
  omega

end

/-- Hamiltonian paths are the injective walks with as many vertices as `G`. -/
theorem mem_DirHamPathAny_iff' (G : Graph) : G ∈ DirHamPathAny ↔
    ∃ t : List ℕ, t.length = G.distinctVertices.length - 1 + 1 ∧
      t.IsChain (fun u v => (u, v) ∈ G.edges) ∧ (∀ v ∈ t, v ∈ G.vertices) ∧ t.Nodup := by
  have hL := Graph.length_distinctVertices G
  constructor
  · rintro ⟨p, hnd, hcov, hne, hch⟩
    refine ⟨p, ?_, hch, fun v hv => (hcov v).mp hv, hnd⟩
    have h1 : p.toFinset = G.vertices.toFinset := by ext v; simp [hcov]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1] at h2
    have h3 : p.length ≠ 0 := by simpa using hne
    omega
  · rintro ⟨t, hl, hch, hv, hnd⟩
    refine ⟨t, hnd, fun v => ⟨hv v, fun hv' => ?_⟩, ?_, hch⟩
    · have hsub : t.toFinset ⊆ G.vertices.toFinset := fun x hx => by
        simp only [List.mem_toFinset] at hx ⊢; exact hv x hx
      have hcard : G.vertices.toFinset.card ≤ t.toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd]; omega
      have := Finset.eq_of_subset_of_card_le hsub hcard
      have : v ∈ t.toFinset := by rw [this]; simpa using hv'
      simpa using this
    · rintro rfl; simp at hl

end Proof
