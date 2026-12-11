import Proof.Reduction
import Proof.Repair

open Cslib.Complexity Problem ProofRed ProofRepair

namespace ProofCorrect

variable (q : Param) (x : SimpleMaxCutInstance)

theorem mem_sL {c d : ℕ} {f : ℕ × ℕ} :
    f ∈ sL c d x ↔ f = (0, c) ∨ ∃ v ∈ x.graph.vertices, f = (v + 1, c) ∨ f = (v + 1, d) := by
  simp only [sL, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, Or.inl rfl⟩
    · exact Or.inr ⟨v, hv, Or.inr rfl⟩
  · rintro (h | ⟨v, hv, rfl | rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr ⟨v, hv, rfl⟩)

theorem mem_edgeL {f : ℕ × ℕ × ℤ} :
    f ∈ edgeL x ↔ ∃ u ∈ x.graph.vertices, ∃ v ∈ x.graph.vertices,
      x.graph.toSimpleGraph.Adj u v ∧ f = (u + 1, v + 1, -1) := by
  simp only [edgeL, List.mem_flatMap, List.mem_map, List.mem_filter, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩
    exact ⟨u, hu, v, hv, hadj, rfl⟩
  · rintro ⟨u, hu, v, hv, hadj, rfl⟩
    exact ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩

theorem mem_diagL {f : ℕ × ℕ × ℤ} :
    f ∈ diagL x ↔ ∃ v ∈ x.graph.vertices, f = (v + 1, v + 1, ((mVal x : ℕ) : ℤ)) := by
  simp only [diagL, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

theorem mem_tL {f : ℕ × ℕ × ℤ} : f ∈ tL x ↔ f = (0, 0, 0) ∨ f ∈ edgeL x ∨ f ∈ diagL x := by
  simp only [tL, List.mem_cons, List.mem_append]

theorem dC_ne₁ : dC q ≠ q.c₁ := by unfold dC; omega
theorem dC_ne₂ : dC q ≠ q.c₂ := by unfold dC; omega

theorem mVal_pos : 0 < mVal x := by unfold mVal; omega

/-- The `T`-relation of the constructed database is consistent. -/
theorem t_consistent : ∀ f ∈ (red q x).db.t, ∀ f' ∈ (red q x).db.t,
    f.1 = f'.1 → f.2.1 = f'.2.1 → f = f' := by
  intro f hf f' hf' h1 h2
  simp only [red, List.mem_toFinset, mem_tL, mem_edgeL, mem_diagL] at hf hf'
  rcases hf with rfl | ⟨u, -, v, -, hadj, rfl⟩ | ⟨v, -, rfl⟩ <;>
    rcases hf' with rfl | ⟨u', -, v', -, hadj', rfl⟩ | ⟨v', -, rfl⟩ <;>
    simp_all

/-- Every value of the numeric column is at least `-1`. -/
theorem numericOK : NumericOK (red q x).db := by
  intro f hf
  simp only [red, List.mem_toFinset, mem_tL, mem_edgeL, mem_diagL] at hf
  rcases hf with rfl | ⟨u, -, v, -, -, rfl⟩ | ⟨v, -, rfl⟩ <;> simp


/-- The bottom facts are in every repair, so every repair has an embedding. -/
theorem bot_mem_emb {r : DB} (hr : IsRepair (red q x).db r) : (0, 0, 0) ∈ embeddingFacts q r := by
  have h1 : (0, q.c₁) ∈ r.s₁ := by
    obtain ⟨g, hg, hg1⟩ := cover_s₁ hr (f := (0, q.c₁))
      (by simp [red, mem_sL])
    have hg' := hr.1.1 hg
    simp only [red, List.mem_toFinset, mem_sL] at hg'
    rcases hg' with rfl | ⟨v, -, rfl | rfl⟩
    · exact hg
    · simp at hg1
    · simp at hg1
  have h2 : (0, q.c₂) ∈ r.s₂ := by
    obtain ⟨g, hg, hg1⟩ := cover_s₂ hr (f := (0, q.c₂))
      (by simp [red, mem_sL])
    have hg' := hr.1.2.1 hg
    simp only [red, List.mem_toFinset, mem_sL] at hg'
    rcases hg' with rfl | ⟨v, -, rfl | rfl⟩
    · exact hg
    · simp at hg1
    · simp at hg1
  have h3 : (0, 0, 0) ∈ r.t := by
    rw [t_eq hr (t_consistent q x)]
    simp [red, mem_tL]
  simp only [embeddingFacts, Finset.mem_filter]
  exact ⟨h3, h1, h2⟩

/-- Lower bound on a sum over facts of the database: only the edge facts are negative. -/
theorem sum_ge {F : Finset (ℕ × ℕ × ℤ)} (hF : F ⊆ (red q x).db.t) :
    -(((F ∩ (edgeL x).toFinset).card : ℕ) : ℤ) ≤ ∑ f ∈ F, f.2.2 := by
  have h : ∑ f ∈ F, (if f ∈ (edgeL x).toFinset then (-1 : ℤ) else 0) ≤ ∑ f ∈ F, f.2.2 := by
    apply Finset.sum_le_sum
    intro f hf
    have hf' := hF hf
    simp only [red, List.mem_toFinset, mem_tL, mem_diagL] at hf' ⊢
    split_ifs with he
    · rcases (mem_edgeL x).1 he with ⟨u, -, v, -, -, rfl⟩; simp
    · rcases hf' with rfl | he' | ⟨v, -, rfl⟩
      · simp
      · exact absurd he' he
      · simp
  rw [Finset.sum_ite_mem] at h
  simpa using h

theorem card_inter_le (F : Finset (ℕ × ℕ × ℤ)) :
    (F ∩ (edgeL x).toFinset).card ≤ (edgeL x).length :=
  (Finset.card_le_card Finset.inter_subset_right).trans (List.toFinset_card_le _)

theorem sumValue_ge {r : DB} (hr : IsRepair (red q x).db r) :
    -(((edgeL x).length : ℕ) : ℤ) ≤ sumValue q r := by
  have := sum_ge q x (F := embeddingFacts q r) ((Finset.filter_subset _ _).trans hr.1.2.2)
  have h2 := card_inter_le x (embeddingFacts q r)
  unfold sumValue
  omega

/-- A repair where some vertex is selected in both `S₁` and `S₂` has a positive value. -/
theorem sumValue_pos {r : DB} (hr : IsRepair (red q x).db r) {v : ℕ}
    (hv : v ∈ x.graph.vertices) (h1 : (v + 1, q.c₁) ∈ r.s₁) (h2 : (v + 1, q.c₂) ∈ r.s₂) :
    0 < sumValue q r := by
  set D : ℕ × ℕ × ℤ := (v + 1, v + 1, ((mVal x : ℕ) : ℤ))
  have hD : D ∈ embeddingFacts q r := by
    simp only [embeddingFacts, Finset.mem_filter]
    refine ⟨?_, h1, h2⟩
    rw [t_eq hr (t_consistent q x)]
    simp only [red, List.mem_toFinset, mem_tL, mem_diagL]
    exact Or.inr (Or.inr ⟨v, hv, rfl⟩)
  unfold sumValue
  rw [← Finset.add_sum_erase _ _ hD]
  have := sum_ge q x (F := (embeddingFacts q r).erase D)
    ((Finset.erase_subset _ _).trans ((Finset.filter_subset _ _).trans hr.1.2.2))
  have h3 := card_inter_le x ((embeddingFacts q r).erase D)
  simp only [D, mVal] at this h3 ⊢
  omega


/-- The crossing pairs of a vertex set `S`. -/
def P (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (x.graph.vertices.toFinset ×ˢ x.graph.vertices.toFinset).filter
    (fun p => x.graph.adjBool p.1 p.2 = true ∧ p.1 ∈ S ∧ p.2 ∉ S)

theorem card_cut (S : Finset ℕ) :
    (x.graph.induced.interedges (S.subtype (· ∈ x.graph.vertices))
      (S.subtype (· ∈ x.graph.vertices))ᶜ).card = (P x S).card := by
  rw [SimpleMaxCut.card_interedges_eq_length x.graph S (Finset.nodup_toList (P x S)) fun p => ?_,
    Finset.length_toList]
  simp only [Finset.mem_toList, P, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
    Graph.adjBool_eq_true_iff]
  tauto

theorem mem_SimpleMaxCut_iff' :
    x ∈ SimpleMaxCut ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧ x.bound ≤ (P x S).card := by
  rw [SimpleMaxCut.mem_SimpleMaxCut_iff]
  simp only [card_cut]

/-- From a repair of value at most `-K`, a cut of size at least `K`. -/
theorem cut_of_repair {r : DB} (hr : IsRepair (red q x).db r)
    (hval : sumValue q r ≤ -((x.bound : ℕ) : ℤ)) : x ∈ SimpleMaxCut := by
  by_cases hAB : ∃ v ∈ x.graph.vertices, (v + 1, q.c₁) ∈ r.s₁ ∧ (v + 1, q.c₂) ∈ r.s₂
  · obtain ⟨v, hv, h1, h2⟩ := hAB
    have := sumValue_pos q x hr hv h1 h2
    omega
  push Not at hAB
  set A := x.graph.vertices.toFinset.filter (fun v => (v + 1, q.c₁) ∈ r.s₁)
  refine (mem_SimpleMaxCut_iff' x).2 ⟨A, fun v hv => ?_, ?_⟩
  · simp only [A, Finset.mem_filter, List.mem_toFinset] at hv
    exact hv.1
  have hsum := sum_ge q x (F := embeddingFacts q r) ((Finset.filter_subset _ _).trans hr.1.2.2)
  have hcard : (embeddingFacts q r ∩ (edgeL x).toFinset).card ≤ (P x A).card := by
    apply Finset.card_le_card_of_injOn (fun f => (f.1 - 1, f.2.1 - 1))
    · intro f hf
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, List.mem_toFinset,
        embeddingFacts, Finset.mem_filter] at hf
      obtain ⟨⟨-, h1, h2⟩, he⟩ := hf
      obtain ⟨u, hu, v, hv, hadj, rfl⟩ := (mem_edgeL x).1 he
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
        Graph.adjBool_eq_true_iff, A, Nat.add_sub_cancel]
      refine ⟨⟨hu, hv⟩, hadj, ⟨hu, h1⟩, fun ⟨_, h1'⟩ => hAB v hv h1' h2⟩
    · intro f hf f' hf' heq
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, List.mem_toFinset] at hf hf'
      obtain ⟨u, -, v, -, -, rfl⟩ := (mem_edgeL x).1 hf.2
      obtain ⟨u', -, v', -, -, rfl⟩ := (mem_edgeL x).1 hf'.2
      simp only [Nat.add_sub_cancel, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rfl
  unfold sumValue at hval
  omega

/-- The repair selecting `S(v, c₁)`, `S(v, d)` for `v ∈ S` and `S(v, d)`, `S(v, c₂)` otherwise. -/
def rS (S : Finset ℕ) : DB :=
  ⟨(red q x).db.s₁.filter (fun f => f.1 = 0 ∨ (f.1 - 1 ∈ S ↔ f.2 = q.c₁)),
    (red q x).db.s₂.filter (fun f => f.1 = 0 ∨ (f.1 - 1 ∈ S ↔ f.2 ≠ q.c₂)),
    (red q x).db.t⟩

theorem isRepair_rS (S : Finset ℕ) : IsRepair (red q x).db (rS q x S) := by
  have hd1 := dC_ne₁ q
  have hd2 := dC_ne₂ q
  refine isRepair_of_cover ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, subset_rfl⟩
    ⟨?_, ?_, t_consistent q x⟩ ?_ ?_ ?_
  · intro f hf f' hf' hk
    simp only [rS, red, Finset.mem_filter, List.mem_toFinset, mem_sL] at hf hf'
    obtain ⟨hf, hc⟩ := hf
    obtain ⟨hf', hc'⟩ := hf'
    rcases hf with rfl | ⟨v, -, rfl | rfl⟩ <;> rcases hf' with rfl | ⟨v', -, rfl | rfl⟩ <;>
      simp_all
  · intro f hf f' hf' hk
    simp only [rS, red, Finset.mem_filter, List.mem_toFinset, mem_sL] at hf hf'
    obtain ⟨hf, hc⟩ := hf
    obtain ⟨hf', hc'⟩ := hf'
    rcases hf with rfl | ⟨v, -, rfl | rfl⟩ <;> rcases hf' with rfl | ⟨v', -, rfl | rfl⟩ <;>
      simp_all
  · intro f hf
    simp only [red, List.mem_toFinset, mem_sL] at hf
    simp only [rS, red, Finset.mem_filter, List.mem_toFinset, mem_sL]
    rcases hf with rfl | ⟨v, hv, rfl | rfl⟩
    · exact ⟨_, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
    all_goals
      by_cases hvS : v ∈ S
      · exact ⟨(v + 1, q.c₁), ⟨Or.inr ⟨v, hv, Or.inl rfl⟩, Or.inr (by simp [hvS])⟩, rfl⟩
      · exact ⟨(v + 1, dC q), ⟨Or.inr ⟨v, hv, Or.inr rfl⟩, Or.inr (by simp [hvS, hd1])⟩, rfl⟩
  · intro f hf
    simp only [red, List.mem_toFinset, mem_sL] at hf
    simp only [rS, red, Finset.mem_filter, List.mem_toFinset, mem_sL]
    rcases hf with rfl | ⟨v, hv, rfl | rfl⟩
    · exact ⟨_, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
    all_goals
      by_cases hvS : v ∈ S
      · exact ⟨(v + 1, dC q), ⟨Or.inr ⟨v, hv, Or.inr rfl⟩, Or.inr (by simp [hvS, hd2])⟩, rfl⟩
      · exact ⟨(v + 1, q.c₂), ⟨Or.inr ⟨v, hv, Or.inl rfl⟩, Or.inr (by simp [hvS])⟩, rfl⟩
  · intro f hf
    exact ⟨f, hf, rfl, rfl⟩


theorem emb_rS (S : Finset ℕ) :
    embeddingFacts q (rS q x S) =
      insert (0, 0, 0) ((P x S).image (fun p => (p.1 + 1, p.2 + 1, (-1 : ℤ)))) := by
  have hd1 := dC_ne₁ q
  have hd2 := dC_ne₂ q
  ext f
  simp only [embeddingFacts, rS, red, Finset.mem_filter, List.mem_toFinset, mem_sL, mem_tL,
    mem_edgeL, mem_diagL, Finset.mem_insert, Finset.mem_image, P, Finset.mem_product,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨hf | ⟨u, hu, v, hv, hadj, rfl⟩ | ⟨v, hv, rfl⟩, h1, h2⟩
    · exact Or.inl hf
    · right
      refine ⟨(u, v), ⟨⟨hu, hv⟩, hadj, ?_, ?_⟩, rfl⟩
      · simp_all
      · simp_all
    · exfalso
      simp_all
  · rintro (rfl | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hadj, huS, hvS⟩, rfl⟩)
    · simp
    · refine ⟨Or.inr (Or.inl ⟨u, hu, v, hv, hadj, rfl⟩), ?_, ?_⟩
      · exact ⟨Or.inr ⟨u, hu, Or.inl rfl⟩, Or.inr (by simpa using huS)⟩
      · exact ⟨Or.inr ⟨v, hv, Or.inl rfl⟩, Or.inr (by simpa using hvS)⟩

theorem sumValue_rS (S : Finset ℕ) : sumValue q (rS q x S) = -(((P x S).card : ℕ) : ℤ) := by
  unfold sumValue
  rw [emb_rS, Finset.sum_insert (by simp), Finset.sum_image (by
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega))]
  simp

/-- The set of values of `g()` over the repairs. -/
theorem glb_eq : glbCQA q (red q x).db =
    some (sInf {v : ℤ | ∃ r : DB, IsRepair (red q x).db r ∧ sumValue q r = v}) := by
  unfold glbCQA
  split_ifs with h
  · rfl
  · exact absurd (fun r hr => ⟨_, bot_mem_emb q x hr⟩) h

theorem bdd : BddBelow {v : ℤ | ∃ r : DB, IsRepair (red q x).db r ∧ sumValue q r = v} := by
  refine ⟨-(((edgeL x).length : ℕ) : ℤ), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact sumValue_ge q x hr

theorem correct : x ∈ SimpleMaxCut ↔ red q x ∈ {i | IsYes q i} := by
  simp only [Set.mem_ofPred_eq, IsYes, glb_eq, Option.some.injEq, exists_eq_left']
  refine ⟨fun h => ⟨numericOK q x, ?_⟩, fun ⟨_, h⟩ => ?_⟩
  · obtain ⟨S, -, hS⟩ := (mem_SimpleMaxCut_iff' x).1 h
    refine (csInf_le (bdd q x) ⟨rS q x S, isRepair_rS q x S, rfl⟩).trans ?_
    rw [sumValue_rS]
    change _ ≤ -((x.bound : ℕ) : ℤ)
    omega
  · obtain ⟨r, hr, hv⟩ := Int.csInf_mem
      (s := {v : ℤ | ∃ r : DB, IsRepair (red q x).db r ∧ sumValue q r = v})
      ⟨_, rS q x ∅, isRepair_rS q x ∅, rfl⟩ (bdd q x)
    refine cut_of_repair q x hr ?_
    rw [hv]
    exact h

end ProofCorrect
