import Proof.UpSem

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace Up

/-! ### Distance invariance -/

theorem mapInst_congr {h h' : ℕ → ℕ} {B : DBInstance} (H : ∀ v ∈ adom B, h v = h' v) :
    mapInst h B = mapInst h' B := by
  unfold mapInst
  apply Finset.image_congr
  intro f hf
  simp only
  rw [List.map_congr_left (fun x hx => H x (mem_adom.2 ⟨f, hf, hx⟩))]

theorem card_mapInst {ρ : ℕ → ℕ} {S : Set ℕ} {B : DBInstance} (hB : ∀ v ∈ adom B, v ∈ S)
    (hρ : Set.InjOn ρ S) : (mapInst ρ B).card = B.card := by
  unfold mapInst
  apply Finset.card_image_of_injOn
  intro f hf g hg hfg
  simp only [Prod.mk.injEq] at hfg
  exact Prod.ext hfg.1 (map_injOn hρ (fun x hx => hB x (mem_adom.2 ⟨f, hf, hx⟩))
    (fun x hx => hB x (mem_adom.2 ⟨g, hg, hx⟩)) hfg.2)

theorem inter_sub {A B : DBInstance} {S V₁ : Set ℕ} {ρ ρ' : ℕ → ℕ}
    (hA : ∀ v ∈ adom A, v ∈ V₁) (hB : ∀ v ∈ adom B, v ∈ S)
    (h1 : ∀ x ∈ S, ρ x ∈ V₁ → ρ' x = ρ x) : A ∩ mapInst ρ B ⊆ A ∩ mapInst ρ' B := by
  intro f hf
  rw [Finset.mem_inter] at hf ⊢
  obtain ⟨hfA, hfB⟩ := hf
  refine ⟨hfA, ?_⟩
  obtain ⟨g, hg, rfl⟩ := mem_mapInst.1 hfB
  refine mem_mapInst.2 ⟨g, hg, ?_⟩
  congr 1
  apply List.map_congr_left
  intro x hx
  apply h1 x (hB x (mem_adom.2 ⟨g, hg, hx⟩))
  exact hA _ (mem_adom.2 ⟨_, hfA, List.mem_map_of_mem hx⟩)

theorem card_symmDiff_add (A X : DBInstance) :
    (symmDiff A X).card + 2 * (A ∩ X).card = A.card + X.card := by
  rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter A X
  have h2 := Finset.card_sdiff_add_card_inter X A
  rw [Finset.inter_comm X A] at h2
  omega

theorem dist_eq {A B : DBInstance} {S V₁ : Set ℕ} {ρ ρ' : ℕ → ℕ}
    (hA : ∀ v ∈ adom A, v ∈ V₁) (hB : ∀ v ∈ adom B, v ∈ S) (hρ : Set.InjOn ρ S)
    (hρ' : Set.InjOn ρ' S) (h1 : ∀ x ∈ S, ρ x ∈ V₁ → ρ' x = ρ x)
    (h2 : ∀ x ∈ S, ρ' x ∈ V₁ → ρ x = ρ' x) :
    (symmDiff A (mapInst ρ B)).card = (symmDiff A (mapInst ρ' B)).card := by
  have hi : A ∩ mapInst ρ B = A ∩ mapInst ρ' B :=
    subset_antisymm (inter_sub hA hB h1) (inter_sub hA hB h2)
  have k1 := card_symmDiff_add A (mapInst ρ B)
  have k2 := card_symmDiff_add A (mapInst ρ' B)
  rw [card_mapInst hB hρ] at k1
  rw [card_mapInst hB hρ', ← hi] at k2
  omega

/-! ### Variables -/

theorem mem_vs_of_adom {q : CQ} {v : ℕ} (hv : v ∈ adom (canonInst q)) : v ∈ vs q := by
  obtain ⟨f, hf, hvf⟩ := mem_adom.1 hv
  simp only [vs, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨f, List.mem_toFinset.1 hf, hvf⟩

theorem mem_vs_of_ans {q : CQ} {v : ℕ} (hv : v ∈ q.answerVars) : v ∈ vs q := by
  simp [vs, hv]

theorem adom_mono {C I : DBInstance} (h : C ⊆ I) {v : ℕ} (hv : v ∈ adom C) : v ∈ adom I := by
  obtain ⟨f, hf, hvf⟩ := mem_adom.1 hv
  exact mem_adom.2 ⟨f, h hf, hvf⟩

/-- `sdCount` computes the size of the symmetric difference. -/
theorem sdCount_eq {L M : List Fact} (hL : L.Nodup) :
    sdCount L M = (symmDiff L.toFinset M.toFinset).card := by
  have hdd : ∀ f, f ∈ dd M ↔ f ∈ M := fun f => mem_selectDistinct_replicate
  have hddF : (dd M).toFinset = M.toFinset := by ext f; simp [hdd]
  have hn : (dd M).Nodup := nodup_selectDistinct _ _
  rw [← hddF, card_symmDiff_lists hL hn, sdCount]
  congr 2
  apply List.filter_congr
  intro f _
  simp [hdd]

theorem toFinset_map_mapF {V gl : List ℕ} {L : List Fact} :
    (L.map (mapF V gl)).toFinset = mapInst (app V gl) L.toFinset := by
  ext f; simp [mapInst, mapF]

/-! ### Soundness of the verifier -/

theorem core_of_coreB {q : CQ} {m : List Bool}
    (h : ∀ u : List Bool, u.length = (vs q).length * (vs q).length → coreB q m u = true) :
    IsCoreExample (sel q m).toFinset q.answerVars := by
  intro h' hh v hv
  set C := (sel q m).toFinset with hCdef
  let φ : ℕ → ℕ := fun x => if x ∈ adom C then h' x else x
  have hφ : ∀ x ∈ vs q, φ x ∈ vs q := by
    intro x hx
    by_cases hxa : x ∈ adom C
    · simp only [φ, hxa, ite_true]
      obtain ⟨f, hf, hxf⟩ := mem_adom.1 hxa
      have := hh.1 f hf
      exact mem_vs_of_adom (adom_mono (sel_sub q m)
        (mem_adom.2 ⟨_, this, List.mem_map_of_mem hxf⟩))
    · simp only [φ, hxa, ite_false]; exact hx
  obtain ⟨e, he, hdec⟩ := encode_exists (vs q) (vs q) φ hφ
  have happ : ∀ x ∈ vs q, app (vs q) (decodeL (vs q).length (vs q) e) x = φ x := by
    intro x hx; simpa using hdec [] x hx
  have hc := h e he
  simp only [coreB, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hhom : IsHom (app (vs q) (decodeL (vs q).length (vs q) e)) C q.answerVars C q.answerVars := by
    refine ⟨fun f hf => ?_, ?_⟩
    · have : f.2.map (app (vs q) (decodeL (vs q).length (vs q) e)) = f.2.map h' := by
        apply List.map_congr_left
        intro x hx
        have hxa : x ∈ adom C := mem_adom.2 ⟨f, hf, hx⟩
        rw [happ x (mem_vs_of_adom (adom_mono (sel_sub q m) hxa))]
        simp [φ, hxa]
      rw [this]; exact hh.1 f hf
    · rw [map_eq_self_iff]
      intro x hx
      rw [happ x (mem_vs_of_ans hx)]
      by_cases hxa : x ∈ adom C
      · simp only [φ, hxa, ite_true]; exact (map_eq_self_iff.1 hh.2) x hx
      · simp [φ, hxa]
  rcases hc with hc | hc
  · rw [← Bool.not_eq_true, homB_iff] at hc
    exact absurd hhom hc
  · obtain ⟨u, hu, hu'⟩ := surjB_iff.1 hc v hv
    refine ⟨u, hu, ?_⟩
    rw [happ u (mem_vs_of_adom (adom_mono (sel_sub q m) hu))] at hu'
    simp only [φ] at hu'
    split_ifs at hu' with h
    · exact hu'
    · exact absurd hu h

theorem isCoreOf_of {q : CQ} {m : List Bool} {gl : List ℕ}
    (hhom : homB (vs q) gl q.body (sel q m) q.answerVars = true)
    (h : ∀ u : List Bool, u.length = (vs q).length * (vs q).length → coreB q m u = true) :
    IsCoreOf (sel q m).toFinset (canonInst q) q.answerVars :=
  ⟨sel_sub q m, core_of_coreB h, ⟨_, homB_iff.1 hhom⟩,
    ⟨id, fun f hf => by simpa using sel_sub q m hf, by simp⟩⟩

theorem sound {a : Instance} {w : List Bool} (hw : Acc a w) : IsYes a := by
  obtain ⟨hV, hK1, hK2⟩ := hw
  simp only [V0, Bool.and_eq_true, decide_eq_true_eq] at hV
  obtain ⟨⟨⟨⟨⟨hwf, hg1⟩, hg2⟩, hinj⟩, hans⟩, hcnt⟩ := hV
  have hinj' : Set.InjOn (app (vs a.q2) (rl a w)) ↑(vs a.q2).toFinset := by
    rw [List.coe_toFinset]; exact injB_iff.1 hinj
  obtain ⟨σ, hσ⟩ := exists_perm_extend (vs a.q2).toFinset _ hinj'
  refine ⟨wfB_iff.1 hwf, (sel a.q1 w).toFinset, (sel a.q2 (m2 a w)).toFinset, σ,
    isCoreOf_of hg1 (fun u hu => hK1 u hu), isCoreOf_of hg2 (fun u hu => hK2 u hu), ?_, ?_⟩
  · rw [← hans]
    exact List.map_congr_left fun x hx => hσ x (List.mem_toFinset.2 (mem_vs_of_ans hx))
  · rw [mapInst_congr (h' := app (vs a.q2) (rl a w)) (fun v hv => hσ v
      (List.mem_toFinset.2 (mem_vs_of_adom (adom_mono (sel_sub _ _) hv)))), ← toFinset_map_mapF,
      ← sdCount_eq (sel_nodup _ _)]
    exact hcnt

/-! ### Completeness of the verifier -/

theorem coreB_of_core {q : CQ} {m : List Bool} (hC : IsCoreExample (sel q m).toFinset q.answerVars)
    (u : List Bool) : coreB q m u = true := by
  unfold coreB
  by_cases hh : homB (vs q) (decodeL (vs q).length (vs q) u) (sel q m) (sel q m) q.answerVars = true
  · rw [hh, Bool.not_true, Bool.false_or]
    exact surjB_iff.2 (hC _ (homB_iff.1 hh))
  · simp [hh]

theorem isHom_congr {h h' : ℕ → ℕ} {I J : DBInstance} {a b : List ℕ}
    (H : ∀ v, v ∈ adom I ∨ v ∈ a → h v = h' v) (hh : IsHom h I a J b) : IsHom h' I a J b := by
  refine ⟨fun f hf => ?_, ?_⟩
  · rw [← List.map_congr_left (fun x hx => H x (Or.inl (mem_adom.2 ⟨f, hf, hx⟩)))]
    exact hh.1 f hf
  · rw [← List.map_congr_left (fun x hx => H x (Or.inr hx))]
    exact hh.2

theorem maps_into_vs {q : CQ} {C : DBInstance} {φ : ℕ → ℕ} (hC : C ⊆ canonInst q)
    (hφ : IsHom φ (canonInst q) q.answerVars C q.answerVars) : ∀ x ∈ vs q, φ x ∈ vs q := by
  intro x hx
  simp only [vs, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨f, hf, hxf⟩
  · rw [(map_eq_self_iff.1 hφ.2) x hx]; exact mem_vs_of_ans hx
  · have := hφ.1 f (List.mem_toFinset.2 hf)
    exact mem_vs_of_adom (mem_adom.2 ⟨_, hC this, List.mem_map_of_mem hxf⟩)

theorem complete {a : Instance} (hy : IsYes a) : ∃ w, w.length = NN a ∧ Acc a w := by
  obtain ⟨hwf, C₁, C₂, ρ, hC₁, hC₂, hρa, hcard⟩ := hy
  obtain ⟨φ₁, hφ₁⟩ := hC₁.2.2.1
  obtain ⟨φ₂, hφ₂⟩ := hC₂.2.2.1
  obtain ⟨e₁, he₁, hd₁⟩ := encode_exists (vs a.q1) (vs a.q1) φ₁ (maps_into_vs hC₁.1 hφ₁)
  obtain ⟨e₂, he₂, hd₂⟩ := encode_exists (vs a.q2) (vs a.q2) φ₂ (maps_into_vs hC₂.1 hφ₂)
  let F := (vs a.q1).sum + 1
  let ρ'' : ℕ → ℕ := fun x => if ρ x ∈ vs a.q1 then ρ x else F + (vs a.q2).idxOf x
  have hF : ∀ x ∈ vs a.q1, x < F := fun x hx => Nat.lt_succ_of_le (List.le_sum_of_mem hx)
  have hρ''T : ∀ x ∈ vs a.q2, ρ'' x ∈ tgt a.q1 a.q2 := by
    intro x hx
    simp only [ρ'', tgt, List.mem_append]
    split_ifs with h
    · exact Or.inl h
    · right
      simp only [fresh, List.mem_map, List.mem_range]
      exact ⟨(vs a.q2).idxOf x, List.idxOf_lt_length_iff.2 hx, rfl⟩
  obtain ⟨e₃, he₃, hd₃⟩ := encode_exists (vs a.q2) (tgt a.q1 a.q2) ρ'' hρ''T
  set m₁ := a.q1.body.map (fun f => decide (f ∈ C₁)) with hm₁
  set m₂ := a.q2.body.map (fun f => decide (f ∈ C₂)) with hm₂
  set w := m₁ ++ (m₂ ++ (e₁ ++ (e₂ ++ e₃))) with hw
  have lm₁ : m₁.length = a.q1.body.length := by simp [hm₁]
  have lm₂ : m₂.length = a.q2.body.length := by simp [hm₂]
  have hdrop1 : m2 a w = m₂ ++ (e₁ ++ (e₂ ++ e₃)) := by
    simp only [m2, hw]; rw [← lm₁, List.drop_left]
  have hdrop2 : w.drop (o2 a) = e₁ ++ (e₂ ++ e₃) := by
    simp only [o2, hw]; rw [← lm₁, ← lm₂, ← List.drop_drop, List.drop_left, List.drop_left]
  have hdrop3 : w.drop (o3 a) = e₂ ++ e₃ := by
    simp only [o3]; rw [← List.drop_drop, hdrop2, ← he₁, List.drop_left]
  have hdrop4 : w.drop (o4 a) = e₃ ++ [] := by
    simp only [o4]; rw [← List.drop_drop, hdrop3, ← he₂, List.drop_left, List.append_nil]
  have hsel1 : (sel a.q1 w).toFinset = C₁ := by
    ext f; rw [List.mem_toFinset, hw, sel_mask hC₁.1]
  have hsel2 : (sel a.q2 (m2 a w)).toFinset = C₂ := by
    ext f; rw [List.mem_toFinset, hdrop1, sel_mask hC₂.1]
  have hg1 : ∀ x ∈ vs a.q1, app (vs a.q1) (g1l a w) x = φ₁ x := by
    intro x hx; rw [g1l, hdrop2]; exact hd₁ _ x hx
  have hg2 : ∀ x ∈ vs a.q2, app (vs a.q2) (g2l a w) x = φ₂ x := by
    intro x hx; rw [g2l, hdrop3]; exact hd₂ _ x hx
  have hr : ∀ x ∈ vs a.q2, app (vs a.q2) (rl a w) x = ρ'' x := by
    intro x hx; rw [rl, hdrop4]; exact hd₃ _ x hx
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hw]
    simp only [List.length_append, lm₁, lm₂, he₁, he₂, he₃, NN, o4, o3, o2]
    ring
  · simp only [V0, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨wfB_iff.2 hwf, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [homB_iff, hsel1]
      refine isHom_congr (fun v hv => ?_) hφ₁
      rcases hv with hv | hv
      · exact (hg1 v (mem_vs_of_adom hv)).symm
      · exact (hg1 v (mem_vs_of_ans hv)).symm
    · rw [homB_iff, hsel2]
      refine isHom_congr (fun v hv => ?_) hφ₂
      rcases hv with hv | hv
      · exact (hg2 v (mem_vs_of_adom hv)).symm
      · exact (hg2 v (mem_vs_of_ans hv)).symm
    · rw [injB_iff]
      intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq] at hx hy
      rw [hr x hx, hr y hy] at hxy
      simp only [ρ''] at hxy
      split_ifs at hxy with h1 h2 h2
      · exact ρ.injective hxy
      · exact absurd (hxy ▸ h1) (fun h => by have := hF _ h; omega)
      · exact absurd (hxy.symm ▸ h2) (fun h => by have := hF _ h; omega)
      · have := congrArg (fun i => (vs a.q2).getD i 0) (Nat.add_left_cancel hxy)
        rwa [getD_idxOf hx, getD_idxOf hy] at this
    · rw [← hρa]
      apply List.map_congr_left
      intro x hx
      rw [hr x (mem_vs_of_ans hx)]
      have : ρ x ∈ vs a.q1 := mem_vs_of_ans (hρa ▸ List.mem_map_of_mem hx)
      simp [ρ'', this]
    · rw [sdCount_eq (sel_nodup _ _), toFinset_map_mapF, hsel1, hsel2,
        mapInst_congr (h' := ρ'') (fun v hv => hr v
          (mem_vs_of_adom (adom_mono hC₂.1 hv)))]
      rw [← dist_eq (S := {x | x ∈ vs a.q2}) (V₁ := {x | x ∈ vs a.q1})
        (fun v hv => mem_vs_of_adom (adom_mono hC₁.1 hv))
        (fun v hv => mem_vs_of_adom (adom_mono hC₂.1 hv)) (ρ.injective.injOn)]
      · exact hcard
      · intro x hx y hy hxy
        simp only [Set.mem_ofPred_eq] at hx hy
        simp only [ρ''] at hxy
        split_ifs at hxy with h1 h2 h2
        · exact ρ.injective hxy
        · exact absurd (hxy ▸ h1) (fun h => by have := hF _ h; omega)
        · exact absurd (hxy.symm ▸ h2) (fun h => by have := hF _ h; omega)
        · have := congrArg (fun i => (vs a.q2).getD i 0) (Nat.add_left_cancel hxy)
          rwa [getD_idxOf hx, getD_idxOf hy] at this
      · intro x _ hx
        simp only [Set.mem_ofPred_eq] at hx
        simp [ρ'', hx]
      · intro x _ hx
        simp only [Set.mem_ofPred_eq] at hx
        by_cases h : ρ x ∈ vs a.q1
        · simp [ρ'', h]
        · exfalso
          simp only [ρ'', h, ite_false] at hx
          have := hF _ hx
          omega
  · intro u _
    exact coreB_of_core (by rw [hsel1]; exact hC₁.2.1) u
  · intro u _
    exact coreB_of_core (q := a.q2) (m := m2 a w) (by rw [hsel2]; exact hC₂.2.1) u

theorem hiff (a : Instance) : IsYes a ↔ ∃ w : List Bool, w.length = NN a ∧ Acc a w :=
  ⟨complete, fun ⟨_, _, hw⟩ => sound hw⟩

theorem sigma2 : {i | IsYes i} ∈ Cslib.Complexity.SigmaP 2 Spec.enc := sigma2_of hiff

end Up
