import Proof.Product

/-!
# Correctness of the checks
-/

namespace Proof

open Problem

theorem mem_vars_head {Q : RCQ} {v : ℕ} (hv : v ∈ Q.1) : v ∈ vars Q :=
  List.mem_append_left _ hv

theorem mem_vars_body {Q : RCQ} {α : RFact} {v : ℕ} (hα : α ∈ Q.2) (hv : v ∈ α.2) :
    v ∈ vars Q :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨α, hα, hv⟩)

theorem homOK_sound {Q : RCQ} {S : List ((REx × ℕ) × ℕ)} {e : REx} (h : homOK Q S e = true) :
    HomL Q.2 Q.1 e.1 e.2 (fun v => lk S (e, v)) := by
  simp only [homOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

def homKeys (Q : RCQ) (L : List REx) : List (REx × ℕ) :=
  L.flatMap fun e => (vars Q).map fun v => (e, v)

def homList (Q : RCQ) (L : List REx) (H : REx → ℕ → ℕ) : List ((REx × ℕ) × ℕ) :=
  (homKeys Q L).map fun k => (k, H k.1 k.2)

theorem homList_ok {Q : RCQ} {L : List REx} {H : REx → ℕ → ℕ} {e : REx} (he : e ∈ L)
    (hH : HomL Q.2 Q.1 e.1 e.2 (H e)) : homOK Q (homList Q L H) e = true := by
  have hlk : ∀ v ∈ vars Q, lk (homList Q L H) (e, v) = H e v := fun v hv =>
    lk_graph (fun k : REx × ℕ => H k.1 k.2)
      (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨v, hv, rfl⟩⟩)
  simp only [homOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro α hα
    have : α.2.map (fun v => lk (homList Q L H) (e, v)) = α.2.map (H e) :=
      List.map_congr_left fun v hv => hlk v (mem_vars_body hα hv)
    rw [this]
    exact hH.1 α hα
  · rw [List.map_congr_left (fun v hv => hlk v (mem_vars_head hv))]
    exact hH.2

theorem homList_sub {Q : RCQ} {L L0 : List REx} {H : REx → ℕ → ℕ}
    (hH : ∀ e ∈ L, HomL Q.2 Q.1 e.1 e.2 (H e)) (hL : ∀ e ∈ L, e ∈ L0) :
    ∀ a ∈ homList Q L H, a ∈ homCands Q L0 := by
  intro a ha
  simp only [homList, homKeys, List.mem_map, List.mem_flatMap] at ha
  obtain ⟨_, ⟨e, he, v, hv, rfl⟩, rfl⟩ := ha
  simp only [homCands, List.mem_flatMap, List.mem_map]
  refine ⟨e, hL e he, v, hv, H e v, ?_, rfl⟩
  simp only [adomR, List.mem_append, List.mem_flatMap]
  rcases List.mem_append.1 hv with hv | hv
  · right
    rw [← (hH e he).2]
    exact List.mem_map.2 ⟨v, hv, rfl⟩
  · left
    obtain ⟨α, hα, hvα⟩ := List.mem_flatMap.1 hv
    exact ⟨_, (hH e he).1 α hα, List.mem_map.2 ⟨v, hvα, rfl⟩⟩

theorem check2_congr (R : RInst) {l1 l2 : List ((REx × ℕ) × ℕ)} (h : ∀ a, a ∈ l1 ↔ a ∈ l2) :
    check2 (R, l1) = check2 (R, l2) := by
  unfold check2
  rw [functional_congr h]
  cases hf : functional l2
  · rfl
  · have := lk_congr h (by rwa [functional_congr h])
    simp only [homOK, this]

theorem check4_congr (R : RInst) {l1 l2 : List ((REx × ℕ) × ℕ)} (h : ∀ a, a ∈ l1 ↔ a ∈ l2) :
    check4 (R, l1) = check4 (R, l2) := by
  unfold check4
  rw [functional_congr h]
  cases hf : functional l2
  · rfl
  · have := lk_congr h (by rwa [functional_congr h])
    simp only [homOK, this]

theorem check2_iff (R : RInst) :
    (∃ l, (∀ a ∈ l, a ∈ homCands R.2.2 (exs R)) ∧ check2 (R, l) = true) ↔
      ∀ e ∈ exs R, ∃ h, HomL R.2.2.2 R.2.2.1 e.1 e.2 h := by
  constructor
  · rintro ⟨l, -, hl⟩ e he
    simp only [check2, Bool.and_eq_true, List.all_eq_true] at hl
    exact ⟨_, homOK_sound (hl.2 e he)⟩
  · intro hH
    classical
    let H : REx → ℕ → ℕ := fun e =>
      if h : ∃ h, HomL R.2.2.2 R.2.2.1 e.1 e.2 h then h.choose else id
    have hH' : ∀ e ∈ exs R, HomL R.2.2.2 R.2.2.1 e.1 e.2 (H e) := fun e he => by
      simp only [H, hH e he, ↓reduceDIte]
      exact (hH e he).choose_spec
    refine ⟨homList R.2.2 (exs R) H, homList_sub hH' fun _ h => h, ?_⟩
    simp only [check2, Bool.and_eq_true, List.all_eq_true]
    exact ⟨functional_graph _ _, fun e he => homList_ok he (hH' e he)⟩

theorem check4_iff (R : RInst) :
    (∃ l, (∀ a ∈ l, a ∈ homCands R.2.2 R.2.1.2) ∧ check4 (R, l) = true) ↔
      ∃ e ∈ R.2.1.2, ∃ h, HomL R.2.2.2 R.2.2.1 e.1 e.2 h := by
  constructor
  · rintro ⟨l, -, hl⟩
    simp only [check4, Bool.and_eq_true, List.any_eq_true] at hl
    obtain ⟨e, he, hok⟩ := hl.2
    exact ⟨e, he, _, homOK_sound hok⟩
  · rintro ⟨e0, he0, h0, hh0⟩
    have hH' : ∀ e ∈ [e0], HomL R.2.2.2 R.2.2.1 e.1 e.2 ((fun _ => h0) e) := by
      intro e he
      rw [List.mem_singleton.1 he]
      exact hh0
    refine ⟨homList R.2.2 [e0] (fun _ => h0), homList_sub hH' ?_, ?_⟩
    · intro e he
      rw [List.mem_singleton.1 he]
      exact he0
    · simp only [check4, Bool.and_eq_true, List.any_eq_true]
      exact ⟨functional_graph _ _, e0, he0, homList_ok List.mem_cons_self hh0⟩

/-! ### The product check -/

theorem check3_congr (b : ℕ) (R : RInst) {l1 l2 : List (List ℕ × ℕ)}
    (h : ∀ a, a ∈ l1 ↔ a ∈ l2) : check3 b (R, l1) = check3 b (R, l2) := by
  unfold check3
  rw [functional_congr h]
  cases hf : functional l2
  · rfl
  · have := lk_congr h (by rwa [functional_congr h])
    simp only [this]

theorem check3_iff (b : ℕ) (R : RInst) :
    (∃ l, (∀ a ∈ l, a ∈ cands3 b R) ∧ check3 b (R, l) = true) ↔
      ∃ g : List ℕ → ℕ, (∀ c ∈ combos b R, ((patom c).1, (patom c).2.map g) ∈ R.2.2.2) ∧
        (headT b R).map g = R.2.2.1 := by
  constructor
  · rintro ⟨l, -, hl⟩
    simp only [check3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
    exact ⟨lk l, hl.1.2, hl.2⟩
  · rintro ⟨g, hg1, hg2⟩
    set E := elemsL (b + 1) R.1.1.length (exsT b R) with hE
    have hatomE : ∀ c ∈ combos b R, ∀ t ∈ (patom c).2, t ∈ E := fun c hc t ht =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, ht⟩)
    have hheadE : ∀ t ∈ headT b R, t ∈ E := fun t ht => List.mem_append_right _ ht
    refine ⟨E.map fun t => (t, g t), ?_, ?_⟩
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      simp only [cands3, List.mem_flatMap, List.mem_map]
      refine ⟨t, ht, g t, ?_, rfl⟩
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨c, hc, htc⟩ := List.mem_flatMap.1 ht
        exact mem_vars_body (hg1 c hc) (List.mem_map.2 ⟨t, htc, rfl⟩)
      · apply mem_vars_head
        rw [← hg2]
        exact List.mem_map.2 ⟨t, ht, rfl⟩
    · simp only [check3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨⟨functional_graph _ _, fun c hc => ?_⟩, ?_⟩
      · rw [List.map_congr_left fun t ht => lk_graph g (hatomE c hc t ht)]
        exact hg1 c hc
      · rw [List.map_congr_left fun t ht => lk_graph g (hheadE t ht)]
        exact hg2

end Proof
