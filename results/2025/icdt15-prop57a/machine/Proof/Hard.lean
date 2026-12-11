import Proof.HardBasic

open Cslib.Complexity Problem

namespace Hard

/-- The clique condition through index maps. -/
def HasCl (G : Graph) (k : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i < k, c i ∈ G.vertices) ∧
    ∀ i < k, ∀ j < k, i ≠ j → G.toSimpleGraph.Adj (c i) (c j)

variable {G1 G2 : Graph} {k1 k2 : ℕ}

theorem mem_I1 {f : Fact} : f ∈ canonInst (p1 G1 G2 k1 k2) ↔
    f ∈ tFacts G1 0 1 0 ∨ f ∈ sFacts k1 0 1 2 ∨ f ∈ tFacts G2 2 3 1 ∨ f ∈ sFacts k2 2 3 3 := by
  simp [canonInst, p1]

theorem mem_I2 {f : Fact} : f ∈ canonInst (p2 G1 G2 k2) ↔
    f ∈ tFacts G1 0 1 0 ∨ f ∈ tFacts G2 2 3 1 ∨ f ∈ sFacts k2 2 3 3 ∨ f ∈ marks k2 := by
  simp [canonInst, p2]

/-- The full case split of a fact of `I₂`. -/
theorem I2_cases {f : Fact} (hf : f ∈ canonInst (p2 G1 G2 k2)) :
    (∃ v ∈ G1.vertices, f = (1, [tg 0 v])) ∨ (∃ v ∈ G1.vertices, f = (tg 0 (v+1), [tg 0 v])) ∨
    (∃ u ∈ G1.vertices, ∃ v ∈ G1.vertices, G1.toSimpleGraph.Adj u v ∧
      f = (0, [tg 0 u, tg 0 v])) ∨
    (∃ v ∈ G2.vertices, f = (3, [tg 1 v])) ∨ (∃ v ∈ G2.vertices, f = (tg 1 (v+1), [tg 1 v])) ∨
    (∃ u ∈ G2.vertices, ∃ v ∈ G2.vertices, G2.toSimpleGraph.Adj u v ∧
      f = (2, [tg 1 u, tg 1 v])) ∨
    (∃ i < k2, f = (3, [tg 3 i])) ∨ (∃ i < k2, ∃ j < k2, i ≠ j ∧ f = (2, [tg 3 i, tg 3 j])) ∨
    (∃ i < k2, f = (tg 2 (i+1), [tg 3 i])) := by
  simpa only [mem_I2, mem_tFacts, mem_sFacts, mem_marks, or_assoc] using hf

/-- The full case split of a fact of `I₁`. -/
theorem I1_cases {f : Fact} (hf : f ∈ canonInst (p1 G1 G2 k1 k2)) :
    (∃ v ∈ G1.vertices, f = (1, [tg 0 v])) ∨ (∃ v ∈ G1.vertices, f = (tg 0 (v+1), [tg 0 v])) ∨
    (∃ u ∈ G1.vertices, ∃ v ∈ G1.vertices, G1.toSimpleGraph.Adj u v ∧
      f = (0, [tg 0 u, tg 0 v])) ∨
    (∃ i < k1, f = (1, [tg 2 i])) ∨ (∃ i < k1, ∃ j < k1, i ≠ j ∧ f = (0, [tg 2 i, tg 2 j])) ∨
    (∃ v ∈ G2.vertices, f = (3, [tg 1 v])) ∨ (∃ v ∈ G2.vertices, f = (tg 1 (v+1), [tg 1 v])) ∨
    (∃ u ∈ G2.vertices, ∃ v ∈ G2.vertices, G2.toSimpleGraph.Adj u v ∧
      f = (2, [tg 1 u, tg 1 v])) ∨
    (∃ i < k2, f = (3, [tg 3 i])) ∨ (∃ i < k2, ∃ j < k2, i ≠ j ∧ f = (2, [tg 3 i, tg 3 j])) := by
  simpa only [mem_I1, mem_tFacts, mem_sFacts, or_assoc] using hf

theorem I1_sym {f : Fact} (hf : f ∈ canonInst (p1 G1 G2 k1 k2)) (i : ℕ) : f.1 ≠ tg 2 (i+1) := by
  rcases I1_cases hf with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨u, -, v, -, -, rfl⟩ | ⟨v, -, rfl⟩ |
    ⟨u, -, v, -, -, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨u, -, v, -, -, rfl⟩ | ⟨v, -, rfl⟩ |
    ⟨u, -, v, -, -, rfl⟩ <;> simp [tg] <;> omega


theorem tg_mod {e : ℕ} (he : e < 4) (v : ℕ) : tg e v % 4 = e := by unfold tg; omega
theorem tg_div {e : ℕ} (he : e < 4) (v : ℕ) : tg e v / 4 = v := by unfold tg; omega
theorem tg_inj {e e' v v' : ℕ} (he : e < 4) (he' : e' < 4) : tg e v = tg e' v' ↔ e = e' ∧ v = v' := by
  unfold tg; omega

theorem fix_of_marker {I : DBInstance} {h : ℕ → ℕ} (hh : ∀ f ∈ I, (f.1, f.2.map h) ∈ I)
    {s x : ℕ} (hs : (s, [x]) ∈ I) (hu : ∀ y, (s, [y]) ∈ I → y = x) : h x = x :=
  hu _ (by simpa using hh _ hs)

/-! ### Rigidity of `I₂` -/

section I2
variable {G1 G2 : Graph} {k2 : ℕ}

theorem uniq2_T1 {u y : ℕ} (hf : (tg 0 (u+1), [y]) ∈ canonInst (p2 G1 G2 k2)) : y = tg 0 u := by
  rcases I2_cases hf with ⟨v, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, he⟩ |
    ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ <;>
    simp [tg] at he ⊢ <;> omega

theorem uniq2_T2 {u y : ℕ} (hf : (tg 1 (u+1), [y]) ∈ canonInst (p2 G1 G2 k2)) : y = tg 1 u := by
  rcases I2_cases hf with ⟨v, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, he⟩ |
    ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ <;>
    simp [tg] at he ⊢ <;> omega

theorem uniq2_M {u y : ℕ} (hf : (tg 2 (u+1), [y]) ∈ canonInst (p2 G1 G2 k2)) : y = tg 3 u := by
  rcases I2_cases hf with ⟨v, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, he⟩ |
    ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ <;>
    simp [tg] at he ⊢ <;> omega

theorem I2_fix {h : ℕ → ℕ} (hh : ∀ f ∈ canonInst (p2 G1 G2 k2), (f.1, f.2.map h) ∈ canonInst (p2 G1 G2 k2))
    {v : ℕ} (hv : v ∈ adom (canonInst (p2 G1 G2 k2))) : h v = v := by
  have f1 : ∀ w ∈ G1.vertices, h (tg 0 w) = tg 0 w := fun w hw =>
    fix_of_marker hh (mem_I2.2 (Or.inl (mem_tFacts.2 (Or.inr (Or.inl ⟨w, hw, rfl⟩)))))
      (fun _ hy => uniq2_T1 hy)
  have f2 : ∀ w ∈ G2.vertices, h (tg 1 w) = tg 1 w := fun w hw =>
    fix_of_marker hh (mem_I2.2 (Or.inr (Or.inl (mem_tFacts.2 (Or.inr (Or.inl ⟨w, hw, rfl⟩))))))
      (fun _ hy => uniq2_T2 hy)
  have f3 : ∀ i < k2, h (tg 3 i) = tg 3 i := fun i hi =>
    fix_of_marker hh (mem_I2.2 (Or.inr (Or.inr (Or.inr (mem_marks.2 ⟨i, hi, rfl⟩)))))
      (fun _ hy => uniq2_M hy)
  obtain ⟨f, hf, hvf⟩ := mem_adom.1 hv
  rcases I2_cases hf with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, -, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, -, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, -, rfl⟩ | ⟨w, hw, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvf <;>
    rcases hvf with rfl | rfl <;> first | exact f1 _ ‹_› | exact f2 _ ‹_› | exact f3 _ ‹_›

theorem I2_core : IsCoreExample (canonInst (p2 G1 G2 k2)) [] :=
  fun _ hh v hv => ⟨v, hv, I2_fix hh.1 hv⟩

end I2

/-! ### The core of `p₁` when `G₁` has a `k₁`-clique and `G₂` has no `k₂`-clique -/

section C1y
variable {G1 G2 : Graph} {k1 k2 : ℕ}

def C1y (G1 G2 : Graph) (k2 : ℕ) : DBInstance :=
  (tFacts G1 0 1 0 ++ tFacts G2 2 3 1 ++ sFacts k2 2 3 3).toFinset

theorem mem_C1y {f : Fact} : f ∈ C1y G1 G2 k2 ↔
    f ∈ tFacts G1 0 1 0 ∨ f ∈ tFacts G2 2 3 1 ∨ f ∈ sFacts k2 2 3 3 := by
  simp [C1y]

theorem C1y_cases {f : Fact} (hf : f ∈ C1y G1 G2 k2) :
    (∃ v ∈ G1.vertices, f = (1, [tg 0 v])) ∨ (∃ v ∈ G1.vertices, f = (tg 0 (v+1), [tg 0 v])) ∨
    (∃ u ∈ G1.vertices, ∃ v ∈ G1.vertices, G1.toSimpleGraph.Adj u v ∧
      f = (0, [tg 0 u, tg 0 v])) ∨
    (∃ v ∈ G2.vertices, f = (3, [tg 1 v])) ∨ (∃ v ∈ G2.vertices, f = (tg 1 (v+1), [tg 1 v])) ∨
    (∃ u ∈ G2.vertices, ∃ v ∈ G2.vertices, G2.toSimpleGraph.Adj u v ∧
      f = (2, [tg 1 u, tg 1 v])) ∨
    (∃ i < k2, f = (3, [tg 3 i])) ∨ (∃ i < k2, ∃ j < k2, i ≠ j ∧ f = (2, [tg 3 i, tg 3 j])) := by
  simpa only [mem_C1y, mem_tFacts, mem_sFacts, or_assoc] using hf

theorem C1y_sub_I1 : C1y G1 G2 k2 ⊆ canonInst (p1 G1 G2 k1 k2) := by
  intro f hf
  rw [mem_C1y] at hf
  rw [mem_I1]
  tauto

theorem C1y_sub_I2 : C1y G1 G2 k2 ⊆ canonInst (p2 G1 G2 k2) := by
  intro f hf
  rw [mem_C1y] at hf
  rw [mem_I2]
  tauto

theorem uniqC_T1 {u y : ℕ} (hf : (tg 0 (u+1), [y]) ∈ C1y G1 G2 k2) : y = tg 0 u := by
  rcases C1y_cases hf with ⟨v, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, he⟩ |
    ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ <;>
    simp [tg] at he ⊢ <;> omega

theorem uniqC_T2 {u y : ℕ} (hf : (tg 1 (u+1), [y]) ∈ C1y G1 G2 k2) : y = tg 1 u := by
  rcases C1y_cases hf with ⟨v, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, he⟩ |
    ⟨a, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ <;>
    simp [tg] at he ⊢ <;> omega

/-- Facts of `C1y` with the vertex symbol `3`. -/
theorem C1y_W {y : ℕ} (hf : (3, [y]) ∈ C1y G1 G2 k2) :
    (∃ u ∈ G2.vertices, y = tg 1 u) ∨ (∃ j < k2, y = tg 3 j) := by
  rcases C1y_cases hf with ⟨v, -, he⟩ | ⟨v, -, he⟩ | ⟨a, -, v, -, -, he⟩ | ⟨v, hv, he⟩ | ⟨v, -, he⟩ |
    ⟨a, -, v, -, -, he⟩ | ⟨v, hv, he⟩ | ⟨a, -, v, -, -, he⟩
  all_goals simp at he
  all_goals try (simp only [tg] at he; omega)
  · exact Or.inl ⟨v, hv, he⟩
  · exact Or.inr ⟨v, hv, he⟩

/-- Facts of `C1y` with the edge symbol `2`. -/
theorem C1y_E {a b : ℕ} (hf : (2, [a, b]) ∈ C1y G1 G2 k2) :
    (∃ u ∈ G2.vertices, ∃ v ∈ G2.vertices, G2.toSimpleGraph.Adj u v ∧ a = tg 1 u ∧ b = tg 1 v) ∨
    (∃ i < k2, ∃ j < k2, i ≠ j ∧ a = tg 3 i ∧ b = tg 3 j) := by
  rcases C1y_cases hf with ⟨v, -, he⟩ | ⟨v, -, he⟩ | ⟨u, -, v, -, -, he⟩ | ⟨v, -, he⟩ | ⟨v, -, he⟩ |
    ⟨u, hu, v, hv, hadj, he⟩ | ⟨v, -, he⟩ | ⟨u, hu, v, hv, huv, he⟩
  all_goals simp at he
  all_goals try (simp [tg] at he; omega)
  · exact Or.inl ⟨u, hu, v, hv, hadj, he.1, he.2⟩
  · exact Or.inr ⟨u, hu, v, hv, huv, he.1, he.2⟩

theorem C1y_core (hB : ¬ HasCl G2 k2) : IsCoreExample (C1y G1 G2 k2) [] := by
  intro h hh
  have hh' := hh.1
  have f1 : ∀ w ∈ G1.vertices, h (tg 0 w) = tg 0 w := fun w hw =>
    fix_of_marker hh' (mem_C1y.2 (Or.inl (mem_tFacts.2 (Or.inr (Or.inl ⟨w, hw, rfl⟩)))))
      (fun _ hy => uniqC_T1 hy)
  have f2 : ∀ w ∈ G2.vertices, h (tg 1 w) = tg 1 w := fun w hw =>
    fix_of_marker hh' (mem_C1y.2 (Or.inr (Or.inl (mem_tFacts.2 (Or.inr (Or.inl ⟨w, hw, rfl⟩))))))
      (fun _ hy => uniqC_T2 hy)
  have hW : ∀ i < k2, (3, [h (tg 3 i)]) ∈ C1y G1 G2 k2 := fun i hi => by
    simpa using hh' _ (mem_C1y.2 (Or.inr (Or.inr (mem_sFacts.2 (Or.inl ⟨i, hi, rfl⟩)))))
  have hE : ∀ i < k2, ∀ j < k2, i ≠ j → (2, [h (tg 3 i), h (tg 3 j)]) ∈ C1y G1 G2 k2 :=
    fun i hi j hj hij => by
      simpa using hh' _ (mem_C1y.2 (Or.inr (Or.inr (mem_sFacts.2
        (Or.inr ⟨i, hi, j, hj, hij, rfl⟩)))))
  -- no clique variable is sent to a vertex of `G₂`
  have hnot : ∀ i0 < k2, ¬ ∃ u ∈ G2.vertices, h (tg 3 i0) = tg 1 u := by
    rintro i0 hi0 ⟨u0, hu0, he0⟩
    have hall : ∀ j < k2, ∃ u ∈ G2.vertices, h (tg 3 j) = tg 1 u := by
      intro j hj
      by_cases hji : j = i0
      · subst hji; exact ⟨u0, hu0, he0⟩
      · have := hE i0 hi0 j hj (Ne.symm hji)
        rw [he0] at this
        rcases C1y_E this with ⟨u, -, v, hv, -, -, hb⟩ | ⟨i, -, j', -, -, ha, -⟩
        · exact ⟨v, hv, hb⟩
        · simp [tg] at ha; omega
    apply hB
    refine ⟨fun j => h (tg 3 j) / 4, fun j hj => ?_, fun i hi j hj hij => ?_⟩
    · obtain ⟨u, hu, he⟩ := hall j hj
      simp only [he, tg_div (by norm_num : 1 < 4)]
      exact hu
    · have := hE i hi j hj hij
      rcases C1y_E this with ⟨u, -, v, -, hadj, ha, hb⟩ | ⟨i', -, j', -, -, ha, -⟩
      · simp only [ha, hb, tg_div (by norm_num : 1 < 4)]
        exact hadj
      · obtain ⟨u, -, he⟩ := hall i hi
        rw [he] at ha
        simp [tg] at ha; omega
  have hz : ∀ i < k2, ∃ j < k2, h (tg 3 i) = tg 3 j := by
    intro i hi
    rcases C1y_W (hW i hi) with hu | hj
    · exact absurd hu (hnot i hi)
    · exact hj
  -- the induced map on clique indices is a bijection
  have hsurj : ∀ j0 < k2, ∃ i < k2, h (tg 3 i) = tg 3 j0 := by
    intro j0 hj0
    have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range k2) (t := Finset.range k2)
      (fun i _ => h (tg 3 i) / 4)
      (fun i hi => by
        obtain ⟨j, hj, he⟩ := hz i (Finset.mem_range.1 hi)
        simp [he, tg_div (by norm_num : 3 < 4), hj])
      (fun i₁ i₂ hi₁ hi₂ heq => by
        by_contra hne
        obtain ⟨j₁, -, he₁⟩ := hz i₁ (Finset.mem_range.1 hi₁)
        obtain ⟨j₂, -, he₂⟩ := hz i₂ (Finset.mem_range.1 hi₂)
        have hE' := hE i₁ (Finset.mem_range.1 hi₁) i₂ (Finset.mem_range.1 hi₂) hne
        simp only [he₁, he₂, tg_div (by norm_num : 3 < 4)] at heq hE'
        subst heq
        rcases C1y_E hE' with ⟨u, -, v, -, hadj, ha, hb⟩ | ⟨a, -, b, -, hab, ha, hb⟩
        · simp [tg] at ha; omega
        · rw [tg_inj (by norm_num) (by norm_num)] at ha hb
          exact hab (ha.2.symm.trans hb.2))
      le_rfl j0 (Finset.mem_range.2 hj0)
    obtain ⟨i, hi, he⟩ := this
    obtain ⟨j, -, hj⟩ := hz i (Finset.mem_range.1 hi)
    refine ⟨i, Finset.mem_range.1 hi, ?_⟩
    rw [hj] at he ⊢
    rw [tg_div (by norm_num)] at he
    rw [he]
  have hz3 : ∀ j < k2, ∃ u ∈ adom (C1y G1 G2 k2), h u = tg 3 j := by
    intro j hj
    obtain ⟨i, hi, he⟩ := hsurj j hj
    exact ⟨tg 3 i, mem_adom.2 ⟨(3, [tg 3 i]), mem_C1y.2 (Or.inr (Or.inr (mem_sFacts.2
      (Or.inl ⟨i, hi, rfl⟩)))), by simp⟩, he⟩
  intro v hv
  obtain ⟨f, hf, hvf⟩ := mem_adom.1 hv
  rcases C1y_cases hf with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, -, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, -, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, -, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvf <;>
    rcases hvf with rfl | rfl
  all_goals try first
    | exact ⟨_, hv, f1 _ ‹_›⟩
    | exact ⟨_, hv, f2 _ ‹_›⟩
  all_goals exact hz3 _ ‹_›

theorem hom_I1_C1y (hA : HasCl G1 k1) :
    HomTo (canonInst (p1 G1 G2 k1 k2)) [] (C1y G1 G2 k2) [] := by
  obtain ⟨c, hc, hadj⟩ := hA
  have m0 := tg_mod (e := 0) (by norm_num)
  have m1 := tg_mod (e := 1) (by norm_num)
  have m2 := tg_mod (e := 2) (by norm_num)
  have m3 := tg_mod (e := 3) (by norm_num)
  have d2 := tg_div (e := 2) (by norm_num)
  refine ⟨fun v => if v % 4 = 2 then tg 0 (c (v / 4)) else v, fun f hf => ?_, rfl⟩
  rcases I1_cases hf with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, hadj', rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨i, hi, j, hj, hij, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, hadj', rfl⟩ |
    ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, rfl⟩ <;>
    simp only [List.map_cons, List.map_nil, m0, m1, m2, m3, d2] <;> norm_num
  · exact mem_C1y.2 (Or.inl (mem_tFacts.2 (Or.inl ⟨w, hw, rfl⟩)))
  · exact mem_C1y.2 (Or.inl (mem_tFacts.2 (Or.inr (Or.inl ⟨w, hw, rfl⟩))))
  · exact mem_C1y.2 (Or.inl (mem_tFacts.2 (Or.inr (Or.inr ⟨a, ha, w, hw, hadj', rfl⟩))))
  · exact mem_C1y.2 (Or.inl (mem_tFacts.2 (Or.inl ⟨c i, hc i hi, rfl⟩)))
  · exact mem_C1y.2 (Or.inl (mem_tFacts.2 (Or.inr (Or.inr
      ⟨c i, hc i hi, c j, hc j hj, hadj i hi j hj hij, rfl⟩))))
  · exact mem_C1y.2 (Or.inr (Or.inl (mem_tFacts.2 (Or.inl ⟨w, hw, rfl⟩))))
  · exact mem_C1y.2 (Or.inr (Or.inl (mem_tFacts.2 (Or.inr (Or.inl ⟨w, hw, rfl⟩)))))
  · exact mem_C1y.2 (Or.inr (Or.inl (mem_tFacts.2 (Or.inr (Or.inr ⟨a, ha, w, hw, hadj', rfl⟩)))))
  · exact mem_C1y.2 (Or.inr (Or.inr (mem_sFacts.2 (Or.inl ⟨i, hi, rfl⟩))))
  · exact mem_C1y.2 (Or.inr (Or.inr (mem_sFacts.2 (Or.inr ⟨i, hi, j, hj, hij, rfl⟩))))

theorem isHom_id_of_subset {I J : DBInstance} (h : I ⊆ J) : IsHom id I [] J [] :=
  ⟨fun f hf => by simpa using h hf, rfl⟩

theorem yes_dir (hA : HasCl G1 k1) (hB : ¬ HasCl G2 k2) :
    EditDistLe (p1 G1 G2 k1 k2) (p2 G1 G2 k2) k2 := by
  refine ⟨C1y G1 G2 k2, canonInst (p2 G1 G2 k2), 1, ⟨C1y_sub_I1, C1y_core hB, hom_I1_C1y hA,
    ⟨id, isHom_id_of_subset C1y_sub_I1⟩⟩, ⟨subset_rfl, I2_core, ⟨id, isHom_id_of_subset subset_rfl⟩,
    ⟨id, isHom_id_of_subset subset_rfl⟩⟩, rfl, ?_⟩
  have hmap : mapInst (⇑(1 : Equiv.Perm ℕ)) (canonInst (p2 G1 G2 k2)) = canonInst (p2 G1 G2 k2) := by
    ext f; simp [mapInst]
  rw [hmap, symmDiff_of_le C1y_sub_I2]
  calc (canonInst (p2 G1 G2 k2) \ C1y G1 G2 k2).card ≤ (marks k2).toFinset.card := by
        apply Finset.card_le_card
        intro f hf
        rw [Finset.mem_sdiff, mem_I2, mem_C1y] at hf
        rw [List.mem_toFinset]
        tauto
    _ ≤ (marks k2).length := List.toFinset_card_le _
    _ = k2 := by simp [marks]

end C1y

/-! ### The converse -/

section No
variable {G1 G2 : Graph} {k1 k2 : ℕ}

theorem no_dir (hk2 : 1 ≤ k2) (h : EditDistLe (p1 G1 G2 k1 k2) (p2 G1 G2 k2) k2) :
    HasCl G1 k1 ∧ ¬ HasCl G2 k2 := by
  obtain ⟨C₁, C₂, ρ, ⟨hC1sub, hC1core, ⟨g, hg⟩, -⟩, ⟨hC2sub, -, ⟨g2, hg2⟩, -⟩, -, hcard⟩ := h
  have m0 := tg_mod (e := 0) (by norm_num)
  have m1 := tg_mod (e := 1) (by norm_num)
  have m3 := tg_mod (e := 3) (by norm_num)
  have d0 := tg_div (e := 0) (by norm_num)
  have d3 := tg_div (e := 3) (by norm_num)
  -- Step 1: `C₂ = I₂`
  have hI2C2 : canonInst (p2 G1 G2 k2) ⊆ C₂ := by
    intro f hf
    have hgI : ∀ f ∈ canonInst (p2 G1 G2 k2), (f.1, f.2.map g2) ∈ canonInst (p2 G1 G2 k2) :=
      fun f hf => hC2sub (hg2.1 f hf)
    have : f.2.map g2 = f.2 := by
      conv_rhs => rw [← List.map_id f.2]
      apply List.map_congr_left
      intro v hv; exact I2_fix hgI (mem_adom.2 ⟨f, hf, hv⟩)
    simpa [this] using hg2.1 f hf
  have hC2 : C₂ = canonInst (p2 G1 G2 k2) := subset_antisymm hC2sub hI2C2
  subst hC2
  -- Step 2: the symmetric difference consists of the markers
  set Mk : Finset Fact := (Finset.range k2).image (fun i => ((tg 2 (i+1), [ρ (tg 3 i)]) : Fact))
    with hMk
  have hMk_card : Mk.card = k2 := by
    rw [hMk, Finset.card_image_of_injective _ (fun i j hij => by simp [tg] at hij; omega),
      Finset.card_range]
  have hMk_sub : Mk ⊆ symmDiff C₁ (mapInst ρ (canonInst (p2 G1 G2 k2))) := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
    rw [Finset.mem_range] at hi
    rw [Finset.mem_symmDiff]
    right
    exact ⟨mem_mapInst.2 ⟨(tg 2 (i+1), [tg 3 i]),
      mem_I2.2 (Or.inr (Or.inr (Or.inr (mem_marks.2 ⟨i, hi, rfl⟩)))), by simp⟩,
      fun hc => I1_sym (hC1sub hc) i rfl⟩
  have hMk_eq : Mk = symmDiff C₁ (mapInst ρ (canonInst (p2 G1 G2 k2))) :=
    Finset.eq_of_subset_of_card_le hMk_sub (by omega)
  have notMk : ∀ f : Fact, (∀ i, f.1 ≠ tg 2 (i+1)) → f ∉ Mk := by
    intro f hf hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
    exact hf i rfl
  have K1 : ∀ f ∈ C₁, f ∈ mapInst ρ (canonInst (p2 G1 G2 k2)) := by
    intro f hf
    by_contra hn
    have : f ∈ symmDiff C₁ (mapInst ρ (canonInst (p2 G1 G2 k2))) :=
      Finset.mem_symmDiff.2 (Or.inl ⟨hf, hn⟩)
    rw [← hMk_eq] at this
    exact notMk f (I1_sym (hC1sub hf)) this
  have Kimg : ∀ f ∈ canonInst (p2 G1 G2 k2), (∀ i, f.1 ≠ tg 2 (i+1)) →
      (f.1, f.2.map ρ) ∈ C₁ := by
    intro f hf hs
    by_contra hn
    have : (f.1, f.2.map ρ) ∈ symmDiff C₁ (mapInst ρ (canonInst (p2 G1 G2 k2))) :=
      Finset.mem_symmDiff.2 (Or.inr ⟨mem_mapInst.2 ⟨f, hf, rfl⟩, hn⟩)
    rw [← hMk_eq] at this
    exact notMk (f.1, f.2.map ρ) hs this
  constructor
  · -- Step 3: `G₁` has a `k₁`-clique
    refine ⟨fun i => ρ.symm (g (tg 2 i)) / 4, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · have h1 := K1 _ (hg.1 _ (mem_I1.2 (Or.inr (Or.inl (mem_sFacts.2 (Or.inl ⟨i, hi, rfl⟩))))))
      obtain ⟨f', hf', he⟩ := mem_mapInst.1 h1
      rcases I2_cases hf' with ⟨w, hw, rfl⟩ | ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, rfl⟩ | ⟨w, -, rfl⟩ |
        ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, -, rfl⟩ | ⟨w, -, rfl⟩
      all_goals simp at he
      all_goals try (simp only [tg] at he; omega)
      simp only [← he, Equiv.symm_apply_apply, d0]
      exact hw
    · have h1 := K1 _ (hg.1 _ (mem_I1.2 (Or.inr (Or.inl (mem_sFacts.2
        (Or.inr ⟨i, hi, j, hj, hij, rfl⟩))))))
      obtain ⟨f', hf', he⟩ := mem_mapInst.1 h1
      rcases I2_cases hf' with ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨a, -, w, -, hadj, rfl⟩ | ⟨w, -, rfl⟩ |
        ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, -, rfl⟩ | ⟨w, -, rfl⟩
      all_goals simp at he
      try (simp only [tg] at he; omega)
      simp only [← he.1, ← he.2, Equiv.symm_apply_apply, d0]
      exact hadj
  · -- Step 4: `G₂` has no `k₂`-clique
    rintro ⟨c, hc, hadj⟩
    let h : ℕ → ℕ := fun v =>
      if ρ.symm v % 4 = 3 ∧ ρ.symm v / 4 < k2 then ρ (tg 1 (c (ρ.symm v / 4))) else v
    have hρ : ∀ x, h (ρ x) = if x % 4 = 3 ∧ x / 4 < k2 then ρ (tg 1 (c (x / 4))) else ρ x := by
      intro x; simp [h]
    have hhom : IsHom h C₁ [] C₁ [] := by
      refine ⟨fun f hf => ?_, rfl⟩
      obtain ⟨f', hf', rfl⟩ := mem_mapInst.1 (K1 f hf)
      have hs : ∀ i, f'.1 ≠ tg 2 (i+1) := I1_sym (f := (f'.1, f'.2.map ρ)) (hC1sub hf)
      rw [List.map_map]
      rcases I2_cases hf' with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, -, rfl⟩ | ⟨w, hw, rfl⟩ |
        ⟨w, hw, rfl⟩ | ⟨a, ha, w, hw, -, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, rfl⟩ |
        ⟨i, hi, rfl⟩
      all_goals simp only [List.map_cons, List.map_nil, Function.comp_apply, hρ, m0, m1, m3, d3]
        at hf ⊢
      all_goals norm_num at hf ⊢
      all_goals try exact hf
      · simpa [hi] using Kimg (3, [tg 1 (c i)]) (mem_I2.2 (Or.inr (Or.inl (mem_tFacts.2
          (Or.inl ⟨c i, hc i hi, rfl⟩))))) (by intro i'; simp only [tg]; omega)
      · simpa [hi, hj] using Kimg (2, [tg 1 (c i), tg 1 (c j)]) (mem_I2.2 (Or.inr (Or.inl
          (mem_tFacts.2 (Or.inr (Or.inr ⟨c i, hc i hi, c j, hc j hj, hadj i hi j hj hij, rfl⟩))))))
          (by intro i'; simp only [tg]; omega)
      · exact absurd rfl (hs i)
    have hv : ρ (tg 3 0) ∈ adom C₁ := mem_adom.2 ⟨(3, [ρ (tg 3 0)]), by
      simpa using Kimg (3, [tg 3 0]) (mem_I2.2 (Or.inr (Or.inr (Or.inl (mem_sFacts.2
        (Or.inl ⟨0, hk2, rfl⟩)))))) (by intro i'; simp only [tg]; omega), by simp⟩
    obtain ⟨u, -, hu⟩ := hC1core h hhom _ hv
    obtain ⟨x, rfl⟩ := ρ.surjective u
    rw [hρ] at hu
    split_ifs at hu with hcond
    · have := ρ.injective hu; simp [tg] at this; omega
    · have := ρ.injective hu
      subst this
      apply hcond
      simp [tg]; omega

end No

/-! ### Well-formedness and the reduction -/

/-- The arity attached to each relation symbol. -/
def ar (s : ℕ) : ℕ := if s = 0 ∨ s = 2 then 2 else 1

@[simp] theorem ar_0 : ar 0 = 2 := rfl
@[simp] theorem ar_1 : ar 1 = 1 := rfl
@[simp] theorem ar_2 : ar 2 = 2 := rfl
@[simp] theorem ar_3 : ar 3 = 1 := rfl
@[simp] theorem ar_tg (e v : ℕ) : ar (tg e (v + 1)) = 1 := by
  unfold ar tg
  rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]

theorem ar_I1 {G1 G2 : Graph} {k1 k2 : ℕ} {f : Fact} (hf : f ∈ canonInst (p1 G1 G2 k1 k2)) :
    f.2.length = ar f.1 := by
  rcases I1_cases hf with ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, rfl⟩ | ⟨w, -, rfl⟩ |
    ⟨a, -, w, -, -, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, rfl⟩ | ⟨w, -, rfl⟩ |
    ⟨a, -, w, -, -, -, rfl⟩ <;> simp

theorem ar_I2 {G1 G2 : Graph} {k2 : ℕ} {f : Fact} (hf : f ∈ canonInst (p2 G1 G2 k2)) :
    f.2.length = ar f.1 := by
  rcases I2_cases hf with ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, rfl⟩ | ⟨w, -, rfl⟩ |
    ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨a, -, w, -, -, -, rfl⟩ | ⟨w, -, rfl⟩ <;> simp

theorem wf_red {G1 G2 : Graph} {k1 k2 : ℕ} :
    WellFormed ⟨p1 G1 G2 k1 k2, p2 G1 G2 k2, k2⟩ := by
  have har : ∀ f ∈ (p1 G1 G2 k1 k2).body ++ (p2 G1 G2 k2).body, f.2.length = ar f.1 := by
    intro f hf
    rcases List.mem_append.1 hf with h | h
    · exact ar_I1 (List.mem_toFinset.2 h)
    · exact ar_I2 (List.mem_toFinset.2 h)
  refine ⟨⟨fun x hx => by simp [p1] at hx, by simp [p1]⟩, ⟨fun x hx => by simp [p2] at hx,
    by simp [p2]⟩, fun f hf g hg hfg => by rw [har f hf, har g hg, hfg], by simp [p1, p2]⟩

theorem not_yes_noInst : ¬ IsYes noInst := by
  rintro ⟨⟨⟨hs, -⟩, -⟩, -⟩
  obtain ⟨f, hf, -⟩ := hs 0 (by simp [noInst])
  simp [noInst] at hf

theorem hasCl_iff (G : Graph) (k : ℕ) : HasCl G k ↔ (⟨G, k⟩ : CliqueInstance) ∈ Clique :=
  (clique_iff G k).symm

theorem red_correct (x : CliqueInstance × CliqueInstance) :
    x ∈ Clique ×ˢ Cliqueᶜ ↔ red x ∈ {i | IsYes i} := by
  obtain ⟨⟨G1, m1⟩, ⟨G2, m2⟩⟩ := x
  by_cases hm : m2 = 0
  · subst hm
    simp only [red, ite_true, Set.mem_ofPred_eq, iff_false_intro not_yes_noInst, iff_false,
      Set.mem_prod, Set.mem_compl_iff, not_and, not_not]
    intro _
    exact (hasCl_iff G2 0).1 ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · have hk2 : 1 ≤ clampK G2 m2 := by rw [clampK_eq]; omega
    simp only [red, hm, ite_false, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_compl_iff]
    rw [clique_clamp G1 m1, clique_clamp G2 m2, ← hasCl_iff, ← hasCl_iff]
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨wf_red, yes_dir hA hB⟩
    · rintro ⟨-, h⟩
      exact no_dir hk2 h

/-- **DP-hardness.** -/
theorem dpHard : DPHard Spec.enc {i | IsYes i} :=
  PolyTimeHard.trans (NPComplete.dpComplete_prod Clique_npComplete Clique_npComplete.compl).2
    ⟨red, red_pt, red_correct⟩

end Hard
