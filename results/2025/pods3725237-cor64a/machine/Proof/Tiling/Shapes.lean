import Proof.Tiling.HonestK

/-!
# Shapes of the words matched by the error expressions
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

theorem mem_anyTile {x : List ℕ} (h : x ∈ (anyTile (Γ := Γ)).matches') : ∃ σ : Γ, x = [code σ] := by
  rw [anyTile, mem_cls] at h
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨σ, rfl⟩ := mem_tileCodes.1 hc
  exact ⟨σ, rfl⟩

theorem mem_tileIn {P : Γ → Prop} {x : List ℕ} (h : x ∈ (tileIn P).matches') :
    ∃ σ : Γ, P σ ∧ x = [code σ] := by
  classical
  rw [tileIn, mem_cls] at h
  obtain ⟨c, hc, rfl⟩ := h
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
  obtain ⟨σ, ⟨-, hσ⟩, rfl⟩ := hc
  exact ⟨σ, hσ, rfl⟩

theorem mem_star_cls {S : List ℕ} {y : List ℕ} :
    y ∈ (star (cls S)).matches' ↔ ∀ z ∈ y, z ∈ S := by
  rw [mem_star]
  constructor
  · rintro ⟨L, rfl, hL⟩ z hz
    obtain ⟨u, hu, hzu⟩ := List.mem_flatten.1 hz
    obtain ⟨a, ha, rfl⟩ := (mem_cls _ _).1 (hL u hu)
    simp at hzu; subst hzu; exact ha
  · intro h
    refine ⟨y.map (fun z => [z]), ?_, ?_⟩
    · clear h
      induction y with
      | nil => rfl
      | cons a y ih =>
        simp only [List.map_cons, List.flatten_cons, List.singleton_append]
        exact congrArg _ ih
    intro u hu
    simp only [List.mem_map] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    exact (mem_cls _ _).2 ⟨z, h z hz, rfl⟩

theorem bits_lt_two {p : ℕ → Option Bool} {m : ℕ} {w : List ℕ} (h : w ∈ (bitsPat p m).matches') :
    ∀ z ∈ w, z < 2 := by
  rw [mem_bitsPat] at h
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  exact lt_two_of_mem_allowed (h.2 i hi)

theorem shape_errH {S : Sys Γ} {m : ℕ} {x : List ℕ} (h : x ∈ (errH S m).matches') :
    ∃ σ τ : Γ, ∃ w, ¬ S.H σ τ ∧ w ∈ (bitsPat anyP m).matches' ∧ x = code σ :: (w ++ [code τ]) := by
  rw [errH, mem_alt] at h
  obtain ⟨_, hr, hx⟩ := h
  obtain ⟨⟨σ, τ⟩, hp, rfl⟩ := List.mem_map.1 hr
  simp only [mem_cat_cons, mem_char, mem_cat_nil] at hx
  obtain ⟨_, rfl, _, ⟨w, hw, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hx
  exact ⟨σ, τ, w, mem_pairs.1 hp, hw, by simp⟩

theorem shape_errEL {S : Sys Γ} {x : List ℕ} (h : x ∈ (errEL S).matches') :
    ∃ σ : Γ, ∃ c, ¬ S.EL σ ∧ (c = LH ∨ c = LS) ∧ x = [c, code σ] := by
  classical
  rw [errEL, mem_alt] at h
  obtain ⟨_, hr, hx⟩ := h
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨σ, ⟨-, hσ⟩, rfl⟩ := hr
  simp only [mem_cat_cons, mem_char, mem_cat_nil, mem_cls] at hx
  obtain ⟨_, ⟨c, hc, rfl⟩, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩ := hx
  refine ⟨σ, c, hσ, by simpa using hc, by simp⟩

theorem shape_errER {S : Sys Γ} {m : ℕ} {x : List ℕ} (h : x ∈ (errER S m).matches') :
    ∃ σ : Γ, ∃ w, ¬ S.ER σ ∧ w ∈ (bitsPat anyP m).matches' ∧ x = code σ :: (w ++ [LH]) := by
  classical
  rw [errER, mem_alt] at h
  obtain ⟨_, hr, hx⟩ := h
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨σ, ⟨-, hσ⟩, rfl⟩ := hr
  simp only [mem_cat_cons, mem_char, mem_cat_nil] at hx
  obtain ⟨_, rfl, _, ⟨w, hw, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hx
  exact ⟨σ, w, hσ, hw, by simp⟩

theorem shape_errC3 {m : ℕ} {x : List ℕ} (h : x ∈ (errC3 (Γ := Γ) m).matches') :
    ∃ σ τ : Γ, ∃ w, w ∈ (bitsPat onesP m).matches' ∧ x = code σ :: (w ++ [code τ]) := by
  rw [errC3] at h
  simp only [mem_cat_cons, mem_cat_nil] at h
  obtain ⟨a, ha, _, ⟨w, hw, _, ⟨b, hb, _, rfl, rfl⟩, rfl⟩, rfl⟩ := h
  obtain ⟨σ, rfl⟩ := mem_anyTile ha
  obtain ⟨τ, rfl⟩ := mem_anyTile hb
  exact ⟨σ, τ, w, hw, by simp⟩

theorem shape_errC1 {m : ℕ} {x : List ℕ} (h : x ∈ (errC1 (Γ := Γ) m).matches') :
    ∃ l < m, ∃ v : Bool, ∃ σ τ : Γ, ∃ w w', w ∈ (bitsPat (p1 l v) m).matches' ∧
      w' ∈ (bitsPat (singleP l v) m).matches' ∧ x = code σ :: (w ++ code τ :: w') := by
  rw [errC1, mem_alt] at h
  obtain ⟨_, hr, hx⟩ := h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  obtain ⟨l, hl, v, -, rfl⟩ := hr
  simp only [mem_cat_cons, mem_cat_nil] at hx
  obtain ⟨a, ha, _, ⟨w, hw, _, ⟨b, hb, _, ⟨w', hw', _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
  obtain ⟨σ, rfl⟩ := mem_anyTile ha
  obtain ⟨τ, rfl⟩ := mem_anyTile hb
  exact ⟨l, hl, v, σ, τ, w, w', hw, hw', by simp⟩

theorem shape_errC2 {m : ℕ} {x : List ℕ} (h : x ∈ (errC2 (Γ := Γ) m).matches') :
    ∃ l < m, ∃ j < l, ∃ v : Bool, ∃ σ τ : Γ, ∃ w w', w ∈ (bitsPat (p2 j l v) m).matches' ∧
      w' ∈ (bitsPat (singleP l (!v)) m).matches' ∧ x = code σ :: (w ++ code τ :: w') := by
  rw [errC2, mem_alt] at h
  obtain ⟨_, hr, hx⟩ := h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  obtain ⟨l, hl, j, hj, v, -, rfl⟩ := hr
  simp only [mem_cat_cons, mem_cat_nil] at hx
  obtain ⟨a, ha, _, ⟨w, hw, _, ⟨b, hb, _, ⟨w', hw', _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
  obtain ⟨σ, rfl⟩ := mem_anyTile ha
  obtain ⟨τ, rfl⟩ := mem_anyTile hb
  exact ⟨l, hl, j, hj, v, σ, τ, w, w', hw, hw', by simp⟩

theorem shape_errG0 {S : Sys Γ} {m : ℕ} {x : List ℕ} (h : x ∈ (errG0 S m).matches') :
    ∃ σ τ : Γ, ∃ w n₁ n₂ w', ¬ S.V σ τ ∧ w ∈ (bitsPat anyP m).matches' ∧
      (∀ z ∈ n₁, z ∈ 0 :: 1 :: tileCodes (Γ := Γ)) ∧ (∀ z ∈ n₂, z ∈ 0 :: 1 :: tileCodes (Γ := Γ)) ∧
      w' ∈ (bitsPat anyP m).matches' ∧ x = code σ :: (w ++ n₁ ++ LH :: (n₂ ++ code τ :: w')) := by
  rw [errG0, mem_alt] at h
  obtain ⟨_, hr, hx⟩ := h
  obtain ⟨⟨σ, τ⟩, hp, rfl⟩ := List.mem_map.1 hr
  simp only [mem_cat_cons, mem_char, mem_cat_nil] at hx
  obtain ⟨_, rfl, _, ⟨w, hw, _, ⟨n₁, hn₁, _, ⟨_, rfl, _, ⟨n₂, hn₂, _, ⟨_, rfl, _, ⟨w', hw', _,
    rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
  rw [nonSep, mem_star_cls] at hn₁ hn₂
  exact ⟨σ, τ, w, n₁, n₂, w', mem_pairs.1 hp, hw, hn₁, hn₂, hw', by simp⟩

theorem shape_errG {m l : ℕ} {x : List ℕ} (h : x ∈ (errG (Γ := Γ) m l).matches') :
    ∃ v : Bool, ∃ c c' u mid u', u ∈ (bitsPat (singleP l v) m).matches' ∧
      u' ∈ (bitsPat (singleP l v) m).matches' ∧ x = c :: (u ++ mid ++ c' :: u') := by
  rw [errG, mem_alt] at h
  obtain ⟨_, hr, hx⟩ := h
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨v, -, rfl⟩ := hr
  simp only [mem_cat_cons, mem_cat_nil] at hx
  obtain ⟨a, ha, _, ⟨u, hu, _, ⟨mid, -, _, ⟨b, hb, _, ⟨u', hu', _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩ := hx
  obtain ⟨σ, rfl⟩ := mem_anyTile ha
  obtain ⟨τ, rfl⟩ := mem_anyTile hb
  exact ⟨v, code σ, code τ, u, mid, u', hu, hu', by simp⟩

end ProofTiling
