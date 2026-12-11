import Proof.Tiling.Main

/-!
# The expressions of the encoding are over the alphabet `A₀`
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression Problem

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

variable (Γ) in
/-- The alphabet of the encoding: all letters below `6 + |Γ|` except the fresh letter `5`. -/
def A0 : Finset ℕ := (Finset.range (6 + Fintype.card Γ)).erase 5

theorem mem_A0 {a : ℕ} : a ∈ A0 Γ ↔ a ≠ 5 ∧ a < 6 + Fintype.card Γ := by
  simp [A0]

theorem code_mem_A0 (σ : Γ) : code σ ∈ A0 Γ :=
  mem_A0.2 ⟨by have := six_le_code σ; omega, code_lt σ⟩

theorem small_mem_A0 {a : ℕ} (h : a < 5) : a ∈ A0 Γ := mem_A0.2 ⟨by omega, by omega⟩

theorem over_star {r : RE} (h : RegexOver (A0 Γ) r) : RegexOver (A0 Γ) (star r) := h

theorem over_char {a : ℕ} (h : a ∈ A0 Γ) : RegexOver (A0 Γ) (char a) := h

theorem over_bitsPat (p : ℕ → Option Bool) (m : ℕ) : RegexOver (A0 Γ) (bitsPat p m) := by
  apply over_cat
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  apply over_cls
  intro a ha
  exact small_mem_A0 (by have := lt_two_of_mem_allowed ha; omega)

theorem over_cls_codes {l : List Γ} : RegexOver (A0 Γ) (cls (l.map code)) :=
  over_cls (fun a ha => by obtain ⟨σ, -, rfl⟩ := List.mem_map.1 ha; exact code_mem_A0 σ)

theorem over_anyTile : RegexOver (A0 Γ) (anyTile (Γ := Γ)) := over_cls_codes

theorem over_tileIn (P : Γ → Prop) : RegexOver (A0 Γ) (tileIn P) := by
  classical
  exact over_cls_codes

theorem over_anyCell (m : ℕ) : RegexOver (A0 Γ) (anyCell (Γ := Γ) m) :=
  over_cat (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact over_anyTile
    · exact over_bitsPat _ _)

theorem over_rowRE {first : RE} (h : RegexOver (A0 Γ) first) (m : ℕ) :
    RegexOver (A0 Γ) (rowRE (Γ := Γ) first m) :=
  over_cat (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h
    · exact over_bitsPat _ _
    · exact over_anyCell m
    · exact over_anyTile
    · exact over_bitsPat _ _)

theorem over_initRE (m : ℕ) (b : Γ) (pre : List Γ) : RegexOver (A0 Γ) (initRE m b pre) := by
  have hb : RegexOver (A0 Γ) (blankCell b m) :=
    over_cat (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact code_mem_A0 b
      · exact over_bitsPat _ _)
  apply over_cat
  intro r hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with ((rfl | rfl | rfl | rfl | rfl) | ⟨σ, -, rfl⟩) | (rfl | rfl | rfl)
  · exact code_mem_A0 b
  · exact over_bitsPat _ _
  · exact hb
  · exact code_mem_A0 _
  · exact over_bitsPat _ _
  · exact over_cat (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact code_mem_A0 σ
      · exact over_bitsPat _ _)
  · exact hb
  · exact code_mem_A0 b
  · exact over_bitsPat _ _

theorem over_Kre (S : Sys Γ) (m : ℕ) (b : Γ) (pre : List Γ) :
    RegexOver (A0 Γ) (Kre S m b pre) :=
  over_cat (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_mem_A0 (by simp [LS])
    · exact over_initRE m b pre
    · exact small_mem_A0 (by simp [LH])
    · exact over_cat (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact over_rowRE over_anyTile m
        · exact small_mem_A0 (by simp [LH]))
    · exact over_rowRE (over_tileIn _) m
    · exact small_mem_A0 (by simp [LH]))

theorem over_cat_of {rs : List RE} (h : ∀ r ∈ rs, RegexOver (A0 Γ) r) :
    RegexOver (A0 Γ) (cat rs) := over_cat h

theorem over_errF (S : Sys Γ) (m : ℕ) : RegexOver (A0 Γ) (errF S m) := by
  classical
  have hLH : LH ∈ A0 Γ := small_mem_A0 (by simp [LH])
  have hLS : LS ∈ A0 Γ := small_mem_A0 (by simp [LS])
  apply over_alt
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · apply over_alt
    intro r hr
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hr
    exact over_cat_of (by simp [over_char, code_mem_A0, over_bitsPat])
  · apply over_alt
    intro r hr
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hr
    exact over_cat_of (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact over_cls (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)
      · exact code_mem_A0 σ)
  · apply over_alt
    intro r hr
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hr
    exact over_cat_of (by simp [over_char, code_mem_A0, over_bitsPat, hLH])
  · exact over_cat_of (by simp [over_anyTile, over_bitsPat])
  · apply over_alt
    intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨l, -, v, -, rfl⟩ := hr
    exact over_cat_of (by simp [over_anyTile, over_bitsPat])
  · apply over_alt
    intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨l, -, j, -, v, -, rfl⟩ := hr
    exact over_cat_of (by simp [over_anyTile, over_bitsPat])

theorem over_Lres (S : Sys Γ) (m : ℕ) : ∀ L ∈ Lres S m, RegexOver (A0 Γ) L := by
  have hLH : LH ∈ A0 Γ := small_mem_A0 (by simp [LH])
  have hnon : RegexOver (A0 Γ) (nonSep (Γ := Γ)) :=
    over_cls (by
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact small_mem_A0 (by omega)
      · exact small_mem_A0 (by omega)
      · obtain ⟨σ, rfl⟩ := mem_tileCodes.1 ha; exact code_mem_A0 σ)
  have hany : RegexOver (A0 Γ) (anyL (Γ := Γ)) :=
    over_cls (by
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | ha
      · exact small_mem_A0 (by omega)
      · exact small_mem_A0 (by omega)
      · exact hLH
      · obtain ⟨σ, rfl⟩ := mem_tileCodes.1 ha; exact code_mem_A0 σ)
  intro L hL
  simp only [Lres, List.mem_cons, List.mem_map] at hL
  rcases hL with rfl | ⟨l, -, rfl⟩
  · refine ⟨?_, over_errF S m⟩
    apply over_alt
    intro r hr
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hr
    exact over_cat_of (by simp [over_char, code_mem_A0, over_bitsPat, hLH, over_star hnon])
  · refine ⟨?_, over_errF S m⟩
    apply over_alt
    intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hr
    exact over_cat_of (by simp [over_anyTile, over_bitsPat, over_star hany])

theorem nil_not_mem_Kre (S : Sys Γ) (m : ℕ) (b : Γ) (pre : List Γ) :
    [] ∉ (Kre S m b pre).matches' := by
  intro h
  rw [Kre, mem_cat_cons] at h
  obtain ⟨a, ha, b, -, hab⟩ := h
  rw [mem_char] at ha
  subst ha
  simp at hab

theorem Lres_ne_nil (S : Sys Γ) (m : ℕ) : Lres S m ≠ [] := by simp [Lres]

theorem five_not_mem_A0 : 5 ∉ A0 Γ := by simp [A0]

end ProofTiling
