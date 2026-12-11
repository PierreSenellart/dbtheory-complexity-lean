import Proof.Tiling.Complete

/-!
# Parsing the words of `K`
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- The word of a list of rows, in the format of `K`. -/
noncomputable def wordOf (rows : List (List (Γ × List ℕ))) : List ℕ :=
  LS :: rows.flatMap (fun cs => rowW cs ++ [LH])

theorem honest_eq_wordOf (m T : ℕ) (r : ℕ → ℕ → Γ) :
    honest m T r = wordOf ((List.range (T + 1)).map (fun t => hrow m (r t))) := by
  simp [honest, wordOf, List.flatMap_map]

theorem bitsAny_of_bitsPat {p : ℕ → Option Bool} {m : ℕ} {w : List ℕ}
    (h : w ∈ (bitsPat p m).matches') : w ∈ (bitsPat anyP m).matches' := by
  rw [mem_bitsPat] at h ⊢
  refine ⟨h.1, fun i hi => ?_⟩
  have := lt_two_of_mem_allowed (h.2 i hi)
  simp only [anyP, allowed, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Shape of a row: first address all zeros, last all ones, all addresses are bit words. -/
def RowShape (m : ℕ) (cs : List (Γ × List ℕ)) : Prop :=
  ∃ σ₀ w₀ mid σ₁ w₁, cs = (σ₀, w₀) :: mid ++ [(σ₁, w₁)] ∧ w₀ ∈ (bitsPat zerosP m).matches' ∧
    w₁ ∈ (bitsPat onesP m).matches' ∧ ∀ c ∈ cs, c.2 ∈ (bitsPat anyP m).matches'

/-- Shape of the initial row. -/
def InitShape (m : ℕ) (b : Γ) (pre : List Γ) (cs : List (Γ × List ℕ)) : Prop :=
  ∃ w₀ bl₁ wc pm bl₂ w₁, cs = (b, w₀) :: bl₁ ++ (pre.headD b, wc) :: pm ++ bl₂ ++ [(b, w₁)] ∧
    (∀ c ∈ bl₁, c.1 = b) ∧ (∀ c ∈ bl₂, c.1 = b) ∧ pm.map Prod.fst = pre.tail ∧
    wc ∈ (bitsPat (c0P m) m).matches'

theorem parse_cells {m : ℕ} {P : Γ → Prop} : ∀ (L : List (List ℕ)),
    (∀ y ∈ L, ∃ σ w, P σ ∧ w ∈ (bitsPat anyP m).matches' ∧ y = code σ :: w) →
    ∃ cs : List (Γ × List ℕ), L.flatten = rowW cs ∧
      ∀ c ∈ cs, P c.1 ∧ c.2 ∈ (bitsPat anyP m).matches'
  | [], _ => ⟨[], by simp [rowW]⟩
  | y :: L, h => by
    obtain ⟨σ, w, hσ, hw, rfl⟩ := h y (by simp)
    obtain ⟨cs, hcs, hall⟩ := parse_cells L (fun z hz => h z (by simp [hz]))
    refine ⟨(σ, w) :: cs, by simp [rowW, cellW, hcs], ?_⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨hσ, hw⟩
    · exact hall c hc

theorem parse_star_anyCell {m : ℕ} {w : List ℕ} (h : w ∈ (star (anyCell (Γ := Γ) m)).matches') :
    ∃ cs : List (Γ × List ℕ), w = rowW cs ∧ ∀ c ∈ cs, c.2 ∈ (bitsPat anyP m).matches' := by
  rw [mem_star] at h
  obtain ⟨L, rfl, hL⟩ := h
  obtain ⟨cs, h1, h2⟩ := parse_cells (P := fun _ => True) L (by
    intro y hy
    have := hL y hy
    rw [anyCell] at this
    simp only [mem_cat_cons, mem_cat_nil] at this
    obtain ⟨a, ha, _, ⟨w, hw, _, rfl, rfl⟩, rfl⟩ := this
    obtain ⟨σ, rfl⟩ := mem_anyTile ha
    exact ⟨σ, w, trivial, hw, by simp⟩)
  exact ⟨cs, h1, fun c hc => (h2 c hc).2⟩

theorem parse_star_blank {m : ℕ} {b : Γ} {w : List ℕ} (h : w ∈ (star (blankCell b m)).matches') :
    ∃ cs : List (Γ × List ℕ), w = rowW cs ∧ ∀ c ∈ cs, c.1 = b ∧ c.2 ∈ (bitsPat anyP m).matches' := by
  rw [mem_star] at h
  obtain ⟨L, rfl, hL⟩ := h
  exact parse_cells (P := fun σ => σ = b) L (by
    intro y hy
    have := hL y hy
    rw [blankCell] at this
    simp only [mem_cat_cons, mem_char, mem_cat_nil] at this
    obtain ⟨_, rfl, _, ⟨w, hw, _, rfl, rfl⟩, rfl⟩ := this
    exact ⟨b, w, rfl, hw, by simp⟩)

theorem parse_cat_cells {m : ℕ} : ∀ (l : List Γ) (w : List ℕ),
    w ∈ (cat (l.map (fun σ => cat [char (code σ), bitsPat anyP m]))).matches' →
    ∃ cs : List (Γ × List ℕ), w = rowW cs ∧ cs.map Prod.fst = l ∧
      ∀ c ∈ cs, c.2 ∈ (bitsPat anyP m).matches'
  | [], w, h => by simp at h; exact ⟨[], by simp [h, rowW], rfl, by simp⟩
  | σ :: l, w, h => by
    rw [List.map_cons, mem_cat_cons] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := h
    simp only [mem_cat_cons, mem_char, mem_cat_nil] at hy
    obtain ⟨_, rfl, _, ⟨v, hv, _, rfl, rfl⟩, rfl⟩ := hy
    obtain ⟨cs, rfl, h1, h2⟩ := parse_cat_cells l z hz
    refine ⟨(σ, v) :: cs, by simp [rowW, cellW], by simp [h1], ?_⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hv
    · exact h2 c hc

theorem parse_row {m : ℕ} {first : RE} (hfirst : ∀ y ∈ first.matches', ∃ σ : Γ, y = [code σ])
    {w : List ℕ} (h : w ∈ (rowRE (Γ := Γ) first m).matches') :
    ∃ cs : List (Γ × List ℕ), w = rowW cs ∧ RowShape m cs ∧
      ∃ σ₀ w₀ rest, cs = (σ₀, w₀) :: rest ∧ [code σ₀] ∈ first.matches' := by
  rw [rowRE] at h
  simp only [mem_cat_cons, mem_cat_nil] at h
  obtain ⟨a, ha, _, ⟨w₀, hw₀, _, ⟨m', hm', _, ⟨c, hc, _, ⟨w₁, hw₁, _, rfl, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩ := h
  obtain ⟨σ₀, rfl⟩ := hfirst a ha
  obtain ⟨σ₁, rfl⟩ := mem_anyTile hc
  obtain ⟨mid, rfl, hmid⟩ := parse_star_anyCell hm'
  refine ⟨(σ₀, w₀) :: mid ++ [(σ₁, w₁)], by simp [rowW, cellW], ⟨σ₀, w₀, mid, σ₁, w₁, rfl, hw₀,
    hw₁, ?_⟩, σ₀, w₀, _, rfl, ha⟩
  intro c hc
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | hc | rfl
  · exact bitsAny_of_bitsPat hw₀
  · exact hmid c hc
  · exact bitsAny_of_bitsPat hw₁

theorem parse_init {m : ℕ} {b : Γ} {pre : List Γ} {w : List ℕ}
    (h : w ∈ (initRE m b pre).matches') :
    ∃ cs : List (Γ × List ℕ), w = rowW cs ∧ RowShape m cs ∧ InitShape m b pre cs := by
  rw [initRE, mem_cat_append, ] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  rw [mem_cat_append] at hx
  obtain ⟨x, hx, z, hz, rfl⟩ := hx
  simp only [mem_cat_cons, mem_char, mem_cat_nil] at hx hy
  obtain ⟨_, rfl, _, ⟨w₀, hw₀, _, ⟨bl, hbl, _, ⟨_, rfl, _, ⟨wc, hwc, _, rfl, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩ := hx
  obtain ⟨bl', hbl', _, ⟨_, rfl, _, ⟨w₁, hw₁, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hy
  obtain ⟨cs₁, rfl, hcs₁⟩ := parse_star_blank hbl
  obtain ⟨cs₂, rfl, hcs₂⟩ := parse_star_blank hbl'
  obtain ⟨pm, rfl, hpm, hpmb⟩ := parse_cat_cells pre.tail z hz
  refine ⟨(b, w₀) :: cs₁ ++ (pre.headD b, wc) :: pm ++ cs₂ ++ [(b, w₁)], ?_, ?_, ?_⟩
  · simp [rowW, cellW]
  · refine ⟨b, w₀, cs₁ ++ (pre.headD b, wc) :: pm ++ cs₂, b, w₁, by simp, hw₀, hw₁, ?_⟩
    intro c hc
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc | rfl | hc | hc | rfl
    · exact bitsAny_of_bitsPat hw₀
    · exact (hcs₁ c hc).2
    · exact bitsAny_of_bitsPat hwc
    · exact hpmb c hc
    · exact (hcs₂ c hc).2
    · exact bitsAny_of_bitsPat hw₁
  · exact ⟨w₀, cs₁, wc, pm, cs₂, w₁, by simp, fun c hc => (hcs₁ c hc).1,
      fun c hc => (hcs₂ c hc).1, hpm, hwc⟩

theorem parse_K {S : Sys Γ} {m : ℕ} {b : Γ} {pre : List Γ} {u : List ℕ}
    (h : u ∈ (Kre S m b pre).matches') :
    ∃ rows : List (List (Γ × List ℕ)), u = wordOf rows ∧ 2 ≤ rows.length ∧
      (∀ cs ∈ rows, RowShape m cs) ∧ InitShape m b pre (rows.headD []) ∧
      ∃ σ w rest, rows.getLast? = some ((σ, w) :: rest) ∧ S.Acc σ := by
  rw [Kre] at h
  simp only [mem_cat_cons, mem_char, mem_cat_nil] at h
  obtain ⟨_, rfl, _, ⟨i₀, hi₀, _, ⟨_, rfl, _, ⟨ms, hms, _, ⟨rf, hrf, _, ⟨_, rfl, _, rfl, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  obtain ⟨cs₀, rfl, hs₀, hi₀'⟩ := parse_init hi₀
  obtain ⟨csF, rfl, hsF, σ, w, rest, hcsF, hσ⟩ := parse_row (fun y hy => by
    obtain ⟨σ, -, rfl⟩ := mem_tileIn hy; exact ⟨σ, rfl⟩) hrf
  obtain ⟨σ', hacc, hσ'⟩ := mem_tileIn hσ
  have hσσ : σ = σ' := code_injective (by simpa using hσ')
  -- the middle rows
  rw [mem_star] at hms
  obtain ⟨L, rfl, hL⟩ := hms
  have : ∃ mids : List (List (Γ × List ℕ)), L.flatten = mids.flatMap (fun cs => rowW cs ++ [LH]) ∧
      ∀ cs ∈ mids, RowShape m cs := by
    induction L with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons y L ih =>
      obtain ⟨mids, h1, h2⟩ := ih (fun z hz => hL z (by simp [hz]))
      have hy := hL y (by simp)
      simp only [mem_cat_cons, mem_char, mem_cat_nil] at hy
      obtain ⟨rw', hrw, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩ := hy
      obtain ⟨cs, rfl, hcs, -⟩ := parse_row (fun y hy => mem_anyTile hy) hrw
      refine ⟨cs :: mids, by simp [h1], ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hcs
      · exact h2 c hc
  obtain ⟨mids, hmids, hmidsS⟩ := this
  refine ⟨cs₀ :: mids ++ [csF], ?_, by simp, ?_, by simpa using hi₀', σ, w, rest, by rw [← hcsF]; exact List.getLast?_concat,
    hσσ ▸ hacc⟩
  · simp [wordOf, hmids]
  · intro cs hcs
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hcs
    rcases hcs with rfl | hcs | rfl
    · exact hs₀
    · exact hmidsS cs hcs
    · exact hsF

end ProofTiling
