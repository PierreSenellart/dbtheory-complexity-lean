import Proof.Errors

/-!
# Soundness of the error automata

The word of a genuine tiling of the corridor has no factor accepted by an error automaton.
-/

namespace VM

variable {A : Type} (ds : List A) (S : TSys A)

/-- The bottom-row error detected by `botNFA` on a cell. -/
def Viol (α : A → Bool) : Prop :=
  (∃ e ∈ ds, α e = true ∧ violOne S e) ∨
  (∃ (i j : ℕ) (y e : A), i < j ∧ ds[i]? = some y ∧ ds[j]? = some e ∧ α y = false ∧
    S.hasFirst y ∧ α e = true)

def BotErr (α : A → Bool) (t : A) : Prop :=
  (∃ x, segOK S x ∧ (∀ d ∈ ds, segBit S x d (α d)) ∧ ¬S.first x t) ∨ (Viol ds S α ∧ ¬S.base t)

/-- A tiling of the corridor of width `2 ^ |ds|` and height `h + 1`, cells indexed by
numbers. -/
structure IsNumCorr (h : ℕ) (τ : ℕ → ℕ → A) : Prop where
  tile : ∀ r ≤ h, ∀ k < 2 ^ ds.length, S.tile (τ r k)
  start : S.start (τ 0 0)
  bot : ∀ k, 0 < k → k < 2 ^ ds.length → ¬BotErr ds S (addr ds k) (τ 0 k)
  edgeL : ∀ r ≤ h, S.edgeL (τ r 0)
  edgeR : ∀ r ≤ h, S.edgeR (τ r (2 ^ ds.length - 1))
  horiz : ∀ r ≤ h, ∀ k, k + 1 < 2 ^ ds.length → S.horiz (τ r k) (τ r (k + 1))
  vert : ∀ r < h, ∀ k < 2 ^ ds.length, S.vert (τ r k) (τ (r + 1) k)
  acc : ∃ k < 2 ^ ds.length, S.acc (τ h k)

/-- The rows of a tiling. -/
noncomputable def rowsOf (h : ℕ) (τ : ℕ → ℕ → A) : List (List (Cell A)) :=
  (List.range (h + 1)).map fun r => (List.range (2 ^ ds.length)).map fun k => (addr ds k, τ r k)

variable {ds} {h : ℕ} {τ : ℕ → ℕ → A}

theorem rowsOf_length : (rowsOf ds h τ).length = h + 1 := by simp [rowsOf]

theorem rowLen_rowsOf {r : ℕ} (hr : r ≤ h) : rowLen (rowsOf ds h τ) r = 2 ^ ds.length := by
  simp [rowLen, rowsOf, List.getD_eq_getElem?_getD, show r < h + 1 by omega]

theorem rowsOf_good : rowsOf ds h τ ≠ [] ∧ ∀ row ∈ rowsOf ds h τ, row ≠ [] := by
  refine ⟨by simp [rowsOf], fun row hrow => ?_⟩
  simp only [rowsOf, List.mem_map, List.mem_range] at hrow
  obtain ⟨r, -, rfl⟩ := hrow
  simp [List.range_eq_nil]

theorem rowsOf_get {r : ℕ} (hr : r ≤ h) :
    (rowsOf ds h τ)[r]? = some ((List.range (2 ^ ds.length)).map fun k => (addr ds k, τ r k)) := by
  simp [rowsOf, show r < h + 1 by omega]

theorem rowsOf_get_none {r : ℕ} (hr : h < r) : (rowsOf ds h τ)[r]? = none := by
  simp [rowsOf]; omega

theorem ok_tile {r k : ℕ} {c : Cell A} (hv : RoleOK ds (rowsOf ds h τ) (.tileR r k c)) :
    r ≤ h ∧ k < 2 ^ ds.length ∧ c = (addr ds k, τ r k) := by
  obtain ⟨row, h1, h2⟩ := hv
  by_cases hr : r ≤ h
  · rw [rowsOf_get hr, Option.some.injEq] at h1
    subst h1
    by_cases hk : k < 2 ^ ds.length
    · simp [hk] at h2
      exact ⟨hr, hk, h2.symm⟩
    · simp [hk] at h2
  · rw [rowsOf_get_none (by omega)] at h1; cases h1

theorem ok_bit {r k j : ℕ} {d : A} {c : Cell A}
    (hv : RoleOK ds (rowsOf ds h τ) (.bitR r k j d c)) :
    r ≤ h ∧ k < 2 ^ ds.length ∧ c = (addr ds k, τ r k) ∧ ds[j]? = some d :=
  ⟨(ok_tile (k := k) (c := c) hv.1).1, (ok_tile (k := k) (c := c) hv.1).2.1,
    (ok_tile (k := k) (c := c) hv.1).2.2, hv.2⟩

theorem ok_sep {r : ℕ} (hv : RoleOK ds (rowsOf ds h τ) (.sepR r)) : r < h := by
  have : r + 1 < (rowsOf ds h τ).length := hv
  rw [rowsOf_length] at this; omega

/-- The consecutive roles of the word of a tiling. -/
abbrev NxT (ds : List A) (h : ℕ) (τ : ℕ → ℕ → A) : Role A → Role A → Prop :=
  Next ds.length (rowLen (rowsOf ds h τ)) (rowsOf ds h τ).length

/-- **The soundness scheme**: an invariant excluding final states shows that no factor of the
word of the tiling is accepted. -/
theorem sound_scheme {σ : Type} (M : NFA (Letter A) σ) (P : Role A → σ → Role A → Prop)
    (hstart : ∀ ρ, RoleOK ds (rowsOf ds h τ) ρ → ∀ s0 ∈ M.start, ∀ s ∈ M.step s0 ρ.letter,
      P ρ s ρ)
    (hstep : ∀ ρ0 ρ ρ' s s', RoleOK ds (rowsOf ds h τ) ρ → RoleOK ds (rowsOf ds h τ) ρ' →
      NxT ds h τ ρ ρ' → P ρ0 s ρ → s' ∈ M.step s ρ'.letter → P ρ0 s' ρ')
    (hfin : ∀ ρ0 ρ s, RoleOK ds (rowsOf ds h τ) ρ0 → RoleOK ds (rowsOf ds h τ) ρ →
      s ∈ M.accept → P ρ0 s ρ → False)
    (hnil : ∀ s ∈ M.start, s ∉ M.accept) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → z ∉ M.accepts := by
  rw [← map_letter_roleList]
  exact no_factor M Role.letter _ _ P (roleList ds (rowsOf ds h τ))
    (roleList_chain ds rowsOf_good.1 rowsOf_good.2) (fun x hx => roleOK_of_mem ds hx)
    hstart hstep hfin hnil

/-! ## Horizontal errors -/

theorem sound_hor (hT : IsNumCorr ds S h τ) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → z ∉ (horNFA S).accepts := by
  refine sound_scheme (horNFA S)
    (fun _ s ρ => match s with
      | .h0 => False
      | .h1 t => (∃ r k c, ρ = .tileR r k c ∧ t = c.2) ∨
          (∃ r k j e c, ρ = .bitR r k j e c ∧ 1 ≤ k ∧ t = τ r (k - 1))
      | .hF => False) ?_ ?_ ?_ ?_
  · intro ρ hv s0 hs0 s hs
    rw [Set.mem_singleton_iff.mp hs0] at hs
    change HorStep S _ _ _ at hs
    cases ρ <;> simp only [Role.letter] at hs <;> cases hs
    exact Or.inl ⟨_, _, _, rfl, rfl⟩
  · intro ρ0 ρ ρ' s s' hv hv' hN hP hs
    change HorStep S _ _ _ at hs
    cases ρ' with
    | st => cases hs
    | en => cases hs
    | sepR _ => cases hs
    | bitR r' k' j' e' c' =>
      cases hs with
      | b =>
        refine Or.inr ⟨r', k', j', e', c', rfl, ?_⟩
        rcases hP with ⟨r, k, c, rfl, rfl⟩ | ⟨r, k, j, e, c, rfl, hk, rfl⟩
        · obtain ⟨rfl, rfl, -, -⟩ := hN
          obtain ⟨-, -, rfl⟩ := ok_tile hv
          exact ⟨by omega, by simp⟩
        · obtain ⟨rfl, rfl, -, -⟩ := hN
          exact ⟨hk, rfl⟩
    | tileR r' k' c' =>
      cases hs with
      | t1 => exact hP.elim
      | t2 hno =>
        rcases hP with ⟨r, k, c, rfl, rfl⟩ | ⟨r, k, j, e, c, rfl, hk, rfl⟩
        · obtain ⟨rfl, rfl, -, hk⟩ := hN
          obtain ⟨hr, -, rfl⟩ := ok_tile hv
          obtain ⟨-, -, rfl⟩ := ok_tile hv'
          rw [rowLen_rowsOf hr] at hk
          exact hno (hT.horiz _ hr _ hk)
        · obtain ⟨rfl, rfl, -, rfl⟩ := hN
          obtain ⟨hr, hk', rfl⟩ := ok_tile hv'
          have := hT.horiz _ hr (k' - 1) (by omega)
          rw [show k' - 1 + 1 = k' by omega] at this
          exact hno this
  · intro ρ0 ρ s _ _ hs hP
    rw [Set.mem_singleton_iff.mp hs] at hP
    exact hP
  · intro s hs hacc
    rw [Set.mem_singleton_iff.mp hs] at hacc
    cases hacc

/-! ## The first cell of a row -/

theorem sound_fst (hT : IsNumCorr ds S h τ) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → z ∉ (fstNFA (A := A) S).accepts := by
  refine sound_scheme (fstNFA S)
    (fun _ s ρ => match s with
      | .f1 => ρ = .st ∨ (∃ r, ρ = .sepR r) ∨ (∃ r j e c, ρ = .bitR r 0 j e c)
      | _ => False) ?_ ?_ ?_ ?_
  · intro ρ hv s0 hs0 s hs
    rw [Set.mem_singleton_iff.mp hs0] at hs
    change FstStep S _ _ _ at hs
    cases ρ with
    | st => cases hs; exact Or.inl rfl
    | sepR r => cases hs; exact Or.inr (Or.inl ⟨r, rfl⟩)
    | en => cases hs
    | bitR => cases hs
    | tileR => cases hs
  · intro ρ0 ρ ρ' s s' hv hv' hN hP hs
    change FstStep S _ _ _ at hs
    -- the first cell of the current row
    have hk0 : ∀ {r' k' j' e' c'}, ρ' = .bitR r' k' j' e' c' → s = .f1 → k' = 0 := by
      rintro r' k' j' e' c' rfl rfl
      rcases hP with rfl | ⟨r, rfl⟩ | ⟨r, j, e, c, rfl⟩
      · exact hN.2.1
      · exact hN.2.1
      · exact hN.2.1
    cases ρ' with
    | st => cases hs; exact hP.elim
    | en => cases hs
    | sepR _ => cases hs; exact hP.elim
    | bitR r' k' j' e' c' =>
      change FstStep S s (.bit e' (c'.1 e')) s' at hs
      generalize hγ : c'.1 e' = γ at hs
      cases hs with
      | z =>
        have := hk0 rfl rfl; subst this
        exact Or.inr (Or.inr ⟨r', j', e', c', rfl⟩)
      | o =>
        exfalso
        have := hk0 rfl rfl; subst this
        obtain ⟨-, -, rfl, -⟩ := ok_bit hv'
        simp [addr] at hγ
      | b => exact hP.elim
    | tileR r' k' c' =>
      cases hs with
      | t => exact hP.elim
      | e hno =>
        exfalso
        obtain ⟨hr, -, rfl⟩ := ok_tile hv'
        have : k' = 0 := by
          rcases hP with rfl | ⟨r, rfl⟩ | ⟨r, j, e, c, rfl⟩
          · exact hN.2.1
          · exact hN.2.1
          · exact hN.2.1
        subst this
        exact hno (hT.edgeL _ hr)
  · intro ρ0 ρ s _ _ hs hP
    rw [Set.mem_singleton_iff.mp hs] at hP
    exact hP
  · intro s hs hacc
    rw [Set.mem_singleton_iff.mp hs] at hacc
    cases hacc

/-! ## The last cell of a row -/

theorem sound_lst (hnd : ds.Nodup) (hT : IsNumCorr ds S h τ) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → z ∉ (lstNFA (A := A) S).accepts := by
  refine sound_scheme (lstNFA S)
    (fun _ s ρ => match s with
      | .l1 => ∃ r k j e c, ρ = .bitR r k j e c ∧ ¬AllOnes ds c.1
      | .l2 => ∃ r k c, ρ = .tileR r k c ∧ (¬AllOnes ds c.1 ∨ ¬S.edgeR c.2)
      | _ => False) ?_ ?_ ?_ ?_
  · intro ρ hv s0 hs0 s hs
    rw [Set.mem_singleton_iff.mp hs0] at hs
    change LstStep S _ _ _ at hs
    cases ρ with
    | st => cases hs
    | sepR r => cases hs
    | en => cases hs
    | bitR r k j e c =>
      change LstStep S _ (.bit e (c.1 e)) s at hs
      generalize hγ : c.1 e = γ at hs
      cases hs
      refine ⟨r, k, j, e, c, rfl, fun hall => ?_⟩
      rw [hall e (List.mem_of_getElem? (ok_bit hv).2.2.2)] at hγ
      cases hγ
    | tileR r k c =>
      cases hs with
      | e hno => exact ⟨r, k, c, rfl, Or.inr hno⟩
  · intro ρ0 ρ ρ' s s' hv hv' hN hP hs
    change LstStep S _ _ _ at hs
    cases ρ' with
    | st => cases hs
    | en =>
      cases hs with
      | fn =>
        exfalso
        obtain ⟨r, k, c, hρ, hk, hr⟩ := next_into_en hN
        obtain ⟨r1, k1, c1, h1, h2⟩ := hP
        rw [hρ] at h1; cases h1
        rw [hρ] at hv
        obtain ⟨hrh, hkW, rfl⟩ := ok_tile hv
        rw [rowLen_rowsOf hrh] at hk
        have hk' : k = 2 ^ ds.length - 1 := by omega
        subst hk'
        rcases h2 with h2 | h2
        · exact h2 (addr_allOnes ds hnd)
        · exact h2 (hT.edgeR _ hrh)
    | sepR r' =>
      cases hs with
      | sp =>
        exfalso
        obtain ⟨k, c, hρ, hk, hr⟩ := next_into_sep hN
        obtain ⟨r1, k1, c1, h1, h2⟩ := hP
        rw [hρ] at h1; cases h1
        rw [hρ] at hv
        obtain ⟨hrh, hkW, rfl⟩ := ok_tile hv
        rw [rowLen_rowsOf hrh] at hk
        have hk' : k = 2 ^ ds.length - 1 := by omega
        subst hk'
        rcases h2 with h2 | h2
        · exact h2 (addr_allOnes ds hnd)
        · exact h2 (hT.edgeR _ hrh)
    | bitR r' k' j' e' c' =>
      change LstStep S s (.bit e' (c'.1 e')) s' at hs
      generalize hγ : c'.1 e' = γ at hs
      cases hs with
      | z => exact hP.elim
      | b =>
        obtain ⟨r, k, j, e, c, rfl, hno⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        exact ⟨_, _, _, _, _, rfl, hno⟩
    | tileR r' k' c' =>
      cases hs with
      | t =>
        obtain ⟨r, k, j, e, c, rfl, hno⟩ := hP
        obtain ⟨rfl, rfl, -, rfl⟩ := hN
        exact ⟨_, _, _, rfl, Or.inl hno⟩
      | e => exact hP.elim
  · intro ρ0 ρ s _ _ hs hP
    rw [Set.mem_singleton_iff.mp hs] at hP
    exact hP
  · intro s hs hacc
    rw [Set.mem_singleton_iff.mp hs] at hacc
    cases hacc

/-! ## The start tile -/

theorem sound_st (hT : IsNumCorr ds S h τ) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → z ∉ (stNFA (A := A) S).accepts := by
  refine sound_scheme (stNFA S)
    (fun _ s ρ => match s with
      | .s1 => ρ = .st ∨ ∃ j e c, ρ = .bitR 0 0 j e c
      | _ => False) ?_ ?_ ?_ ?_
  · intro ρ hv s0 hs0 s hs
    rw [Set.mem_singleton_iff.mp hs0] at hs
    change StStep S _ _ _ at hs
    cases ρ with
    | st => cases hs; exact Or.inl rfl
    | sepR r => cases hs
    | en => cases hs
    | bitR r k j e c => cases hs
    | tileR r k c => cases hs
  · intro ρ0 ρ ρ' s s' hv hv' hN hP hs
    change StStep S _ _ _ at hs
    cases ρ' with
    | st => cases hs; exact hP.elim
    | en => cases hs
    | sepR r' => cases hs
    | bitR r' k' j' e' c' =>
      cases hs with
      | b =>
        rcases hP with rfl | ⟨j, e, c, rfl⟩
        · obtain ⟨rfl, rfl, rfl⟩ := hN
          exact Or.inr ⟨0, e', c', rfl⟩
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
          exact Or.inr ⟨_, _, _, rfl⟩
    | tileR r' k' c' =>
      cases hs with
      | t hno =>
        exfalso
        obtain ⟨-, -, rfl⟩ := ok_tile hv'
        rcases hP with rfl | ⟨j, e, c, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := hN
          exact hno hT.start
        · obtain ⟨rfl, rfl, -, -⟩ := hN
          exact hno hT.start
  · intro ρ0 ρ s _ _ hs hP
    rw [Set.mem_singleton_iff.mp hs] at hP
    exact hP
  · intro s hs hacc
    rw [Set.mem_singleton_iff.mp hs] at hacc
    cases hacc

/-! ## The accepting tile -/

theorem sound_acc (hT : IsNumCorr ds S h τ) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → z ∉ (accNFA (A := A) S).accepts := by
  refine sound_scheme (accNFA S)
    (fun _ s ρ => match s with
      | .a1 => ρ = .st ∨ (∃ r, ρ = .sepR r) ∨
          (∃ r k j e c, ρ = .bitR r k j e c ∧ ∀ k' < k, ¬S.acc (τ r k')) ∨
          (∃ r k c, ρ = .tileR r k c ∧ ∀ k' ≤ k, ¬S.acc (τ r k'))
      | _ => False) ?_ ?_ ?_ ?_
  · intro ρ hv s0 hs0 s hs
    rw [Set.mem_singleton_iff.mp hs0] at hs
    change AccStep S _ _ _ at hs
    cases ρ with
    | st => cases hs; exact Or.inl rfl
    | sepR r => cases hs; exact Or.inr (Or.inl ⟨r, rfl⟩)
    | en => cases hs
    | bitR r k j e c => cases hs
    | tileR r k c => cases hs
  · intro ρ0 ρ ρ' s s' hv hv' hN hP hs
    change AccStep S _ _ _ at hs
    cases ρ' with
    | st => cases hs; exact hP.elim
    | sepR r' => cases hs; exact hP.elim
    | en =>
      cases hs with
      | fn =>
        exfalso
        obtain ⟨r, k, c, rfl, hk, hr⟩ := next_into_en hN
        obtain ⟨hrh, hkW, rfl⟩ := ok_tile hv
        rw [rowsOf_length] at hr
        have : r = h := by omega
        subst this
        rw [rowLen_rowsOf le_rfl] at hk
        rcases hP with h1 | ⟨_, h1⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨r1, k1, c1, h1, h2⟩
        · cases h1
        · cases h1
        · cases h1
        · cases h1
          obtain ⟨k0, hk0, hacc⟩ := hT.acc
          exact h2 k0 (by omega) hacc
    | bitR r' k' j' e' c' =>
      cases hs with
      | b =>
        refine Or.inr (Or.inr (Or.inl ⟨r', k', j', e', c', rfl, ?_⟩))
        rcases hP with rfl | ⟨r, rfl⟩ | ⟨r, k, j, e, c, rfl, h2⟩ | ⟨r, k, c, rfl, h2⟩
        · obtain ⟨rfl, rfl, rfl⟩ := hN
          intro k'' hk''; omega
        · obtain ⟨rfl, rfl, rfl⟩ := hN
          intro k'' hk''; omega
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
          exact h2
        · obtain ⟨rfl, rfl, rfl, -⟩ := hN
          intro k'' hk''; exact h2 k'' (by omega)
    | tileR r' k' c' =>
      cases hs with
      | t hno =>
        refine Or.inr (Or.inr (Or.inr ⟨r', k', c', rfl, ?_⟩))
        obtain ⟨-, -, rfl⟩ := ok_tile hv'
        have hlast : ¬S.acc (τ r' k') := hno
        rcases hP with rfl | ⟨r, rfl⟩ | ⟨r, k, j, e, c, rfl, h2⟩ | ⟨r, k, c, rfl, h2⟩
        · obtain ⟨rfl, rfl, -⟩ := hN
          intro k'' hk''
          have : k'' = 0 := by omega
          subst this; exact hlast
        · obtain ⟨rfl, rfl, -⟩ := hN
          intro k'' hk''
          have : k'' = 0 := by omega
          subst this; exact hlast
        · obtain ⟨rfl, rfl, -, -⟩ := hN
          intro k'' hk''
          rcases Nat.lt_or_eq_of_le hk'' with hlt | rfl
          · exact h2 k'' hlt
          · exact hlast
        · obtain ⟨rfl, rfl, -, -⟩ := hN
          intro k'' hk''
          rcases Nat.lt_or_eq_of_le hk'' with hlt | rfl
          · exact h2 k'' (by omega)
          · exact hlast
  · intro ρ0 ρ s _ _ hs hP
    rw [Set.mem_singleton_iff.mp hs] at hP
    exact hP
  · intro s hs hacc
    rw [Set.mem_singleton_iff.mp hs] at hacc
    cases hacc

/-! ## Increment errors -/

theorem isDelim_letter {ρ : Role A} (h : IsDelim ρ.letter) :
    ρ = .st ∨ (∃ r, ρ = .sepR r) ∨ (∃ r k c, ρ = .tileR r k c) := by
  cases ρ with
  | st => exact Or.inl rfl
  | sepR r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | tileR r k c => exact Or.inr (Or.inr ⟨r, k, c, rfl⟩)
  | en => exact h.elim
  | bitR => exact h.elim

/-- The run of `incNFA` after a delimiter is at the first bit of the next cell. -/
theorem next_of_delim {ρ ρ' : Role A} {r' k' j' : ℕ} {e' : A} {c' : Cell A}
    (hρ : ρ = .st ∨ (∃ r, ρ = .sepR r) ∨ (∃ r k c, ρ = .tileR r k c))
    (hN : NxT ds h τ ρ ρ') (h' : ρ' = .bitR r' k' j' e' c') : j' = 0 := by
  subst h'
  rcases hρ with rfl | ⟨r, rfl⟩ | ⟨r, k, c, rfl⟩
  · exact hN.2.2
  · exact hN.2.2
  · exact hN.2.2.1

theorem flag_iff (hnd : ds.Nodup) {c : Cell A} {i j : ℕ} {d : A} (hi : ds[i]? = some d)
    (hj : j + 1 = ds.length) :
    Flag ds c.1 d ↔ ∀ m e', i < m → m ≤ j → ds[m]? = some e' → c.1 e' = true := by
  constructor
  · intro hf m e' him hmj hm
    exact hf e' ⟨i, m, him, hi, hm⟩
  · rintro hall e' ⟨i', m, him, hi', hm⟩
    have hil : i < ds.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    have hil' : i' < ds.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi'; cases hi'
    have : i' = i := by
      rw [List.getElem?_eq_getElem hil] at hi
      rw [List.getElem?_eq_getElem hil'] at hi'
      exact (List.Nodup.getElem_inj_iff hnd).mp ((Option.some.inj hi').trans (Option.some.inj hi).symm)
    subst this
    have hml : m < ds.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
    exact hall m e' him (by omega) hm

theorem allOnes_of (c : Cell A) (j : ℕ) (hj : j + 1 = ds.length)
    (h : ∀ m e', m ≤ j → ds[m]? = some e' → c.1 e' = true) : AllOnes ds c.1 := by
  intro d hd
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
  exact h m _ (by omega) (by simp [hm])

theorem sound_inc (hnd : ds.Nodup) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → z ∉ (incNFA (A := A)).accepts := by
  refine sound_scheme incNFA
    (fun _ s ρ => match s with
      | .i0 => False
      | .sc => True
      | .cC d β f => ∃ r k j e c i, ρ = .bitR r k j e c ∧ i ≤ j ∧ ds[i]? = some d ∧
          β = c.1 d ∧ (f = true ↔ ∀ m e', i < m → m ≤ j → ds[m]? = some e' → c.1 e' = true)
      | .cD d β f => d ∈ ds ∧
          ((∃ r k c, ρ = .tileR r k c ∧ β = c.1 d ∧ (f = true ↔ Flag ds c.1 d)) ∨
          (∃ r k j e c, ρ = .bitR r k j e c ∧ 1 ≤ k ∧ β = addr ds (k - 1) d ∧
            (f = true ↔ Flag ds (addr ds (k - 1)) d)))
      | .so => (ρ = .st ∨ (∃ r, ρ = .sepR r) ∨ (∃ r k c, ρ = .tileR r k c)) ∨
          (∃ r k j e c, ρ = .bitR r k j e c ∧ ∀ m e', m ≤ j → ds[m]? = some e' → c.1 e' = true)
      | .ov => ∃ r k c, ρ = .tileR r k c ∧ AllOnes ds c.1
      | .iF => False) ?_ ?_ ?_ ?_
  · intro ρ hv s0 hs0 s hs
    rw [Set.mem_singleton_iff.mp hs0] at hs
    change IncStep _ _ _ at hs
    generalize hl : ρ.letter = l at hs
    cases hs with
    | dsc _ => trivial
    | dso hd => exact Or.inl (isDelim_letter (hl ▸ hd))
  · intro ρ0 ρ ρ' s s' hv hv' hN hP hs
    change IncStep _ _ _ at hs
    -- overflow: no cell follows an all-ones cell in its row
    have hov : ∀ {r k : ℕ} {c : Cell A}, ρ = .tileR r k c → AllOnes ds c.1 →
        (∃ r' k' j' e' c', ρ' = .bitR r' k' j' e' c') ∨ (∃ r' k' c', ρ' = .tileR r' k' c') →
        False := by
      rintro r k c rfl hall hρ'
      obtain ⟨hr, hk, rfl⟩ := ok_tile hv
      have hk1 : k + 1 < 2 ^ ds.length := by
        rcases hρ' with ⟨r', k', j', e', c', rfl⟩ | ⟨r', k', c', rfl⟩
        · have := hN.2.2.2; rwa [rowLen_rowsOf hr] at this
        · have := hN.2.2.2; rwa [rowLen_rowsOf hr] at this
      rw [allOnes_iff ds hnd hk] at hall
      omega
    cases ρ' with
    | st =>
      cases hs with
      | dsc => exact hP.elim
      | dso => exact hP.elim
    | en =>
      cases hs with
      | dsc => exact hP.elim
      | dso => exact hP.elim
    | sepR r' =>
      cases hs with
      | dsc => exact hP.elim
      | dso => exact hP.elim
    | bitR r' k' j' e' c' =>
      change IncStep _ (.bit e' (c'.1 e')) s' at hs
      generalize hγ : c'.1 e' = γ at hs
      cases hs with
      | dsc h0 => exact h0.elim
      | dso h0 => exact h0.elim
      | scan => trivial
      | pick =>
        refine ⟨r', k', j', e', c', j', rfl, le_rfl, (ok_bit hv').2.2.2, hγ.symm, ?_⟩
        simp only [true_iff]
        intro m e'' h1 h2; omega
      | @cbit d β f e γ =>
        obtain ⟨r, k, j, e, c, i, rfl, hij, hi, hβ, hf⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        refine ⟨_, _, _, _, _, i, rfl, by omega, hi, hβ, ?_⟩
        have hj1 := (ok_bit hv').2.2.2
        rw [Bool.and_eq_true, hf]
        constructor
        · rintro ⟨h1, h2⟩ m e'' him hmj hm
          rcases Nat.lt_or_ge m (j + 1) with hlt | hge
          · exact h1 m e'' him (by omega) hm
          · have : m = j + 1 := by omega
            subst this
            rw [hj1] at hm; cases hm
            rw [hγ]
            exact h2
        · intro hall
          refine ⟨fun m e'' him hmj hm => hall m e'' him (by omega) hm, ?_⟩
          rw [← hγ]
          exact hall (j + 1) _ (by omega) le_rfl hj1
      | dbit =>
        obtain ⟨hd, hP⟩ := hP
        refine ⟨hd, Or.inr ⟨_, _, _, _, _, rfl, ?_⟩⟩
        rcases hP with ⟨r, k, c, rfl, hβ, hf⟩ | ⟨r, k, j, e, c, rfl, hk, hβ, hf⟩
        · obtain ⟨rfl, rfl, rfl, -⟩ := hN
          obtain ⟨-, -, rfl⟩ := ok_tile hv
          exact ⟨by omega, hβ, hf⟩
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
          exact ⟨hk, hβ, hf⟩
      | @err d β f γ hne =>
        exfalso
        obtain ⟨hd, hP⟩ := hP
        obtain ⟨-, -, hc', -⟩ := ok_bit hv'
        apply hne
        rw [← hγ, hc']
        simp only
        rcases hP with ⟨r, k, c, hρ, hβ, hf⟩ | ⟨r, k, j, e, c, hρ, hk, hβ, hf⟩
        · subst hρ
          obtain ⟨-, hkk, -, -⟩ := hN
          obtain ⟨-, -, hc⟩ := ok_tile hv
          rw [hc] at hβ hf
          simp only at hβ hf
          rw [hkk, addr_succ ds hnd k hd, hβ]
          congr 1
          cases f <;> simp_all
        · subst hρ
          obtain ⟨-, hkk, -, -⟩ := hN
          rw [hkk]
          have e1 : k = (k - 1) + 1 := by omega
          rw [e1, addr_succ ds hnd (k - 1) hd, hβ]
          congr 1
          clear e1
          cases f <;> simp_all
      | ones =>
        rcases hP with hρ | ⟨r, k, j, e, c, rfl, hall⟩
        · have hj0 := next_of_delim hρ hN rfl
          subst hj0
          refine Or.inr ⟨_, _, _, _, _, rfl, fun m e'' hm hme => ?_⟩
          have : m = 0 := by omega
          subst this
          rw [(ok_bit hv').2.2.2] at hme; cases hme
          exact hγ
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
          refine Or.inr ⟨_, _, _, _, _, rfl, fun m e'' hm hme => ?_⟩
          rcases Nat.lt_or_ge m (j + 1) with hlt | hge
          · exact hall m e'' (by omega) hme
          · have : m = j + 1 := by omega
            subst this
            rw [(ok_bit hv').2.2.2] at hme; cases hme
            exact hγ
      | obit =>
        obtain ⟨r, k, c, rfl, hall⟩ := hP
        exact hov rfl hall (Or.inl ⟨_, _, _, _, _, rfl⟩)
    | tileR r' k' c' =>
      cases hs with
      | dsc => exact hP.elim
      | dso => exact hP.elim
      | @ctile d β f t =>
        obtain ⟨r, k, j, e, c, i, rfl, hij, hi, hβ, hf⟩ := hP
        obtain ⟨rfl, rfl, hj, rfl⟩ := hN
        refine ⟨List.mem_of_getElem? hi, Or.inl ⟨_, _, _, rfl, hβ, ?_⟩⟩
        rw [hf, flag_iff hnd hi hj]
      | otile =>
        refine ⟨_, _, _, rfl, ?_⟩
        rcases hP with hρ | ⟨r, k, j, e, c, rfl, hall⟩
        · have hN0 : ds.length = 0 := by
            rcases hρ with rfl | ⟨r, rfl⟩ | ⟨r, k, c, rfl⟩
            · exact hN.2.2
            · exact hN.2.2
            · exact hN.2.2.1
          intro d hd
          rw [List.length_eq_zero_iff] at hN0
          subst hN0; cases hd
        · obtain ⟨rfl, rfl, hj, rfl⟩ := hN
          exact allOnes_of _ j hj hall
      | otile2 =>
        obtain ⟨r, k, c, rfl, hall⟩ := hP
        exact hov rfl hall (Or.inr ⟨_, _, _, rfl⟩)
  · intro ρ0 ρ s _ _ hs hP
    rw [Set.mem_singleton_iff.mp hs] at hP
    exact hP
  · intro s hs hacc
    rw [Set.mem_singleton_iff.mp hs] at hacc
    cases hacc

/-! ## The bottom row -/

theorem viol_ne_zero {α : A → Bool} (h : Viol ds S α) : ∃ e ∈ ds, α e = true := by
  rcases h with ⟨e, he, h1, -⟩ | ⟨i, j, y, e, -, -, hj, -, -, h1⟩
  · exact ⟨e, he, h1⟩
  · exact ⟨e, List.mem_of_getElem? hj, h1⟩

theorem sound_bot (hrefl : ∀ x, S.le x x) (hdig : ∀ y, S.dig y → y ∈ ds)
    (hT : IsNumCorr ds S h τ) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → z ∉ (botNFA S).accepts := by
  refine sound_scheme (botNFA S)
    (fun _ s ρ => match s with
      | .b1 => ρ = .st ∨ ∃ k c, ρ = .tileR 0 k c
      | .b2 => ∃ k j e c, ρ = .bitR 0 k j e c
      | .bS x => ∃ k j e c, ρ = .bitR 0 k j e c ∧ segOK S x ∧
          ∀ m e', m ≤ j → ds[m]? = some e' → segBit S x e' (c.1 e')
      | .bN => ∃ k j e c, ρ = .bitR 0 k j e c
      | .bP => ∃ k j e c, ρ = .bitR 0 k j e c ∧
          ∃ i y, i ≤ j ∧ ds[i]? = some y ∧ c.1 y = false ∧ S.hasFirst y
      | .bV => ∃ k j e c, ρ = .bitR 0 k j e c ∧ Viol ds S c.1
      | _ => False) ?_ ?_ ?_ ?_
  · intro ρ hv s0 hs0 s hs
    rw [Set.mem_singleton_iff.mp hs0] at hs
    change BotStep S _ _ _ at hs
    cases ρ with
    | st => cases hs; exact Or.inl rfl
    | sepR r => cases hs
    | en => cases hs
    | bitR r k j e c => cases hs
    | tileR r k c => cases hs
  · intro ρ0 ρ ρ' s s' hv hv' hN hP hs
    change BotStep S _ _ _ at hs
    -- from a cell boundary of the bottom row, the next bit is the first of a cell of row 0
    have hb1 : ∀ {r' k' j' e' c'}, ρ' = .bitR r' k' j' e' c' →
        (ρ = .st ∨ ∃ k c, ρ = .tileR 0 k c) → r' = 0 ∧ j' = 0 := by
      rintro r' k' j' e' c' rfl hρ
      rcases hρ with rfl | ⟨k, c, rfl⟩
      · exact ⟨hN.1, hN.2.2⟩
      · exact ⟨hN.1, hN.2.2.1⟩
    cases ρ' with
    | st => cases hs; exact hP.elim
    | sepR r' => cases hs
    | en => cases hs
    | tileR r' k' c' =>
      cases hs with
      | skipT =>
        refine Or.inr ⟨k', c', ?_⟩
        rcases hP with rfl | ⟨k, c, rfl⟩
        · obtain ⟨rfl, -, -⟩ := hN; rfl
        · obtain ⟨rfl, -, -, -⟩ := hN; rfl
      | skip3 =>
        obtain ⟨k, j, e, c, rfl⟩ := hP
        obtain ⟨rfl, rfl, -, rfl⟩ := hN
        exact Or.inr ⟨_, _, rfl⟩
      | @segE x t hno =>
        exfalso
        obtain ⟨k, j, e, c, rfl, hok, hall⟩ := hP
        obtain ⟨rfl, rfl, hj, rfl⟩ := hN
        obtain ⟨-, hkW, hc⟩ := ok_tile hv'
        rw [hc] at hall hno
        simp only at hall hno
        have hbits : ∀ d ∈ ds, segBit S x d (addr ds k' d) := by
          intro d hd
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
          exact hall m ds[m] (by omega) (by simp [hm])
        have hk0 : 0 < k' := by
          rcases Nat.eq_zero_or_pos k' with rfl | hpos
          · exfalso
            have hx : x ∈ ds := hdig x (hok.2 x hok.1 (hrefl x))
            have := (hbits x hx).mpr ⟨hrefl x, hok.1⟩
            simp [addr] at this
          · exact hpos
        exact hT.bot k' hk0 hkW (Or.inl ⟨x, hok, hbits, hno⟩)
      | vE hno =>
        exfalso
        obtain ⟨k, j, e, c, rfl, hviol⟩ := hP
        obtain ⟨rfl, rfl, hj, rfl⟩ := hN
        obtain ⟨-, hkW, hc⟩ := ok_tile hv'
        rw [hc] at hviol hno
        simp only at hviol hno
        have hk0 : 0 < k' := by
          rcases Nat.eq_zero_or_pos k' with rfl | hpos
          · obtain ⟨e, -, he⟩ := viol_ne_zero S hviol
            simp [addr] at he
          · exact hpos
        exact hT.bot k' hk0 hkW (Or.inr ⟨hviol, hno⟩)
    | bitR r' k' j' e' c' =>
      change BotStep S s (.bit e' (c'.1 e')) s' at hs
      generalize hγ : c'.1 e' = γ at hs
      have hj' := (ok_bit hv').2.2.2
      cases hs with
      | skip1 =>
        obtain ⟨rfl, -⟩ := hb1 rfl hP
        exact ⟨_, _, _, _, rfl⟩
      | skip2 =>
        obtain ⟨k, j, e, c, rfl⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        exact ⟨_, _, _, _, rfl⟩
      | @seg1 x e γ hok hsb =>
        obtain ⟨rfl, rfl⟩ := hb1 rfl hP
        refine ⟨_, _, _, _, rfl, hok, fun m e'' hm hme => ?_⟩
        have : m = 0 := by omega
        subst this
        rw [hj'] at hme; cases hme
        rw [hγ]; exact hsb
      | @seg2 x e γ hsb =>
        obtain ⟨k, j, e, c, rfl, hok, hall⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        refine ⟨_, _, _, _, rfl, hok, fun m e'' hm hme => ?_⟩
        rcases Nat.lt_or_ge m (j + 1) with hlt | hge
        · exact hall m e'' (by omega) hme
        · have : m = j + 1 := by omega
          subst this
          rw [hj'] at hme; cases hme
          rw [hγ]; exact hsb
      | ns1 =>
        obtain ⟨rfl, -⟩ := hb1 rfl hP
        exact ⟨_, _, _, _, rfl⟩
      | ns2 =>
        obtain ⟨k, j, e, c, rfl⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        exact ⟨_, _, _, _, rfl⟩
      | nv1 hvi =>
        obtain ⟨rfl, -⟩ := hb1 rfl hP
        exact ⟨_, _, _, _, rfl, Or.inl ⟨_, List.mem_of_getElem? hj', hγ, hvi⟩⟩
      | nv2 hvi =>
        obtain ⟨k, j, e, c, rfl⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        exact ⟨_, _, _, _, rfl, Or.inl ⟨_, List.mem_of_getElem? hj', hγ, hvi⟩⟩
      | np1 hfi =>
        obtain ⟨rfl, rfl⟩ := hb1 rfl hP
        exact ⟨_, _, _, _, rfl, 0, _, le_rfl, hj', hγ, hfi⟩
      | np2 hfi =>
        obtain ⟨k, j, e, c, rfl⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        exact ⟨_, _, _, _, rfl, _, _, le_rfl, hj', hγ, hfi⟩
      | pp =>
        obtain ⟨k, j, e, c, rfl, i, y, hij, hy, h1, h2⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        exact ⟨_, _, _, _, rfl, i, y, by omega, hy, h1, h2⟩
      | pv =>
        obtain ⟨k, j, e, c, rfl, i, y, hij, hy, h1, h2⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        exact ⟨_, _, _, _, rfl, Or.inr ⟨i, j + 1, y, e', by omega, hy, hj', h1, h2, hγ⟩⟩
      | vv =>
        obtain ⟨k, j, e, c, rfl, hviol⟩ := hP
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
        exact ⟨_, _, _, _, rfl, hviol⟩
  · intro ρ0 ρ s _ _ hs hP
    rw [Set.mem_singleton_iff.mp hs] at hP
    exact hP
  · intro s hs hacc
    rw [Set.mem_singleton_iff.mp hs] at hacc
    cases hacc

/-! ## Vertical errors -/

/-- The role `ρ` is in cell `k` of row `r`. -/
def CellOf (ρ : Role A) (r k : ℕ) : Prop :=
  (∃ i e c, ρ = .bitR r k i e c) ∨ (∃ c, ρ = .tileR r k c)

/-- The role `ρ` is a bit or a tile of row `r`. -/
def InRow (ρ : Role A) (r : ℕ) : Prop :=
  (∃ k j e c, ρ = .bitR r k j e c) ∨ (∃ k c, ρ = .tileR r k c)

theorem cellOf_unique {ρ : Role A} {r k r' k' : ℕ} (h : CellOf ρ r k) (h' : CellOf ρ r' k') :
    r = r' ∧ k = k' := by
  rcases h with ⟨i, e, c, rfl⟩ | ⟨c, rfl⟩ <;> rcases h' with ⟨i', e', c', h'⟩ | ⟨c', h'⟩ <;>
    cases h' <;> exact ⟨rfl, rfl⟩

theorem inRow_next {ρ ρ' : Role A} {r : ℕ} (hρ : InRow ρ r) (hN : NxT ds h τ ρ ρ')
    (hρ' : (∃ k j e c, ρ' = .bitR r k j e c) ∨ (∃ k c, ρ' = .tileR r k c) ∨
      (∃ r' k' j' e' c', ρ' = .bitR r' k' j' e' c') ∨ (∃ r' k' c', ρ' = .tileR r' k' c')) :
    InRow ρ' r := by
  rcases hρ' with ⟨k, j, e, c, rfl⟩ | ⟨k, c, rfl⟩ | ⟨r', k', j', e', c', rfl⟩ | ⟨r', k', c', rfl⟩
  · exact Or.inl ⟨_, _, _, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩
  · rcases hρ with ⟨k, j, e, c, rfl⟩ | ⟨k, c, rfl⟩
    · obtain ⟨rfl, -⟩ := hN; exact Or.inl ⟨_, _, _, _, rfl⟩
    · obtain ⟨rfl, -⟩ := hN; exact Or.inl ⟨_, _, _, _, rfl⟩
  · rcases hρ with ⟨k, j, e, c, rfl⟩ | ⟨k, c, rfl⟩
    · obtain ⟨rfl, -⟩ := hN; exact Or.inr ⟨_, _, rfl⟩
    · obtain ⟨rfl, -⟩ := hN; exact Or.inr ⟨_, _, rfl⟩

/-- The invariant of the vertical automata on the word of a tiling. -/
def VInv (j : Option A) (ρ0 : Role A) : VS A → Role A → Prop
  | .w0, ρ => ∃ r k i e0 c, ρ0 = .bitR r k i e0 c ∧ ∃ j' e, ρ = .bitR r k j' e c
  | .w1 β, ρ => ∃ d, j = some d ∧ ∃ r k, CellOf ρ0 r k ∧ β = addr ds k d ∧
      ∃ j' e c, ρ = .bitR r k j' e c
  | .w2 β t, ρ => ∃ r k, CellOf ρ0 r k ∧ (∀ d, j = some d → β = addr ds k d) ∧ t = τ r k ∧
      InRow ρ r
  | .w3 β t, ρ => ∃ r k, CellOf ρ0 r k ∧ (∀ d, j = some d → β = addr ds k d) ∧ t = τ r k ∧
      (ρ = .sepR r ∨ InRow ρ (r + 1))
  | .w4 t, ρ => ∃ d, j = some d ∧ ∃ r k k', CellOf ρ0 r k ∧ t = τ r k ∧
      addr ds k d = addr ds k' d ∧ ∃ j' e c, ρ = .bitR (r + 1) k' j' e c
  | .wF, ρ => ∃ r k k' c', CellOf ρ0 r k ∧ ρ = .tileR (r + 1) k' c' ∧
      ¬S.vert (τ r k) (τ (r + 1) k') ∧ (∀ d, j = some d → addr ds k d = addr ds k' d)

theorem vInv_start (j : Option A) :
    ∀ ρ, RoleOK ds (rowsOf ds h τ) ρ → ∀ s0 ∈ (vNFA S j).start, ∀ s ∈ (vNFA S j).step s0 ρ.letter,
      VInv (ds := ds) S (τ := τ) j ρ s ρ := by
  intro ρ hv s0 hs0 s hs
  rw [Set.mem_singleton_iff.mp hs0] at hs
  change VStep S j _ _ _ at hs
  cases ρ with
  | st => cases hs
  | en => cases hs
  | sepR r => cases hs
  | bitR r k i e c =>
    change VStep S j _ (.bit e (c.1 e)) s at hs
    generalize hγ : c.1 e = γ at hs
    cases hs with
    | b => exact ⟨r, k, i, e, c, rfl, i, e, rfl⟩
    | pick hj =>
      obtain ⟨-, -, hc, -⟩ := ok_bit hv
      refine ⟨e, hj, r, k, Or.inl ⟨i, e, c, rfl⟩, ?_, i, e, c, rfl⟩
      rw [← hγ, hc]
  | tileR r k c =>
    cases hs with
    | t0 hj =>
      obtain ⟨-, -, hc⟩ := ok_tile hv
      refine ⟨r, k, Or.inr ⟨c, rfl⟩, (fun (d : A) (hd : j = some d) => by rw [hj] at hd; cases hd), by rw [hc],
        Or.inr ⟨k, c, rfl⟩⟩

theorem vInv_step (j : Option A) :
    ∀ ρ0 ρ ρ' s s', RoleOK ds (rowsOf ds h τ) ρ → RoleOK ds (rowsOf ds h τ) ρ' →
      NxT ds h τ ρ ρ' → VInv (ds := ds) S (τ := τ) j ρ0 s ρ → s' ∈ (vNFA S j).step s ρ'.letter →
      VInv (ds := ds) S (τ := τ) j ρ0 s' ρ' := by
  intro ρ0 ρ ρ' s s' hv hv' hN hP hs
  change VStep S j _ _ _ at hs
  cases ρ' with
  | st => cases hs
  | en => cases hs
  | sepR r' =>
    cases hs with
    | sp =>
      obtain ⟨r, k, h0, hβ, ht, hrow⟩ := hP
      obtain ⟨k1, c1, rfl, -, -⟩ := next_into_sep hN
      have : r' = r := by
        rcases hrow with ⟨_, _, _, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1 <;> rfl
      subst this
      exact ⟨r', k, h0, hβ, ht, Or.inl rfl⟩
  | bitR r' k' j' e' c' =>
    change VStep S j _ (.bit e' (c'.1 e')) s' at hs
    generalize hγ : c'.1 e' = γ at hs
    cases hs with
    | b =>
      obtain ⟨r, k, i, e0, c, h0, j1, e1, rfl⟩ := hP
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      exact ⟨_, _, i, e0, _, h0, _, _, rfl⟩
    | pick hj =>
      obtain ⟨r, k, i, e0, c, h0, j1, e1, rfl⟩ := hP
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      obtain ⟨-, -, hc, -⟩ := ok_bit hv'
      refine ⟨e', hj, _, _, Or.inl ⟨i, e0, _, h0⟩, ?_, _, _, _, rfl⟩
      rw [← hγ, hc]
    | b1 =>
      obtain ⟨d, hj, r, k, h0, hβ, j1, e1, c, rfl⟩ := hP
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      exact ⟨d, hj, _, _, h0, hβ, _, _, _, rfl⟩
    | b2 =>
      obtain ⟨r, k, h0, hβ, ht, hrow⟩ := hP
      exact ⟨r, k, h0, hβ, ht, inRow_next hrow hN (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))⟩
    | b3 =>
      obtain ⟨r, k, h0, hβ, ht, hrow⟩ := hP
      refine ⟨r, k, h0, hβ, ht, Or.inr ?_⟩
      rcases hrow with rfl | hrow
      · obtain ⟨rfl, -⟩ := hN; exact Or.inl ⟨_, _, _, _, rfl⟩
      · exact inRow_next hrow hN (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    | @pick2 _ β t hj =>
      obtain ⟨r, k, h0, hβ, ht, hrow⟩ := hP
      have hr' : r' = r + 1 := by
        rcases hrow with rfl | hrow
        · exact hN.1
        · rcases inRow_next hrow hN (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))) with
            ⟨_, _, _, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1; rfl
      subst hr'
      obtain ⟨-, -, hc, -⟩ := ok_bit hv'
      refine ⟨e', hj, r, k, k', h0, ht, ?_, _, _, _, rfl⟩
      rw [← hβ e' hj, ← hγ, hc]
    | b4 =>
      obtain ⟨d, hj, r, k, k1, h0, ht, hb, j1, e1, c, rfl⟩ := hP
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      exact ⟨d, hj, r, k, _, h0, ht, hb, _, _, _, rfl⟩
  | tileR r' k' c' =>
    cases hs with
    | t0 hj =>
      obtain ⟨r, k, i, e0, c, h0, j1, e1, rfl⟩ := hP
      obtain ⟨rfl, rfl, -, rfl⟩ := hN
      obtain ⟨-, -, hc⟩ := ok_tile hv'
      refine ⟨_, _, Or.inl ⟨i, e0, _, h0⟩, (fun (d : A) (hd : j = some d) => by rw [hj] at hd; cases hd), by rw [hc],
        Or.inr ⟨_, _, rfl⟩⟩
    | t1 =>
      obtain ⟨d, hj, r, k, h0, hβ, j1, e1, c, rfl⟩ := hP
      obtain ⟨rfl, rfl, -, rfl⟩ := hN
      obtain ⟨-, -, hc⟩ := ok_tile hv'
      refine ⟨_, _, h0, fun d' hd' => ?_, by rw [hc], Or.inr ⟨_, _, rfl⟩⟩
      rw [hj] at hd'; cases hd'; exact hβ
    | t2 =>
      obtain ⟨r, k, h0, hβ, ht, hrow⟩ := hP
      exact ⟨r, k, h0, hβ, ht, inRow_next hrow hN (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)))⟩
    | t3 =>
      obtain ⟨r, k, h0, hβ, ht, hrow⟩ := hP
      refine ⟨r, k, h0, hβ, ht, Or.inr ?_⟩
      rcases hrow with rfl | hrow
      · obtain ⟨rfl, -⟩ := hN; exact Or.inr ⟨_, _, rfl⟩
      · exact inRow_next hrow hN (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)))
    | e4 hno =>
      obtain ⟨d, hj, r, k, k1, h0, ht, hb, j1, e1, c, rfl⟩ := hP
      obtain ⟨rfl, rfl, -, rfl⟩ := hN
      obtain ⟨-, -, hc⟩ := ok_tile hv'
      refine ⟨r, k, _, _, h0, rfl, ?_, fun d' hd' => ?_⟩
      · rw [ht, hc] at hno; exact hno
      · rw [hj] at hd'; cases hd'; exact hb
    | e3 hj hno =>
      obtain ⟨r, k, h0, hβ, ht, hrow⟩ := hP
      have hr' : r' = r + 1 := by
        rcases hrow with rfl | hrow
        · exact hN.1
        · rcases inRow_next hrow hN (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))) with
            ⟨_, _, _, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1; rfl
      subst hr'
      obtain ⟨-, -, hc⟩ := ok_tile hv'
      refine ⟨r, k, k', c', h0, rfl, ?_, fun (d : A) (hd : j = some d) => by rw [hj] at hd; cases hd⟩
      rw [ht, hc] at hno; exact hno

/-- **No vertical error**: no factor of the word of a tiling is accepted by all the vertical
automata. -/
theorem sound_vert (hnd : ds.Nodup) (hT : IsNumCorr ds S h τ) (z : List (Letter A))
    (hz : z <:+: enc ds (rowsOf ds h τ)) (h0 : z ∈ (vNFA S none).accepts)
    (hd : ∀ d ∈ ds, z ∈ (vNFA S (some d)).accepts) : False := by
  rw [← map_letter_roleList] at hz
  obtain ⟨rs, hrs, rfl⟩ := List.infix_map_iff.mp hz
  have hW := roleList_chain ds (rowsOf_good (ds := ds) (h := h) (τ := τ)).1 rowsOf_good.2
  have hfinal : ∀ j : Option A, rs.map Role.letter ∈ (vNFA S j).accepts →
      ∃ (ρ0 : Role A) (rest : List (Role A)), rs = ρ0 :: rest ∧
        VInv (ds := ds) S (τ := τ) j ρ0 .wF ((ρ0 :: rest).getLast (List.cons_ne_nil _ _)) := by
    intro j hacc
    rw [NFA.mem_accepts] at hacc
    obtain ⟨sF, hsF, hrun⟩ := hacc
    cases rs with
    | nil =>
      simp only [List.map_nil, NFA.evalFrom_nil] at hrun
      rw [Set.mem_singleton_iff.mp hrun] at hsF; cases hsF
    | cons ρ0 rest =>
      refine ⟨ρ0, rest, rfl, ?_⟩
      have := run_inv (vNFA S j) Role.letter _ (RoleOK ds (rowsOf ds h τ)) (VInv (ds := ds) S (τ := τ) j)
        (vInv_start S j) (vInv_step S j) (hW.infix hrs)
        (fun x hx => roleOK_of_mem ds (hrs.subset hx)) hrun
      rwa [Set.mem_singleton_iff.mp hsF] at this
  obtain ⟨ρ0, rest, rfl, hF0⟩ := hfinal none h0
  obtain ⟨r, k, k', c', hc0, hlast, hno, -⟩ := hF0
  have hv0 : RoleOK ds (rowsOf ds h τ) ρ0 := roleOK_of_mem ds (hrs.subset (List.mem_cons_self ..))
  have hvl : RoleOK ds (rowsOf ds h τ) ((ρ0 :: rest).getLast (List.cons_ne_nil _ _)) :=
    roleOK_of_mem ds (hrs.subset (List.getLast_mem _))
  rw [hlast] at hvl
  obtain ⟨hr1, hk', -⟩ := ok_tile hvl
  have hk : k < 2 ^ ds.length := by
    rcases hc0 with ⟨i, e, c, rfl⟩ | ⟨c, rfl⟩
    · exact (ok_bit hv0).2.1
    · exact (ok_tile hv0).2.1
  have heq : AEq ds (addr ds k) (addr ds k') := by
    intro d hdd
    obtain ⟨ρ0', rest', he, hFd⟩ := hfinal (some d) (hd d hdd)
    cases he
    obtain ⟨r2, k2, k2', c2, hc2, hlast2, -, hbit⟩ := hFd
    obtain ⟨rfl, rfl⟩ := cellOf_unique hc0 hc2
    rw [hlast] at hlast2
    cases hlast2
    exact hbit d rfl
  have := addr_inj ds hnd hk hk' heq
  subst this
  exact hno (hT.vert r (by omega) k hk)

end VM
