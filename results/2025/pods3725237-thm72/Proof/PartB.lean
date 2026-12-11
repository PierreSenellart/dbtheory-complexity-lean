import Proof.Complete

/-!
# Words without errors are corridor tilings

A word of the shape automaton none of whose factors is accepted by all the automata
`lNFA j` (`j ∈ none :: ds.map some`) exists iff the corridor of width `2 ^ |ds|` can be tiled.
-/

namespace VM

variable {A : Type} (ds : List A) (S : TSys A)

/-- The indices of the atoms `Lⱼ`. -/
def Js : List (Option A) := none :: ds.map some

theorem botErr_congr {α β : A → Bool} (h : AEq ds α β) (t : A) :
    BotErr ds S α t ↔ BotErr ds S β t := by
  unfold BotErr Viol
  constructor
  · rintro (⟨x, h1, h2, h3⟩ | ⟨(⟨e, he, h1, h2⟩ | ⟨i, j, y, e, h1, h2, h3, h4, h5, h6⟩), h7⟩)
    · exact Or.inl ⟨x, h1, fun d hd => (h d hd) ▸ h2 d hd, h3⟩
    · exact Or.inr ⟨Or.inl ⟨e, he, (h e he) ▸ h1, h2⟩, h7⟩
    · exact Or.inr ⟨Or.inr ⟨i, j, y, e, h1, h2, h3, (h y (List.mem_of_getElem? h2)) ▸ h4, h5,
        (h e (List.mem_of_getElem? h3)) ▸ h6⟩, h7⟩
  · rintro (⟨x, h1, h2, h3⟩ | ⟨(⟨e, he, h1, h2⟩ | ⟨i, j, y, e, h1, h2, h3, h4, h5, h6⟩), h7⟩)
    · exact Or.inl ⟨x, h1, fun d hd => (h d hd).symm ▸ h2 d hd, h3⟩
    · exact Or.inr ⟨Or.inl ⟨e, he, (h e he).symm ▸ h1, h2⟩, h7⟩
    · exact Or.inr ⟨Or.inr ⟨i, j, y, e, h1, h2, h3, (h y (List.mem_of_getElem? h2)).symm ▸ h4, h5,
        (h e (List.mem_of_getElem? h3)).symm ▸ h6⟩, h7⟩

theorem not_mem_mc_enc (rows : List (List (Cell A))) : Letter.mc ∉ enc ds rows := by
  rw [← map_letter_roleList]
  intro h
  obtain ⟨ρ, -, hρ⟩ := List.mem_map.mp h
  cases ρ <;> simp [Role.letter] at hρ

variable {ds S}

/-- **Soundness**: the word of a tiling has no common error factor. -/
theorem sound_all (hnd : ds.Nodup) (hrefl : ∀ x, S.le x x) (hdig : ∀ y, S.dig y → y ∈ ds)
    {h : ℕ} {τ : ℕ → ℕ → A} (hT : IsNumCorr ds S h τ) :
    ∀ z, z <:+: enc ds (rowsOf ds h τ) → ∃ j ∈ Js ds, z ∉ (lNFA S j).accepts := by
  intro z hz
  by_contra hall
  push Not at hall
  have noErr : z ∉ (errNFA S).accepts := by
    rw [mem_errNFA S]
    rintro (h1 | h1 | h1 | h1 | h1 | h1 | h1)
    · exact sound_inc hnd z hz h1
    · exact sound_hor S hT z hz h1
    · exact sound_fst S hT z hz h1
    · exact sound_lst S hnd hT z hz h1
    · exact sound_st S hT z hz h1
    · exact sound_acc S hT z hz h1
    · exact sound_bot S hrefl hdig hT z hz h1
  have noMc : z ∉ (mcNFA (A := A)).accepts := by
    rw [mcNFA_accepts]
    rintro rfl
    exact not_mem_mc_enc ds _ (hz.subset (List.mem_singleton_self _))
  have hV : ∀ j ∈ Js ds, z ∈ (vNFA S j).accepts := by
    intro j hj
    rcases (mem_lNFA S).mp (hall j hj) with h1 | h1 | h1
    · exact h1
    · exact absurd h1 noErr
    · exact absurd h1 noMc
  exact sound_vert S hnd hT z hz (hV none (List.mem_cons_self ..))
    (fun d hd => hV (some d) (List.mem_cons_of_mem _ (List.mem_map_of_mem hd)))

/-- **Completeness**: a well-shaped word without common error factor encodes a tiling. -/
theorem complete_all (hnd : ds.Nodup) (hrefl : ∀ x, S.le x x) (hdig : ∀ y, S.dig y → y ∈ ds)
    {rows : List (List (Cell A))} (hgood : GoodRows S.tile rows)
    (H : ∀ z, z <:+: enc ds rows → ∃ j ∈ Js ds, z ∉ (lNFA S j).accepts) :
    ∃ h τ, IsNumCorr ds S h τ := by
  have noErr : ∀ z, z <:+: enc ds rows → z ∉ (errNFA S).accepts := by
    intro z hz hz'
    obtain ⟨j, -, hn⟩ := H z hz
    exact hn ((mem_lNFA S).mpr (Or.inr (Or.inl hz')))
  have noE : ∀ {σ : Type} (M : NFA (Letter A) σ),
      (∀ z, z ∈ M.accepts → z ∈ (errNFA S).accepts) →
      (∃ z, z <:+: enc ds rows ∧ z ∈ M.accepts) → False := by
    rintro σ M hM ⟨z, hz, hz'⟩
    exact noErr z hz (hM z hz')
  have eInc : ∀ z, z ∈ (incNFA (A := A)).accepts → z ∈ (errNFA S).accepts :=
    fun z h => (mem_errNFA S).mpr (Or.inl h)
  have eHor : ∀ z, z ∈ (horNFA S).accepts → z ∈ (errNFA S).accepts :=
    fun z h => (mem_errNFA S).mpr (Or.inr (Or.inl h))
  have eFst : ∀ z, z ∈ (fstNFA (A := A) S).accepts → z ∈ (errNFA S).accepts :=
    fun z h => (mem_errNFA S).mpr (Or.inr (Or.inr (Or.inl h)))
  have eLst : ∀ z, z ∈ (lstNFA (A := A) S).accepts → z ∈ (errNFA S).accepts :=
    fun z h => (mem_errNFA S).mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have eSt : ∀ z, z ∈ (stNFA (A := A) S).accepts → z ∈ (errNFA S).accepts :=
    fun z h => (mem_errNFA S).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have eAcc : ∀ z, z ∈ (accNFA (A := A) S).accepts → z ∈ (errNFA S).accepts :=
    fun z h => (mem_errNFA S).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have eBot : ∀ z, z ∈ (botNFA S).accepts → z ∈ (errNFA S).accepts :=
    fun z h => (mem_errNFA S).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have noV : ∀ z, z <:+: enc ds rows → z ∈ (vNFA S none).accepts →
      (∀ d ∈ ds, z ∈ (vNFA S (some d)).accepts) → False := by
    intro z hz h0 hd
    obtain ⟨j, hj, hn⟩ := H z hz
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hn ((mem_lNFA S).mpr (Or.inl h0))
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hj
      exact hn ((mem_lNFA S).mpr (Or.inl (hd d hd')))
  obtain ⟨h0, hrows⟩ := hgood
  have hn : 0 < rows.length := List.length_pos_iff.mpr h0
  have hne : ∀ r (hr : r < rows.length), rows[r] ≠ [] := fun r hr =>
    (hrows _ (List.getElem_mem hr)).1
  have htile : ∀ r (hr : r < rows.length) k (hk : k < rows[r].length), S.tile (rows[r][k]).2 :=
    fun r hr k hk => (hrows _ (List.getElem_mem hr)).2 _ (List.getElem_mem hk)
  -- the first and last cells, and the increments
  have F1 : ∀ r (hr : r < rows.length),
      AllZero ds (rows[r][0]'(List.length_pos_iff.mpr (hne r hr))).1 ∧
      S.edgeL (rows[r][0]'(List.length_pos_iff.mpr (hne r hr))).2 := by
    intro r hr
    by_contra hc
    rw [not_and_or] at hc
    exact noE _ eFst (comp_fst ds S hr (hne r hr) hc)
  have F2 : ∀ r (hr : r < rows.length) k (hk : k + 1 < rows[r].length),
      ¬AllOnes ds (rows[r][k]'(by omega)).1 ∧ Incr ds (rows[r][k]'(by omega)).1 (rows[r][k + 1]'hk).1 := by
    intro r hr k hk
    by_contra hc
    rw [not_and_or, not_not] at hc
    exact noE _ eInc (comp_inc ds hnd hr hk hc)
  have F3 : ∀ r (hr : r < rows.length), AllOnes ds (rows[r].getLast (hne r hr)).1 ∧
      S.edgeR (rows[r].getLast (hne r hr)).2 := by
    intro r hr
    by_contra hc
    rw [not_and_or] at hc
    exact noE _ eLst (comp_lst ds S hr (hne r hr) hc)
  have hrow : ∀ r (hr : r < rows.length), rows[r].length = 2 ^ ds.length ∧
      ∀ k (hk : k < rows[r].length), AEq ds (rows[r][k]).1 (addr ds k) := fun r hr =>
    row_addr ds hnd rows[r] (hne r hr) (F1 r hr).1 (F2 r hr) (F3 r hr).1
  -- the tiling
  let c00 := rows[0][0]'(List.length_pos_iff.mpr (hne 0 hn))
  let τ : ℕ → ℕ → A := fun r k => ((rows.getD r []).getD k c00).2
  have hτ : ∀ r (hr : r < rows.length) k (hk : k < rows[r].length), τ r k = (rows[r][k]).2 := by
    intro r hr k hk
    simp only [τ, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hk]
  refine ⟨rows.length - 1, τ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr k hk
    have hr' : r < rows.length := by omega
    have hk' : k < rows[r].length := by rw [(hrow r hr').1]; exact hk
    rw [hτ r hr' k hk']
    exact htile r hr' k hk'
  · rw [hτ 0 hn 0 (List.length_pos_iff.mpr (hne 0 hn))]
    by_contra hc
    exact noE _ eSt (comp_st ds S h0 (hne 0 hn) hc)
  · intro k hk0 hkW
    have hk' : k < rows[0].length := by rw [(hrow 0 hn).1]; exact hkW
    rw [hτ 0 hn k hk', ← botErr_congr ds S ((hrow 0 hn).2 k hk')]
    intro hc
    exact noE _ eBot (comp_bot ds S hrefl hdig h0 hk' hc)
  · intro r hr
    have hr' : r < rows.length := by omega
    rw [hτ r hr' 0 (List.length_pos_iff.mpr (hne r hr'))]
    exact (F1 r hr').2
  · intro r hr
    have hr' : r < rows.length := by omega
    have hl := (hrow r hr').1
    have hk' : 2 ^ ds.length - 1 < rows[r].length := by
      have := Nat.one_le_two_pow (n := ds.length); omega
    rw [hτ r hr' _ hk']
    have := (F3 r hr').2
    rw [List.getLast_eq_getElem] at this
    simpa [hl] using this
  · intro r hr k hk
    have hr' : r < rows.length := by omega
    have hk' : k + 1 < rows[r].length := by rw [(hrow r hr').1]; exact hk
    rw [hτ r hr' k (by omega), hτ r hr' (k + 1) hk']
    by_contra hc
    exact noE _ eHor (comp_hor ds S hr' hk' hc)
  · intro r hr k hk
    have hr1 : r + 1 < rows.length := by omega
    have hk1 : k < rows[r].length := by rw [(hrow r (by omega)).1]; exact hk
    have hk2 : k < rows[r + 1].length := by rw [(hrow (r + 1) hr1).1]; exact hk
    rw [hτ r (by omega) k hk1, hτ (r + 1) hr1 k hk2]
    by_contra hc
    have haeq : AEq ds (rows[r][k]).1 (rows[r + 1][k]).1 := fun d hd =>
      ((hrow r (by omega)).2 k hk1 d hd).trans ((hrow (r + 1) hr1).2 k hk2 d hd).symm
    obtain ⟨z, hz, hz0, hzd⟩ := comp_vert ds S hr1 hk1 hk2 haeq hc
    exact noV z hz hz0 hzd
  · have hl : rows.length - 1 < rows.length := by omega
    by_contra hc
    push Not at hc
    refine noE _ eAcc (comp_acc ds S h0 fun c hc' => ?_)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc'
    have hkW : k < 2 ^ ds.length := by rw [← (hrow _ hl).1]; exact hk
    have := hc k hkW
    rwa [hτ _ hl k hk] at this

/-- **Part B**: a well-shaped word without common error factor exists iff the corridor can be
tiled. -/
theorem partB (hnd : ds.Nodup) (hrefl : ∀ x, S.le x x) (hdig : ∀ y, S.dig y → y ∈ ds) :
    (∃ w ∈ (shapeNFA ds S.tile).accepts, ∀ z, z <:+: w → ∃ j ∈ Js ds, z ∉ (lNFA S j).accepts) ↔
      ∃ h τ, IsNumCorr ds S h τ := by
  constructor
  · rintro ⟨w, hw, H⟩
    obtain ⟨rows, hgood, rfl⟩ := (shape_accepts_iff hnd).mp hw
    exact complete_all hnd hrefl hdig hgood H
  · rintro ⟨h, τ, hT⟩
    refine ⟨enc ds (rowsOf ds h τ), enc_accepted ds S.tile ⟨rowsOf_good.1, fun row hrow => ?_⟩,
      sound_all hnd hrefl hdig hT⟩
    refine ⟨rowsOf_good.2 row hrow, fun c hc => ?_⟩
    simp only [rowsOf, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    exact hT.tile r (by omega) k hk

end VM
