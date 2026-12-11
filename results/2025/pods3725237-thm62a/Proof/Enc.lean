import Proof.Rows

/-!
# The encoding of corridor tilings

**The main theorem of the encoding** (Figueira's Lemma 8, as varied in Proposition 6.1):
a word accepted by the bottom-row automaton, without local errors and without vertical
errors, exists iff the wide corridor can be tiled.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

variable {A : Type} [Language.wtile.Structure A] [Finite A]

set_option quotPrecheck false in
local notation "NN" => (ds (A := A)).length

set_option quotPrecheck false in
local notation "WW" => (Wd.cols (A := A)).length

theorem divmod (k c W : ℕ) (hc : c < W) : (k * W + c) / W = k ∧ (k * W + c) % W = c := by
  have hW : 0 < W := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem split_idx (i W : ℕ) (hW : 0 < W) : i = i / W * W + i % W := by
  have := Nat.div_add_mod i W
  rw [Nat.mul_comm] at this
  omega

section Lin

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

theorem tile_valid (cs : List (Cell A)) (hval : ∀ ℓ ∈ fmt cs, ℓ.Valid) (i : ℕ)
    (hi : i < cs.length) : WTTile cs[i].t ∧ (cs[i].r = true → WTEdgeL cs[i].t) := by
  obtain ⟨h, e⟩ := fmt_tile cs i hi
  have := hval _ (List.getElem_mem h)
  rw [e] at this
  exact this

open Classical in
/-- **Soundness**: a word without errors draws a tiling. -/
theorem tileable_of_word (u : List (Ltr A)) (hval : ∀ ℓ ∈ u, ℓ.Valid) (hK : KAut.Acc u)
    (hF : ¬HasFactor FAut.Acc u) (hG : ¬HasFactor GAll u) :
    (wideTileData A).CorridorTileable := by
  have hW := W_pos' hlin
  obtain ⟨h0, hd0, hfin⟩ := kacc_ends u hK
  have hocc : ∀ m, ¬Occ m u := fun m h => hF ((hasFactor_F_iff_occ u).mpr ⟨m, h⟩)
  have hchain : Chain u := by
    by_contra hc
    exact hocc .win ((occ_win u).mpr hc)
  obtain ⟨cs, hpos, rfl⟩ := parse hlin u h0 hd0 hfin hchain
  have hflags := flags_of_chain hlin cs hchain
  obtain ⟨hr0, hst, hz, hrow0⟩ := (kacc_fmt cs hflags.1).mp hK
  have hinc : IncrCells cs := fun i o hi ho => by
    by_contra hne
    exact hocc .incr ((occ_incr hlin cs).mpr ⟨i, o, hi, ho, hne⟩)
  obtain ⟨hne, hmod, hcells⟩ := proper_of hlin cs hpos hflags hz hinc
  -- the rows
  set M := cs.length with hM
  obtain ⟨H, hH⟩ : ∃ H, M = H * WW := ⟨M / WW, by
    have := split_idx M WW hW; rw [hmod] at this; omega⟩
  have hH1 : 1 ≤ H := by
    rcases H with _ | H
    · simp at hH; omega
    · omega
  have hidx : ∀ k c, k < H → c < WW → k * WW + c < M := by
    intro k c hk hc
    have := Nat.mul_le_mul_right WW (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at this
    omega
  have hcol : ∀ k c (hk : k < H) (hc : c < WW),
      (cs[k * WW + c]'(hidx k c hk hc)).s = (Wd.cols (A := A))[c] := by
    intro k c hk hc
    rw [(hcells _ _).1]
    exact getElem_idx_eq _ (divmod k c WW hc).2 _
  have hrs : ∀ i (hi : i < M), (cs[i].r = true ↔ i % WW = 0) := fun i hi => (hcells i hi).2
  -- the tiling
  let τ : ℕ → WPoint A → WPoint A := fun k x => match x with
    | Sum.inl s => Sum.inr (cs.getD (k * WW + (Wd.cols (A := A)).idxOf s) cs[0]).t
    | Sum.inr _ => Sum.inr cs[0].t
  have hτ : ∀ k c (hk : k < H) (hc : c < WW),
      τ k (Sum.inl (Wd.cols (A := A))[c]) = Sum.inr (cs[k * WW + c]'(hidx k c hk hc)).t := by
    intro k c hk hc
    simp only [τ, List.Nodup.idxOf_getElem (Wd.cols_nodup hlin) c hc,
      List.getD_eq_getElem _ _ (hidx k c hk hc)]
  have hposn := Wd.posn_iff_cols hlin
  refine ⟨H - 1, τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tiles
    intro k x hk hx
    obtain ⟨c, hc, rfl⟩ := (hposn x).mp hx
    rw [hτ k c (by omega) hc]
    exact (tile_valid hlin cs hval _ _).1
  · -- the bottom row
    intro x hx
    obtain ⟨c, hc, rfl⟩ := (hposn x).mp hx
    have hmin : MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (Wd.cols (A := A))[c]) ↔
        c = 0 := by
      rw [Wd.minPos_iff hlin]
      constructor
      · intro h
        exact Wd.cols_inj hlin hc (Wd.W_pos hlin) (Sum.inl_injective h)
      · rintro rfl; rfl
    rw [hmin, hτ 0 c (by omega) hc]
    constructor
    · rintro rfl
      show WTStart _
      simpa using hst
    · intro hc0
      have hcM : c < M := by have := hidx 0 c (by omega) hc; simpa using this
      have := hrow0 c (by simpa using hcM) (by omega) (fun j hj hj1 hjc => by
        cases h : cs[j].r
        · rfl
        · have := (hrs j hj).mp h
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega)
      have hs : cs[c].s = (Wd.cols (A := A))[c] := by
        have := hcol 0 c (by omega) hc; simpa using this
      rw [hs] at this
      have e := (kfirst_iff hlin _ (Wd.cols_isPos hlin c hc) _).mp this
      simpa using e
  · -- the left edge
    intro k x hk hx
    rw [Wd.minPos_iff hlin] at hx
    subst hx
    rw [hτ k 0 (by omega) (Wd.W_pos hlin)]
    refine (tile_valid hlin cs hval _ _).2 ((hrs _ _).mpr ?_)
    simp
  · -- the right edge
    intro k x hk hx
    rw [Wd.maxPos_iff hlin] at hx
    subst hx
    rw [hτ k _ (by omega) (by omega)]
    by_contra hc
    refine hocc .edgeR ((occ_edgeR cs).mpr ⟨_, hidx k _ (by omega) (by omega), hc, ?_⟩)
    by_cases hl : k * WW + (WW - 1) + 1 = M
    · exact Or.inl hl
    · refine Or.inr ⟨by have := hidx k (WW - 1) (by omega) (by omega); omega, (hrs _ _).mpr ?_⟩
      rw [show k * WW + (WW - 1) + 1 = (k + 1) * WW by rw [Nat.succ_mul]; omega, Nat.mul_mod_left]
  · -- horizontal neighbors
    intro k x x' hk hx
    obtain ⟨c, hc, rfl, rfl⟩ := (Wd.succPos_iff hlin x x').mp hx
    rw [hτ k c (by omega) (by omega), hτ k (c + 1) (by omega) hc]
    by_contra hh
    have hi := hidx k (c + 1) (by omega) hc
    refine hocc .horiz ((occ_horiz cs).mpr ⟨k * WW + c, by omega, ?_, ?_⟩)
    · cases h : cs[k * WW + c + 1].r
      · rfl
      · have := (hrs _ _).mp h
        rw [show k * WW + c + 1 = k * WW + (c + 1) by omega, (divmod k (c + 1) WW hc).2] at this
        omega
    · have e : k * WW + (c + 1) = k * WW + c + 1 := by omega
      simp only [e] at hh
      exact hh
  · -- vertical neighbors
    intro k x hk hx
    obtain ⟨c, hc, rfl⟩ := (hposn x).mp hx
    rw [hτ k c (by omega) hc, hτ (k + 1) c (by omega) hc]
    by_contra hv
    have hi := hidx k c (by omega) hc
    have hi' := hidx (k + 1) c (by omega) hc
    have hrow : (k + 1) * WW + c = k * WW + c + WW := by rw [Nat.succ_mul]; omega
    refine hG (cells_gocc hlin cs (k * WW + c) ((k + 1) * WW + c) hi' (by omega) ?_ ?_ hv)
    · -- one row start between the two cells
      have hjrs : ∀ j (hj : j < M), k * WW + c < j → j < (k + 1) * WW + c →
          (cs[j].r = true ↔ j = (k + 1) * WW) := by
        intro j hj h1 h2
        rw [hrs j hj]
        constructor
        · intro hm
          have hsplit := split_idx j WW hW
          rw [hm] at hsplit
          have e1 : k < j / WW := by
            by_contra hc'
            have : j / WW * WW ≤ k * WW := Nat.mul_le_mul_right _ (by omega)
            omega
          have e2 : j / WW < k + 2 := by
            by_contra hc'
            have : (k + 2) * WW ≤ j / WW * WW := Nat.mul_le_mul_right _ (by omega)
            rw [show (k + 2) * WW = (k + 1) * WW + WW from Nat.succ_mul _ _] at this
            omega
          have hq : j / WW = k + 1 := by omega
          rw [hq] at hsplit
          omega
        · rintro rfl
          exact Nat.mul_mod_left _ _
      by_cases hc0 : c = 0
      · subst hc0
        refine Or.inl ⟨(hrs _ _).mpr (by simp), fun j hj h1 h2 => ?_⟩
        cases h : cs[j].r
        · rfl
        · have := (hjrs j hj h1 h2).mp h
          simp at h2
          omega
      · refine Or.inr ⟨?_, (k + 1) * WW, by omega, by omega, by omega, (hjrs _ _ (by omega) (by omega)).mpr
          rfl, fun j' hj' h1 h2 hne => ?_⟩
        · cases h : cs[(k + 1) * WW + c].r
          · rfl
          · have := (hrs _ _).mp h
            rw [(divmod (k + 1) c WW hc).2] at this
            omega
        · cases h : cs[j'].r
          · rfl
          · exact absurd ((hjrs j' hj' h1 h2).mp h) hne
    · intro o ho
      rw [hcol k c (by omega) hc, hcol (k + 1) c (by omega) hc]
  · -- the accepting row
    by_contra hacc
    simp only [not_exists, not_and] at hacc
    have hi := hidx (H - 1) 0 (by omega) (Wd.W_pos hlin)
    refine hocc .noacc ((occ_noacc cs).mpr ⟨(H - 1) * WW + 0, hi, (hrs _ _).mpr (by simp), ?_,
      fun j hj hij => ?_⟩)
    · have := hacc (Sum.inl (Wd.cols (A := A))[0]) ((hposn _).mpr ⟨0, Wd.W_pos hlin, rfl⟩)
      rw [hτ _ 0 (by omega) (Wd.W_pos hlin)] at this
      exact this
    · have hjl : j - (H - 1) * WW < WW := by
        have : M = (H - 1) * WW + WW := by
          rw [hH]; conv_lhs => rw [show H = (H - 1) + 1 by omega]
          rw [Nat.succ_mul]
        omega
      have hje : j = (H - 1) * WW + (j - (H - 1) * WW) := by omega
      constructor
      · cases h : cs[j].r
        · rfl
        · have := (hrs j hj).mp h
          rw [hje, (divmod _ _ WW hjl).2] at this
          omega
      · have := hacc (Sum.inl (Wd.cols (A := A))[j - (H - 1) * WW])
          ((hposn _).mpr ⟨_, hjl, rfl⟩)
        rw [hτ _ _ (by omega) hjl] at this
        simp only [← hje] at this
        exact this


open Classical in
/-- **Completeness**: a tiling draws a word without errors. -/
theorem word_of_tileable (htil : (wideTileData A).CorridorTileable) :
    ∃ u : List (Ltr A), (∀ ℓ ∈ u, ℓ.Valid) ∧ KAut.Acc u ∧ ¬HasFactor FAut.Acc u ∧
      ¬HasFactor GAll u := by
  have hW := W_pos' hlin
  obtain ⟨h, τ, htile, hfst, hel, her, hhor, hver, x₀, hx₀, hacc⟩ := htil
  have hposn := Wd.posn_iff_cols hlin
  -- an element of the instance
  obtain ⟨a₀⟩ : Nonempty A := by
    have := htile 0 _ (Nat.zero_le _) ((hposn _).mpr ⟨0, Wd.W_pos hlin, rfl⟩)
    rcases hτ : τ 0 (Sum.inl (Wd.cols (A := A))[0]) with s | a
    · rw [hτ] at this; exact this.elim
    · exact ⟨a⟩
  let getT : WPoint A → A := fun p => Sum.elim (fun _ => a₀) id p
  have hT : ∀ k c (hk : k ≤ h) (hc : c < WW),
      τ k (Sum.inl (Wd.cols (A := A))[c]) = Sum.inr (getT (τ k (Sum.inl (Wd.cols (A := A))[c]))) ∧
        WTTile (getT (τ k (Sum.inl (Wd.cols (A := A))[c]))) := by
    intro k c hk hc
    have := htile k _ hk ((hposn _).mpr ⟨c, hc, rfl⟩)
    rcases hτ : τ k (Sum.inl (Wd.cols (A := A))[c]) with s | a
    · rw [hτ] at this; exact this.elim
    · rw [hτ] at this; exact ⟨rfl, this⟩
  set M := (h + 1) * WW with hM
  let cs : List (Cell A) := List.ofFn fun i : Fin M =>
    ⟨getT (τ (i / WW) (Sum.inl ((Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW)))),
      decide (i.val % WW = 0), (Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW)⟩
  have hlen : cs.length = M := by simp [cs]
  have hcs : ∀ i (hi : i < cs.length), cs[i] =
      ⟨getT (τ (i / WW) (Sum.inl ((Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW)))),
        decide (i % WW = 0), (Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW)⟩ := by
    intro i hi
    simp [cs]
  have hdiv : ∀ i, i < M → i / WW ≤ h := by
    intro i hi
    by_contra hc
    have : (h + 1) * WW ≤ i / WW * WW := Nat.mul_le_mul_right _ (by omega)
    have := split_idx i WW hW
    omega
  have hidx : ∀ k c, k ≤ h → c < WW → k * WW + c < M := by
    intro k c hk hc
    have := Nat.mul_le_mul_right WW (show k + 1 ≤ h + 1 by omega)
    rw [Nat.add_one_mul] at this
    omega
  have hmodM : M % WW = 0 := by rw [hM, Nat.mul_mod_left]
  have hcsr : ∀ i (hi : i < cs.length), (cs[i].r = true ↔ i % WW = 0) := by
    intro i hi; rw [hcs]; simp
  have hcss : ∀ i (hi : i < cs.length), cs[i].s = (Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW) := by
    intro i hi; rw [hcs]
  have hcst : ∀ i (hi : i < cs.length),
      τ (i / WW) (Sum.inl ((Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW))) = Sum.inr cs[i].t := by
    intro i hi
    rw [hcs]
    exact (hT _ _ (hdiv i (by omega)) _).1
  have hcspos : ∀ i (hi : i < cs.length), Wd.IsPos cs[i].s := by
    intro i hi; rw [hcss]; exact Wd.cols_isPos hlin _ _
  -- the flags
  have hflags : Flags cs := by
    refine ⟨by rw [hlen]; exact Nat.mul_pos (by omega) hW, (hcsr 0 _).mpr (by simp),
      fun i hi => ?_, ?_⟩
    · rw [hcsr _ hi, hcss i (by omega), allOnes_cols hlin _ (Nat.mod_lt _ hW),
        succ_mod_eq_zero hlin i _ hW]
    · rw [hcss _ (by rw [hlen]; have := Nat.mul_pos (by omega : 0 < h + 1) hW; omega),
        allOnes_cols hlin _ (Nat.mod_lt _ hW)]
      have : cs.length - 1 = h * WW + (WW - 1) := by
        rw [hlen, hM, Nat.succ_mul]; omega
      rw [this, (divmod h (WW - 1) WW (by omega)).2]
  refine ⟨fmt cs, ?_, ?_, ?_, ?_⟩
  · -- the letters are valid
    intro ℓ hℓ
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hℓ
    rcases fmt_classify cs p hp with ⟨_, e⟩ | ⟨_, e⟩ | ⟨i, hi, _, e⟩ | ⟨i, o, hi, ho, _, e⟩ <;>
      rw [e]
    · trivial
    · trivial
    · refine ⟨?_, fun hr => ?_⟩
      · rw [hcs]
        exact (hT _ _ (hdiv i (by omega)) _).2
      · have h0 := (hcsr i hi).mp hr
        have := hel (i / WW) (Sum.inl (Wd.cols (A := A))[0]) (hdiv i (by omega))
          ((Wd.minPos_iff hlin _).mpr rfl)
        have e2 := hcst i hi
        simp only [getElem_idx_eq _ h0] at e2
        rw [e2] at this
        exact this
    · exact ds_dig hlin o ho
  · -- the bottom row
    refine (kacc_fmt cs hflags.1).mpr ⟨(hcsr 0 _).mpr (by simp), ?_, ?_, ?_⟩
    · have := (hfst (Sum.inl (Wd.cols (A := A))[0]) ((hposn _).mpr ⟨0, Wd.W_pos hlin, rfl⟩)).1
        ((Wd.minPos_iff hlin _).mpr rfl)
      have e2 := hcst 0 hflags.1
      simp only [Nat.zero_div, Nat.zero_mod] at e2
      rw [e2] at this
      exact this
    · intro d _ hd
      rw [hcss 0 hflags.1] at hd
      rw [getElem_idx_eq _ (Nat.zero_mod WW), Wd.cols_zero hlin] at hd
      exact hd
    · intro i hi hi1 hrs
      have hiW : i < WW := by
        by_contra hc
        have h1 := hrs WW (by omega) (by omega) (by omega)
        have h2 := (hcsr WW (by omega)).mpr (Nat.mod_self _)
        rw [h1] at h2
        cases h2
      have := (hfst (Sum.inl (Wd.cols (A := A))[i]) ((hposn _).mpr ⟨i, hiW, rfl⟩)).2 (by
        rw [Wd.minPos_iff hlin]
        intro he
        have := Wd.cols_inj hlin hiW (Wd.W_pos hlin) (Sum.inl_injective he)
        omega)
      have e2 := hcst i hi
      simp only [Nat.div_eq_of_lt hiW, getElem_idx_eq _ (Nat.mod_eq_of_lt hiW)] at e2
      rw [e2] at this
      rw [hcss i hi]
      simp only [getElem_idx_eq _ (Nat.mod_eq_of_lt hiW)]
      exact (kfirst_iff hlin _ (Wd.cols_isPos hlin i hiW) _).mpr this
  · -- no local error
    intro hF
    obtain ⟨m, hocc⟩ := (hasFactor_F_iff_occ _).mp hF
    cases m with
    | win => exact (occ_win _).mp hocc (chain_fmt hlin cs hflags)
    | edgeR =>
      obtain ⟨i, hi, hne, hnext⟩ := (occ_edgeR cs).mp hocc
      have hlast : i % WW = WW - 1 := by
        rw [← succ_mod_eq_zero hlin i _ hW]
        rcases hnext with h1 | ⟨h1, h2⟩
        · rw [h1, hlen, hmodM]
        · exact (hcsr _ h1).mp h2
      have := her (i / WW) (Sum.inl (Wd.cols (A := A))[WW - 1]) (hdiv i (by omega))
        ((Wd.maxPos_iff hlin _).mpr rfl)
      have e2 := hcst i hi
      simp only [getElem_idx_eq _ hlast] at e2
      rw [e2] at this
      exact hne this
    | horiz =>
      obtain ⟨i, hi, hr, hh⟩ := (occ_horiz cs).mp hocc
      have hne : (i + 1) % WW ≠ 0 := fun h0 => by
        have := (hcsr _ hi).mpr h0
        rw [hr] at this
        cases this
      have hc1 : i % WW + 1 < WW := by
        have := Nat.mod_lt i hW
        rcases Nat.lt_or_ge (i % WW + 1) WW with h1 | h1
        · exact h1
        · exact absurd ((succ_mod_eq_zero hlin i _ hW).mpr (by omega)) hne
      have hsplit := split_idx i WW hW
      have hq : (i + 1) / WW = i / WW ∧ (i + 1) % WW = i % WW + 1 := by
        have := divmod (i / WW) (i % WW + 1) WW hc1
        rw [show i / WW * WW + (i % WW + 1) = i + 1 by omega] at this
        exact this
      have := hhor (i / WW) (Sum.inl ((Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW)))
        (Sum.inl ((Wd.cols (A := A))[i % WW + 1])) (hdiv i (by omega))
        ((Wd.succPos_iff hlin _ _).mpr ⟨i % WW, hc1, rfl, rfl⟩)
      have e1 := hcst i (by omega)
      have e2 := hcst (i + 1) hi
      simp only [hq.1, getElem_idx_eq _ hq.2] at e2
      rw [e1, e2] at this
      exact hh this
    | incr =>
      obtain ⟨i, o, hi, ho, hne⟩ := (occ_incr hlin cs).mp hocc
      apply hne
      rw [hcss i (by omega), hcss (i + 1) hi]
      by_cases hz : (i + 1) % WW = 0
      · have hl := (succ_mod_eq_zero hlin i _ hW).mp hz
        simp only [getElem_idx_eq _ hz, getElem_idx_eq _ hl, Wd.cols_zero hlin, Wd.cols_last hlin]
        have hd := ds_dig hlin o ho
        have hcar : Wd.carry (fun x => WTDig x) (ds (A := A))[o] := fun e he _ => he
        simp [hd, hcar]
      · have hc1 : i % WW + 1 < WW := by
          have := Nat.mod_lt i hW
          rcases Nat.lt_or_ge (i % WW + 1) WW with h1 | h1
          · exact h1
          · exact absurd ((succ_mod_eq_zero hlin i _ hW).mpr (by omega)) hz
        have hsplit := split_idx i WW hW
        have hq : (i + 1) % WW = i % WW + 1 := by
          have := (divmod (i / WW) (i % WW + 1) WW hc1).2
          rw [show i / WW * WW + (i % WW + 1) = i + 1 by omega] at this
          exact this
        simp only [getElem_idx_eq _ hq]
        have hinc := Wd.incrBits_cols hlin (i % WW) hc1 _ (ds_dig hlin o ho)
        rw [Bool.eq_iff_iff, decide_eq_true_eq, xor_decide]
        exact hinc
    | noacc =>
      obtain ⟨i, hi, hr, hna, hrest⟩ := (occ_noacc cs).mp hocc
      have hi0 := (hcsr i hi).mp hr
      have hsplit := split_idx i WW hW
      have hk : i / WW = h := by
        by_contra hc
        have hlt : i / WW < h := lt_of_le_of_ne (hdiv i (by omega)) hc
        have hj := hidx (i / WW + 1) 0 (by omega) (Wd.W_pos hlin)
        have := (hrest ((i / WW + 1) * WW + 0) (by omega) (by rw [Nat.add_one_mul]; omega)).1
        have h2 := (hcsr _ (by omega)).mpr (by simp : ((i / WW + 1) * WW + 0) % WW = 0)
        rw [this] at h2
        cases h2
      obtain ⟨c₀, hc₀, rfl⟩ := (hposn x₀).mp hx₀
      have := hacc
      rw [hk] at hsplit
      have hj := hidx h c₀ le_rfl hc₀
      have e2 := hcst (h * WW + c₀) (by omega)
      simp only [(divmod h c₀ WW hc₀).1, getElem_idx_eq _ (divmod h c₀ WW hc₀).2] at e2
      rw [e2] at this
      by_cases hc0 : c₀ = 0
      · subst hc0
        have : i = h * WW + 0 := by omega
        simp only [this] at hna
        exact hna (by simpa using ‹WTAcc _›)
      · exact (hrest (h * WW + c₀) (by omega) (by omega)).2 this
  · -- no vertical error
    intro hG
    obtain ⟨i, i', hi', hii, hone, hbits, hv⟩ := gocc_cells hlin cs hG
    have hs := pos_ext hlin (hcspos i (by omega)) (hcspos i' hi') hbits
    rw [hcss i (by omega), hcss i' hi'] at hs
    have hmod := Wd.cols_inj hlin _ _ hs
    have hsp := split_idx i WW hW
    have hsp' := split_idx i' WW hW
    have hkk : i / WW < i' / WW := by
      by_contra hc
      have : i' / WW * WW ≤ i / WW * WW := Nat.mul_le_mul_right _ (by omega)
      omega
    -- the cells are one row apart
    have hk1 : i' / WW = i / WW + 1 := by
      by_contra hc
      have hk2 : i / WW + 2 ≤ i' / WW := by omega
      have hm2 : (i / WW + 2) * WW ≤ i' / WW * WW := Nat.mul_le_mul_right _ hk2
      have e2 : (i / WW + 2) * WW = (i / WW + 1) * WW + WW := Nat.succ_mul _ _
      have e1 : (i / WW + 1) * WW = i / WW * WW + WW := Nat.succ_mul _ _
      have hmi := Nat.mod_lt i hW
      have hmi' := Nat.mod_lt i' hW
      have hr1 := (hcsr ((i / WW + 1) * WW) (by omega)).mpr (Nat.mul_mod_left _ _)
      rcases hone with ⟨hr', hno⟩ | ⟨hr', j, hj, h1, h2, hrj, huniq⟩
      · have := hno ((i / WW + 1) * WW) (by omega) (by omega) (by omega)
        rw [this] at hr1
        cases hr1
      · have hr2 := (hcsr ((i / WW + 2) * WW) (by omega)).mpr (Nat.mul_mod_left _ _)
        have hc0 : i' % WW ≠ 0 := fun h0 => by
          have := (hcsr i' hi').mpr h0
          rw [hr'] at this
          cases this
        have a1 : (i / WW + 1) * WW = j := by
          by_contra hne
          have := huniq ((i / WW + 1) * WW) (by omega) (by omega) (by omega) hne
          rw [this] at hr1; cases hr1
        have a2 : (i / WW + 2) * WW = j := by
          by_contra hne
          have := huniq ((i / WW + 2) * WW) (by omega) (by omega) (by omega) hne
          rw [this] at hr2; cases hr2
        omega
    have := hver (i / WW) (Sum.inl ((Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW)))
      (by have := hdiv i' (by omega); omega) ((hposn _).mpr ⟨_, Nat.mod_lt _ hW, rfl⟩)
    have e1 := hcst i (by omega)
    have e2 := hcst i' hi'
    rw [getElem_idx_eq _ hmod.symm] at e2
    simp only [hk1] at e2
    rw [e1, e2] at this
    exact hv this

/-- **The encoding theorem.** -/
theorem enc_iff : (∃ u : List (Ltr A), (∀ ℓ ∈ u, ℓ.Valid) ∧ KAut.Acc u ∧
    ¬HasFactor FAut.Acc u ∧ ¬HasFactor GAll u) ↔ (wideTileData A).CorridorTileable :=
  ⟨fun ⟨u, h1, h2, h3, h4⟩ => tileable_of_word hlin u h1 h2 h3 h4, word_of_tileable hlin⟩

end Lin

end Enc
