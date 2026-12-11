import Proof.Defs

/-! Soundness of the verifier: an accepted witness gives a set `Γ`. -/

namespace PT

open Problem

/-- Decoding a pattern label. -/
def decL : ℕ × ℕ → PLabel
  | (0, v) => .sym v
  | (1, v) => .nvar v
  | (_ + 2, v) => .tvar v

/-- The tree serialized by a token list (a leaf if there is none). -/
noncomputable def decT {α : Type} [Inhabited α] (L : List (α × ℕ)) : OTree α :=
  open Classical in if h : ∃ t, gtoks t = L then h.choose else .node default []

theorem gtoks_decT {α : Type} [Inhabited α] {L : List (α × ℕ)} (h : wf L = true) :
    gtoks (decT L) = L := by
  have h' := (wf_iff L).1 h
  simp only [decT, h', dite_true]
  exact h'.choose_spec

noncomputable def decPat (P : List PTok) : Pattern := omap decL (decT P)

noncomputable def decRho (ρ : Rho) : Transformation := ⟨decPat ρ.1, decPat ρ.2⟩

noncomputable def vβ (b : Val) : Valuation := ⟨lookN b.1, fun X => decT (lookT b.2 X)⟩

theorem gtoks_decPat {P : List PTok} (h : wf P = true) :
    gtoks (decPat P) = P.map (fun p => (decL p.1, p.2)) := by
  rw [decPat, gtoks_omap, gtoks_decT h]

theorem isTvar_decL (q : ℕ × ℕ) : isTvar (decL q) = true ↔ q.1 ≠ 0 ∧ q.1 ≠ 1 := by
  obtain ⟨k, v⟩ := q
  rcases k with _ | _ | k <;> simp [decL, isTvar]

theorem isVar_decL (q : ℕ × ℕ) : (decL q).IsVar → q.1 ≠ 0 := by
  obtain ⟨k, v⟩ := q
  rcases k with _ | _ | k <;> simp [decL, PLabel.IsVar]

theorem isTreePattern_decPat {P : List PTok} (h : wf P = true) (ht : tvLeaf P = true) :
    IsTreePattern (decPat P) := by
  rw [isTreePattern_iff, gtoks_decPat h]
  intro p hp hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  simp only [tvLeaf, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  rw [isTvar_decL] at hv
  rcases ht q hq with (h0 | h1) | h2
  · exact absurd h0 hv.1
  · exact absurd h1 hv.2
  · exact h2

theorem labels_decPat {P : List PTok} (h : wf P = true) :
    (decPat P).labels = P.map (fun p => decL p.1) := by
  rw [labels_eq, gtoks_decPat h]; simp

theorem rhoOK_valid {ρ : Rho} (h : rhoOK ρ = true) : (decRho ρ).IsValid := by
  simp only [rhoOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    at h
  obtain ⟨⟨⟨⟨hb, hh⟩, htb⟩, hth⟩, hv⟩ := h
  refine ⟨isTreePattern_decPat hb htb, isTreePattern_decPat hh hth, fun l hl hvar => ?_⟩
  simp only [decRho, labels_decPat hh, labels_decPat hb, List.mem_map] at hl ⊢
  obtain ⟨q, hq, rfl⟩ := hl
  rcases hv q hq with h0 | hm
  · exact absurd h0 (isVar_decL _ hvar)
  · obtain ⟨q', hq', he⟩ := List.mem_map.1 hm
    exact ⟨q', hq', by rw [he]⟩

theorem wf_lookT {βT : List (ℕ × List Tok)} (h : ∀ q ∈ βT, wf q.2 = true) (X : ℕ) :
    wf (lookT βT X) = true := by
  unfold lookT
  cases hf : βT.find? (fun q => decide (q.1 = X)) with
  | none => rfl
  | some q => exact h q (List.mem_of_find?_eq_some hf)

theorem instTok_eq (b : Val) (hT : ∀ q ∈ b.2, wf q.2 = true) (p : PTok) :
    instTok b p = instTokP (vβ b) (decL p.1, p.2) := by
  obtain ⟨⟨k, v⟩, a⟩ := p
  rcases k with _ | _ | k
  · simp [instTok, instTokP, decL]
  · simp [instTok, instTokP, decL, vβ]
  · simp only [instTok, instTokP, decL, vβ]
    rw [gtoks_decT (wf_lookT hT v)]
    simp

theorem instT_eq (b : Val) (hT : ∀ q ∈ b.2, wf q.2 = true) {P : List PTok} (h : wf P = true)
    (ht : tvLeaf P = true) : instT b P = gtoks ((decPat P).inst (vβ b)) := by
  rw [inst_toks _ (isTreePattern_decPat h ht), gtoks_decPat h, instT, List.flatMap_map]
  exact List.flatMap_congr (fun p _ => instTok_eq b hT p)

theorem explains_one {Γ : List Transformation} {t t' : OTree ℕ} {ρ : Transformation}
    (hρ : ρ ∈ Γ) (h : Transforms ρ t t') : Explains Γ s t t' :=
  ⟨1, le_refl _, t', ⟨ρ, hρ, h⟩, rfl⟩

/-- **Soundness.** An accepted witness proves membership. -/
theorem sound (i : Instance) (w : W) (h : check (tokI i, w) = true) : IsYes i := by
  obtain ⟨G, C⟩ := w
  simp only [check, tokI, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true, List.mem_map] at h
  obtain ⟨⟨hlen, hG⟩, hP⟩ := h
  refine ⟨G.map decRho, by simpa using of_decide_eq_true hlen, ?_, fun p hp => ?_⟩
  · intro ρ hρ
    obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.1 hρ
    exact rhoOK_valid (hG ρ' hρ')
  rcases hP _ ⟨p, hp, rfl⟩ with heq | ⟨c, hc, hok⟩
  · have : p.1 = p.2 := gtoks_injective (by simpa [toks_eq_gtoks] using heq)
    exact ⟨0, Nat.zero_le _, this⟩
  · obtain ⟨ρ, ⟨A, B⟩, b⟩ := c
    simp only [certOK, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨g', hg', hgρ⟩, hT⟩, h1⟩, h2⟩ := hok
    have hg : ρ ∈ G := hgρ ▸ hg'
    have hok := hG ρ hg
    have hok' := hok
    simp only [rhoOK, Bool.and_eq_true] at hok'
    obtain ⟨⟨⟨⟨hb, hh⟩, htb⟩, hth⟩, -⟩ := hok'
    rw [toks_eq_gtoks, instT_eq b hT hb htb] at h1
    rw [toks_eq_gtoks, instT_eq b hT hh hth] at h2
    obtain ⟨v, hv, hr⟩ := seg p.1 _ A B h1
    have hp2 : p.2 = p.1.replaceAt v ((decPat ρ.2).inst (vβ b)) :=
      gtoks_injective (by rw [h2, hr])
    refine explains_one (List.mem_map_of_mem hg) ⟨v, vβ b, vβ b, hv, ?_, hp2,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    rw [IsMatch, hp2]
    exact subtree?_replaceAt v p.1 _ _ hv

end PT
