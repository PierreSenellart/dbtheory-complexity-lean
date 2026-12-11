import Proof.ELang1

/-!
# The language of the error automaton: scanners with a continuation
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

open Gd Classical

section Out

variable (va : Fin 2 → A) (d : Dat) (v : Fin 2 → A) (ℓ : Lt) (t : St A EQ)

theorem out_lr_step : t ∈ (ENFA va).step (.out .lr d, v) ℓ ↔
    d 0 = false ∧ ((ℓ = .cel ∧ t.1 = .scan .lr (eInit0 .lr) ∧ ∀ z, WTLe (t.2 0) z) ∨
      (ℓ = .stop ∧ t.1 = .acc)) := by
  obtain ⟨q, vt⟩ := t
  rw [eStep_out]
  rcases q with _ | _ | _ | _ | _ | ⟨s', d'⟩ | ⟨s', d'⟩ <;>
    rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp [outNext, sem]
  all_goals first | (cases s' <;> simp [outNext, sem]) | skip
  all_goals first | (by_cases h : d 0 = false <;> simp [h, sem]) | skip
  all_goals first | (by_cases h' : d' = eInit0 .lr <;> simp [h', sem]) | skip
  all_goals tauto

theorem out_sl_step : t ∈ (ENFA va).step (.out .sl d, v) ℓ ↔ ℓ.isBl ∧ t.1 = .acc := by
  obtain ⟨q, vt⟩ := t
  rw [eStep_out]
  rcases q with _ | _ | _ | _ | _ | ⟨s', d'⟩ | ⟨s', d'⟩ <;>
    rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp [outNext, sem, Lt.isBl]

theorem out_re_step : t ∈ (ENFA va).step (.out .re d, v) ℓ ↔
    d 0 = false ∧ (ℓ = .sep ∨ ℓ = .stop) ∧ t.1 = .acc := by
  obtain ⟨q, vt⟩ := t
  rw [eStep_out]
  rcases q with _ | _ | _ | _ | _ | ⟨s', d'⟩ | ⟨s', d'⟩ <;>
    rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp [outNext, sem]

theorem out_ix_step : t ∈ (ENFA va).step (.out .ix d, v) ℓ ↔
    ℓ = .cel ∧ t.1 = .scan .iy (ixToIy d) ∧ (∀ z, WTLe (t.2 0) z) ∧ t.2 1 = v 1 := by
  obtain ⟨q, vt⟩ := t
  rw [eStep_out]
  rcases q with _ | _ | _ | _ | _ | ⟨s', d'⟩ | ⟨s', d'⟩ <;>
    rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp [outNext, sem]
  all_goals first | (cases s' <;> simp [outNext, sem]) | skip
  by_cases h : d' = ixToIy d
  · subst h; simp [sem]
  · simp [h, sem, Ne.symm h]

theorem out_io_step : t ∈ (ENFA va).step (.out .io d, v) ℓ ↔
    d 0 = true ∧ ℓ = .cel ∧ t.1 = .acc := by
  obtain ⟨q, vt⟩ := t
  rw [eStep_out]
  rcases q with _ | _ | _ | _ | _ | ⟨s', d'⟩ | ⟨s', d'⟩ <;>
    rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp [outNext, sem]

theorem out_hx_step : t ∈ (ENFA va).step (.out .hx d, v) ℓ ↔
    d 0 = true ∧ ℓ = .cel ∧ t.1 = .scan .hy (eInit0 .hy) ∧ (∀ z, WTLe (t.2 0) z) ∧
      t.2 1 = v 1 := by
  obtain ⟨q, vt⟩ := t
  rw [eStep_out]
  rcases q with _ | _ | _ | _ | _ | ⟨s', d'⟩ | ⟨s', d'⟩ <;>
    rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩ <;> simp [outNext, sem]
  all_goals first | (cases s' <;> simp [outNext, sem]) | skip
  by_cases h : d 0 = true <;> by_cases h' : d' = eInit0 .hy <;> simp [h, h', sem] <;> tauto

end Out

section

variable {es : List A} (hl : IsLinOrd (WTLe (A := A))) (hes : IsEs es) (hN : 0 < es.length)
  (va : Fin 2 → A)

include hl hes hN

theorem tgt_min_eq {t : St A EQ} (h : ∀ z, WTLe (t.2 0) z) :
    t = (t.1, ![es[0]'hN, t.2 1]) := by
  conv_lhs => rw [st_eq t]
  rw [min_eq hl hes hN h]

/-- The shape scanner. -/
theorem acc_sl (x : A) (w : List Lt) :
    AccE va (.scan .sl (eInit0 .sl), ![es[0]'hN, x]) w ↔
      (∃ k, k < es.length ∧ ∃ β y, ¬y.isBl ∧ w = blkw (es.take k) β ++ [y]) ∨
      (∃ β, ((∀ a, (β a).2 = false) ∨ ∃ a, (β a).2 = true ∧ ¬WTTile a) ∧ w = blkw es β) ∨
      (∃ β b m, w = blkw es β ++ [.bl b m]) := by
  have SC := eScanner hl va .sl x _ (es_maxL hl hes hN)
  constructor
  · rintro ⟨t, hf, hr⟩
    by_cases hacc : t.1 = .acc
    · rcases scan_inv_acc hl hes SC 0 hN _ w t hr hacc with ⟨β, w', hw, hw'⟩ |
        ⟨k, hk, β, y, hw, hy⟩
      · rcases w' with _ | ⟨y, w''⟩
        · rw [reach_nil] at hw'; subst hw'; simp at hacc
        · rw [reach_cons] at hw'
          obtain ⟨s', hs', hw''⟩ := hw'
          rw [out_sl_step] at hs'
          obtain ⟨hyb, hs'⟩ := hs'
          obtain ⟨b, m, rfl⟩ : ∃ b m, y = .bl b m := by cases y <;> simp_all [Lt.isBl]
          rw [st_eq s', hs', reach_sink (eSink va _)] at hw''
          obtain ⟨rfl, -⟩ := hw''
          exact Or.inr (Or.inr ⟨β, b, m, by simpa using hw⟩)
      · by_cases hyb : y.isBl
        · obtain ⟨b, m, rfl⟩ : ∃ b m, y = .bl b m := by cases y <;> simp_all [Lt.isBl]
          rw [eStep_scan_bl] at hy
          rcases hy with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [hacc] at h1 <;> simp at h1
        · exact Or.inl ⟨k, by omega, β, y, hyb, by simpa using hw⟩
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out hl hes hN va x _ hr hacc (by
        intro d' h; rw [h] at hf; simp [eFinal] at hf)
      rcases w' with _ | ⟨y, w''⟩
      · rw [reach_nil] at hw'; subst hw'
        simp only [eFinal] at hf
        exact Or.inr (Or.inl ⟨β, (fin_sl hes va x β).mp hf, by simp⟩)
      · rw [reach_cons] at hw'
        obtain ⟨s', hs', hw''⟩ := hw'
        rw [out_sl_step] at hs'
        rw [st_eq s', hs'.2, reach_sink (eSink va _)] at hw''
        obtain ⟨-, rfl⟩ := hw''
        exact absurd rfl hacc
  · rintro (⟨k, hk, β, y, hy, rfl⟩ | ⟨β, hβ, rfl⟩ | ⟨β, b, m, rfl⟩)
    · refine ⟨(.acc, ![es[0]'hN, x]), rfl, reach_trans (scan_fwd_part hl hes SC β _ k hk) ?_⟩
      exact reach_single.mpr ((eStep_scan_nbl va _ _ _ hy _).mpr ⟨rfl, rfl⟩)
    · exact comp_sink hl hes hN va _ x _ β ((fin_sl hes va x β).mpr hβ)
    · refine ⟨(.acc, ![es[0]'hN, x]), rfl, reach_out hl hes hN va .sl x _ β ?_⟩
      exact reach_single.mpr ((out_sl_step va _ _ _ _).mpr ⟨trivial, rfl⟩)

/-- The row-end scanner. -/
theorem acc_re (x : A) (w : List Lt) :
    AccE va (.scan .re (eInit0 .re), ![es[0]'hN, x]) w ↔
      ∃ β y, (y = .sep ∨ y = .stop) ∧ (∃ a, WTDig a ∧ (β a).1 = false) ∧ w = blkw es β ++ [y] := by
  constructor
  · rintro ⟨t, hf, hr⟩
    by_cases hacc : t.1 = .acc
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out_acc hl hes hN va (by decide) x _ hr hacc
      rcases w' with _ | ⟨y, w''⟩
      · rw [reach_nil] at hw'; subst hw'; simp at hacc
      · rw [reach_cons] at hw'
        obtain ⟨s', hs', hw''⟩ := hw'
        rw [out_re_step] at hs'
        obtain ⟨h0, hy, hs'⟩ := hs'
        rw [st_eq s', hs', reach_sink (eSink va _)] at hw''
        obtain ⟨rfl, -⟩ := hw''
        exact ⟨β, y, hy, (fin_re hes va x β).mp h0, rfl⟩
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out hl hes hN va x _ hr hacc (by
        intro d' h; rw [h] at hf; simp [eFinal] at hf)
      rcases w' with _ | ⟨y, w''⟩
      · rw [reach_nil] at hw'; subst hw'; simp [eFinal, eFinB] at hf
      · rw [reach_cons] at hw'
        obtain ⟨s', hs', hw''⟩ := hw'
        rw [out_re_step] at hs'
        rw [st_eq s', hs'.2.2, reach_sink (eSink va _)] at hw''
        obtain ⟨-, rfl⟩ := hw''
        exact absurd rfl hacc
  · rintro ⟨β, y, hy, hβ, rfl⟩
    refine ⟨(.acc, ![es[0]'hN, x]), rfl, reach_out hl hes hN va .re x _ β ?_⟩
    exact reach_single.mpr ((out_re_step va _ _ _ _).mpr ⟨(fin_re hes va x β).mpr hβ, hy, rfl⟩)

/-- The all-ones scanner. -/
theorem acc_io (x : A) (w : List Lt) :
    AccE va (.scan .io (eInit0 .io), ![es[0]'hN, x]) w ↔
      ∃ β, (∀ a, WTDig a → (β a).1 = true) ∧ w = blkw es β ++ [.cel] := by
  constructor
  · rintro ⟨t, hf, hr⟩
    by_cases hacc : t.1 = .acc
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out_acc hl hes hN va (by decide) x _ hr hacc
      rcases w' with _ | ⟨y, w''⟩
      · rw [reach_nil] at hw'; subst hw'; simp at hacc
      · rw [reach_cons] at hw'
        obtain ⟨s', hs', hw''⟩ := hw'
        rw [out_io_step] at hs'
        obtain ⟨h0, rfl, hs'⟩ := hs'
        rw [st_eq s', hs', reach_sink (eSink va _)] at hw''
        obtain ⟨rfl, -⟩ := hw''
        exact ⟨β, (fin_io hes va x β).mp h0, rfl⟩
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out hl hes hN va x _ hr hacc (by
        intro d' h; rw [h] at hf; simp [eFinal] at hf)
      rcases w' with _ | ⟨y, w''⟩
      · rw [reach_nil] at hw'; subst hw'; simp [eFinal, eFinB] at hf
      · rw [reach_cons] at hw'
        obtain ⟨s', hs', hw''⟩ := hw'
        rw [out_io_step] at hs'
        rw [st_eq s', hs'.2.2, reach_sink (eSink va _)] at hw''
        obtain ⟨-, rfl⟩ := hw''
        exact absurd rfl hacc
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨(.acc, ![es[0]'hN, x]), rfl, reach_out hl hes hN va .io x _ β ?_⟩
    exact reach_single.mpr ((out_io_step va _ _ _ _).mpr ⟨(fin_io hes va x β).mpr hβ, rfl, rfl⟩)

/-- The increment scanner, with the guessed digit `x`. -/
theorem acc_ix (x : A) (w : List Lt) :
    AccE va (.scan .ix (eInit0 .ix), ![es[0]'hN, x]) w ↔
      ∃ β β', (β' x).1 ≠ ((β x).1 ^^ Carry β x) ∧ w = blkw es β ++ .cel :: blkw es β' := by
  constructor
  · rintro ⟨t, hf, hr⟩
    have key : ∀ (w' : List Lt) (β : A → Bool × Bool), Reach (ENFA va)
        (.out .ix (foldU (eU .ix va x) es β (eInit0 .ix)), ![es[es.length - 1]'(by omega), x]) w' t →
        ∃ β', (β' x).1 ≠ ((β x).1 ^^ Carry β x) ∧ w' = .cel :: blkw es β' := by
      intro w' β hw'
      rcases w' with _ | ⟨y, w''⟩
      · rw [reach_nil] at hw'; subst hw'; simp [eFinal, eFinB] at hf
      · rw [reach_cons] at hw'
        obtain ⟨s', hs', hw''⟩ := hw'
        rw [out_ix_step] at hs'
        obtain ⟨rfl, h1, h2, h3⟩ := hs'
        rw [tgt_min_eq hl hes hN h2, h1, h3] at hw''
        obtain ⟨β', rfl, hβ'⟩ := sound_sink hl hes hN va (by simp) x _ ⟨t, hf, hw''⟩
        exact ⟨β', (fin_ix_iy hes va x β β').mp hβ', rfl⟩
    by_cases hacc : t.1 = .acc
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out_acc hl hes hN va (by decide) x _ hr hacc
      obtain ⟨β', h, rfl⟩ := key w' β hw'
      exact ⟨β, β', h, rfl⟩
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out hl hes hN va x _ hr hacc (by
        intro d' h; rw [h] at hf; simp [eFinal] at hf)
      obtain ⟨β', h, rfl⟩ := key w' β hw'
      exact ⟨β, β', h, rfl⟩
  · rintro ⟨β, β', h, rfl⟩
    obtain ⟨t, ht, hr⟩ := comp_sink hl hes hN va .iy x _ β' ((fin_ix_iy hes va x β β').mpr h)
    refine ⟨t, ht, reach_out hl hes hN va .ix x _ β (reach_step ?_ hr)⟩
    rw [out_ix_step]
    exact ⟨rfl, rfl, es_min0 hl hes hN, rfl⟩

/-- The horizontal scanner, with the guessed tile position `x`. -/
theorem acc_hx (x : A) (w : List Lt) :
    AccE va (.scan .hx (eInit0 .hx), ![es[0]'hN, x]) w ↔
      ∃ β β', (β x).2 = true ∧ (∃ e, (β' e).2 = true ∧ ¬WTHoriz x e) ∧
        w = blkw es β ++ .cel :: blkw es β' := by
  constructor
  · rintro ⟨t, hf, hr⟩
    have key : ∀ (w' : List Lt) (β : A → Bool × Bool), Reach (ENFA va)
        (.out .hx (foldU (eU .hx va x) es β (eInit0 .hx)), ![es[es.length - 1]'(by omega), x]) w' t →
        (β x).2 = true ∧ ∃ β', (∃ e, (β' e).2 = true ∧ ¬WTHoriz x e) ∧ w' = .cel :: blkw es β' := by
      intro w' β hw'
      rcases w' with _ | ⟨y, w''⟩
      · rw [reach_nil] at hw'; subst hw'; simp [eFinal, eFinB] at hf
      · rw [reach_cons] at hw'
        obtain ⟨s', hs', hw''⟩ := hw'
        rw [out_hx_step] at hs'
        obtain ⟨h0, rfl, h1, h2, h3⟩ := hs'
        rw [tgt_min_eq hl hes hN h2, h1, h3] at hw''
        obtain ⟨β', rfl, hβ'⟩ := sound_sink hl hes hN va (by simp) x _ ⟨t, hf, hw''⟩
        exact ⟨(fin_hx hes va x β).mp h0, β', (fin_hy hes va x β').mp hβ', rfl⟩
    by_cases hacc : t.1 = .acc
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out_acc hl hes hN va (by decide) x _ hr hacc
      obtain ⟨h0, β', h, rfl⟩ := key w' β hw'
      exact ⟨β, β', h0, h, rfl⟩
    · obtain ⟨β, w', rfl, hw'⟩ := scan_out hl hes hN va x _ hr hacc (by
        intro d' h; rw [h] at hf; simp [eFinal] at hf)
      obtain ⟨h0, β', h, rfl⟩ := key w' β hw'
      exact ⟨β, β', h0, h, rfl⟩
  · rintro ⟨β, β', h0, h, rfl⟩
    obtain ⟨t, ht, hr⟩ := comp_sink hl hes hN va .hy x _ β' ((fin_hy hes va x β').mpr h)
    refine ⟨t, ht, reach_out hl hes hN va .hx x _ β (reach_step ?_ hr)⟩
    rw [out_hx_step]
    exact ⟨(fin_hx hes va x β).mpr h0, rfl, rfl, es_min0 hl hes hN, rfl⟩

/-- The last-row scanner. -/
theorem acc_lr (w : List Lt) :
    ∀ x, AccE va (.scan .lr (eInit0 .lr), ![es[0]'hN, x]) w ↔ LastW es w := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  intro x
  subst h
  constructor
  · rintro ⟨t, hf, hr⟩
    have key : ∀ (w' : List Lt) (β : A → Bool × Bool), w = blkw es β ++ w' → Reach (ENFA va)
        (.out .lr (foldU (eU .lr va x) es β (eInit0 .lr)), ![es[es.length - 1]'(by omega), x]) w' t →
        LastW es w := by
      intro w' β hw hw'
      rcases w' with _ | ⟨y, w''⟩
      · rw [reach_nil] at hw'; subst hw'; simp [eFinal, eFinB] at hf
      · rw [reach_cons] at hw'
        obtain ⟨s', hs', hw''⟩ := hw'
        rw [out_lr_step] at hs'
        obtain ⟨h0, ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩⟩ := hs'
        · rw [tgt_min_eq hl hes hN h2, h1] at hw''
          have hlen : w''.length < w.length := by rw [hw]; simp; omega
          have := (ih w''.length hlen w'' rfl (s'.2 1)).mp ⟨t, hf, hw''⟩
          rw [hw]
          exact LastW.more β w'' ((fin_lr hes va x β).mp h0) this
        · rw [st_eq s', h1, reach_sink (eSink va _)] at hw''
          obtain ⟨rfl, -⟩ := hw''
          rw [hw]
          exact LastW.stop β ((fin_lr hes va x β).mp h0)
    by_cases hacc : t.1 = .acc
    · obtain ⟨β, w', hw, hw'⟩ := scan_out_acc hl hes hN va (by decide) x _ hr hacc
      exact key w' β hw hw'
    · obtain ⟨β, w', hw, hw'⟩ := scan_out hl hes hN va x _ hr hacc (by
        intro d' h; rw [h] at hf; simp [eFinal] at hf)
      exact key w' β hw hw'
  · intro hw
    cases hw with
    | stop β hβ =>
      refine ⟨(.acc, ![es[0]'hN, x]), rfl, reach_out hl hes hN va .lr x _ β ?_⟩
      exact reach_single.mpr ((out_lr_step va _ _ _ _).mpr ⟨(fin_lr hes va x β).mpr hβ,
        Or.inr ⟨rfl, rfl⟩⟩)
    | more β w' hβ hw' =>
      have hlen : w'.length < (blkw es β ++ .cel :: w').length := by simp; omega
      obtain ⟨t, ht, hr⟩ := (ih w'.length hlen w' rfl x).mpr hw'
      refine ⟨t, ht, reach_out hl hes hN va .lr x _ β (reach_step ?_ hr)⟩
      rw [out_lr_step]
      exact ⟨(fin_lr hes va x β).mpr hβ, Or.inl ⟨rfl, rfl, es_min0 hl hes hN⟩⟩

end

end Proof
