import Proof.ELang2

/-!
# The language of the error automaton
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

open Gd Classical

section

variable {es : List A} (hl : IsLinOrd (WTLe (A := A))) (hes : IsEs es) (hN : 0 < es.length)
  (va : Fin 2 → A)

include hl hes hN

theorem acc_h (v : Fin 2 → A) (w : List Lt) : AccE va (.h, v) w ↔ HSem es w := by
  constructor
  · rintro ⟨t, hf, hr⟩
    rcases w with _ | ⟨y, w'⟩
    · rw [reach_nil] at hr; subst hr; simp [eFinal] at hf
    rw [reach_cons] at hr
    obtain ⟨s', hs', hr⟩ := hr
    rw [eStep_h] at hs'
    rcases hs' with ⟨hy, hs'⟩ | ⟨rfl, s, hs, h1, h2⟩
    · rw [st_eq s', hs', reach_sink (eSink va _)] at hr
      obtain ⟨rfl, -⟩ := hr
      exact Or.inl ⟨y, hy, rfl⟩
    · rw [tgt_min_eq hl hes hN h2, h1] at hr
      cases s <;> simp [hEntry] at hs
      · obtain ⟨β, rfl, hβ⟩ := sound_sink hl hes hN va (by simp) _ _ ⟨t, hf, hr⟩
        exact Or.inr (Or.inl ⟨β, (fin_rz hes va _ β).mp hβ, rfl⟩)
      · exact Or.inr (Or.inr ⟨w', (acc_lr hl hes hN va w' _).mp ⟨t, hf, hr⟩, rfl⟩)
  · rintro (⟨y, hy, rfl⟩ | ⟨β, hβ, rfl⟩ | ⟨w', hw', rfl⟩)
    · exact ⟨(.acc, v), rfl, reach_single.mpr ((eStep_h va v y _).mpr (Or.inl ⟨hy, rfl⟩))⟩
    · obtain ⟨t, ht, hr⟩ := comp_sink hl hes hN va .rz (es[0]'hN) _ β ((fin_rz hes va _ β).mpr hβ)
      refine ⟨t, ht, reach_step ?_ hr⟩
      rw [eStep_h]
      exact Or.inr ⟨rfl, .rz, rfl, rfl, es_min0 hl hes hN⟩
    · obtain ⟨t, ht, hr⟩ := (acc_lr hl hes hN va w' (es[0]'hN)).mpr hw'
      refine ⟨t, ht, reach_step ?_ hr⟩
      rw [eStep_h]
      exact Or.inr ⟨rfl, .lr, rfl, rfl, es_min0 hl hes hN⟩

theorem acc_c (x : A) {s : ESc} (hs : fEntry s = true) (hx : entryP s x) (w : List Lt)
    (h : AccE va (.scan s (eInit0 s), ![es[0]'hN, x]) w) : CSem es w := by
  cases s <;> simp [fEntry] at hs
  · rcases (acc_sl hl hes hN va x w).mp h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((acc_re hl hes hN va x w).mp h))))
  · obtain ⟨β, rfl, hβ⟩ := sound_sink hl hes hN va (by simp) x _ h
    have := (fin_el hes va x β).mp hβ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β, this.1, this.2, rfl⟩))))
  · obtain ⟨β, rfl, hβ⟩ := sound_sink hl hes hN va (by simp) x _ h
    have := (fin_er hes va x β).mp hβ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β, this.1, this.2, rfl⟩)))))
  · obtain ⟨β, β', hb, rfl⟩ := (acc_ix hl hes hN va x w).mp h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β, β', ⟨x, hx, hb⟩, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((acc_io hl hes hN va x w).mp h))))))))
  · obtain ⟨β, β', h0, he, rfl⟩ := (acc_hx hl hes hN va x w).mp h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨β, β', ⟨x, he.choose, h0, he.choose_spec⟩, rfl⟩)))))))

theorem c_acc (v : Fin 2 → A) (w : List Lt) (h : CSem es w) : AccE va (.f, v) (.cel :: w) := by
  have hmin := es_min0 hl hes hN
  have entry : ∀ (s : ESc) (x : A), fEntry s = true → entryP s x →
      AccE va (.scan s (eInit0 s), ![es[0]'hN, x]) w → AccE va (.f, v) (.cel :: w) := by
    rintro s x hs hx ⟨t, ht, hr⟩
    refine ⟨t, ht, reach_step ?_ hr⟩
    rw [eStep_f]
    exact Or.inr (Or.inr ⟨rfl, s, hs, rfl, hmin, hx⟩)
  rcases h with h | h | h | h | h | h | ⟨β, β', ⟨j, hj, hb⟩, rfl⟩ | h | ⟨β, β', ⟨t, e, ht, he⟩, rfl⟩
  · exact entry .sl (es[0]'hN) rfl trivial ((acc_sl hl hes hN va _ w).mpr (Or.inl h))
  · exact entry .sl (es[0]'hN) rfl trivial ((acc_sl hl hes hN va _ w).mpr (Or.inr (Or.inl h)))
  · exact entry .sl (es[0]'hN) rfl trivial ((acc_sl hl hes hN va _ w).mpr (Or.inr (Or.inr h)))
  · exact entry .re (es[0]'hN) rfl trivial ((acc_re hl hes hN va _ w).mpr h)
  · obtain ⟨β, hβ1, hβ2, rfl⟩ := h
    exact entry .el (es[0]'hN) rfl trivial
      (comp_sink hl hes hN va .el _ _ β ((fin_el hes va _ β).mpr ⟨hβ1, hβ2⟩))
  · obtain ⟨β, hβ1, hβ2, rfl⟩ := h
    exact entry .er (es[0]'hN) rfl trivial
      (comp_sink hl hes hN va .er _ _ β ((fin_er hes va _ β).mpr ⟨hβ1, hβ2⟩))
  · exact entry .ix j rfl hj ((acc_ix hl hes hN va j _).mpr ⟨β, β', hb, rfl⟩)
  · exact entry .io (es[0]'hN) rfl trivial ((acc_io hl hes hN va _ w).mpr h)
  · exact entry .hx t rfl trivial ((acc_hx hl hes hN va t _).mpr ⟨β, β', ht, ⟨e, he⟩, rfl⟩)

theorem acc_f (w : List Lt) : ∀ v, AccE va (.f, v) w ↔ FSem es w := by
  induction w with
  | nil =>
    intro v
    constructor
    · rintro ⟨t, hf, hr⟩; rw [reach_nil] at hr; subst hr; simp [eFinal] at hf
    · rintro ⟨y, z, hw, (⟨z', -, rfl⟩ | ⟨z', -, rfl⟩)⟩ <;> simp at hw
  | cons a w ih =>
    intro v
    constructor
    · rintro ⟨t, hf, hr⟩
      rw [reach_cons] at hr
      obtain ⟨s', hs', hr⟩ := hr
      rw [eStep_f] at hs'
      rcases hs' with hs' | ⟨rfl, hs'⟩ | ⟨rfl, s, hs, h1, h2, hx⟩
      · rw [st_eq s', hs'] at hr
        obtain ⟨y, z, rfl, hz⟩ := (ih _).mp ⟨t, hf, hr⟩
        exact ⟨a :: y, z, rfl, hz⟩
      · rw [st_eq s', hs'] at hr
        exact ⟨[], .sep :: w, rfl, Or.inl ⟨w, (acc_h hl hes hN va _ w).mp ⟨t, hf, hr⟩, rfl⟩⟩
      · rw [tgt_min_eq hl hes hN h2, h1] at hr
        exact ⟨[], .cel :: w, rfl, Or.inr ⟨w, acc_c hl hes hN va _ hs hx w ⟨t, hf, hr⟩, rfl⟩⟩
    · rintro ⟨y, z, hw, hz⟩
      rcases y with _ | ⟨b, y⟩
      · simp only [List.nil_append] at hw
        rcases hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
        · simp only [List.cons.injEq] at hw
          obtain ⟨h1, h2⟩ := hw
          subst h1
          rw [← h2] at hz'
          obtain ⟨t, ht, hr⟩ := (acc_h hl hes hN va v w).mpr hz'
          exact ⟨t, ht, reach_step ((eStep_f va v _ (.h, v)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr⟩
        · simp only [List.cons.injEq] at hw
          obtain ⟨h1, h2⟩ := hw
          subst h1
          rw [← h2] at hz'
          exact c_acc hl hes hN va v w hz'
      · simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨t, ht, hr⟩ := (ih v).mpr ⟨y, z, rfl, hz⟩
        exact ⟨t, ht, reach_step ((eStep_f va v _ (.f, v)).mpr (Or.inl rfl)) hr⟩

theorem acc_fr (w : List Lt) : ∀ v, AccE va (.fr, v) w ↔ FRSem es w := by
  have hmin := es_min0 hl hes hN
  induction w with
  | nil =>
    intro v
    constructor
    · rintro ⟨t, hf, hr⟩; rw [reach_nil] at hr; subst hr; simp [eFinal] at hf
    · rintro ⟨y, β, -, -, hw⟩; simp at hw
  | cons a w ih =>
    intro v
    constructor
    · rintro ⟨t, hf, hr⟩
      rw [reach_cons] at hr
      obtain ⟨s', hs', hr⟩ := hr
      rw [eStep_fr] at hs'
      rcases hs' with ⟨ha, hs'⟩ | ⟨rfl, s, hs, h1, h2, hx⟩
      · rw [st_eq s', hs'] at hr
        obtain ⟨y, β, hy, hβ, rfl⟩ := (ih _).mp ⟨t, hf, hr⟩
        refine ⟨a :: y, β, ?_, hβ, rfl⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hy b hb
      · rw [tgt_min_eq hl hes hN h2, h1] at hr
        refine ⟨[], ?_⟩
        cases s <;> simp [frEntry] at hs
        · obtain ⟨β, rfl, hβ⟩ := sound_sink hl hes hN va (by simp) _ _ ⟨t, hf, hr⟩
          exact ⟨β, by simp, Or.inl ((fin_f0 hes va _ β).mp hβ), rfl⟩
        · obtain ⟨β, rfl, hβ⟩ := sound_sink hl hes hN va (by simp) _ _ ⟨t, hf, hr⟩
          exact ⟨β, by simp, Or.inr (Or.inl ⟨_, hx, (fin_fa hes va _ β).mp hβ⟩), rfl⟩
        · obtain ⟨β, rfl, hβ⟩ := sound_sink hl hes hN va (by simp) _ _ ⟨t, hf, hr⟩
          exact ⟨β, by simp, Or.inr (Or.inr ((fin_fb hes va _ β).mp hβ)), rfl⟩
    · rintro ⟨y, β, hy, hβ, hw⟩
      rcases y with _ | ⟨b, y⟩
      · simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have entry : ∀ (s : ESc) (x : A), frEntry s = true → entryP s x →
            AccE va (.scan s (eInit0 s), ![es[0]'hN, x]) (blkw es β) →
            AccE va (.fr, v) (.cel :: blkw es β) := by
          rintro s x hs hx ⟨t, ht, hr⟩
          refine ⟨t, ht, reach_step ?_ hr⟩
          rw [eStep_fr]
          exact Or.inr ⟨rfl, s, hs, rfl, hmin, hx⟩
        rcases hβ with h | ⟨x, hx, h⟩ | h
        · exact entry .f0 (es[0]'hN) rfl trivial
            (comp_sink hl hes hN va .f0 _ _ β ((fin_f0 hes va _ β).mpr h))
        · exact entry .fa x rfl hx (comp_sink hl hes hN va .fa _ _ β ((fin_fa hes va _ β).mpr h))
        · exact entry .fb (es[0]'hN) rfl trivial
            (comp_sink hl hes hN va .fb _ _ β ((fin_fb hes va _ β).mpr h))
      · simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨h1, h2⟩ := hw
        subst h1
        obtain ⟨t, ht, hr⟩ := (ih v).mpr ⟨y, β, fun c hc => hy c (List.mem_cons_of_mem _ hc), hβ, h2⟩
        refine ⟨t, ht, reach_step ((eStep_fr va v _ (.fr, v)).mpr (Or.inl ⟨?_, rfl⟩)) hr⟩
        exact hy _ (List.mem_cons_self ..)

/-- **The language of the error automaton**, when the order is linear. -/
theorem mem_ENFA (w : List Lt) :
    w ∈ (ENFA va).accepts ↔ ∃ x, w = .start :: x ∧ ESem es x := by
  rw [mem_accepts_iff]
  constructor
  · rintro ⟨s, hs, t, hf, hr⟩
    rcases w with _ | ⟨y, x⟩
    · rw [reach_nil] at hr; subst hr
      simp only [ENFA, Set.mem_setOf_eq] at hs hf
      rw [hs] at hf; simp [eFinal] at hf
    rw [st_eq s] at hr
    simp only [ENFA, Set.mem_setOf_eq] at hs hf
    rw [hs, reach_cons] at hr
    obtain ⟨s', hs', hr⟩ := hr
    rw [eStep_a0] at hs'
    obtain ⟨rfl, h | h | h | ⟨-, h⟩⟩ := hs'
    · rw [st_eq s', h] at hr
      exact ⟨x, rfl, Or.inl ((acc_h hl hes hN va _ x).mp ⟨t, hf, hr⟩)⟩
    · rw [st_eq s', h] at hr
      exact ⟨x, rfl, Or.inr (Or.inl ((acc_f hl hes hN va x _).mp ⟨t, hf, hr⟩))⟩
    · rw [st_eq s', h] at hr
      exact ⟨x, rfl, Or.inr (Or.inr ((acc_fr hl hes hN va x _).mp ⟨t, hf, hr⟩))⟩
    · exact absurd hl (by assumption)
  · rintro ⟨x, rfl, hx⟩
    let v : Fin 2 → A := fun _ => es[0]'hN
    have start : ∀ q, (q = .h ∨ q = .f ∨ q = .fr) → AccE va (q, v) x →
        ∃ s ∈ (ENFA va).start, ∃ t ∈ (ENFA va).accept, Reach (ENFA va) s (.start :: x) t := by
      rintro q hq ⟨t, ht, hr⟩
      refine ⟨(.a0, v), rfl, t, ht, reach_step ?_ hr⟩
      rw [eStep_a0]
      exact ⟨rfl, by rcases hq with rfl | rfl | rfl <;> simp⟩
    rcases hx with hx | hx | hx
    · exact start .h (Or.inl rfl) ((acc_h hl hes hN va v x).mpr hx)
    · exact start .f (Or.inr (Or.inl rfl)) ((acc_f hl hes hN va x v).mpr hx)
    · exact start .fr (Or.inr (Or.inr rfl)) ((acc_fr hl hes hN va x v).mpr hx)

end

theorem ENFA_start (va : Fin 2 → A) {w : List Lt} (h : w ∈ (ENFA va).accepts) :
    ∃ x, w = .start :: x := by
  rw [mem_accepts_iff] at h
  obtain ⟨s, hs, t, hf, hr⟩ := h
  simp only [ENFA, Set.mem_setOf_eq] at hs hf
  rcases w with _ | ⟨y, x⟩
  · rw [reach_nil] at hr; subst hr; rw [hs] at hf; simp [eFinal] at hf
  · rw [st_eq s, hs, reach_cons] at hr
    obtain ⟨s', hs', -⟩ := hr
    rw [eStep_a0] at hs'
    rw [hs'.1]
    exact ⟨x, rfl⟩

theorem ENFA_bad (va v : Fin 2 → A) (h : ¬IsLinOrd (WTLe (A := A))) :
    [.start] ∈ (ENFA va).accepts := by
  rw [mem_accepts_iff]
  refine ⟨(.a0, v), rfl, (.acc, v), rfl, reach_single.mpr ?_⟩
  rw [eStep_a0]
  exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))⟩

end Proof
