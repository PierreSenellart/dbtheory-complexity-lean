import Proof.Sem6

/-!
# Soundness of the walk

Invariant: every active frame is well formed, its parent is active, and if its pending atoms are
derivable then so is its goal (the atom of its parent, or `Ans()` for the root).
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- The relation atom `b` is derivable under the substitution of the frame of `p`. -/
def DA (l : List Token) (Th : ℕ → ℕ → ℕ → Prop) (p b : ℕ) : Prop :=
  Derives (viewInst l).program (wordL l) (nameAt l b)
    ((args l b).map fun y => theta l Th p (nameAt l y))

/-- The goal of the active frame `x`. -/
def Goal (l : List Token) (σ : St) (x : ℕ) : Prop :=
  (∀ b, b < l.length → σ.Par x b → ∀ p, p < l.length → InRule l p b → DA l σ.Th p b) ∧
    ((∀ b, b < l.length → ¬ σ.Par x b) →
      Derives (viewInst l).program (wordL l) (nameAt l (digEnd l 0)) [])

def FrInv (l : List Token) (σ : St) (x : ℕ) : Prop :=
  kd l .rule x ∧ FrameOK l σ.D σ.E σ.Th x ∧
    (∀ b, b < l.length → σ.Par x b →
      ∃ p, p < l.length ∧ σ.Act p ∧ p ≠ x ∧ InRule l p b ∧ kd l .relAtom b) ∧
    ((∀ b, b < l.length → InRule l x b → kd l .relAtom b → σ.Pend b → DA l σ.Th x b) →
      Goal l σ x)

def Inv (l : List Token) (σ : St) : Prop :=
  Bounded l σ ∧ DOK l σ.D ∧ EOK l σ.E ∧ ∀ x, x < l.length → σ.Act x → FrInv l σ x

theorem da_congr {Th Th' : ℕ → ℕ → ℕ → Prop} {p b : ℕ} (h : AgreeOn l Th Th' p) :
    DA l Th' p b ↔ DA l Th p b := by
  unfold DA; rw [theta_congr h]

theorem keep_agree {σ σ' : St} {x : ℕ} (hb : Bounded l σ) (hb' : Bounded l σ')
    (hk : Keep l σ σ' x) : AgreeOn l σ.Th σ'.Th x :=
  agreeOn_of_keep (fun a b c h => (hb.2.2.2.2.2.2 a b c h).2)
    (fun a b c h => (hb'.2.2.2.2.2.2 a b c h).2) hk.1

theorem keepPop_agree {σ σ' : St} {p a : ℕ} (hb : Bounded l σ) (hb' : Bounded l σ')
    (hk : KeepPop l σ σ' p a) : AgreeOn l σ.Th σ'.Th p :=
  agreeOn_of_keep (fun a b c h => (hb.2.2.2.2.2.2 a b c h).2)
    (fun a b c h => (hb'.2.2.2.2.2.2 a b c h).2) hk.1

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem ans_unique {pa : ℕ} (h : kd l .ans pa) : pa = digEnd l 0 := by
  have hpl := h.1
  rcases Nat.eq_zero_or_pos pa with h0 | h0
  · subst h0; have := h.2; rw [g_first hg hn] at this; exact absurd this (by decide)
  · obtain ⟨j, hj1, hj2, hj3⟩ := prev_marker hg h.1 h0
    have hmn := prev_marker_next hg h.1 hj1 hj2 hj3 (by rw [h.2]; rfl)
    rw [h.2] at hmn
    have hju : kk l j = .univ := by revert hmn; cases kk l j <;> decide
    have hj0 := g_univ hg (by omega) hju
    subst hj0
    have hd : digEnd l 0 ≤ pa := by
      by_contra hlt
      push Not at hlt
      have := not_marker_of_lt_digEnd (l := l) (m := 0) h0 hlt
      rw [h.2] at this; exact absurd this (by decide)
    rcases Nat.eq_or_lt_of_le hd with h' | h'
    · exact h'.symm
    · have := hj3 _ (by have := (m_lt_digEnd_le (l := l) 0 hn).1; omega) h'
      rw [marker_digEnd (by omega)] at this; exact absurd this (by decide)

theorem heads_nil {r : ℕ} (hr : kk l r = .rule) (h : ∀ h, h < l.length → kd l .head h → ¬ InRule l r h) :
    heads l r = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨hk, hrx⟩ := (mem_heads hr).mp hx
  exact h x hk.1 hk hrx

theorem frame_goal {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop} {Th : ℕ → ℕ → ℕ → Prop}
    {Pend : ℕ → Prop} {x : ℕ} (hD : DOK l D) (hE : EOK l E) (hr : kd l .rule x)
    (hF : FrameOK l D E Th x)
    (hpend : ∀ a, a < l.length → InRule l x a → kd l .relAtom a → Pend a)
    (hyp : ∀ b, b < l.length → InRule l x b → kd l .relAtom b → Pend b → DA l Th x b) :
    Derives (viewInst l).program (wordL l) (nameAt l x)
      ((heads l x).map fun h => theta l Th x (nameAt l h)) := by
  apply frame_derives hg hn hD hE hF hr
  intro a ha hrel
  obtain ⟨⟨hal, -⟩, hxa⟩ := (mem_atoms hr.2).mp ha
  exact hyp a hal hxa ⟨hal, hrel⟩ (hpend a hal hxa ⟨hal, hrel⟩)

theorem inv_src {σ : St} (hb : Bounded l σ) (hs : Src l σ) : Inv l σ := by
  obtain ⟨hD, hE, -, -, -, r0, hr0l, hr0, hAct, ⟨⟨pa, hpal, hpa, hne⟩, hnoh⟩, hF, hP, hPar⟩ := hs
  refine ⟨hb, hD, hE, fun x hx hAx => ?_⟩
  have hx0 : x = r0 := (hAct x hx).mp hAx
  subst hx0
  refine ⟨hr0, hF, fun b hb' hPb => absurd hPb (hPar b hb'), fun hyp => ⟨fun b hb' hPb =>
    absurd hPb (hPar b hb'), fun _ => ?_⟩⟩
  have := frame_goal hg hn hD hE hr0 hF hP hyp
  rw [heads_nil hg hn hr0.2 hnoh, List.map_nil] at this
  rw [(nameEq_iff hD (by rw [hr0.2]; rfl) (by rw [hpa.2]; rfl)).mp hne,
    ans_unique hg hn hpa] at this
  exact this

theorem inv_tgt {σ : St} (hi : Inv l σ) (ht : Tgt l σ) :
    Derives (viewInst l).program (wordL l) (nameAt l (digEnd l 0)) [] := by
  obtain ⟨r, hrl, hAr, hnoPar, hnoPend⟩ := ht
  obtain ⟨-, -, -, hgoal⟩ := hi.2.2.2 r hrl hAr
  exact (hgoal fun b hb h1 h2 h3 => absurd h3 (hnoPend b hb h1 h2)).2 hnoPar

theorem frInv_keep {σ σ' : St} {x : ℕ} (hb : Bounded l σ) (hb' : Bounded l σ')
    (eD : σ'.D = σ.D) (eE : σ'.E = σ.E) (hx : FrInv l σ x) (hk : Keep l σ σ' x)
    (hpar : ∀ p, p < l.length → σ.Act p → p ≠ x → (∃ b, b < l.length ∧ σ.Par x b ∧ InRule l p b) →
      σ'.Act p ∧ AgreeOn l σ.Th σ'.Th p) : FrInv l σ' x := by
  obtain ⟨hr, hF, hP, hG⟩ := hx
  have hag := keep_agree hb hb' hk
  refine ⟨hr, by rw [eD, eE]; exact frameOK_congr hag hF, fun b hbl hPb => ?_, fun hyp => ?_⟩
  · obtain ⟨p, hpl, hAp, hpx, hpb, hrel⟩ := hP b hbl ((hk.2.2 b hbl).mp hPb)
    exact ⟨p, hpl, (hpar p hpl hAp hpx ⟨b, hbl, (hk.2.2 b hbl).mp hPb, hpb⟩).1, hpx, hpb, hrel⟩
  · have hyp0 : ∀ b, b < l.length → InRule l x b → kd l .relAtom b → σ.Pend b → DA l σ.Th x b :=
      fun b hbl h1 h2 h3 => (da_congr hag).mp (hyp b hbl h1 h2 ((hk.2.1 b hbl h1).mpr h3))
    obtain ⟨g1, g2⟩ := hG hyp0
    refine ⟨fun b hbl hPb p hpl hpb => ?_, fun hno => g2 fun b hbl hPb =>
      hno b hbl ((hk.2.2 b hbl).mpr hPb)⟩
    have hPb0 := (hk.2.2 b hbl).mp hPb
    obtain ⟨p0, hp0l, hAp0, hp0x, hp0b, -⟩ := hP b hbl hPb0
    have := inRule_unique hpb hp0b
    subst this
    exact (da_congr (hpar p hpl hAp0 hp0x ⟨b, hbl, hPb0, hpb⟩).2).mpr (g1 b hbl hPb0 p hpl hpb)

/-- A frame `x` active in `σ` with `Par x b` has its parent `p` (the rule of `b`) not top. -/
theorem not_top_parent {σ : St} {g x b : ℕ} (hT : Top l σ g) (hx : x < l.length) (hAx : σ.Act x)
    (hbl : b < l.length) (hPb : σ.Par x b) : ¬ InRule l g b :=
  hT.2 x hx b hbl hAx hPb

theorem inv_step {σ σ' : St} (hi : Inv l σ) (hb' : Bounded l σ') (hs : Step l σ σ') :
    Inv l σ' := by
  obtain ⟨hb, hD, hE, hfr⟩ := hi
  obtain ⟨hc, hstep⟩ := hs
  obtain ⟨eD, eE, -⟩ := const_eq hb hb' hc
  refine ⟨hb', eD ▸ hD, eE ▸ hE, ?_⟩
  rcases hstep with ⟨g, hgl, a, hal, r', hr'l, hT, hga, hrelA, hPa, hr', hnAr', hL, hF', hNP, hPar',
      hAct', hKeep⟩ | ⟨g, hgl, a, hal, r', hr'l, hT, hga, hrelA, hPa, honly, hr', hfresh, hL, hF',
      hNP, hPar', hAct', hKeep⟩ | ⟨g, hgl, a, hal, p, hpl, hT, hnoP, hPga, hAp, hpg, hpa, hAct',
      hKeep, hKP⟩
  · -- push
    replace hrelA : kd l .relAtom a := ⟨hal, hrelA⟩
    replace hr' : kd l .rule r' := ⟨hr'l, hr'⟩
    have hAg := hT.1
    have hagG := keep_agree hb hb' (hKeep g hgl hAg)
    intro x hx hAx'
    rcases (hAct' x hx).mp hAx' with hAx | rfl
    · refine frInv_keep hg hn hb hb' eD eE (hfr x hx hAx) (hKeep x hx hAx) fun q hql hAq _ _ => ?_
      exact ⟨(hAct' q hql).mpr (Or.inl hAq), keep_agree hb hb' (hKeep q hql hAq)⟩
    · have hFg := (hfr g hgl hAg).2.1
      refine ⟨hr', by rw [eD, eE]; exact hF', fun b hbl hPb => ?_, fun hyp => ?_⟩
      · have hba := (hPar' b hbl).mp hPb
        subst hba
        exact ⟨g, hgl, (hAct' g hgl).mpr (Or.inl hAg), fun h => hnAr' (h ▸ hAg), hga, hrelA⟩
      · have hder := frame_goal hg hn hD hE hr' hF' hNP fun b hbl h1 h2 h3 => hyp b hbl h1 h2 h3
        obtain ⟨hname, htup⟩ := link_tuple hg hn hD hE hr' hrelA hga hF' hFg hL
        rw [hname, htup] at hder
        refine ⟨fun b hbl hPb q hql hqb => ?_, fun hno => absurd ((hPar' a hal).mpr rfl) (hno a hal)⟩
        have hba := (hPar' b hbl).mp hPb
        subst hba
        have := inRule_unique hqb hga
        subst this
        exact (da_congr hagG).mpr hder
  · -- replace
    replace hrelA : kd l .relAtom a := ⟨hal, hrelA⟩
    replace hr' : kd l .rule r' := ⟨hr'l, hr'⟩
    have hAg := hT.1
    have hFg := (hfr g hgl hAg).2.1
    intro x hx hAx'
    rcases (hAct' x hx).mp hAx' with ⟨hAx, hxg⟩ | rfl
    · have hxr' : x ≠ r' := by
        rintro rfl
        rcases hfresh with h | h
        · exact h hAx
        · exact hxg h
      refine frInv_keep hg hn hb hb' eD eE (hfr x hx hAx) (hKeep x hx hAx hxg)
        fun q hql hAq hqx ⟨b, hbl, hPb, hqb⟩ => ?_
      have hqg : q ≠ g := by
        rintro rfl; exact not_top_parent hg hn hT hx hAx hbl hPb hqb
      exact ⟨(hAct' q hql).mpr (Or.inl ⟨hAq, hqg⟩), keep_agree hb hb' (hKeep q hql hAq hqg)⟩
    · obtain ⟨-, -, hPg, hGg⟩ := hfr g hgl hAg
      refine ⟨hr', by rw [eD, eE]; exact hF', fun b hbl hPb => ?_, fun hyp => ?_⟩
      · obtain ⟨q, hql, hAq, hqg, hqb, hrel⟩ := hPg b hbl ((hPar' b hbl).mp hPb)
        refine ⟨q, hql, (hAct' q hql).mpr (Or.inl ⟨hAq, hqg⟩), ?_, hqb, hrel⟩
        rintro rfl
        rcases hfresh with h | h
        · exact h hAq
        · exact hqg h
      · have hder := frame_goal hg hn hD hE hr' hF' hNP fun b hbl h1 h2 h3 => hyp b hbl h1 h2 h3
        obtain ⟨hname, htup⟩ := link_tuple hg hn hD hE hr' hrelA hga hF' hFg hL
        rw [hname, htup] at hder
        obtain ⟨g1, g2⟩ := hGg fun b hbl h1 h2 h3 => by
          have := honly b hbl h1 h2 h3; subst this; exact hder
        refine ⟨fun b hbl hPb q hql hqb => ?_, fun hno => g2 fun b hbl hPb =>
          hno b hbl ((hPar' b hbl).mpr hPb)⟩
        have hPb0 := (hPar' b hbl).mp hPb
        obtain ⟨q0, hq0l, hAq0, hq0g, hq0b, -⟩ := hPg b hbl hPb0
        have := inRule_unique hqb hq0b
        subst this
        exact (da_congr (keep_agree hb hb' (hKeep q hql hAq0 hq0g))).mpr (g1 b hbl hPb0 q hql hqb)
  · -- pop
    have hAg := hT.1
    obtain ⟨-, -, -, hGg⟩ := hfr g hgl hAg
    obtain ⟨g1, -⟩ := hGg fun b hbl h1 h2 h3 => absurd h3 (hnoP b hbl h1 h2)
    have hDA : DA l σ.Th p a := g1 a hal hPga p hpl hpa
    have hagP := keepPop_agree hb hb' hKP
    have hparent : ∀ x, x < l.length → σ.Act x → ∀ q, q < l.length → σ.Act q →
        (∃ b, b < l.length ∧ σ.Par x b ∧ InRule l q b) →
        σ'.Act q ∧ AgreeOn l σ.Th σ'.Th q := by
      intro x hx hAx q hql hAq ⟨b, hbl, hPb, hqb⟩
      have hqg : q ≠ g := by
        rintro rfl; exact not_top_parent hg hn hT hx hAx hbl hPb hqb
      refine ⟨(hAct' q hql).mpr ⟨hAq, hqg⟩, ?_⟩
      by_cases hqp : q = p
      · subst hqp; exact hagP
      · exact keep_agree hb hb' (hKeep q hql hAq hqg hqp)
    intro x hx hAx'
    obtain ⟨hAx, hxg⟩ := (hAct' x hx).mp hAx'
    by_cases hxp : x = p
    · subst hxp
      obtain ⟨hr, hF, hP, hG⟩ := hfr x hx hAx
      refine ⟨hr, by rw [eD, eE]; exact frameOK_congr hagP hF, fun b hbl hPb => ?_, fun hyp => ?_⟩
      · obtain ⟨q, hql, hAq, hqx, hqb, hrel⟩ := hP b hbl ((hKP.2.2 b hbl).mp hPb)
        exact ⟨q, hql, (hparent x hx hAx q hql hAq ⟨b, hbl, (hKP.2.2 b hbl).mp hPb, hqb⟩).1, hqx,
          hqb, hrel⟩
      · have hyp0 : ∀ b, b < l.length → InRule l x b → kd l .relAtom b → σ.Pend b →
            DA l σ.Th x b := by
          intro b hbl h1 h2 h3
          by_cases hba : b = a
          · subst hba; exact hDA
          · exact (da_congr hagP).mp (hyp b hbl h1 h2 ((hKP.2.1 b hbl h1).mpr ⟨h3, hba⟩))
        obtain ⟨g1', g2'⟩ := hG hyp0
        refine ⟨fun b hbl hPb q hql hqb => ?_, fun hno => g2' fun b hbl hPb =>
          hno b hbl ((hKP.2.2 b hbl).mpr hPb)⟩
        have hPb0 := (hKP.2.2 b hbl).mp hPb
        obtain ⟨q0, hq0l, hAq0, -, hq0b, -⟩ := hP b hbl hPb0
        have := inRule_unique hqb hq0b
        subst this
        exact (da_congr (hparent x hx hAx q hql hAq0 ⟨b, hbl, hPb0, hqb⟩).2).mpr
          (g1' b hbl hPb0 q hql hqb)
    · exact frInv_keep hg hn hb hb' eD eE (hfr x hx hAx) (hKeep x hx hAx hxg hxp)
        fun q hql hAq _ hex => hparent x hx hAx q hql hAq hex

end WithGrammar

end FCD
