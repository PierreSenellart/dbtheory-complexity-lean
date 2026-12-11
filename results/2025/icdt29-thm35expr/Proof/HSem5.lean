import Proof.HSem4

/-!
# Hardness: the derivations of the constructed program are the true quantified formulas
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

section Main

variable (hq : QsatWf A)
include hq

omit hq in
theorem isRule_of {r : Out A} {t : Tag} {c : Fin 3 → A} (h : r.1 = (t, c)) (hs : sortT t = 5) :
    IsRule r := by rw [out_isRule, h]; exact hs

omit hq in
theorem not_rel_of {a : Out A} {t : Tag} {c : Fin 3 → A} (h : a.1 = (t, c)) (hs : sortT t ≠ 7) :
    ¬ IsRelAtom a := by rw [out_isRelAtom, h]; exact hs

omit hq in
theorem not_eq_of {a : Out A} {t : Tag} {c : Fin 3 → A} (h : a.1 = (t, c)) (hs : sortT t ≠ 6) :
    ¬ IsEqAtom a := by rw [out_isEqAtom, h]; exact hs

theorem K_bwd {c : A} (hc : IsCl c) {τ : A → Prop} {x : A} (hx : IsQVar x)
    (hl : (PosIn c x ∧ τ x) ∨ (NegIn c x ∧ ¬ τ x)) : DerivedA [0] (kv c) (tup τ) := by
  rcases hl with ⟨hp, ht⟩ | ⟨hn, ht⟩
  · have hr : (mkD tRL (c2 c x)).1 = (tRL, c2 c x) := mkD_val (dom2 hq rfl ⟨hc, hx, hp⟩)
    refine derivedA_iff.mpr ⟨mkD tRL (c2 c x), thetaOf τ False, isRule_of hr rfl,
      (out_headSym).mpr ⟨s0, by rw [hr, kv_val hq hc]; try rfl,
        by rw [hr, kv_val hq hc, selC_s0]; try rfl⟩,
      fun u hu => thetaOf_univ hq τ False hu, thetaOf_infix τ False, ?_, ?_, ?_⟩
    · intro a ha he v hv
      rcases body_RL hq hr ha with h | ⟨y, hy, h⟩
      · exact (eqc_Lp hq h (thetaOf τ False)).mpr
          (by rw [thetaOf_xv hq τ False hx, bv_eq_iff]; exact ht) v hv
      · exact eqc_XL hq h _ v hv
    · intro a ha hra
      rcases body_RL hq hr ha with h | ⟨y, hy, h⟩
      · exact absurd hra (not_rel_of h (by decide))
      · exact absurd hra (not_rel_of h (by decide))
    · rw [argT_RL hq _ hr, vals_thetaOf hq]
  · have hr : (mkD tRN (c2 c x)).1 = (tRN, c2 c x) := mkD_val (dom2 hq rfl ⟨hc, hx, hn⟩)
    refine derivedA_iff.mpr ⟨mkD tRN (c2 c x), thetaOf τ False, isRule_of hr rfl,
      (out_headSym).mpr ⟨s0, by rw [hr, kv_val hq hc]; try rfl,
        by rw [hr, kv_val hq hc, selC_s0]; try rfl⟩,
      fun u hu => thetaOf_univ hq τ False hu, thetaOf_infix τ False, ?_, ?_, ?_⟩
    · intro a ha he v hv
      rcases body_RN hq hr ha with h | ⟨y, hy, h⟩
      · exact (eqc_Ln hq h (thetaOf τ False)).mpr
          (by rw [thetaOf_xv hq τ False hx, bv, if_neg ht]) v hv
      · exact eqc_XN hq h _ v hv
    · intro a ha hra
      rcases body_RN hq hr ha with h | ⟨y, hy, h⟩
      · exact absurd hra (not_rel_of h (by decide))
      · exact absurd hra (not_rel_of h (by decide))
    · rw [argT_RN hq _ hr, vals_thetaOf hq]

theorem M_fwd {t : List (List ℕ)} (h : DerivedA [0] (mv : Out A) t) :
    ∃ τ : A → Prop, t = tup τ ∧ QsatMatrix τ := by
  obtain ⟨r, θ, hr, hhs, hu, hf, heq, hrel, rfl⟩ := derivedA_iff.mp h
  have hr1 := (headSym_mv hq).mp hhs
  refine ⟨valOf θ, by rw [argT_RM hq θ hr1, vals_eq_tup hf], fun c hc => ?_⟩
  have hd : DomL tKA (c1 c) := dom1 hq rfl hc
  have hka := mkD_val hd
  have hin : InBody (mkD tKA (c1 c)) r :=
    (out_inBody).mpr ⟨sN, by rw [hka, hr1]; try rfl, by rw [hka, hr1, selC_sN]⟩
  have hK := hrel _ hin (by rw [out_isRelAtom, hka]; rfl) (kv c)
    ((atomSym_KA hq hka hc).mpr rfl)
  rw [argT_KA hq θ hka, vals_eq_tup hf] at hK
  obtain ⟨τ', he, x, hx, hl⟩ := K_fwd hq hc hK
  have hτ := tup_inj he hx
  refine ⟨x, hx, ?_⟩
  rcases hl with ⟨hp, ht⟩ | ⟨hn, ht⟩
  · exact Or.inl ⟨hp, hτ.mpr ht⟩
  · exact Or.inr ⟨hn, fun h => ht (hτ.mp h)⟩

theorem M_bwd {τ : A → Prop} (hm : QsatMatrix τ) : DerivedA [0] (mv : Out A) (tup τ) := by
  have hr : (mkD tRM c0 : Out A).1 = (tRM, c0) := mkD_val (dom0 hq tRM trivial)
  refine derivedA_iff.mpr ⟨mkD tRM c0, thetaOf τ False, isRule_of hr rfl,
    (headSym_mv hq).mpr hr, fun u hu => thetaOf_univ hq τ False hu, thetaOf_infix τ False,
    ?_, ?_, ?_⟩
  · intro a ha he v hv
    rcases body_RM hq hr ha with ⟨y, hy, h⟩ | h | ⟨c, hc, h⟩
    · exact eqc_XM hq h _ v hv
    · exact eqc_UU hq h _ v hv
    · exact absurd he (not_eq_of h (by decide))
  · intro a ha hra s' hs'
    rcases body_RM hq hr ha with ⟨y, hy, h⟩ | h | ⟨c, hc, h⟩
    · exact absurd hra (not_rel_of h (by decide))
    · exact absurd hra (not_rel_of h (by decide))
    · rw [(atomSym_KA hq h hc).mp hs', argT_KA hq _ h, vals_thetaOf hq]
      obtain ⟨x, hx, hl⟩ := hm c hc
      exact K_bwd hq hc hx hl
  · rw [argT_RM hq _ hr, vals_thetaOf hq]

end Main

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The variables quantified before `x`. -/
def Dx (x : A) : A → Prop := fun y => QPrec y x

/-- The number of variables quantified after `x`. -/
noncomputable def afterCnt (x : A) : ℕ := (Finset.univ.filter fun z : A => IsQVar z ∧ QPrec x z).card

section Prefix

variable (hq : QsatWf A)
include hq

theorem afterCnt_lt {x x' : A} (h : NextVar x x') : afterCnt x' < afterCnt x := by
  unfold afterCnt
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.mpr ⟨x', ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, hq.trans _ _ _ h.2.1 ha.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h.1, h.2.1⟩
  · simp [hq.irrefl x']

theorem qLeast_Dx {x : A} (hx : IsQVar x) : QLeast (Dx x) x :=
  ⟨hx, hq.irrefl x, fun _ _ hy => hy⟩

theorem qAdd_next {x x' : A} (h : NextVar x x') : qAdd (Dx x) x = Dx x' := by
  funext y
  apply propext
  constructor
  · rintro (rfl | hy)
    · exact h.2.1
    · exact hq.trans _ _ _ hy h.2.1
  · intro hy
    have hyv := (hq.isVar_of_prec _ _ hy).1
    have hxv := (hq.isVar_of_prec _ _ h.2.1).1
    by_cases he : y = x
    · exact Or.inl he
    · rcases hq.total y x hyv hxv he with h1 | h1
      · exact Or.inr h1
      · exact absurd hy (h.2.2 y hyv h1)

theorem qAdd_last {x : A} (h : LastVar x) : ∀ y, IsQVar y → qAdd (Dx x) x y := by
  intro y hy
  by_cases he : y = x
  · exact Or.inl he
  · rcases hq.total y x hy h.1 he with h1 | h1
    · exact Or.inr h1
    · exact absurd h1 (h.2 y hy)

omit hq in
theorem bv_of_infix {l : List ℕ} (h : l <:+: [0]) : l = bv (l = [0]) := by
  rcases infix_zero h with h' | h' <;> simp [bv, h']

theorem S_iff : ∀ (n : ℕ) (x : A), afterCnt x = n → IsQVar x → ∀ t : List (List ℕ),
    (DerivedA [0] (sv x) t ↔ ∃ τ, t = tup τ ∧ QsatWins (Dx x) τ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx t
  -- the next symbol
  have next_fwd : ∀ (τ : A → Prop) (bb : Bool) (a : Out A),
      (a.1 = (tN0, c1 x) ∨ a.1 = (tN1, c1 x)) →
      (∀ s', AtomSym a s' → DerivedA [0] s' (tup (qUpd τ x bb))) →
      QsatWins (qAdd (Dx x) x) (qUpd τ x bb) := by
    intro τ bb a ha hd
    rcases nextVar_or_last hq hx with ⟨x', hx'⟩ | hl
    · have := hd (sv x') ((atomSym_N hq ha).mpr (Or.inr ⟨x', hx', rfl⟩))
      obtain ⟨τ', he, hw⟩ := ((ih _ (hn ▸ afterCnt_lt hq hx') x' rfl hx'.1 _).mp this)
      rw [qAdd_next hq hx']
      exact qsatWins_congr' hw _ fun y hy => (tup_inj he (hq.isVar_of_prec _ _ hy).1).symm
    · have := hd mv ((atomSym_N hq ha).mpr (Or.inl ⟨hl, rfl⟩))
      obtain ⟨τ', he, hm⟩ := M_fwd hq this
      exact .leaf (qAdd_last hq hl) (qsatMatrix_congr' (fun y hy => (tup_inj he hy).symm) hm)
  have next_bwd : ∀ (τ : A → Prop) (bb : Bool) (a : Out A),
      (a.1 = (tN0, c1 x) ∨ a.1 = (tN1, c1 x)) →
      QsatWins (qAdd (Dx x) x) (qUpd τ x bb) →
      ∀ s', AtomSym a s' → DerivedA [0] s' (tup (qUpd τ x bb)) := by
    intro τ bb a ha hw s' hs'
    rcases (atomSym_N hq ha).mp hs' with ⟨hl, rfl⟩ | ⟨x', hx', rfl⟩
    · exact M_bwd hq ((qsatWins_leaf_iff (qAdd_last hq hl)).mp hw)
    · rw [qAdd_next hq hx'] at hw
      exact ((ih _ (hn ▸ afterCnt_lt hq hx') x' rfl hx'.1 _).mpr ⟨_, rfl, hw⟩)
  have hrS : (mkD tRS (c1 x)).1 = (tRS, c1 x) := mkD_val (dom1 hq rfl hx)
  constructor
  · intro hd
    obtain ⟨r, θ, hr, hhs, hu, hf, heq, hrel, rfl⟩ := derivedA_iff.mp hd
    have hr1 := (headSym_sv hq hx).mp hhs
    refine ⟨valOf θ, by rw [argT_RS hq θ hr1, vals_eq_tup hf], ?_⟩
    have hn0 : (mkD tN0 (c1 x)).1 = (tN0, c1 x) := mkD_val (dom1 hq rfl hx)
    have hin0 : InBody (mkD tN0 (c1 x)) r :=
      (out_inBody).mpr ⟨s0, by rw [hn0, hr1]; try rfl, by rw [hn0, hr1, selC_s0]; try rfl⟩
    have hb0 : θ y0v = bv ((decide (θ y0v = [0])) = true) := by
      rw [decide_eq_true_eq]; exact bv_of_infix (hf y0v)
    have hW0 : QsatWins (qAdd (Dx x) x) (qUpd (valOf θ) x (decide (θ y0v = [0]))) := by
      refine next_fwd _ _ _ (Or.inl hn0) fun s' hs' => ?_
      have := hrel _ hin0 (by rw [out_isRelAtom, hn0]; rfl) s' hs'
      rwa [argT_N0 hq θ hn0, hb0, valsUpd_eq_tup hf] at this
    by_cases hall : IsQAll x
    · have hn1 : (mkD tN1 (c1 x)).1 = (tN1, c1 x) := mkD_val (dom1 hq rfl ⟨hx, hall⟩)
      have hin1 : InBody (mkD tN1 (c1 x)) r :=
        (out_inBody).mpr ⟨s0, by rw [hn1, hr1]; try rfl, by rw [hn1, hr1, selC_s0]; try rfl⟩
      have he0 : (mkD tE0 (c1 x)).1 = (tE0, c1 x) := mkD_val (dom1 hq rfl ⟨hx, hall⟩)
      have hine0 : InBody (mkD tE0 (c1 x)) r :=
        (out_inBody).mpr ⟨s0, by rw [he0, hr1]; try rfl, by rw [he0, hr1, selC_s0]; try rfl⟩
      have he1 : (mkD tE1 (c1 x)).1 = (tE1, c1 x) := mkD_val (dom1 hq rfl ⟨hx, hall⟩)
      have hine1 : InBody (mkD tE1 (c1 x)) r :=
        (out_inBody).mpr ⟨s0, by rw [he1, hr1]; try rfl, by rw [he1, hr1, selC_s0]; try rfl⟩
      have hy0 : θ y0v = [] := (eqc_E0 hq he0 θ).mp fun v hv =>
        heq _ hine0 (by rw [out_isEqAtom, he0]; rfl) v hv
      have hy1 : θ y1v = [0] := (eqc_E1 hq he1 θ).mp fun v hv =>
        heq _ hine1 (by rw [out_isEqAtom, he1]; rfl) v hv
      have hW1 : QsatWins (qAdd (Dx x) x) (qUpd (valOf θ) x true) := by
        refine next_fwd _ _ _ (Or.inr hn1) fun s' hs' => ?_
        have := hrel _ hin1 (by rw [out_isRelAtom, hn1]; rfl) s' hs'
        rwa [argT_N1 hq θ hn1, hy1, valsUpd_one, valsUpd_eq_tup hf] at this
      have hW0' : QsatWins (qAdd (Dx x) x) (qUpd (valOf θ) x false) := by
        have : decide (θ y0v = [0]) = false := by rw [hy0]; decide
        rwa [this] at hW0
      refine .all (qLeast_Dx hq hx) hall fun b => ?_
      cases b
      · exact hW0'
      · exact hW1
    · exact .ex (qLeast_Dx hq hx) hall _ hW0
  · rintro ⟨τ, rfl, hw⟩
    by_cases hall : IsQAll x
    · have hW := (qsatWins_all_iff hq (qLeast_Dx hq hx) hall).mp hw
      refine derivedA_iff.mpr ⟨mkD tRS (c1 x), thetaOf τ False, isRule_of hrS rfl,
        (headSym_sv hq hx).mpr hrS, fun u hu => thetaOf_univ hq τ False hu,
        thetaOf_infix τ False, ?_, ?_, by rw [argT_RS hq _ hrS, vals_thetaOf hq]⟩
      · intro a ha he v hv
        rcases body_RS hq hrS ha with h | h | h | h | h
        · exact (eqc_E0 hq h _).mpr (by rw [thetaOf_y0 hq, bv, if_neg not_false]) v hv
        · exact (eqc_E1 hq h _).mpr (thetaOf_y1 hq _ _) v hv
        · exact eqc_XX hq h _ v hv
        · exact absurd he (not_eq_of h (by decide))
        · exact absurd he (not_eq_of h (by decide))
      · intro a ha hra s' hs'
        rcases body_RS hq hrS ha with h | h | h | h | h
        · exact absurd hra (not_rel_of h (by decide))
        · exact absurd hra (not_rel_of h (by decide))
        · exact absurd hra (not_rel_of h (by decide))
        · rw [argT_N0 hq _ h, thetaOf_y0 hq, show bv False = bv (false = true) by simp [bv],
            valsUpd_thetaOf hq]
          exact next_bwd τ false a (Or.inl h) (hW false) s' hs'
        · rw [argT_N1 hq _ h, thetaOf_y1 hq, valsUpd_one, valsUpd_thetaOf hq]
          exact next_bwd τ true a (Or.inr h) (hW true) s' hs'
    · obtain ⟨b, hb⟩ := (qsatWins_ex_iff hq (qLeast_Dx hq hx) hall).mp hw
      refine derivedA_iff.mpr ⟨mkD tRS (c1 x), thetaOf τ (b = true), isRule_of hrS rfl,
        (headSym_sv hq hx).mpr hrS, fun u hu => thetaOf_univ hq τ _ hu,
        thetaOf_infix τ _, ?_, ?_, by rw [argT_RS hq _ hrS, vals_thetaOf hq]⟩
      · intro a ha he v hv
        rcases body_RS hq hrS ha with h | h | h | h | h
        · exact absurd (by have := a.2.2.1; rw [h] at this; exact this.2) hall
        · exact absurd (by have := a.2.2.1; rw [h] at this; exact this.2) hall
        · exact eqc_XX hq h _ v hv
        · exact absurd he (not_eq_of h (by decide))
        · exact absurd he (not_eq_of h (by decide))
      · intro a ha hra s' hs'
        rcases body_RS hq hrS ha with h | h | h | h | h
        · exact absurd hra (not_rel_of h (by decide))
        · exact absurd hra (not_rel_of h (by decide))
        · exact absurd hra (not_rel_of h (by decide))
        · rw [argT_N0 hq _ h, thetaOf_y0 hq, valsUpd_thetaOf hq]
          exact next_bwd τ b a (Or.inl h) hb s' hs'
        · exact absurd (by have := a.2.2.1; rw [h] at this; exact this.2) hall

theorem S_iff' {x : A} (hx : IsQVar x) (t : List (List ℕ)) :
    DerivedA [0] (sv x) t ↔ ∃ τ, t = tup τ ∧ QsatWins (Dx x) τ :=
  S_iff hq _ x rfl hx t

theorem Dx_first {x0 : A} (h : FirstVar x0) : Dx x0 = fun _ => False := by
  funext y
  exact propext ⟨fun hy => h.2 y (hq.isVar_of_prec _ _ hy).1 hy, False.elim⟩

theorem Ans_iff : DerivedA [0] (av : Out A) [] ↔
    QsatWins (fun _ : A => False) (fun _ : A => False) := by
  have hrA : (mkD tRAns c0 : Out A).1 = (tRAns, c0) := mkD_val (dom0 hq tRAns trivial)
  have ha1 : (mkD tA1 c0 : Out A).1 = (tA1, c0) := mkD_val (dom0 hq tA1 trivial)
  constructor
  · intro hd
    obtain ⟨r, θ, hr, hhs, hu, hf, heq, hrel, ht⟩ := derivedA_iff.mp hd
    have hr1 := (headSym_av hq).mp hhs
    have hin : InBody (mkD tA1 c0) r :=
      (out_inBody).mpr ⟨sN, by rw [ha1, hr1]; try rfl, by rw [ha1, hr1, selC_sN]⟩
    by_cases hnv : NoVar A
    · have := hrel _ hin (by rw [out_isRelAtom, ha1]; rfl) mv
        ((atomSym_A1 hq ha1).mpr (Or.inl ⟨hnv, rfl⟩))
      rw [argT_A1 hq θ ha1, vals_eq_tup hf] at this
      obtain ⟨τ', -, hm⟩ := M_fwd hq this
      exact .leaf (fun y hy => absurd hy (hnv y))
        (qsatMatrix_congr' (fun y hy => absurd hy (hnv y)) hm)
    · obtain ⟨x0, hx0⟩ := exists_firstVar hq hnv
      have := hrel _ hin (by rw [out_isRelAtom, ha1]; rfl) (sv x0)
        ((atomSym_A1 hq ha1).mpr (Or.inr ⟨x0, hx0, rfl⟩))
      rw [argT_A1 hq θ ha1, S_iff' hq hx0.1] at this
      obtain ⟨τ', -, hw⟩ := this
      rw [Dx_first hq hx0] at hw
      exact qsatWins_congr' hw _ fun y hy => hy.elim
  · intro hw
    refine derivedA_iff.mpr ⟨mkD tRAns c0, thetaOf (fun _ => False) False, isRule_of hrA rfl,
      (headSym_av hq).mpr hrA, fun u hu => thetaOf_univ hq _ False hu,
      thetaOf_infix _ False, ?_, ?_, ?_⟩
    · intro a ha he
      exact absurd he (not_eq_of (body_RAns hq hrA ha) (by decide))
    · intro a ha hra s' hs'
      have h := body_RAns hq hrA ha
      rw [argT_A1 hq _ h, vals_thetaOf hq]
      rcases (atomSym_A1 hq h).mp hs' with ⟨hnv, rfl⟩ | ⟨x0, hx0, rfl⟩
      · exact M_bwd hq ((qsatWins_leaf_iff (fun y hy => absurd hy (hnv y))).mp hw)
      · exact (S_iff' hq hx0.1 _).mpr ⟨_, rfl, by rw [Dx_first hq hx0]; exact hw⟩
    · rw [argT, posL_nil hq (t' := tRAns) (by rw [hrA]) (by decide), List.map_nil]

end Prefix

end FCProof
