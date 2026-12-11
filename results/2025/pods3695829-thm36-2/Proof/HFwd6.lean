import Proof.HFwd5

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

def encB (b : Bool) : Cst A := if b then .o else .z

theorem enc_qUpd_self (τ : A → Prop) (x : A) (b : Bool) :
    (enc (qUpd τ x b x) : Cst A) = encB b := by
  cases b <;> simp [enc, encB, qUpd_self]

theorem enc_qUpd_ne (τ : A → Prop) {x w : A} (b : Bool) (h : w ≠ x) :
    (enc (qUpd τ x b w) : Cst A) = enc (τ w) := by
  unfold enc; rw [if_congr (qUpd_ne τ b h) rfl rfl]

def NLab (D : A → Prop) (τ : A → Prop) (b : GFact (Cst A)) : Prop :=
  (∃ y, ¬ D y ∧ (b = ⟨1, [.var y]⟩ ∨ ∃ b', b = ⟨2, [.var y, b']⟩)) ∨
    (b.pred = 3 ∨ b.pred = 4 ∨ b.pred = 5 ∨ b.pred = 6) ∨ 10 ≤ b.pred ∨
    (∃ w b', b = ⟨2, [.var w, b']⟩ ∧ D w ∧ b' ≠ enc (τ w))

def NextOK (D : A → Prop) (τ : A → Prop) (T : GTree (Cst A)) : Prop :=
  (absInst A).IsPT qH T ∧ GNonRec T ∧ (∀ b, GOccurs b T → NLab D τ b) ∧
    (∀ g, HDb g → T.leaves.count g = cntD D g) ∧
    (∀ x, QLeast D x → T.label = ⟨1, [.var x]⟩) ∧
    ((∀ x, IsQVar x → D x) → ∀ u, ClStart u → T.label = ⟨3, [u]⟩)

theorem fwd_leaf [Finite A] (hwf : QsatWf A) {D τ : A → Prop} (hD : ∀ x, IsQVar x → D x)
    (hm : QsatMatrix τ) : ∃ T, NextOK D τ T := by
  obtain ⟨u0, hu0⟩ := clStart_exists (A := A)
  have hall : ∀ d, IsCl d → ∃ x n, LitTrue τ d x n := by
    intro d hd
    obtain ⟨x, hx, h⟩ := hm d hd
    rcases h with ⟨hp, ht⟩ | ⟨hn, ht⟩
    · exact ⟨x, false, ⟨hd, hx, by simpa [Lit] using hp⟩, by simpa using ht⟩
    · exact ⟨x, true, ⟨hd, hx, by simpa [Lit] using hn⟩, by simpa using ht⟩
  obtain ⟨T, hpt, hl, hnr, hlab, hcnt⟩ := chk_start hwf τ hall hu0
  refine ⟨T, hpt, hnr, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases (hlab b hb).1 with h | h | ⟨w, m, rfl, hw, hne⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨w, bn m, rfl, hD w hw, hne⟩))
  · intro g hg
    rw [hcnt g hg]
    have hK : Kd D = 0 := Kd_full hD
    have hge : ∀ d, IsCl d → GeC u0 d := by
      intro d hd
      rcases hu0 with ⟨c, rfl, hc⟩ | ⟨rfl, hno⟩
      · exact ⟨c, rfl, hc.2 d hd⟩
      · exact absurd hd (hno d)
    cases hg with
    | st x hx => simp [ChkKey, SatKey, cntD]
    | st0 u _ _ => simp [ChkKey, SatKey, cntD]
    | qe x hx _ => simp [ChkKey, SatKey, cntD, headVar, hD x hx]
    | qa x hx _ => simp [ChkKey, SatKey, cntD, headVar, hD x hx]
    | f x y hs => simp [ChkKey, SatKey, cntD, headVar, hD x hs.1]
    | fl x u hl _ => simp [ChkKey, SatKey, cntD, headVar, hD x hl.1]
    | chkn c u hc _ =>
      rw [if_pos (show ChkKey u0 _ from Or.inr ⟨c, hge c hc, hc, Or.inr ⟨rfl, rfl⟩⟩)]; simp [cntD, hK]
    | chke => simp [ChkKey, cntD, hK]
    | occf c x n hf =>
      rw [if_pos (show ChkKey u0 _ from Or.inr ⟨c, hge c hf.1.1, hf.1.1, Or.inl (Or.inr ⟨Or.inl rfl, rfl⟩)⟩)]
      simp [cntD, hK]
    | oc c x n u ho _ =>
      rw [if_pos (show ChkKey u0 _ from Or.inr ⟨c, hge c ho.1, ho.1, Or.inl (Or.inl ⟨Or.inl rfl, x, n, ho, rfl⟩)⟩)]
      simp [cntD, hK]
    | ocw c x n ho =>
      rw [if_pos (show ChkKey u0 _ from Or.inr ⟨c, hge c ho.1, ho.1, Or.inl (Or.inl ⟨Or.inr rfl, x, n, ho, rfl⟩)⟩)]
      simp [cntD, hK]
    | cend c hc =>
      rw [if_pos (show ChkKey u0 _ from Or.inr ⟨c, hge c hc, hc, Or.inl (Or.inr ⟨Or.inr rfl, rfl⟩)⟩)]
      simp [cntD, hK]
  · intro x hx; exact absurd (hD x hx.1) hx.2.1
  · intro _ u hu; rw [hl, clStart_unique hu hu0]

end Hard

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem Qf_ex {x : A} (hq : ¬ IsQAll x) : Qf x = ⟨12, [.var x, .z, .o]⟩ := by simp [Qf, hq]
theorem Qf_all {x : A} (hq : IsQAll x) : Qf x = ⟨13, [.var x, .z, .o]⟩ := by simp [Qf, hq]

theorem Ff_eq_iff [Finite A] (hwf : QsatWf A) {x : A} (hx : IsQVar x) {g : GFact (Cst A)}
    (hg : HDb g) : Ff x = g ↔ g.pred = (Ff x).pred ∧ g.args.head? = some (.var x) := by
  rw [leaf_eq_iff hwf (hdb_Ff hwf hx) hg, Ff_head]

theorem cntD_var12 (D : A → Prop) (w : A) (l : List (Cst A)) (p : ℕ) (hp : p = 12 ∨ p = 13) :
    cntD D ⟨p, .var w :: l⟩ = if D w then 0 else 2 ^ Ud D w := by
  rcases hp with rfl | rfl <;> simp [cntD, headVar]

theorem cntD_var14 (D : A → Prop) (w : A) (l : List (Cst A)) (p : ℕ) (hp : p = 14 ∨ p = 15) :
    cntD D ⟨p, .var w :: l⟩ = if D w then 0 else 2 ^ (Ud D w + if Univ w then 1 else 0) := by
  rcases hp with rfl | rfl <;> simp [cntD, headVar]

theorem cntD_cl (D : A → Prop) (g : GFact (Cst A)) (hp : 16 ≤ g.pred) :
    cntD D g = 2 ^ Kd D := by
  unfold cntD
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem cnt_gen [Finite A] (hwf : QsatWf A) {D : A → Prop} (hP : Prefix D) {x : A}
    (hx : QLeast D x) (k : ℕ) (hk : k = if Univ x then 2 else 1) {g : GFact (Cst A)}
    (hg : HDb g) :
    cntD D g = (if Qf x = g then 1 else 0) + k * (if Ff x = g then 1 else 0) +
      k * cntD (qAdd D x) g := by
  have hux : (if Univ x then 1 else 0) = k - 1 := by
    rw [hk]; split_ifs <;> rfl
  have hk2 : 2 ^ (if Univ x then 1 else 0) = k := by rw [hk]; split_ifs <;> rfl
  have hQ : ∀ w, Qf x = (⟨12, [.var w, .z, .o]⟩ : GFact (Cst A)) ∨
      Qf x = (⟨13, [.var w, .z, .o]⟩ : GFact (Cst A)) → w = x := by
    intro w h
    have : (Qf x).args.head? = some (.var w) := by rcases h with h | h <;> rw [h] <;> rfl
    rw [Qf_head] at this
    simp only [Option.some.injEq, Cst.var.injEq] at this
    exact this.symm
  have hDx : qAdd D x x := Or.inl rfl
  have hvar : ∀ w, IsQVar w → ¬ D w → w ≠ x → ¬ qAdd D x w := by
    rintro w - hw hne (h | h)
    · exact hne h
    · exact hw h
  cases hg with
  | st y hy =>
    simp only [cntD, show ¬ (Qf x = ⟨10, [.s, .var y]⟩) from fun h => by
      have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this,
      show ¬ (Ff x = ⟨10, [.s, .var y]⟩) from fun h => by
      have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this]
    simp
  | st0 u _ _ =>
    simp only [cntD, show ¬ (Qf x = ⟨11, [.s, u]⟩) from fun h => by
      have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this,
      show ¬ (Ff x = ⟨11, [.s, u]⟩) from fun h => by
      have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this]
    simp
  | qe w hw hnq =>
    rw [cntD_var12 D w _ 12 (Or.inl rfl), cntD_var12 _ w _ 12 (Or.inl rfl)]
    have hF : ¬ (Ff x = ⟨12, [.var w, .z, .o]⟩) := fun h => by
      have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this
    by_cases hwx : w = x
    · subst hwx
      have hQe : Qf w = ⟨12, [.var w, .z, .o]⟩ := Qf_ex hnq
      simp only [hQe, hF, hx.2.1, hDx, Ud_least hx, ↓reduceIte]; simp
    · have hQn : ¬ (Qf x = ⟨12, [.var w, .z, .o]⟩) := fun h => hwx (hQ w (Or.inl h))
      by_cases hDw : D w
      · have hD' : qAdd D x w := Or.inr hDw
        simp only [hQn, hF, hDw, hD', ↓reduceIte]; simp
      · have hD' := hvar w hw hDw hwx
        simp only [hQn, hF, hDw, hD', ↓reduceIte, Ud_step hwf hx hw hD', pow_add, hk2]; ring
  | qa w hw hq =>
    rw [cntD_var12 D w _ 13 (Or.inr rfl), cntD_var12 _ w _ 13 (Or.inr rfl)]
    have hF : ¬ (Ff x = ⟨13, [.var w, .z, .o]⟩) := fun h => by
      have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this
    by_cases hwx : w = x
    · subst hwx
      have hQe : Qf w = ⟨13, [.var w, .z, .o]⟩ := Qf_all hq
      simp only [hQe, hF, hx.2.1, hDx, Ud_least hx, ↓reduceIte]; simp
    · have hQn : ¬ (Qf x = ⟨13, [.var w, .z, .o]⟩) := fun h => hwx (hQ w (Or.inr h))
      by_cases hDw : D w
      · have hD' : qAdd D x w := Or.inr hDw
        simp only [hQn, hF, hDw, hD', ↓reduceIte]; simp
      · have hD' := hvar w hw hDw hwx
        simp only [hQn, hF, hDw, hD', ↓reduceIte, Ud_step hwf hx hw hD', pow_add, hk2]; ring
  | f w y hs =>
    rw [cntD_var14 D w _ 14 (Or.inl rfl), cntD_var14 _ w _ 14 (Or.inl rfl)]
    have hQn : ¬ (Qf x = ⟨14, [.var w, .z, .o, .var y]⟩) := fun h => by
      have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this
    by_cases hwx : w = x
    · subst hwx
      have hFe : Ff w = ⟨14, [.var w, .z, .o, .var y]⟩ := Ff_succ hwf hs
      simp only [hQn, hFe, hx.2.1, hDx, Ud_least hx, ↓reduceIte]; simp [hk]
    · have hFn : ¬ (Ff x = ⟨14, [.var w, .z, .o, .var y]⟩) := fun h => by
        have := congrArg (fun g => g.args.head?) h; simp [Ff_head] at this; exact hwx this.symm
      by_cases hDw : D w
      · have hD' : qAdd D x w := Or.inr hDw
        simp only [hQn, hFn, hDw, hD', ↓reduceIte]; simp
      · have hD' := hvar w hs.1 hDw hwx
        simp only [hQn, hFn, hDw, hD', ↓reduceIte, Ud_step hwf hx hs.1 hD', pow_add, hk2]; ring
  | fl w u hl hu =>
    rw [cntD_var14 D w _ 15 (Or.inr rfl), cntD_var14 _ w _ 15 (Or.inr rfl)]
    have hQn : ¬ (Qf x = ⟨15, [.var w, .z, .o, u]⟩) := fun h => by
      have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this
    by_cases hwx : w = x
    · subst hwx
      have hFe : Ff w = ⟨15, [.var w, .z, .o, u]⟩ := Ff_last hl hu
      simp only [hQn, hFe, hx.2.1, hDx, Ud_least hx, ↓reduceIte]; simp [hk]
    · have hFn : ¬ (Ff x = ⟨15, [.var w, .z, .o, u]⟩) := fun h => by
        have := congrArg (fun g => g.args.head?) h; simp [Ff_head] at this; exact hwx this.symm
      by_cases hDw : D w
      · have hD' : qAdd D x w := Or.inr hDw
        simp only [hQn, hFn, hDw, hD', ↓reduceIte]; simp
      · have hD' := hvar w hl.1 hDw hwx
        simp only [hQn, hFn, hDw, hD', ↓reduceIte, Ud_step hwf hx hl.1 hD', pow_add, hk2]; ring
  | chkn _ _ _ _ =>
    rw [cntD_cl _ _ (by simp), cntD_cl _ _ (by simp), Kd_step hx, pow_add, hk2,
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this),
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this)]
    ring
  | chke =>
    rw [cntD_cl _ _ (by simp), cntD_cl _ _ (by simp), Kd_step hx, pow_add, hk2,
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this),
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this)]
    ring
  | occf _ _ _ _ =>
    rw [cntD_cl _ _ (by simp), cntD_cl _ _ (by simp), Kd_step hx, pow_add, hk2,
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this),
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this)]
    ring
  | oc _ _ _ _ _ _ =>
    rw [cntD_cl _ _ (by simp), cntD_cl _ _ (by simp), Kd_step hx, pow_add, hk2,
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this),
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this)]
    ring
  | ocw _ _ _ _ =>
    rw [cntD_cl _ _ (by simp), cntD_cl _ _ (by simp), Kd_step hx, pow_add, hk2,
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this),
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this)]
    ring
  | cend _ _ =>
    rw [cntD_cl _ _ (by simp), cntD_cl _ _ (by simp), Kd_step hx, pow_add, hk2,
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Qf_pred x with e | e <;> rw [e] at this <;> simp at this),
      if_neg (fun h => by
        have := congrArg GFact.pred h; rcases Ff_pred x with e | e <;> rw [e] at this <;> simp at this)]
    ring

end Hard
