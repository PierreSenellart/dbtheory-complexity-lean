import Proof.HardSem
import Proof.Stage

/-!
# Correctness of the reduction: the machine accepts iff `Ans` is derived
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Helpers

variable {A : Type} [LT2.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

local notation "M" => atmData 2 A

/-- The encoding of a configuration. -/
noncomputable def encC (c : Config A) : List Word :=
  enc c.state :: enc c.head :: (els A).map fun p => enc (c.tape p)

open Classical in
/-- The substitution of a configuration with head `h0` and tape `t`. -/
noncomputable def thOf (h0 : A) (t : A → A) : Subst := fun v =>
  if v = 0 then wW A else if v = 1 then enc h0 else
    if h : ∃ b : A, cvN b = v then enc (Classical.choose h) else
      if h : ∃ p : A, xvN p = v then enc (t (Classical.choose h)) else []

theorem thOf_cv (h0 : A) (t : A → A) (b : A) : thOf h0 t (cvN b) = enc b := by
  have h4 := cvN_ge b
  have hex : ∃ b', cvN b' = cvN b := ⟨b, rfl⟩
  simp only [thOf, show cvN b ≠ 0 by omega, show cvN b ≠ 1 by omega, if_false, dif_pos hex]
  rw [cvN_inj (Classical.choose_spec hex)]

theorem thOf_xv (h0 : A) (t : A → A) (p : A) : thOf h0 t (xvN p) = enc (t p) := by
  have h4 := xvN_ge p
  have hno : ¬ ∃ b, cvN b = xvN p := fun ⟨b, hb⟩ => cvN_ne_xvN b p hb
  have hex : ∃ p', xvN p' = xvN p := ⟨p, rfl⟩
  simp only [thOf, show xvN p ≠ 0 by omega, show xvN p ≠ 1 by omega, if_false, dif_neg hno,
    dif_pos hex]
  rw [xvN_inj (Classical.choose_spec hex)]

theorem thOf_one (h0 : A) (t : A → A) : thOf h0 t 1 = enc h0 := by simp [thOf]

theorem thOf_wsubst (h0 : A) (t : A → A) :
    IsWSubst (hInst A).program.univ (hInst A).word (thOf h0 t) := by
  rw [show (hInst A).program.univ = 0 from rfl, show (hInst A).word = wW A from eval_word _]
  refine ⟨by simp [thOf], fun v => ?_⟩
  unfold thOf
  split_ifs
  · exact List.infix_refl _
  · exact enc_infix _
  · exact enc_infix _
  · exact enc_infix _
  · exact List.nil_infix

theorem applySubst_const (θ : Subst) (b : A) :
    applySubst θ (((els A).map fun d => PSym.term (if d = b then 1 else 0)) ++ [PSym.term 0]) =
      enc b := by
  simp only [applySubst, List.flatMap_append, List.flatMap_map, enc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [← List.map_eq_flatMap]

theorem consts_holds (I : Interp) (θ : Subst) (hθ : ∀ v, θ v <:+: wW A) :
    (∀ φ ∈ constsE A, AtomHolds (wW A) I θ φ) ↔ ∀ b : A, θ (cvN b) = enc b := by
  constructor
  · intro h b
    exact (h _ (List.mem_map.mpr ⟨b, mem_els b, rfl⟩)).1.trans (applySubst_const θ b)
  · intro h φ hφ
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hφ
    refine ⟨(h b).trans (applySubst_const θ b).symm, hθ _, ?_⟩
    rw [applySubst_const]; exact enc_infix b

theorem xs_holds (I : Interp) (θ : Subst) (hθ : ∀ v, θ v <:+: wW A) :
    ∀ φ ∈ xsE A, AtomHolds (wW A) I θ φ := by
  intro φ hφ
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hφ
  refine ⟨by simp [applySubst], hθ _, by simpa [applySubst] using hθ (xvN a)⟩

theorem hv_holds (I : Interp) (θ : Subst) (hθ : ∀ v, θ v <:+: wW A) :
    AtomHolds (wW A) I θ hvE :=
  ⟨by simp [applySubst], hθ _, by simpa [applySubst] using hθ 1⟩

/-- A lowest position exists in a well-formed machine. -/
theorem exists_minPos (hW : (M).toTMData.WellFormed) : ∃ h0, MinPos (M).Le (M).Posn h0 := by
  classical
  obtain ⟨hlin, ⟨p0, hp0⟩, -, -, -⟩ := hW
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun p => (M).Posn p)
    (fun p => (Finset.univ.filter fun r => (M).Le r p).card) ⟨p0, by simp [hp0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hmin
  refine ⟨p, hp, fun q hq => ?_⟩
  rcases hlin.2.2.2 p q with h | h
  · exact h
  · by_contra hpq
    have hsub : (Finset.univ.filter fun r => (M).Le r q) ⊂ (Finset.univ.filter fun r => (M).Le r p) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hlin.2.1 _ _ _ hr h
      · have : p ∈ Finset.univ.filter fun r => (M).Le r q := by
          rw [heq]; simp [hlin.1 p]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact hpq this
    have := Finset.card_lt_card hsub
    have := hmin q hq
    omega

theorem minPos_unique (hW : (M).toTMData.WellFormed) {h0 h1 : A}
    (h0m : MinPos (M).Le (M).Posn h0) (h1m : MinPos (M).Le (M).Posn h1) : h0 = h1 :=
  hW.1.2.2.1 _ _ (h0m.2 h1 h1m.1) (h1m.2 h0 h0m.1)

open Classical in
theorem mnN_eq (hW : (M).toTMData.WellFormed) {h0 : A} (h0m : MinPos (M).Le (M).Posn h0) :
    mnN A = cvN h0 := by
  unfold mnN cvN
  congr 2
  apply List.map_congr_left
  intro d _
  congr 1
  apply propext
  exact ⟨fun h => minPos_unique hW h h0m, fun h => h ▸ h0m⟩

open Classical in
/-- The initial content of a cell. -/
noncomputable def initVal (hW : (M).toTMData.WellFormed) (p : A) : A :=
  if h : ∃ a, (M).Inp p a then Classical.choose h else Classical.choose hW.2.2.2.1

theorem initTape_iff (hW : (M).toTMData.WellFormed) (p d : A) :
    (M).InitTape p d ↔ d = initVal hW p := by
  unfold TMData.InitTape initVal
  split_ifs with h
  · constructor
    · rintro (hd | ⟨hno, -⟩)
      · exact hW.2.2.1 p _ _ hd (Classical.choose_spec h)
      · exact absurd (Classical.choose_spec h) (hno _)
    · rintro rfl; exact Or.inl (Classical.choose_spec h)
  · push_neg at h
    constructor
    · rintro (hd | ⟨-, hb⟩)
      · exact absurd hd (h d)
      · exact hW.2.2.2.2 _ _ hb (Classical.choose_spec hW.2.2.2.1)
    · rintro rfl; exact Or.inr ⟨h, Classical.choose_spec hW.2.2.2.1⟩

open Classical in
theorem inN_eq (hW : (M).toTMData.WellFormed) (p : A) : inN p = cvN (initVal hW p) := by
  unfold inN cvN
  congr 2
  apply List.map_congr_left
  intro d _
  congr 1
  exact propext (initTape_iff hW p d)

end Helpers

end FCD

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Sound

variable {A : Type} [LT2.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

local notation "M" => atmData 2 A

theorem step_of_succR {q h a q' h' a' : A} (hs : SuccR q h a q' h' a') (c : Config A)
    (h1 : c.state = q) (h2 : c.head = h) (h3 : c.tape h = a) :
    (M).Step c ⟨q', h', Function.update c.tape h a'⟩ := by
  obtain ⟨τ, htr, hsrc, hrd, hdst, hwr, hmv⟩ := hs
  subst h1 h2
  refine ⟨τ, htr, hsrc, h3 ▸ hrd, hdst, by simpa using hwr, fun p hp => ?_, hmv⟩
  simp [Function.update_of_ne hp]

theorem succR_of_step {c c' : Config A} (hs : (M).Step c c') :
    SuccR c.state c.head (c.tape c.head) c'.state c'.head (c'.tape c.head) ∧
      c' = ⟨c'.state, c'.head, Function.update c.tape c.head (c'.tape c.head)⟩ := by
  obtain ⟨τ, htr, hsrc, hrd, hdst, hwr, hsame, hmv⟩ := hs
  refine ⟨⟨τ, htr, hsrc, hrd, hdst, hwr, hmv⟩, ?_⟩
  ext p
  · rfl
  · rfl
  · by_cases hp : p = c.head
    · subst hp; simp
    · show c'.tape p = Function.update c.tape c.head (c'.tape c.head) p
      rw [Function.update_of_ne hp, hsame p hp]

theorem stage_zero_empty (P : Program) (w : Word) (R : RelSym) (t : List Word) :
    t ∉ stage P w 0 R := fun h => h

theorem tuple_of_head (θ : Subst) (hc : ∀ b : A, θ (cvN b) = enc b) (q h a : A) (c : Config A)
    (ht : encC c = (headStepE q h a).map θ) :
    c.state = q ∧ c.head = h ∧ c.tape h = a ∧ ∀ p, p ≠ h → θ (xvN p) = enc (c.tape p) := by
  simp only [encC, headStepE, List.map_cons, List.cons.injEq, hc, List.map_map] at ht
  obtain ⟨h1, h2, h3⟩ := ht
  have h3' := List.map_inj_left.mp h3
  have hq := enc_inj h1
  have hh := enc_inj h2
  refine ⟨hq, hh, ?_, fun p hp => ?_⟩
  · have := h3' h (mem_els h)
    simp only [tapeN, if_true, Function.comp, hc] at this
    exact enc_inj this
  · have := h3' p (mem_els p)
    simp only [tapeN, if_neg hp, Function.comp] at this
    exact this.symm

theorem wAtom_tuple (θ : Subst) (hc : ∀ b : A, θ (cvN b) = enc b) (q' h' h a' : A) (c : Config A)
    (hx : ∀ p, p ≠ h → θ (xvN p) = enc (c.tape p)) :
    (cvN q' :: cvN h' :: (els A).map (tapeN h a')).map θ =
      encC ⟨q', h', Function.update c.tape h a'⟩ := by
  simp only [List.map_cons, encC, hc, List.cons.injEq, true_and, List.map_map]
  apply List.map_congr_left
  intro p _
  by_cases hp : p = h
  · subst hp; simp [tapeN, hc]
  · simp [tapeN, hp, hx p hp]

theorem sound_W : ∀ k (c : Config A),
    encC c ∈ stage (hInst A).program (hInst A).word k 1 → (M).AltWin true c := by
  intro k
  induction k with
  | zero => intro c h; exact absurd h (stage_zero_empty _ _ _ _)
  | succ k ih =>
    intro c ht
    rcases stage_succ_cases _ _ k _ _ ht with ht | ⟨ρ, hρ, hhead, θ, hθ, hb, ht⟩
    · exact ih c ht
    have hinf : ∀ v, θ v <:+: wW A := by
      intro v; have := hθ.2 v; rwa [show (hInst A).word = wW A from eval_word _] at this
    rw [show (hInst A).word = wW A from eval_word _] at hb
    rcases (mem_rules _ ρ).mp hρ with ⟨q, hacc, rfl⟩ | ⟨q, h, a, q', h', a', hnu, hs, rfl⟩ |
      ⟨q, h, a, ⟨hu, hex⟩, rfl⟩ | ⟨q0, -, rfl⟩
    · have hc := (consts_holds _ θ hinf).mp (fun φ hφ => hb φ (List.mem_append_left _ hφ))
      change encC c = (cvN q :: 1 :: (els A).map xvN).map θ at ht
      simp only [encC, List.map_cons, List.cons.injEq, hc] at ht
      rw [← enc_inj ht.1] at hacc
      exact .acc hacc
    · have hc := (consts_holds _ θ hinf).mp (fun φ hφ => hb φ (List.mem_append_left _ hφ))
      obtain ⟨h1, h2, h3, hx⟩ := tuple_of_head θ hc q h a c ht
      have hw := (hb _ (List.mem_append_right _ (List.mem_singleton_self _))).1
      change (cvN q' :: cvN h' :: (els A).map (tapeN h a')).map θ ∈ _ at hw
      rw [wAtom_tuple θ hc q' h' h a' c hx] at hw
      exact .ex (by rw [h1]; exact hnu) (step_of_succR hs c h1 h2 h3)
        (ih _ (by rwa [show (hInst A).word = wW A from eval_word _]))
    · obtain ⟨hh1, hh2, hh3⟩ := univ_props (x0 A 8) q h a
      have hc := (consts_holds _ θ hinf).mp (fun φ hφ => hb φ ((hh3 φ).mpr (Or.inl hφ)))
      rw [hh2] at ht
      obtain ⟨h1, h2, h3, hx⟩ := tuple_of_head θ hc q h a c ht
      refine .all (by rw [h1]; exact hu) ?_ ?_
      · obtain ⟨q', h', a', hs⟩ := hex
        exact ⟨_, step_of_succR hs c h1 h2 h3⟩
      · intro c' hstep
        obtain ⟨hs, hc'⟩ := succR_of_step hstep
        rw [h1, h2] at hs
        rw [h2] at hc'
        rw [h3] at hs
        have hw := (hb _ ((hh3 _).mpr (Or.inr ⟨_, _, _, hs, rfl⟩))).1
        change (cvN c'.state :: cvN c'.head :: (els A).map (tapeN h (c'.tape h))).map θ ∈ _ at hw
        rw [wAtom_tuple θ hc _ _ h _ c hx] at hw
        rw [hc']
        exact ih _ (by rwa [show (hInst A).word = wW A from eval_word _])
    · simp at hhead

end Sound

end FCD

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Complete

variable {A : Type} [LT2.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

local notation "M" => atmData 2 A

theorem head_tuple_c (c : Config A) :
    (headStepE c.state c.head (c.tape c.head)).map (thOf c.head c.tape) = encC c := by
  simp only [headStepE, List.map_cons, encC, thOf_cv, List.cons.injEq, true_and, List.map_map]
  apply List.map_congr_left
  intro p _
  by_cases hp : p = c.head
  · subst hp; simp [tapeN, thOf_cv]
  · simp [tapeN, hp, thOf_xv]

theorem consts_thOf (I : Interp) (c : Config A) :
    ∀ φ ∈ constsE A, AtomHolds (wW A) I (thOf c.head c.tape) φ :=
  (consts_holds I _ (fun v => by
    have := (thOf_wsubst c.head c.tape).2 v
    rwa [show (hInst A).word = wW A from eval_word _] at this)).mpr (fun b => thOf_cv _ _ b)

theorem complete_W (c : Config A) (h : (M).AltWin true c) :
    ∃ k, encC c ∈ stage (hInst A).program (hInst A).word k 1 := by
  have hword : (hInst A).word = wW A := eval_word _
  rw [hword]
  induction h with
  | @acc c hacc =>
    have hρ := (mem_rules (x0 A 8) ⟨1, cvN c.state :: 1 :: (els A).map xvN,
      constsE A ++ (xsE A ++ [hvE])⟩).mpr (Or.inl ⟨c.state, hacc, rfl⟩)
    have hθ := thOf_wsubst c.head c.tape
    rw [hword] at hθ
    refine ⟨1, ?_⟩
    have := derive _ (wW A) 0 _ hρ (thOf c.head c.tape) hθ (fun φ hφ => by
      rcases List.mem_append.mp hφ with hφ | hφ
      · exact consts_thOf _ c φ hφ
      · rcases List.mem_append.mp hφ with hφ | hφ
        · exact xs_holds _ _ hθ.2 φ hφ
        · simp only [List.mem_singleton] at hφ; subst hφ; exact hv_holds _ _ hθ.2)
    have h2 : (cvN c.state :: 1 :: (els A).map xvN).map (thOf c.head c.tape) ∈
        stage (hInst A).program (wW A) 1 1 := this
    have e : (cvN c.state :: 1 :: (els A).map xvN).map (thOf c.head c.tape) = encC c := by
      simp only [List.map_cons, thOf_cv, thOf_one, encC, List.map_map, List.cons.injEq, true_and]
      apply List.map_congr_left; intro p _; simp [Function.comp, thOf_xv]
    rwa [e] at h2
  | @ex c c' hnu hstep _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨hs, hc'⟩ := succR_of_step hstep
    have hρ := (mem_rules (x0 A 8) ⟨1, headStepE c.state c.head (c.tape c.head),
      constsE A ++ [wAtomE c'.state c'.head c.head (c'.tape c.head)]⟩).mpr
      (Or.inr (Or.inl ⟨_, _, _, _, _, _, hnu, hs, rfl⟩))
    have hθ := thOf_wsubst c.head c.tape
    rw [hword] at hθ
    refine ⟨k + 1, ?_⟩
    have := derive _ (wW A) k _ hρ (thOf c.head c.tape) hθ (fun φ hφ => by
      rcases List.mem_append.mp hφ with hφ | hφ
      · exact atomHolds_mono _ (fun R => stage_mono _ _ (Nat.zero_le k) R) _ _
          (consts_thOf _ c φ hφ)
      · simp only [List.mem_singleton] at hφ; subst hφ
        refine ⟨?_, fun y _ => hθ.2 y⟩
        change (cvN c'.state :: cvN c'.head :: (els A).map (tapeN c.head (c'.tape c.head))).map
          (thOf c.head c.tape) ∈ _
        rw [wAtom_tuple _ (thOf_cv _ _) _ _ _ _ c (fun p _ => thOf_xv _ _ p), ← hc']
        exact hk)
    rw [← head_tuple_c]
    exact this
  | @all c hu hex hall ih =>
    obtain ⟨c1, hc1⟩ := hex
    have hρ := (mem_rules (x0 A 8) (ruleUnivT.eval (ux (x0 A 8) c.state c.head (c.tape c.head)))).mpr
      (Or.inr (Or.inr (Or.inl ⟨_, _, _, ⟨hu, _, _, _, (succR_of_step hc1).1⟩, rfl⟩)))
    obtain ⟨hh1, hh2, hh3⟩ := univ_props (x0 A 8) c.state c.head (c.tape c.head)
    have hθ := thOf_wsubst c.head c.tape
    rw [hword] at hθ
    obtain ⟨K, hK⟩ := exists_uniform (ruleUnivT.eval (ux (x0 A 8) c.state c.head (c.tape c.head))).body
      (fun k φ => AtomHolds (wW A) (stage (hInst A).program (wW A) k) (thOf c.head c.tape) φ)
      (fun k k' φ hkk h => atomHolds_mono _ (fun R => stage_mono _ _ hkk R) _ _ h) (fun φ hφ => by
        rcases (hh3 φ).mp hφ with hφ | ⟨q', h', a', hs, rfl⟩
        · exact ⟨0, consts_thOf _ c φ hφ⟩
        · obtain ⟨k, hk⟩ := ih _ (step_of_succR hs c rfl rfl rfl)
          refine ⟨k, ?_, fun y _ => hθ.2 y⟩
          change (cvN q' :: cvN h' :: (els A).map (tapeN c.head a')).map
            (thOf c.head c.tape) ∈ _
          rw [wAtom_tuple _ (thOf_cv _ _) _ _ _ _ c (fun p _ => thOf_xv _ _ p)]
          exact hk)
    refine ⟨K + 1, ?_⟩
    have := derive _ (wW A) K _ hρ (thOf c.head c.tape) hθ hK
    rw [hh1, hh2, head_tuple_c] at this
    exact this

/-- **Correctness of the reduction.** -/
theorem hard_correct : ATMAcceptSpace A ↔ IsYes (hInst A) := by
  rw [atmAcceptSpace_holds_iff]
  have hword : (hInst A).word = wW A := eval_word _
  constructor
  · rintro ⟨hW, hS, c0, ⟨hst, hmin, hinit⟩, hwin⟩
    refine ⟨hInst_bool, ?_⟩
    obtain ⟨k, hk⟩ := complete_W c0 hwin
    have hρ := (mem_rules (x0 A 8) ⟨0, [], constsE A ++ [wInitE c0.state]⟩).mpr
      (Or.inr (Or.inr (Or.inr ⟨_, ⟨hst, hW, hS⟩, rfl⟩)))
    have hθ := thOf_wsubst c0.head c0.tape
    rw [hword] at hθ hk
    refine ⟨k + 1, ?_⟩
    have := derive _ (wW A) k _ hρ (thOf c0.head c0.tape) hθ (fun φ hφ => by
      rcases List.mem_append.mp hφ with hφ | hφ
      · exact atomHolds_mono _ (fun R => stage_mono _ _ (Nat.zero_le k) R) _ _
          (consts_thOf _ c0 φ hφ)
      · simp only [List.mem_singleton] at hφ; subst hφ
        refine ⟨?_, fun y _ => hθ.2 y⟩
        change (cvN c0.state :: mnN A :: (els A).map inN).map (thOf c0.head c0.tape) ∈ _
        rw [mnN_eq hW hmin]
        have hinit' : ∀ p, inN p = cvN (c0.tape p) := fun p => by
          rw [inN_eq hW, ← (initTape_iff hW p (c0.tape p)).mp (hinit p)]
        have e : (cvN c0.state :: cvN c0.head :: (els A).map inN).map (thOf c0.head c0.tape) =
            encC c0 := by
          simp only [List.map_cons, thOf_cv, encC, List.map_map, List.cons.injEq, true_and]
          apply List.map_congr_left; intro p _; simp [Function.comp, hinit', thOf_cv]
        rw [e]; exact hk)
    rw [hword]
    exact this
  · rintro ⟨-, k, hk⟩
    rw [hword] at hk
    induction k with
    | zero => exact absurd hk (stage_zero_empty _ _ _ _)
    | succ k ihk =>
      rcases stage_succ_cases _ _ k _ _ hk with hk | ⟨ρ, hρ, hhead, θ, hθ, hb, ht⟩
      · exact ihk hk
      have hinf : ∀ v, θ v <:+: wW A := hθ.2
      rcases (mem_rules _ ρ).mp hρ with ⟨q, -, rfl⟩ | ⟨q, h, a, q', h', a', -, -, rfl⟩ |
        ⟨q, h, a, -, rfl⟩ | ⟨q0, ⟨hst, hW, hS⟩, rfl⟩
      · change 1 = 0 at hhead; exact absurd hhead (by decide)
      · change 1 = 0 at hhead; exact absurd hhead (by decide)
      · rw [(univ_props (x0 A 8) q h a).1] at hhead
        change 1 = 0 at hhead; exact absurd hhead (by decide)
      · obtain ⟨h0, hm⟩ := exists_minPos hW
        have hc := (consts_holds _ θ hinf).mp (fun φ hφ => hb φ (List.mem_append_left _ hφ))
        have hw := (hb _ (List.mem_append_right _ (List.mem_singleton_self _))).1
        change (cvN q0 :: mnN A :: (els A).map inN).map θ ∈ _ at hw
        rw [mnN_eq hW hm] at hw
        let c0 : Config A := ⟨q0, h0, initVal hW⟩
        have he : (cvN q0 :: cvN h0 :: (els A).map inN).map θ = encC c0 := by
          simp only [List.map_cons, hc, encC, List.map_map, List.cons.injEq, true_and, c0]
          apply List.map_congr_left
          intro p _
          simp [inN_eq hW, hc]
        rw [he] at hw
        refine ⟨hW, hS, c0, ⟨hst, hm, fun p => (initTape_iff hW p _).mpr rfl⟩,
          sound_W k c0 (by rwa [hword])⟩

end Complete

end FCD
