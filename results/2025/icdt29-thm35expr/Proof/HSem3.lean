import Proof.HSem2

/-!
# Hardness: the pattern equations and the bodies of the rules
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

section Atoms

variable (hq : QsatWf A)
include hq

theorem eqLhs_iff {a v : Out A} {t' : Tag} {s : SelT} (hs : lk eqLhs a.1.1 = some (t', s)) :
    EqLhs a v ↔ v.1 = (t', selC s a.1.2) := by
  rw [out_eqLhs]; exact link_target hs

theorem eqLhs_xv {a v : Out A} {s : SelT} (hs : lk eqLhs a.1.1 = some (tX, s)) {y : A}
    (hy : IsQVar y) (hsel : selC s a.1.2 = c1 y) : EqLhs a v ↔ v = xv y := by
  rw [eqLhs_iff hq hs, hsel]
  exact ⟨fun h => out_ext (h.trans (xv_val hq hy).symm), fun h => h ▸ xv_val hq hy⟩

theorem eqLhs_const {a v : Out A} {t' : Tag} {s : SelT} (hs : lk eqLhs a.1.1 = some (t', s))
    (hsel : selC s a.1.2 = c0) {e : Out A} (he : e.1 = (t', c0)) : EqLhs a v ↔ v = e := by
  rw [eqLhs_iff hq hs, hsel]
  exact ⟨fun h => out_ext (h.trans he.symm), fun h => h ▸ he⟩

/-- The image of a pattern made of one variable. -/
theorem imgA_var {a : Out A} {t' tP : Tag} {sP sV : SelT} {cp : Fin 3 → A} {y : A}
    (ht : a.1.1 = t') (hl : srcs posOf t' = [tP]) (hP : lk posOf tP = some (t', sP))
    (hcp : DomL tP cp)
    (hc : ∀ c, DomL tP c → (a.1.2 = selC sP c ↔ c = cp)) (hV : lk posVar tP = some (tX, sV))
    (hy : IsQVar y) (hsel : selC sV cp = c1 y) (θ : Out A → List ℕ) :
    imgA θ a = θ (xv y) := by
  rw [imgA_single hq θ (posL_single hq ht hl hP hcp hc), imgP]
  have hv : varOf (mkD tP cp) = xv y :=
    posVar_link hq (by rw [mkD_val hcp]; exact hV) (by rw [xv_val hq hy, mkD_val hcp, hsel])
  have hpv : PosVar (mkD tP cp) (xv y) := (out_posVar).mpr (Or.inl ⟨sV,
    by rw [mkD_val hcp, xv_val hq hy]; exact hV, by rw [xv_val hq hy, mkD_val hcp, hsel]⟩)
  rw [if_pos ⟨xv y, hpv⟩, hv]

/-- The image of a pattern made of the terminal `0`. -/
theorem imgA_zero {a : Out A} {t' tP : Tag} {sP : SelT} {cp : Fin 3 → A}
    (ht : a.1.1 = t') (hl : srcs posOf t' = [tP]) (hP : lk posOf tP = some (t', sP))
    (hcp : DomL tP cp)
    (hc : ∀ c, DomL tP c → (a.1.2 = selC sP c ↔ c = cp)) (hV : lk posVar tP = none)
    (h1 : tP ≠ tPN0) (h2 : tP ≠ tPN1) (hs : sortT tP = 8) (θ : Out A → List ℕ) :
    imgA θ a = [0] := by
  rw [imgA_single hq θ (posL_single hq ht hl hP hcp hc), imgP]
  have hval := mkD_val hcp
  rw [if_neg (noVar_of hq (by rw [hval]; exact hV) (by rw [hval]; exact h1)
    (by rw [hval]; exact h2)), cntA_units_pos hq (by rw [hval]; exact hs)]

end Atoms

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem derivedA_iff {X : Type} [Language.fcProgram.Structure X] [Fintype X] [Nonempty X]
    {w : List ℕ} {s : X} {t : List (List ℕ)} :
    DerivedA w s t ↔ ∃ (r : X) (θ : X → List ℕ), IsRule r ∧ HeadSym r s ∧
      (∀ u, IsUniv u → θ u = w) ∧ (∀ v, θ v <:+: w) ∧
      (∀ a, InBody a r → IsEqAtom a → ∀ x, EqLhs a x → θ x = imgA θ a) ∧
      (∀ a, InBody a r → IsRelAtom a → ∀ s', AtomSym a s' → DerivedA w s' (argT θ a)) ∧
      t = argT θ r := by
  constructor
  · intro h
    cases h with
    | mk r s hr hs θ hu hf heq hrel => exact ⟨r, θ, hr, hs, hu, hf, heq, hrel, rfl⟩
  · rintro ⟨r, θ, hr, hs, hu, hf, heq, hrel, rfl⟩
    exact DerivedA.mk r s hr hs θ hu hf heq hrel

theorem hc_c0 {tP : Tag} (h : arT tP = 0) :
    ∀ c : Fin 3 → A, DomL tP c → ((c0 : Fin 3 → A) = selC sN c ↔ c = c0) := fun c hc => by
  rw [selC_sN]; exact ⟨fun _ => eq_c0 hc.2.2 h, fun _ => rfl⟩
theorem hc_c1 {tP : Tag} (h : arT tP = 1) {x : A} :
    ∀ c : Fin 3 → A, DomL tP c → (c1 x = selC s0 c ↔ c = c1 x) := fun c hc => by
  rw [selC_s0]
  exact ⟨fun he => (eq_c1 hc.2.2 h).trans (by rw [← c1_inj he]), fun he => by rw [he]; rfl⟩
theorem hc_c2 {tP : Tag} (h : arT tP = 2) {x y : A} :
    ∀ c : Fin 3 → A, DomL tP c → (c2 x y = selC s01 c ↔ c = c2 x y) := fun c hc => by
  rw [selC_s01]
  exact ⟨fun he => (eq_c2 hc.2.2 h).trans (by rw [← (c2_inj he).1, ← (c2_inj he).2]),
    fun he => by rw [he]; rfl⟩
theorem hc_c3 {tP : Tag} {x y z : A} :
    ∀ c : Fin 3 → A, DomL tP c → (c3 x y z = selC s012 c ↔ c = c3 x y z) := fun c hc => by
  rw [selC_s012]
  exact ⟨fun he => (eq_c3 c).trans (by
      rw [← (c3_inj he).1, ← (c3_inj he).2.1, ← (c3_inj he).2.2]), fun he => by rw [he]; rfl⟩

/-- The symbol `K_c`. -/
noncomputable def kv (c : A) : Out A := mkD tK (c1 c)
/-- The symbol `M`. -/
noncomputable def mv : Out A := mkD tM c0
/-- The symbol `S_x`. -/
noncomputable def sv (x : A) : Out A := mkD tS (c1 x)
/-- The symbol `Ans`. -/
noncomputable def av : Out A := mkD tAns c0

/-- What `K_c` means. -/
def KSem (c : A) (t : List (List ℕ)) : Prop :=
  ∃ τ : A → Prop, t = tup τ ∧ ∃ x, IsQVar x ∧ ((PosIn c x ∧ τ x) ∨ (NegIn c x ∧ ¬ τ x))

section K

variable (hq : QsatWf A)
include hq

theorem kv_val {c : A} (hc : IsCl c) : (kv c).1 = (tK, c1 c) := mkD_val (dom1 hq rfl hc)
theorem mv_val : (mv : Out A).1 = (tM, c0) := mkD_val (dom0 hq tM trivial)
theorem sv_val {x : A} (hx : IsQVar x) : (sv x).1 = (tS, c1 x) := mkD_val (dom1 hq rfl hx)
theorem av_val : (av : Out A).1 = (tAns, c0) := mkD_val (dom0 hq tAns trivial)

theorem K_fwd {c : A} (hc : IsCl c) {t : List (List ℕ)} (h : DerivedA [0] (kv c) t) :
    KSem c t := by
  obtain ⟨r, θ, hr, hhs, hu, hf, heq, hrel, rfl⟩ := derivedA_iff.mp h
  obtain ⟨s, hm, hs, he⟩ := link_cases ((out_headSym).mp hhs)
  rw [kv_val hq hc] at hm hs he
  change r.1.1 ∈ srcs headSym tK at hm
  rw [show srcs headSym tK = [tRL, tRN] by decide] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hd := r.2
  rcases hm with hrt | hrt
  · rw [hrt] at hs hd
    simp only [lk, Option.some.injEq, Prod.mk.injEq, true_and] at hs
    subst hs
    change c1 c = selC s0 r.1.2 at he
    rw [selC_s0] at he
    have hr1 : r.1 = (tRL, c2 c (r.1.2 1)) :=
      Prod.ext hrt ((eq_c2 hd.2.2 rfl).trans (by rw [← c1_inj he]))
    have hv := hd.2.1
    rw [hr1] at hv
    have hlp : (mkD tLp (c2 c (r.1.2 1))).1 = (tLp, c2 c (r.1.2 1)) := mkD_val (dom2 hq rfl hv)
    have hin : InBody (mkD tLp (c2 c (r.1.2 1))) r :=
      (out_inBody).mpr (link_of (by rw [hlp, hr1]; try rfl) (by rw [hlp, hr1, selC_s01]; try rfl))
    have h0 := heq _ hin (by rw [out_isEqAtom, hlp]; try rfl) (xv (r.1.2 1))
      ((eqLhs_xv hq (by rw [hlp]; try rfl) hv.2.1 (by rw [hlp, selC_s1]; try rfl)).mpr rfl)
    rw [imgA_zero hq (tP := tPLp) (sP := s01) (cp := c2 c (r.1.2 1)) (by rw [hlp]) (by decide)
      rfl (dom2 hq rfl hv) (by rw [hlp]; exact hc_c2 rfl) rfl (by decide)
      (by decide) rfl] at h0
    exact ⟨valOf θ, by rw [argT_RL hq θ hr1, vals_eq_tup hf], r.1.2 1, hv.2.1,
      Or.inl ⟨hv.2.2, h0⟩⟩
  · rw [hrt] at hs hd
    simp only [lk, Option.some.injEq, Prod.mk.injEq, true_and] at hs
    subst hs
    change c1 c = selC s0 r.1.2 at he
    rw [selC_s0] at he
    have hr1 : r.1 = (tRN, c2 c (r.1.2 1)) :=
      Prod.ext hrt ((eq_c2 hd.2.2 rfl).trans (by rw [← c1_inj he]))
    have hv := hd.2.1
    rw [hr1] at hv
    have hln : (mkD tLn (c2 c (r.1.2 1))).1 = (tLn, c2 c (r.1.2 1)) := mkD_val (dom2 hq rfl hv)
    have hin : InBody (mkD tLn (c2 c (r.1.2 1))) r :=
      (out_inBody).mpr (link_of (by rw [hln, hr1]; try rfl) (by rw [hln, hr1, selC_s01]; try rfl))
    have h0 := heq _ hin (by rw [out_isEqAtom, hln]; try rfl) (xv (r.1.2 1))
      ((eqLhs_xv hq (by rw [hln]; try rfl) hv.2.1 (by rw [hln, selC_s1]; try rfl)).mpr rfl)
    rw [imgA_nil hq θ (posL_nil hq (t' := tLn) (by rw [hln]) (by decide))] at h0
    exact ⟨valOf θ, by rw [argT_RN hq θ hr1, vals_eq_tup hf], r.1.2 1, hv.2.1,
      Or.inr ⟨hv.2.2, by simp [valOf, h0]⟩⟩

end K

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

section Bodies

variable (hq : QsatWf A)
include hq

theorem body_RL {r a : Out A} {c x : A} (hr : r.1 = (tRL, c2 c x)) (ha : InBody a r) :
    a.1 = (tLp, c2 c x) ∨ ∃ y, IsQVar y ∧ a.1 = (tXL, c3 c x y) := by
  obtain ⟨s, hm, hs, he⟩ := link_cases ((out_inBody).mp ha)
  rw [hr] at hm hs he
  change a.1.1 ∈ srcs inBody tRL at hm
  rw [show srcs inBody tRL = [tLp, tXL] by decide] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hd := a.2
  rcases hm with h | h <;> rw [h] at hs hd <;>
    simp only [lk, Option.some.injEq, Prod.mk.injEq, true_and] at hs <;> subst hs
  · left; exact Prod.ext h ((hc_c2 rfl _ hd).mp he)
  · right
    change c2 c x = selC s01 a.1.2 at he
    rw [selC_s01] at he
    refine ⟨a.1.2 2, hd.2.1.2, Prod.ext h ((eq_c3 _).trans ?_)⟩
    rw [← (c2_inj he).1, ← (c2_inj he).2]

theorem body_RN {r a : Out A} {c x : A} (hr : r.1 = (tRN, c2 c x)) (ha : InBody a r) :
    a.1 = (tLn, c2 c x) ∨ ∃ y, IsQVar y ∧ a.1 = (tXN, c3 c x y) := by
  obtain ⟨s, hm, hs, he⟩ := link_cases ((out_inBody).mp ha)
  rw [hr] at hm hs he
  change a.1.1 ∈ srcs inBody tRN at hm
  rw [show srcs inBody tRN = [tLn, tXN] by decide] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hd := a.2
  rcases hm with h | h <;> rw [h] at hs hd <;>
    simp only [lk, Option.some.injEq, Prod.mk.injEq, true_and] at hs <;> subst hs
  · left; exact Prod.ext h ((hc_c2 rfl _ hd).mp he)
  · right
    change c2 c x = selC s01 a.1.2 at he
    rw [selC_s01] at he
    refine ⟨a.1.2 2, hd.2.1.2, Prod.ext h ((eq_c3 _).trans ?_)⟩
    rw [← (c2_inj he).1, ← (c2_inj he).2]

theorem body_RM {r a : Out A} (hr : r.1 = (tRM, c0)) (ha : InBody a r) :
    (∃ y, IsQVar y ∧ a.1 = (tXM, c1 y)) ∨ a.1 = (tUU, c0) ∨ ∃ c, IsCl c ∧ a.1 = (tKA, c1 c) := by
  obtain ⟨s, hm, hs, he⟩ := link_cases ((out_inBody).mp ha)
  rw [hr] at hm hs he
  change a.1.1 ∈ srcs inBody tRM at hm
  rw [show srcs inBody tRM = [tXM, tUU, tKA] by decide] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hd := a.2
  rcases hm with h | h | h <;> rw [h] at hs hd <;>
    simp only [lk, Option.some.injEq, Prod.mk.injEq, true_and] at hs <;> subst hs
  · exact Or.inl ⟨a.1.2 0, hd.2.1, Prod.ext h (eq_c1 hd.2.2 rfl)⟩
  · exact Or.inr (Or.inl (Prod.ext h (eq_c0 hd.2.2 rfl)))
  · exact Or.inr (Or.inr ⟨a.1.2 0, hd.2.1, Prod.ext h (eq_c1 hd.2.2 rfl)⟩)

theorem body_RS {r a : Out A} {x : A} (hr : r.1 = (tRS, c1 x)) (ha : InBody a r) :
    a.1 = (tE0, c1 x) ∨ a.1 = (tE1, c1 x) ∨ a.1 = (tXX, c1 x) ∨ a.1 = (tN0, c1 x) ∨
      a.1 = (tN1, c1 x) := by
  obtain ⟨s, hm, hs, he⟩ := link_cases ((out_inBody).mp ha)
  rw [hr] at hm hs he
  change a.1.1 ∈ srcs inBody tRS at hm
  rw [show srcs inBody tRS = [tE0, tE1, tXX, tN0, tN1] by decide] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hd := a.2
  rcases hm with h | h | h | h | h <;> rw [h] at hs hd <;>
    simp only [lk, Option.some.injEq, Prod.mk.injEq, true_and] at hs <;> subst hs
  · exact Or.inl (Prod.ext h ((hc_c1 rfl _ hd).mp he))
  · exact Or.inr (Or.inl (Prod.ext h ((hc_c1 rfl _ hd).mp he)))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext h ((hc_c1 rfl _ hd).mp he))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext h ((hc_c1 rfl _ hd).mp he)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext h ((hc_c1 rfl _ hd).mp he)))))

theorem body_RAns {r a : Out A} (hr : r.1 = (tRAns, c0)) (ha : InBody a r) :
    a.1 = (tA1, c0) := by
  obtain ⟨s, hm, hs, he⟩ := link_cases ((out_inBody).mp ha)
  rw [hr] at hm hs he
  change a.1.1 ∈ srcs inBody tRAns at hm
  rw [show srcs inBody tRAns = [tA1] by decide] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hd := a.2
  rw [hm] at hd
  exact Prod.ext hm (eq_c0 hd.2.2 rfl)

/-! #### The pattern equations -/

theorem eqc_Lp {a : Out A} {c x : A} (ha : a.1 = (tLp, c2 c x)) (θ : Out A → List ℕ) :
    (∀ v, EqLhs a v → θ v = imgA θ a) ↔ θ (xv x) = [0] := by
  have hv : vcond tLp (c2 c x) := by have := a.2.2.1; rw [ha] at this; exact this
  rw [imgA_zero hq (tP := tPLp) (sP := s01) (cp := c2 c x) (by rw [ha]) (by decide) rfl
    (dom2 hq rfl hv) (by rw [ha]; exact hc_c2 rfl) rfl (by decide) (by decide) rfl]
  have := fun v => eqLhs_xv hq (a := a) (v := v) (by rw [ha]; try rfl) hv.2.1
    (by rw [ha, selC_s1]; try rfl)
  exact ⟨fun h => h _ ((this _).mpr rfl), fun h v hv' => by rw [(this v).mp hv']; exact h⟩

theorem eqc_Ln {a : Out A} {c x : A} (ha : a.1 = (tLn, c2 c x)) (θ : Out A → List ℕ) :
    (∀ v, EqLhs a v → θ v = imgA θ a) ↔ θ (xv x) = [] := by
  have hv : vcond tLn (c2 c x) := by have := a.2.2.1; rw [ha] at this; exact this
  rw [imgA_nil hq θ (posL_nil hq (t' := tLn) (by rw [ha]) (by decide))]
  have := fun v => eqLhs_xv hq (a := a) (v := v) (by rw [ha]; try rfl) hv.2.1
    (by rw [ha, selC_s1]; try rfl)
  exact ⟨fun h => h _ ((this _).mpr rfl), fun h v hv' => by rw [(this v).mp hv']; exact h⟩

theorem eqc_XL {a : Out A} {c x y : A} (ha : a.1 = (tXL, c3 c x y)) (θ : Out A → List ℕ) :
    ∀ v, EqLhs a v → θ v = imgA θ a := by
  have hv : vcond tXL (c3 c x y) := by have := a.2.2.1; rw [ha] at this; exact this
  rw [imgA_var hq (tP := tPXL) (sP := s012) (sV := s2) (cp := c3 c x y) (y := y) (by rw [ha])
    (by decide) rfl (dom3 hq rfl hv) (by rw [ha]; exact hc_c3) rfl hv.2
    (by rw [selC_s2]; try rfl)]
  intro v hv'
  rw [(eqLhs_xv hq (a := a) (v := v) (by rw [ha]; try rfl) hv.2
    (by rw [ha, selC_s2]; try rfl)).mp hv']
  all_goals rfl

theorem eqc_XN {a : Out A} {c x y : A} (ha : a.1 = (tXN, c3 c x y)) (θ : Out A → List ℕ) :
    ∀ v, EqLhs a v → θ v = imgA θ a := by
  have hv : vcond tXN (c3 c x y) := by have := a.2.2.1; rw [ha] at this; exact this
  rw [imgA_var hq (tP := tPXN) (sP := s012) (sV := s2) (cp := c3 c x y) (y := y) (by rw [ha])
    (by decide) rfl (dom3 hq rfl hv) (by rw [ha]; exact hc_c3) rfl hv.2
    (by rw [selC_s2]; try rfl)]
  intro v hv'
  rw [(eqLhs_xv hq (a := a) (v := v) (by rw [ha]; try rfl) hv.2
    (by rw [ha, selC_s2]; try rfl)).mp hv']
  all_goals rfl

theorem eqc_XM {a : Out A} {y : A} (ha : a.1 = (tXM, c1 y)) (θ : Out A → List ℕ) :
    ∀ v, EqLhs a v → θ v = imgA θ a := by
  have hv : vcond tXM (c1 y) := by have := a.2.2.1; rw [ha] at this; exact this
  rw [imgA_var hq (tP := tPXM) (sP := s0) (sV := s0) (cp := c1 y) (y := y) (by rw [ha])
    (by decide) rfl (dom1 hq rfl hv) (by rw [ha]; exact hc_c1 rfl) rfl hv
    (by rw [selC_s0]; try rfl)]
  intro v hv'
  rw [(eqLhs_xv hq (a := a) (v := v) (by rw [ha]; try rfl) hv
    (by rw [ha, selC_s0]; try rfl)).mp hv']
  all_goals rfl

theorem eqc_XX {a : Out A} {x : A} (ha : a.1 = (tXX, c1 x)) (θ : Out A → List ℕ) :
    ∀ v, EqLhs a v → θ v = imgA θ a := by
  have hv : vcond tXX (c1 x) := by have := a.2.2.1; rw [ha] at this; exact this
  rw [imgA_var hq (tP := tPXX) (sP := s0) (sV := s0) (cp := c1 x) (y := x) (by rw [ha])
    (by decide) rfl (dom1 hq rfl hv) (by rw [ha]; exact hc_c1 rfl) rfl hv
    (by rw [selC_s0]; try rfl)]
  intro v hv'
  rw [(eqLhs_xv hq (a := a) (v := v) (by rw [ha]; try rfl) hv
    (by rw [ha, selC_s0]; try rfl)).mp hv']
  all_goals rfl

theorem eqc_UU {a : Out A} (ha : a.1 = (tUU, c0)) (θ : Out A → List ℕ) :
    ∀ v, EqLhs a v → θ v = imgA θ a := by
  have hd : DomL tPUU (c0 : Fin 3 → A) := dom0 hq tPUU trivial
  rw [imgA_single hq θ (posL_single hq (tP := tPUU) (sP := sN) (cp := c0) (by rw [ha])
    (by decide) rfl hd (by rw [ha]; exact hc_c0 rfl)), imgP]
  have hpv : PosVar (mkD tPUU c0) uv := (out_posVar).mpr (Or.inl ⟨sN,
    by rw [mkD_val hd, uv_val hq]; try rfl, by rw [uv_val hq, mkD_val hd, selC_sN]⟩)
  rw [if_pos ⟨uv, hpv⟩, varOf_eq hq ((out_posVar).mp hpv)]
  intro v hv'
  rw [(eqLhs_const hq (a := a) (v := v) (by rw [ha]; try rfl) (by rw [ha, selC_sN])
    (uv_val hq)).mp hv']

theorem eqc_E0 {a : Out A} {x : A} (ha : a.1 = (tE0, c1 x)) (θ : Out A → List ℕ) :
    (∀ v, EqLhs a v → θ v = imgA θ a) ↔ θ y0v = [] := by
  rw [imgA_nil hq θ (posL_nil hq (t' := tE0) (by rw [ha]) (by decide))]
  have := fun v => eqLhs_const hq (a := a) (v := v) (by rw [ha]; try rfl)
    (by rw [ha, selC_sN]) (y0v_val hq)
  exact ⟨fun h => h _ ((this _).mpr rfl), fun h v hv' => by rw [(this v).mp hv']; exact h⟩

theorem eqc_E1 {a : Out A} {x : A} (ha : a.1 = (tE1, c1 x)) (θ : Out A → List ℕ) :
    (∀ v, EqLhs a v → θ v = imgA θ a) ↔ θ y1v = [0] := by
  have hv : vcond tE1 (c1 x) := by have := a.2.2.1; rw [ha] at this; exact this
  rw [imgA_zero hq (tP := tPE1) (sP := s0) (cp := c1 x) (by rw [ha]) (by decide) rfl
    (dom1 hq rfl hv) (by rw [ha]; exact hc_c1 rfl) rfl (by decide) (by decide) rfl]
  have := fun v => eqLhs_const hq (a := a) (v := v) (by rw [ha]; try rfl)
    (by rw [ha, selC_sN]) (y1v_val hq)
  exact ⟨fun h => h _ ((this _).mpr rfl), fun h v hv' => by rw [(this v).mp hv']; exact h⟩

end Bodies

end FCProof
