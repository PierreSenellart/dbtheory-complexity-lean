import Proof.Kernel3

/-!
# Realization of the certificate formulas
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

namespace Kr

variable {k m : ℕ} {Pm : Type} [DecidableEq Pm]
  {A : Type} [Language.negQuery.Structure A] [Fintype A] {ρ : (blk k).Assignment A}
  (hwf : Spec.WellFormedStr A)
  (sv : Fin m → Pm) (nbv : Pm)
  {eA oA : Option (Fin m) → Option (Fin m) → V Pm → V Pm → V Pm → V Pm → (L' k).Formula (V Pm)}
  {hA : Option (Fin m) → V Pm → V Pm → (L' k).Formula (V Pm)}
  {E O : (Fin m → A) → Pres.Slot m A A → Pres.Slot m A A → Prop}
  {H : (Fin m → A) → A → Option (Fin m) → A → Prop}
  (hE : ∀ c c' x p x' p' (w : V Pm → A), Rz ρ (eA c c' x p x' p') w ↔
    E (fun i => w (.inl (sv i))) (c, w x, w p) (c', w x', w p'))
  (hO : ∀ c c' x p x' p' (w : V Pm → A), Rz ρ (oA c c' x p x' p') w ↔
    O (fun i => w (.inl (sv i))) (c, w x, w p) (c', w x', w p'))
  (hH : ∀ c x x' (w : V Pm → A), Rz ρ (hA c x x') w ↔ H (fun i => w (.inl (sv i))) (w x) c (w x'))

include hE in
theorem rz_cax1 (v : V Pm → A) :
    Rz ρ (cax1F eA) v ↔ ∀ u w : Pres.Slot m A A, (Spec.pres hwf).svalid u →
      (Spec.pres hwf).svalid w → E (fun i => v (.inl (sv i))) u w →
        E (fun i => v (.inl (sv i))) w u := by
  simp only [cax1F, rz_iInf, rz_allN, rz_imp, rz_valid hwf, hE, Function.update_apply,
    reduceCtorEq, if_false, Sum.inr.injEq, Prod.forall, Pres.svalid]
  simp

theorem rz_body (c : Option (Fin m)) (x : V Pm) (w : V Pm → A) :
    Rz ρ (bodyF (k := k) sv c x) w ↔
      (Spec.pres hwf).Body (fun i => w (.inl (sv i))) c (w x) := by
  simp only [bodyF, rz_inf, rz_imp, rz_bool, rz_iInf, rz_not, rz_eq, rz_isPos, Pres.Body,
    decide_eq_true_eq]
  rfl

theorem rz_gen (c c' : Option (Fin m)) {x p x' p' : V Pm} (h1 : x ≠ .inr 30) (h2 : p ≠ .inr 30)
    (h3 : x' ≠ .inr 30) (h4 : p' ≠ .inr 30) (w : V Pm → A) :
    Rz ρ (genF (k := k) sv nbv c c' x p x' p') w ↔
      (Spec.pres hwf).Gen (fun i => w (.inl (sv i))) (w (.inl nbv)) (c, w x, w p)
        (c', w x', w p') := by
  simp only [genF, rz_inf, rz_sup, rz_not, rz_bool, rz_iSup, rz_eq, rz_valid hwf, rz_isVar hwf,
    rz_same hwf h1 h2 h3 h4, decide_eq_true_eq, Pres.Gen, Pres.svalid, Pres.stm]

include hE hO in
theorem rz_cax (v : V Pm → A) :
    Rz ρ (caxF sv nbv eA oA) v ↔ (Spec.pres hwf).CAx (fun i => v (.inl (sv i))) (v (.inl nbv))
      (E fun i => v (.inl (sv i))) (O fun i => v (.inl (sv i))) := by
  simp only [caxF, cax1F, cax2F, cax3F, cax4F, cax5F, cax6F, rz_inf, rz_sup, rz_iInf, rz_iSup,
    rz_allN, rz_exN, rz_imp, rz_not, rz_bool, rz_eq, rz_valid hwf, hE, hO,
    rz_gen hwf sv nbv _ _ (x := .inr 5) (p := .inr 6) (x' := .inr 1) (p' := .inr 2)
      (by simp) (by simp) (by simp) (by simp),
    Function.update_apply, reduceCtorEq, if_false, Sum.inr.injEq, Pres.CAx, Pres.svalid,
    Prod.forall, Prod.exists, Prod.mk.injEq, decide_eq_true_eq]
  simp

include hE in
theorem rz_links (v : V Pm → A) :
    Rz ρ (linksF eA) v ↔ (Spec.pres hwf).Links (E fun i => v (.inl (sv i))) := by
  simp only [linksF, rz_inf, rz_iSup, rz_exN, rz_not, rz_valid hwf, rz_isVar hwf, hE,
    rz_same hwf (x := .inr 1) (p := .inr 2) (x' := .inr 3) (p' := .inr 4)
      (by simp) (by simp) (by simp) (by simp),
    Function.update_apply, reduceCtorEq, if_false, Sum.inr.injEq, Pres.Links, Pres.svalid,
    Pres.stm, Prod.exists]
  simp

include hE in
theorem rz_hibe (v : V Pm → A) :
    Rz ρ (hibeF sv nbv eA) v ↔ (Spec.pres hwf).HIBE (fun i => v (.inl (sv i))) (v (.inl nbv))
      (E fun i => v (.inl (sv i))) := by
  simp only [hibeF, rz_inf, rz_iSup, rz_exN, rz_allN, rz_imp, rz_valid hwf, hE,
    rz_body hwf sv, rz_spa hwf (x := .inr 1) (x' := .inl nbv) (by simp) (by simp),
    Function.update_apply, reduceCtorEq, if_false, Sum.inr.injEq, Pres.HIBE]
  simp

include hE hH in
theorem rz_hom (v : V Pm → A) :
    Rz ρ (homF sv nbv eA hA) v ↔ (Spec.pres hwf).HomE (fun i => v (.inl (sv i))) (v (.inl nbv))
      (E fun i => v (.inl (sv i))) (H fun i => v (.inl (sv i))) := by
  simp only [homF, hom1F, hom2F, hom3F, hom4F, hom5F, rz_inf, rz_iSup, rz_iInf, rz_exN, rz_allN,
    rz_imp, rz_not, rz_valid hwf, rz_isVar hwf, rz_isPos, hE, hH, rz_body hwf sv,
    rz_spa hwf (x := .inr 1) (x' := .inr 2) (by simp) (by simp),
    rz_same hwf (x := .inr 1) (p := .inr 5) (x' := .inr 3) (p' := .inr 6)
      (by simp) (by simp) (by simp) (by simp),
    rz_same hwf (x := .inr 1) (p := .inr 5) (x' := .inl nbv) (p' := .inr 6)
      (by simp) (by simp) (by simp) (by simp),
    Function.update_apply, reduceCtorEq, if_false, Sum.inr.injEq, Pres.HomE]
  simp
  rfl

omit [DecidableEq Pm] in
theorem rz_spa_inl [DecidableEq Pm] (a b : Pm) (v : V Pm → A) :
    Rz ρ (spaF (k := k) (.inl a) (.inl b)) v ↔ (Spec.pres hwf).SPA (v (.inl a)) (v (.inl b)) :=
  rz_spa hwf (by simp) (by simp)

include hE hO hH in
theorem rz_certCrit (v : V Pm → A) :
    Rz ρ (certCritF sv nbv eA oA hA) v ↔
      (Spec.pres hwf).CertCrit (fun i => v (.inl (sv i))) (v (.inl nbv))
        (E fun i => v (.inl (sv i))) (O fun i => v (.inl (sv i)))
        (H fun i => v (.inl (sv i))) := by
  simp only [certCritF, rz_sup, rz_inf, rz_iSup, rz_not, rz_spa_inl hwf,
    rz_cax hwf sv nbv hE hO, rz_links hwf sv hE, rz_hibe hwf sv nbv hE,
    rz_hom hwf sv nbv hE hH, Pres.CertCrit]

end Kr

end Problem
