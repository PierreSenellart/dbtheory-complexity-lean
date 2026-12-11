import Proof.Mem.Ker2

/-!
# The kernel as a formula
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Mem

open FirstOrder Language Structure DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}}

structure R1B (L : FirstOrder.Language.{0, 0}) where
  c1 : Fm1 L
  c2 : Fm1 L
  rs : Fm2 L
  hp : Fm3 L
  hcq : Fm2 L
  h1 : Fm2 L
  h2 : Fm2 L

structure R2B (L : FirstOrder.Language.{0, 0}) where
  e1 : Fm2 L
  e2 : Fm2 L
  hn : Fm3 L
  rep : RepB L
  Rho : Fm4 L
  Hp : Fm5 L
  Hc : Fm4 L

structure R3B (L : FirstOrder.Language.{0, 0}) where
  Hn : Fm5 L
  N : Fm6 L
  f00 : Fm2 L
  f01 : Fm3 L
  f10 : Fm2 L
  f11 : Fm3 L

/-- All builders of the kernel. -/
structure KB (L : FirstOrder.Language.{0, 0}) where
  B : IB L
  r1 : R1B L
  r2 : R2B L
  r3 : R3B L

section Real

variable {A : Type} [L.Structure A]

structure R1B.Realizes (K : R1B L) (r : R1 A) : Prop where
  c1 : Re1 K.c1 r.c1
  c2 : Re1 K.c2 r.c2
  rs : Re2 K.rs r.rs
  hp : Re3 K.hp r.hp
  hcq : Re2 K.hcq r.hcq
  h1 : Re2 K.h1 r.h1
  h2 : Re2 K.h2 r.h2

structure R2B.Realizes (K : R2B L) (r : R2 A) : Prop where
  e1 : Re2 K.e1 r.e1
  e2 : Re2 K.e2 r.e2
  hn : Re3 K.hn r.hn
  rep : K.rep.Realizes r.rep
  Rho : Re4 K.Rho fun a b c w => r.Rho (a, b, c) w
  Hp : Re5 K.Hp fun e a b c w => r.Hp e (a, b, c) w
  Hc : Re4 K.Hc fun a b c w => r.Hc (a, b, c) w

structure R3B.Realizes (K : R3B L) (r : Intf.R3' A) : Prop where
  Hn : Re5 K.Hn fun e a b c w => r.Hn e (a, b, c) w
  N : Re6 K.N fun a b c d e g => r.N (a, b, c) (d, e, g)
  f00 : Re2 K.f00 r.F.f00
  f01 : Re3 K.f01 r.F.f01
  f10 : Re2 K.f10 r.F.f10
  f11 : Re3 K.f11 r.F.f11

end Real

def topF : Fm1 L := fun _ => ⊤
def ign2 (f : Fm2 L) : Fm3 L := fun _ p w => f p w
def ign4 (f : Fm4 L) : Fm5 L := fun _ a b c w => f a b c w

namespace KB

variable (K : KB L)

noncomputable def inS0F {β : Type} (hq hc t : β) : L.Formula β :=
  fo%[hq, hc, t] (K.B.ial)⟨hq, t⟩ ∧ (K.r1.c1)⟨t⟩ ∧
    ¬ ∃ a, (K.B.ial)⟨hc, a⟩ ∧ (K.r1.c2)⟨a⟩ ∧ (K.B.hitPF)⟨!(K.r1.rs), a, t⟩

noncomputable def inS1F {β : Type} (hq hc a : β) : L.Formula β :=
  fo%[hq, hc, a] (K.B.ial)⟨hc, a⟩ ∧ (K.r1.c2)⟨a⟩ ∧
    ¬ ∃ t, (K.B.ial)⟨hq, t⟩ ∧ (K.r1.c1)⟨t⟩ ∧ (K.B.hitPF)⟨!(K.r1.rs), a, t⟩

noncomputable def inT0F {β : Type} (hq t : β) : L.Formula β :=
  fo%[hq, t] (K.B.ial)⟨hq, t⟩ ∧ (K.r1.c1)⟨t⟩ ∧
    ¬ ∃ a1, ∃ a2, (K.r2.rep.At)⟨a1, a2⟩ ∧ (K.B.hitRF K.r2.rep)⟨!(K.r2.Rho), a1, a2, t⟩

noncomputable def inT1F {β : Type} (hq a1 a2 : β) : L.Formula β :=
  fo%[hq, a1, a2] (K.r2.rep.At)⟨a1, a2⟩ ∧
    ¬ ∃ t, (K.B.ial)⟨hq, t⟩ ∧ (K.r1.c1)⟨t⟩ ∧ (K.B.hitRF K.r2.rep)⟨!(K.r2.Rho), a1, a2, t⟩

noncomputable def injF {β : Type} (hq hc : β) : L.Formula β :=
  fo%[hq, hc]
  (∀ t, (K.inS0F)⟨hq, hc, t⟩ →
    (∃ t', (K.inT0F)⟨hq, t'⟩ ∧ (K.r3.f00)⟨t, t'⟩) ∨
    (∃ a1, ∃ a2, (K.inT1F)⟨hq, a1, a2⟩ ∧ (K.r3.f01)⟨t, a1, a2⟩)) ∧
  (∀ t, (K.inS1F)⟨hq, hc, t⟩ →
    (∃ t', (K.inT0F)⟨hq, t'⟩ ∧ (K.r3.f10)⟨t, t'⟩) ∨
    (∃ a1, ∃ a2, (K.inT1F)⟨hq, a1, a2⟩ ∧ (K.r3.f11)⟨t, a1, a2⟩)) ∧
  (∀ t, (K.inS0F)⟨hq, hc, t⟩ → (∀ y, ∀ y', (K.r3.f00)⟨t, y⟩ → (K.r3.f00)⟨t, y'⟩ → y ≐ y') ∧
    (∀ y, ∀ a1, ∀ a2, (K.r3.f00)⟨t, y⟩ → ¬ (K.r3.f01)⟨t, a1, a2⟩) ∧
    (∀ a1, ∀ a2, ∀ a1', ∀ a2', (K.r3.f01)⟨t, a1, a2⟩ → (K.r3.f01)⟨t, a1', a2'⟩ →
      a1 ≐ a1' ∧ a2 ≐ a2')) ∧
  (∀ t, (K.inS1F)⟨hq, hc, t⟩ → (∀ y, ∀ y', (K.r3.f10)⟨t, y⟩ → (K.r3.f10)⟨t, y'⟩ → y ≐ y') ∧
    (∀ y, ∀ a1, ∀ a2, (K.r3.f10)⟨t, y⟩ → ¬ (K.r3.f11)⟨t, a1, a2⟩) ∧
    (∀ a1, ∀ a2, ∀ a1', ∀ a2', (K.r3.f11)⟨t, a1, a2⟩ → (K.r3.f11)⟨t, a1', a2'⟩ →
      a1 ≐ a1' ∧ a2 ≐ a2')) ∧
  (∀ t, ∀ t', ∀ y, (K.inS0F)⟨hq, hc, t⟩ → (K.inS0F)⟨hq, hc, t'⟩ → (K.r3.f00)⟨t, y⟩ →
    (K.r3.f00)⟨t', y⟩ → t ≐ t') ∧
  (∀ t, ∀ t', ∀ y, (K.inS1F)⟨hq, hc, t⟩ → (K.inS1F)⟨hq, hc, t'⟩ → (K.r3.f10)⟨t, y⟩ →
    (K.r3.f10)⟨t', y⟩ → t ≐ t') ∧
  (∀ t, ∀ t', ∀ y, (K.inS0F)⟨hq, hc, t⟩ → (K.inS1F)⟨hq, hc, t'⟩ → (K.r3.f00)⟨t, y⟩ →
    ¬ (K.r3.f10)⟨t', y⟩) ∧
  (∀ t, ∀ t', ∀ a1, ∀ a2, (K.inS0F)⟨hq, hc, t⟩ → (K.inS0F)⟨hq, hc, t'⟩ →
    (K.r3.f01)⟨t, a1, a2⟩ → (K.r3.f01)⟨t', a1, a2⟩ → t ≐ t') ∧
  (∀ t, ∀ t', ∀ a1, ∀ a2, (K.inS1F)⟨hq, hc, t⟩ → (K.inS1F)⟨hq, hc, t'⟩ →
    (K.r3.f11)⟨t, a1, a2⟩ → (K.r3.f11)⟨t', a1, a2⟩ → t ≐ t') ∧
  (∀ t, ∀ t', ∀ a1, ∀ a2, (K.inS0F)⟨hq, hc, t⟩ → (K.inS1F)⟨hq, hc, t'⟩ →
    (K.r3.f01)⟨t, a1, a2⟩ → ¬ (K.r3.f11)⟨t', a1, a2⟩)

noncomputable def psiF {β : Type} (hq hc : β) : L.Formula β :=
  fo%[hq, hc]
  (K.B.basePF)⟨hq, hc⟩ ∧
  ((K.B.noDupPF)⟨hq, !(K.r1.c1)⟩ ∧ (K.B.noDupPF)⟨hc, !(K.r1.c2)⟩ ∧
    (K.B.homPF)⟨hq, !(topF), hq, !(K.r1.c1), !(ign2 K.r1.h1), hq⟩ ∧
    (K.B.homPF)⟨hc, !(topF), hc, !(K.r1.c2), !(ign2 K.r1.h2), hq⟩ ∧
    (∀ e, (K.B.ip)⟨e⟩ → (K.B.homPF)⟨hc, !(topF), e, !(topF), !(K.r1.hp), e⟩) ∧
    (K.B.homPF)⟨hc, !(topF), hq, !(topF), !(ign2 K.r1.hcq), hq⟩ ∧
    (K.B.renPF)⟨hq, !(K.r1.rs)⟩ ∧ (K.B.rsAnsPF)⟨hq, hc, !(K.r1.rs)⟩) ∧
  (((K.B.homPF)⟨hq, !(K.r1.c1), hq, !(K.r1.c1), !(ign2 K.r2.e1), hq⟩ →
      (K.B.surjPF)⟨hq, !(K.r1.c1), !(ign2 K.r2.e1), hq⟩) ∧
    ((K.B.homPF)⟨hc, !(K.r1.c2), hc, !(K.r1.c2), !(ign2 K.r2.e2), hq⟩ →
      (K.B.surjPF)⟨hc, !(K.r1.c2), !(ign2 K.r2.e2), hq⟩) ∧
    (∀ e, (K.B.inn)⟨e⟩ → ¬ (K.B.homPF)⟨hc, !(topF), e, !(topF), !(K.r2.hn), e⟩)) ∧
  ((¬ (K.B.repOKF K.r2.rep)⟨hq⟩ ∨
      (∃ e, (K.B.ip)⟨e⟩ ∧ ¬ (K.B.homRF K.r2.rep)⟨hq, e, !(K.r2.Hp), e⟩) ∨
      ¬ (K.B.homRF K.r2.rep)⟨hq, hq, !(ign4 K.r2.Hc), hq⟩ ∨
      ¬ (K.B.renRF K.r2.rep)⟨hq, !(K.r2.Rho)⟩ ∨ ¬ (K.B.rhoAnsRF K.r2.rep)⟨hq, !(K.r2.Rho)⟩) ∨
    ((∃ e, (K.B.inn)⟨e⟩ ∧ (K.B.homRF K.r2.rep)⟨hq, e, !(K.r3.Hn), e⟩) ∨
      ((K.B.homRRF K.r2.rep)⟨hq, !(K.r3.N)⟩ ∧ ¬ (K.B.surjRF K.r2.rep K.r3.N)⟨⟩) ∨
      (K.injF)⟨hq, hc⟩))

variable {K} {A : Type} [L.Structure A] {I : Intf A} {r1 : R1 A} {r2 : R2 A} {r3 : Intf.R3' A}
  (hB : K.B.Realizes I) (h1 : K.r1.Realizes r1) (h2 : K.r2.Realizes r2) (h3 : K.r3.Realizes r3)

theorem re_topF : Re1 (L := L) (A := A) (@topF L) fun _ => True := by
  intro γ v a; simp [topF]

theorem re_ign2 {f : Fm2 L} {P : A → A → Prop} (hf : Re2 (@f) P) :
    Re3 (@ign2 L f) fun _ p w => P p w := by
  intro γ v a b c; exact hf v b c

theorem re_ign4 {f : Fm4 L} {P : A → A → A → A → Prop} (hf : Re4 (@f) P) :
    Re5 (@ign4 L f) fun _ a b c w => P a b c w := by
  intro γ v e a b c w; exact hf v a b c w

include hB h1 h2

theorem realize_inS0F {β : Type} (hq hc t : β) (v : β → A) :
    (K.inS0F hq hc t).Realize v ↔ I.InS0 (v hq) (v hc) r1.c1 r1.c2 r1.rs (v t) := by
  simp only [inS0F, Intf.InS0, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    IB.realize_hitPF hB h1.rs, hB.ial, h1.c1, h1.c2, Sum.elim_inl, Sum.elim_inr,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_inS1F {β : Type} (hq hc a : β) (v : β → A) :
    (K.inS1F hq hc a).Realize v ↔ I.InS1 (v hq) (v hc) r1.c1 r1.c2 r1.rs (v a) := by
  simp only [inS1F, Intf.InS1, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    IB.realize_hitPF hB h1.rs, hB.ial, h1.c1, h1.c2, Sum.elim_inl, Sum.elim_inr,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_inT0F {β : Type} (hq t : β) (v : β → A) :
    (K.inT0F hq t).Realize v ↔ I.InT0 (v hq) r1.c1 r2.rep r2.Rho (v t) := by
  simp only [inT0F, Intf.InT0, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    IB.realize_hitRF hB h2.rep h2.Rho, h2.rep.At, hB.ial, h1.c1, Sum.elim_inl, Sum.elim_inr,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_inT1F {β : Type} (hq a1 a2 : β) (v : β → A) :
    (K.inT1F hq a1 a2).Realize v ↔ I.InT1 (v hq) r1.c1 r2.rep r2.Rho (v a1) (v a2) := by
  simp only [inT1F, Intf.InT1, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    IB.realize_hitRF hB h2.rep h2.Rho, h2.rep.At, hB.ial, h1.c1, Sum.elim_inl, Sum.elim_inr,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

include h3

theorem realize_injF {β : Type} (hq hc : β) (v : β → A) :
    (K.injF hq hc).Realize v ↔ I.InjP (v hq) (v hc) r1.c1 r1.c2 r1.rs r2.rep r2.Rho r3.F := by
  simp only [injF, Intf.InjP, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_imp, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_equal,
    Term.realize_var, realize_inS0F hB h1 h2, realize_inS1F hB h1 h2, realize_inT0F hB h1 h2,
    realize_inT1F hB h1 h2, h3.f00, h3.f01, h3.f10, h3.f11, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_psiF {β : Type} (hq hc : β) (v : β → A) :
    (K.psiF hq hc).Realize v ↔ I.PsiFO (v hq) (v hc) r1 r2 r3 := by
  simp only [psiF, Intf.PsiFO, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_imp, Formula.realize_iAlls, Formula.realize_iExs,
    IB.realize_basePF hB, IB.realize_noDupPF hB h1.c1, IB.realize_noDupPF hB h1.c2,
    IB.realize_homPF (F1 := topF) (F2 := K.r1.c1) (H := ign2 K.r1.h1) (PF1 := (fun _ => True)) (PH := (fun _ p w => r1.h1 p w)) hB re_topF h1.c1
      (re_ign2 h1.h1),
    IB.realize_homPF (F1 := topF) (F2 := K.r1.c2) (H := ign2 K.r1.h2) (PF1 := (fun _ => True)) (PH := (fun _ p w => r1.h2 p w)) hB re_topF h1.c2
      (re_ign2 h1.h2),
    IB.realize_homPF (F1 := topF) (F2 := topF) (H := K.r1.hp) (PF1 := (fun _ => True)) (PF2 := (fun _ => True)) hB re_topF re_topF h1.hp,
    IB.realize_homPF (F1 := topF) (F2 := topF) (H := ign2 K.r1.hcq) (PF1 := (fun _ => True)) (PF2 := (fun _ => True)) (PH := (fun _ p w => r1.hcq p w)) hB re_topF re_topF
      (re_ign2 h1.hcq),
    IB.realize_renPF hB h1.rs, IB.realize_rsAnsPF hB h1.rs,
    IB.realize_homPF (F1 := K.r1.c1) (F2 := K.r1.c1) (H := ign2 K.r2.e1) (PH := (fun _ p w => r2.e1 p w)) hB h1.c1 h1.c1
      (re_ign2 h2.e1),
    IB.realize_surjPF (F := K.r1.c1) (H := ign2 K.r2.e1) (PH := (fun _ p w => r2.e1 p w)) hB h1.c1 (re_ign2 h2.e1),
    IB.realize_homPF (F1 := K.r1.c2) (F2 := K.r1.c2) (H := ign2 K.r2.e2) (PH := (fun _ p w => r2.e2 p w)) hB h1.c2 h1.c2
      (re_ign2 h2.e2),
    IB.realize_surjPF (F := K.r1.c2) (H := ign2 K.r2.e2) (PH := (fun _ p w => r2.e2 p w)) hB h1.c2 (re_ign2 h2.e2),
    IB.realize_homPF (F1 := topF) (F2 := topF) (H := K.r2.hn) (PF1 := (fun _ => True)) (PF2 := (fun _ => True)) hB re_topF re_topF h2.hn,
    IB.realize_repOKF hB h2.rep, IB.realize_homRF hB h2.rep h2.Hp,
    IB.realize_homRF (H := ign4 K.r2.Hc) (PH := fun _ => r2.Hc) hB h2.rep (re_ign4 (f := K.r2.Hc) (P := fun a b c w => r2.Hc (a, b, c) w) h2.Hc),
    IB.realize_renRF hB h2.rep h2.Rho,
    IB.realize_rhoAnsRF hB h2.rep h2.Rho, IB.realize_homRF hB h2.rep h3.Hn,
    IB.realize_homRRF hB h2.rep h3.N, IB.realize_surjRF hB h2.rep h3.N,
    realize_injF hB h1 h2 h3, hB.ip, hB.inn, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

end KB

end Mem
