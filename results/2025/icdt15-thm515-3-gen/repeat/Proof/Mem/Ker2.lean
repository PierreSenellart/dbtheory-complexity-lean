import Proof.Mem.Ker1

/-!
# The kernel as formulas: represented queries and injections
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Mem

open FirstOrder Language Structure DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}}

/-- Builders for the relations of a representation. -/
structure RepB (L : FirstOrder.Language.{0, 0}) where
  At : Fm2 L
  Tm : Fm3 L
  VE : Fm6 L
  Ans : Fm4 L

structure RepB.Realizes (R : RepB L) {A : Type} [L.Structure A] (r : Rep A) : Prop where
  At : Re2 R.At r.At
  Tm : Re3 R.Tm r.Tm
  VE : Re6 R.VE fun a b c d e g => r.VE (a, b, c) (d, e, g)
  Ans : Re4 R.Ans fun t a b c => r.Ans t (a, b, c)

namespace IB

variable (B : IB L) (R : RepB L)

noncomputable def occRF {β : Type} (a b c : β) : L.Formula β :=
  fo%[a, b, c] (R.At)⟨a, b⟩ ∧ ∃ t, (R.Tm)⟨a, b, t⟩ ∧ (B.iarg)⟨t, c⟩

noncomputable def repOKF {β : Type} (hq : β) : L.Formula β :=
  fo%[hq]
  (∀ a1, ∀ a2, (R.At)⟨a1, a2⟩ → ∃ t, (R.Tm)⟨a1, a2, t⟩ ∧ (B.annotF)⟨hq, t⟩) ∧
  (∀ a1, ∀ a2, ∀ t, ∀ t', (R.At)⟨a1, a2⟩ → (R.Tm)⟨a1, a2, t⟩ → (R.Tm)⟨a1, a2, t'⟩ → t ≐ t') ∧
  (∀ a, ∀ b, ∀ c, (B.occRF R)⟨a, b, c⟩ → (R.VE)⟨a, b, c, a, b, c⟩) ∧
  (∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', (B.occRF R)⟨a, b, c⟩ → (B.occRF R)⟨a', b', c'⟩ →
    (R.VE)⟨a, b, c, a', b', c'⟩ → (R.VE)⟨a', b', c', a, b, c⟩) ∧
  (∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', ∀ a'', ∀ b'', ∀ c'', (B.occRF R)⟨a, b, c⟩ →
    (B.occRF R)⟨a', b', c'⟩ → (B.occRF R)⟨a'', b'', c''⟩ → (R.VE)⟨a, b, c, a', b', c'⟩ →
    (R.VE)⟨a', b', c', a'', b'', c''⟩ → (R.VE)⟨a, b, c, a'', b'', c''⟩) ∧
  (∀ t, (B.itl)⟨hq, t⟩ → ∃ a, ∃ b, ∃ c, (B.occRF R)⟨a, b, c⟩ ∧ (R.Ans)⟨t, a, b, c⟩) ∧
  (∀ t, (B.itl)⟨hq, t⟩ → ∀ a, ∀ b, ∀ c, (R.Ans)⟨t, a, b, c⟩ → (B.occRF R)⟨a, b, c⟩) ∧
  (∀ t, (B.itl)⟨hq, t⟩ → ∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', (R.Ans)⟨t, a, b, c⟩ →
    (R.Ans)⟨t, a', b', c'⟩ → (R.VE)⟨a, b, c, a', b', c'⟩) ∧
  (∀ t, ∀ t', (B.itl)⟨hq, t⟩ → (B.itl)⟨hq, t'⟩ → ¬ t ≐ t' → ∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c',
    (R.Ans)⟨t, a, b, c⟩ → (R.Ans)⟨t', a', b', c'⟩ → ¬ (R.VE)⟨a, b, c, a', b', c'⟩) ∧
  (∀ a1, ∀ a2, ∀ a1', ∀ a2', (R.At)⟨a1, a2⟩ → (R.At)⟨a1', a2'⟩ → ¬ (a1 ≐ a1' ∧ a2 ≐ a2') →
    ¬ ∃ t, ∃ t', (R.Tm)⟨a1, a2, t⟩ ∧ (R.Tm)⟨a1', a2', t'⟩ ∧ (B.same)⟨t, t'⟩ ∧ (B.aritEqF)⟨t, t'⟩ ∧
      ∀ b, ∀ b', (B.iarg)⟨t, b⟩ → (B.iarg)⟨t', b'⟩ → (B.aeq)⟨b, b'⟩ → (R.VE)⟨a1, a2, b, a1', a2', b'⟩)

/-- Homomorphisms from the representation to a block; the relation is `H e`. -/
noncomputable def homRF {β : Type} (hq : β) (h2 : β) (H : Fm5 L) (e : β) : L.Formula β :=
  fo%[hq, h2, e]
  (∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', ∀ w, ∀ w', (B.occRF R)⟨a, b, c⟩ → (B.occRF R)⟨a', b', c'⟩ →
    (R.VE)⟨a, b, c, a', b', c'⟩ → (H)⟨e, a, b, c, w⟩ → (H)⟨e, a', b', c', w'⟩ → (B.same)⟨w, w'⟩) ∧
  (∀ a, ∀ b, ∀ c, (B.occRF R)⟨a, b, c⟩ → ∃ w, (H)⟨e, a, b, c, w⟩) ∧
  (∀ a1, ∀ a2, (R.At)⟨a1, a2⟩ → ∃ tm, (R.Tm)⟨a1, a2, tm⟩ ∧ ∃ t, (B.ial)⟨h2, t⟩ ∧
    (B.same)⟨tm, t⟩ ∧ (B.aritEqF)⟨tm, t⟩ ∧ ∀ b, ∀ b', (B.iarg)⟨tm, b⟩ → (B.iarg)⟨t, b'⟩ →
      (B.aeq)⟨b, b'⟩ → ∀ w, (H)⟨e, a1, a2, b, w⟩ → (B.same)⟨w, b'⟩) ∧
  (B.tupEqF)⟨hq, h2⟩ ∧
  (∀ t, ∀ t', (B.itl)⟨hq, t⟩ → (B.itl)⟨h2, t'⟩ → (B.teq)⟨t, t'⟩ → ∀ a, ∀ b, ∀ c,
    (R.Ans)⟨t, a, b, c⟩ → ∀ w, (H)⟨e, a, b, c, w⟩ → (B.same)⟨w, t'⟩)

noncomputable def homRRF {β : Type} (hq : β) (N : Fm6 L) : L.Formula β :=
  fo%[hq]
  (∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', (N)⟨a, b, c, a', b', c'⟩ → (B.occRF R)⟨a', b', c'⟩) ∧
  (∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', ∀ x, ∀ y, ∀ z, ∀ x', ∀ y', ∀ z', (B.occRF R)⟨a, b, c⟩ →
    (B.occRF R)⟨a', b', c'⟩ → (R.VE)⟨a, b, c, a', b', c'⟩ → (N)⟨a, b, c, x, y, z⟩ →
    (N)⟨a', b', c', x', y', z'⟩ → (R.VE)⟨x, y, z, x', y', z'⟩) ∧
  (∀ a, ∀ b, ∀ c, (B.occRF R)⟨a, b, c⟩ → ∃ x, ∃ y, ∃ z, (N)⟨a, b, c, x, y, z⟩) ∧
  (∀ a1, ∀ a2, (R.At)⟨a1, a2⟩ → ∃ tm, (R.Tm)⟨a1, a2, tm⟩ ∧ ∃ a1', ∃ a2', ∃ tm', (R.At)⟨a1', a2'⟩ ∧
    (R.Tm)⟨a1', a2', tm'⟩ ∧ (B.same)⟨tm, tm'⟩ ∧ (B.aritEqF)⟨tm, tm'⟩ ∧
    ∀ b, ∀ b', (B.iarg)⟨tm, b⟩ → (B.iarg)⟨tm', b'⟩ → (B.aeq)⟨b, b'⟩ → ∀ x, ∀ y, ∀ z,
      (N)⟨a1, a2, b, x, y, z⟩ → (R.VE)⟨x, y, z, a1', a2', b'⟩) ∧
  (∀ t, (B.itl)⟨hq, t⟩ → ∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', (R.Ans)⟨t, a, b, c⟩ →
    (R.Ans)⟨t, a', b', c'⟩ → ∀ x, ∀ y, ∀ z, (N)⟨a, b, c, x, y, z⟩ → (R.VE)⟨x, y, z, a', b', c'⟩)

noncomputable def surjRF {β : Type} (N : Fm6 L) : L.Formula β :=
  fo% ∀ x, ∀ y, ∀ z, (B.occRF R)⟨x, y, z⟩ → ∃ a, ∃ b, ∃ c, (B.occRF R)⟨a, b, c⟩ ∧
    ∃ x', ∃ y', ∃ z', (N)⟨a, b, c, x', y', z'⟩ ∧ (R.VE)⟨x', y', z', x, y, z⟩

noncomputable def renRF {β : Type} (hq : β) (Rho : Fm4 L) : L.Formula β :=
  fo%[hq]
  (∀ a, ∀ b, ∀ c, ∀ w, (Rho)⟨a, b, c, w⟩ → (B.occRF R)⟨a, b, c⟩ ∧ (B.qargF)⟨hq, w⟩) ∧
  (∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', ∀ w, ∀ w', (Rho)⟨a, b, c, w⟩ → (Rho)⟨a', b', c', w'⟩ →
    (R.VE)⟨a, b, c, a', b', c'⟩ → (B.same)⟨w, w'⟩) ∧
  (∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', ∀ w, ∀ w', (Rho)⟨a, b, c, w⟩ → (Rho)⟨a', b', c', w'⟩ →
    (B.same)⟨w, w'⟩ → (R.VE)⟨a, b, c, a', b', c'⟩) ∧
  (∀ a, ∀ b, ∀ c, ∀ a', ∀ b', ∀ c', ∀ w, (Rho)⟨a, b, c, w⟩ → (B.occRF R)⟨a', b', c'⟩ →
    (R.VE)⟨a, b, c, a', b', c'⟩ → (Rho)⟨a', b', c', w⟩) ∧
  (∀ a, ∀ b, ∀ c, ∀ w, ∀ w', (Rho)⟨a, b, c, w⟩ → (B.qargF)⟨hq, w'⟩ → (B.same)⟨w, w'⟩ →
    (Rho)⟨a, b, c, w'⟩)

noncomputable def rhoAnsRF {β : Type} (hq : β) (Rho : Fm4 L) : L.Formula β :=
  fo%[hq] ∀ t, (B.itl)⟨hq, t⟩ → ∀ a, ∀ b, ∀ c, (R.Ans)⟨t, a, b, c⟩ → ∃ w, (Rho)⟨a, b, c, w⟩ ∧
    (B.same)⟨w, t⟩

noncomputable def hitRF {β : Type} (Rho : Fm4 L) (a1 a2 t : β) : L.Formula β :=
  fo%[a1, a2, t] ∃ tm, (R.Tm)⟨a1, a2, tm⟩ ∧ (B.same)⟨tm, t⟩ ∧ (B.aritEqF)⟨tm, t⟩ ∧
    ∀ b, ∀ b', (B.iarg)⟨tm, b⟩ → (B.iarg)⟨t, b'⟩ → (B.aeq)⟨b, b'⟩ → ∃ w, (Rho)⟨a1, a2, b, w⟩ ∧
      (B.same)⟨w, b'⟩

variable {B R} {A : Type} [L.Structure A] {I : Intf A} (hB : B.Realizes I) {r : Rep A}
  (hR : R.Realizes r)

include hB hR

theorem realize_occRF {β : Type} (a b c : β) (v : β → A) :
    (B.occRF R a b c).Realize v ↔ I.OccR r (v a, v b, v c) := by
  simp only [occRF, Intf.OccR, Formula.realize_inf, Formula.realize_iExs, hR.At, hR.Tm, hB.iarg,
    Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_repOKF {β : Type} (hq : β) (v : β → A) :
    (B.repOKF R hq).Realize v ↔ I.RepOK (v hq) r := by
  simp only [repOKF, Intf.RepOK, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_not, Formula.realize_equal, Term.realize_var,
    realize_occRF hB hR, realize_annotF hB, realize_aritEqF hB, hR.At, hR.Tm, hR.VE, hR.Ans,
    hB.itl, hB.iarg, hB.aeq, hB.same,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Prod.forall, Prod.exists,
    ne_eq, Prod.mk.injEq]

theorem realize_homRF {H : Fm5 L} {PH : A → Occ A → A → Prop}
    (hH : Re5 (@H) fun e a b c w => PH e (a, b, c) w) {β : Type} (hq h2 e : β) (v : β → A) :
    (B.homRF R hq h2 H e).Realize v ↔ I.HomR (v hq) r (v h2) (PH (v e)) := by
  simp only [homRF, Intf.HomR, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, realize_occRF hB hR, realize_aritEqF hB, realize_tupEqF hB, hR.At, hR.Tm,
    hR.VE, hR.Ans, hB.itl, hB.ial, hB.iarg, hB.aeq, hB.teq, hB.same, hH,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Prod.forall, Prod.exists]

theorem realize_homRRF {N : Fm6 L} {PN : Occ A → Occ A → Prop}
    (hN : Re6 (@N) fun a b c d e g => PN (a, b, c) (d, e, g)) {β : Type} (hq : β) (v : β → A) :
    (B.homRRF R hq N).Realize v ↔ I.HomRR (v hq) r PN := by
  simp only [homRRF, Intf.HomRR, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, realize_occRF hB hR, realize_aritEqF hB, hR.At, hR.Tm,
    hR.VE, hR.Ans, hB.itl, hB.iarg, hB.aeq, hB.same, hN,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Prod.forall, Prod.exists]

theorem realize_surjRF {N : Fm6 L} {PN : Occ A → Occ A → Prop}
    (hN : Re6 (@N) fun a b c d e g => PN (a, b, c) (d, e, g)) {β : Type} (v : β → A) :
    (B.surjRF (β := β) R N).Realize v ↔ I.SurjR r PN := by
  simp only [surjRF, Intf.SurjR, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, realize_occRF hB hR, hR.VE, hN,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Prod.forall, Prod.exists]

theorem realize_renRF {Rho : Fm4 L} {PRho : Occ A → A → Prop}
    (hRho : Re4 (@Rho) fun a b c w => PRho (a, b, c) w) {β : Type} (hq : β) (v : β → A) :
    (B.renRF R hq Rho).Realize v ↔ I.RenR (v hq) r PRho := by
  simp only [renRF, Intf.RenR, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, realize_occRF hB hR, realize_qargF hB, hR.VE, hB.same, hRho,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.cons_zero, Prod.forall]

theorem realize_rhoAnsRF {Rho : Fm4 L} {PRho : Occ A → A → Prop}
    (hRho : Re4 (@Rho) fun a b c w => PRho (a, b, c) w) {β : Type} (hq : β) (v : β → A) :
    (B.rhoAnsRF R hq Rho).Realize v ↔ I.RhoAnsR (v hq) r PRho := by
  simp only [rhoAnsRF, Intf.RhoAnsR, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, hR.Ans, hB.itl, hB.same, hRho,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Prod.forall]

theorem realize_hitRF {Rho : Fm4 L} {PRho : Occ A → A → Prop}
    (hRho : Re4 (@Rho) fun a b c w => PRho (a, b, c) w) {β : Type} (a1 a2 t : β) (v : β → A) :
    (B.hitRF R Rho a1 a2 t).Realize v ↔ I.HitR r PRho (v a1) (v a2) (v t) := by
  simp only [hitRF, Intf.HitR, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, realize_aritEqF hB, hR.Tm, hB.iarg, hB.aeq,
    hB.same, hRho, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

end IB

end Mem
