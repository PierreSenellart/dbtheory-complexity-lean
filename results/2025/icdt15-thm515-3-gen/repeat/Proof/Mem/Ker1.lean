import Proof.Mem.FOS
import DescriptiveComplexity.Syntax

/-!
# The kernel as formulas: generic builders

Formula builders mirroring the first-order shaped conditions of `Mem.Intf`, parametrized by
builders for the interface predicates and for the relation variables.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Mem

open FirstOrder Language Structure DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}}

abbrev Fm1 (L : FirstOrder.Language.{0, 0}) := ∀ {γ : Type}, γ → L.Formula γ
abbrev Fm2 (L : FirstOrder.Language.{0, 0}) := ∀ {γ : Type}, γ → γ → L.Formula γ
abbrev Fm3 (L : FirstOrder.Language.{0, 0}) := ∀ {γ : Type}, γ → γ → γ → L.Formula γ
abbrev Fm4 (L : FirstOrder.Language.{0, 0}) := ∀ {γ : Type}, γ → γ → γ → γ → L.Formula γ
abbrev Fm5 (L : FirstOrder.Language.{0, 0}) := ∀ {γ : Type}, γ → γ → γ → γ → γ → L.Formula γ
abbrev Fm6 (L : FirstOrder.Language.{0, 0}) :=
  ∀ {γ : Type}, γ → γ → γ → γ → γ → γ → L.Formula γ

section Real

variable {A : Type} [L.Structure A]

abbrev Re1 (f : Fm1 L) (P : A → Prop) : Prop := ∀ {γ : Type} (v : γ → A) a, (f a).Realize v ↔ P (v a)
abbrev Re2 (f : Fm2 L) (P : A → A → Prop) : Prop :=
  ∀ {γ : Type} (v : γ → A) a b, (f a b).Realize v ↔ P (v a) (v b)
abbrev Re3 (f : Fm3 L) (P : A → A → A → Prop) : Prop :=
  ∀ {γ : Type} (v : γ → A) a b c, (f a b c).Realize v ↔ P (v a) (v b) (v c)
abbrev Re4 (f : Fm4 L) (P : A → A → A → A → Prop) : Prop :=
  ∀ {γ : Type} (v : γ → A) a b c d, (f a b c d).Realize v ↔ P (v a) (v b) (v c) (v d)
abbrev Re5 (f : Fm5 L) (P : A → A → A → A → A → Prop) : Prop :=
  ∀ {γ : Type} (v : γ → A) a b c d e, (f a b c d e).Realize v ↔ P (v a) (v b) (v c) (v d) (v e)
abbrev Re6 (f : Fm6 L) (P : A → A → A → A → A → A → Prop) : Prop :=
  ∀ {γ : Type} (v : γ → A) a b c d e g,
    (f a b c d e g).Realize v ↔ P (v a) (v b) (v c) (v d) (v e) (v g)

end Real

/-- Builders for the interface predicates. -/
structure IB (L : FirstOrder.Language.{0, 0}) where
  iq : Fm1 L
  ic : Fm1 L
  ip : Fm1 L
  inn : Fm1 L
  itl : Fm2 L
  ial : Fm2 L
  iarg : Fm2 L
  same : Fm2 L
  teq : Fm2 L
  aeq : Fm2 L

/-- The builders realize an interface. -/
structure IB.Realizes (B : IB L) {A : Type} [L.Structure A] (I : Intf A) : Prop where
  iq : Re1 B.iq I.iq
  ic : Re1 B.ic I.ic
  ip : Re1 B.ip I.ip
  inn : Re1 B.inn I.inn
  itl : Re2 B.itl I.itl
  ial : Re2 B.ial I.ial
  iarg : Re2 B.iarg I.iarg
  same : Re2 B.same I.same
  teq : Re2 B.teq I.teq
  aeq : Re2 B.aeq I.aeq

namespace IB

variable (B : IB L)

/-! ### Helpers -/

noncomputable def aritEqF {β : Type} (s t : β) : L.Formula β :=
  fo%[s, t] (∀ b, (B.iarg)⟨s, b⟩ → ∃ b', (B.iarg)⟨t, b'⟩ ∧ (B.aeq)⟨b, b'⟩) ∧
    (∀ b', (B.iarg)⟨t, b'⟩ → ∃ b, (B.iarg)⟨s, b⟩ ∧ (B.aeq)⟨b, b'⟩)

noncomputable def tupEqF {β : Type} (h h' : β) : L.Formula β :=
  fo%[h, h'] (∀ t, (B.itl)⟨h, t⟩ → ∃ t', (B.itl)⟨h', t'⟩ ∧ (B.teq)⟨t, t'⟩) ∧
    (∀ t', (B.itl)⟨h', t'⟩ → ∃ t, (B.itl)⟨h, t⟩ ∧ (B.teq)⟨t, t'⟩)

noncomputable def annotF {β : Type} (hq t : β) : L.Formula β :=
  fo%[hq, t] (B.ial)⟨hq, t⟩ ∨ ∃ e, ((B.ip)⟨e⟩ ∨ (B.inn)⟨e⟩) ∧ (B.ial)⟨e, t⟩

noncomputable def qargF {β : Type} (hq w : β) : L.Formula β :=
  fo%[hq, w] ∃ s, (B.ial)⟨hq, s⟩ ∧ (B.iarg)⟨s, w⟩

variable {B} {A : Type} [L.Structure A] {I : Intf A} (hB : B.Realizes I)

include hB

theorem realize_aritEqF {β : Type} (s t : β) (v : β → A) :
    (B.aritEqF s t).Realize v ↔ I.AritEq (v s) (v t) := by
  simp only [aritEqF, Intf.AritEq, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, hB.iarg, hB.aeq, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_tupEqF {β : Type} (h h' : β) (v : β → A) :
    (B.tupEqF h h').Realize v ↔ I.TupEq (v h) (v h') := by
  simp only [tupEqF, Intf.TupEq, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, hB.itl, hB.teq, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_annotF {β : Type} (hq t : β) (v : β → A) :
    (B.annotF hq t).Realize v ↔ I.Annot (v hq) (v t) := by
  simp only [annotF, Intf.Annot, Formula.realize_inf, Formula.realize_sup, Formula.realize_iExs,
    hB.ial, hB.ip, hB.inn, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_qargF {β : Type} (hq w : β) (v : β → A) :
    (B.qargF hq w).Realize v ↔ I.QArg (v hq) (v w) := by
  simp only [qargF, Intf.QArg, Formula.realize_inf, Formula.realize_iExs,
    hB.ial, hB.iarg, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

/-! ### Positional sides -/

variable (B)

noncomputable def slotPF {β : Type} (h : β) (F : Fm1 L) (p : β) : L.Formula β :=
  fo%[h, p] ∃ s, (B.ial)⟨h, s⟩ ∧ (F)⟨s⟩ ∧ (B.iarg)⟨s, p⟩

noncomputable def relPF {β : Type} (h : β) (F : Fm1 L) (p : β) : L.Formula β :=
  B.slotPF h F p ⊔ B.itl h p

/-- Homomorphisms between block sides; the relation is `H e`. -/
noncomputable def homPF {β : Type} (h1 : β) (F1 : Fm1 L) (h2 : β) (F2 : Fm1 L) (H : Fm3 L)
    (e : β) : L.Formula β :=
  fo%[h1, h2, e]
    (∀ p, ∀ p', ∀ w, ∀ w', (B.relPF)⟨h1, !(@F1), p⟩ → (B.relPF)⟨h1, !(@F1), p'⟩ → (B.same)⟨p, p'⟩ →
      (H)⟨e, p, w⟩ → (H)⟨e, p', w'⟩ → (B.same)⟨w, w'⟩) ∧
    (∀ p, (B.slotPF)⟨h1, !(@F1), p⟩ → ∃ w, (H)⟨e, p, w⟩) ∧
    (∀ p, (B.itl)⟨h1, p⟩ → ∃ w, (H)⟨e, p, w⟩) ∧
    (∀ s, (B.ial)⟨h1, s⟩ → (F1)⟨s⟩ → ∃ t, (B.ial)⟨h2, t⟩ ∧ (F2)⟨t⟩ ∧ (B.same)⟨s, t⟩ ∧
      (B.aritEqF)⟨s, t⟩ ∧
      ∀ b, ∀ b', (B.iarg)⟨s, b⟩ → (B.iarg)⟨t, b'⟩ → (B.aeq)⟨b, b'⟩ → ∀ w, (H)⟨e, b, w⟩ →
        (B.same)⟨w, b'⟩) ∧
    (B.tupEqF)⟨h1, h2⟩ ∧
    (∀ t, ∀ t', (B.itl)⟨h1, t⟩ → (B.itl)⟨h2, t'⟩ → (B.teq)⟨t, t'⟩ → ∀ w, (H)⟨e, t, w⟩ →
      (B.same)⟨w, t'⟩)

noncomputable def surjPF {β : Type} (h : β) (F : Fm1 L) (H : Fm3 L) (e : β) : L.Formula β :=
  fo%[h, e] ∀ w, (B.slotPF)⟨h, !(@F), w⟩ → ∃ s, (B.slotPF)⟨h, !(@F), s⟩ ∧ ∃ w',
    (H)⟨e, s, w'⟩ ∧ (B.same)⟨w', w⟩

noncomputable def noDupPF {β : Type} (h : β) (F : Fm1 L) : L.Formula β :=
  fo%[h] ∀ s, ∀ s', (B.ial)⟨h, s⟩ → (F)⟨s⟩ → (B.ial)⟨h, s'⟩ → (F)⟨s'⟩ → (B.same)⟨s, s'⟩ →
    (B.aritEqF)⟨s, s'⟩ → (∀ b, ∀ b', (B.iarg)⟨s, b⟩ → (B.iarg)⟨s', b'⟩ → (B.aeq)⟨b, b'⟩ →
      (B.same)⟨b, b'⟩) → s ≐ s'

noncomputable def renPF {β : Type} (hq : β) (rs : Fm2 L) : L.Formula β :=
  fo%[hq] (∀ s, ∀ w, (rs)⟨s, w⟩ → (B.qargF)⟨hq, w⟩) ∧
    (∀ s, ∀ s', ∀ w, ∀ w', (rs)⟨s, w⟩ → (rs)⟨s', w'⟩ → (B.same)⟨s, s'⟩ → (B.same)⟨w, w'⟩) ∧
    (∀ s, ∀ s', ∀ w, ∀ w', (rs)⟨s, w⟩ → (rs)⟨s', w'⟩ → (B.same)⟨w, w'⟩ → (B.same)⟨s, s'⟩) ∧
    (∀ s, ∀ s', ∀ w, (rs)⟨s, w⟩ → (B.same)⟨s, s'⟩ → (rs)⟨s', w⟩) ∧
    (∀ s, ∀ w, ∀ w', (rs)⟨s, w⟩ → (B.qargF)⟨hq, w'⟩ → (B.same)⟨w, w'⟩ → (rs)⟨s, w'⟩)

noncomputable def rsAnsPF {β : Type} (hq hc : β) (rs : Fm2 L) : L.Formula β :=
  fo%[hq, hc] (B.tupEqF)⟨hc, hq⟩ ∧ ∀ t, ∀ t', (B.itl)⟨hc, t⟩ → (B.itl)⟨hq, t'⟩ → (B.teq)⟨t, t'⟩ →
    ∃ w, (rs)⟨t, w⟩ ∧ (B.same)⟨w, t'⟩

noncomputable def hitPF {β : Type} (rs : Fm2 L) (a t : β) : L.Formula β :=
  fo%[a, t] (B.same)⟨a, t⟩ ∧ (B.aritEqF)⟨a, t⟩ ∧
    ∀ b, ∀ b', (B.iarg)⟨a, b⟩ → (B.iarg)⟨t, b'⟩ → (B.aeq)⟨b, b'⟩ → ∃ w, (rs)⟨b, w⟩ ∧ (B.same)⟨w, b'⟩

noncomputable def inLPF {β : Type} (hq h : β) : L.Formula β :=
  fo%[hq, h] (B.tupEqF)⟨h, hq⟩ ∧
    (∀ t, ∀ t', (B.itl)⟨h, t⟩ → (B.itl)⟨h, t'⟩ → (B.same)⟨t, t'⟩ → (B.teq)⟨t, t'⟩) ∧
    (∀ t, (B.itl)⟨h, t⟩ → ∃ s, ∃ b, (B.ial)⟨h, s⟩ ∧ (B.iarg)⟨s, b⟩ ∧ (B.same)⟨b, t⟩) ∧
    (∀ s, (B.ial)⟨h, s⟩ → ∃ t, (B.annotF)⟨hq, t⟩ ∧ (B.same)⟨s, t⟩ ∧ (B.aritEqF)⟨s, t⟩)

noncomputable def basePF {β : Type} (hq hc : β) : L.Formula β :=
  fo%[hq, hc] (B.inLPF)⟨hq, hq⟩ ∧
    (∀ s, ∀ s', (B.annotF)⟨hq, s⟩ → (B.annotF)⟨hq, s'⟩ → (B.same)⟨s, s'⟩ → (B.aritEqF)⟨s, s'⟩) ∧
    (∀ e, (B.ip)⟨e⟩ ∨ (B.inn)⟨e⟩ → (B.tupEqF)⟨e, hq⟩) ∧
    (B.inLPF)⟨hq, hc⟩

variable {B}

theorem realize_slotPF {F : Fm1 L} {PF : A → Prop} (hF : Re1 (@F) PF) {β : Type} (h p : β)
    (v : β → A) : (B.slotPF h F p).Realize v ↔ I.SlotP (v h) PF (v p) := by
  unfold Re1 at hF
  simp only [slotPF, Intf.SlotP, Formula.realize_inf, Formula.realize_iExs,
    hB.ial, hB.iarg, hF, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_relPF {F : Fm1 L} {PF : A → Prop} (hF : Re1 (@F) PF) {β : Type} (h p : β)
    (v : β → A) : (B.relPF h F p).Realize v ↔ I.RelP (v h) PF (v p) := by
  simp only [relPF, Intf.RelP, Formula.realize_sup, realize_slotPF hB hF, hB.itl]

theorem realize_homPF {F1 F2 : Fm1 L} {PF1 PF2 : A → Prop} (hF1 : Re1 (@F1) PF1) (hF2 : Re1 (@F2) PF2)
    {H : Fm3 L} {PH : A → A → A → Prop} (hH : Re3 (@H) PH) {β : Type} (h1 h2 e : β) (v : β → A) :
    (B.homPF h1 F1 h2 F2 H e).Realize v ↔ I.HomP (v h1) PF1 (v h2) PF2 (PH (v e)) := by
  simp only [homPF, Intf.HomP, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, realize_relPF hB hF1, realize_slotPF hB hF1,
    realize_aritEqF hB, realize_tupEqF hB, hB.ial, hB.iarg, hB.aeq, hB.itl, hB.teq, hB.same, hF1,
    hF2, hH, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_surjPF {F : Fm1 L} {PF : A → Prop} (hF : Re1 (@F) PF) {H : Fm3 L}
    {PH : A → A → A → Prop} (hH : Re3 (@H) PH) {β : Type} (h e : β) (v : β → A) :
    (B.surjPF h F H e).Realize v ↔ I.SurjP (v h) PF (PH (v e)) := by
  simp only [surjPF, Intf.SurjP, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, realize_slotPF hB hF, hB.same, hH,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_noDupPF {F : Fm1 L} {PF : A → Prop} (hF : Re1 (@F) PF) {β : Type} (h : β)
    (v : β → A) : (B.noDupPF h F).Realize v ↔ I.NoDupP (v h) PF := by
  simp only [noDupPF, Intf.NoDupP, Formula.realize_iAlls, Formula.realize_imp,
    realize_aritEqF hB, hB.ial, hB.iarg, hB.aeq, hB.same, hF, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.cons_zero]

theorem realize_renPF {rs : Fm2 L} {Prs : A → A → Prop} (hrs : Re2 (@rs) Prs) {β : Type} (hq : β)
    (v : β → A) : (B.renPF hq rs).Realize v ↔ I.RenP (v hq) Prs := by
  simp only [renPF, Intf.RenP, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_qargF hB, hB.same, hrs, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero]

theorem realize_rsAnsPF {rs : Fm2 L} {Prs : A → A → Prop} (hrs : Re2 (@rs) Prs) {β : Type}
    (hq hc : β) (v : β → A) : (B.rsAnsPF hq hc rs).Realize v ↔ I.RsAnsP (v hq) (v hc) Prs := by
  simp only [rsAnsPF, Intf.RsAnsP, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, realize_tupEqF hB, hB.itl, hB.teq, hB.same, hrs,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_hitPF {rs : Fm2 L} {Prs : A → A → Prop} (hrs : Re2 (@rs) Prs) {β : Type} (a t : β)
    (v : β → A) : (B.hitPF rs a t).Realize v ↔ I.HitP Prs (v a) (v t) := by
  simp only [hitPF, Intf.HitP, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, realize_aritEqF hB, hB.iarg, hB.aeq, hB.same, hrs,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_inLPF {β : Type} (hq h : β) (v : β → A) :
    (B.inLPF hq h).Realize v ↔ I.InLP (v hq) (v h) := by
  simp only [inLPF, Intf.InLP, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, realize_tupEqF hB, realize_aritEqF hB,
    realize_annotF hB, hB.itl, hB.ial, hB.iarg, hB.teq, hB.same,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_basePF {β : Type} (hq hc : β) (v : β → A) :
    (B.basePF hq hc).Realize v ↔ I.BaseP (v hq) (v hc) := by
  simp only [basePF, Intf.BaseP, Formula.realize_inf, Formula.realize_sup, Formula.realize_iAlls,
    Formula.realize_imp, realize_inLPF hB, realize_tupEqF hB, realize_aritEqF hB,
    realize_annotF hB, hB.ip, hB.inn, hB.same,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]

end IB

end Mem
