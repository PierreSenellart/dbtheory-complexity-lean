import Proof.Mem.Blocks

/-!
# The interface as formulas over the string, and the kernel sentence
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Mem

open FirstOrder Language Structure DescriptiveComplexity Spec

/-! ### Atoms and segments -/

def ltK : Lk.Relations 2 := Sum.inl ltSym
def tkK (t : Tok) : Lk.Relations 1 := Sum.inl (tokSym t)

noncomputable def ltF : Fm2 Lk := rf2 ltK
noncomputable def tkF (t : Tok) : Fm1 Lk := rf1 (tkK t)

noncomputable def clsF (P : Tok → Bool) : Fm1 Lk :=
  fun a => Formula.iSup fun u : {t : Tok // P t = true} => tkF u.1 a

noncomputable def segF (P : Tok → Bool) : Fm2 Lk := fun z h =>
  fo%[z, h] ∀ r, (((ltF)⟨z, r⟩ ∧ ((ltF)⟨r, h⟩ ∨ r ≐ h)) ∨ ((ltF)⟨h, r⟩ ∧ ((ltF)⟨r, z⟩ ∨ r ≐ z))) →
    ¬ (clsF P)⟨r⟩

def hdSym (t : Tok) : Bool := isHd t || isSymLd t
def hdLd (t : Tok) : Bool := isHd t || isLd t

/-! ### The interface -/

noncomputable def iqF : Fm1 Lk := fun h => fo%[h] ∀ z, ¬ (ltF)⟨z, h⟩
noncomputable def icF : Fm1 Lk := fun h =>
  fo%[h] (tkF (.head .cand))⟨h⟩ ∧ ∀ z, (ltF)⟨z, h⟩ → ¬ (tkF (.head .cand))⟨z⟩
noncomputable def ipF : Fm1 Lk := tkF (.head .pos)
noncomputable def innF : Fm1 Lk := tkF (.head .neg)
noncomputable def itlF : Fm2 Lk := fun h t => fo%[h, t] (clsF isTupLd)⟨t⟩ ∧ (segF isHd)⟨t, h⟩
noncomputable def ialF : Fm2 Lk := fun h s => fo%[h, s] (clsF isSymLd)⟨s⟩ ∧ (segF isHd)⟨s, h⟩
noncomputable def iargF : Fm2 Lk := fun s b => fo%[s, b] (clsF isArgLd)⟨b⟩ ∧ (segF hdSym)⟨b, s⟩
noncomputable def memNF : Fm2 Lk := fun p z => segF hdLd z p

noncomputable def MF : Fm2 Lk := rf2 (sy1 .M)
noncomputable def TMF : Fm2 Lk := rf2 (sy1 .TM)
noncomputable def AMF : Fm2 Lk := rf2 (sy1 .AM)

noncomputable def sameF : Fm2 Lk := fun p q =>
  fo%[p, q] (∀ z, (memNF)⟨p, z⟩ → ∃ z', (memNF)⟨q, z'⟩ ∧ (MF)⟨z, z'⟩) ∧
    (∀ z', (memNF)⟨q, z'⟩ → ∃ z, (memNF)⟨p, z⟩ ∧ (MF)⟨z, z'⟩) ∧
    (∀ z, ∀ z', (memNF)⟨p, z⟩ → (memNF)⟨q, z'⟩ → (MF)⟨z, z'⟩ →
      ((clsF bitOf)⟨z⟩ ↔ (clsF bitOf)⟨z'⟩))

noncomputable def teqF : Fm2 Lk := fun t t' =>
  fo%[t, t'] ((clsF isTupLd)⟨t⟩ ∧ (clsF isTupLd)⟨t'⟩ ∧ (TMF)⟨t, t'⟩) ∨
    (¬ (clsF isTupLd)⟨t⟩ ∧ ¬ (clsF isTupLd)⟨t'⟩)

noncomputable def aeqF : Fm2 Lk := fun t t' =>
  fo%[t, t'] ((clsF isArgLd)⟨t⟩ ∧ (clsF isArgLd)⟨t'⟩ ∧ (AMF)⟨t, t'⟩) ∨
    (¬ (clsF isArgLd)⟨t⟩ ∧ ¬ (clsF isArgLd)⟨t'⟩)

noncomputable def IBk : IB Lk := ⟨iqF, icF, ipF, innF, itlF, ialF, iargF, sameF, teqF, aeqF⟩

/-- The conditions of an order-isomorphism certificate. -/
noncomputable def isoF (X Y R : Fm2 Lk) : Fm2 Lk := fun p q =>
  fo%[p, q]
  (∀ a, ∀ a', ∀ b, ∀ b', (X)⟨p, a⟩ → (X)⟨p, a'⟩ → (Y)⟨q, b⟩ → (Y)⟨q, b'⟩ → (R)⟨a, b⟩ →
    (R)⟨a', b'⟩ → ((ltF)⟨a, a'⟩ ↔ (ltF)⟨b, b'⟩)) ∧
  (∀ a, ∀ b, (X)⟨p, a⟩ → (Y)⟨q, b⟩ → (R)⟨a, b⟩ → ∀ a', (X)⟨p, a'⟩ → (ltF)⟨a', a⟩ →
    ∃ b', (Y)⟨q, b'⟩ ∧ (R)⟨a', b'⟩) ∧
  (∀ a, ∀ b, (X)⟨p, a⟩ → (Y)⟨q, b⟩ → (R)⟨a, b⟩ → ∀ b', (Y)⟨q, b'⟩ → (ltF)⟨b', b⟩ →
    ∃ a', (X)⟨p, a'⟩ ∧ (R)⟨a', b'⟩) ∧
  ((∀ a, (X)⟨p, a⟩ → ∃ b, (Y)⟨q, b⟩ ∧ (R)⟨a, b⟩) ∨ (∀ b, (Y)⟨q, b⟩ → ∃ a, (X)⟨p, a⟩ ∧ (R)⟨a, b⟩))

noncomputable def certF {β : Type} : Lk.Formula β :=
  fo% (∀ p, ∀ q, (isoF memNF memNF MF)⟨p, q⟩) ∧ (∀ h, ∀ h', (isoF itlF itlF TMF)⟨h, h'⟩) ∧
    (∀ s, ∀ s', (isoF iargF iargF AMF)⟨s, s'⟩)

noncomputable def kbK : KB Lk := ⟨IBk, r1B, r2B, r3B⟩

/-- **The kernel.** -/
noncomputable def kerF {β : Type} : Lk.Formula β :=
  fo% ∃ hq, ∃ hc, (iqF)⟨hq⟩ ∧ (icF)⟨hc⟩ ∧ (certF)⟨⟩ ∧ (kbK.psiF)⟨hq, hc⟩

/-! ### Realization on encodings -/

section Real

variable {x : Problem.Instance} [Lk.Structure (encoding.Univ x)]
  (hL : ∀ {n} (r : Spec.L.Relations n) (v : Fin n → encoding.Univ x),
    RelMap (L := Lk) (Sum.inl r : Lk.Relations n) v ↔ RelMap (L := Spec.L) r v)

include hL

theorem re_ltF : Re2 (A := encoding.Univ x) ltF fun a b : Wx x => a < b := by
  intro γ v a b
  exact (re_rf2 ltK v a b).trans ((hL _ _).trans (lt_iff_enc x _ _))

theorem re_tkF (t : Tok) : Re1 (A := encoding.Univ x) (tkF t) fun a : Wx x => (serialize x)[a] = t := by
  intro γ v a
  exact (re_rf1 (tkK t) v a).trans ((hL _ _).trans (tokAt_iff_enc x t _))

theorem re_clsF (P : Tok → Bool) :
    Re1 (A := encoding.Univ x) (clsF P) fun a : Wx x => P (serialize x)[a] = true := by
  intro γ v a
  simp only [clsF, Formula.realize_iSup, re_tkF hL]
  constructor
  · rintro ⟨u, hu⟩; rw [hu]; exact u.2
  · intro h; exact ⟨⟨_, h⟩, rfl⟩

omit hL in
theorem seg_sem (P : Tok → Bool) (z h : Wx x) :
    (∀ r : Wx x, ((z < r ∧ (r < h ∨ r = h)) ∨ (h < r ∧ (r < z ∨ r = z))) →
      ¬ P (serialize x)[r] = true) ↔
    pc (fun e => P e.tok) (ann x) z.val = pc (fun e => P e.tok) (ann x) h.val := by
  have key : ∀ z h : Wx x, z ≤ h → ((∀ r : Wx x, ((z < r ∧ (r < h ∨ r = h)) ∨
      (h < r ∧ (r < z ∨ r = z))) → ¬ P (serialize x)[r] = true) ↔
      pc (fun e => P e.tok) (ann x) z.val = pc (fun e => P e.tok) (ann x) h.val) := by
    intro z h hzh
    rw [pc_eq_iff _ _ (Fin.le_def.mp hzh) (by rw [len_ann]; exact h.isLt)]
    constructor
    · intro H r hr h1 h2
      have := H ⟨r, by rw [← len_ann]; exact hr⟩ (Or.inl ⟨Fin.lt_def.mpr h1,
        (Nat.lt_or_eq_of_le h2).elim (fun h => Or.inl (Fin.lt_def.mpr h))
          (fun h => Or.inr (Fin.ext h))⟩)
      have e := annAt_tok x ⟨r, by rw [← len_ann]; exact hr⟩
      simp only [annAt] at e
      rw [e]
      cases hP : P (serialize x)[r] with
      | false => rfl
      | true => exact absurd hP this
    · intro H r hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e := annAt_tok x r
        simp only [annAt] at e
        have := H r.val (by rw [len_ann]; exact r.isLt) (Fin.lt_def.mp h1)
          (h2.elim (fun h => (Fin.lt_def.mp h).le) (fun h => (Fin.ext_iff.mp h).le))
        rw [e] at this
        exact fun h' => absurd (this.symm.trans h') (by decide)
      · exfalso
        have : h < z := lt_of_lt_of_le h1 (h2.elim le_of_lt le_of_eq)
        exact absurd hzh (not_le.mpr this)
  rcases le_total z h with hzh | hzh
  · exact key z h hzh
  · rw [eq_comm, ← key h z hzh]
    constructor <;> intro H r hr <;> exact H r (hr.symm)

theorem re_segF (P : Tok → Bool) : Re2 (A := encoding.Univ x) (segF P) fun z h : Wx x =>
    pc (fun e => P e.tok) (ann x) z.val = pc (fun e => P e.tok) (ann x) h.val := by
  intro γ v z h
  refine Iff.trans ?_ (seg_sem P (v z) (v h))
  show (segF P z h).Realize v ↔ _
  simp only [segF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_not, Formula.realize_equal, Term.realize_var,
    re_ltF hL, re_clsF hL, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero]
  rfl

theorem re_memNF : Re2 (A := encoding.Univ x) memNF fun p z : Wx x => z ∈ xsN x p := by
  intro γ v p z
  exact (re_segF hL hdLd v z p).trans mem_xsN.symm


/-! ### Heads -/

omit hL in
theorem iq_iff (h : Wx x) : (∀ z : Wx x, ¬ z < h) ↔ h = hqx x := by
  constructor
  · intro H
    apply Fin.ext
    by_contra hne
    exact H (hqx x) (Fin.lt_def.mpr (by simp only [hqx] at hne ⊢; omega))
  · rintro rfl z hz
    exact absurd (Fin.lt_def.mp hz) (by simp [hqx])

omit hL in
theorem head_iff (K : Kind) (h : Wx x) : (serialize x)[h] = .head K ↔ h ∈ headsK K := by
  rw [mem_headsK, annAt_tok]

omit hL in
theorem ic_iff (h : Wx x) : ((serialize x)[h] = .head .cand ∧
    ∀ z : Wx x, z < h → ¬ (serialize x)[z] = .head .cand) ↔ h = hcx x := by
  have hsort : (headsK (x := x) .cand).Pairwise (· < ·) := finRange_filter_sorted _ _
  have hl : headsK (x := x) .cand = hcx x :: (headsK (x := x) .cand).tail :=
    (List.cons_head_tail (headsK_cand_ne x)).symm
  have hmin : ∀ z ∈ headsK (x := x) .cand, z ≠ hcx x → hcx x < z := by
    intro z hz hne
    rw [hl] at hz hsort
    rcases List.mem_cons.mp hz with rfl | hz
    · exact absurd rfl hne
    · exact List.rel_of_pairwise_cons hsort hz
  have hc := (head_iff .cand (hcx x)).mpr (hcx_mem x)
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have := hmin h ((head_iff .cand h).mp h1) hne
    exact h2 _ this hc
  · rintro rfl
    refine ⟨hc, fun z hz hz' => ?_⟩
    have := hmin z ((head_iff .cand z).mp hz') (ne_of_lt hz)
    exact absurd hz (not_lt.mpr this.le)

/-! ### The interface predicates -/

omit hL in
theorem sem_argsx (h t : Wx x) : (isArgLd (serialize x)[t] = true ∧
    pc (fun e => hdSym e.tok) (ann x) t.val = pc (fun e => hdSym e.tok) (ann x) h.val) ↔
    t ∈ argsx x h := by
  rw [mem_argsx, annAt_tok]; rfl


omit hL in
theorem sem_alx (h t : Wx x) : (isSymLd (serialize x)[t] = true ∧
    pc (fun e => isHd e.tok) (ann x) t.val = pc (fun e => isHd e.tok) (ann x) h.val) ↔
    t ∈ alx x h := by
  rw [mem_alx, annAt_tok]; rfl


omit hL in
theorem sem_tlx (h t : Wx x) : (isTupLd (serialize x)[t] = true ∧
    pc (fun e => isHd e.tok) (ann x) t.val = pc (fun e => isHd e.tok) (ann x) h.val) ↔
    t ∈ tlx x h := by
  rw [mem_tlx, annAt_tok]; rfl


theorem re_iqF : Re1 (A := encoding.Univ x) iqF fun h : Wx x => h = hqx x := by
  intro γ v a
  show (iqF a).Realize v ↔ _
  simp only [iqF, Formula.realize_iAlls, Formula.realize_not, re_ltF hL, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]
  exact iq_iff _

theorem re_icF : Re1 (A := encoding.Univ x) icF fun h : Wx x => h = hcx x := by
  intro γ v a
  show (icF a).Realize v ↔ _
  simp only [icF, Formula.realize_iAlls, Formula.realize_not, Formula.realize_inf,
    Formula.realize_imp, re_ltF hL, re_tkF hL, Sum.elim_inl,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]
  exact ic_iff _

variable (C : Cert (Wx x)) (hC : C = certOf (encoding.Univ x))

include hC

theorem ibk_real : IBk.Realizes (A := encoding.Univ x) (Ic x C) := by
  subst hC
  refine ⟨re_iqF hL, re_icF hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ v a
    exact (re_tkF hL _ v a).trans (head_iff _ _)
  · intro γ v a
    exact (re_tkF hL _ v a).trans (head_iff _ _)
  · intro γ v h t
    show (itlF h t).Realize v ↔ v t ∈ tlx x (v h)
    simp only [itlF, Formula.realize_inf, re_clsF hL, re_segF hL]
    exact sem_tlx (v h) (v t)
  · intro γ v h t
    show (ialF h t).Realize v ↔ v t ∈ alx x (v h)
    simp only [ialF, Formula.realize_inf, re_clsF hL, re_segF hL]
    exact sem_alx (v h) (v t)
  · intro γ v h t
    show (iargF h t).Realize v ↔ v t ∈ argsx x (v h)
    simp only [iargF, Formula.realize_inf, re_clsF hL, re_segF hL]
    exact sem_argsx (v h) (v t)
  · intro γ v p q
    show (sameF p q).Realize v ↔ SameL (xsN x (v p)) (xsN x (v q)) _ _
    simp only [sameF, MF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
      Formula.realize_imp, Formula.realize_iff, re_memNF hL, re_clsF hL,
      re_rf2 (A := encoding.Univ x) (sy1 .M),
      Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
      Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]
    rfl
  · intro γ v p q
    show (teqF p q).Realize v ↔ (Ic x _).teq (v p) (v q)
    simp only [Ic, annAt_tok]
    simp only [teqF, TMF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
      re_clsF hL, re_rf2 (A := encoding.Univ x) (sy1 .TM)]
    rfl
  · intro γ v p q
    show (aeqF p q).Realize v ↔ (Ic x _).aeq (v p) (v q)
    simp only [Ic, annAt_tok]
    simp only [aeqF, AMF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
      re_clsF hL, re_rf2 (A := encoding.Univ x) (sy1 .AM)]
    rfl

omit hC

theorem re_isoF {X Y R : Fm2 Lk} {PX PY PR : Wx x → Wx x → Prop}
    (hX : Re2 (A := encoding.Univ x) (@X) PX) (hY : Re2 (A := encoding.Univ x) (@Y) PY)
    (hR : Re2 (A := encoding.Univ x) (@R) PR) :
    Re2 (A := encoding.Univ x) (isoF X Y R) fun p q => IsoOK (PX p) (PY q) PR := by
  intro γ v p q
  show (isoF X Y R p q).Realize v ↔ _
  simp only [isoF, Formula.realize_inf, Formula.realize_sup, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_iff, hX, hY, hR, re_ltF hL,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]
  rfl

theorem re_MF : Re2 (A := encoding.Univ x) MF (certOf (encoding.Univ x)).M := re_rf2 _
theorem re_TMF : Re2 (A := encoding.Univ x) TMF (certOf (encoding.Univ x)).TM := re_rf2 _
theorem re_AMF : Re2 (A := encoding.Univ x) AMF (certOf (encoding.Univ x)).AM := re_rf2 _

theorem realize_certF {β : Type} (v : β → encoding.Univ x) :
    (certF (β := β)).Realize v ↔ CertOK x (certOf (encoding.Univ x)) := by
  have hI := ibk_real hL _ rfl
  simp only [certF, Formula.realize_inf, Formula.realize_iAlls,
    re_isoF hL (X := memNF) (Y := memNF) (R := MF) (PX := fun p z => z ∈ xsN x p)
      (PY := fun p z => z ∈ xsN x p) (re_memNF hL) (re_memNF hL) (re_MF hL),
    re_isoF hL (X := itlF) (Y := itlF) (R := TMF) hI.itl hI.itl (re_TMF hL),
    re_isoF hL (X := iargF) (Y := iargF) (R := AMF) hI.iarg hI.iarg (re_AMF hL),
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]
  rfl

theorem realize_kerF {β : Type} (v : β → encoding.Univ x) :
    (kerF (β := β)).Realize v ↔ CertOK x (certOf (encoding.Univ x)) ∧
      (Ic x (certOf (encoding.Univ x))).PsiFO (hqx x) (hcx x) (r1Of (encoding.Univ x))
        (r2Of (encoding.Univ x)) (r3Of (encoding.Univ x)) := by
  have hI := ibk_real hL _ rfl
  simp only [kerF, Formula.realize_inf, Formula.realize_iExs, re_iqF hL, re_icF hL,
    realize_certF hL,
    KB.realize_psiF (K := kbK) hI (r1B_real _) (r2B_real _) (r3B_real _),
    Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, Matrix.cons_val_one, Matrix.head_cons]
  constructor
  · rintro ⟨a, b, rfl, rfl, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, _, rfl, rfl, h1, h2⟩

end Real

end Mem
