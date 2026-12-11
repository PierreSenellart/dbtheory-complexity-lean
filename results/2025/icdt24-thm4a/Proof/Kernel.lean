import Proof.Complete

/-!
# The first-order kernel of the certificate, and membership in NP
-/

open FirstOrder Language Structure Spec Problem DescriptiveComplexity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The existential block: the relations of a certificate. -/
fo_block lttBlock over Language.treePairs tp into lttLang with lt where
  idx : 2
  e : 2
  c : 2
  mb : 2
  mh : 2
  vn : 2
  rb : 2
  rh : 2
  hs : 1
  ht : 1
  tv : 1
  nv : 1

namespace LTT

section Builders

variable {α : Type}

noncomputable def childF (x y : α) : lttLang.Formula α :=
  fo%[x, y] ltAncSym(x, y) ∧ ∀ w, ¬(ltAncSym(x, w) ∧ ltAncSym(w, y))

noncomputable def inTF (x y : α) : lttLang.Formula α :=
  fo%[x, y] x ≐ y ∨ ltAncSym(x, y)

noncomputable def firstF (x : α) : lttLang.Formula α :=
  fo%[x] ∀ w, ¬ltSibSym(w, x)

noncomputable def nextF (x y : α) : lttLang.Formula α :=
  fo%[x, y] ltSibSym(x, y) ∧ ∀ w, ¬(ltSibSym(x, w) ∧ ltSibSym(w, y))

noncomputable def labEqF (x y : α) : lttLang.Formula α :=
  fo%[x, y] ∀ q, ltBitSym(x, q) ↔ ltBitSym(y, q)

noncomputable def sameTreeF (x y : α) : lttLang.Formula α :=
  fo%[x, y] ∃ r, inTF⟨r, x⟩ ∧ inTF⟨r, y⟩

noncomputable def samePairF (x y : α) : lttLang.Formula α :=
  fo%[x, y] ∃ p u w, ltFstSym(p, u) ∧ ltSndSym(p, w) ∧ inTF⟨u, x⟩ ∧ inTF⟨w, y⟩

noncomputable def inPatF (r x : α) : lttLang.Formula α :=
  fo%[r, x] inTF⟨r, x⟩ ∧ ∀ z, ¬(ltTvSym(z) ∧ inTF⟨r, z⟩ ∧ ltAncSym(z, x))

noncomputable def ccF (R : lttLang.Relations 2) (x y : α) : lttLang.Formula α :=
  fo%[x, y] (∀ c, childF⟨x, c⟩ → ∃ d, childF⟨y, d⟩ ∧ ltIdxSym(c, d)) ∧
    (∀ d, childF⟨y, d⟩ → ∃ c, childF⟨x, c⟩ ∧ ltIdxSym(c, d)) ∧
    (∀ c d, childF⟨x, c⟩ → childF⟨y, d⟩ → ltIdxSym(c, d) → (R)(c, d))

end Builders

section Realize

variable {A : Type} [L.Structure A] (ρ : lttBlock.Assignment A)

/-- The relations given by an assignment. -/
def relsOf : Rels A where
  idx x y := ρ .idx ![x, y]
  e x y := ρ .e ![x, y]
  c x y := ρ .c ![x, y]
  mb x y := ρ .mb ![x, y]
  mh x y := ρ .mh ![x, y]
  vn x y := ρ .vn ![x, y]
  rb x y := ρ .rb ![x, y]
  rh x y := ρ .rh ![x, y]
  hs x := ρ .hs ![x]
  ht x := ρ .ht ![x]
  tv x := ρ .tv ![x]
  nv x := ρ .nv ![x]

/-- Relations in the structure expanded by `ρ`. -/
abbrev KM {n : ℕ} (R : lttLang.Relations n) (xs : Fin n → A) : Prop :=
  @RelMap lttLang A (@sumStructure _ _ A _ (lttBlock.structure ρ)) n R xs

/-- Realization in the structure expanded by `ρ`. -/
abbrev KR {β : Type} (φ : lttLang.Formula β) (v : β → A) : Prop :=
  @Formula.Realize lttLang A (@sumStructure _ _ A _ (lttBlock.structure ρ)) β φ v

@[simp] theorem rm_idx (a b : A) : KM ρ ltIdxSym ![a, b] ↔
    (relsOf ρ).idx a b := Iff.rfl
@[simp] theorem rm_e (a b : A) : KM ρ ltESym ![a, b] ↔
    (relsOf ρ).e a b := Iff.rfl
@[simp] theorem rm_c (a b : A) : KM ρ ltCSym ![a, b] ↔
    (relsOf ρ).c a b := Iff.rfl
@[simp] theorem rm_mb (a b : A) : KM ρ ltMbSym ![a, b] ↔
    (relsOf ρ).mb a b := Iff.rfl
@[simp] theorem rm_mh (a b : A) : KM ρ ltMhSym ![a, b] ↔
    (relsOf ρ).mh a b := Iff.rfl
@[simp] theorem rm_vn (a b : A) : KM ρ ltVnSym ![a, b] ↔
    (relsOf ρ).vn a b := Iff.rfl
@[simp] theorem rm_rb (a b : A) : KM ρ ltRbSym ![a, b] ↔
    (relsOf ρ).rb a b := Iff.rfl
@[simp] theorem rm_rh (a b : A) : KM ρ ltRhSym ![a, b] ↔
    (relsOf ρ).rh a b := Iff.rfl
@[simp] theorem rm_hs (a : A) : KM ρ ltHsSym ![a] ↔
    (relsOf ρ).hs a := Iff.rfl
@[simp] theorem rm_ht (a : A) : KM ρ ltHtSym ![a] ↔
    (relsOf ρ).ht a := Iff.rfl
@[simp] theorem rm_tv (a : A) : KM ρ ltTvSym ![a] ↔
    (relsOf ρ).tv a := Iff.rfl
@[simp] theorem rm_nv (a : A) : KM ρ ltNvSym ![a] ↔
    (relsOf ρ).nv a := Iff.rfl

theorem fcons_two {n : ℕ} (a : A) (f : Fin (n + 2) → A) :
    (Fin.cons a f : Fin (n + 3) → A) 2 = f 1 := rfl
theorem fcons_three {n : ℕ} (a : A) (f : Fin (n + 3) → A) :
    (Fin.cons a f : Fin (n + 4) → A) 3 = f 2 := rfl
theorem fcons_four {n : ℕ} (a : A) (f : Fin (n + 4) → A) :
    (Fin.cons a f : Fin (n + 5) → A) 4 = f 3 := rfl

macro "ksimp" : tactic => `(tactic| simp only [KR, Sentence.Realize, Formula.realize_inf,
  Formula.realize_sup, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_not,
  Formula.realize_imp, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
  Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl,
  Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
  Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fcons_two, fcons_three, fcons_four,
  Fin.cons_succ, rm_idx, rm_e, rm_c, rm_mb, rm_mh, rm_vn,
  rm_rb, rm_rh, rm_hs, rm_ht, rm_tv, rm_nv])

variable {β : Type} (v : β → A)

@[simp] theorem realize_childF (x y : β) : KR ρ (childF x y) v ↔ Child (v x) (v y) := by
  let := lttBlock.structure ρ
  simp only [childF]; ksimp

@[simp] theorem realize_inTF (x y : β) : KR ρ (inTF x y) v ↔ InT (v x) (v y) := by
  let := lttBlock.structure ρ
  simp only [inTF]; ksimp; rfl

@[simp] theorem realize_firstF (x : β) : KR ρ (firstF x) v ↔ First (v x) := by
  let := lttBlock.structure ρ
  simp only [firstF]; ksimp; rfl

@[simp] theorem realize_nextF (x y : β) : KR ρ (nextF x y) v ↔ Next (v x) (v y) := by
  let := lttBlock.structure ρ
  simp only [nextF]; ksimp; rfl

@[simp] theorem realize_labEqF (x y : β) : KR ρ (labEqF x y) v ↔ LabEq (v x) (v y) := by
  let := lttBlock.structure ρ
  simp only [labEqF]; ksimp; rfl

@[simp] theorem realize_sameTreeF (x y : β) : KR ρ (sameTreeF x y) v ↔ SameTree (v x) (v y) := by
  let := lttBlock.structure ρ
  simp only [sameTreeF]; ksimp; simp only [realize_inTF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one]; rfl

@[simp] theorem realize_samePairF (x y : β) :
    KR ρ (samePairF x y) v ↔ SamePair (v x) (v y) := by
  let := lttBlock.structure ρ
  simp only [samePairF]; ksimp; simp only [realize_inTF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one, fcons_two]; rfl

@[simp] theorem realize_inPatF (x y : β) :
    KR ρ (inPatF x y) v ↔ InPat (relsOf ρ).tv (v x) (v y) := by
  let := lttBlock.structure ρ
  simp only [inPatF]; ksimp; simp only [realize_inTF, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one]; rfl

theorem realize_ccF (R : lttLang.Relations 2) (Q : A → A → Prop)
    (hQ : ∀ a b, KM ρ R ![a, b] ↔ Q a b) (x y : β) :
    KR ρ (ccF R x y) v ↔ CC (relsOf ρ).idx Q (v x) (v y) := by
  let := lttBlock.structure ρ
  simp only [ccF]; ksimp; simp only [realize_childF, hQ, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one]; rfl

@[simp] theorem realize_ccF_e (x y : β) :
    KR ρ (ccF ltESym x y) v ↔ CC (relsOf ρ).idx (relsOf ρ).e (v x) (v y) :=
  realize_ccF ρ v _ _ (rm_e ρ) x y
@[simp] theorem realize_ccF_c (x y : β) :
    KR ρ (ccF ltCSym x y) v ↔ CC (relsOf ρ).idx (relsOf ρ).c (v x) (v y) :=
  realize_ccF ρ v _ _ (rm_c ρ) x y
@[simp] theorem realize_ccF_mb (x y : β) :
    KR ρ (ccF ltMbSym x y) v ↔ CC (relsOf ρ).idx (relsOf ρ).mb (v x) (v y) :=
  realize_ccF ρ v _ _ (rm_mb ρ) x y
@[simp] theorem realize_ccF_mh (x y : β) :
    KR ρ (ccF ltMhSym x y) v ↔ CC (relsOf ρ).idx (relsOf ρ).mh (v x) (v y) :=
  realize_ccF ρ v _ _ (rm_mh ρ) x y

macro "ksimp2" : tactic => `(tactic| simp only [realize_childF, realize_inTF, realize_firstF,
  realize_nextF, realize_labEqF, realize_sameTreeF, realize_samePairF, realize_inPatF,
  realize_ccF_e, realize_ccF_c, realize_ccF_mb, realize_ccF_mh, Sum.elim_inl, Sum.elim_inr,
  Fin.cons_zero, Fin.cons_one, fcons_two, fcons_three, fcons_four, Fin.cons_succ])

end Realize

/-! ### The clauses -/

noncomputable def idxS1 : lttLang.Sentence :=
  fo% ∀ c d, ltIdxSym(c, d) → (firstF⟨c⟩ ↔ firstF⟨d⟩)
noncomputable def idxS2 : lttLang.Sentence :=
  fo% ∀ c d c0, ltIdxSym(c, d) → nextF⟨c0, c⟩ → ∃ d0, nextF⟨d0, d⟩ ∧ ltIdxSym(c0, d0)
noncomputable def idxS3 : lttLang.Sentence :=
  fo% ∀ c d, firstF⟨c⟩ → firstF⟨d⟩ → ltIdxSym(c, d)
noncomputable def idxS4 : lttLang.Sentence :=
  fo% ∀ c d c1 d1, ltIdxSym(c, d) → nextF⟨c, c1⟩ → nextF⟨d, d1⟩ → ltIdxSym(c1, d1)
noncomputable def eS : lttLang.Sentence :=
  fo% ∀ x y, ltESym(x, y) → labEqF⟨x, y⟩ ∧ (ccF ltESym)⟨x, y⟩
noncomputable def cS : lttLang.Sentence :=
  fo% ∀ x y, ltCSym(x, y) → (ltHsSym(x) → ltHtSym(y)) ∧
    (¬ltHsSym(x) → labEqF⟨x, y⟩ ∧ (ccF ltCSym)⟨x, y⟩)
noncomputable def mbS : lttLang.Sentence :=
  fo% ∀ x y, ltMbSym(x, y) →
    (ltTvSym(x) → ∀ x2 y2 z, ltMbSym(x2, y2) → ltTvSym(x2) → ltVnSym(x, z) → ltVnSym(x2, z) →
      sameTreeF⟨y, y2⟩ → ltESym(y, y2)) ∧
    (¬ltTvSym(x) → (ccF ltMbSym)⟨x, y⟩ ∧
      (ltNvSym(x) → ∀ x2 y2 z, ltMbSym(x2, y2) → ltNvSym(x2) → ltVnSym(x, z) →
        ltVnSym(x2, z) → sameTreeF⟨y, y2⟩ → labEqF⟨y, y2⟩) ∧
      (¬ltNvSym(x) → labEqF⟨x, y⟩))
noncomputable def mhS : lttLang.Sentence :=
  fo% ∀ x y, ltMhSym(x, y) →
    (ltTvSym(x) → ∃ x2 y2 z, ltVnSym(x, z) ∧ ltVnSym(x2, z) ∧ ltTvSym(x2) ∧ ltMbSym(x2, y2) ∧
      samePairF⟨y2, y⟩ ∧ ltESym(y2, y)) ∧
    (¬ltTvSym(x) → (ccF ltMhSym)⟨x, y⟩ ∧
      (ltNvSym(x) → ∃ x2 y2 z, ltVnSym(x, z) ∧ ltVnSym(x2, z) ∧ ltNvSym(x2) ∧
        ltMbSym(x2, y2) ∧ samePairF⟨y2, y⟩ ∧ labEqF⟨y2, y⟩) ∧
      (¬ltNvSym(x) → labEqF⟨x, y⟩))
noncomputable def kindS : lttLang.Sentence :=
  fo% ∀ x, ¬(ltTvSym(x) ∧ ltNvSym(x))
noncomputable def nameS : lttLang.Sentence :=
  fo% ∀ x, ltTvSym(x) ∨ ltNvSym(x) → ∃ z, ltVnSym(x, z)
noncomputable def vnS : lttLang.Sentence :=
  fo% ∀ x z z1, ltVnSym(x, z) → ltVnSym(x, z1) → z ≐ z1
noncomputable def rbS : lttLang.Sentence :=
  fo% ∀ m x x1, ltRbSym(m, x) → ltRbSym(m, x1) → x ≐ x1
noncomputable def rhS : lttLang.Sentence :=
  fo% ∀ m x x1, ltRhSym(m, x) → ltRhSym(m, x1) → x ≐ x1
noncomputable def validS : lttLang.Sentence :=
  fo% ∀ m r x, ltRhSym(m, r) → inPatF⟨r, x⟩ → ltTvSym(x) ∨ ltNvSym(x) →
    ∃ r1 x1 z, ltRbSym(m, r1) ∧ inPatF⟨r1, x1⟩ ∧ ltVnSym(x, z) ∧ ltVnSym(x1, z) ∧
      ((ltTvSym(x) ∧ ltTvSym(x1)) ∨ (ltNvSym(x) ∧ ltNvSym(x1)))
noncomputable def pairS : lttLang.Sentence :=
  fo% ∀ p u w, ltFstSym(p, u) → ltSndSym(p, w) → ltESym(u, w) ∨
    ∃ m r r1 y y1, ltMarkSym(m) ∧ ltRbSym(m, r) ∧ ltRhSym(m, r1) ∧ inTF⟨u, y⟩ ∧ inTF⟨w, y1⟩ ∧
      ltHsSym(y) ∧ ltHtSym(y1) ∧ (∀ y2, inTF⟨u, y2⟩ → ltHsSym(y2) → y2 ≐ y) ∧
      (∀ y2, inTF⟨w, y2⟩ → ltHtSym(y2) → y2 ≐ y1) ∧ ltMbSym(r, y) ∧ ltMhSym(r1, y1) ∧
      ltCSym(u, w)

/-- The kernel. -/
noncomputable def kernel : lttLang.Sentence :=
  idxS1 ⊓ (idxS2 ⊓ (idxS3 ⊓ (idxS4 ⊓ (eS ⊓ (cS ⊓ (mbS ⊓ (mhS ⊓ (kindS ⊓ (nameS ⊓ (vnS ⊓
    (rbS ⊓ (rhS ⊓ (validS ⊓ pairS)))))))))))))

section RealizeKernel

variable {A : Type} [L.Structure A] (ρ : lttBlock.Assignment A)

/-- Sentence realization in the structure expanded by `ρ`. -/
abbrev KS (φ : lttLang.Sentence) : Prop :=
  @Sentence.Realize lttLang A (@sumStructure _ _ A _ (lttBlock.structure ρ)) φ

theorem realize_kernel : KS ρ kernel ↔ Cert (relsOf ρ) := by
  let := lttBlock.structure ρ
  simp only [KS, kernel, Sentence.Realize, Formula.realize_inf]
  simp only [idxS1, idxS2, idxS3, idxS4, eS, cS, mbS, mhS, kindS, nameS, vnS, rbS, rhS, validS,
    pairS]
  ksimp
  ksimp2
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

end RealizeKernel


/-- The assignment given by relations. -/
def assignOf {A : Type} (R : Rels A) : lttBlock.Assignment A := fun i =>
  match i with
  | .idx => fun xs : Fin 2 → A => R.idx (xs 0) (xs 1)
  | .e => fun xs : Fin 2 → A => R.e (xs 0) (xs 1)
  | .c => fun xs : Fin 2 → A => R.c (xs 0) (xs 1)
  | .mb => fun xs : Fin 2 → A => R.mb (xs 0) (xs 1)
  | .mh => fun xs : Fin 2 → A => R.mh (xs 0) (xs 1)
  | .vn => fun xs : Fin 2 → A => R.vn (xs 0) (xs 1)
  | .rb => fun xs : Fin 2 → A => R.rb (xs 0) (xs 1)
  | .rh => fun xs : Fin 2 → A => R.rh (xs 0) (xs 1)
  | .hs => fun xs : Fin 1 → A => R.hs (xs 0)
  | .ht => fun xs : Fin 1 → A => R.ht (xs 0)
  | .tv => fun xs : Fin 1 → A => R.tv (xs 0)
  | .nv => fun xs : Fin 1 → A => R.nv (xs 0)

/-- **Membership in NP.** -/
theorem mem_NP : SigmaSODefinable 1 (wellFormed ⊓ problem) := by
  refine ⟨[lttBlock], rfl, soLift [lttBlock] wfSentence ⊓ kernel, ?_⟩
  intro A _ _ _
  let := Fintype.ofFinite A
  have hψ : ∀ ρ : lttBlock.Assignment A,
      @Sentence.Realize lttLang A (@sumStructure _ _ A _ (lttBlock.structure ρ))
          (soLift [lttBlock] wfSentence) ↔ A ⊨ wfSentence := fun ρ => by
    let := lttBlock.structure ρ
    exact LHom.sumInl.realize_onSentence (M := A) wfSentence
  have hinf : ∀ ρ : lttBlock.Assignment A, KS ρ (soLift [lttBlock] wfSentence ⊓ kernel) ↔
      KS ρ (soLift [lttBlock] wfSentence) ∧ KS ρ kernel := fun ρ => by
    let := lttBlock.structure ρ
    exact Formula.realize_inf
  change (wellFormed A ∧ Holds A) ↔ ∃ ρ : lttBlock.Assignment A,
    KS ρ (soLift [lttBlock] wfSentence ⊓ kernel)
  simp only [hinf]
  constructor
  · rintro ⟨hw, hh⟩
    have hW := (wellFormed_iff A).mp hw
    obtain ⟨R, hR⟩ := cert_of_holds hW hh
    exact ⟨assignOf R, (hψ _).mpr hw, (realize_kernel (assignOf R)).mpr hR⟩
  · rintro ⟨ρ, h1, h2⟩
    have hw : A ⊨ wfSentence := (hψ ρ).mp h1
    have hW := (realize_wfSentence A).mp hw
    exact ⟨hw, holds_of_cert hW _ ((realize_kernel ρ).mp h2)⟩

end LTT
