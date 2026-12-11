import Proof.Complete

/-!
# The first-order sentences of the walk

Formula builders over an arbitrary vocabulary `L'` that contains the program vocabulary and
one copy of the state (`Sig`), with their realization lemmas: under `Sig.OK`, each builder
says what the corresponding Lean-level predicate of `Proof.Walk` says.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

/-- The symbols through which a formula reads the program and one copy of the state. -/
structure Sig (L' : FirstOrder.Language.{0, 0}) (n : ℕ) where
  base : ∀ {k : ℕ}, Language.fcProgram.Relations k → L'.Relations k
  pend : L'.Relations 1
  th : Fin n → L'.Relations 2
  pv : Fin n → L'.Relations 1
  corr : L'.Relations 2
  rch : L'.Relations 2

variable {L' : FirstOrder.Language.{0, 0}} {n : ℕ} (S : Sig L' n) {γ : Type}

/-- A Lean proposition, as a formula. -/
noncomputable def bF (p : Prop) : L'.Formula γ := by
  classical exact if p then ⊤ else ⊥

noncomputable def memF (x o : γ) : L'.Formula γ :=
  fo%[x, o] (S.base fcpPosOf)(x, o) ∨ (S.base fcpUnitOf)(x, o)

noncomputable def firstF (x : γ) : L'.Formula γ :=
  fo%[x] ∃ o, (memF S)⟨x, o⟩ ∧ ∀ z, (memF S)⟨z, o⟩ → ¬ (S.base fcpLt)(z, x)

noncomputable def succF (x' x : γ) : L'.Formula γ :=
  fo%[x', x] ∃ o, (memF S)⟨x', o⟩ ∧ (memF S)⟨x, o⟩ ∧ (S.base fcpLt)(x', x) ∧
    ∀ z, (memF S)⟨z, o⟩ → ¬ ((S.base fcpLt)(x', z) ∧ (S.base fcpLt)(z, x))

noncomputable def lastF (x : γ) : L'.Formula γ :=
  fo%[x] ∃ o, (memF S)⟨x, o⟩ ∧ ∀ z, (memF S)⟨z, o⟩ → ¬ (S.base fcpLt)(x, z)

noncomputable def corrOKF : L'.Formula γ :=
  fo% ∀ x y, (S.corr)(x, y) ↔ ((∃ o, (memF S)⟨x, o⟩) ∧ (∃ o, (memF S)⟨y, o⟩) ∧
    (((firstF S)⟨x⟩ ∧ (firstF S)⟨y⟩) ∨
      ∃ x' y', (succF S)⟨x', x⟩ ∧ (succF S)⟨y', y⟩ ∧ (S.corr)(x', y')))

/-- At least `c` units of `p`. -/
noncomputable def atLeastF (c : ℕ) (p : γ) : L'.Formula γ :=
  Formula.iExs (Fin c)
    ((Formula.iInf fun ij : Fin c × Fin c =>
        (bF (ij.1 ≠ ij.2)).imp (∼((Term.var (Sum.inr ij.1)).equal (Term.var (Sum.inr ij.2))))) ⊓
      Formula.iInf fun i : Fin c =>
        (S.base fcpUnitOf).formula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inl p)))

/-- Exactly `c` units of `p`. -/
noncomputable def exactF (c : ℕ) (p : γ) : L'.Formula γ :=
  atLeastF S c p ⊓ ∼(atLeastF S (c + 1) p)

/-- The position `p` holds the terminal whose letter is the only one of `f`. -/
noncomputable def termIsF (p : γ) : List ℕ → L'.Formula γ
  | [c] => exactF S c p
  | _ => ⊥

/-- The image of `p` in the frame of `r` is `fac w l`. -/
noncomputable def imgF (w : List ℕ) (S : Sig L' (nF w)) (l : Fin (nF w)) (r p : γ) :
    L'.Formula γ :=
  fo%[r, p] (∃ v, (S.base fcpPosVar)(p, v) ∧ (S.th l)(r, v)) ∨
    ((∀ v, ¬ (S.base fcpPosVar)(p, v)) ∧ (termIsF S)⟨p, !(fac w l)⟩)

/-- The frame of `r` is a `w`-substitution satisfying the pattern equations of `r`. -/
noncomputable def frameF (w : List ℕ) (S : Sig L' (nF w)) (r : γ) : L'.Formula γ :=
  fo%[r] (∀ v, (S.base fcpVar)(v) → ⋁ i : Fin (nF w), (S.th i)(r, v)) ∧
    (∀ v, ⋀ i : Fin (nF w), ⋀ j : Fin (nF w), (S.th i)(r, v) → (S.th j)(r, v) → !(bF (i = j))) ∧
    (∀ u, (S.base fcpUniv)(u) → (S.th (iW w))(r, u)) ∧
    ∀ a, (S.base fcpInBody)(a, r) → (S.base fcpEqAtom)(a) → ∀ x, (S.base fcpEqLhs)(a, x) →
      ((∀ p, ¬ (S.base fcpPosOf)(p, a)) → (S.th (iE w))(r, x)) ∧
      (∀ p, (S.base fcpPosOf)(p, a) → ⋁ i : Fin (nF w), (S.pv i)(p)) ∧
      (∀ p, ⋀ i : Fin (nF w), (S.base fcpPosOf)(p, a) → (S.pv i)(p) →
        ((firstF S)⟨p⟩ → (imgF w S i)⟨r, p⟩) ∧
        (∀ p', (succF S)⟨p', p⟩ → ⋁ j : Fin (nF w), ⋁ l : Fin (nF w),
          (S.pv j)(p') ∧ (imgF w S l)⟨r, p⟩ ∧ !(bF (fac w j ++ fac w l = fac w i))) ∧
        ((lastF S)⟨p⟩ → (S.th i)(r, x)))

noncomputable def sameCntF (o1 o2 : γ) : L'.Formula γ :=
  fo%[o1, o2] (∀ x, (memF S)⟨x, o1⟩ → ∃ y, (memF S)⟨y, o2⟩ ∧ (S.corr)(x, y)) ∧
    (∀ y, (memF S)⟨y, o2⟩ → ∃ x, (memF S)⟨x, o1⟩ ∧ (S.corr)(x, y))

noncomputable def boolFF (k : ℕ) : L'.Formula γ :=
  fo% (∀ d d' s, (S.base fcpDecl)(d) → (S.base fcpDecl)(d') → (S.base fcpDeclSym)(d, s) →
      (S.base fcpDeclSym)(d', s) → d ≐ d') ∧
    (∃ d s, (S.base fcpDecl)(d) ∧ (S.base fcpAns)(s) ∧ (S.base fcpDeclSym)(d, s) ∧
      ∀ e, ¬ (S.base fcpUnitOf)(e, d)) ∧
    ∀ r, (S.base fcpRule)(r) →
      (∃ d s, (S.base fcpDecl)(d) ∧ (S.base fcpDeclSym)(d, s) ∧ (S.base fcpHeadSym)(r, s) ∧
        (sameCntF S)⟨d, r⟩) ∧
      (∃ a, (S.base fcpInBody)(a, r)) ∧
      (∀ p v, (S.base fcpPosOf)(p, r) → (S.base fcpPosVar)(p, v) →
        ∃ a, (S.base fcpInBody)(a, r) ∧ ((S.base fcpEqLhs)(a, v) ∨
          ∃ p', (S.base fcpPosOf)(p', a) ∧ (S.base fcpPosVar)(p', v))) ∧
      (∀ a, (S.base fcpInBody)(a, r) → (S.base fcpEqAtom)(a) → ∀ p, (S.base fcpPosOf)(p, a) →
        (∀ v, ¬ (S.base fcpPosVar)(p, v)) → ¬ (atLeastF S k)⟨p⟩) ∧
      (∀ a, (S.base fcpInBody)(a, r) → (S.base fcpRelAtom)(a) →
        ∃ d s, (S.base fcpDecl)(d) ∧ (S.base fcpDeclSym)(d, s) ∧ (S.base fcpAtomSym)(a, s) ∧
          (sameCntF S)⟨d, a⟩)

noncomputable def depF (x y : γ) : L'.Formula γ :=
  fo%[x, y] ∃ r a, (S.base fcpRule)(r) ∧ (S.base fcpHeadSym)(r, x) ∧ (S.base fcpInBody)(a, r) ∧
    (S.base fcpRelAtom)(a) ∧ (S.base fcpAtomSym)(a, y)

noncomputable def linFF : L'.Formula γ :=
  fo% (∀ x y, (depF S)⟨x, y⟩ → (S.rch)(x, y)) ∧
    (∀ x y z, (S.rch)(x, y) → (S.rch)(y, z) → (S.rch)(x, z)) ∧
    ∀ r a b h sa sb, (S.base fcpRule)(r) → (S.base fcpInBody)(a, r) → (S.base fcpInBody)(b, r) →
      ¬ a ≐ b → (S.base fcpRelAtom)(a) → (S.base fcpRelAtom)(b) → (S.base fcpHeadSym)(r, h) →
      (S.base fcpAtomSym)(a, sa) → (S.base fcpAtomSym)(b, sb) →
      ¬ ((S.rch)(h, sa) ∧ (S.rch)(sa, h) ∧ (S.rch)(h, sb) ∧ (S.rch)(sb, h))

noncomputable def initFF (w : List ℕ) (S : Sig L' (nF w)) : L'.Formula γ :=
  fo% ∃ r0 s, (S.base fcpRule)(r0) ∧ (S.base fcpHeadSym)(r0, s) ∧ (S.base fcpAns)(s) ∧
    (∀ p, ¬ (S.base fcpPosOf)(p, r0)) ∧ (frameF w S)⟨r0⟩ ∧
    ∀ a, (S.pend)(a) ↔ ((S.base fcpInBody)(a, r0) ∧ (S.base fcpRelAtom)(a))

noncomputable def tgtFF : L'.Formula γ := fo% ∀ a, ¬ (S.pend)(a)

/-- The transition: `C` reads the current state, `N` the next one. -/
noncomputable def stepFF (w : List ℕ) (C N : Sig L' (nF w)) : L'.Formula γ :=
  fo% !(corrOKF C) ∧ ∃ a r r' s, (C.pend)(a) ∧ (C.base fcpInBody)(a, r) ∧ (C.base fcpRule)(r') ∧
    (C.base fcpAtomSym)(a, s) ∧ (C.base fcpHeadSym)(r', s) ∧
    (∀ b, (C.pend)(b) → (C.base fcpInBody)(b, r') → b ≐ a) ∧ (frameF w N)⟨r'⟩ ∧
    (∀ p, (C.base fcpPosOf)(p, a) → ∃ p', (C.base fcpPosOf)(p', r') ∧ (C.corr)(p, p')) ∧
    (∀ p', (C.base fcpPosOf)(p', r') → ∃ p, (C.base fcpPosOf)(p, a) ∧ (C.corr)(p, p')) ∧
    (∀ p p' v v', (C.base fcpPosOf)(p, a) → (C.base fcpPosOf)(p', r') → (C.corr)(p, p') →
      (C.base fcpPosVar)(p, v) → (C.base fcpPosVar)(p', v') →
      ⋀ i : Fin (nF w), ((C.th i)(r, v) ↔ (N.th i)(r', v'))) ∧
    (∀ b, (N.pend)(b) ↔ (((C.pend)(b) ∧ ¬ b ≐ a) ∨
      ((C.base fcpInBody)(b, r') ∧ (C.base fcpRelAtom)(b)))) ∧
    (∀ r'' v, ⋀ i : Fin (nF w), ¬ r'' ≐ r' → ((N.th i)(r'', v) ↔ (C.th i)(r'', v)))

/-! ### Realization -/

section ConsLemmas
variable {α : Type} {m : ℕ}
@[simp] theorem cons_two (a b c : α) (f : Fin m → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (m + 3) → α) 2 = c := rfl
@[simp] theorem cons_three (a b c d : α) (f : Fin m → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d f))) : Fin (m + 4) → α) 3 = d := rfl
@[simp] theorem cons_four (a b c d e : α) (f : Fin m → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e f)))) : Fin (m + 5) → α) 4 = e := rfl
@[simp] theorem cons_five (a b c d e g : α) (f : Fin m → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.cons g f))))) :
      Fin (m + 6) → α) 5 = g := rfl
end ConsLemmas

variable {M : Type} [L'.Structure M] [Language.fcProgram.Structure M]

/-- The symbols of `S` read the structure and the state `W`. -/
structure Sig.OK (M : Type) [L'.Structure M] [Language.fcProgram.Structure M] (W : WRec M n) :
    Prop where
  base : ∀ {k : ℕ} (R : Language.fcProgram.Relations k) (xs : Fin k → M),
    RelMap (S.base R) xs ↔ RelMap R xs
  pend : ∀ a, RelMap S.pend ![a] ↔ W.pend a
  th : ∀ i r v, RelMap (S.th i) ![r, v] ↔ W.th i r v
  pv : ∀ i p, RelMap (S.pv i) ![p] ↔ W.pv i p
  corr : ∀ x y, RelMap S.corr ![x, y] ↔ W.corr x y
  rch : ∀ x y, RelMap S.rch ![x, y] ↔ W.rch x y

omit [L'.Structure M] [Language.fcProgram.Structure M] in
theorem realize_bF (p : Prop) (v : γ → M) [L'.Structure M] :
    (bF (L' := L') p).Realize v ↔ p := by
  classical
  unfold bF
  by_cases h : p
  · simp only [h, if_true]; simp
  · simp only [h, if_false]; simp

section Realize

variable {S} {W : WRec M n} (hS : S.OK M W)
include hS

theorem realize_memF (x o : γ) (v : γ → M) :
    (memF S x o).Realize v ↔ Mem (v x) (v o) := by
  simp only [memF, Formula.realize_sup, Formula.realize_rel₂, Term.realize_var, hS.base, Mem,
    PosOf, UnitOf]

theorem realize_firstF (x : γ) (v : γ → M) :
    (firstF S x).Realize v ↔ First (v x) := by
  simp only [firstF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, realize_memF hS, Formula.realize_rel₂,
    Term.realize_var, hS.base, Sum.elim_inr, Sum.elim_inl, First, Lt,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_succF (x' x : γ) (v : γ → M) :
    (succF S x' x).Realize v ↔ Succ (v x') (v x) := by
  simp only [succF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, realize_memF hS, Formula.realize_rel₂,
    Term.realize_var, hS.base, Sum.elim_inr, Sum.elim_inl, Succ, Lt,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_lastF (x : γ) (v : γ → M) :
    (lastF S x).Realize v ↔ Last (v x) := by
  simp only [lastF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, realize_memF hS, Formula.realize_rel₂,
    Term.realize_var, hS.base, Sum.elim_inr, Sum.elim_inl, Last, Lt,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_corrOKF (v : γ → M) :
    (corrOKF S).Realize v ↔ CorrOK W.corr := by
  simp only [corrOKF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_iff, Formula.realize_sup,
    realize_memF hS, realize_firstF hS, realize_succF hS, Formula.realize_rel₂,
    Term.realize_var, hS.base, hS.corr, Sum.elim_inr, Sum.elim_inl, CorrOK,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, cons_two, cons_three, cons_four, cons_five]

theorem realize_atLeastF (c : ℕ) (p : γ) (v : γ → M) :
    (atLeastF S c p).Realize v ↔ AtLeast c (UnitOf · (v p)) := by
  simp only [atLeastF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_equal, realize_bF,
    Formula.realize_rel₂, Term.realize_var, hS.base, Sum.elim_inr, Sum.elim_inl, AtLeast, UnitOf,
    Prod.forall]

theorem realize_exactF (c : ℕ) (p : γ) (v : γ → M) (hw : WF M) [Fintype M] [Nonempty M] :
    (exactF S c p).Realize v ↔ cntA (UnitOf · (v p)) = c := by
  simp only [exactF, Formula.realize_inf, Formula.realize_not, realize_atLeastF hS,
    atLeast_iff hw]
  omega

theorem realize_termIsF (p : γ) (f : List ℕ) (v : γ → M) (hw : WF M) [Fintype M] [Nonempty M] :
    (termIsF S p f).Realize v ↔ TermIs (v p) f := by
  unfold termIsF TermIs
  split
  · exact realize_exactF hS _ _ _ hw
  · simp

end Realize

section Realize2

variable (w : List ℕ) {S : Sig L' (nF w)} {W : WRec M (nF w)} (hS : S.OK M W) [Fintype M]
  [Nonempty M] (hw : WF M)
include hS hw

theorem realize_imgF (l : Fin (nF w)) (r p : γ) (v : γ → M) :
    (imgF w S l r p).Realize v ↔ Img w W (v r) l (v p) := by
  simp only [imgF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₂,
    Term.realize_var, hS.base, hS.th, Sum.elim_inr, Sum.elim_inl, Img, PosVar,
    realize_termIsF hS _ _ _ hw,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_frameF (r : γ) (v : γ → M) :
    (frameF w S r).Realize v ↔ FrameOK w W (v r) := by
  simp only [frameF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_iSup,
    Formula.realize_iInf, Formula.realize_rel₁, Formula.realize_rel₂, realize_bF,
    Term.realize_var, hS.base, hS.th, hS.pv, Sum.elim_inr, Sum.elim_inl, FrameOK,
    realize_firstF hS, realize_succF hS, realize_lastF hS, realize_imgF w hS hw,
    IsVar, IsUniv, InBody, IsEqAtom, EqLhs, PosOf,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_sameCntF (o1 o2 : γ) (v : γ → M) :
    (sameCntF S o1 o2).Realize v ↔ SameCnt W.corr (v o1) (v o2) := by
  simp only [sameCntF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₂,
    Term.realize_var, hS.base, hS.corr, Sum.elim_inr, Sum.elim_inl, SameCnt, realize_memF hS,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem realize_boolFF (k : ℕ) (v : γ → M) :
    (boolFF S k).Realize v ↔ BoolF k W.corr := by
  simp only [boolFF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, hS.base, Sum.elim_inr, Sum.elim_inl, BoolF, realize_sameCntF w hS hw,
    realize_atLeastF hS, IsDecl, DeclSym, IsAns, UnitOf, IsRule, HeadSym, InBody, PosOf, PosVar,
    EqLhs, IsEqAtom, IsRelAtom, AtomSym,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, cons_two, cons_three, cons_four, cons_five]

theorem realize_depF (x y : γ) (v : γ → M) :
    (depF S x y).Realize v ↔ DepA (v x) (v y) := by
  simp only [depF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel₁,
    Formula.realize_rel₂, Term.realize_var, hS.base, Sum.elim_inr, Sum.elim_inl, DepA,
    IsRule, HeadSym, InBody, IsRelAtom, AtomSym,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, cons_two, cons_three, cons_four, cons_five]

theorem realize_linFF (v : γ → M) :
    (linFF S).Realize v ↔ LinF W.rch := by
  simp only [linFF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, realize_depF w hS hw,
    Term.realize_var, hS.base, hS.rch, Sum.elim_inr, Sum.elim_inl, LinF,
    IsRule, HeadSym, InBody, IsRelAtom, AtomSym,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, cons_two, cons_three, cons_four, cons_five]

theorem realize_initFF (v : γ → M) :
    (initFF w S).Realize v ↔ InitF w W := by
  simp only [initFF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁,
    Formula.realize_rel₂, realize_frameF w hS hw,
    Term.realize_var, hS.base, hS.pend, Sum.elim_inr, Sum.elim_inl, InitF,
    IsRule, HeadSym, InBody, IsRelAtom, IsAns, PosOf,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, cons_two, cons_three, cons_four, cons_five]

theorem realize_tgtFF (v : γ → M) :
    (tgtFF S).Realize v ↔ TgtL w W := by
  simp only [tgtFF, Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₁,
    Term.realize_var, hS.pend, Sum.elim_inr, TgtL,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]

end Realize2

section Realize3

variable (w : List ℕ) {C N : Sig L' (nF w)} {W V : WRec M (nF w)} (hC : C.OK M W) (hN : N.OK M V)
  [Fintype M] [Nonempty M] (hw : WF M)
include hC hN hw

theorem realize_stepFF (v : γ → M) :
    (stepFF w C N).Realize v ↔ StepL w W V := by
  simp only [stepFF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_iff, Formula.realize_sup,
    Formula.realize_iInf, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, realize_frameF w hN hw, realize_corrOKF hC,
    Term.realize_var, hC.base, hC.pend, hN.pend, hC.th, hN.th, hC.corr,
    Sum.elim_inr, Sum.elim_inl, StepL,
    IsRule, HeadSym, InBody, IsRelAtom, AtomSym, PosOf, PosVar, ne_eq,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, cons_two, cons_three, cons_four, cons_five]

end Realize3

end FCProof
