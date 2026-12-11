import Proof.FOReal2

/-!
# Realization of the checks and of the source and target sentences
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {L' : FirstOrder.Language.{0, 0}} (S : Syms L')

noncomputable def fTOK : L'.Formula Empty :=
  fo% (∀ r1, ∀ r2, ∀ a, (S.kd Kind.rule)(r1) → (S.kd Kind.rule)(r2) → (fInRule S)⟨r1, a⟩ →
      (S.kd Kind.relAtom)(a) → (fNameEq S)⟨a, r2⟩ → (S.T)(r1, r2)) ∧
    (∀ r1, ∀ r2, ∀ r3, (S.T)(r1, r2) → (S.T)(r2, r3) → (S.T)(r1, r3)) ∧
    (∀ r1, ∀ r1', ∀ r2, (S.kd Kind.rule)(r1') → (fNameEq S)⟨r1, r1'⟩ → (S.T)(r1, r2) →
      (S.T)(r1', r2))

noncomputable def fRec {α : Type} (r a : α) : L'.Formula α :=
  fo%[r, a] ∃ r2, (S.kd Kind.rule)(r2) ∧ (fNameEq S)⟨a, r2⟩ ∧ (S.T)(r, r2) ∧ (S.T)(r2, r)

noncomputable def fLIN : L'.Formula Empty :=
  fo% ∀ r, ∀ a, ∀ a', (S.kd Kind.rule)(r) → (fInRule S)⟨r, a⟩ → (fInRule S)⟨r, a'⟩ →
    (S.kd Kind.relAtom)(a) → (S.kd Kind.relAtom)(a') → (fRec S)⟨r, a⟩ → (fRec S)⟨r, a'⟩ → a ≐ a'

noncomputable def fArityM {α : Type} (d am : α) : L'.Formula α :=
  fo%[d, am] (S.kd Kind.decl)(d) ∧ (S.kd Kind.arity)(am) ∧ (S.lt)(d, am) ∧
    ∀ z, (S.lt)(d, z) → (S.lt)(z, am) → ¬ (fKP S Kind.IsMarker)⟨z⟩

noncomputable def fWFB : L'.Formula Empty :=
  fo% (∀ d1, ∀ d2, (S.kd Kind.decl)(d1) → (S.kd Kind.decl)(d2) → (fNameEq S)⟨d1, d2⟩ → d1 ≐ d2) ∧
    (∃ d, ∃ pa, ∃ am, (S.kd Kind.ans)(pa) ∧ (fNameEq S)⟨d, pa⟩ ∧ (fArityM S)⟨d, am⟩ ∧
      ∀ t, ¬ (fDigOf S)⟨am, t⟩) ∧
    (∀ r, (S.kd Kind.rule)(r) →
      (∃ d, ∃ am, (fNameEq S)⟨d, r⟩ ∧ (fArityM S)⟨d, am⟩ ∧
        (∀ h, ((S.kd Kind.head)(h) ∧ (fInRule S)⟨r, h⟩) → ∃ t, (fDigOf S)⟨am, t⟩ ∧ (S.D)(h, t)) ∧
        (∀ t, (fDigOf S)⟨am, t⟩ → ∃ h, ((S.kd Kind.head)(h) ∧ (fInRule S)⟨r, h⟩) ∧ (S.D)(h, t))) ∧
      (∃ a, (fKP S isAtomK)⟨a⟩ ∧ (fInRule S)⟨r, a⟩) ∧
      (∀ h, (S.kd Kind.head)(h) → (fInRule S)⟨r, h⟩ →
        ∃ o, (fKP S isBodyVarK)⟨o⟩ ∧ (fInRule S)⟨r, o⟩ ∧ (fNameEq S)⟨h, o⟩) ∧
      (∀ a, (fInRule S)⟨r, a⟩ → (S.kd Kind.relAtom)(a) →
        ∃ d, ∃ am, (fNameEq S)⟨d, a⟩ ∧ (fArityM S)⟨d, am⟩ ∧
          (∀ y, ((S.kd Kind.arg)(y) ∧ (fInAtom S)⟨a, y⟩) → ∃ t, (fDigOf S)⟨am, t⟩ ∧ (S.D)(y, t)) ∧
          (∀ t, (fDigOf S)⟨am, t⟩ → ∃ y, ((S.kd Kind.arg)(y) ∧ (fInAtom S)⟨a, y⟩) ∧ (S.D)(y, t))))

noncomputable def fSrc : L'.Formula Empty :=
  fDOK S ⊓ (fEOK S ⊓ (fTOK S ⊓ (fLIN S ⊓ (fWFB S ⊓
    fo% ∃ r0, (S.kd Kind.rule)(r0) ∧ (∀ x, ((S.Act)(x) ↔ x ≐ r0)) ∧ (fRootOK S)⟨r0⟩ ∧
      (fFrameOK S S.Th)⟨r0⟩ ∧ (fNewPend S S.Pend)⟨r0⟩ ∧ ∀ b, ¬ (S.Par)(r0, b)))))

noncomputable def fTgt : L'.Formula Empty :=
  fo% ∃ r, (S.Act)(r) ∧ (∀ b, ¬ (S.Par)(r, b)) ∧
    ∀ b, (fInRule S)⟨r, b⟩ → (S.kd Kind.relAtom)(b) → ¬ (S.Pend)(b)

section Realize

variable {S} {l : List Token} {σ : St} {M : L'.Structure (Fin l.length)}

theorem realize_fTOK (hI : Interp S l σ M) (v : Empty → Fin l.length) :
    Formula.Realize (fTOK S) v ↔ TOK l σ.D σ.T := by
  real_simp [fTOK, realize_fInRule hI, realize_fNameEq hI, hI.kd, hI.T, TOK]

theorem realize_fRec (hI : Interp S l σ M) {α : Type} (r a : α) (v : α → Fin l.length) :
    (fRec S r a).Realize v ↔ Rec l σ.D σ.T (v r) (v a) := by
  real_simp [fRec, realize_fNameEq hI, hI.kd, hI.T, Rec]

theorem realize_fLIN (hI : Interp S l σ M) (v : Empty → Fin l.length) :
    Formula.Realize (fLIN S) v ↔ LIN l σ.D σ.T := by
  real_simp [fLIN, realize_fInRule hI, realize_fRec hI, hI.kd, Formula.realize_equal, LIN]

theorem realize_fArityM (hI : Interp S l σ M) {α : Type} (d am : α) (v : α → Fin l.length) :
    (fArityM S d am).Realize v ↔ ArityM l (v d) (v am) := by
  real_simp [fArityM, realize_fKP hI, hI.kd, hI.lt, ArityM]

theorem realize_fWFB (hI : Interp S l σ M) (v : Empty → Fin l.length) :
    Formula.Realize (fWFB S) v ↔ WFB l σ.D := by
  real_simp [fWFB, realize_fNameEq hI, realize_fArityM hI, realize_fDigOf hI, realize_fInRule hI,
    realize_fKP hI, realize_fInAtom hI, hI.kd, hI.D, Formula.realize_equal, WFB]

theorem realize_fSrc (hI : Interp S l σ M) (v : Empty → Fin l.length) :
    Formula.Realize (fSrc S) v ↔ Src l σ := by
  simp only [fSrc, Formula.realize_inf, realize_fDOK hI, realize_fEOK hI, realize_fTOK hI,
    realize_fLIN hI, realize_fWFB hI, Src]
  real_simp [realize_fRootOK hI, realize_fFrameOK hI hI.Th', realize_fNewPend hI hI.Pend, hI.kd,
    hI.Act, hI.Par, Formula.realize_equal]

theorem realize_fTgt (hI : Interp S l σ M) (v : Empty → Fin l.length) :
    Formula.Realize (fTgt S) v ↔ Tgt l σ := by
  real_simp [fTgt, realize_fInRule hI, hI.kd, hI.Act, hI.Par, hI.Pend, Tgt]

end Realize

end FCD
