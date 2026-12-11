import Proof.Kernel2

/-!
# The certificate formulas

Formulas expressing, for the presentation of a well-formed structure, the certificate
conditions `Pres.CAx`, `Pres.Links`, `Pres.HIBE`, `Pres.HomE`, `Pres.CertCrit` and
`Pres.CertU`. They are generic in the number `m` of copies and in the atoms used for the
guessed closure, order and homomorphism.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

namespace Kr

variable {k m : ℕ} {Pm : Type} [DecidableEq Pm]

section Builders

variable (sv : Fin m → Pm) (nbv : Pm)
  (eA oA : Option (Fin m) → Option (Fin m) → V Pm → V Pm → V Pm → V Pm → (L' k).Formula (V Pm))
  (hA : Option (Fin m) → V Pm → V Pm → (L' k).Formula (V Pm))

local notation "#" n => (Sum.inr n : V Pm)

/-- The generators of the closure. -/
noncomputable def genF (c c' : Option (Fin m)) (x p x' p' : V Pm) : (L' k).Formula (V Pm) :=
  validF x p ⊓ (validF x' p' ⊓
    ((boolF (decide (c = c')) ⊓ (sameF x p x' p' ⊓ isVarF x p)) ⊔
      ((∼(isVarF x p) ⊓ sameF x p x' p') ⊔
        ((Formula.iSup fun i : Fin m => boolF (decide (c = none)) ⊓ (eqF x (.inl (sv i)) ⊓
          (boolF (decide (c' = some i)) ⊓ (eqF x' (.inl nbv) ⊓ eqF p p')))) ⊔
         (Formula.iSup fun i : Fin m => boolF (decide (c' = none)) ⊓ (eqF x' (.inl (sv i)) ⊓
          (boolF (decide (c = some i)) ⊓ (eqF x (.inl nbv) ⊓ eqF p p'))))))))

/-- Symmetry of the closure. -/
noncomputable def cax1F : (L' k).Formula (V Pm) :=
  Formula.iInf fun c => allN 1 (allN 2 (Formula.iInf fun c' => allN 3 (allN 4
    ((validF (#1) (#2)).imp ((validF (#3) (#4)).imp
      ((eA c c' (#1) (#2) (#3) (#4)).imp (eA c' c (#3) (#4) (#1) (#2))))))))

/-- Transitivity of the closure. -/
noncomputable def cax2F : (L' k).Formula (V Pm) :=
  Formula.iInf fun c => allN 1 (allN 2 (Formula.iInf fun c' => allN 3 (allN 4
    (Formula.iInf fun c'' => allN 5 (allN 6
      ((validF (#1) (#2)).imp ((validF (#3) (#4)).imp ((validF (#5) (#6)).imp
        ((eA c c' (#1) (#2) (#3) (#4)).imp ((eA c' c'' (#3) (#4) (#5) (#6)).imp
          (eA c c'' (#1) (#2) (#5) (#6))))))))))))

/-- Irreflexivity of the order. -/
noncomputable def cax3F : (L' k).Formula (V Pm) :=
  Formula.iInf fun c => allN 1 (allN 2
    ((validF (#1) (#2)).imp (∼(oA c c (#1) (#2) (#1) (#2)))))

/-- Transitivity of the order. -/
noncomputable def cax4F : (L' k).Formula (V Pm) :=
  Formula.iInf fun c => allN 1 (allN 2 (Formula.iInf fun c' => allN 3 (allN 4
    (Formula.iInf fun c'' => allN 5 (allN 6
      ((validF (#1) (#2)).imp ((validF (#3) (#4)).imp ((validF (#5) (#6)).imp
        ((oA c c' (#1) (#2) (#3) (#4)).imp ((oA c' c'' (#3) (#4) (#5) (#6)).imp
          (oA c c'' (#1) (#2) (#5) (#6))))))))))))

/-- Totality of the order. -/
noncomputable def cax5F : (L' k).Formula (V Pm) :=
  Formula.iInf fun c => allN 1 (allN 2 (Formula.iInf fun c' => allN 3 (allN 4
    ((validF (#1) (#2)).imp ((validF (#3) (#4)).imp
      (oA c c' (#1) (#2) (#3) (#4) ⊔ ((boolF (decide (c = c')) ⊓ (eqF (#1) (#3) ⊓ eqF (#2) (#4))) ⊔
        oA c' c (#3) (#4) (#1) (#2))))))))

/-- The order witnesses that the closure is generated. -/
noncomputable def cax6F : (L' k).Formula (V Pm) :=
  Formula.iInf fun c => allN 1 (allN 2 (Formula.iInf fun c' => allN 3 (allN 4
    ((validF (#1) (#2)).imp ((validF (#3) (#4)).imp ((eA c' c (#3) (#4) (#1) (#2)).imp
      ((oA c' c (#3) (#4) (#1) (#2)).imp (Formula.iSup fun c'' => exN 5 (exN 6
        (genF sv nbv c'' c (#5) (#6) (#1) (#2) ⊓ (eA c'' c (#5) (#6) (#1) (#2) ⊓
          oA c'' c (#5) (#6) (#1) (#2))))))))))))

/-- The axioms of the guessed closure and order. -/
noncomputable def caxF : (L' k).Formula (V Pm) :=
  cax1F eA ⊓ (cax2F eA ⊓ (cax3F oA ⊓ (cax4F oA ⊓ (cax5F oA ⊓ cax6F sv nbv eA oA))))

/-- The guessed closure links two distinct constants. -/
noncomputable def linksF : (L' k).Formula (V Pm) :=
  Formula.iSup fun c => exN 1 (exN 2 (Formula.iSup fun c' => exN 3 (exN 4
    (validF (#1) (#2) ⊓ (validF (#3) (#4) ⊓ (eA c c' (#1) (#2) (#3) (#4) ⊓
      (∼(isVarF (#1) (#2)) ⊓ (∼(isVarF (#3) (#4)) ⊓ ∼(sameF (#1) (#2) (#3) (#4))))))))))

/-- The body atoms of the unfolding. -/
noncomputable def bodyF (c : Option (Fin m)) (x : V Pm) : (L' k).Formula (V Pm) :=
  isPosF x ⊓ ((boolF (decide (c = none))).imp (Formula.iInf fun i => ∼(eqF x (.inl (sv i)))))

/-- The head is in the body, modulo the guessed closure. -/
noncomputable def hibeF : (L' k).Formula (V Pm) :=
  Formula.iSup fun c => exN 1 (bodyF sv c (#1) ⊓ (spaF (#1) (.inl nbv) ⊓
    allN 2 ((validF (.inl nbv) (#2)).imp (eA c none (#1) (#2) (.inl nbv) (#2)))))

/-- Totality of the homomorphism. -/
noncomputable def hom1F : (L' k).Formula (V Pm) :=
  allN 1 ((isPosF (#1)).imp (Formula.iSup fun c => exN 2 (bodyF sv c (#2) ⊓ hA c (#1) (#2))))

/-- Predicates and arities are preserved. -/
noncomputable def hom2F : (L' k).Formula (V Pm) :=
  allN 1 (Formula.iInf fun c => allN 2 ((isPosF (#1)).imp ((hA c (#1) (#2)).imp
    ((bodyF sv c (#2)).imp (spaF (#1) (#2))))))

/-- Variables are mapped consistently. -/
noncomputable def hom3F : (L' k).Formula (V Pm) :=
  allN 1 (Formula.iInf fun c => allN 2 (allN 3 (Formula.iInf fun d => allN 4 (allN 5 (allN 6
    ((isPosF (#1)).imp ((isPosF (#3)).imp ((hA c (#1) (#2)).imp ((bodyF sv c (#2)).imp
      ((hA d (#3) (#4)).imp ((bodyF sv d (#4)).imp ((validF (#1) (#5)).imp ((validF (#3) (#6)).imp
        ((isVarF (#1) (#5)).imp ((sameF (#1) (#5) (#3) (#6)).imp
          (eA c d (#2) (#5) (#4) (#6)))))))))))))))))

/-- Constants are fixed. -/
noncomputable def hom4F : (L' k).Formula (V Pm) :=
  allN 1 (Formula.iInf fun c => allN 2 (allN 5
    ((isPosF (#1)).imp ((hA c (#1) (#2)).imp ((bodyF sv c (#2)).imp ((validF (#1) (#5)).imp
      ((∼(isVarF (#1) (#5))).imp (eA c none (#2) (#5) (#1) (#5)))))))))

/-- The head is mapped to the head. -/
noncomputable def hom5F : (L' k).Formula (V Pm) :=
  allN 1 (Formula.iInf fun c => allN 2 (allN 5 (allN 6
    ((isPosF (#1)).imp ((hA c (#1) (#2)).imp ((bodyF sv c (#2)).imp ((validF (#1) (#5)).imp
      ((validF (.inl nbv) (#6)).imp ((isVarF (#1) (#5)).imp ((sameF (#1) (#5) (.inl nbv) (#6)).imp
        (eA c none (#2) (#5) (.inl nbv) (#6))))))))))))

/-- The guessed homomorphism. -/
noncomputable def homF : (L' k).Formula (V Pm) :=
  hom1F sv hA ⊓ (hom2F sv hA ⊓ (hom3F sv eA hA ⊓ (hom4F sv eA hA ⊓ hom5F sv nbv eA hA)))

/-- The certificate of the criterion for a tuple. -/
noncomputable def certCritF : (L' k).Formula (V Pm) :=
  (Formula.iSup fun i => ∼(spaF (.inl (sv i)) (.inl nbv))) ⊔
    (caxF sv nbv eA oA ⊓ (linksF eA ⊔ (hibeF sv nbv eA ⊔ homF sv nbv eA hA)))

end Builders

end Kr

end Problem
