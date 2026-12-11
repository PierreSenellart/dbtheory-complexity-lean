import Proof.MemDefs

/-!
# Membership: the expansion
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Sentences

variable {K : FirstOrder.Language.{0, 0}} {γ : Type}

/-- Well-formedness of the represented instance, as a sentence (given `Spec.WF`). -/
noncomputable def wfmS : (BL K).Sentence :=
  fo% (∀ q, ∀ o, (g1 cgQry)⟨q⟩ ∧ (g2 cgTup)⟨o, q⟩ →
        ∃ a, ∃ o', (g2 cgInb)⟨a, q⟩ ∧ (g2 cgArg)⟨o', a⟩ ∧ sameValF⟨o, o'⟩) ∧
    (∀ b, ∀ b', ∀ a, ∀ a', kindF⟨b⟩ ∧ kindF⟨b'⟩ ∧ (g2 cgInb)⟨a, b⟩ ∧ (g2 cgInb)⟨a', b'⟩ ∧
        sameValF⟨a, a'⟩ → (sameLenF cgArg)⟨a, a'⟩) ∧
    (∀ q, ∀ b, (g1 cgQry)⟨q⟩ ∧ ((g1 cgPex)⟨b⟩ ∨ (g1 cgNex)⟨b⟩) → (sameLenF cgTup)⟨b, q⟩)

/-- The relation variable of the expansion's block. -/
noncomputable def rF (x y : γ) : (BL xBlock.lang).Formula γ := kR xSym x y

/-- The relation variable of copy `k`. -/
noncomputable def rkF {n : ℕ} (k : Fin n) (x y : γ) : (BL (xBlock.replicate n).lang).Formula γ :=
  kR (xBlock.replicateSym k xSym) x y

/-- The domain of singletons. -/
noncomputable def domS : (BL xBlock.lang).Sentence :=
  fo% ∃ u, ∀ x, ∀ y, (rF⟨x, y⟩ ↔ geq⟨x, u⟩ ∧ geq⟨y, u⟩)

/-- The domain of product elements. -/
noncomputable def domV : (BL xBlock.lang).Sentence :=
  fo% (∀ b, factorF⟨b⟩ → ∃ o, rF⟨b, o⟩) ∧ (∀ b, ∀ o, ∀ o', rF⟨b, o⟩ ∧ rF⟨b, o'⟩ → geq⟨o, o'⟩) ∧
    (∀ b, ∀ o, rF⟨b, o⟩ → factorF⟨b⟩)

/-- The domain of product facts. -/
noncomputable def domC : (BL xBlock.lang).Sentence :=
  fo% (∀ b, factorF⟨b⟩ → ∃ a, rF⟨b, a⟩) ∧ (∀ b, ∀ a, ∀ a', rF⟨b, a⟩ ∧ rF⟨b, a'⟩ → geq⟨a, a'⟩) ∧
    (∀ b, ∀ a, rF⟨b, a⟩ → factorF⟨b⟩ ∧ (g2 cgInb)⟨a, b⟩) ∧
    (∀ b, ∀ b', ∀ a, ∀ a', rF⟨b, a⟩ ∧ rF⟨b', a'⟩ → sameValF⟨a, a'⟩ ∧ (sameLenF cgArg)⟨a, a'⟩)

/-- `bad`: the structure is not well-formed, or the instance it represents is not. -/
noncomputable def badS : (BL (xBlock.replicate 1).lang).Sentence :=
  ∼(liftS wfSentence) ⊔ ∼wfmS

/-- `argOf f c s`: the product element `f` is the argument at position `s` of the fact `c`. -/
noncomputable def argOfS : (BL (xBlock.replicate 3).lang).Sentence :=
  fo% ∃ p, (rkF 2)⟨p, p⟩ ∧ (g1 cgPt)⟨p⟩ ∧ ∀ b, ∀ o, ∀ a,
    factorF⟨b⟩ ∧ (rkF 0)⟨b, o⟩ ∧ (rkF 1)⟨b, a⟩ → (g2 cgArg)⟨o, a⟩ ∧ (g2 cgIdx)⟨o, p⟩

/-- `tupOf f s`: the product element `f` is the entry at position `s` of the product tuple. -/
noncomputable def tupOfS : (BL (xBlock.replicate 2).lang).Sentence :=
  fo% ∃ p, (rkF 1)⟨p, p⟩ ∧ (g1 cgPt)⟨p⟩ ∧ ∀ b, ∀ o,
    factorF⟨b⟩ ∧ (rkF 0)⟨b, o⟩ → (g2 cgTup)⟨o, b⟩ ∧ (g2 cgIdx)⟨o, p⟩

/-- `eqv f f'`: the two product elements are the same. -/
noncomputable def eqvS : (BL (xBlock.replicate 2).lang).Sentence :=
  fo% ∀ b, ∀ o, ∀ o', factorF⟨b⟩ ∧ (rkF 0)⟨b, o⟩ ∧ (rkF 1)⟨b, o'⟩ → sameValF⟨o, o'⟩

/-- `nb s`: `s` is a negative block. -/
noncomputable def nbS : (BL (xBlock.replicate 1).lang).Sentence :=
  fo% ∃ u, (rkF 0)⟨u, u⟩ ∧ (g1 cgNex)⟨u⟩

/-- `fact c sb sa`: `sa` is an atom of the block `sb` with the name and arity of `c`. -/
noncomputable def factS : (BL (xBlock.replicate 3).lang).Sentence :=
  fo% ∃ b, ∃ a, (rkF 1)⟨b, b⟩ ∧ (rkF 2)⟨a, a⟩ ∧ (g2 cgInb)⟨a, b⟩ ∧
    ∀ b', ∀ a', (rkF 0)⟨b', a'⟩ → sameValF⟨a', a⟩ ∧ (sameLenF cgArg)⟨a', a⟩

/-- `argAt so sa sp`: `so` is the argument entry of `sa` at position `sp`. -/
noncomputable def argAtS : (BL (xBlock.replicate 3).lang).Sentence :=
  fo% ∃ o, ∃ a, ∃ p, (rkF 0)⟨o, o⟩ ∧ (rkF 1)⟨a, a⟩ ∧ (rkF 2)⟨p, p⟩ ∧ (g2 cgArg)⟨o, a⟩ ∧
    (g2 cgIdx)⟨o, p⟩ ∧ (g1 cgPt)⟨p⟩

/-- `tupAt so sb sp`: `so` is the tuple entry of `sb` at position `sp`. -/
noncomputable def tupAtS : (BL (xBlock.replicate 3).lang).Sentence :=
  fo% ∃ o, ∃ b, ∃ p, (rkF 0)⟨o, o⟩ ∧ (rkF 1)⟨b, b⟩ ∧ (rkF 2)⟨p, p⟩ ∧ (g2 cgTup)⟨o, b⟩ ∧
    (g2 cgIdx)⟨o, p⟩ ∧ (g1 cgPt)⟨p⟩

/-- `samev so so'`: the two elements carry the same number. -/
noncomputable def samevS : (BL (xBlock.replicate 2).lang).Sentence :=
  fo% ∃ o, ∃ o', (rkF 0)⟨o, o⟩ ∧ (rkF 1)⟨o', o'⟩ ∧ sameValF⟨o, o'⟩

end Sentences

/-- The defining sentences of the expanded vocabulary. -/
noncomputable def relS : ∀ {n : ℕ}, Proof.XL.Relations n → (Fin n → XT) →
    (BL (xBlock.replicate n).lang).Sentence
  | _, .bad, τ => if τ 0 = .s then badS else ⊥
  | _, .isC, τ => if τ 0 = .c then ⊤ else ⊥
  | _, .argOf, τ => if τ 0 = .v ∧ τ 1 = .c ∧ τ 2 = .s then argOfS else ⊥
  | _, .tupOf, τ => if τ 0 = .v ∧ τ 1 = .s then tupOfS else ⊥
  | _, .eqv, τ => if τ 0 = .v ∧ τ 1 = .v then eqvS else ⊥
  | _, .nb, τ => if τ 0 = .s then nbS else ⊥
  | _, .fact, τ => if τ 0 = .c ∧ τ 1 = .s ∧ τ 2 = .s then factS else ⊥
  | _, .argAt, τ => if τ 0 = .s ∧ τ 1 = .s ∧ τ 2 = .s then argAtS else ⊥
  | _, .tupAt, τ => if τ 0 = .s ∧ τ 1 = .s ∧ τ 2 = .s then tupAtS else ⊥
  | _, .samev, τ => if τ 0 = .s ∧ τ 1 = .s then samevS else ⊥

/-- The domains. -/
noncomputable def domX : XT → (BL xBlock.lang).Sentence
  | .s => domS
  | .v => domV
  | .c => domC

/-! ### Reading the block -/

section ReadBlock

variable {A : Type}

/-- The relation of an assignment. -/
def Rr (ρ : xBlock.Assignment A) (x y : A) : Prop := ρ () ![x, y]

theorem relMap_xSym (ρ : xBlock.Assignment A) (x y : A) :
    @RelMap xBlock.lang A (xBlock.structure ρ) 2 xSym ![x, y] ↔ Rr ρ x y := by
  change ρ () (fun j => ![x, y] (Fin.cast rfl j)) ↔ ρ () ![x, y]
  rfl

theorem relMap_rep {n : ℕ} (k : Fin n) (ρs : Fin n → xBlock.Assignment A) (x y : A) :
    @RelMap (xBlock.replicate n).lang A ((xBlock.replicate n).structure (xBlock.replicateAssign ρs))
      2 (xBlock.replicateSym k xSym) ![x, y] ↔ Rr (ρs k) x y :=
  (xBlock.relMap_replicateSym k xSym ρs ![x, y]).trans (relMap_xSym _ x y)

end ReadBlock

end Proof
