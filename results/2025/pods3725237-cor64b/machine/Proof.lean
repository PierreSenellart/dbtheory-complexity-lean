import Spec
import Proof.PolyTime

/-!
# Corollary 6.4 (2): minimization of forest-shaped (U)CRPQs is `PSPACE`-hard

The paper derives the result from the `PSPACE`-hardness of regular-language containment
together with a reduction from containment to minimization (Lemma 6.3) that marks the queries
with fresh letters. We follow the same route, starting from the library's `PSPACE`-hard problem
`TQBFCNF` (true quantified formulas `∃ x₀ ∀ y₀ ⋯ ∃ x_{n-1} ∀ y_{n-1}, ψ` with `ψ` in CNF):

1. **Containment** (`Proof.Game`, `Proof.Words`, `Proof.Blocks`). The formula is false exactly
   when some word encodes a winning strategy of the universal player: the sequence of the plays
   against all `2ⁿ` choices of the `x`'s, in the order of a binary counter, each play followed
   by a marker naming a clause it falsifies. `L1RE` is the language of sequences of blocks ending
   with all `x`'s set, `ErrRE` a polynomial union of local error patterns (wrong first block,
   wrong increment of the counter, inconsistent answer of the universal player, wrong marker).
   So the formula is true exactly when `L(L1RE) ⊆ L(ErrRE)`.
2. **Minimization** (`Proof.Gadget`). With fresh letters `H`, `D`, `C`, the forest-shaped
   Boolean CRPQ `(x —H L₁ D→ y) ∧ (x' —H (L₂ + C) D→ y')` is equivalent to a (U)CRPQ with at most
   one atom per disjunct exactly when `L₁ ⊆ L₂`.
3. **Polynomial time** (`Proof.PolyTime`): regular expressions are encoded by their preorder
   tokens, which are computed by list operations.

Formulas with free variables are sent to a fixed no-instance (`PolyTimeReducible.of_guard`).
-/

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL CRPQMin Problem

namespace CRPQMin

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem wrapT_eq (H D : ℕ) (R : RegularExpression ℕ) :
    rtoks (wrap H D R) = compT :: ((compT :: (charT H :: rtoks R)) ++ [charT D]) := rfl

theorem wrap_poly {H D : γ → ℕ} {R : γ → RegularExpression ℕ}
    (hH : ComputableInPolyTime H encIn encNat) (hD : ComputableInPolyTime D encIn encNat)
    (hR : ComputableInPolyTime (fun x => rtoks (R x)) encIn (encList encTok)) :
    ComputableInPolyTime (fun x => wrap (H x) (D x) (R x)) encIn Spec.encRE := by
  apply polyTime_of_rtoks
  simp only [wrapT_eq]
  have hHt : ComputableInPolyTime (fun x => charT (H x)) encIn encTok := charT_poly hH
  have hDt : ComputableInPolyTime (fun x => [charT (D x)]) encIn (encList encTok) :=
    (ComputableInPolyTime.cons _).comp ((charT_poly hD).prod (ComputableInPolyTime.const []))
  exact consT_poly compT (appT_poly (consT_poly compT
    ((ComputableInPolyTime.cons _).comp (hHt.prod hR))) hDt)

abbrev In := List (ℕ × ℕ) × CNF ℕ

theorem n_poly : ComputableInPolyTime (fun x : In => x.1.length) encPrenexCNF encUnary := by
  fun_prop

theorem m_poly : ComputableInPolyTime (fun x : In => x.2.length) encPrenexCNF encUnary := by
  fun_prop

theorem xs_poly :
    ComputableInPolyTime (fun x : In => QBF.roundVars x.1) encPrenexCNF (encList encNat) := by
  unfold QBF.roundVars; fun_prop

theorem psi_poly : ComputableInPolyTime (fun x : In => x.2) encPrenexCNF
    (encList (encList (encPair encNat encBool))) :=
  ComputableInPolyTime.snd _ _

theorem alphabet_poly :
    ComputableInPolyTime (fun x : In => Finset.range (x.2.length + 5)) encPrenexCNF
      Spec.encAlphabet := by
  have h : ComputableInPolyTime (fun x : In => (List.range (x.2.length + 5)).map fun i => i)
      encPrenexCNF (encList encNat) := by fun_prop
  refine h.of_enc_eq fun x => ?_
  simp only [List.map_id']
  change encList encNat ((Finset.range (x.2.length + 5)).sort (· ≤ ·)) = _
  rw [Finset.sort_range]

theorem L1_poly : ComputableInPolyTime (fun x : In => rtoks (L1RE x.1.length x.2.length))
    encPrenexCNF (encList encTok) := by
  simp only [rtoks_L1RE]
  exact L1T_poly n_poly m_poly

theorem Err_poly : ComputableInPolyTime (fun x : In =>
    rtoks (RegularExpression.plus (ErrRE x.1.length x.2.length (QBF.roundVars x.1) x.2)
      (.char (x.2.length + 4)))) encPrenexCNF (encList encTok) := by
  have h : ∀ x : In, rtoks (RegularExpression.plus (ErrRE x.1.length x.2.length
      (QBF.roundVars x.1) x.2) (.char (x.2.length + 4))) =
      plusT :: (ErrT x.1.length x.2.length (QBF.roundVars x.1) x.2 ++ [charT (x.2.length + 4)]) := by
    intro x; rw [rtoks, rtoks_ErrRE]; rfl
  simp only [h]
  have hC : ComputableInPolyTime (fun x : In => [charT (x.2.length + 4)]) encPrenexCNF
      (encList encTok) := by fun_prop
  exact consT_poly plusT (appT_poly (ErrT_poly n_poly m_poly xs_poly psi_poly) hC)

theorem reduceInst_poly : ComputableInPolyTime reduceInst encPrenexCNF Spec.enc := by
  have hH : ComputableInPolyTime (fun x : In => x.2.length + 2) encPrenexCNF encNat := by fun_prop
  have hD : ComputableInPolyTime (fun x : In => x.2.length + 3) encPrenexCNF encNat := by fun_prop
  have hat1 : ComputableInPolyTime (fun x : In =>
      (⟨0, wrap (x.2.length + 2) (x.2.length + 3) (L1RE x.1.length x.2.length), 1⟩ : Atom))
      encPrenexCNF Spec.encAtom :=
    Spec.encAtom_mk_polyTime (ComputableInPolyTime.const 0) (wrap_poly hH hD L1_poly)
      (ComputableInPolyTime.const 1)
  have hat2 : ComputableInPolyTime (fun x : In =>
      (⟨2, wrap (x.2.length + 2) (x.2.length + 3)
        (.plus (ErrRE x.1.length x.2.length (QBF.roundVars x.1) x.2) (.char (x.2.length + 4))),
        3⟩ : Atom)) encPrenexCNF Spec.encAtom :=
    Spec.encAtom_mk_polyTime (ComputableInPolyTime.const 2) (wrap_poly hH hD Err_poly)
      (ComputableInPolyTime.const 3)
  have hatoms := (ComputableInPolyTime.cons _).comp (hat1.prod
    ((ComputableInPolyTime.cons _).comp (hat2.prod (ComputableInPolyTime.const []))))
  have hq := Spec.encCRPQ_mk_polyTime (ComputableInPolyTime.const []) hatoms
  have hquery := (ComputableInPolyTime.cons _).comp (hq.prod (ComputableInPolyTime.const []))
  exact Spec.encInstance_mk_polyTime alphabet_poly hquery (ComputableInPolyTime.const 1)

theorem closedTest_poly : ComputableInPolyTime closedTest encPrenexCNF encBool := by
  unfold closedTest QBF.roundVars
  simp only [List.decide_mem_eq_any]
  fun_prop

end CRPQMin

theorem main : MainStatement := by
  intro q
  exact TQBFCNF_pspaceHard.trans (PolyTimeReducible.of_guard noInst closedTest_poly
    reduceInst_poly (noInst_not_yes q) (reduce_correct q))
