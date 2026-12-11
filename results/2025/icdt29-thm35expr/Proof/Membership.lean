import Proof.Formulas
import DescriptiveComplexity.SecondOrderTransitiveClosureFree

/-!
# Membership in PSPACE

The SO(TC) specification of the walk (order-free), and the proof that it defines
`wellFormed q ⊓ problem q`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

/-- The block of the walk: `th i` (binary), `pv i` (unary), `pend` (unary), `corr` and `rch`
(binary). -/
def wBlock (n : ℕ) : SOBlock where
  ι := Fin n ⊕ Fin n ⊕ Unit ⊕ Unit ⊕ Unit
  arity
    | .inl _ => 2
    | .inr (.inl _) => 1
    | .inr (.inr (.inl _)) => 1
    | .inr (.inr (.inr (.inl _))) => 2
    | .inr (.inr (.inr (.inr _))) => 2

/-- The vocabulary of the endpoint sentences. -/
abbrev L1 (n : ℕ) : FirstOrder.Language.{0, 0} := Language.fcProgram.sum (wBlock n).lang

/-- The vocabulary of the transition sentence. -/
abbrev L2 (n : ℕ) : FirstOrder.Language.{0, 0} := (L1 n).sum (wBlock n).lang

/-- The block symbols. -/
def bTh {n : ℕ} (i : Fin n) : (wBlock n).lang.Relations 2 := ⟨.inl i, rfl⟩
def bPv {n : ℕ} (i : Fin n) : (wBlock n).lang.Relations 1 := ⟨.inr (.inl i), rfl⟩
def bPend {n : ℕ} : (wBlock n).lang.Relations 1 := ⟨.inr (.inr (.inl ())), rfl⟩
def bCorr {n : ℕ} : (wBlock n).lang.Relations 2 := ⟨.inr (.inr (.inr (.inl ()))), rfl⟩
def bRch {n : ℕ} : (wBlock n).lang.Relations 2 := ⟨.inr (.inr (.inr (.inr ()))), rfl⟩

/-- The symbols of the endpoint sentences. -/
def sig1 (n : ℕ) : Sig (L1 n) n where
  base R := Sum.inl R
  pend := Sum.inr bPend
  th i := Sum.inr (bTh i)
  pv i := Sum.inr (bPv i)
  corr := Sum.inr bCorr
  rch := Sum.inr bRch

/-- The current state, in the transition sentence. -/
def sigC (n : ℕ) : Sig (L2 n) n where
  base R := Sum.inl (Sum.inl R)
  pend := Sum.inl (Sum.inr bPend)
  th i := Sum.inl (Sum.inr (bTh i))
  pv i := Sum.inl (Sum.inr (bPv i))
  corr := Sum.inl (Sum.inr bCorr)
  rch := Sum.inl (Sum.inr bRch)

/-- The next state, in the transition sentence. -/
def sigN (n : ℕ) : Sig (L2 n) n where
  base R := Sum.inl (Sum.inl R)
  pend := Sum.inr bPend
  th i := Sum.inr (bTh i)
  pv i := Sum.inr (bPv i)
  corr := Sum.inr bCorr
  rch := Sum.inr bRch

/-- **The specification.** -/
noncomputable def wSpec (q : Problem.Param) : SOTCSpecFree Language.fcProgram where
  B := wBlock (nF q.w)
  step := stepFF q.w (sigC _) (sigN _)
  src := (LHom.sumInl : Language.fcProgram →ᴸ L1 (nF q.w)).onSentence (Spec.wfSentence q) ⊓
    corrOKF (sig1 _) ⊓ boolFF (sig1 _) q.alphabetSize ⊓ linFF (sig1 _) ⊓ initFF q.w (sig1 _)
  tgt := tgtFF (sig1 _)

variable {A : Type} [Language.fcProgram.Structure A]

/-- Reading a state as a record. -/
def toRec {n : ℕ} (ρ : (wBlock n).Assignment A) : WRec A n where
  pend a := ρ (.inr (.inr (.inl ()))) ![a]
  th i r v := ρ (.inl i) ![r, v]
  pv i p := ρ (.inr (.inl i)) ![p]
  corr x y := ρ (.inr (.inr (.inr (.inl ())))) ![x, y]
  rch x y := ρ (.inr (.inr (.inr (.inr ())))) ![x, y]

/-- Writing a record as a state. -/
def ofRec {n : ℕ} (W : WRec A n) : (wBlock n).Assignment A
  | .inl i => fun (xs : Fin 2 → A) => W.th i (xs 0) (xs 1)
  | .inr (.inl i) => fun (xs : Fin 1 → A) => W.pv i (xs 0)
  | .inr (.inr (.inl _)) => fun (xs : Fin 1 → A) => W.pend (xs 0)
  | .inr (.inr (.inr (.inl _))) => fun (xs : Fin 2 → A) => W.corr (xs 0) (xs 1)
  | .inr (.inr (.inr (.inr _))) => fun (xs : Fin 2 → A) => W.rch (xs 0) (xs 1)

theorem toRec_ofRec {n : ℕ} (W : WRec A n) : toRec (ofRec W) = W := rfl

theorem sig1_ok {n : ℕ} (ρ : (wBlock n).Assignment A) :
    @Sig.OK (L1 n) n (sig1 n) A ((wBlock n).structure₁ (L := Language.fcProgram) ρ) _ (toRec ρ) := by
  letI := (wBlock n).structure₁ (L := Language.fcProgram) ρ
  refine ⟨fun R xs => Iff.rfl, fun a => Iff.rfl, fun i r v => Iff.rfl, fun i p => Iff.rfl,
    fun x y => Iff.rfl, fun x y => Iff.rfl⟩

theorem sigC_ok {n : ℕ} (ρ σ : (wBlock n).Assignment A) :
    @Sig.OK (L2 n) n (sigC n) A ((wBlock n).structure₂ (L := Language.fcProgram) ρ σ) _ (toRec ρ) := by
  letI := (wBlock n).structure₂ (L := Language.fcProgram) ρ σ
  refine ⟨fun R xs => Iff.rfl, fun a => Iff.rfl, fun i r v => Iff.rfl, fun i p => Iff.rfl,
    fun x y => Iff.rfl, fun x y => Iff.rfl⟩

theorem sigN_ok {n : ℕ} (ρ σ : (wBlock n).Assignment A) :
    @Sig.OK (L2 n) n (sigN n) A ((wBlock n).structure₂ (L := Language.fcProgram) ρ σ) _ (toRec σ) := by
  letI := (wBlock n).structure₂ (L := Language.fcProgram) ρ σ
  refine ⟨fun R xs => Iff.rfl, fun a => Iff.rfl, fun i r v => Iff.rfl, fun i p => Iff.rfl,
    fun x y => Iff.rfl, fun x y => Iff.rfl⟩

end FCProof

namespace FCProof

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

theorem isSrc_iff (q : Problem.Param) (ρ : (wBlock (nF q.w)).Assignment A) :
    (wSpec q).IsSrc ρ ↔ SrcL q.w q.alphabetSize (toRec ρ) := by
  letI := (wBlock (nF q.w)).structure₁ (L := Language.fcProgram) ρ
  have hok := sig1_ok ρ
  have hlift : (A ⊨ (LHom.sumInl : Language.fcProgram →ᴸ L1 (nF q.w)).onSentence
      (Spec.wfSentence q)) ↔ WF A := by
    rw [LHom.realize_onSentence, realize_wfSentence]
  change (A ⊨ (LHom.sumInl : Language.fcProgram →ᴸ L1 (nF q.w)).onSentence (Spec.wfSentence q) ⊓
    corrOKF (sig1 _) ⊓ boolFF (sig1 _) q.alphabetSize ⊓ linFF (sig1 _) ⊓ initFF q.w (sig1 _)) ↔ _
  simp only [Sentence.Realize, Formula.realize_inf] at hlift ⊢
  rw [hlift]
  constructor
  · rintro ⟨⟨⟨⟨hw, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨hw, (realize_corrOKF hok _).mp h1, (realize_boolFF q.w hok hw _ _).mp h2,
      (realize_linFF q.w hok hw _).mp h3, (realize_initFF q.w hok hw _).mp h4⟩
  · rintro ⟨hw, h1, h2, h3, h4⟩
    exact ⟨⟨⟨⟨hw, (realize_corrOKF hok _).mpr h1⟩, (realize_boolFF q.w hok hw _ _).mpr h2⟩,
      (realize_linFF q.w hok hw _).mpr h3⟩, (realize_initFF q.w hok hw _).mpr h4⟩

theorem isTgt_iff (q : Problem.Param) (hw : WF A) (ρ : (wBlock (nF q.w)).Assignment A) :
    (wSpec q).IsTgt ρ ↔ TgtL q.w (toRec ρ) := by
  letI := (wBlock (nF q.w)).structure₁ (L := Language.fcProgram) ρ
  exact realize_tgtFF q.w (sig1_ok ρ) hw _

theorem step_iff (q : Problem.Param) (hw : WF A) (ρ σ : (wBlock (nF q.w)).Assignment A) :
    (wSpec q).Step ρ σ ↔ StepL q.w (toRec ρ) (toRec σ) := by
  letI := (wBlock (nF q.w)).structure₂ (L := Language.fcProgram) ρ σ
  exact realize_stepFF q.w (sigC_ok ρ σ) (sigN_ok ρ σ) hw _

theorem accepts_iff (q : Problem.Param) (hw : WF A) :
    (wSpec q).Accepts A ↔ ∃ ρ σ : WRec A (nF q.w), SrcL q.w q.alphabetSize ρ ∧ TgtL q.w σ ∧
      Relation.ReflTransGen (StepL q.w) ρ σ := by
  constructor
  · rintro ⟨ρ, σ, h1, h2, h3⟩
    exact ⟨toRec ρ, toRec σ, (isSrc_iff q ρ).mp h1, (isTgt_iff q hw σ).mp h2,
      Relation.ReflTransGen.lift toRec (fun a b h => (step_iff q hw a b).mp h) _ _ h3⟩
  · rintro ⟨W, V, h1, h2, h3⟩
    refine ⟨ofRec W, ofRec V, (isSrc_iff q _).mpr h1, (isTgt_iff q hw _).mpr h2, ?_⟩
    exact Relation.ReflTransGen.lift ofRec (fun a b h => (step_iff q hw _ _).mpr h) _ _ h3

theorem wf_of_accepts (q : Problem.Param) (h : (wSpec q).Accepts A) : WF A := by
  obtain ⟨ρ, σ, h1, -, -⟩ := h
  exact ((isSrc_iff q ρ).mp h1).1

end FCProof

open FCProof in
/-- **Membership**: linear FC-Datalog with a fixed word is in PSPACE. -/
theorem fc_mem_PSPACE (q : Problem.Param) :
    (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.PSPACE := by
  rw [mem_PSPACE_iff_sotcDefinableFree]
  refine ⟨wSpec q, fun A _ _ _ => ?_⟩
  letI := Fintype.ofFinite A
  rw [DecisionProblem.min_holds, Spec.wellFormed, DecisionProblem.ofSentence_holds,
    realize_wfSentence]
  by_cases hw : WF A
  · rw [problem_iff_elemYes hw, ElemYes, walk_iff hw, accepts_iff q hw]
    exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
  · exact ⟨fun h => absurd h.1 hw, fun h => absurd (wf_of_accepts q h) hw⟩
