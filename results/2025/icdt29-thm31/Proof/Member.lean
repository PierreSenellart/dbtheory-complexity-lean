import Proof.GameDef
import DescriptiveComplexity.Exponential.Game

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- Reading one replicated copy of the block as the block itself. -/
def hom1 : (LX 1) →ᴸ (LO.sum blk.lang) :=
  LHom.sumMap (LHom.id LO) (SOBlock.homLHom (B := blk.replicate 1) (B' := blk) Prod.snd
    (fun _ => rfl))

/-- The well-formedness sentence, over the extended vocabulary. -/
noncomputable def wfX (n : ℕ) : (LX n).Sentence :=
  (LHom.sumInl : LO →ᴸ LX n).onSentence ((LHom.sumInl : Spec.L →ᴸ LO).onSentence wfSentence)

section Realize

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

theorem realize_wfX {n : ℕ} (ρs : Fin n → blk.Assignment A) :
    @Sentence.Realize (LX n) A (strX ρs) (wfX n) ↔ A ⊨ wfSentence := by
  letI : (blk.replicate n).lang.Structure A := (blk.replicate n).structure (blk.replicateAssign ρs)
  have h1 := @LHom.realize_onSentence LO (LX n) A _ (strX ρs) LHom.sumInl
    (LHom.sumInl_isExpansionOn A) ((LHom.sumInl : Spec.L →ᴸ LO).onSentence wfSentence)
  letI : Language.order.Structure A := orderStructure (M := A)
  have h2 := @LHom.realize_onSentence Spec.L LO A _ _ LHom.sumInl
    (LHom.sumInl_isExpansionOn A) wfSentence
  exact h1.trans h2

theorem realize_hom1 (σ : blk.Assignment A) (φ : (LX 1).Sentence) :
    @Sentence.Realize _ A (blk.structure₁ (L := LO) σ) (hom1.onSentence φ) ↔
      @Sentence.Realize (LX 1) A (strX (fun _ => σ)) φ :=
  SOBlock.realize_homSentence (B := blk.replicate 1) (B' := blk) Prod.snd (fun _ => rfl) σ φ

theorem realize_two (ρs : Fin 2 → blk.Assignment A) (φ : (LX 2).Sentence) :
    @Sentence.Realize _ A (blk.structure₂ (L := LO) (ρs 0) (ρs 1)) ((blk.twoLHom' LO).onSentence φ) ↔
      @Sentence.Realize (LX 2) A (strX ρs) φ :=
  letI := blk.structure₂ (L := LO) (ρs 0) (ρs 1)
  letI := (blk.replicate 2).structure₁ (L := LO) (blk.replicateAssign ρs)
  haveI := blk.twoLHom'_isExpansionOn (L := LO) ρs
  LHom.realize_onSentence (M := A) (blk.twoLHom' LO) φ

end Realize

/-- The game. -/
noncomputable def spec : SOGameSpec Spec.L where
  B := blk
  move := (blk.twoLHom' LO).onSentence (wfX 2 ⊓ fMoveN)
  univ := hom1.onSentence (fUnivNode 0)
  won := hom1.onSentence (wfX 1 ⊓ fWonNode 0)
  start := hom1.onSentence (wfX 1 ⊓ fStartNode 0)

section SpecSem

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

theorem spec_isStart (ρ : blk.Assignment A) :
    spec.IsStart ρ ↔ A ⊨ wfSentence ∧ StartNode ρ := by
  show @Sentence.Realize _ A (blk.structure₁ (L := LO) ρ)
    (hom1.onSentence (wfX 1 ⊓ fStartNode 0)) ↔ _
  rw [realize_hom1]
  change @Formula.Realize (LX 1) A (strX (fun _ => ρ)) Empty (wfX 1 ⊓ fStartNode 0) default ↔ _
  rw [@Formula.realize_inf, realize_fStartNode]
  exact and_congr_left' (realize_wfX _)

theorem spec_isWon (ρ : blk.Assignment A) :
    spec.IsWon ρ ↔ A ⊨ wfSentence ∧ WonNode ρ := by
  show @Sentence.Realize _ A (blk.structure₁ (L := LO) ρ)
    (hom1.onSentence (wfX 1 ⊓ fWonNode 0)) ↔ _
  rw [realize_hom1]
  change @Formula.Realize (LX 1) A (strX (fun _ => ρ)) Empty (wfX 1 ⊓ fWonNode 0) default ↔ _
  rw [@Formula.realize_inf, realize_fWonNode]
  exact and_congr_left' (realize_wfX _)

theorem spec_isUniv (ρ : blk.Assignment A) : spec.IsUniv ρ ↔ UnivNode ρ := by
  show @Sentence.Realize _ A (blk.structure₁ (L := LO) ρ) (hom1.onSentence (fUnivNode 0)) ↔ _
  rw [realize_hom1]
  exact realize_fUnivNode _ _ 0

theorem spec_move (ρ σ : blk.Assignment A) :
    spec.Move ρ σ ↔ A ⊨ wfSentence ∧ MoveN ρ σ := by
  have := realize_two (A := A) ![ρ, σ] (wfX 2 ⊓ fMoveN)
  refine this.trans ?_
  change @Formula.Realize (LX 2) A (strX ![ρ, σ]) Empty (wfX 2 ⊓ fMoveN) default ↔ _
  rw [@Formula.realize_inf, realize_fMoveN]
  exact and_congr_left' (realize_wfX _)

end SpecSem

end FCD
