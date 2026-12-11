import Proof.Hard7

/-!
# Hardness, part 8: the layout of the instance
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

namespace LayR

/-- Digit-loop depths. -/
abbrev d1 : Fin 4 := ⟨1, by decide⟩
abbrev d2 : Fin 4 := ⟨2, by decide⟩
abbrev d3 : Fin 4 := ⟨3, by decide⟩

noncomputable def headsL (ρ : ℕ) : LayR := Lay.each ⊤ (chunkL .head (elemD .headBit ρ 0 d1))

noncomputable def clL (c : (LT.sum Language.order).Formula (Fin 4)) : LayR :=
  Lay.each c (chunkL .relAtom (Lay.app (elemD .relBit 0 0 d1)
    (Lay.each ⊤ (chunkL .arg (elemD .argBit 3 1 d2)))))

noncomputable def readL : LayR :=
  Lay.each (fUn tsStateVar 0)
    (chunkL .eqAtom (Lay.app (elemD .eqBit 3 0 d1) (chunkL .var (elemD .varBit 1 0 d1))))

noncomputable def selfL (ρ : ℕ) : LayR :=
  Lay.each ⊤ (chunkL .eqAtom (Lay.app (elemD .eqBit ρ 0 d1) (chunkL .var (elemD .varBit ρ 0 d1))))

noncomputable def reachL : LayR :=
  chunkL .relAtom (Lay.app (constD .relBit 1) (Lay.each ⊤ (chunkL .arg (elemD .argBit 1 0 d1))))

noncomputable def writeL : LayR :=
  Lay.each ⊤ (Lay.each (fUn tsStateVar 0 ⊓ fBin tsNext 0 1)
    (chunkL .eqAtom (Lay.app (elemD .eqBit 3 1 d2) (chunkL .var (elemD .varBit 2 0 d2)))))

noncomputable def r1L : LayR :=
  chunkL .rule (seqL [constD .ruleBit 1, headsL 1, clL (fUn tsSrcCl 0), readL, selfL 1])

noncomputable def r2L : LayR :=
  chunkL .rule (seqL [constD .ruleBit 1, headsL 2, reachL, clL (fUn tsStepCl 0), readL, writeL,
    selfL 2])

noncomputable def r3L : LayR :=
  chunkL .rule (seqL [constD .ruleBit 0, reachL, clL (fUn tsTgtCl 0), readL])

noncomputable def litL (sym : LayR) : LayR :=
  chunkL .rule (seqL [elemD .ruleBit 0 0 d2, Lay.each ⊤ (chunkL .head (elemD .headBit 3 2 d3)),
    chunkL .eqAtom (Lay.app (elemD .eqBit 3 1 d2) sym),
    Lay.each ⊤ (chunkL .eqAtom (Lay.app (elemD .eqBit 3 2 d3) (chunkL .var (elemD .varBit 3 2 d3))))])

noncomputable def posL : LayR :=
  Lay.each ⊤ (Lay.each (fBin tsPosIn 0 1) (litL (chunkL .term (constD .termBit 0))))

noncomputable def negL : LayR := Lay.each ⊤ (Lay.each (fBin tsNegIn 0 1) (litL Lay.nil))

def declL0 : LayR := chunkL .decl (Lay.app (constD .declBit 0) (chunkL .arity Lay.nil))

noncomputable def declL1 : LayR :=
  chunkL .decl (Lay.app (constD .declBit 1) (chunkL .arity (Lay.each ⊤ (mkL .arityTick))))

noncomputable def declLc : LayR :=
  Lay.each ⊤ (chunkL .decl (Lay.app (elemD .declBit 0 0 d1)
    (chunkL .arity (Lay.each ⊤ (mkL .arityTick)))))

/-- **The layout of the instance.** -/
noncomputable def layR : LayR :=
  seqL [chunkL .univ (constD .univBit 0), chunkL .ans (constD .ansBit 0), declL0, declL1, declLc,
    r1L, r2L, r3L, posL, negL, chunkL .letter (constD .letterBit 0)]

section Sem

variable {A : Type} [LT.Structure A] [LinearOrder A] [Fintype A]

theorem run_eachT {body : LayR} {d : ℕ} (h : d < 4) (v : Fin 4 → A) :
    Lay.run (Lay.each ⊤ body) d v =
      (Lay.es A).flatMap fun e => Lay.run body (d + 1) (Function.update v ⟨d, h⟩ e) := by
  rw [run_each h]
  simp

theorem upd0 (v : Fin 4 → A) (e : A) : Function.update v ⟨0, by decide⟩ e 0 = e := by
  simp

theorem upd1 (v : Fin 4 → A) (e : A) : Function.update v ⟨1, by decide⟩ e 1 = e := by
  simp

theorem upd1_0 (v : Fin 4 → A) (e : A) : Function.update v ⟨1, by decide⟩ e 0 = v 0 := by
  rw [Function.update_of_ne (by decide)]

theorem upd2 (v : Fin 4 → A) (e : A) : Function.update v ⟨2, by decide⟩ e 2 = e := by
  simp

theorem upd2_0 (v : Fin 4 → A) (e : A) : Function.update v ⟨2, by decide⟩ e 0 = v 0 := by
  rw [Function.update_of_ne (by decide)]

theorem upd2_1 (v : Fin 4 → A) (e : A) : Function.update v ⟨2, by decide⟩ e 1 = v 1 := by
  rw [Function.update_of_ne (by decide)]

theorem run_elemD1 (κ : Kind) {ρ : ℕ} (hρ : ρ < 8) (v : Fin 4 → A) :
    Lay.run (elemD κ ρ 0 d1) 1 v = numToks κ (nm ρ (v 0)) :=
  run_elemD κ hρ 0 (d := 1) (by decide) (by decide) v

theorem run_elemD2 (κ : Kind) {ρ : ℕ} (hρ : ρ < 8) (k : Fin 4) (hk : k.val < 2) (v : Fin 4 → A) :
    Lay.run (elemD κ ρ k d2) 2 v = numToks κ (nm ρ (v k)) :=
  run_elemD κ hρ k (d := 2) (by decide) hk v

theorem run_elemD3 (κ : Kind) {ρ : ℕ} (hρ : ρ < 8) (k : Fin 4) (hk : k.val < 3) (v : Fin 4 → A) :
    Lay.run (elemD κ ρ k d3) 3 v = numToks κ (nm ρ (v k)) :=
  run_elemD κ hρ k (d := 3) (by decide) hk v

theorem run_headsL {ρ : ℕ} (hρ : ρ < 8) (v : Fin 4 → A) :
    Lay.run (headsL ρ) 0 v = (els A).flatMap fun e => chunkOf (headChunk (nm ρ e)) := by
  rw [headsL, run_eachT (by decide)]
  apply List.flatMap_congr
  intro e _
  rw [run_chunkL, run_elemD1 _ hρ, upd0]
  rfl

theorem vV_eq : (vV : A → ℕ) = nm 3 := rfl
theorem sV_eq : (sV : A → ℕ) = nm 1 := rfl
theorem tV_eq : (tV : A → ℕ) = nm 2 := rfl
theorem cR_eq : (cR : A → ℕ) = nm 0 := rfl

theorem run_app (x y : LayR) (d : ℕ) (v : Fin 4 → A) :
    Lay.run (Lay.app x y) d v = Lay.run x d v ++ Lay.run y d v := rfl

theorem run_nil (d : ℕ) (v : Fin 4 → A) : Lay.run (Lay.nil : LayR) d v = [] := rfl

theorem chunkOf_eq (c : Kind × List Token) : chunkOf c = (c.1, false) :: c.2 := rfl

theorem filter_cond {c : (LT.sum Language.order).Formula (Fin 4)} {P : A → Prop}
    (hc : ∀ (v : Fin 4 → A) e, c.Realize (Function.update v ⟨0, by decide⟩ e) ↔ P e)
    (v : Fin 4 → A) :
    (Lay.es A).filter (fun e => decide (c.Realize (Function.update v ⟨0, by decide⟩ e))) =
      (els A).filter fun e => decide (P e) := by
  apply List.filter_congr
  intro e _
  rw [decide_eq_decide]
  exact hc v e

theorem run_args {ρ : ℕ} (hρ : ρ < 8) (v : Fin 4 → A) :
    Lay.run (Lay.each ⊤ (chunkL .arg (elemD .argBit ρ 1 d2))) 1 v =
      flatChunks (((els A).map (nm ρ)).map argChunk) := by
  rw [run_eachT (by decide), flatChunks_map, List.flatMap_map]
  apply List.flatMap_congr
  intro e _
  rw [run_chunkL, run_elemD2 _ hρ 1 (by decide), upd1]
  rfl

theorem run_args0 {ρ : ℕ} (hρ : ρ < 8) (v : Fin 4 → A) :
    Lay.run (Lay.each ⊤ (chunkL .arg (elemD .argBit ρ 0 d1))) 0 v =
      flatChunks (((els A).map (nm ρ)).map argChunk) := by
  rw [run_eachT (by decide), flatChunks_map, List.flatMap_map]
  apply List.flatMap_congr
  intro e _
  rw [run_chunkL, run_elemD1 _ hρ, upd0]
  rfl

theorem run_clL {c : (LT.sum Language.order).Formula (Fin 4)} {P : A → Prop}
    (hc : ∀ (v : Fin 4 → A) e, c.Realize (Function.update v ⟨0, by decide⟩ e) ↔ P e)
    (v : Fin 4 → A) : Lay.run (clL c) 0 v = flatChunks ((clAtoms A P).map atomChunk) := by
  rw [clL, run_each (by decide), filter_cond hc, clAtoms, List.map_map, flatChunks_map]
  apply List.flatMap_congr
  intro e _
  rw [run_chunkL, Nat.zero_add, run_app, run_elemD1 _ (show 0 < 8 by decide), upd0,
    run_args (show 3 < 8 by decide)]
  simp [chunkOf, atomChunk, cR, flatChunks, vV_eq]

theorem run_readL (v : Fin 4 → A) :
    Lay.run readL 0 v = flatChunks ((readAtoms A).map atomChunk) := by
  rw [readL, run_each (by decide), filter_cond (P := StateP) (fun v e => by
    rw [realize_fUn]; simp [StateP]) v, readAtoms, List.map_map, flatChunks_map]
  apply List.flatMap_congr
  intro e _
  rw [run_chunkL, Nat.zero_add, run_app, run_chunkL, run_elemD1 _ (show 3 < 8 by decide),
    run_elemD1 _ (show 1 < 8 by decide), upd0]
  simp [chunkOf, atomChunk, symChunk, flatChunks, vV, sV]

theorem run_selfL {ρ : ℕ} (hρ : ρ < 8) (v : Fin 4 → A) :
    Lay.run (selfL ρ) 0 v = flatChunks ((selfAtoms A (nm ρ)).map atomChunk) := by
  rw [selfL, run_eachT (by decide), selfAtoms, List.map_map, flatChunks_map]
  apply List.flatMap_congr
  intro e _
  rw [run_chunkL, Nat.zero_add, run_app, run_chunkL, run_elemD1 .eqBit hρ, run_elemD1 .varBit hρ,
    upd0]
  simp [chunkOf, atomChunk, symChunk, flatChunks]

theorem run_reachL (v : Fin 4 → A) :
    Lay.run reachL 0 v = chunkOf (atomChunk (.rel 1 ((els A).map sV))) := by
  rw [reachL, run_chunkL, run_app, run_constD, run_args0 (show 1 < 8 by decide)]
  simp [chunkOf, atomChunk, sV_eq]

theorem run_writeL (v : Fin 4 → A) :
    Lay.run writeL 0 v = flatChunks ((writeAtoms A).map atomChunk) := by
  rw [writeL, run_eachT (by decide), writeAtoms, List.map_flatMap, flatChunks_flatMap]
  apply List.flatMap_congr
  intro x _
  rw [run_each (by decide), flatChunks_map, List.flatMap_map]
  have hf : ((Lay.es A).filter fun y => decide ((fUn tsStateVar 0 ⊓ fBin tsNext 0 1).Realize
      (Function.update (Function.update v ⟨0, by decide⟩ x) ⟨0 + 1, by decide⟩ y))) =
      (els A).filter fun y => decide (StateP x ∧ NextP x y) := by
    apply List.filter_congr
    intro y _
    simp only [Formula.realize_inf, realize_fUn, realize_fBin]
    have e1 : Function.update (Function.update v ⟨0, by decide⟩ x) ⟨0 + 1, by decide⟩ y 0 = x := by
      rw [Function.update_of_ne (by decide)]; simp
    have e2 : Function.update (Function.update v ⟨0, by decide⟩ x) ⟨0 + 1, by decide⟩ y 1 = y := by
      simp
    simp only [e1, e2, StateP, NextP]
    exact decide_eq_decide.mpr Iff.rfl
  rw [hf]
  apply List.flatMap_congr
  intro y _
  have e1 : Function.update (Function.update v ⟨0, by decide⟩ x) ⟨0 + 1, by decide⟩ y 0 = x := by
    rw [Function.update_of_ne (by decide)]; simp
  have e2 : Function.update (Function.update v ⟨0, by decide⟩ x) ⟨0 + 1, by decide⟩ y 1 = y := by
    simp
  rw [run_chunkL, run_app, run_chunkL, show 0 + 1 + 1 = 2 by rfl,
    run_elemD2 _ (show 3 < 8 by decide) 1 (by decide),
    run_elemD2 _ (show 2 < 8 by decide) 0 (by decide), e1, e2]
  simp [chunkOf, atomChunk, symChunk, flatChunks, vV, tV]

end Sem


end LayR

end FCD
