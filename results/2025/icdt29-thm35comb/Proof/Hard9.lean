import Proof.Hard8

/-!
# Hardness, part 9: the layout writes the serialized instance
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

namespace LayR

variable {A : Type} [LT.Structure A] [LinearOrder A] [Fintype A]

theorem run_headsL' {ρ : ℕ} (hρ : ρ < 8) (v : Fin 4 → A) :
    Lay.run (headsL ρ) 0 v = flatChunks (((els A).map (nm ρ)).map headChunk) := by
  rw [run_headsL hρ, flatChunks_map, List.flatMap_map]

theorem condUn (R : LT.Relations 1) (v : Fin 4 → A) (e : A) :
    (fUn R 0).Realize (Function.update v ⟨0, by decide⟩ e) ↔ RelMap R ![e] := by
  rw [realize_fUn]; simp

theorem run_seq_eq (xs : List LayR) (d : ℕ) (v : Fin 4 → A) :
    Lay.run (seqL xs) d v = (xs.map fun x => Lay.run x d v).flatten := by
  rw [run_seqL, List.flatMap_def]

theorem run_r1L (v : Fin 4 → A) : Lay.run r1L 0 v = chunkOf (ruleChunk (rule1 A)) := by
  rw [r1L, run_chunkL, run_seq_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    run_constD, run_headsL' (show 1 < 8 by decide), run_clL (P := SrcP) (condUn tsSrcCl),
    run_readL, run_selfL (show 1 < 8 by decide)]
  simp only [ruleChunk, ruleChunks, rule1, chunkOf, List.map_append, flatChunks_append,
    List.map_map, sV_eq, List.append_assoc]

theorem run_r2L (v : Fin 4 → A) : Lay.run r2L 0 v = chunkOf (ruleChunk (rule2 A)) := by
  rw [r2L, run_chunkL, run_seq_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    run_constD, run_headsL' (show 2 < 8 by decide), run_reachL, run_clL (P := StepP) (condUn tsStepCl),
    run_readL, run_writeL, run_selfL (show 2 < 8 by decide)]
  simp only [ruleChunk, ruleChunks, rule2, chunkOf, List.map_append, flatChunks_append,
    List.map_map, tV_eq, List.append_assoc, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  simp [flatChunks, chunkOf]

theorem run_r3L (v : Fin 4 → A) : Lay.run r3L 0 v = chunkOf (ruleChunk (rule3 A)) := by
  rw [r3L, run_chunkL, run_seq_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    run_constD, run_reachL, run_clL (P := TgtP) (condUn tsTgtCl), run_readL]
  simp only [ruleChunk, ruleChunks, rule3, chunkOf, List.map_append, flatChunks_append,
    List.append_assoc, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  simp [flatChunks, chunkOf]

theorem upd3 (v : Fin 4 → A) (e : A) : Function.update v ⟨3, by decide⟩ e 2 = v 2 := by
  rw [Function.update_of_ne (by decide)]

theorem run_litL {sym : LayR} {α : Pattern}
    (hsym : ∀ w : Fin 4 → A, Lay.run sym 2 w = flatChunks (α.map symChunk)) (v : Fin 4 → A) :
    Lay.run (litL sym) 2 v =
      chunkOf (ruleChunk ⟨cR (v 0), (els A).map vV, [.eq (vV (v 1)) α] ++ selfAtoms A vV⟩) := by
  rw [litL, run_chunkL, run_seq_eq]
  have hheads : Lay.run (Lay.each ⊤ (chunkL .head (elemD .headBit 3 2 d3))) 2 v =
      flatChunks (((els A).map vV).map headChunk) := by
    rw [run_eachT (by decide), flatChunks_map, List.flatMap_map]
    apply List.flatMap_congr
    intro e _
    rw [run_chunkL, run_elemD3 _ (show 3 < 8 by decide) 2 (by decide), upd2]
    rfl
  have hself : Lay.run (Lay.each ⊤ (chunkL .eqAtom (Lay.app (elemD .eqBit 3 2 d3)
      (chunkL .var (elemD .varBit 3 2 d3))))) 2 v = flatChunks ((selfAtoms A vV).map atomChunk) := by
    rw [run_eachT (by decide), selfAtoms, List.map_map, flatChunks_map]
    apply List.flatMap_congr
    intro e _
    rw [run_chunkL, run_app, run_chunkL, run_elemD3 .eqBit (show 3 < 8 by decide) 2 (by decide),
      run_elemD3 .varBit (show 3 < 8 by decide) 2 (by decide), upd2]
    simp [chunkOf, atomChunk, symChunk, flatChunks, vV_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    run_elemD2 _ (show 0 < 8 by decide) 0 (by decide), hheads, run_chunkL, run_app,
    run_elemD2 _ (show 3 < 8 by decide) 1 (by decide), hsym, hself]
  simp only [ruleChunk, ruleChunks, chunkOf, List.map_append, flatChunks_append, List.append_assoc,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, cR_eq]
  simp [flatChunks, chunkOf, atomChunk, vV_eq]

theorem run_posNegL {P : A → A → Prop} {R : LT.Relations 2} (hR : ∀ c x, RelMap R ![c, x] ↔ P c x)
    {sym : LayR} {α : Pattern}
    (hsym : ∀ w : Fin 4 → A, Lay.run sym 2 w = flatChunks (α.map symChunk)) (v : Fin 4 → A) :
    Lay.run (Lay.each ⊤ (Lay.each (fBin R 0 1) (litL sym))) 0 v =
      flatChunks ((litRules A P α).map ruleChunk) := by
  rw [run_eachT (by decide), litRules, List.map_flatMap, flatChunks_flatMap]
  apply List.flatMap_congr
  intro c _
  rw [run_each (by decide), flatChunks_map, List.flatMap_map]
  have e0 : ∀ x : A, Function.update (Function.update v ⟨0, by decide⟩ c) ⟨0 + 1, by decide⟩ x 0 = c :=
    fun x => by rw [Function.update_of_ne (by decide)]; simp
  have e1 : ∀ x : A, Function.update (Function.update v ⟨0, by decide⟩ c) ⟨0 + 1, by decide⟩ x 1 = x :=
    fun x => by simp
  have hf : ((Lay.es A).filter fun x => decide ((fBin R 0 1).Realize
      (Function.update (Function.update v ⟨0, by decide⟩ c) ⟨0 + 1, by decide⟩ x))) =
      (els A).filter fun x => decide (P c x) := by
    apply List.filter_congr
    intro x _
    rw [decide_eq_decide, realize_fBin, e0, e1, hR]
  rw [hf]
  apply List.flatMap_congr
  intro x _
  rw [show 0 + 1 + 1 = 2 by rfl, run_litL hsym, e0, e1]

theorem hsym_term (w : Fin 4 → A) :
    Lay.run (chunkL .term (constD .termBit 0)) 2 w = flatChunks (([.term 0] : Pattern).map symChunk) := by
  rw [run_chunkL, run_constD]
  simp [flatChunks, chunkOf, symChunk]

theorem hsym_nil (w : Fin 4 → A) :
    Lay.run (Lay.nil : LayR) 2 w = flatChunks (([] : Pattern).map symChunk) := rfl

theorem run_ticks (d : ℕ) (hd : d < 4) (v : Fin 4 → A) :
    Lay.run (Lay.each ⊤ (mkL .arityTick)) d v =
      List.replicate (els A).length (Kind.arityTick, false) := by
  rw [run_eachT hd]
  simp only [mkL, Lay.run, Lay.bitE]
  rw [flatMap_single (fun _ => (Kind.arityTick, false)), List.map_const']

theorem run_layR (hcap : (els A).length ≤ size (inst A)) (v : Fin 4 → A) :
    Lay.run layR 0 v = serialize (inst A) := by
  rw [layR, run_seq_eq]
  have hd0 : Lay.run declL0 0 v = chunkOf (declChunk (size (inst A)) (0, 0)) := by
    rw [declL0, run_chunkL, run_app, run_constD, run_chunkL]
    simp [declChunk, chunkOf, run_nil]
  have hd1 : Lay.run declL1 0 v = chunkOf (declChunk (size (inst A)) (1, (els A).length)) := by
    rw [declL1, run_chunkL, run_app, run_constD, run_chunkL, run_ticks 0 (by decide)]
    simp [declChunk, chunkOf, min_eq_right hcap]
  have hdc : Lay.run declLc 0 v =
      flatChunks (((els A).map fun c => (cR c, (els A).length)).map (declChunk (size (inst A)))) := by
    rw [declLc, run_eachT (by decide), List.map_map, flatChunks_map]
    apply List.flatMap_congr
    intro c _
    rw [run_chunkL, run_app, Nat.zero_add, run_elemD1 _ (show 0 < 8 by decide), upd0, run_chunkL,
      run_ticks 1 (by decide)]
    simp [declChunk, chunkOf, min_eq_right hcap, cR_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    run_chunkL, run_constD, hd0, hd1, hdc, run_r1L, run_r2L, run_r3L]
  rw [posL, negL, run_posNegL (P := PosP) (R := tsPosIn) (fun _ _ => Iff.rfl) hsym_term,
    run_posNegL (P := NegP) (R := tsNegIn) (fun _ _ => Iff.rfl) hsym_nil]
  simp only [serialize, topChunks, inst, prog, List.map_append, List.map_cons, List.map_nil,
    flatChunks_append, List.cons_append, List.nil_append, List.append_assoc]
  simp [flatChunks, chunkOf, letterChunk, List.append_assoc]

end LayR

end FCD
