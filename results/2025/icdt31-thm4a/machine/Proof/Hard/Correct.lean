import Proof.Hard.Least
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex

/-! # Correctness of the reduction -/

namespace Proof.Hard
open Problem Cslib Cslib.Logic.PL Cslib.Complexity

def closedb (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) : Bool :=
  ψ.all fun c => c.all fun l => (vs ps).contains l.1

def noInst : Instance := ⟨0, [], [], 0⟩

def reduce (x : List (ℕ × ℕ) × CNF ℕ) : Instance :=
  if closedb x.1 x.2 then inst x.1 x.2 else noInst

def param : Param := ⟨prog, prog_wellFormed⟩

theorem closedb_iff (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) : closedb ps ψ = true ↔ ClosedF ps ψ := by
  simp [closedb, ClosedF]

theorem closed_iff (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) :
    (QBF.rounds ps (QBF.ofCNF ψ)).Closed ↔ ClosedF ps ψ := by
  rw [QBF.closed_rounds_ofCNF_iff]; rfl

theorem eval_eq (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) :
    (QBF.rounds ps (QBF.ofCNF ψ)).eval (fun _ => false) = Vf ps ψ (NN ps) [] := by
  rw [rounds_eq_quant, eval_quant_top, map_fst_qlist, length_qlist]
  unfold Vf leaf
  congr 1
  funext w
  rw [QBF.eval_ofCNF]
  rfl

theorem edb_facts {ps : List (ℕ × ℕ)} {ψ : CNF ℕ} (a : GroundAtom) (ha : a ∈ facts ps ψ) :
    prog.IsEDB a.rel ∧ prog.HasArity a.rel a.args.length := by
  obtain ⟨R, args⟩ := a
  have hR : R ≤ 11 := by
    by_contra h; exact mem_facts_ne R args (by omega) ha
  have hedb : ∀ R ≤ 11, prog.IsEDB R := by unfold Query.IsEDB; decide
  refine ⟨hedb R hR, ?_⟩
  simp only
  interval_cases R
  · obtain ⟨j, -, rfl⟩ := (mem_facts_bit args).1 ha; exact ar rBit 1 (by decide)
  · obtain ⟨j, -, rfl⟩ := (mem_facts_succ args).1 ha; exact ar rSucc 2 (by decide)
  · rw [(mem_facts_last args).1 ha]; exact ar rLast 1 (by decide)
  · rw [(mem_facts_root args).1 ha]; exact ar rRoot 1 (by decide)
  · obtain ⟨j, -, -, rfl⟩ := (mem_facts_qex args).1 ha; exact ar rQEx 1 (by decide)
  · obtain ⟨j, -, -, rfl⟩ := (mem_facts_qall args).1 ha; exact ar rQAll 1 (by decide)
  · rw [(mem_facts_cstart args).1 ha]; exact ar rCStart 1 (by decide)
  · obtain ⟨j, -, rfl⟩ := (mem_facts_cnext args).1 ha; exact ar rCNext 2 (by decide)
  · rw [(mem_facts_clast args).1 ha]; exact ar rCLast 1 (by decide)
  · obtain ⟨j, -, v, -, rfl⟩ := (mem_facts_pos args).1 ha; exact ar rPos 2 (by decide)
  · obtain ⟨j, -, v, -, rfl⟩ := (mem_facts_neg args).1 ha; exact ar rNeg 2 (by decide)
  · obtain ⟨j, -, -, rfl⟩ := (mem_facts_var args).1 ha; exact ar rVar 2 (by decide)

theorem certain_iff {ps : List (ℕ × ℕ)} {ψ : CNF ℕ} (hcl : ClosedF ps ψ) :
    CertainAnswer prog (inst ps ψ) ↔ Vf ps ψ (NN ps) [] = true := by
  constructor
  · intro h
    have hG := h _ isModel_Mstar
    simp only [inst, mstar_g] at hG
    obtain ⟨-, t', -, hF⟩ := hG
    have := (mfin_iff (k := 0)).1 (by simpa using hF)
    have hd : (ww ps t').drop (NN ps) = [] := by rw [List.drop_eq_nil_iff, length_ww]
    have h4 := this.2.2.2
    rw [Nat.sub_zero, hd] at h4
    exact h4
  · intro hv E hE
    exact goal_of_true hE hcl hv

theorem reduce_correct (x : List (ℕ × ℕ) × CNF ℕ) : x ∈ TQBFCNF ↔ IsYes param (reduce x) := by
  obtain ⟨ps, ψ⟩ := x
  simp only [TQBFCNF, Set.mem_setOf_eq, mem_TQBF, closed_iff, eval_eq, reduce]
  by_cases hcl : ClosedF ps ψ
  · rw [if_pos ((closedb_iff ps ψ).2 hcl)]
    unfold IsYes
    simp only [param]
    rw [← certain_iff hcl]
    constructor
    · rintro ⟨-, hc⟩
      refine ⟨by simp [inst, Instance.last], ?_, by simp [inst, Instance.last], ar rG 0 (by decide),
        by simp [inst], hc⟩
      intro s hs a ha
      simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact edb_facts a ha
      · simp at ha
    · rintro ⟨-, -, -, -, -, hc⟩
      exact ⟨hcl, hc⟩
  · rw [if_neg (fun h => hcl ((closedb_iff ps ψ).1 h))]
    constructor
    · rintro ⟨h, -⟩; exact absurd h hcl
    · rintro ⟨h, -⟩; simp [noInst, Instance.last] at h

end Proof.Hard
