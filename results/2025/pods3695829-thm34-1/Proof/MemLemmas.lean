import Proof.MemDef

/-!
# Lemmas on the FO(LFP) definition: indices, bounds, and the rules
-/

set_option linter.deprecated false

namespace WhyMin.Mem
open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable {q : Param}

theorem remAr_le (o : Option (EP q)) : remAr q o ≤ Mx q := by
  cases o with
  | none => exact Nat.zero_le _
  | some p => exact Finset.le_sup (f := Pred.arity) p.2

theorem var_lt {r : Rule} (hr : r ∈ q.program) {a : Atom} (ha : a ∈ r.head :: r.body) {x : ℕ}
    (hx : x ∈ a.args) : x < V q := by
  have h1 : x ≤ a.args.sum := List.le_sum_of_mem hx
  have h2 : a.args.sum ≤ varSum r :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Atom => a.args.sum) ha)
  have h3 : varSum r ≤ q.program.sup varSum := Finset.le_sup (f := varSum) hr
  unfold V; omega

theorem vIdx_val {x : ℕ} (hx : x < V q) : (vIdx q x).val = Mx q + x := by
  unfold vIdx; simp only; rw [Nat.mod_eq_of_lt]; unfold K; omega

theorem rIdx_val {j : ℕ} (hj : j < Mx q + 1) : (rIdx q j).val = j := by
  unfold rIdx; simp only; rw [Nat.mod_eq_of_lt]; unfold K V; omega

theorem argMap_castAdd (o : Option (EP q)) (n : ℕ) (l : List ℕ) (j : Fin (remAr q o)) :
    argMap q o n l (Fin.castAdd n j) = rIdx q j := by
  simp [argMap]

theorem argMap_natAdd (o : Option (EP q)) (n : ℕ) (l : List ℕ) (j : Fin n) :
    argMap q o n l (Fin.natAdd (remAr q o) j) = vIdx q (l.getD j 0) := by
  simp [argMap]

theorem argMap_eq_append {A : Type} (v : Fin (K q) → A) (o : Option (EP q)) (n : ℕ)
    (l : List ℕ) : (fun j => v (argMap q o n l j)) =
      Fin.append (fun j : Fin (remAr q o) => v (rIdx q j)) (fun j : Fin n => v (vIdx q (l.getD j 0))) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, argMap_castAdd]
  · rw [Fin.append_right, argMap_natAdd]

theorem ofFn_getD {n : ℕ} (l : List ℕ) (hl : l.length = n) (g : ℕ → ℕ) :
    List.ofFn (fun j : Fin n => g (l.getD j 0)) = l.map g := by
  subst hl
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem mem_rules {c : HornClause (RL q) (blk q) (K q)} :
    c ∈ rules q ↔ ∃ r ∈ q.program, ∃ o, c = clause q r o := by
  simp only [rules, List.mem_flatMap, Finset.mem_toList, List.mem_map]
  constructor
  · rintro ⟨r, hr, o, -, rfl⟩; exact ⟨r, hr, o, rfl⟩
  · rintro ⟨r, hr, o, rfl⟩
    exact ⟨r, hr, o, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

theorem head_pred_mem {r : Rule} (hr : r ∈ q.program) : r.head.pred ∈ idbF q :=
  (mem_idbF q).mpr ⟨r, hr, rfl⟩

theorem clause_head {r : Rule} (hr : r ∈ q.program) (o : Option (EP q)) :
    (clause q r o).head = some (mkAtom q o ⟨r.head.pred, head_pred_mem hr⟩ r.head.args) := by
  simp [clause, head_pred_mem hr]

theorem mem_bodyAtoms {o : Option (EP q)} {body : List Atom} {sb : SOAtom (blk q) (K q)} :
    sb ∈ bodyAtoms q o body ↔ ∃ b ∈ body, ∃ h : b.pred ∈ idbF q, sb = mkAtom q o ⟨b.pred, h⟩ b.args := by
  simp only [bodyAtoms, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, he⟩
    by_cases h : b.pred ∈ idbF q
    · rw [dif_pos h] at he
      exact ⟨b, hb, h, (Option.some.inj he).symm⟩
    · rw [dif_neg h] at he; cases he
  · rintro ⟨b, hb, h, rfl⟩
    exact ⟨b, hb, by rw [dif_pos h]⟩

theorem edb_not_idb {p : Pred} (h : p ∈ edbF q.program) : p ∉ idbF q := by
  rw [mem_idbF]
  exact (mem_edbF.mp h).2

end WhyMin.Mem
