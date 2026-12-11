import Proof.Green.Pre

/-!
# From level 2 to the CQfDP.3 instance

`instOf T = inst (sOf T) (precompile T)`:
* (A) if `T` finitely leads to the red spider (level 2), `instOf T` is a yes-instance;
* (B) a finite green graph model of `T` with a `∅`-edge, without 1-2 pattern and without edges
  labelled `3`, makes `instOf T` a no-instance.
-/

set_option linter.unusedSectionVars false

namespace Green

open Spider CQ3

def lab (o : Option ℕ) : ℕ := o.getD 0
def rsum (r : GRule) : ℕ := lab r.l1 + lab r.l2 + lab r.l3 + lab r.l4

/-- Number of legs. -/
def sOf (T : List GRule) : ℕ := 5 + K + 2 * T.length + (T.map rsum).sum

/-- The CQfDP.3 instance of a list of green graph rules. -/
def instOf (T : List GRule) : Instance := inst (sOf T) (precompile T)

theorem obnd_lab {s : ℕ} {o : Option ℕ} (h : lab o < s) : obnd s o := by
  cases o with
  | none => trivial
  | some l => exact h

theorem bnd_precompile (T : List GRule) : ∀ ρ ∈ precompile T, ρ.Bnd (sOf T) := by
  intro ρ hρ
  have hs : 5 + K ≤ sOf T := by simp only [sOf]; omega
  rcases mem_precompile.1 hρ with rfl | rfl | rfl | ⟨j, r, hj, h⟩
  · exact ⟨⟨by simp only [r1, obnd, K] at hs ⊢; omega, by simp only [r1, obnd, K] at hs ⊢; omega⟩,
      ⟨by simp only [r1, obnd, K] at hs ⊢; omega, by simp only [r1, obnd, K] at hs ⊢; omega⟩⟩
  · exact ⟨⟨by simp only [r2, obnd, K] at hs ⊢; omega, by simp only [r2, obnd, K] at hs ⊢; omega⟩,
      ⟨by simp only [r2, obnd, K] at hs ⊢; omega, by simp only [r2, obnd, K] at hs ⊢; omega⟩⟩
  · exact ⟨⟨by simp only [r3, obnd, K] at hs ⊢; omega, by simp only [r3, obnd]⟩,
      ⟨by simp only [r3, obnd, K] at hs ⊢; omega, by simp only [r3, obnd, K] at hs ⊢; omega⟩⟩
  · have hr : r ∈ T := List.mem_of_getElem? hj
    have hjl : j < T.length := (List.getElem?_eq_some_iff.1 hj).1
    have hsum : rsum r ≤ (T.map rsum).sum := List.le_sum_of_mem (List.mem_map_of_mem hr)
    have hs' : rsum r + 5 + K + 2 * T.length ≤ sOf T := by simp only [sOf]; omega
    simp only [rsum] at hs'
    simp only [pre, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨⟨obnd_lab (by dsimp only; omega), by simp only [obnd, K] at hs' ⊢; omega⟩,
        ⟨obnd_lab (by dsimp only; omega), by simp only [obnd, K] at hs' ⊢; omega⟩⟩
    · exact ⟨⟨obnd_lab (by dsimp only; omega), by simp only [obnd, K] at hs' ⊢; omega⟩,
        ⟨obnd_lab (by dsimp only; omega), by simp only [obnd, K] at hs' ⊢; omega⟩⟩

/-- **(A)** -/
theorem isYes_instOf {T : List GRule} (h : FinLeads2 T) : IsYes (instOf T) :=
  (isYes_inst_iff _ _ (bnd_precompile T)).2 (finLeads_precompile h)

/-- **(B)** -/
theorem not_isYes_instOf {T : List GRule} (hT : GoodT T) {V : Type} [Finite V] (G : GG V)
    (hsat : ∀ r ∈ T, r.Sat G) (hg : ∃ x y, G none x y) (h12 : ¬ Pattern12 G)
    (h3 : ∀ x y, ¬ G (some 3) x y) : ¬ IsYes (instOf T) := by
  rw [instOf, isYes_inst_iff _ _ (bnd_precompile T)]
  exact not_finLeads_of (hyp_precompile hT hsat h12 h3) hg

end Green
