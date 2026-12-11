import Proof.Tiling.NoErr

/-!
# A tiling gives a word of `K` without error factor
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

theorem not_cf_of_tiles {S : Sys Γ} {m : ℕ} {b : Γ} {pre : List Γ} (hm : 2 ≤ m) (hpre : pre ≠ [])
    (hlen : pre.length + 2 ≤ 2 ^ (m - 1)) (h : Tiles S m b pre) :
    ¬ ProofCRPQ.CF (Kre S m b pre) (Lres S m) := by
  obtain ⟨T, hT, r, h0, hH, hE, hV, hacc⟩ := h
  intro hcf
  obtain ⟨v₁, x, v₂, hu, hx⟩ := hcf _ (honest_mem_K S m hm b pre hpre hlen T hT r h0 hacc)
  have hx0 := hx _ (List.mem_cons_self ..)
  rw [mem_plus] at hx0
  rcases hx0 with hg0 | hf
  · apply not_errG hV hu.symm hg0
    intro l hl
    have := hx _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))
    rcases (mem_plus _ _ _).1 this with h | h
    · exact h
    · exact (not_errF hH hE hu.symm h).elim
  · exact not_errF hH hE hu.symm hf

end ProofTiling
