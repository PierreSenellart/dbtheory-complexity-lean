import Proof.Parse2

/-!
# Case analysis on the error chains, and their lengths
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

/-- Chains without loops that never match in a well-formed word. -/
def Structural (N : ℕ) (ps : List (Pred k Q)) : Prop :=
  ∀ (E : Enc k Q) (p : ℕ), ¬ MatchF (wfSym N E) p ps

variable (M : MultiTapeTM k Bool Q) (x : List Bool)

theorem fSpecs_cases {st : List (Pred k Q × Pred k Q)} (h : st ∈ fSpecs M x N) :
    (∃ ps, st = fixedS ps ∧ Structural N ps ∧ ps.length ≤ 2 * N + 3) ∨
    (∃ i σ, st = fRead i σ) ∨ (∃ hd ∈ allHdrs k Q x.length, st = fHdr M x hd) := by
  simp only [fSpecs, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
    List.mem_range, List.not_mem_nil, or_false] at h
  rcases h with ((((((((h | h | h) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, j, hj, h⟩) | ⟨i, -, h⟩) | ⟨hd, hhd, rfl⟩
  · subst h; left; exact ⟨_, rfl, fun E p => not_fS1 E p, by simp⟩
  · subst h; left; exact ⟨_, rfl, fun E p => not_fS3 E p, by simp; omega⟩
  · subst h; left; exact ⟨_, rfl, fun E p => not_fOv E p, by simp; omega⟩
  · left; exact ⟨_, rfl, fun E p => not_fS2 E hi p, by simp; omega⟩
  · left; exact ⟨_, rfl, fun E p => not_fC1 E hi p, by simp; omega⟩
  · left; exact ⟨_, rfl, fun E p => not_fC2 E hi p, by simp; omega⟩
  · left; exact ⟨_, rfl, fun E p => not_fIncB E hi p, by simp; omega⟩
  · left; exact ⟨_, rfl, fun E p => not_fIncA E hi hj p, by simp; omega⟩
  · split_ifs at h with hij
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · left; exact ⟨_, rfl, fun E p => not_fIncC E hij hj false p, by simp; omega⟩
      · left; exact ⟨_, rfl, fun E p => not_fIncC E hij hj true p, by simp; omega⟩
    · simp at h
  · right; left
    rcases h with rfl | rfl | rfl
    · exact ⟨i, _, rfl⟩
    · exact ⟨i, _, rfl⟩
    · exact ⟨i, _, rfl⟩
  · right; right; exact ⟨hd, hhd, rfl⟩

theorem fRead_mem (i : Fin k) (σ : Option Bool) : fRead i σ ∈ fSpecs M x N := by
  unfold fSpecs
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, by simp, ?_⟩
  rcases σ with _ | (_ | _) <;> simp

theorem fHdr_mem {hd : Hdr k Q} (h : hd ∈ allHdrs k Q x.length) : fHdr M x hd ∈ fSpecs M x N := by
  unfold fSpecs
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨hd, h, rfl⟩

theorem length_fSpecs {st : List (Pred k Q × Pred k Q)} (h : st ∈ fSpecs M x N) :
    st.length ≤ 2 * N + 3 := by
  rcases fSpecs_cases M x h with ⟨ps, rfl, -, hl⟩ | ⟨i, σ, rfl⟩ | ⟨hd, -, rfl⟩
  · simpa [fixedS] using hl
  · simp [fRead]
  · simp [fHdr]

theorem length_gSteps (j : ℕ) (β : Bool) (L : Option (Content k)) (cv : Content k)
    (R : Option (Content k)) (h : Hdr k Q) (hj : j < N) :
    (gSteps M x N j β L cv R h).length ≤ 3 * N + 5 := by
  unfold gSteps
  rcases L with _ | cl <;> rcases R with _ | cr <;>
    simp [leftS, bitsS, rightS, fixedS] <;> omega

theorem length_gSpecs {j : ℕ} (hj : j < N) {st : List (Pred k Q × Pred k Q)}
    (h : st ∈ gSpecs M x N j) : st.length ≤ 3 * N + 5 := by
  obtain ⟨β, L, cv, R, hd, rfl⟩ := mem_gSpecs M x h
  exact length_gSteps M x j β L cv R hd hj

theorem length_kSteps (hN : 0 < N) : (kSteps M N).length ≤ N + 4 := by
  simp [kSteps, fixedS]; omega

end PartB
