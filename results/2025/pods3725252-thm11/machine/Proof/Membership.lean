import Proof.Subseq
import Proof.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! # Another MCS (with `|Z| ≤ n`) is in NP

The witness is an MCS `X ∉ Z`; the verifier checks the promise on `Z`, the bound on `|Z|`, and
that `X` is an MCS not in `Z` [the paper, end of Section 3, citing [23]]. -/

open scoped List
open Turing.MultiTapeTM Cslib.Complexity

namespace AMCS

theorem isMCS_iff_MCSL {S : Finset Problem.Str} {l : List (List ℕ)} (h : ∀ T, T ∈ S ↔ T ∈ l)
    (X : List ℕ) : Problem.IsMCS S X ↔ MCSL l X := by
  have hc : ∀ Y, Problem.IsCommonSubseq S Y ↔ CommonL l Y := fun Y => by
    simp only [Problem.IsCommonSubseq, Problem.IsSubseq, CommonL, h]
  simp only [Problem.IsMCS, MCSL, hc, Problem.IsSubseq]

theorem mem_sortedList (s : Finset Problem.Str) (T : Problem.Str) :
    T ∈ s ↔ T ∈ Spec.sortedList s := (Finset.mem_sort _).symm

theorem card_le_maxLen_iff (S Z : Finset Problem.Str) :
    (decide ((Spec.sortedList Z).length = 0) ||
      (Spec.sortedList S).any (fun T => decide ((Spec.sortedList Z).length ≤ T.length))) = true ↔
      Z.card ≤ Problem.zBoundConst * Problem.maxLen S := by
  simp only [Spec.sortedList, Finset.length_sort, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Finset.mem_sort, Problem.zBoundConst, one_mul, Problem.maxLen]
  constructor
  · rintro (h | ⟨T, hT, h⟩)
    · omega
    · exact h.trans (Finset.le_sup (f := List.length) hT)
  · intro h
    by_cases hS : S.Nonempty
    · obtain ⟨T, hT, hTs⟩ := Finset.exists_mem_eq_sup S hS List.length
      exact Or.inr ⟨T, hT, hTs ▸ h⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      left; simpa using h

theorem check_iff (i : Problem.Instance) (X : List ℕ) :
    check (i, X) = true ↔ (∀ Z ∈ i.Z, Problem.IsMCS i.S Z) ∧
      i.Z.card ≤ Problem.zBoundConst * Problem.maxLen i.S ∧ Problem.IsMCS i.S X ∧ X ∉ i.Z := by
  have hS := mem_sortedList i.S
  have hZ := mem_sortedList i.Z
  simp only [check, checkL, Bool.and_eq_true, List.all_eq_true, isMCSB_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, card_le_maxLen_iff, isMCS_iff_MCSL hS, ← hZ, and_assoc]

theorem mem_NP : {i | Problem.IsYes i} ∈ NP Spec.enc := by
  refine mem_NP_of_check (p := Polynomial.X) (Decoder.nat.list : Decoder Spec.encStr)
    check_polyTime (fun i X h => ?_) (fun i hi => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := (check_iff i X).1 h
    exact ⟨h1, h2, X, h3, h4⟩
  · obtain ⟨h1, h2, X, h3, h4⟩ := hi
    refine ⟨X, (check_iff i X).2 ⟨h1, h2, h3, h4⟩, ?_⟩
    rw [Polynomial.eval_X]
    have hMCSL := (isMCS_iff_MCSL (mem_sortedList i.S) X).1 h3
    have hne : Spec.sortedList i.S ≠ [] := by
      intro he
      have := hMCSL.2 (X ++ [0]) (List.sublist_append_left _ _) (fun T hT => by simp [he] at hT)
      simpa using congrArg List.length this
    obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ hne
    have hXT : X <+ T := hMCSL.1 T hT
    calc (Spec.encStr X).length ≤ (Spec.encStr T).length := length_encList_sublist encNat hXT
      _ ≤ (encList Spec.encStr (Spec.sortedList i.S)).length :=
          SizedListEncoding.length_elem_le (encL := encList Spec.encStr) _ T hT
      _ ≤ (Spec.enc i).length := by
          show _ ≤ (frame (encList Spec.encStr (Spec.sortedList i.S)) ++
            encList Spec.encStr (Spec.sortedList i.Z)).length
          simp [length_frame]; omega

end AMCS
