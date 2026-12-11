import Spec
import Proof.Defs
import Proof.Sort
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction and the recovery map are polynomial-time
-/

namespace Proof

open Problem Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Change of output encoding along an identity of encoded words. -/
theorem computableInPolyTime_of_enc_eq {α β β' : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encOut' : β' ↪ List Bool} {f : α → β} {g : α → β'}
    (h : ComputableInPolyTime f encIn encOut) (heq : ∀ a, encOut' (g a) = encOut (f a)) :
    ComputableInPolyTime g encIn encOut' := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, St, hfin, tm, fun a => by rw [heq]; exact htm a⟩

theorem encList_map {α β : Type} (e : α ↪ List Bool) (e' : β ↪ List Bool) (g : α → β)
    (hg : ∀ a, e' (g a) = e a) (l : List α) : encList e' (l.map g) = encList e l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hg, ih]

/-! ### Duplicate-freeness of the list of facts -/

theorem nodup_edgeFacts (A : List (List Bool)) : (edgeFacts A).Nodup := by
  unfold edgeFacts
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine List.Nodup.map (fun j j' h => ?_) (List.nodup_range.filter _)
    simp only [Prod.mk.injEq, List.cons.injEq, Nat.add_right_cancel_iff, and_true, true_and] at h
    exact h
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i i' _ _ hii' a ha ha'
    simp only [List.mem_map, List.mem_filter] at ha ha'
    obtain ⟨j, _, rfl⟩ := ha
    obtain ⟨j', _, h⟩ := ha'
    simp only [Prod.mk.injEq] at h
    exact hii' h.1.symm

theorem nodup_loopFacts (n : ℕ) : (loopFacts n).Nodup := by
  unfold loopFacts
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · refine List.Nodup.map (fun k k' h => ?_) List.nodup_range
    simp only [Prod.mk.injEq] at h
    exact h.1
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro j j' _ _ hjj' a ha ha'
    simp only [List.mem_map] at ha ha'
    obtain ⟨k, _, rfl⟩ := ha
    obtain ⟨k', _, h⟩ := ha'
    simp only [Prod.mk.injEq, List.cons.injEq, Nat.add_right_cancel_iff] at h
    exact hjj' h.2.1.symm

theorem nodup_dbList (A : List (List Bool)) : (dbList A).Nodup := by
  unfold dbList
  refine List.Nodup.append (nodup_edgeFacts A) (nodup_loopFacts _) ?_
  intro a ha ha'
  unfold edgeFacts at ha
  unfold loopFacts at ha'
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at ha ha'
  obtain ⟨i, _, j, _, rfl⟩ := ha
  obtain ⟨j', _, k, _, h⟩ := ha'
  simp only [Prod.mk.injEq, List.cons.injEq] at h
  omega

/-! ### The encoding of the reduced instance -/

/-- The encoded words of the facts, sorted. -/
def dbWordsOf (A : List (List Bool)) : List (List Bool) :=
  sortWords ((dbList A).map Spec.encAtom)

theorem enc_reduce (A : List (List Bool)) :
    Spec.enc (reduce A) =
      encPair Spec.encSchema (encPair Spec.encQuery (encList encBits))
        (schemaOf A.length, queryOf A.length, dbWordsOf A) := by
  change frame (Spec.encSchema _) ++ (frame (Spec.encQuery _) ++ encList encBits
    (Spec.dbWords (dbList A).toFinset)) = _
  simp only [encPair_apply]
  congr 3
  rw [Spec.dbWords, dbWordsOf, sortWords_eq_sort _
    ((nodup_dbList A).map Spec.encAtom.injective)]
  congr 1
  ext w
  simp

theorem computableInPolyTime_dbWordsOf :
    ComputableInPolyTime dbWordsOf Cslib.Complexity.encBoolTable (encList encBits) := by
  have hdb : ComputableInPolyTime dbList Cslib.Complexity.encBoolTable
      (encList Spec.encAtom) := by
    unfold dbList edgeFacts loopFacts Spec.encAtom
    fun_prop
  have hmap : ComputableInPolyTime (fun A => (dbList A).map Spec.encAtom)
      Cslib.Complexity.encBoolTable (encList encBits) :=
    computableInPolyTime_of_enc_eq hdb fun A =>
      encList_map Spec.encAtom encBits Spec.encAtom (fun _ => rfl) _
  have hlex : ∀ {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → List Bool},
      ComputableInPolyTime f encIn encBits → ComputableInPolyTime g encIn encBits →
      ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool :=
    fun hf hg => bits_lex_le.comp (hf.prod hg)
  have hsort : ComputableInPolyTime sortWords (encList encBits) (encList encBits) := by
    unfold sortWords rank
    fun_prop
  exact hsort.comp hmap

/-- **The query map is polynomial-time.** -/
theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce Cslib.Complexity.encBoolTable Spec.enc := by
  have hs : ComputableInPolyTime (fun A : List (List Bool) => schemaOf A.length)
      Cslib.Complexity.encBoolTable Spec.encSchema := by
    unfold schemaOf Spec.encSchema
    fun_prop
  have hq : ComputableInPolyTime (fun A : List (List Bool) => queryOf A.length)
      Cslib.Complexity.encBoolTable Spec.encQuery := by
    unfold queryOf mainAtoms loopAtoms Spec.encQuery Spec.encAtom
    fun_prop
  have hd := computableInPolyTime_dbWordsOf
  have h : ComputableInPolyTime
      (fun A : List (List Bool) => (schemaOf A.length, queryOf A.length, dbWordsOf A))
      Cslib.Complexity.encBoolTable
      (encPair Spec.encSchema (encPair Spec.encQuery (encList encBits))) := by
    fun_prop
  exact computableInPolyTime_of_enc_eq h enc_reduce

/-- **The recovery map is polynomial-time.** -/
theorem computableInPolyTime_post :
    ComputableInPolyTime post (encPair Cslib.Complexity.encBoolTable encNat) encNat := by
  unfold post
  fun_prop

end Proof
