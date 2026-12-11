import Proof.Params
import DescriptiveComplexity.Computability.PcpComplete

/-!
# The reduction from PCP, and Theorem 33
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec Problem

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

section Words

variable (hG : Global A) [Finite A]
include hG

/-- The word `b` of `d`. -/
def wordOf (b : Bool) (d : A) : List A := (posL hG b d).map (letterAt b d)

theorem forall₂_at {b : Bool} {d : A} :
    ∀ {ps w : List A}, List.Forall₂ (At b d) ps w → w = ps.map (letterAt b d)
  | [], [], _ => rfl
  | p :: ps, c :: w, .cons h hrest => by
    rw [List.map_cons, forall₂_at hrest, at_fun hG h (letterAt_spec ⟨c, h⟩)]

theorem forall₂_letterAt {b : Bool} {d : A} :
    ∀ {ps : List A}, (∀ p ∈ ps, Used b d p) → List.Forall₂ (At b d) ps (ps.map (letterAt b d))
  | [], _ => .nil
  | p :: ps, h => .cons (letterAt_spec (h p (by simp)))
      (forall₂_letterAt fun q hq => h q (by simp [hq]))

theorem isWord_iff (b : Bool) (d : A) (w : List A) :
    (∃ ps : List A, ps.Pairwise OrdLt ∧ (∀ p, p ∈ ps ↔ Used b d p) ∧ List.Forall₂ (At b d) ps w) ↔
      w = wordOf hG b d := by
  constructor
  · rintro ⟨ps, hs, hm, hf⟩
    have : ps = posL hG b d := sorted_eq (fun a b h h' => h.2 (ord_antisymm' hG h.1 h'.1)) hs
      (posL_pairwise hG b d) fun x => (hm x).trans (mem_posL hG).symm
    subst this
    exact forall₂_at hG hf
  · rintro rfl
    exact ⟨posL hG b d, posL_pairwise hG b d, fun p => mem_posL hG,
      forall₂_letterAt hG fun p hp => (mem_posL hG).mp hp⟩

theorem isWordU_iff (d : A) (w : List A) : IsWordU d w ↔ w = wordOf hG false d := by
  rw [← isWord_iff hG]
  rfl

theorem isWordV_iff (d : A) (w : List A) : IsWordV d w ↔ w = wordOf hG true d := by
  rw [← isWord_iff hG]
  rfl

theorem forall₂_word_iff (b : Bool) (t : List A) (us : List (List A))
    (hb : ∀ d w, (if b then IsWordV d w else IsWordU d w) ↔ w = wordOf hG b d) :
    List.Forall₂ (fun d w => if b then IsWordV d w else IsWordU d w) t us ↔
      us = t.map (wordOf hG b) := by
  induction t generalizing us with
  | nil => cases us <;> simp
  | cons d t ih =>
    cases us with
    | nil => simp
    | cons w us =>
      simp only [List.forall₂_cons, List.map_cons, List.cons.injEq]
      rw [hb, ih]

end Words

section Match

variable {mn : A} (hmn : IsMin mn) (hG : Global A) [Finite A] {l : List (B A)}
  (hl : Spec.Enumerates l)
include hmn hG hl

theorem uI_inj : Function.Injective (uI hmn l) := fun _ _ h =>
  (idx_symE_inj hmn hG hl h).2 rfl

theorem hasMatch_iff :
    (params hmn hG l).HasMatch ↔ ∃ (t : List A) (us vs : List (List A)),
      t ≠ [] ∧ (∀ d ∈ t, DomG d) ∧ List.Forall₂ IsWordU t us ∧ List.Forall₂ IsWordV t vs ∧
        us.flatten = vs.flatten := by
  have hU := forall₂_word_iff hG false
  have hV := forall₂_word_iff hG true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hU hV
  have eqα : ∀ b d, wordI hmn hG l b d = (wordOf hG b d).map (uI hmn l) := by
    intro b d; simp [wordI, wordOf]
  have key : ∀ (b : Bool) (t : List A), (t.map (wordI hmn hG l b)).flatten =
      ((t.map (wordOf hG b)).flatten).map (uI hmn l) := by
    intro b t
    rw [List.map_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d _
    simp [eqα]
  constructor
  · rintro ⟨t, hne, hds, heq⟩
    refine ⟨t, t.map (wordOf hG false), t.map (wordOf hG true), hne,
      fun d hd => mem_domList.mp (hds d hd),
      (hU t _ (fun d w => isWordU_iff hG d w)).mpr rfl,
      (hV t _ (fun d w => isWordV_iff hG d w)).mpr rfl, ?_⟩
    simp only [params] at heq
    rw [key, key] at heq
    exact List.map_injective_iff.mpr (uI_inj hmn hG hl) heq
  · rintro ⟨t, us, vs, hne, hds, hu, hv, heq⟩
    rw [hU t us (fun d w => isWordU_iff hG d w)] at hu
    rw [hV t vs (fun d w => isWordV_iff hG d w)] at hv
    subst hu hv
    refine ⟨t, hne, fun d hd => mem_domList.mpr (hds d hd), ?_⟩
    simp only [params]
    rw [key, key, heq]

end Match

theorem exists_enum [Finite A] (hG : Global A) : ∃ l : List (B A), Spec.Enumerates l := by
  have := Fintype.ofFinite (B A)
  let L := (Finset.univ : Finset (B A)).toList
  let le : B A → B A → Bool := fun x y => decide (TRWLe x y)
  refine ⟨L.mergeSort le, ?_, ?_, ?_⟩
  · exact (List.mergeSort_perm L le).nodup_iff.mpr (Finset.nodup_toList _)
  · intro a
    rw [(List.mergeSort_perm L le).mem_iff]
    simp [L]
  · have hs := List.pairwise_mergeSort (le := le)
      (fun x y z h1 h2 => by
        simp only [le, decide_eq_true_eq] at *; exact wf_le_trans hG x y z h1 h2)
      (fun x y => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact wf_le_total hG x y) L
    exact hs.imp fun {a b} h => show TRWLe a b by simpa [le] using h

theorem global_of_wf [Finite A] [Nonempty A] (h : Spec.IsWF (B A)) : Global A := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  have hm' : IsMin m := fun x => hm x
  let x : B A := mk (.sym .eps) ![m, m, m] ⟨by simp [hm'], hm', hm'⟩
  exact ((rel_le x x).mp (h.le_refl x)).1

theorem correct (A : Type) [Language.pcp.Structure A] [LinearOrder A] [Finite A] [Nonempty A] :
    PCP A ↔ (Spec.wellFormed ⊓ Spec.problem) (interp.MapRel A) := by
  obtain ⟨mn, hmn⟩ := Finite.exists_min (id : A → A)
  have hmn' : IsMin mn := hmn
  change PcpOn A ↔ (B A ⊨ wfSentence) ∧ ∃ l : List (B A), Spec.Enumerates l ∧
    IsYes (readInstance (relOf (B A)) l)
  constructor
  · rintro ⟨hW, t, us, vs, hne, hds, hu, hv, heq⟩
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil t hne
    have hG : Global A := ⟨hW, d, hds d hd⟩
    refine ⟨realize_wfSentence.mpr (isWF hG), ?_⟩
    obtain ⟨l, hl⟩ := exists_enum hG
    refine ⟨l, hl, ?_⟩
    have := (Sem.isYes_iff (params_good hmn' hG hl) (rules_iff hmn' hG hl)).mpr
      ((hasMatch_iff hmn' hG hl).mpr ⟨t, us, vs, hne, hds, hu, hv, heq⟩)
    exact this
  · rintro ⟨hwf, l, hl, hyes⟩
    have hG := global_of_wf (realize_wfSentence.mp hwf)
    have := (Sem.isYes_iff (params_good hmn' hG hl) (rules_iff hmn' hG hl)).mp hyes
    exact ⟨hG.1, (hasMatch_iff hmn' hG hl).mp this⟩

/-- **The reduction**: PCP reduces to the all-E-graph termination problem. -/
def reduction : RelOrderedFOReduction PCP (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tag
  dim := 3
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ := by
    obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    have hm' : IsMin m := fun x => hm x
    exact ⟨.sym .eps, ![m, m, m], realize_domFormula.mpr
      (show Dom (.sym .eps) ![m, m, m] from ⟨by simp [hm'], hm', hm'⟩)⟩
  correct A _ _ _ _ := correct A

end Red

end
