import Proof.Interp

/-!
# The interpreted structure represents the database of the reduction

`(interp q).Map A` represents (`Spec.Rep`) the instance `⟨gDB …, 0⟩` of `Proof.Comb`, built on
the vertices of `A`, and is well-formed; hence the reduction from Max Cut.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity
open Problem Spec

set_option linter.unusedSimpArgs false

namespace Proof79

section Values

variable {q : Param} {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A]

theorem binNum_map (b : (interp q).Map A → Prop) :
    binNum PLe Posn b = {p | Posn p ∧ b p}.ncard := by
  unfold binNum bitRank
  have h : ∀ p : (interp q).Map A, {r | Posn r ∧ PLe r p ∧ r ≠ p} = ∅ := by
    intro p
    ext r
    simp [not_PLe]
  simp only [h, Set.ncard_empty, pow_zero]
  exact finsum_one

theorem factVal_eP (u v : A) : factVal (eP q u v) = -1 := by
  unfold factVal
  rw [binNum_map]
  have h : {p : (interp q).Map A | Posn p ∧ TBit (eP q u v) p} = ∅ := by
    ext p
    simp only [TBit_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have : tg (eP q u v) = Tg.ef := rfl
    rw [this]
    simp
  have hn : TNeg (eP q u v) := (TNeg_iff _).mpr rfl
  rw [h, Set.ncard_empty]
  simp [numVal, hn]

/-- The value of the diagonal facts. -/
noncomputable def mVal (A : Type) : ℕ := 2 * Nat.card A ^ 2

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
theorem ncard_pos [Finite A] :
    ({p : Tg × (Fin 2 → A) | p.1 = .pos1 ∨ p.1 = .pos2}).ncard = mVal A := by
  have h : {p : Tg × (Fin 2 → A) | p.1 = .pos1 ∨ p.1 = .pos2} =
      ({Tg.pos1, Tg.pos2} : Set Tg) ×ˢ (Set.univ : Set (Fin 2 → A)) := by
    ext p
    simp
  rw [h, Set.ncard_prod, Set.ncard_pair (by decide), Set.ncard_univ, Nat.card_fun]
  simp [mVal]

theorem factVal_df [Finite A] (v : A) : factVal (pt q .df v) = (mVal A : ℤ) := by
  unfold factVal
  rw [binNum_map]
  have h : {p : (interp q).Map A | Posn p ∧ TBit (pt q .df v) p} =
      {p : (interp q).Map A | tg p = .pos1 ∨ tg p = .pos2} := by
    ext p
    simp only [TBit_iff, Posn_iff, Set.mem_ofPred_eq]
    have : tg (pt q .df v) = Tg.df := rfl
    rw [this]
    simp
  have hn : ¬TNeg (pt q .df v) := by rw [TNeg_iff]; exact fun h => by cases h
  have hc : ({p : (interp q).Map A | tg p = .pos1 ∨ tg p = .pos2}).ncard = mVal A := ncard_pos
  rw [h, hc]
  simp [numVal, hn]

/-- The number of marked pairs. -/
noncomputable def kVal (A : Type) [Language.markedArcGraph.Structure A] : ℕ :=
  {p : A × A | MAGMarked p.1 p.2}.ncard

/-- The bit position `(pos1, (a, b))`. -/
def posPt (q : Param) (x : A × A) : (interp q).Map A := (Tg.pos1, ![x.1, x.2])

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
theorem posPt_injective : Function.Injective (posPt q (A := A)) := by
  intro x y h
  have h1 := congrArg (fun p : Tg × (Fin 2 → A) => p.2 0) h
  have h2 := congrArg (fun p : Tg × (Fin 2 → A) => p.2 1) h
  exact Prod.ext h1 h2

theorem factVal_bf (mn : A) : factVal (pt q .bf mn) = (kVal A : ℤ) := by
  unfold factVal
  rw [binNum_map]
  have h : {p : (interp q).Map A | Posn p ∧ TBit (pt q .bf mn) p} =
      posPt q '' {p : A × A | MAGMarked p.1 p.2} := by
    ext p
    simp only [TBit_iff, Posn_iff, Set.mem_ofPred_eq, Set.mem_image]
    have : tg (pt q .bf mn) = Tg.bf := rfl
    rw [this]
    constructor
    · rintro ⟨-, h⟩
      simp only [reduceCtorEq, false_and, true_and, false_or] at h
      refine ⟨(cd p 0, cd p 1), h.2, ?_⟩
      change ((Tg.pos1, ![cd p 0, cd p 1]) : Tg × (Fin 2 → A)) = p
      refine Prod.ext h.1.symm ?_
      funext i
      fin_cases i <;> rfl
    · rintro ⟨x, hx, rfl⟩
      have h1 : tg (posPt q x) = Tg.pos1 := rfl
      have h2 : cd (posPt q x) 0 = x.1 := rfl
      have h3 : cd (posPt q x) 1 = x.2 := rfl
      rw [h1, h2, h3]
      simp [hx]
  have hn : ¬TNeg (pt q .bf mn) := by rw [TNeg_iff]; exact fun h => by cases h
  rw [h, Set.ncard_image_of_injective _ posPt_injective]
  simp [numVal, hn, kVal]

theorem boundVal_map : boundVal ((interp q).Map A) = 0 := by
  unfold boundVal
  rw [binNum_map]
  have h : {p : (interp q).Map A | Posn p ∧ KBit p} = ∅ := by
    ext p
    simp [not_KBit]
  rw [h, Set.ncard_empty]
  simp [numVal, not_KNeg]

end Values

section Rep

variable {q : Param} {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A]

/-- Base of the fresh names: above both constants. -/
def nB (q : Param) : ℕ := q.c₁ + q.c₂ + 1

/-- The names of the points, by tag. -/
def nameT (q : Param) (ι : A → ℕ) : Tg → A → ℕ
  | .vtx, v => nB q + 2 + ι v
  | .c1, _ => q.c₁
  | .c2, _ => q.c₂
  | .d, _ => nB q
  | .bot, _ => nB q + 1
  | _, _ => 0

/-- The naming of the elements of the interpreted structure. -/
def name (q : Param) (ι : A → ℕ) (a : (interp q).Map A) : ℕ := nameT q ι (tg a) (cd a 0)

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
@[simp] theorem name_pt (ι : A → ℕ) (t : Tg) (v : A) : name q ι (pt q t v) = nameT q ι t v := rfl

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
@[simp] theorem name_c2T (ι : A → ℕ) (v : A) : name q ι (pt q (c2T q) v) = q.c₂ := by
  rw [name_pt, c2T]
  split_ifs with h
  · exact h
  · rfl

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
@[simp] theorem tg_pt (t : Tg) (v : A) : tg (pt q t v) = t := rfl

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
theorem pt_ne {t t' : Tg} {v v' : A} (h : t ≠ t') : pt q t v ≠ pt q t' v' :=
  fun e => h (congrArg tg e)

/-- The database of the reduction, on the vertices of `A`. -/
noncomputable def theDB (q : Param) (A : Type) [Language.markedArcGraph.Structure A] [Fintype A]
    [Finite A] (ι : A → ℕ) : DB :=
  gDB q (fun v => nB q + 2 + ι v) (nB q) (nB q + 1) (MAGAdj (A := A)) (mVal A) (kVal A)

variable {mn : A} (hmn : ∀ y, mn ≤ y)
include hmn

theorem active_cases {a : (interp q).Map A} (h : Active a) :
    (∃ v, a = pt q .vtx v) ∨ a = pt q .c1 mn ∨ a = pt q (c2T q) mn ∨ a = pt q .d mn ∨
      a = pt q .bot mn := by
  obtain ⟨b, h | h | h | h | ⟨e, h | h⟩⟩ := h
  · rcases (S1_iff hmn _ _).mp h with ⟨v, rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rcases (S1_iff hmn _ _).mp h with ⟨v, -, rfl | rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl rfl)
  · rcases (S2_iff hmn _ _).mp h with ⟨v, rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rcases (S2_iff hmn _ _).mp h with ⟨v, -, rfl | rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases (TKey_iff hmn _ _ _).mp h with ⟨u, v, -, -, -, rfl, -⟩ | ⟨v, -, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rcases (TKey_iff hmn _ _ _).mp h with ⟨u, v, -, -, -, -, rfl⟩ | ⟨v, -, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem rep [Fintype A] [Finite A] {ι : A → ℕ} (hι : Function.Injective ι) :
    Rep q ((interp q).Map A) (name q ι) ⟨theDB q A ι, 0⟩ := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y v => ?_, boundVal_map.symm,
    fun a b ha hb he => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · change (x, y) ∈ gS1 _ _ _ _ ↔ _
    rw [mem_gS1]
    simp only [S1_iff hmn]
    constructor
    · rintro (⟨v, h⟩ | ⟨v, h⟩ | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ⟨pt q .vtx v, pt q .c1 mn, Or.inl ⟨v, rfl, Or.inl rfl⟩, rfl, rfl⟩
      · exact ⟨pt q .vtx v, pt q .d mn, Or.inl ⟨v, rfl, Or.inr rfl⟩, rfl, rfl⟩
      · exact ⟨pt q .bot mn, pt q .c1 mn, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨a, b, (⟨v, rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩
      · exact Or.inl ⟨v, rfl⟩
      · exact Or.inr (Or.inl ⟨v, rfl⟩)
      · exact Or.inr (Or.inr rfl)
  · change (x, y) ∈ gS2 _ _ _ _ ↔ _
    rw [mem_gS2]
    simp only [S2_iff hmn]
    constructor
    · rintro (⟨v, h⟩ | ⟨v, h⟩ | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ⟨pt q .vtx v, pt q (c2T q) mn, Or.inl ⟨v, rfl, Or.inl rfl⟩, rfl, name_c2T _ _⟩
      · exact ⟨pt q .vtx v, pt q .d mn, Or.inl ⟨v, rfl, Or.inr rfl⟩, rfl, rfl⟩
      · exact ⟨pt q .bot mn, pt q (c2T q) mn, Or.inr ⟨rfl, rfl⟩, rfl, name_c2T _ _⟩
    · rintro ⟨a, b, (⟨v, rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩
      · exact Or.inl ⟨v, by rw [name_c2T]; rfl⟩
      · exact Or.inr (Or.inl ⟨v, rfl⟩)
      · exact Or.inr (Or.inr (by rw [name_c2T]; rfl))
  · change (x, y, v) ∈ gT _ _ _ _ _ ↔ _
    rw [mem_gT]
    simp only [TKey_iff hmn]
    constructor
    · rintro (⟨u, w, h1, h2, h⟩ | ⟨w, h⟩ | h) <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl⟩ := h
      · exact ⟨eP q u w, pt q .vtx u, pt q .vtx w, Or.inl ⟨u, w, h1, h2, rfl, rfl, rfl⟩, rfl, rfl,
          factVal_eP u w⟩
      · exact ⟨pt q .df w, pt q .vtx w, pt q .vtx w, Or.inr (Or.inl ⟨w, rfl, rfl, rfl⟩), rfl, rfl,
          factVal_df w⟩
      · exact ⟨pt q .bf mn, pt q .bot mn, pt q .bot mn, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), rfl, rfl,
          factVal_bf mn⟩
    · rintro ⟨e, a, b, (⟨u, w, h1, h2, rfl, rfl, rfl⟩ | ⟨w, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩),
        rfl, rfl, rfl⟩
      · rw [factVal_eP]; exact Or.inl ⟨u, w, h1, h2, rfl⟩
      · rw [factVal_df]; exact Or.inr (Or.inl ⟨w, rfl⟩)
      · rw [factVal_bf]; exact Or.inr (Or.inr rfl)
  · rcases active_cases hmn ha with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl <;>
      rcases active_cases hmn hb with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl <;>
      (try rw [name_c2T] at he) <;>
      simp only [name_pt, nameT, nB] at he <;>
      first
        | rfl
        | (exfalso; omega)
        | rw [hι (by omega : ι v = ι w)]
        | rw [c2T, if_pos he]
        | rw [c2T, if_pos he.symm]
  · rw [Mark1_iff hmn]
    rcases active_cases hmn ha with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl
    · simp only [name_pt, nameT, nB]
      exact iff_of_false (by omega) (pt_ne (by decide))
    · exact iff_of_true rfl rfl
    · rw [name_c2T, c2T]
      split_ifs with h
      · simp [h]
      · exact iff_of_false (fun e => h e.symm) (pt_ne (by decide))
    · simp only [name_pt, nameT, nB]
      exact iff_of_false (by omega) (pt_ne (by decide))
    · simp only [name_pt, nameT, nB]
      exact iff_of_false (by omega) (pt_ne (by decide))
  · rw [Mark2_iff hmn]
    rcases active_cases hmn ha with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl
    · simp only [name_pt, nameT, nB]
      refine iff_of_false (by omega) (pt_ne ?_)
      unfold c2T; split_ifs <;> decide
    · simp only [name_pt, nameT, c2T]
      split_ifs with h
      · simp [h]
      · exact iff_of_false h (pt_ne (by decide))
    · exact iff_of_true (name_c2T _ _) rfl
    · simp only [name_pt, nameT, nB]
      refine iff_of_false (by omega) (pt_ne ?_)
      unfold c2T; split_ifs <;> decide
    · simp only [name_pt, nameT, nB]
      refine iff_of_false (by omega) (pt_ne ?_)
      unfold c2T; split_ifs <;> decide

theorem wf : WF q ((interp q).Map A) := by
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_, fun hc a => ?_, fun hc a h => ?_⟩
  · rw [Mark1_iff hmn] at ha hb; rw [ha, hb]
  · rw [Mark2_iff hmn] at ha hb; rw [ha, hb]
  · rw [Mark1_iff hmn, Mark2_iff hmn, c2T, if_pos hc]
  · obtain ⟨h1, h2⟩ := h
    rw [Mark1_iff hmn] at h1
    rw [Mark2_iff hmn, h1, c2T, if_neg hc] at h2
    exact pt_ne (by decide) h2

end Rep

/-- Correctness of the reduction. -/
theorem correct_iff (q : Param) (A : Type) [Language.markedArcGraph.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] : MaxCut A ↔ (wellFormed q ⊓ problem q) ((interp q).Map A) := by
  classical
  obtain ⟨mn, hmn⟩ := Finite.exists_min (id : A → A)
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat A
  let _ : Fintype A := Fintype.ofFinite A
  have hW : wellFormed q ((interp q).Map A) := (realize_wfSentence q _).mpr (wf hmn)
  rw [DecisionProblem.min_holds, problem_iff_of_rep (rep hmn hι)]
  have H : Hyp q (fun v => nB q + 2 + ι v) (nB q) (nB q + 1) :=
    ⟨fun v w h => hι (by simpa using h), fun v => by omega, by unfold nB; omega,
      by unfold nB; omega⟩
  have hm : 2 * Fintype.card A ≤ mVal A := by
    unfold mVal
    rw [Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)
  change HasLargeCut A ↔ _
  unfold theDB
  rw [isYes_gDB_iff H hm]
  unfold HasLargeCut MaxCutOn
  have hcut : ∀ S : A → Prop, {p : A × A | CutRel MAGAdj S p.1 p.2}.ncard =
      (cutF (MAGAdj (A := A)) S).card := by
    intro S
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [cutF, CutRel]
  simp only [hcut]
  exact ⟨fun h => ⟨hW, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩

/-- **The reduction**: Max Cut ordered-FO-reduces to the decision version of GLB-CQA(g()). -/
noncomputable def red (q : Param) : MaxCut ≤ᶠᵒ[≤] (wellFormed q ⊓ problem q) where
  Tag := Tg
  dim := 2
  toInterpretation := interp q
  correct A _ _ _ _ := correct_iff q A

end Proof79
