import Proof.Final5
import DescriptiveComplexity.Exponential.Inclusions

/-!
# The reduction from the wide corridor, and the hardness theorem
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A]

/-- The promise of the wide corridor is the linearity of the order of the instance. -/
theorem wellFormed_iff [Finite A] :
    (wideTileData A).WellFormed ↔ IsLinOrd (WTLe (A := A)) := by
  constructor
  · rintro ⟨hl, -⟩
    exact ⟨fun x => hl.1 (Sum.inr x), fun x y z h1 h2 => hl.2.1 (Sum.inr x) (Sum.inr y) (Sum.inr z) h1 h2,
      fun x y h1 h2 => Sum.inr_injective (hl.2.2.1 (Sum.inr x) (Sum.inr y) h1 h2),
      fun x y => hl.2.2.2 (Sum.inr x) (Sum.inr y)⟩
  · intro h
    have hs := isLinOrd_wmSetLe h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨Sum.inl fun _ => False, fun _ hc => hc.elim⟩⟩
    · rintro (s | x)
      · exact hs.1 s
      · exact h.1 x
    · rintro (s | x) (t | y) (u | z) h1 h2 <;>
        first
          | exact trivial
          | exact False.elim h1
          | exact False.elim h2
          | exact hs.2.1 _ _ _ h1 h2
          | exact h.2.1 _ _ _ h1 h2
    · rintro (s | x) (t | y) h1 h2 <;>
        first
          | exact False.elim h1
          | exact False.elim h2
          | exact congrArg Sum.inl (hs.2.2.1 _ _ h1 h2)
          | exact congrArg Sum.inr (h.2.2.1 _ _ h1 h2)
    · rintro (s | x) (t | y)
      · exact hs.2.2.2 s t
      · exact Or.inl trivial
      · exact Or.inr trivial
      · exact h.2.2.2 x y

/-- The digits, listed in increasing order. -/
theorem exists_digits [Finite A] (hlin : IsLinOrd (WTLe (A := A))) :
    ∃ ds : List A, ds.Nodup ∧ SortedBy (WTLe (A := A)) ds ∧ ∀ y, WTDig y ↔ y ∈ ds := by
  classical
  have := Fintype.ofFinite A
  let r : A → A → Prop := fun a b => WTLe a b
  haveI : IsTrans A r := ⟨hlin.2.1⟩
  haveI : Std.Antisymm r := ⟨hlin.2.2.1⟩
  haveI : Std.Total r := ⟨hlin.2.2.2⟩
  refine ⟨(Finset.univ.filter fun y => WTDig y).sort r, Finset.sort_nodup _ _, ?_, fun y => ?_⟩
  · intro i j hi hj hij
    have hp := Finset.pairwise_sort (Finset.univ.filter fun y => WTDig y) r
    have h1 : r _ _ := List.pairwise_iff_getElem.mp hp i j hi hj hij
    refine ⟨h1, fun h2 => ?_⟩
    have := hlin.2.2.1 _ _ h1 h2
    have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp this
    omega
  · rw [Finset.mem_sort]; simp

variable [LinearOrder A]

/-- The output structure is finite. -/
noncomputable instance outFintype [Finite A] : Fintype (Out A) := by
  haveI := Fintype.ofFinite A
  exact inferInstanceAs (Fintype (Tag × (Fin 1 → A)))

instance outNonempty [Nonempty A] : Nonempty (Out A) :=
  inferInstanceAs (Nonempty (Tag × (Fin 1 → A)))

/-- **The reduction is correct**: the wide corridor can be tiled iff the output structure is
not a (well-formed) yes-instance. -/
theorem reduction_correct (q : Problem.Param) [Finite A] [Nonempty A] :
    WideCorridor A ↔ ¬(Spec.wellFormed q (Out A) ∧ Spec.problem q (Out A)) := by
  obtain ⟨m, hm⟩ := Finite.exists_min (fun a : A => a)
  have hwf : Spec.wellFormed q (Out A) := by
    show (Out A) ⊨ wfSentence q
    rw [realize_wfSentence]
    exact wfProp_out m hm
  have hrep := represents_out m hm
  have hprob : Spec.problem q (Out A) ↔ Cont (vnum m .u) (Klang m) (gamma m) := by
    rw [← (shape_gamma m hm).isYes_iff q]
    constructor
    · rintro ⟨i, hi, hy⟩
      exact (isYes_iff_of_represents q hi hrep).mp hy
    · intro hy
      exact ⟨_, hrep, hy⟩
  rw [hprob, cont_iff m hm]
  change (wideTileData A).WellFormed ∧ (wideTileData A).CorridorTileable ↔ _
  by_cases hlin : IsLinOrd (WTLe (A := A))
  · obtain ⟨ds, hnd, hsort, hdig⟩ := exists_digits hlin
    have hdig' : ∀ y, (tsysOf A).dig y ↔ y ∈ ds := hdig
    rw [shapeNFA'_eq hnd hsort hdig' hlin]
    have hJ : ∀ j : Option A, JS j ↔ j ∈ Js ds := by
      intro j
      simp only [JS, Js, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨d, hd, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨d, (hdig d).mp hd, rfl⟩
      · rintro (rfl | ⟨d, hd, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨d, (hdig d).mpr hd, rfl⟩
    have hB := partB (S := tsysOf A) hnd (fun x => hlin.1 x) (fun y hy => (hdig y).mp hy)
    have hC := partC hnd hsort hdig hlin
    rw [wellFormed_iff]
    constructor
    · rintro ⟨-, ht⟩ ⟨-, hR⟩
      obtain ⟨w, hw, hno⟩ := hB.mpr (hC.mp ht)
      obtain ⟨z, hz, hall⟩ := hR hlin w hw
      obtain ⟨j, hj, hn⟩ := hno z hz
      exact hn (hall j ((hJ j).mpr hj))
    · intro h
      refine ⟨hlin, hC.mpr (hB.mp ?_)⟩
      by_contra hc
      apply h
      refine ⟨hwf, fun _ w hw => ?_⟩
      by_contra hw'
      apply hc
      refine ⟨w, hw, fun z hz => ?_⟩
      by_contra hz'
      apply hw'
      refine ⟨z, hz, fun j hj => ?_⟩
      by_contra hj'
      exact hz' ⟨j, (hJ j).mp hj, hj'⟩
  · rw [wellFormed_iff]
    constructor
    · rintro ⟨hl, -⟩; exact absurd hl hlin
    · intro h
      exact absurd ⟨hwf, fun hl => absurd hl hlin⟩ h

/-- **The reduction**: the wide corridor reduces to the complement of the variable-minimization
problem. -/
noncomputable def reduction (q : Problem.Param) :
    WideCorridor ≤ᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q)ᶜ where
  Tag := Tag
  dim := 1
  toInterpretation := interp
  correct A _ _ _ _ := by
    rw [reduction_correct q]
    rfl

/-- A relativized reduction between the complements gives one between the problems. -/
def relOfCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ) : P ≤ʳᶠᵒ[≤] Q where
  Tag := f.Tag
  tagFinite := f.tagFinite
  dim := f.dim
  toRelInterpretation := f.toRelInterpretation
  dom_nonempty := f.dom_nonempty
  correct A _ _ _ _ := not_iff_not.mp (f.correct A)

theorem hard_of_compl {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {P : DecisionProblem L}
    (h : EXPSPACE.Hard Pᶜ) : EXPSPACE.Hard P := by
  apply EXPSPACE_hard_of_sopfpDefinable
  intro L'' _ Q hQ
  have h' : CofinalHard (fun {L₀} [L₀.IsRelational] (P : DecisionProblem L₀) => SOPFPDefinable P)
      Pᶜ := h
  obtain ⟨f⟩ := (cofinalHard_iff _ _).mp h' Qᶜ (SOPFPDefinable.compl (P := Q) hQ)
  exact ⟨relOfCompl f⟩

end VM
