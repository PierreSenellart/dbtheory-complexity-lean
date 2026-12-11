import Proof.HardFilter
import Proof.Struct
import DescriptiveComplexity.RelComposition

/-!
# coNP-hardness, by reduction from non-3-colorability

A graph `G` is not 3-colorable iff the Boolean CQ with one atom `E(x, y)` per edge has a
⪯^cod-generalization with respect to the single negative example `K₃` (Corollary 4.7 with one
example: the product with `e_q` is `e_q` itself, and the existence of a generalization is the
absence of a homomorphism from `e_q` to `K₃`).
-/

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

variable {V : Type} [LinearOrder V] [Language.graph.Structure V] [Fintype V] [Nonempty V]

theorem mem_k3Facts (u v : ℕ) : (0, [u, v]) ∈ k3Facts ↔ u < 3 ∧ v < 3 ∧ u ≠ v := by
  simp only [k3Facts, k3Pairs, colDigits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.cons.injEq, and_true, true_and]
  simp only [ofBits, List.foldr, Bool.toNat_false, Bool.toNat_true]
  omega

theorem fact_shape_k3 (f : Problem.Fact) (hf : f ∈ k3Facts) : f.1 = 0 ∧ f.2.length = 2 := by
  simp only [k3Facts, List.mem_flatMap, List.mem_singleton] at hf
  obtain ⟨p, -, rfl⟩ := hf
  simp

theorem mem_bodyFacts (α : Problem.Fact) :
    α ∈ bodyFacts V ↔ ∃ x y : V, Edge x y ∧ α = (0, [vVal x, vVal y]) := by
  simp only [bodyFacts, List.mem_flatMap]
  constructor
  · rintro ⟨x, -, y, -, h⟩
    split_ifs at h with he
    · exact ⟨x, y, he, by simpa using h⟩
    · simp at h
  · rintro ⟨x, y, he, rfl⟩
    exact ⟨x, mem_sortV x, y, mem_sortV y, by simp [he]⟩

theorem vVal_injective : Function.Injective (vVal (V := V)) := by
  intro x y h
  rw [vVal, vVal, ofBits_eq_iff] at h
  obtain ⟨t, ht, hx⟩ := List.getElem_of_mem (mem_sortV x)
  have := h t
  rw [vDigits, vDigits, List.getD_eq_getElem _ _ (by simpa using ht),
    List.getD_eq_getElem _ _ (by simpa using ht)] at this
  simp only [List.getElem_map, hx, decide_true] at this
  simpa using this.symm

theorem wf_xG : (xG V).WellFormed := by
  have hsh : ∀ p ∈ (xG V).schema, p = (0, 2) := by
    rintro p (⟨α, hα, rfl⟩ | ⟨e, he, f, hf, rfl⟩)
    · obtain ⟨x, y, -, rfl⟩ := (mem_bodyFacts α).mp hα
      rfl
    · simp only [xG, Finset.empty_union, Finset.mem_singleton] at he
      subst he
      simp only [List.mem_toFinset] at hf
      obtain ⟨h1, h2⟩ := fact_shape_k3 f hf
      rw [h1, h2]
  refine ⟨fun p hp p' hp' _ => by rw [hsh p hp, hsh p' hp'], ⟨rfl, fun α hα => Or.inl ⟨α, hα, rfl⟩,
    fun x hx => by simp [xG] at hx⟩, fun e he => ?_⟩
  simp only [xG, Finset.empty_union, Finset.mem_singleton] at he
  subst he
  rfl

theorem answers_iff_colorable :
    Problem.Answers (qstar (xG V).query []) (k3Facts.toFinset, ([] : List ℕ)).1 [] ↔
      ThreeColorable V := by
  rw [answers_qstar_iff]
  simp only [xG, List.length_nil, true_and, Nat.not_lt_zero, false_implies, implies_true]
  have hmatch : ∀ (α : Problem.Fact) (fs : List Problem.Fact), Match α fs [] ↔ fs = [] := by
    intro α fs
    unfold Match
    exact List.forall₂_nil_right_iff
  simp only [hmatch, forall_eq, List.map_nil]
  have hcomp : ∀ (G : List ℕ → ℕ) (a b : ℕ),
      ((List.range [a, b].length).map fun t => G (col [ [a, b] ] t)) = [G [a], G [b] ] := by
    intro G a b
    simp [List.range_succ, col]
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨fun x => if h : H [vVal x] < 3 then ⟨_, h⟩ else 0, fun x y hxy => ?_⟩
    have := hH _ ((mem_bodyFacts _).mpr ⟨x, y, hxy, rfl⟩)
    simp only [List.mem_toFinset] at this
    rw [hcomp H, mem_k3Facts] at this
    obtain ⟨h1, h2, h3⟩ := this
    simp only [h1, h2, dite_true, ne_eq, Fin.mk.injEq]
    exact h3
  · rintro ⟨c, hc⟩
    let G : List ℕ → ℕ := fun l => if h : ∃ x, l = [vVal x] then (c h.choose).val else 0
    have hG : ∀ z : V, G [vVal z] = (c z).val := by
      intro z
      have h : ∃ x, [vVal z] = [vVal x] := ⟨z, rfl⟩
      simp only [G, dif_pos h]
      congr 2
      exact vVal_injective (List.singleton_inj.mp h.choose_spec).symm
    refine ⟨G, ?_⟩
    intro α hα
    obtain ⟨x, y, hxy, rfl⟩ := (mem_bodyFacts α).mp hα
    simp only [List.mem_toFinset]
    rw [hcomp G, hG, hG, mem_k3Facts]
    exact ⟨(c x).2, (c y).2, fun h => hc x y hxy (Fin.ext h)⟩

theorem isYes_xG : Problem.IsYes 1 (xG V) ↔ ¬ ThreeColorable V := by
  rw [isYes_iff 1 (xG V) [] (fun e => by simp [xG])]
  have hsafe : SafeQ (qstar (xG V).query []) := by
    intro v hv
    simp [qstar, prodHead, xG] at hv
  simp only [wf_xG, hsafe, true_and]
  have hcard : (xG V).pos.card + (xG V).neg.card ≤ 1 := by simp [xG]
  simp only [hcard, true_and]
  constructor
  · intro h hc
    exact h _ (by simp [xG]) (answers_iff_colorable.mpr hc)
  · intro h e he
    simp only [xG, Finset.mem_singleton] at he
    subst he
    exact fun ha => h (answers_iff_colorable.mp ha)

/-- **The reduction from non-3-colorability.** -/
def threeColCompl_reduction : ThreeColᶜ ≤ᶠᵒ[≤] (Spec.wellFormed 1 ⊓ Spec.problem 1) where
  Tag := HTag
  dim := 3
  toInterpretation := hardInterp
  correct := fun V _ _ _ _ => by
    have := Fintype.ofFinite V
    change ¬ ThreeColorable V ↔ Spec.wellFormed 1 (Out V) ∧ Problem.IsYes 1 (parse (word (Out V)))
    rw [parse_out, isYes_xG]
    exact ⟨fun h => ⟨wellFormed_out 1, h⟩, And.right⟩

/-- The complement of a relativized reduction. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

/-- **coNP-hardness** for the bound `1`. -/
theorem hard_coNP : DescriptiveComplexity.coNP.Hard (Spec.wellFormed 1 ⊓ Spec.problem 1) := by
  rw [show DescriptiveComplexity.coNP = PiP (0 + 1) from rfl, hard_piP_succ_iff 0]
  intro L _ Q hQ
  have hc := (piSODefinable_iff_compl 1 Q).mp hQ
  obtain ⟨f⟩ := (hard_sigmaP_succ_iff 0 ThreeCol).mp threeCol_NP_hard Qᶜ hc
  have g : Q ≤ʳᶠᵒ[≤] ThreeColᶜ :=
    (relCompl f).congrSource (fun A _ _ => not_not)
  exact ⟨g.trans threeColCompl_reduction.toRel⟩

end Proof

end
