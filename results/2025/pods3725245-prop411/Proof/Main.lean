import Proof.Struct

/-!
# Proposition 4.11: gadgets imply NP-hardness

The FO reduction from Vertex Cover to `RES_set(L)` that encodes a graph with the gadget.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem

section Main

variable (q : Param) (Γ : PreGadget q.n) (N c : ℕ)

/-- The edges of a marked graph, without loops. -/
def edges (A : Type) [Language.markedGraph.Structure A] : Set (A × A) :=
  {e | e.1 ≠ e.2 ∧ MGAdj e.1 e.2}

variable {A : Type} [Language.markedGraph.Structure A]

theorem mem_factsOf_iff (hV : Γ.Valid) (hN : ∀ g ∈ Γ.D, g.1 < N ∧ g.2.2 < N)
    (x : MU N c A × Fin q.n × MU N c A) :
    Spec.Edge q (A := (interp q Γ N c).Map A) x.2.1 x.1 x.2.2 ↔
      x ∈ Xi N c (edges A) (Γ := Γ) := by
  obtain ⟨⟨τ₀, p⟩, b, ⟨τ₁, p'⟩⟩ := x
  rw [interp_edge, mem_Xi N c hV]
  constructor
  · rintro (⟨rfl, rfl, rfl, h1, h2, h3⟩ | ⟨g, hg, rfl, hne, hadj, h1, h2⟩)
    · refine Or.inl ⟨p 0, ?_⟩
      simp only [bfact, Prod.mk.injEq, true_and]
      constructor
      · funext i
        fin_cases i <;> simp [h1]
      · funext i
        fin_cases i <;> simp [h2, h3]
    · refine Or.inr ⟨(p' 0, p' 1), ⟨hne, hadj⟩, g, hg, ?_⟩
      rw [iota_lift]
      simp only [← h1, ← h2]
  · rintro (⟨u, hu⟩ | ⟨e, ⟨hne, hadj⟩, g, hg, h⟩)
    · simp only [bfact, Prod.mk.injEq] at hu
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hu
      exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [iota_lift] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl, h2⟩ := h
      have hp' := h2
      rw [img_head N c hV hN hg] at hp'
      simp only [Prod.mk.injEq] at hp'
      obtain ⟨-, rfl⟩ := hp'
      refine Or.inr ⟨g, hg, rfl, by simpa using hne, by simpa using hadj, ?_, ?_⟩
      · simpa using h1
      · simpa using h2

theorem factsOf_eq (hV : Γ.Valid) (hN : ∀ g ∈ Γ.D, g.1 < N ∧ g.2.2 < N) :
    (Spec.factsOf q ((interp q Γ N c).Map A) : Set (MU N c A × Fin q.n × MU N c A)) =
      Xi N c (edges A) (Γ := Γ) :=
  Set.ext fun x => mem_factsOf_iff q Γ N c hV hN x

theorem marked_ncard [Finite A] :
    {x : (interp q Γ N c).Map A | Spec.Marked q x}.ncard =
      {u : A | MGMarked u}.ncard + c * (edges A).ncard := by
  have hset : ({x : (interp q Γ N c).Map A | Spec.Marked q x} : Set (MU N c A)) =
      (fun u : A => ((GTag.mk, ![u, u]) : MU N c A)) '' {u | MGMarked u} ∪
      (fun je : Fin c × (A × A) => ((GTag.em je.1, ![je.2.1, je.2.2]) : MU N c A)) ''
        (Set.univ ×ˢ edges A) := by
    ext ⟨τ, p⟩
    change Spec.Marked q (A := (interp q Γ N c).Map A) (τ, p) ↔ _
    rw [interp_marked]
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      true_and, Prod.mk.injEq, Prod.exists, edges]
    constructor
    · rintro (⟨rfl, h1, h2⟩ | ⟨⟨j, rfl⟩, h1, h2⟩)
      · refine Or.inl ⟨p 0, h2, rfl, ?_⟩
        funext i
        fin_cases i <;> simp [h1]
      · exact Or.inr ⟨j, p 0, p 1, ⟨h1, h2⟩, rfl, vec2_eta p⟩
    · rintro (⟨u, hu, rfl, rfl⟩ | ⟨j, u, v, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, hu⟩
      · exact Or.inr ⟨⟨j, rfl⟩, h1, h2⟩
  have hinj1 : Function.Injective (fun u : A => ((GTag.mk, ![u, u]) : MU N c A)) := by
    intro u u' h
    simp only [Prod.mk.injEq, vec2_eq] at h
    exact h.2.1
  have hinj2 : Function.Injective
      (fun je : Fin c × (A × A) => ((GTag.em je.1, ![je.2.1, je.2.2]) : MU N c A)) := by
    rintro ⟨j, u, v⟩ ⟨j', u', v'⟩ h
    simp only [Prod.mk.injEq, vec2_eq, GTag.em.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  change ({x : (interp q Γ N c).Map A | Spec.Marked q x} : Set (MU N c A)).ncard = _
  rw [hset, Set.ncard_union_eq, Set.ncard_image_of_injective _ hinj1,
    Set.ncard_image_of_injective _ hinj2, Set.ncard_prod]
  · simp
  · rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨⟨j, e⟩, -, h⟩
    simp at h

end Main

theorem coverOn_iff {A : Type} [Language.markedGraph.Structure A] :
    CoverOn (MGAdj (A := A)) (MGMarked (A := A)) ↔
      ∃ S : Set A, (∀ e ∈ edges A, e.1 ∈ S ∨ e.2 ∈ S) ∧ S.ncard ≤ {u : A | MGMarked u}.ncard := by
  constructor
  · rintro ⟨C, hC, hcard⟩
    exact ⟨{x | C x}, fun e he => hC e.1 e.2 he.1 he.2, hcard⟩
  · rintro ⟨S, hS, hcard⟩
    exact ⟨fun x => x ∈ S, fun x y hxy hadj => hS (x, y) ⟨hxy, hadj⟩, hcard⟩

/-- The reduction from Vertex Cover. -/
theorem reduction (q : Param) : Nonempty (VertexCover ≤ᶠᵒ (Spec.wellFormed q ⊓ Spec.problem q)) := by
  obtain ⟨Γ, hG⟩ := q.hasGadget
  have hV : Γ.Valid := hG.1
  obtain ⟨c, hlow, Tin, Tout, hfi, hfo, hVi, hVo, hhi, hho, -, h2, -, h4, h5, h6⟩ :=
    gadget_facts hG
  set N := Γ.D.sum (fun g => g.1 + g.2.2) + Γ.tIn + Γ.tOut + 1
  have hN : ∀ g ∈ Γ.D, g.1 < N ∧ g.2.2 < N := by
    intro g hg
    have := Finset.single_le_sum (f := fun g : ℕ × Fin q.n × ℕ => g.1 + g.2.2)
      (fun _ _ => Nat.zero_le _) hg
    constructor <;> omega
  have hNi : Γ.tIn < N := by omega
  have hNo : Γ.tOut < N := by omega
  have hε : [] ∉ q.L := fun h => hhi ⟨[], ⟨by simp, by simp⟩, h⟩
  have ha : [Γ.a] ∉ q.L := by
    intro h
    refine hho ⟨[Γ.fIn], ⟨?_, ?_⟩, h⟩
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      exact ⟨fIn_mem Γ, h4⟩
    · intro i hi
      simp at hi
  refine ⟨{ Tag := GTag N c, dim := 2, toInterpretation := interp q Γ N c,
            correct := fun A _ _ _ => ?_ }⟩
  have hfinM : Finite ((interp q Γ N c).Map A) := (interp q Γ N c).map_finite A
  change (Finite A ∧ CoverOn (MGAdj (A := A)) (MGMarked (A := A))) ↔ _
  rw [DecisionProblem.min_holds, Spec.wellFormed_iff, true_and]
  change _ ↔ Spec.Holds q ((interp q Γ N c).Map A)
  unfold Spec.Holds
  rw [marked_ncard, coverOn_iff]
  have hfacts := factsOf_eq q Γ N c (A := A) hV hN
  have hE : ∀ e ∈ edges A, e.1 ≠ e.2 := fun e he => he.1
  have hcount := count_iff (L := q.L) (Γ := Γ) (edges A) (iota Γ N c) (bfact Γ N c)
    (fun e he => iota_injOn N c hN hNi hNo (hE e he))
    (fun e _ => iota_fIn N c e) (fun e _ => iota_fOut N c hV e)
    (bfact_injective N c)
    (by
      intro e _ e' _ f hf f' hf' h
      rcases (mem_completion Γ f).mp hf.1 with ⟨g, hg, rfl⟩ | hfF | hfF
      · rcases (mem_completion Γ f').mp hf' with ⟨g', hg', rfl⟩ | rfl | rfl
        · exact copy_edge_unique N c hV hN hg hg' (congrArg (fun x => x.2.2) h)
        · rw [iota_fIn] at h
          exact absurd h (copy_ne_bfact N c hV hN hg e _)
        · rw [iota_fOut N c hV] at h
          exact absurd h (copy_ne_bfact N c hV hN hg e _)
      · exact absurd (Or.inl hfF) hf.2
      · exact absurd (Or.inr hfF) hf.2)
    (by
      intro e _ f hf u
      rcases (mem_completion Γ f).mp hf.1 with ⟨g, hg, rfl⟩ | hfF | hfF
      · exact copy_ne_bfact N c hV hN hg e u
      · exact absurd (Or.inl hfF) hf.2
      · exact absurd (Or.inr hfF) hf.2)
    (fun C => sat_Xi N c hV hN hNi hNo (edges A) hE q.L hε ha C)
    c hlow Tin Tout hfi hfo hVi hVo hhi hho h2 h4 h5 h6 {u : A | MGMarked u}.ncard
  constructor
  · rintro ⟨-, hcov⟩
    refine ⟨hfinM, fun x y => interp_foreign q Γ N c x y, ?_⟩
    unfold Spec.ResLe
    erw [hfacts]
    exact hcount.mpr hcov
  · rintro ⟨-, -, hres⟩
    refine ⟨inferInstance, ?_⟩
    unfold Spec.ResLe at hres
    erw [hfacts] at hres
    exact hcount.mp hres

end Proof
