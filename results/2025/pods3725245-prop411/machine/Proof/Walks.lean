import Proof.Instance

/-!
# Walks in the encoding (Claim 4.6) and the hypergraph of matches of the encoding
-/

namespace Proof

open Problem (PreGadget CDom IsWalk walkLabel matchHypergraph)
open Cslib.Complexity

section WalkLemmas

variable {β γ : Type}

theorem isWalk_nil (D : Set (β × γ × β)) : IsWalk D [] :=
  ⟨by simp, fun i h => by simp at h⟩

theorem isWalk_singleton {D : Set (β × γ × β)} {a : β × γ × β} : IsWalk D [a] ↔ a ∈ D :=
  ⟨fun h => h.1 a (by simp), fun h => ⟨by simpa using h, fun i hi => by simp at hi⟩⟩

theorem isWalk_cons_cons {D : Set (β × γ × β)} {a b : β × γ × β} {w : List (β × γ × β)} :
    IsWalk D (a :: b :: w) ↔ a ∈ D ∧ a.2.2 = b.1 ∧ IsWalk D (b :: w) := by
  constructor
  · rintro ⟨hm, hc⟩
    refine ⟨hm a (by simp), hc 0 (by simp), fun e he => hm e (List.mem_cons_of_mem _ he),
      fun i hi => ?_⟩
    have := hc (i + 1) (by simp at hi ⊢; omega)
    simpa using this
  · rintro ⟨ha, hab, hm, hc⟩
    refine ⟨fun e he => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ha
      · exact hm e he
    · rcases i with _ | i
      · simpa using hab
      · have := hc i (by simp at hi ⊢; omega)
        simpa using this

theorem isWalk_cons_of {D : Set (β × γ × β)} {a : β × γ × β} {w : List (β × γ × β)}
    (h : IsWalk D (a :: w)) : IsWalk D w := by
  cases w with
  | nil => exact isWalk_nil D
  | cons b w => exact (isWalk_cons_cons.1 h).2.2

/-- Walks are preserved by a map of facts induced by a map of elements. -/
theorem isWalk_map {β' γ' : Type} {D : Set (β × γ × β)} {D' : Set (β' × γ' × β')}
    (ψ : β → β') (lab : γ → γ') (hD : ∀ f ∈ D, (ψ f.1, lab f.2.1, ψ f.2.2) ∈ D')
    {w : List (β × γ × β)} (hw : IsWalk D w) :
    IsWalk D' (w.map fun f => (ψ f.1, lab f.2.1, ψ f.2.2)) := by
  refine ⟨fun e he => ?_, fun i hi => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact hD f (hw.1 f hf)
  · simp only [List.getElem_map]
    rw [hw.2 i (by simpa using hi)]

/-- Walks are reflected by a map of facts induced by an injective map of elements. -/
theorem isWalk_of_map {β' γ' : Type} {D : Set (β × γ × β)} {D' : Set (β' × γ' × β')}
    (ψ : β → β') (hψ : Function.Injective ψ) (lab : γ → γ')
    {w : List (β × γ × β)} (hD : ∀ f ∈ w, f ∈ D)
    (hw : IsWalk D' (w.map fun f => (ψ f.1, lab f.2.1, ψ f.2.2))) : IsWalk D w := by
  refine ⟨hD, fun i hi => ?_⟩
  have := hw.2 i (by simpa using hi)
  simp only [List.getElem_map] at this
  exact hψ this

end WalkLemmas

theorem hyp_ext {α : Type} {H H' : Problem.Hypergraph α} (hV : H.V = H'.V) (hE : H.E = H'.E) :
    H = H' := by
  cases H; cases H'; simp_all

theorem exists_list_of_forall {α β : Type} (C : Set α) (φ : α → β) :
    ∀ w : List β, (∀ f ∈ w, ∃ c ∈ C, f = φ c) → ∃ w0 : List α, (∀ c ∈ w0, c ∈ C) ∧ w = w0.map φ
  | [], _ => ⟨[], by simp, rfl⟩
  | f :: w, h => by
    obtain ⟨c, hc, rfl⟩ := h f (by simp)
    obtain ⟨w0, hw0, rfl⟩ := exists_list_of_forall C φ w (fun f hf => h f (by simp [hf]))
    exact ⟨c :: w0, by simp [hc]; exact hw0, rfl⟩

variable {n : ℕ} {Γ : PreGadget n} (hΓ : Γ.Valid) (G : Graph)
include hΓ

/-- Claim 4.6: every walk of the encoding is empty, a single vertex fact, or lies in a single
copy of the completion. -/
theorem walk_cases : ∀ w, IsWalk {f | f ∈ Xi Γ G} w →
    w = [] ∨ (∃ u, w = [vfact Γ.a.val u]) ∨
      ∃ i < (goodEdges G).length, ∀ f ∈ w, ∃ c ∈ Γ.completion, f = (compData Γ G).φ i c
  | [], _ => Or.inl rfl
  | [f], hw => by
    rcases (mem_Xi hΓ G).1 (isWalk_singleton.1 hw) with ⟨u, _, rfl⟩ | ⟨i, hi, g, hg, rfl⟩
    · exact Or.inr (Or.inl ⟨u, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, fun f hf => ⟨dfact g, dfact_mem Γ hg, by simpa using hf⟩⟩)
  | f :: f' :: w, hw => by
    obtain ⟨hf, hff', hw'⟩ := isWalk_cons_cons.1 hw
    have hf' : f ∈ Xi Γ G := hf
    right; right
    rcases walk_cases (f' :: w) hw' with h | ⟨u, h⟩ | ⟨i, hi, h⟩
    · cases h
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
      exfalso
      simp only [vfact] at hff'
      rcases (mem_Xi hΓ G).1 hf' with ⟨u', _, rfl⟩ | ⟨j, hj, g, hg, rfl⟩
      · simp only [vfact] at hff'; omega
      · have := phiC_dfact_head hΓ j (edgeAt G j).1 (edgeAt G j).2 hg
        simp only [compData] at hff'
        omega
    · refine ⟨i, hi, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · obtain ⟨c, hc, rfl⟩ := h f' (by simp)
        simp only [compData] at hff' ⊢
        set u := (edgeAt G i).1
        set v := (edgeAt G i).2
        rcases (mem_completion Γ).1 hc with ⟨g', hg', rfl⟩ | rfl | rfl
        · -- the tail of `f'` is the image of a gadget element
          have htail : (phiC Γ i u v (dfact g')).1 = psiC Γ i u v (Sum.inl g'.1) := rfl
          rw [htail] at hff'
          rcases (mem_Xi hΓ G).1 hf' with ⟨u', _, rfl⟩ | ⟨j, hj, g, hg, rfl⟩
          · simp only [vfact] at hff'
            rcases psiC_cases hΓ i u v (Sum.inl g'.1) with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ |
                ⟨h1, h2⟩ | ⟨x, h1, _, _, h2⟩
            · cases h1
            · cases h1
            · exact ⟨Γ.fIn, fIn_mem Γ, by rw [phiC_fIn hΓ]; congr 1; omega⟩
            · exact ⟨Γ.fOut, fOut_mem Γ, by rw [phiC_fOut hΓ]; congr 1; omega⟩
            · omega
          · have hh := phiC_dfact_head hΓ j (edgeAt G j).1 (edgeAt G j).2 hg
            simp only [compData] at hff' hh ⊢
            rcases psiC_cases hΓ i u v (Sum.inl g'.1) with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ |
                ⟨h1, h2⟩ | ⟨x, h1, _, _, h2⟩
            · cases h1
            · cases h1
            · omega
            · omega
            · have := (Nat.pair_eq_pair.1 (by omega : Nat.pair j g.2.2 = Nat.pair i x)).1
              subst this
              exact ⟨dfact g, dfact_mem Γ hg, rfl⟩
        · exfalso
          have htail : (phiC Γ i u v Γ.fIn).1 = 3 * u := rfl
          rw [htail] at hff'
          rcases (mem_Xi hΓ G).1 hf' with ⟨u', _, rfl⟩ | ⟨j, hj, g, hg, rfl⟩
          · simp only [vfact] at hff'; omega
          · have hh := phiC_dfact_head hΓ j (edgeAt G j).1 (edgeAt G j).2 hg
            simp only [compData] at hff' hh
            omega
        · exfalso
          have htail : (phiC Γ i u v Γ.fOut).1 = 3 * v := rfl
          rw [htail] at hff'
          rcases (mem_Xi hΓ G).1 hf' with ⟨u', _, rfl⟩ | ⟨j, hj, g, hg, rfl⟩
          · simp only [vfact] at hff'; omega
          · have hh := phiC_dfact_head hΓ j (edgeAt G j).1 (edgeAt G j).2 hg
            simp only [compData] at hff' hh
            omega
      · exact h e he

/-- The nodes of the encoding are the nodes of the composite. -/
theorem xi_eq_compV (L : Set (List (Fin n))) :
    {f | f ∈ Xi Γ G} = ((compData Γ G).comp fun _ => matchHypergraph L Γ.completion).V := by
  ext f
  simp only [Set.mem_setOf_eq, CompData.comp, matchHypergraph, Set.mem_union]
  rw [mem_Xi hΓ G]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨i, hi, g, hg, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨i, hi, dfact g, dfact_mem Γ hg, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨i, hi, x, hx, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · have he := mem_goodEdges.1 (edgeAt_mem hi)
      rcases (mem_completion Γ).1 hx with ⟨g, hg, rfl⟩ | rfl | rfl
      · exact Or.inr ⟨i, hi, g, hg, rfl⟩
      · exact Or.inl ⟨_, he.2.1, phiC_fIn hΓ _ _ _⟩
      · exact Or.inl ⟨_, he.2.2.1, phiC_fOut hΓ _ _ _⟩

theorem walkLabel_phiC (i u v : ℕ) (w : List (CDom × Fin n × CDom)) :
    walkLabel (w.map (phiC Γ i u v)) = (walkLabel w).map Fin.val := by
  simp [walkLabel, phiC]

/-- The hypergraph of matches of the encoding is the composite of the hypergraphs of matches of
the copies of the completion. -/
theorem match_eq_comp (L : Set (List (Fin n))) (hε : [] ∉ L) (ha : [Γ.a] ∉ L) :
    matchHypergraph ((List.map Fin.val) '' L) {f | f ∈ Xi Γ G} =
      (compData Γ G).comp fun _ => matchHypergraph L Γ.completion := by
  have hV := xi_eq_compV hΓ G L
  have key : (matchHypergraph ((List.map Fin.val) '' L) {f | f ∈ Xi Γ G}).E =
      ((compData Γ G).comp fun _ => matchHypergraph L Γ.completion).E := by
    ext m
    simp only [matchHypergraph, CompData.comp, Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, hw, ⟨l, hl, hlw⟩, rfl⟩
      rcases walk_cases hΓ G w hw with rfl | ⟨u, rfl⟩ | ⟨i, hi, h⟩
      · simp [walkLabel] at hlw
        subst hlw
        exact absurd hl hε
      · simp only [walkLabel, vfact, List.map_cons, List.map_nil] at hlw
        obtain ⟨b, rfl⟩ : ∃ b, l = [b] := by
          rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩ <;> simp at hlw
          exact ⟨b, rfl⟩
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlw
        rw [Fin.val_injective hlw] at hl
        exact absurd hl ha
      · obtain ⟨w0, hw0, rfl⟩ := exists_list_of_forall _ _ w h
        refine ⟨i, hi, {e | e ∈ w0}, ⟨w0, ?_, ?_, rfl⟩, ?_⟩
        · exact isWalk_of_map (psiC Γ i (edgeAt G i).1 (edgeAt G i).2)
            (psiC_injective hΓ (edgeAt_ne hΓ G hi)) Fin.val hw0 hw
        · simp only [compData] at hlw
          rw [walkLabel_phiC hΓ] at hlw
          rwa [List.map_injective_iff.2 Fin.val_injective hlw] at hl
        · ext e; simp
    · rintro ⟨i, hi, x, ⟨w0, hw0, hl, rfl⟩, rfl⟩
      refine ⟨w0.map ((compData Γ G).φ i), ?_, ?_, ?_⟩
      · have := isWalk_map (D' := {f | f ∈ Xi Γ G}) (psiC Γ i (edgeAt G i).1 (edgeAt G i).2)
          Fin.val (fun f hf => ?_) hw0
        · exact this
        · rw [hV]
          exact Or.inr ⟨i, hi, f, hf, rfl⟩
      · simp only [compData]
        rw [walkLabel_phiC hΓ]
        exact ⟨_, hl, rfl⟩
      · ext e; simp
  exact hyp_ext hV key

end Proof
