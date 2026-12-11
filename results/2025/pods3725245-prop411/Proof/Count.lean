import Proof.Gadget

/-!
# The counting argument of the reduction from vertex cover

An abstract database `Ξ` built from copies `ι e (D')` of the completion `D'` of a gadget,
one per edge `e` of a graph, glued along the endpoint facts `β u`. Under the hypotheses
satisfied by the encoding of Definition 4.5 (Claim 4.6 being the hypothesis `hsat`), the
graph has a vertex cover of size at most `k` iff `Ξ` has a contingency set of size at most
`k + c · |E|`. This replaces Proposition 4.2 and Claim 4.12 of the paper by a direct
argument on the gadget's hitting sets (`gadget_facts`).
-/

namespace Proof

open Problem

section Sums

variable {ι α : Type}

theorem ncard_biUnion_le (s : Finset ι) (t : ι → Set α) (ht : ∀ i ∈ s, (t i).Finite) :
    (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)) _)

theorem ncard_biUnion_eq (s : Finset ι) (t : ι → Set α) (ht : ∀ i ∈ s, (t i).Finite)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) :
    (⋃ i ∈ s, t i).ncard = ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    have hfin : (⋃ i ∈ s, t i).Finite :=
      Set.Finite.biUnion s.finite_toSet fun i hi => ht i (Finset.mem_insert_of_mem hi)
    rw [Set.ncard_union_eq _ (ht a (Finset.mem_insert_self a s)) hfin,
      ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)]
    refine Set.disjoint_iUnion₂_right.mpr fun i hi => ?_
    exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

end Sums

theorem sat_mono {β γ : Type} {L : Set (List γ)} {D₁ D₂ : Set (β × γ × β)} (h : D₁ ⊆ D₂) :
    Satisfies L D₁ → Satisfies L D₂ := by
  rintro ⟨w, ⟨hmem, hcons⟩, hlab⟩
  exact ⟨w, ⟨fun e he => h (hmem e he), hcons⟩, hlab⟩

section Count

variable {n : ℕ} {L : Set (List (Fin n))} {Γ : PreGadget n} {A M : Type}

/-- The counting argument. -/
theorem count_iff [Finite A] (E : Set (A × A)) (ι : A × A → Fct n → M × Fin n × M)
    (β : A → M × Fin n × M)
    (hinj : ∀ e ∈ E, Set.InjOn (ι e) Γ.completion)
    (hin : ∀ e ∈ E, ι e Γ.fIn = β e.1) (hout : ∀ e ∈ E, ι e Γ.fOut = β e.2)
    (hβ : Function.Injective β)
    (hint : ∀ e ∈ E, ∀ e' ∈ E, ∀ f ∈ Γ.completion \ {Γ.fIn, Γ.fOut}, ∀ f' ∈ Γ.completion,
      ι e f = ι e' f' → e = e')
    (hβint : ∀ e ∈ E, ∀ f ∈ Γ.completion \ {Γ.fIn, Γ.fOut}, ∀ u, ι e f ≠ β u)
    (hsat : ∀ C, Satisfies L ((Set.range β ∪ ⋃ e ∈ E, ι e '' Γ.completion) \ C) ↔
      ∃ e ∈ E, Satisfies L (Γ.completion \ ι e ⁻¹' C))
    (c : ℕ) (hlow : ∀ T : Set (Fct n), T.Finite → ¬ Satisfies L (Γ.completion \ T) →
        c + 1 ≤ mu {Γ.fIn, Γ.fOut} T)
    (Tin Tout : Set (Fct n)) (hfi : Tin.Finite) (hfo : Tout.Finite)
    (hVi : Tin ⊆ Γ.completion) (hVo : Tout ⊆ Γ.completion)
    (hhi : ¬ Satisfies L (Γ.completion \ Tin)) (hho : ¬ Satisfies L (Γ.completion \ Tout))
    (h2 : Γ.fOut ∉ Tin) (h4 : Γ.fIn ∉ Tout)
    (h5 : (Tin \ {Γ.fIn, Γ.fOut}).ncard ≤ c) (h6 : (Tout \ {Γ.fIn, Γ.fOut}).ncard ≤ c)
    (k : ℕ) :
    (∃ C ⊆ (Set.range β ∪ ⋃ e ∈ E, ι e '' Γ.completion), C.Finite ∧
        C.ncard ≤ k + c * E.ncard ∧
        ¬ Satisfies L ((Set.range β ∪ ⋃ e ∈ E, ι e '' Γ.completion) \ C)) ↔
      ∃ S : Set A, (∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) ∧ S.ncard ≤ k := by
  classical
  set D' := Γ.completion
  set F : Set (Fct n) := {Γ.fIn, Γ.fOut}
  have hE : E.Finite := Set.toFinite E
  set Ef := hE.toFinset
  have hEf : ∀ e, e ∈ Ef ↔ e ∈ E := fun e => hE.mem_toFinset
  have hEcard : E.ncard = Ef.card := Set.ncard_eq_toFinset_card E hE
  constructor
  · rintro ⟨C, hCsub, hCf, hCcard, hCsat⟩
    rw [hsat] at hCsat
    simp only [not_exists, not_and] at hCsat
    set Ce : A × A → Set (Fct n) := fun e => D' ∩ ι e ⁻¹' C
    have hCef : ∀ e ∈ E, (Ce e).Finite := by
      intro e he
      refine Set.Finite.of_finite_image (hCf.subset ?_) ((hinj e he).mono Set.inter_subset_left)
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    have hCelow : ∀ e ∈ E, c + 1 ≤ mu F (Ce e) := by
      intro e he
      refine hlow _ (hCef e he) ?_
      have : D' \ Ce e = D' \ ι e ⁻¹' C := by
        ext x
        simp [Ce]
      rw [this]
      exact hCsat e he
    set B : Set A := {u | β u ∈ C}
    set U : Set (A × A) := {e | e ∈ E ∧ β e.1 ∉ C ∧ β e.2 ∉ C}
    refine ⟨B ∪ Prod.fst '' U, ?_, ?_⟩
    · intro e he
      by_cases ha : β e.1 ∈ C
      · exact Or.inl (Or.inl ha)
      by_cases hb : β e.2 ∈ C
      · exact Or.inr (Or.inl hb)
      exact Or.inl (Or.inr ⟨e, ⟨he, ha, hb⟩, rfl⟩)
    -- per-edge lower bounds
    have hper : ∀ e ∈ E, c + (if e ∈ U then 1 else 0) ≤ (Ce e \ F).ncard := by
      intro e he
      have hl := hCelow e he
      unfold mu at hl
      split_ifs with hU
      · have hempty : Ce e ∩ F = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨-, hxC⟩ hxF
          rcases hxF with rfl | rfl
          · exact hU.2.1 (by rw [← hin e he]; exact hxC)
          · exact hU.2.2 (by rw [← hout e he]; exact hxC)
        rw [hempty, Set.ncard_empty] at hl
        omega
      · have := min_le_left 1 (Ce e ∩ F).ncard
        omega
    have hsum : c * Ef.card + U.ncard ≤ ∑ e ∈ Ef, (Ce e \ F).ncard := by
      have hUf : U.ncard = (Ef.filter (· ∈ U)).card := by
        rw [Set.ncard_eq_toFinset_card U (hE.subset fun e he => he.1)]
        congr 1
        ext e
        simp only [Set.Finite.mem_toFinset, Finset.mem_filter, hEf]
        exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
      rw [hUf, Finset.card_filter, mul_comm, ← smul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e he => hper e ((hEf e).mp he)
    -- the pieces of `C`
    have hpieces : B.ncard + ∑ e ∈ Ef, (Ce e \ F).ncard ≤ C.ncard := by
      have himg : ∀ e ∈ Ef, (ι e '' (Ce e \ F)).ncard = (Ce e \ F).ncard := fun e he =>
        Set.InjOn.ncard_image ((hinj e ((hEf e).mp he)).mono
          (Set.sdiff_subset.trans Set.inter_subset_left))
      rw [← Finset.sum_congr rfl himg]
      have hfin : ∀ e ∈ Ef, (ι e '' (Ce e \ F)).Finite := fun e he =>
        ((hCef e ((hEf e).mp he)).sdiff).image _
      rw [← ncard_biUnion_eq Ef _ hfin ?_]
      · have hd : Disjoint (β '' B) (⋃ e ∈ Ef, ι e '' (Ce e \ F)) := by
          refine Set.disjoint_iUnion₂_right.mpr fun e he => ?_
          rw [Set.disjoint_left]
          rintro _ ⟨u, -, rfl⟩ ⟨x, ⟨⟨hxD, -⟩, hxF⟩, hx⟩
          exact hβint e ((hEf e).mp he) x ⟨hxD, hxF⟩ u hx
        rw [← Set.InjOn.ncard_image hβ.injOn, ← Set.ncard_union_eq hd
          ((Set.toFinite B).image _) (Set.Finite.biUnion Ef.finite_toSet hfin)]
        refine Set.ncard_le_ncard ?_ hCf
        rintro _ (⟨u, hu, rfl⟩ | hx)
        · exact hu
        · simp only [Set.mem_iUnion] at hx
          obtain ⟨e, -, x, ⟨⟨-, hx⟩, -⟩, rfl⟩ := hx
          exact hx
      · intro e he e' he' hne
        rw [Set.disjoint_left]
        rintro _ ⟨x, ⟨⟨hxD, -⟩, hxF⟩, rfl⟩ ⟨x', ⟨⟨hx'D, -⟩, -⟩, hx'⟩
        exact hne (hint e ((hEf e).mp he) e' ((hEf e').mp he') x ⟨hxD, hxF⟩ x' hx'D hx'.symm)
    have hS := (Set.ncard_union_le B (Prod.fst '' U)).trans
      (Nat.add_le_add_left (Set.ncard_image_le (hE.subset (show U ⊆ E from fun e he => he.1))) _)
    rw [hEcard] at hCcard
    omega
  · rintro ⟨S, hS, hSk⟩
    set T : A × A → Set (Fct n) := fun e => if e.1 ∈ S then Tin else Tout
    have hTf : ∀ e, (T e).Finite := fun e => by
      simp only [T]
      split_ifs
      · exact hfi
      · exact hfo
    have hTD : ∀ e, T e ⊆ D' := fun e => by
      simp only [T]
      split_ifs
      · exact hVi
      · exact hVo
    have hTc : ∀ e, (T e \ F).ncard ≤ c := fun e => by
      simp only [T]
      split_ifs
      · exact h5
      · exact h6
    have hTsat : ∀ e, ¬ Satisfies L (D' \ T e) := fun e => by
      simp only [T]
      split_ifs
      · exact hhi
      · exact hho
    refine ⟨β '' S ∪ ⋃ e ∈ Ef, ι e '' (T e \ F), ?_, ?_, ?_, ?_⟩
    · rintro _ (⟨u, -, rfl⟩ | hx)
      · exact Or.inl ⟨u, rfl⟩
      · simp only [Set.mem_iUnion] at hx
        obtain ⟨e, he, x, ⟨hxT, -⟩, rfl⟩ := hx
        refine Or.inr ?_
        simp only [Set.mem_iUnion]
        exact ⟨e, (hEf e).mp he, x, hTD e hxT, rfl⟩
    · exact ((Set.toFinite S).image _).union
        (Set.Finite.biUnion Ef.finite_toSet fun e _ => ((hTf e).sdiff).image _)
    · refine (Set.ncard_union_le _ _).trans ?_
      refine Nat.add_le_add ((Set.ncard_image_le (Set.toFinite S)).trans hSk) ?_
      refine (ncard_biUnion_le Ef _ fun e _ => ((hTf e).sdiff).image _).trans ?_
      rw [hEcard, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun e _ =>
        (Set.ncard_image_le (hTf e).sdiff).trans (hTc e)
    · rw [hsat]
      rintro ⟨e, he, hsat'⟩
      refine hTsat e (sat_mono ?_ hsat')
      rintro x ⟨hxD, hxC⟩
      refine ⟨hxD, fun hxT => hxC ?_⟩
      by_cases hxF : x ∈ F
      · rcases hxF with rfl | rfl
        · have hS1 : e.1 ∈ S := by
            by_contra hn
            simp only [T, hn, ite_false] at hxT
            exact h4 hxT
          refine Or.inl ⟨e.1, hS1, ?_⟩
          exact (hin e he).symm
        · have hS1 : e.1 ∉ S := by
            intro hn
            simp only [T, hn, ite_true] at hxT
            exact h2 hxT
          have hS2 : e.2 ∈ S := (hS e he).resolve_left hS1
          exact Or.inl ⟨e.2, hS2, (hout e he).symm⟩
      · refine Or.inr ?_
        simp only [Set.mem_iUnion]
        exact ⟨e, (hEf e).mpr he, x, ⟨hxT, hxF⟩, rfl⟩

end Count

end Proof
