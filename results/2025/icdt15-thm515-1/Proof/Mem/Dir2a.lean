import Proof.Mem.Dir1

/-!
# From `AbsYes` to the certificate: normalization
-/

set_option linter.unusedSectionVars false

namespace EDF.Mem
open Problem Spec FirstOrder Language

variable {A : Type} [L.Structure A] [Finite A]

open Classical in
/-- The data of `AbsYes`, with the query example fixed. -/
def AbsData (q0 : A) (t0 : List A) (C₁ : Finset (GAtom A)) (Q : Finset (GAtom (A ⊕ ℕ))) :
    Prop :=
  EFEx q0 ∧ EFQuery q0 ∧ RepTupB q0 t0 ∧
    (↑C₁ ⊆ FactsB q0) ∧ GHomTo (FactsB q0) t0 ↑C₁ t0 ∧ GIsCore (↑C₁ : Set (GAtom A)) t0 ∧
    GIsCore (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl) ∧
    (∀ v ∈ t0, Sum.inl v ∈ gadom (↑Q : Set (GAtom (A ⊕ ℕ)))) ∧
    (∀ f ∈ Q, ∃ (e : A) (g : GAtom A), EFEx e ∧ g ∈ FactsB e ∧ g.1 = f.1 ∧
      g.2.length = f.2.length) ∧
    (symmDiff (C₁.image (gmap Sum.inl)) Q).card ≤ boundB A ∧
    (∀ (e : A) (t : List A), IsPosB e → RepTupB e t →
      GHomTo (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl) (FactsB e) t) ∧
    (∀ (e : A) (t : List A), IsNegB e → RepTupB e t →
      ¬ GHomTo (↑Q : Set (GAtom (A ⊕ ℕ))) (t0.map Sum.inl) (FactsB e) t)

theorem absYes_iff_data : AbsYes A ↔ ∃ (q0 : A) (t0 : List A) (C₁ : Finset (GAtom A))
    (Q : Finset (GAtom (A ⊕ ℕ))), AbsData q0 t0 C₁ Q := Iff.rfl

variable (hwf : WFCore A) (hnb : ∀ a : A, ¬ EFBad a)
include hwf hnb

/-- In a one-element structure, `Q` may be taken to be `C₁`. -/
theorem absData_subsingleton [Subsingleton A] {q0 : A} {t0 : List A} {C₁ : Finset (GAtom A)}
    {Q : Finset (GAtom (A ⊕ ℕ))} (h : AbsData q0 t0 C₁ Q) :
    AbsData q0 t0 C₁ (C₁.image (gmap Sum.inl)) := by
  classical
  have : Nonempty A := ⟨q0⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, -, -, -⟩ := h
  have hinl : Set.InjOn (Sum.inl : A → A ⊕ ℕ) (gvals (↑C₁ : Set (GAtom A)) t0) :=
    Sum.inl_injective.injOn
  have hcoe : (↑(C₁.image (gmap (Sum.inl : A → A ⊕ ℕ))) : Set (GAtom (A ⊕ ℕ))) =
      gmap Sum.inl '' ↑C₁ := Finset.coe_image
  have hnotpos : ∀ e : A, ¬ IsPosB e := by
    intro e he; exact he.2.1 (Subsingleton.elim e q0 ▸ h2)
  have hnotneg : ∀ e : A, ¬ IsNegB e := by
    intro e he; exact he.2.1 (Subsingleton.elim e q0 ▸ h2)
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, fun e _ he => absurd he (hnotpos e),
    fun e _ he => absurd he (hnotneg e)⟩
  · rw [hcoe, gisCore_rename hinl]; exact h6
  · intro v hv
    rw [hcoe, gadom_image]
    refine ⟨v, ?_, rfl⟩
    obtain ⟨m, hm⟩ := (mem_of_repTupB h3).1 hv
    obtain ⟨a, m', hfa, harg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q0 m v h1 h2 hm
    obtain ⟨g, hg⟩ := h5
    have hgv : g v = v := map_eq_self_of' hg.2 v hv
    obtain ⟨-, -, -, f, hf⟩ := fact_good hwf hnb hfa h1
    have hfq : f ∈ FactsB q0 := by rw [← atoms_sysEx hwf hnb h1]; exact ⟨a, hfa, hf⟩
    refine ⟨gmap g f, hg.1 f hfq, ?_⟩
    rw [gmap_snd, ← hgv]
    exact List.mem_map_of_mem (List.mem_of_getElem? ((hf.2 _ v).2 ⟨m', rfl, harg⟩))
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    exact ⟨q0, g, h1, h4 hg, rfl, by simp⟩
  · refine le_trans (le_of_eq (Finset.card_eq_zero.2 ?_)) (Nat.zero_le _)
    ext f; simp [Finset.mem_symmDiff]
where
  map_eq_self_of' {V : Type} {g : V → V} : ∀ {l : List V}, l.map g = l → ∀ x ∈ l, g x = x
    | [], _, x, hx => by simp at hx
    | y :: l, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact map_eq_self_of' h.2 x hx

end EDF.Mem
