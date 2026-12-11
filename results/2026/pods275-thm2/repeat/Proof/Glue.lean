import Proof.CompileMain

/-!
# Glue: the abstract query pair is contained iff the encoded sentence has no finite model
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

section Glue

variable {A : Type} [FirstOrder.Language.finsat.Structure A] [Fintype A] (a0 : A)
  (els : List A) (rn : Sym A → ℕ) (rR rV : ℕ)

open Classical

/-- The arity of a symbol. -/
def Sym.arity (n : ℕ) (s : Sym A) : ℕ := n + if s.extra then 1 else 0

/-- The `Good` pairs: every existing symbol with its arity. -/
def goodSet (n : ℕ) : Set (ℕ × ℕ) := {p | ∃ s : Sym A, symex s ∧ p = (rn s, s.arity n)}

theorem aatom_map_rel {V W : Type} (σ : V → W) (α : AAtom V) : (α.map σ).rel = α.rel := rfl

theorem mkAtom_mono (hels : a0 ∈ els) (rR rV : ℕ) (hR : ∀ s, rn s ≠ rR) (hV : ∀ s, rn s ≠ rV)
    (t : MT) (ii : Fin 5 → A) (ak : AK) (b : A) :
    MonoAtom rR rV (mkAtom a0 els rn t ak ii b) := by
  refine ⟨hR _, hV _, ?_, ?_⟩
  · simp only [mkAtom, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, not_and]
    intro h; subst h; simp at hels
  · intro x hx
    simp only [mkAtom, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨p, -, rfl⟩ | hx
    · exact ⟨_, rfl⟩
    · cases h : aext a0 ak with
      | none => simp [h] at hx
      | some w => simp [h] at hx; exact ⟨w, hx⟩

theorem symex_asym (t : MT) (ak : AK) (ii : Fin 5 → A) (b : A) (hm : mex a0 t ii)
    (hb : aex a0 t ak ii b) : symex (asym t ak ii) := by
  obtain ⟨hk, -⟩ := hb
  cases ak <;> cases t <;> simp_all [kinds, asym, symex, mex, selKind]

theorem arity_asym (t : MT) (ak : AK) (ii : Fin 5 → A) (b : A) (hb : aex a0 t ak ii b) :
    (asym t ak ii).arity els.length = (mkAtom a0 els rn t ak ii b).args.length := by
  obtain ⟨hk, -⟩ := hb
  cases ak <;> cases t <;> simp_all [kinds, asym, mkAtom, aext, Sym.arity, Sym.extra]

theorem monoAtom_restrict {V : Type} {S : Set (AAtom V)} (h : ∀ α ∈ S, MonoAtom rR rV α)
    (β : AAtom {v // Occ S v}) (hβ : β ∈ restrict S) : MonoAtom rR rV β := by
  obtain ⟨h1, h2, h3, h4⟩ := h _ hβ
  refine ⟨h1, h2, fun he => h3 (by simp [AAtom.map, he]), fun t ht => ?_⟩
  cases t with
  | var w => exact ⟨w, rfl⟩
  | mars =>
    obtain ⟨w, hw⟩ := h4 .mars (by simp only [AAtom.map, List.mem_map]; exact ⟨_, ht, rfl⟩)
    cases hw
  | venus =>
    obtain ⟨w, hw⟩ := h4 .venus (by simp only [AAtom.map, List.mem_map]; exact ⟨_, ht, rfl⟩)
    cases hw

variable (νv : MT × (Fin 5 → A) → RK × A → ℕ) (νa : MT × (Fin 5 → A) → ℕ)

/-- The concrete disjunct of `Φ_s` attached to a small monomial. -/
def smallSet (i : SIdx a0) : Set Atom :=
  AAtom.conc (fun w : {v // Occ (mono a0 els rn i.1.1 i.1.2) v} => νv i.1 w.1) ''
    smallA els.length rR rV (goodSet rn els.length) (restrict (mono a0 els rn i.1.1 i.1.2))

/-- The naming of the variables of `φ_b`. -/
def bigName : (Σ i : BIdx a0, {v // Occ (mono a0 els rn i.1.1 i.1.2) v}) ⊕ BIdx a0 → ℕ
  | .inl ⟨i, w⟩ => νv i.1 w.1
  | .inr i => νa i.1

/-- The concrete CQ `φ_b`. -/
def bigSet : Set Atom :=
  AAtom.conc (bigName a0 els rn νv νa) ''
    bigA els.length rR rV (fun i : BIdx a0 => restrict (mono a0 els rn i.1.1 i.1.2))

theorem glue (hels : ∀ a, a ∈ els) (hrn : Function.Injective rn) (hRV : rR ≠ rV)
    (hR : ∀ s, rn s ≠ rR) (hV : ∀ s, rn s ≠ rV)
    (hνv : ∀ p q v w, νv p v = νv q w → p = q ∧ v = w) (hνa : Function.Injective νa)
    (hdisj : ∀ p v q, νv p v ≠ νa q) :
    (∀ D : Str, D.NonTrivial → ∑ i : SIdx a0, Spec.setEval D (smallSet a0 els rn rR rV νv i) ≤
      Spec.setEval D (bigSet a0 els rn rR rV νv νa)) ↔ ¬ FinSatOn A := by
  have hn : 1 ≤ els.length := List.length_pos_of_mem (hels a0)
  have hpat : ∀ {W : Type} (u w : ATerm W), w ∈ patA els.length u w := by
    intro W u w
    obtain ⟨k, hk⟩ : ∃ k, els.length = k + 1 := ⟨els.length - 1, by omega⟩
    simp [patA, hk, List.replicate_succ]
  have hS : ∀ (D : Str) (i : SIdx a0), Spec.setEval D (smallSet a0 els rn rR rV νv i) =
      cnt D (smallA els.length rR rV (goodSet rn els.length)
        (restrict (mono a0 els rn i.1.1 i.1.2))) := by
    intro D i
    refine setEval_conc D _ (fun w w' h => Subtype.ext (hνv _ _ _ _ h).2) _ fun w => ?_
    exact ⟨⟨rV, patA els.length .mars (.var w)⟩, Or.inl (Or.inr ⟨w, rfl⟩), hpat _ _⟩
  have hB : ∀ D : Str, Spec.setEval D (bigSet a0 els rn rR rV νv νa) =
      cnt D (bigA els.length rR rV (fun i : BIdx a0 => restrict (mono a0 els rn i.1.1 i.1.2))) := by
    intro D
    refine setEval_conc D _ ?_ _ ?_
    · rintro (⟨i, w⟩ | i) (⟨i', w'⟩ | i') h
      · obtain ⟨h1, h2⟩ := hνv _ _ _ _ h
        obtain rfl : i = i' := Subtype.ext h1
        obtain rfl : w = w' := Subtype.ext h2
        rfl
      · exact absurd h (hdisj _ _ _)
      · exact absurd h.symm (hdisj _ _ _)
      · exact congrArg Sum.inr (Subtype.ext (hνa h))
    · rintro (⟨i, w⟩ | i)
      · exact ⟨⟨rV, patA els.length (.var (.inr i)) (.var (.inl ⟨i, w⟩))⟩,
          Or.inl (Or.inr ⟨i, w, rfl⟩), hpat _ _⟩
      · exact ⟨⟨rR, patA els.length .venus (.var (.inr i))⟩,
          Or.inl (Or.inl (Or.inr ⟨i, Or.inl rfl⟩)), hpat _ _⟩
  have hmono : ∀ (p : MT × (Fin 5 → A)), ∀ α ∈ mono a0 els rn p.1 p.2, MonoAtom rR rV α := by
    rintro p _ ⟨ak, b, -, rfl⟩
    exact mkAtom_mono a0 els rn (hels a0) rR rV hR hV _ _ _ _
  have hyp : GadgetHyp els.length rR rV (goodSet rn els.length)
      (fun i : SIdx a0 => restrict (mono a0 els rn i.1.1 i.1.2))
      (fun i : BIdx a0 => restrict (mono a0 els rn i.1.1 i.1.2)) := by
    refine ⟨hn, hRV, ?_, fun i => monoAtom_restrict rR rV (hmono i.1), fun i β hβ => ⟨
      monoAtom_restrict rR rV (hmono i.1) β hβ, ?_⟩, fun i w => occ_restrict _ w,
      fun i w => occ_restrict _ w⟩
    · rintro p ⟨s, -, rfl⟩
      exact ⟨hR s, hV s⟩
    · obtain ⟨ak, b, hb, he⟩ := hβ
      refine ⟨asym i.1.1 ak i.1.2, symex_asym a0 _ _ _ _ i.2.2 hb, ?_⟩
      have h1 : β.rel = (β.map Subtype.val).rel := rfl
      have h2 : β.args.length = (β.map Subtype.val).args.length := by simp [AAtom.map]
      rw [h1, h2, he, arity_asym a0 els rn _ _ _ _ hb]
      rfl
  have hGpos : ∀ p ∈ goodSet rn (A := A) els.length, 0 < p.2 := by
    rintro p ⟨s, -, rfl⟩
    simp only [Sym.arity]; omega
  simp only [hS, hB]
  rw [gadget hyp hGpos]
  simp only [cnt_restrict]
  rw [compile a0 els rn hels hrn]
  push_neg
  rfl

end Glue

end Proof
