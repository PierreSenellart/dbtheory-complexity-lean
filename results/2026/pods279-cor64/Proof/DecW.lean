import Proof.Dec

/-!
# Relations decided up to a hypothesis on the structure

`DecW W β P`: on the finite nonempty structures satisfying `W`, the relation `P` agrees with
a relation decided by a walk.
-/

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity

variable {L : Language.{0, 0}}

/-- A predicate on structures. -/
abbrev SPred (L : Language.{0, 0}) : Type 1 := ∀ (A : Type) [L.Structure A], Prop

/-- `P` agrees with a decided relation on the finite nonempty structures satisfying `W`. -/
def DecW (W : SPred L) (β : Type) (P : SRel L β) : Prop :=
  ∃ Q : SRel L β, DecR β Q ∧ ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A], W A → ∀ v : β → A, (P A v ↔ Q A v)

namespace DecW

variable {W W' : SPred L} {β γ : Type}

theorem ofDecR {P : SRel L β} (h : DecR β P) : DecW W β P :=
  ⟨P, h, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem mono {P : SRel L β} (h : DecW W β P) (hW : ∀ (A : Type) [L.Structure A], W' A → W A) :
    DecW W' β P := by
  obtain ⟨Q, hQ, hPQ⟩ := h
  exact ⟨Q, hQ, fun A _ _ _ _ hA v => hPQ A (hW A hA) v⟩

theorem congr {P P' : SRel L β} (h : DecW W β P)
    (hPP' : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A], W A →
      ∀ v : β → A, (P A v ↔ P' A v)) : DecW W β P' := by
  obtain ⟨Q, hQ, hPQ⟩ := h
  exact ⟨Q, hQ, fun A _ _ _ _ hA v => (hPP' A hA v).symm.trans (hPQ A hA v)⟩

theorem relabel {P : SRel L β} (h : DecW W β P) (f : β → γ) :
    DecW W γ (fun A i o v => @P A i o (v ∘ f)) := by
  obtain ⟨Q, hQ, hPQ⟩ := h
  exact ⟨_, hQ.relabel f, fun A _ _ _ _ hA v => hPQ A hA (v ∘ f)⟩

variable [L.IsRelational]

theorem not' [Finite β] {P : SRel L β} (h : DecW W β P) :
    DecW W β (fun A i o v => ¬ @P A i o v) := by
  obtain ⟨Q, hQ, hPQ⟩ := h
  exact ⟨_, hQ.not', fun A _ _ _ _ hA v => not_congr (hPQ A hA v)⟩

theorem and' [Finite β] {P Q : SRel L β} (hP : DecW W β P) (hQ : DecW W β Q) :
    DecW W β (fun A i o v => @P A i o v ∧ @Q A i o v) := by
  obtain ⟨P', hP', hPP⟩ := hP
  obtain ⟨Q', hQ', hQQ⟩ := hQ
  exact ⟨_, hP'.and' hQ', fun A _ _ _ _ hA v => and_congr (hPP A hA v) (hQQ A hA v)⟩

theorem or' [Finite β] {P Q : SRel L β} (hP : DecW W β P) (hQ : DecW W β Q) :
    DecW W β (fun A i o v => @P A i o v ∨ @Q A i o v) := by
  obtain ⟨P', hP', hPP⟩ := hP
  obtain ⟨Q', hQ', hQQ⟩ := hQ
  exact ⟨_, hP'.or' hQ', fun A _ _ _ _ hA v => or_congr (hPP A hA v) (hQQ A hA v)⟩

theorem imp' [Finite β] {P Q : SRel L β} (hP : DecW W β P) (hQ : DecW W β Q) :
    DecW W β (fun A i o v => @P A i o v → @Q A i o v) :=
  (hP.not'.or' hQ).congr fun _ _ _ _ _ _ _ => imp_iff_not_or.symm

theorem iff' [Finite β] {P Q : SRel L β} (hP : DecW W β P) (hQ : DecW W β Q) :
    DecW W β (fun A i o v => @P A i o v ↔ @Q A i o v) :=
  ((hP.imp' hQ).and' (hQ.imp' hP)).congr fun _ _ _ _ _ _ _ => iff_iff_implies_and_implies.symm

theorem ex {κ : Type} [Finite β] [Finite κ] {P : SRel L (β ⊕ κ)} (h : DecW W (β ⊕ κ) P) :
    DecW W β (fun A i o v => ∃ u : κ → A, @P A i o (Sum.elim v u)) := by
  obtain ⟨Q, hQ, hPQ⟩ := h
  exact ⟨_, hQ.ex, fun A _ _ _ _ hA v => exists_congr fun u => hPQ A hA _⟩

theorem all {κ : Type} [Finite β] [Finite κ] {P : SRel L (β ⊕ κ)} (h : DecW W (β ⊕ κ) P) :
    DecW W β (fun A i o v => ∀ u : κ → A, @P A i o (Sum.elim v u)) := by
  obtain ⟨Q, hQ, hPQ⟩ := h
  exact ⟨_, hQ.all, fun A _ _ _ _ hA v => forall_congr' fun u => hPQ A hA _⟩

theorem reach {κ : Type} [Finite κ] [Finite β] {P : SRel L ((κ ⊕ κ) ⊕ β)}
    (h : DecW W _ P) :
    DecW W ((κ ⊕ κ) ⊕ β) (fun A i o v =>
      Relation.ReflTransGen (fun x y : κ → A => @P A i o (Sum.elim (Sum.elim x y) (v ∘ Sum.inr)))
        (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) := by
  obtain ⟨Q, hQ, hPQ⟩ := h
  refine ⟨_, hQ.reach, fun A _ _ _ _ hA v => ?_⟩
  have : (fun x y : κ → A => P A (Sum.elim (Sum.elim x y) (v ∘ Sum.inr))) =
      (fun x y : κ → A => Q A (Sum.elim (Sum.elim x y) (v ∘ Sum.inr))) :=
    funext fun x => funext fun y => propext (hPQ A hA _)
  change Relation.ReflTransGen (fun x y : κ → A => P A (Sum.elim (Sum.elim x y) (v ∘ Sum.inr))) _ _ ↔ _
  rw [this]

theorem rel {n : ℕ} (R : L.Relations n) (ts : Fin n → β) :
    DecW W β (fun A i _ v => @RelMap L A i _ R (v ∘ ts)) :=
  ofDecR (DecR.rel R ts)

theorem eq (a b : β) : DecW (L := L) W β (fun _ _ _ v => v a = v b) :=
  ofDecR (DecR.eq a b)

theorem const (c : Prop) : DecW (L := L) W β (fun _ _ _ _ => c) :=
  ofDecR (DecR.const c)

/-- A structure property decided on `W`, used as a guard. -/
theorem guard [Finite β] {C : SPred L} {P : SRel L β}
    (hC : DecW W β (fun A i _ _ => @C A i))
    (hP : DecW (fun A i => @W A i ∧ @C A i) β P) :
    DecW W β (fun A i o v => @C A i ∧ @P A i o v) := by
  obtain ⟨QC, hQC, hC'⟩ := hC
  obtain ⟨QP, hQP, hP'⟩ := hP
  refine ⟨_, hQC.and' hQP, fun A _ _ _ _ hA v => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hC' A hA v).mp h1, (hP' A ⟨hA, h1⟩ v).mp h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := (hC' A hA v).mpr h1
    exact ⟨h1', (hP' A ⟨hA, h1'⟩ v).mpr h2⟩

/-- A finite conjunction. -/
theorem listAll [Finite β] {ι : Type} (l : List ι) {P : ι → SRel L β}
    (h : ∀ i ∈ l, DecW W β (P i)) :
    DecW W β (fun A s o v => ∀ i ∈ l, @P i A s o v) := by
  induction l with
  | nil => exact (const True).congr fun _ _ _ _ _ _ _ => by simp
  | cons a l ih =>
    refine ((h a (List.mem_cons_self)).and' (ih fun i hi => h i (List.mem_cons_of_mem _ hi))).congr ?_
    intro A _ _ _ _ _ v
    simp

/-- A finite disjunction. -/
theorem listAny [Finite β] {ι : Type} (l : List ι) {P : ι → SRel L β}
    (h : ∀ i ∈ l, DecW W β (P i)) :
    DecW W β (fun A s o v => ∃ i ∈ l, @P i A s o v) := by
  induction l with
  | nil => exact (const False).congr fun _ _ _ _ _ _ _ => by simp
  | cons a l ih =>
    refine ((h a (List.mem_cons_self)).or' (ih fun i hi => h i (List.mem_cons_of_mem _ hi))).congr ?_
    intro A _ _ _ _ _ v
    simp

theorem fintypeAll [Finite β] {ι : Type} [Fintype ι] {P : ι → SRel L β}
    (h : ∀ i, DecW W β (P i)) :
    DecW W β (fun A s o v => ∀ i, @P i A s o v) :=
  (listAll (Finset.univ : Finset ι).toList (fun i _ => h i)).congr fun _ _ _ _ _ _ _ => by simp

theorem fintypeAny [Finite β] {ι : Type} [Fintype ι] {P : ι → SRel L β}
    (h : ∀ i, DecW W β (P i)) :
    DecW W β (fun A s o v => ∃ i, @P i A s o v) :=
  (listAny (Finset.univ : Finset ι).toList (fun i _ => h i)).congr fun _ _ _ _ _ _ _ => by simp

/-- Equalities of finitely many pairs of parameters. -/
theorem eqs [Finite β] {ι : Type} [Fintype ι] (f g : ι → β) :
    DecW (L := L) W β (fun _ _ _ v => ∀ i, v (f i) = v (g i)) :=
  fintypeAll fun i => eq (f i) (g i)

end DecW

end PGQ
