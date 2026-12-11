import DescriptiveComplexity.SecondOrderKrom
import DescriptiveComplexity.SecondOrderMerge
import DescriptiveComplexity.Ordered

/-!
# SO-Krom definability of properties of ordered structures, and its closure under conjunction

`WhyMin.KDef Φ`: the property `Φ` of finite nonempty linearly ordered structures is defined
by an SO-Krom program. This is the body of `DescriptiveComplexity.SigmaSOKromDefinable`,
stated for a predicate that need not come with a proof of isomorphism-invariance. It is
closed under conjunction, and first-order sentences are SO-Krom definable.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace WhyMin

variable {L : Language.{0, 0}}

/-- SO-Krom definability of a property of finite nonempty linearly ordered structures. -/
def KDef (L : Language.{0, 0}) (Φ : ∀ (A : Type) [L.Structure A] [LinearOrder A], Prop) : Prop :=
  ∃ (B : SOBlock) (k : ℕ) (prog : KromProgram (L.sum Language.order) B k),
    ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      Φ A ↔ ∃ ρ : B.Assignment A, prog.Holds ρ

theorem KDef.congr {Φ Ψ : ∀ (A : Type) [L.Structure A] [LinearOrder A], Prop}
    (h : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A], Φ A ↔ Ψ A)
    (hΦ : KDef L Φ) : KDef L Ψ := by
  obtain ⟨B, k, prog, hprog⟩ := hΦ
  exact ⟨B, k, prog, fun A _ _ _ _ => (h A).symm.trans (hprog A)⟩

theorem sigmaSOKromDefinable_of_kDef [L.IsRelational] (P : DecisionProblem L)
    (h : KDef L fun A _ _ => P A) : SigmaSOKromDefinable P := h

theorem kDef_of_sigmaSOKromDefinable [L.IsRelational] {P : DecisionProblem L}
    (h : SigmaSOKromDefinable P) : KDef L fun A _ _ => P A := h

section Conj

variable {B₁ B₂ : SOBlock} {k₁ k₂ : ℕ}

/-- Lifting a literal of the first program. -/
def liftLit₁ (l : KromLit B₁ k₁) : KromLit (SOBlock.cons B₁ B₂) (k₁ + k₂) :=
  ⟨⟨Sum.inl l.atom.idx, fun j => Fin.castAdd k₂ (l.atom.args j)⟩, l.positive⟩

/-- Lifting a literal of the second program. -/
def liftLit₂ (l : KromLit B₂ k₂) : KromLit (SOBlock.cons B₁ B₂) (k₁ + k₂) :=
  ⟨⟨Sum.inr l.atom.idx, fun j => Fin.natAdd k₁ (l.atom.args j)⟩, l.positive⟩

variable {L' : Language.{0, 0}}

/-- Lifting a clause of the first program. -/
def liftClause₁ (c : KromClause L' B₁ k₁) : KromClause L' (SOBlock.cons B₁ B₂) (k₁ + k₂) :=
  ⟨c.guard.relabel (Fin.castAdd k₂), c.lit₁.map liftLit₁, c.lit₂.map liftLit₁⟩

/-- Lifting a clause of the second program. -/
def liftClause₂ (c : KromClause L' B₂ k₂) : KromClause L' (SOBlock.cons B₁ B₂) (k₁ + k₂) :=
  ⟨c.guard.relabel (Fin.natAdd k₁), c.lit₁.map liftLit₂, c.lit₂.map liftLit₂⟩

variable {A : Type} [L'.Structure A]

/-- The components of an assignment of the merged block. -/
def proj₁ (ρ : (SOBlock.cons B₁ B₂).Assignment A) : B₁.Assignment A := fun i => ρ (Sum.inl i)

/-- The components of an assignment of the merged block. -/
def proj₂ (ρ : (SOBlock.cons B₁ B₂).Assignment A) : B₂.Assignment A := fun i => ρ (Sum.inr i)

theorem slot_lift₁ (o : Option (KromLit B₁ k₁)) (ρ : (SOBlock.cons B₁ B₂).Assignment A)
    (v : Fin (k₁ + k₂) → A) :
    KromLit.slotHolds (o.map liftLit₁) ρ v ↔ KromLit.slotHolds o (proj₁ ρ) (v ∘ Fin.castAdd k₂) := by
  cases o <;> exact Iff.rfl

theorem slot_lift₂ (o : Option (KromLit B₂ k₂)) (ρ : (SOBlock.cons B₁ B₂).Assignment A)
    (v : Fin (k₁ + k₂) → A) :
    KromLit.slotHolds (o.map liftLit₂) ρ v ↔ KromLit.slotHolds o (proj₂ ρ) (v ∘ Fin.natAdd k₁) := by
  cases o <;> exact Iff.rfl

theorem holds_lift₁ (c : KromClause L' B₁ k₁) (ρ : (SOBlock.cons B₁ B₂).Assignment A)
    (v : Fin (k₁ + k₂) → A) :
    (liftClause₁ c).Holds ρ v ↔ c.Holds (proj₁ ρ) (v ∘ Fin.castAdd k₂) := by
  unfold KromClause.Holds liftClause₁
  rw [Formula.realize_relabel, slot_lift₁, slot_lift₁]

theorem holds_lift₂ (c : KromClause L' B₂ k₂) (ρ : (SOBlock.cons B₁ B₂).Assignment A)
    (v : Fin (k₁ + k₂) → A) :
    (liftClause₂ c).Holds ρ v ↔ c.Holds (proj₂ ρ) (v ∘ Fin.natAdd k₁) := by
  unfold KromClause.Holds liftClause₂
  rw [Formula.realize_relabel, slot_lift₂, slot_lift₂]

theorem holds_conj [Nonempty A] (p₁ : KromProgram L' B₁ k₁) (p₂ : KromProgram L' B₂ k₂)
    (ρ : (SOBlock.cons B₁ B₂).Assignment A) :
    KromProgram.Holds (p₁.map liftClause₁ ++ p₂.map liftClause₂) ρ ↔
      p₁.Holds (proj₁ ρ) ∧ p₂.Holds (proj₂ ρ) := by
  constructor
  · intro h
    refine ⟨fun v c hc => ?_, fun v c hc => ?_⟩
    · have := h (Fin.append v fun _ => Classical.arbitrary A) (liftClause₁ c)
        (List.mem_append_left _ (List.mem_map_of_mem hc))
      rw [holds_lift₁] at this
      convert this using 2
      funext i
      simp
    · have := h (Fin.append (fun _ => Classical.arbitrary A) v) (liftClause₂ c)
        (List.mem_append_right _ (List.mem_map_of_mem hc))
      rw [holds_lift₂] at this
      convert this using 2
      funext i
      simp
  · rintro ⟨h₁, h₂⟩ v c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
      exact (holds_lift₁ c ρ v).mpr (h₁ _ c hc')
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
      exact (holds_lift₂ c ρ v).mpr (h₂ _ c hc')

end Conj

/-- Conjunction of SO-Krom definable properties. -/
theorem KDef.and {Φ Ψ : ∀ (A : Type) [L.Structure A] [LinearOrder A], Prop}
    (hΦ : KDef L Φ) (hΨ : KDef L Ψ) : KDef L fun A _ _ => Φ A ∧ Ψ A := by
  obtain ⟨B₁, k₁, p₁, h₁⟩ := hΦ
  obtain ⟨B₂, k₂, p₂, h₂⟩ := hΨ
  refine ⟨SOBlock.cons B₁ B₂, k₁ + k₂, p₁.map liftClause₁ ++ p₂.map liftClause₂, ?_⟩
  intro A _ _ _ _
  show Φ A ∧ Ψ A ↔ _
  rw [h₁ A, h₂ A]
  constructor
  · rintro ⟨⟨ρ₁, hρ₁⟩, ⟨ρ₂, hρ₂⟩⟩
    refine ⟨consAssign ρ₁ ρ₂, (holds_conj p₁ p₂ _).mpr ⟨?_, ?_⟩⟩
    · exact hρ₁
    · exact hρ₂
  · rintro ⟨ρ, hρ⟩
    obtain ⟨h1, h2⟩ := (holds_conj p₁ p₂ ρ).mp hρ
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- The empty block. -/
def emptyBlock : SOBlock where
  ι := Empty
  arity := Empty.elim

/-- First-order sentences over the ordered expansion are SO-Krom definable. -/
theorem kDef_sentence (φ : (L.sum Language.order).Sentence) :
    KDef L fun A _ _ => A ⊨ φ := by
  refine ⟨emptyBlock, 0, [⟨∼(φ.relabel Empty.elim), none, none⟩], ?_⟩
  intro A _ _ _ _
  have key : ∀ v : Fin 0 → A, (φ.relabel Empty.elim).Realize v ↔ A ⊨ φ := by
    intro v
    rw [Formula.realize_relabel, Sentence.Realize]
    exact iff_of_eq (congrArg _ (funext fun x => x.elim))
  constructor
  · intro h
    refine ⟨fun i => i.elim, fun v c hc => ?_⟩
    simp only [List.mem_singleton] at hc
    subst hc
    intro hg
    rw [Formula.realize_not, key] at hg
    exact absurd h hg
  · rintro ⟨ρ, hρ⟩
    have := hρ default _ (List.mem_singleton_self _)
    unfold KromClause.Holds at this
    rw [Formula.realize_not, key] at this
    by_contra hn
    exact (this hn).elim (fun h => h.elim) (fun h => h.elim)

/-- Sentences of the base vocabulary are SO-Krom definable. -/
theorem kDef_sentence' (φ : L.Sentence) : KDef L fun A _ _ => A ⊨ φ := by
  refine KDef.congr (fun A _ _ _ _ => ?_) (kDef_sentence (L := L) (LHom.sumInl.onSentence φ))
  exact LHom.realize_onSentence A _ φ

end WhyMin
