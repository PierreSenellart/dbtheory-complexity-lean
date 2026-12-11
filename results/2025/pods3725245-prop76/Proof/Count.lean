import Proof.Gadget

set_option linter.constructorNameAsVariable false

/-!
# Budget, well-formedness, and correctness of the gadget encoding

The resilience of the encoding is at most `k + 3m` (`k` marked vertices, `m` arcs) iff the
input graph has a vertex cover of size at most `k` (Proposition 4.2 of the paper, for the
7-subdivision that is the graph of matches of the encoding).
-/

open FirstOrder FirstOrder.Language Structure DescriptiveComplexity

open Problem (Letter)

namespace Res

variable {A : Type} [Language.markedGraph.Structure A]

/-- The arcs of the input graph. -/
abbrev E (A : Type) [Language.markedGraph.Structure A] : Type := {p : A × A // Arc p.1 p.2}

/-- The tags of the three budget tokens of an arc. -/
def bTag : Fin 3 → Tg := ![.b0, .b1, .b2]

/-- The budget tokens. -/
def tokPt : {u : A // MGMarked u} ⊕ (E A × Fin 3) → M A
  | .inl u => pt .km ![u.1, u.1]
  | .inr (p, j) => pt (bTag j) ![p.1.1, p.1.2]

theorem mem_budgetSet (x : M A) : x ∈ Spec.budgetSet (M A) ↔ budP x.1 x.2 :=
  relMap_budget x

theorem budgetSet_eq : Spec.budgetSet (M A) = Set.range (tokPt (A := A)) := by
  ext x
  rw [mem_budgetSet, ← pt_eta x]
  generalize x.1 = t
  generalize x.2 = w
  rw [tup_eta w]
  generalize w 0 = a
  generalize w 1 = b
  constructor
  · intro h
    cases t <;> simp only [budP, pt_fst, pt_snd, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    · obtain ⟨rfl, hm⟩ := h
      exact ⟨.inl ⟨a, hm⟩, rfl⟩
    · exact ⟨.inr (⟨(a, b), h⟩, 0), rfl⟩
    · exact ⟨.inr (⟨(a, b), h⟩, 1), rfl⟩
    · exact ⟨.inr (⟨(a, b), h⟩, 2), rfl⟩
  · rintro ⟨z, hz⟩
    rcases z with ⟨u, hu⟩ | ⟨⟨⟨u, v⟩, huv⟩, j⟩
    · simp only [tokPt, pt_inj, pair_eq] at hz
      obtain ⟨rfl, rfl, rfl⟩ := hz
      exact ⟨rfl, hu⟩
    · simp only [tokPt, pt_inj, pair_eq] at hz
      obtain ⟨rfl, rfl, rfl⟩ := hz
      fin_cases j <;> exact huv

theorem tokPt_injective : Function.Injective (tokPt (A := A)) := by
  rintro (⟨u, hu⟩ | ⟨⟨⟨u, v⟩, huv⟩, j⟩) (⟨u', hu'⟩ | ⟨⟨⟨u', v'⟩, huv'⟩, j'⟩) h <;>
    simp only [tokPt, pt_inj, pair_eq] at h
  · obtain ⟨-, rfl, -⟩ := h
    rfl
  · fin_cases j' <;> simp [bTag] at h
  · fin_cases j <;> simp [bTag] at h
  · obtain ⟨hj, rfl, rfl⟩ := h
    have : j = j' := by fin_cases j <;> fin_cases j' <;> simp_all [bTag]
    subst this
    rfl

theorem budget_encard :
    (Spec.budgetSet (M A)).encard =
      ENat.card {u : A // MGMarked u} + ENat.card (E A × Fin 3) := by
  rw [budgetSet_eq, tokPt_injective.encard_range, ENat.card_sum]

/-- The encoding is well-formed. -/
theorem wellFormed_M : Spec.wellFormed (M A) := by
  refine Spec.realize_wfSentence.mpr ?_
  rintro x hx ⟨f, hf, hxf⟩
  rw [budgetSet_eq] at hx
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨⟨k, u, v⟩, -, rfl⟩ := (mem_facts f).mp hf
  have key : ∀ t, t = k.tl ∨ t = k.hd → t = Tg.km ∨ t = Tg.b0 ∨ t = Tg.b1 ∨ t = Tg.b2 →
      False := by
    rintro t h1 h2
    cases k <;> rcases h1 with rfl | rfl <;> simp [Kind.tl, Kind.hd] at h2
  refine key (tokPt z).1 ?_ ?_
  · rcases hxf with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)
  · rcases z with _ | ⟨_, j⟩
    · simp [tokPt]
    · fin_cases j <;> simp [tokPt, bTag]

omit [Language.markedGraph.Structure A] in
theorem encard_setOf (p : A → Prop) : {x | p x}.encard = ENat.card {x // p x} := rfl

section Forward

variable (C : A → Prop)

open Classical in
/-- Choice of the three gadget facts removed from the gadget of an arc. -/
noncomputable def kindSel : Prop → Fin 3 → Kind
  | p, j => if p then ![.p2, .p4, .p6] j else ![.p1, .p3, .p5] j

/-- The contingency set built from a vertex cover. -/
noncomputable def chi : {u : A // C u} ⊕ (E A × Fin 3) → M A × Letter × M A
  | .inl u => toFact (.fa, u.1, u.1)
  | .inr (p, j) => toFact (kindSel (C p.1.1) j, p.1.1, p.1.2)

theorem forward [Finite A] (hC : ∀ x y : A, x ≠ y → MGAdj x y → C x ∨ C y)
    (hcard : {x | C x}.ncard ≤ {x : A | MGMarked x}.ncard) : Spec.ResHolds (M A) := by
  classical
  refine ⟨Set.range (chi C), ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    rcases z with ⟨u, hu⟩ | ⟨⟨⟨u, v⟩, huv⟩, j⟩
    · exact toFact_mem_facts (g := (.fa, u, u)) rfl
    · refine toFact_mem_facts ?_
      fin_cases j <;> by_cases hu : C u <;> simpa [kindSel, hu, Valid] using huv
  · rw [budget_encard, ← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    rw [Set.encard_univ, ENat.card_sum]
    refine add_le_add_left ?_ _
    rw [← encard_setOf, ← encard_setOf, ← (Set.toFinite _).cast_ncard_eq,
      ← (Set.toFinite _).cast_ncard_eq]
    exact_mod_cast hcard
  · rw [noWalk_iff]
    have hin : ∀ u (hu : C u), toFact (.fa, u, u) ∈ Set.range (chi C) :=
      fun u hu => ⟨.inl ⟨u, hu⟩, rfl⟩
    have hsel : ∀ u v (h : Arc u v) (j : Fin 3),
        toFact (kindSel (C u) j, u, v) ∈ Set.range (chi C) :=
      fun u v h j => ⟨.inr (⟨(u, v), h⟩, j), rfl⟩
    have hT : ∀ u v (h : Arc u v), C u → ∀ j : Fin 3,
        toFact (![Kind.p2, .p4, .p6] j, u, v) ∈ Set.range (chi C) := by
      intro u v h hu j
      simpa [kindSel, hu] using hsel u v h j
    have hF : ∀ u v (h : Arc u v), ¬ C u → ∀ j : Fin 3,
        toFact (![Kind.p1, .p3, .p5] j, u, v) ∈ Set.range (chi C) := by
      intro u v h hu j
      simpa [kindSel, hu] using hsel u v h j
    rintro ⟨k, u, v⟩ ⟨k', u', v'⟩ hg hg' hn
    cases k <;> cases k' <;> simp only [Next] at hn
    · -- (fa, u, v), (p1, u', v') with `u' = u`, `u = v`
      simp only [Valid] at hg hg'
      rw [hn] at hg' ⊢
      rw [← hg]
      by_cases hu : C u
      · exact Or.inl (hin u hu)
      · exact Or.inr (hF u v' hg' hu 0)
    · -- (fa, u, v), (p6, u', v') with `v' = u`, `u = v`
      simp only [Valid] at hg hg'
      rw [hn] at hg' ⊢
      rw [← hg]
      by_cases hu : C u'
      · exact Or.inr (hT u' u hg' hu 2)
      · rcases hC u' u hg'.1 hg'.2 with h | h
        · exact absurd h hu
        · exact Or.inl (hin u h)
    all_goals
      obtain ⟨h1, h2⟩ := hn
      rw [h1, h2]
      simp only [Valid] at hg
      by_cases hu : C u
    · exact Or.inr (hT u v hg hu 0)
    · exact Or.inl (hF u v hg hu 0)
    · exact Or.inl (hT u v hg hu 0)
    · exact Or.inr (hF u v hg hu 1)
    · exact Or.inr (hT u v hg hu 1)
    · exact Or.inl (hF u v hg hu 1)
    · exact Or.inl (hT u v hg hu 1)
    · exact Or.inr (hF u v hg hu 2)
    · exact Or.inl (hT u v hg hu 2)
    · exact Or.inr (hF u v hg hu 2)

end Forward

section Backward

variable (FX : A → Prop)

open Classical in
/-- The charging map of the counting argument. -/
noncomputable def psi : GF A → A ⊕ (A × A × Fin 3)
  | (.fa, u, _) => .inl u
  | (.p1, u, v) => if ¬FX u ∧ ¬FX v then .inl u else .inr (u, v, 0)
  | (.p2, u, v) => .inr (u, v, 0)
  | (.p3, u, v) => if ¬FX u ∧ ¬FX v then .inr (u, v, 0) else .inr (u, v, 1)
  | (.p4, u, v) => .inr (u, v, 1)
  | (.p5, u, v) => if ¬FX u ∧ ¬FX v then .inr (u, v, 1) else .inr (u, v, 2)
  | (.p6, u, v) => .inr (u, v, 2)

/-- The injection of the charged objects. -/
def tau (C : A → Prop) : {u : A // C u} ⊕ (E A × Fin 3) → A ⊕ (A × A × Fin 3)
  | .inl u => .inl u.1
  | .inr (p, j) => .inr (p.1.1, p.1.2, j)

theorem tau_injective (C : A → Prop) : Function.Injective (tau (A := A) C) := by
  rintro (⟨u, hu⟩ | ⟨⟨⟨u, v⟩, huv⟩, j⟩) (⟨u', hu'⟩ | ⟨⟨⟨u', v'⟩, huv'⟩, j'⟩) h <;>
    simp_all [tau]

theorem backward [Finite A] (X : Set (M A × Letter × M A))
    (hcard : X.encard ≤ (Spec.budgetSet (M A)).encard)
    (hit : ∀ g g' : GF A, Valid g → Valid g' → Next g g' → toFact g ∈ X ∨ toFact g' ∈ X) :
    CoverOn (MGAdj (A := A)) (MGMarked (A := A)) := by
  classical
  let FX : A → Prop := fun u => toFact (.fa, u, u) ∈ X
  let C : A → Prop := fun u => FX u ∨ ∃ v, Arc u v ∧ ¬ FX v
  refine ⟨C, ?_, ?_⟩
  · intro x y hxy hadj
    by_cases hx : FX x
    · exact Or.inl (Or.inl hx)
    by_cases hy : FX y
    · exact Or.inr (Or.inl hy)
    exact Or.inl (Or.inr ⟨y, ⟨hxy, hadj⟩, hy⟩)
  · let Y : Set (GF A) := {g | Valid g ∧ toFact g ∈ X}
    have hY : Y.encard ≤ X.encard := by
      have hinj : Set.InjOn toFact Y := fun g hg g' hg' h => toFact_injOn hg.1 hg'.1 h
      rw [← hinj.encard_image]
      exact Set.encard_le_encard (by rintro _ ⟨g, hg, rfl⟩; exact hg.2)
    have hsub : Set.range (tau C) ⊆ psi FX '' Y := by
      rintro _ ⟨z, rfl⟩
      rcases z with ⟨u, hu⟩ | ⟨⟨⟨u, v⟩, huv⟩, j⟩
      · by_cases hFu : FX u
        · exact ⟨(.fa, u, u), ⟨rfl, hFu⟩, rfl⟩
        · obtain ⟨v, huv, hFv⟩ := hu.resolve_left hFu
          rcases hit (.fa, u, u) (.p1, u, v) rfl huv rfl with h | h
          · exact absurd h hFu
          · exact ⟨(.p1, u, v), ⟨huv, h⟩, by simp [psi, hFu, hFv, tau]⟩
      · by_cases hb : ¬FX u ∧ ¬FX v
        · fin_cases j
          · rcases hit (.p2, u, v) (.p3, u, v) huv huv ⟨rfl, rfl⟩ with h | h
            · exact ⟨(.p2, u, v), ⟨huv, h⟩, by simp [psi, tau]⟩
            · exact ⟨(.p3, u, v), ⟨huv, h⟩, by simp [psi, hb, tau]⟩
          · rcases hit (.p4, u, v) (.p5, u, v) huv huv ⟨rfl, rfl⟩ with h | h
            · exact ⟨(.p4, u, v), ⟨huv, h⟩, by simp [psi, tau]⟩
            · exact ⟨(.p5, u, v), ⟨huv, h⟩, by simp [psi, hb, tau]⟩
          · rcases hit (.fa, v, v) (.p6, u, v) rfl huv rfl with h | h
            · exact absurd h hb.2
            · exact ⟨(.p6, u, v), ⟨huv, h⟩, by simp [psi, tau]⟩
        · fin_cases j
          · rcases hit (.p1, u, v) (.p2, u, v) huv huv ⟨rfl, rfl⟩ with h | h
            · exact ⟨(.p1, u, v), ⟨huv, h⟩, by simp [psi, hb, tau]⟩
            · exact ⟨(.p2, u, v), ⟨huv, h⟩, by simp [psi, tau]⟩
          · rcases hit (.p3, u, v) (.p4, u, v) huv huv ⟨rfl, rfl⟩ with h | h
            · exact ⟨(.p3, u, v), ⟨huv, h⟩, by simp [psi, hb, tau]⟩
            · exact ⟨(.p4, u, v), ⟨huv, h⟩, by simp [psi, tau]⟩
          · rcases hit (.p6, u, v) (.p5, u, v) huv huv ⟨rfl, rfl⟩ with h | h
            · exact ⟨(.p6, u, v), ⟨huv, h⟩, by simp [psi, tau]⟩
            · exact ⟨(.p5, u, v), ⟨huv, h⟩, by simp [psi, hb, tau]⟩
    have hle := ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)).trans
      (hY.trans hcard)
    rw [(tau_injective C).encard_range, ENat.card_sum, budget_encard] at hle
    have hfin : ENat.card (E A × Fin 3) ≠ ⊤ := ENat.card_lt_top_of_finite.ne
    rw [ENat.add_le_add_iff_right hfin, ← encard_setOf, ← encard_setOf,
      ← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq] at hle
    exact_mod_cast hle

end Backward

/-- Correctness of the encoding. -/
theorem correct [Finite A] :
    CoverOn (MGAdj (A := A)) (MGMarked (A := A)) ↔ Spec.ResHolds (M A) := by
  constructor
  · rintro ⟨C, hC, hcard⟩
    exact forward C hC hcard
  · rintro ⟨X, -, hcard, hno⟩
    exact backward X hcard ((noWalk_iff X).mp hno)

end Res
