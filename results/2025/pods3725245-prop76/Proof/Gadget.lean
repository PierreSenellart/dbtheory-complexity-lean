import Proof.Interp

set_option linter.constructorNameAsVariable false

/-!
# The facts of the encoding and its matches

Each fact of the output structure is `toFact g` for a unique valid *gadget fact*
`g = (k, u, v)`: `k` is its kind, `(u, v)` the arc of its gadget (or `(u, u)` for the endpoint
fact of `u`). Two facts form an `ab|bc|ca`-walk exactly when they are consecutive, exactly
when their gadget facts are related by `Next` (the graph of matches of the paper, a
7-subdivision of the input graph).
-/

open FirstOrder FirstOrder.Language Structure DescriptiveComplexity

open Problem (Letter)

namespace Res

variable {A : Type} [Language.markedGraph.Structure A]

/-- Gadget facts. -/
abbrev GF (A : Type) : Type := Kind × A × A

/-- The tuple of the tail of a gadget fact. -/
def tlTup : Kind → A → A → (Fin 2 → A)
  | .fa, u, _ => ![u, u]
  | .p1, u, _ => ![u, u]
  | .p6, _, v => ![v, v]
  | _, u, v => ![u, v]

/-- The tuple of the head of a gadget fact. -/
def hdTup : Kind → A → A → (Fin 2 → A)
  | .fa, u, _ => ![u, u]
  | _, u, v => ![u, v]

/-- An element of the output structure. -/
def pt (t : Tg) (w : Fin 2 → A) : M A := (t, w)

omit [Language.markedGraph.Structure A] in
@[simp] theorem pt_fst (t : Tg) (w : Fin 2 → A) : (pt t w).1 = t := rfl

omit [Language.markedGraph.Structure A] in
@[simp] theorem pt_snd (t : Tg) (w : Fin 2 → A) : (pt t w).2 = w := rfl

omit [Language.markedGraph.Structure A] in
@[simp] theorem pt_inj {t t' : Tg} {w w' : Fin 2 → A} :
    pt t w = pt t' w' ↔ t = t' ∧ w = w' :=
  Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

omit [Language.markedGraph.Structure A] in
theorem pt_eta (x : M A) : pt x.1 x.2 = x := rfl

/-- The fact of the output structure represented by a gadget fact. -/
def toFact (g : GF A) : M A × Letter × M A :=
  (pt g.1.tl (tlTup g.1 g.2.1 g.2.2), g.1.lab, pt g.1.hd (hdTup g.1 g.2.1 g.2.2))

/-- Valid gadget facts: endpoint facts on the diagonal, the others on arcs. -/
def Valid : GF A → Prop
  | (.fa, u, v) => u = v
  | (_, u, v) => Arc u v

omit [Language.markedGraph.Structure A] in
theorem pair_eq {a b c d : A} : (![a, b] : Fin 2 → A) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Language.markedGraph.Structure A] in
theorem tup_eta (w : Fin 2 → A) : w = ![w 0, w 1] := by
  funext i
  fin_cases i <;> rfl

theorem mem_facts' (t₁ : Tg) (w₁ : Fin 2 → A) (ℓ : Letter) (t₂ : Tg) (w₂ : Fin 2 → A) :
    (pt t₁ w₁, ℓ, pt t₂ w₂) ∈ Spec.facts (M A) ↔
      ∃ g : GF A, Valid g ∧ toFact g = (pt t₁ w₁, ℓ, pt t₂ w₂) := by
  change RelMap (Spec.edgeRel ℓ) ![pt t₁ w₁, pt t₂ w₂] ↔ _
  rw [relMap_edge]
  simp only [pt_fst, pt_snd]
  constructor
  · rintro ⟨k, rfl, rfl, rfl, hk⟩
    rw [tup_eta w₁, tup_eta w₂] at hk ⊢
    generalize w₁ 0 = a at hk ⊢
    generalize w₁ 1 = b at hk ⊢
    generalize w₂ 0 = c at hk ⊢
    generalize w₂ 1 = d at hk ⊢
    cases k <;> simp only [kindP, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
    · exact ⟨(.fa, a, a), rfl, by simp_all [toFact, tlTup, hdTup, Kind.tl, Kind.hd, Kind.lab]⟩
    · exact ⟨(.p1, c, d), hk.2.1,
        by obtain ⟨h1, -, h3⟩ := hk; subst h1; subst h3; simp [toFact, tlTup, hdTup, Kind.tl, Kind.hd, Kind.lab]⟩
    · exact ⟨(.p2, a, b), hk.1, by simp_all [toFact, tlTup, hdTup, Kind.tl, Kind.hd, Kind.lab]⟩
    · exact ⟨(.p3, a, b), hk.1, by simp_all [toFact, tlTup, hdTup, Kind.tl, Kind.hd, Kind.lab]⟩
    · exact ⟨(.p4, a, b), hk.1, by simp_all [toFact, tlTup, hdTup, Kind.tl, Kind.hd, Kind.lab]⟩
    · exact ⟨(.p5, a, b), hk.1, by simp_all [toFact, tlTup, hdTup, Kind.tl, Kind.hd, Kind.lab]⟩
    · exact ⟨(.p6, c, d), hk.2.1,
        by obtain ⟨h1, -, h3⟩ := hk; subst h1; subst h3; simp [toFact, tlTup, hdTup, Kind.tl, Kind.hd, Kind.lab]⟩
  · rintro ⟨⟨k, u, v⟩, hv, h⟩
    simp only [toFact, Prod.mk.injEq, pt_inj] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    refine ⟨k, rfl, rfl, rfl, ?_⟩
    cases k <;> simp_all [kindP, tlTup, hdTup, Valid]

theorem mem_facts (f : M A × Letter × M A) :
    f ∈ Spec.facts (M A) ↔ ∃ g : GF A, Valid g ∧ toFact g = f :=
  mem_facts' f.1.1 f.1.2 f.2.1 f.2.2.1 f.2.2.2

theorem toFact_mem_facts {g : GF A} (hg : Valid g) : toFact g ∈ Spec.facts (M A) :=
  (mem_facts _).mpr ⟨g, hg, rfl⟩

theorem toFact_injOn {g g' : GF A} (hg : Valid g) (hg' : Valid g')
    (h : toFact g = toFact g') : g = g' := by
  obtain ⟨k, u, v⟩ := g
  obtain ⟨k', u', v'⟩ := g'
  cases k <;> cases k' <;> simp_all [toFact, pt_inj, Kind.tl, Kind.hd, Kind.lab, tlTup, hdTup,
    Valid]

/-- The pairs of gadget facts forming a match. -/
def Next : GF A → GF A → Prop
  | (.fa, u, _), (.p1, u', _) => u' = u
  | (.fa, u, _), (.p6, _, v') => v' = u
  | (.p1, u, v), (.p2, u', v') => u' = u ∧ v' = v
  | (.p2, u, v), (.p3, u', v') => u' = u ∧ v' = v
  | (.p3, u, v), (.p4, u', v') => u' = u ∧ v' = v
  | (.p4, u, v), (.p5, u', v') => u' = u ∧ v' = v
  | (.p6, u, v), (.p5, u', v') => u' = u ∧ v' = v
  | _, _ => False

theorem next_of_consec {g g' : GF A} (hg : Valid g) (hg' : Valid g')
    (h : (toFact g).2.2 = (toFact g').1) : Next g g' := by
  obtain ⟨k, u, v⟩ := g
  obtain ⟨k', u', v'⟩ := g'
  cases k <;> cases k' <;> simp_all [toFact, pt_inj, Kind.tl, Kind.hd, tlTup, hdTup, Valid,
    Next]

omit [Language.markedGraph.Structure A] in
theorem consec_of_next {g g' : GF A} (h : Next g g') :
    (toFact g).2.2 = (toFact g').1 ∧ [(toFact g).2.1, (toFact g').2.1] ∈ Problem.L := by
  obtain ⟨k, u, v⟩ := g
  obtain ⟨k', u', v'⟩ := g'
  cases k <;> cases k' <;> simp_all [Kind.tl, Kind.hd, Kind.lab, tlTup, hdTup, Next, toFact,
    Problem.L]

/-- A set of facts leaves no match iff it hits every pair of related valid gadget facts. -/
theorem noWalk_iff (X : Set (M A × Letter × M A)) :
    ¬ Spec.HasLWalk (Spec.facts (M A) \ X) ↔
      ∀ g g' : GF A, Valid g → Valid g' → Next g g' → toFact g ∈ X ∨ toFact g' ∈ X := by
  rw [Spec.hasLWalk_iff]
  constructor
  · intro h g g' hg hg' hn
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := consec_of_next hn
    exact h ⟨toFact g, ⟨toFact_mem_facts hg, hc.1⟩, toFact g', ⟨toFact_mem_facts hg', hc.2⟩,
      h1, h2⟩
  · rintro h ⟨f, ⟨hf, hfX⟩, f', ⟨hf', hf'X⟩, hff', -⟩
    obtain ⟨g, hg, rfl⟩ := (mem_facts f).mp hf
    obtain ⟨g', hg', rfl⟩ := (mem_facts f').mp hf'
    rcases h g g' hg hg' (next_of_consec hg hg' hff') with h | h
    · exact hfX h
    · exact hf'X h

end Res
