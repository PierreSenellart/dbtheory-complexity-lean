import Problem

/-!
# Basic facts on substitutions, freezes and homomorphisms
-/

open Problem

namespace Problem

/-! ### Substitutions -/

@[simp] theorem Term.subst_var' (σ : ℕ → Term) (v : ℕ) : (Term.var v).subst σ = σ v := rfl
@[simp] theorem Term.subst_const' (σ : ℕ → Term) (c : ℕ) :
    (Term.const c).subst σ = Term.const c := rfl
@[simp] theorem Term.ground_var' (σ : ℕ → GroundTerm) (v : ℕ) : (Term.var v).ground σ = σ v := rfl
@[simp] theorem Term.ground_const' (σ : ℕ → GroundTerm) (c : ℕ) :
    (Term.const c).ground σ = GroundTerm.const c := rfl

@[simp] theorem Atom.subst_pred (σ : ℕ → Term) (a : Atom) : (a.subst σ).pred = a.pred := rfl
@[simp] theorem Atom.subst_args (σ : ℕ → Term) (a : Atom) :
    (a.subst σ).args = a.args.map (Term.subst σ) := rfl
@[simp] theorem Atom.ground_pred (σ : ℕ → GroundTerm) (a : Atom) : (a.ground σ).pred = a.pred := rfl
@[simp] theorem Atom.ground_args (σ : ℕ → GroundTerm) (a : Atom) :
    (a.ground σ).args = a.args.map (Term.ground σ) := rfl

theorem Term.subst_subst (σ ρ : ℕ → Term) (t : Term) :
    (t.subst σ).subst ρ = t.subst (fun v => (σ v).subst ρ) := by
  cases t <;> rfl

theorem Atom.subst_subst (σ ρ : ℕ → Term) (a : Atom) :
    (a.subst σ).subst ρ = a.subst (fun v => (σ v).subst ρ) := by
  simp [Atom.subst, Function.comp_def, Term.subst_subst]

theorem Term.subst_id (t : Term) : t.subst Term.var = t := by cases t <;> rfl

theorem Term.subst_var_eq_id : Term.subst Term.var = id := funext Term.subst_id

theorem Atom.subst_id (a : Atom) : a.subst Term.var = a := by
  simp [Atom.subst, Term.subst_var_eq_id]

theorem Term.ground_subst (σ : ℕ → Term) (τ : ℕ → GroundTerm) (t : Term) :
    (t.subst σ).ground τ = t.ground (fun v => (σ v).ground τ) := by
  cases t <;> rfl

theorem Atom.ground_subst (σ : ℕ → Term) (τ : ℕ → GroundTerm) (a : Atom) :
    (a.subst σ).ground τ = a.ground (fun v => (σ v).ground τ) := by
  simp [Atom.subst, Atom.ground, Function.comp_def, Term.ground_subst]

theorem Atom.ext' {a b : Atom} (h1 : a.pred = b.pred) (h2 : a.args = b.args) : a = b := by
  cases a; cases b; simp_all

/-- Substitutions agreeing on the variables of a term agree on the term. -/
theorem Term.subst_congr {σ ρ : ℕ → Term} {t : Term} (h : ∀ v, t = Term.var v → σ v = ρ v) :
    t.subst σ = t.subst ρ := by
  cases t with
  | var v => exact h v rfl
  | const c => rfl

theorem Atom.subst_congr {σ ρ : ℕ → Term} {a : Atom} (h : ∀ v, Term.var v ∈ a.args → σ v = ρ v) :
    a.subst σ = a.subst ρ := by
  apply Atom.ext'
  · rfl
  simp only [Atom.subst_args]
  apply List.map_congr_left
  intro t ht
  exact Term.subst_congr fun v hv => h v (hv ▸ ht)

theorem Term.ground_congr {σ ρ : ℕ → GroundTerm} {t : Term}
    (h : ∀ v, t = Term.var v → σ v = ρ v) : t.ground σ = t.ground ρ := by
  cases t with
  | var v => exact h v rfl
  | const c => rfl

theorem Atom.ground_congr {σ ρ : ℕ → GroundTerm} {a : Atom}
    (h : ∀ v, Term.var v ∈ a.args → σ v = ρ v) : a.ground σ = a.ground ρ := by
  apply congrArg (GroundAtom.mk a.pred)
  apply List.map_congr_left
  intro t ht
  exact Term.ground_congr fun v hv => h v (hv ▸ ht)

/-! ### Freezing and unfreezing -/

/-- Unfreeze a ground term: labelled nulls become variables. -/
def unG : GroundTerm → Term
  | .const c => .const c
  | .null i => .var i

/-- Freeze a term: variables become labelled nulls. -/
def toG : Term → GroundTerm
  | .var v => .null v
  | .const c => .const c

@[simp] theorem unG_toG (t : Term) : unG (toG t) = t := by cases t <;> rfl
@[simp] theorem toG_unG (g : GroundTerm) : toG (unG g) = g := by cases g <;> rfl

theorem unG_ground (τ : ℕ → GroundTerm) (t : Term) : unG (t.ground τ) = t.subst (fun v => unG (τ v)) := by
  cases t <;> rfl

theorem toG_subst (σ : ℕ → Term) (t : Term) : toG (t.subst σ) = t.ground (fun v => toG (σ v)) := by
  cases t <;> rfl

/-- Unfreeze a ground atom. -/
def GroundAtom.unG (g : GroundAtom) : Atom := ⟨g.pred, g.args.map Problem.unG⟩

/-- Freeze an atom. -/
def Atom.frz (a : Atom) : GroundAtom := ⟨a.pred, a.args.map toG⟩

@[simp] theorem GroundAtom.unG_frz (a : Atom) : a.frz.unG = a := by
  simp [GroundAtom.unG, Atom.frz, Function.comp_def]

@[simp] theorem Atom.frz_unG (g : GroundAtom) : g.unG.frz = g := by
  simp [GroundAtom.unG, Atom.frz, Function.comp_def]

theorem Atom.frz_injective : Function.Injective Atom.frz := by
  intro a b h
  rw [← GroundAtom.unG_frz a, h, GroundAtom.unG_frz]

theorem GroundAtom.unG_injective : Function.Injective GroundAtom.unG := by
  intro a b h
  rw [← Atom.frz_unG a, h, Atom.frz_unG]

theorem Atom.unG_ground (τ : ℕ → GroundTerm) (a : Atom) :
    (a.ground τ).unG = a.subst (fun v => unG (τ v)) := by
  simp only [GroundAtom.unG, Atom.ground, Atom.subst, List.map_map, Atom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t _
  exact Problem.unG_ground τ t

theorem Atom.frz_subst (σ : ℕ → Term) (a : Atom) :
    (a.subst σ).frz = a.ground (fun v => toG (σ v)) := by
  simp [Atom.frz, Atom.ground, Atom.subst, Function.comp_def, toG_subst]

theorem Atom.frz_eq_ground (a : Atom) : a.frz = a.ground GroundTerm.null := by
  have := Atom.frz_subst Term.var a
  rwa [Atom.subst_id] at this

/-! ### Homomorphisms and contradictions -/

theorem contained_of_hom {q₂ q₁ : Query} (h : Hom q₂ q₁) : Contained q₁ q₂ := by
  obtain ⟨σ, hp, hn⟩ := h
  rintro D ⟨τ, hτp, hτn⟩
  refine ⟨fun v => (σ v).ground τ, fun a ha => ?_, fun b hb => ?_⟩
  · rw [← Atom.ground_subst]; exact hτp _ (hp a ha)
  · rw [← Atom.ground_subst]; exact hτn _ (hn b hb)

theorem not_trueIn_of_mem_both {q₁ : Query} {a : Atom} (hp : a ∈ q₁.pos) (hn : a ∈ q₁.neg)
    (D : Database) : ¬ q₁.TrueIn D := by
  rintro ⟨τ, h1, h2⟩
  exact h2 a hn (h1 a hp)

theorem contra_iff (q₁ : Query) :
    (∃ p n : ℕ, Hom (contradictionQuery p n) q₁) ↔ ∃ a ∈ q₁.pos, a ∈ q₁.neg := by
  constructor
  · rintro ⟨p, n, σ, hp, hn⟩
    refine ⟨_, hp _ (Finset.mem_singleton_self _), hn _ (Finset.mem_singleton_self _)⟩
  · rintro ⟨a, hp, hn⟩
    refine ⟨a.pred, a.args.length, fun i => a.args.getD i (Term.const 0), ?_, ?_⟩
    all_goals
      intro b hb
      simp only [contradictionQuery, Finset.mem_singleton] at hb
      subst hb
      have : Atom.subst (fun i => a.args.getD i (Term.const 0))
          ⟨a.pred, (List.range a.args.length).map Term.var⟩ = a := by
        apply Atom.ext'
        · rfl
        simp only [Atom.subst_args, List.map_map]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rw [this]
      assumption

theorem contained_of_contra {q₁ : Query} (q₂ : Query) (h : ∃ a ∈ q₁.pos, a ∈ q₁.neg) :
    Contained q₁ q₂ := by
  obtain ⟨a, hp, hn⟩ := h
  intro D hD
  exact absurd hD (not_trueIn_of_mem_both hp hn D)

/-- Definition 4 restated: the right-to-left implication always holds. -/
theorem inCQ1HT_iff (q : Query) :
    q.InCQ1HT ↔ q.InCQ1 ∧ ∀ q₁ : Query, q₁.InCQ1 → Contained q₁ q →
      (Hom q q₁ ∨ ∃ a ∈ q₁.pos, a ∈ q₁.neg) := by
  unfold Query.InCQ1HT
  refine and_congr_right fun _ => forall_congr' fun q₁ => imp_congr_right fun _ => ?_
  rw [contra_iff]
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, fun h' => ?_⟩
    rcases h' with h' | h'
    · exact contained_of_hom h'
    · exact contained_of_contra q h'

/-! ### Queries without negated atoms -/

theorem trueIn_frz_of_no_contra {q₁ : Query} (h : ¬ ∃ a ∈ q₁.pos, a ∈ q₁.neg) :
    q₁.TrueIn (q₁.pos.image Atom.frz) := by
  refine ⟨GroundTerm.null, fun a ha => ?_, fun b hb hmem => ?_⟩
  · rw [← Atom.frz_eq_ground]; exact Finset.mem_image_of_mem _ ha
  · rw [← Atom.frz_eq_ground, Finset.mem_image] at hmem
    obtain ⟨a, ha, he⟩ := hmem
    exact h ⟨b, Atom.frz_injective he ▸ ha, hb⟩

theorem inCQ1HT_of_neg_empty {q : Query} (hq : q.InCQ1) (hn : q.neg = ∅) : q.InCQ1HT := by
  rw [inCQ1HT_iff]
  refine ⟨hq, fun q₁ _ hc => ?_⟩
  by_cases hcon : ∃ a ∈ q₁.pos, a ∈ q₁.neg
  · exact Or.inr hcon
  left
  obtain ⟨τ, hp, -⟩ := hc _ (trueIn_frz_of_no_contra hcon)
  refine ⟨fun v => unG (τ v), fun a ha => ?_, fun b hb => by simp [hn] at hb⟩
  have := hp a ha
  rw [Finset.mem_image] at this
  obtain ⟨c, hc, he⟩ := this
  rw [← Atom.unG_ground, ← he, GroundAtom.unG_frz]
  exact hc

end Problem
