import Problem

/-!
# Lean-checked facts cited in `REPORT.md`

Check with `lake env lean report/Counterexamples.lean` from the project root.

1. `ollaEq_lhs`, `not_ollaEq_letters`: the pattern equations of the hardness construction
   of Lemma 3.15 (`h ≐ aⁱ`, `cⱼ ≐ [c]`, and equations on variables that are neither top
   nor bottom) are not OLLA. So the program the proof of Corollary 4.12 points to is not a
   DOLLA program.
2. `P₁`: a guarded OLLA program that is globally deterministic, but whose two rules have
   profiles that are not in conflict. This contradicts the "only if" direction of
   Lemma 4.10, the basis of the global-determinism test of Proposition 4.11.
3. `P₂`: a DOLLA program with a top variable `v` that occurs in no pattern equation and is
   not a bottom variable. Proposition 4.11's local test would reject it.
-/

namespace Problem

open Program

/-! ## 1. Equations of the Lemma 3.15 construction are not OLLA -/

/-- The left-hand side of an OLLA equation is a top or a bottom variable. -/
theorem ollaEq_lhs {P : Program} {ρ : Rule} {x : ℕ} {α : Pattern} (h : P.OllaEq ρ x α) :
    x ∈ P.top ρ ∨ P.InBottom ρ x := by
  rcases h with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
  · exact Or.inl hx
  · exact Or.inl hx
  · exact Or.inr hx
  · subst hx; exact Or.inl (by simp [Program.top])

/-- No OLLA equation has a nonempty right-hand side made only of letters, such as
`h ≐ aⁱ` (`i ≥ 1`) or `cⱼ ≐ [c]` in the construction of Lemma 3.15. -/
theorem not_ollaEq_letters {P : Program} {ρ : Rule} {x : ℕ} (ls : List ℕ) (hne : ls ≠ []) :
    ¬ P.OllaEq ρ x (ls.map Term.lit) := by
  have hvar : ∀ y, Term.var y ∉ ls.map Term.lit := by simp
  intro h
  rcases h with ⟨-, h⟩ | ⟨-, y, a, -, h⟩ | ⟨-, y, -, a, h⟩ | ⟨-, y, -, a, z, -, h⟩
  · rcases h with h | ⟨x', -, h⟩
    · exact hne (by simpa using h)
    · exact hvar x' (by rw [h]; simp)
  all_goals
    rcases h with h | h
    all_goals exact hvar y (by rw [h]; simp)

/-! ## 2. A counterexample to Lemma 4.10 (only if)

Letters `0 = a`, `1 = b`, `Σ = {a, b}`. Symbols: `Ans = 0` (arity 0), `R = 1` (arity 2),
`T = 2` (arity 1, no rules). Variables: `u = 0`, `x₁ = 1`, `x₂ = 2`, `y = 3`.

* `ρ : R(x₁, x₂) ← R(y, y), x₁ ≐ x₂, x₁ ≐ y a`
* `χ : R(x₁, x₂) ← R(y, y), T(x₁), x₂ ≐ y b`

Profiles: `pro_ρ = (x₁ ↦ a, x₂ ↦ ⊥, u ↦ ⊥)`, `pro_χ = (x₁ ↦ ⊥, x₂ ↦ b, u ↦ ⊥)`; they are
not in conflict. The program is guarded: the only equation `x ≐ x'` is `x₁ ≐ x₂` in `ρ`,
and `ρ` also contains `x₁ ≐ y a`. Yet the program is globally deterministic (below):
`ρ` forces `θ(x₂) = θ(x₁)` to end with `a`, while `χ` forces `θ(x₂)` to end with `b`.
-/

def ρ₁ : Rule := ⟨1, [1, 2], [.rel 1 [3, 3], .eq 1 [.var 2], .eq 1 [.var 3, .lit 0]]⟩
def χ₁ : Rule := ⟨1, [1, 2], [.rel 1 [3, 3], .rel 2 [1], .eq 2 [.var 3, .lit 1]]⟩
def P₁ : Program := ⟨0, [0, 2, 1], 0, [ρ₁, χ₁]⟩

theorem dep₁ {R S : ℕ} : P₁.Dep R S ↔ (R = 1 ∧ (S = 1 ∨ S = 2)) := by
  constructor
  · rintro ⟨ρ, hρ, rfl, args, ha⟩
    simp only [P₁, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · simp [ρ₁] at ha; exact ⟨rfl, Or.inl ha.1⟩
    · simp [χ₁] at ha
      rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨ρ₁, by simp [P₁], rfl, [3, 3], by simp [ρ₁]⟩
    · exact ⟨χ₁, by simp [P₁], rfl, [1], by simp [χ₁]⟩

theorem transGen₁ {R S : ℕ} (h : Relation.TransGen P₁.Dep R S) : R = 1 := by
  induction h with
  | single h => exact (dep₁.mp h).1
  | tail _ _ ih => exact ih

theorem mutRec₁ {S : ℕ} : P₁.MutRec 1 S ↔ S = 1 := by
  constructor
  · rintro ⟨-, h⟩; exact transGen₁ h
  · rintro rfl; exact ⟨.single (dep₁.mpr ⟨rfl, Or.inl rfl⟩), .single (dep₁.mpr ⟨rfl, Or.inl rfl⟩)⟩

theorem inBottom_ρ₁ {y : ℕ} : P₁.InBottom ρ₁ y ↔ y = 3 := by
  constructor
  · rintro ⟨S, args, h, hm, hy⟩
    simp [ρ₁] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hy
  · rintro rfl; exact ⟨1, [3, 3], by simp [ρ₁], mutRec₁.mpr rfl, by simp⟩

theorem inBottom_χ₁ {y : ℕ} : P₁.InBottom χ₁ y ↔ y = 3 := by
  constructor
  · rintro ⟨S, args, h, hm, hy⟩
    have hS : S = 1 := mutRec₁.mp hm
    subst hS
    simp [χ₁] at h
    subst h
    simpa using hy
  · rintro rfl; exact ⟨1, [3, 3], by simp [χ₁], mutRec₁.mpr rfl, by simp⟩

theorem isRecAtom₁ {r : Rule} (hr : r.head = 1) {a : Atom} :
    P₁.IsRecAtom r a ↔ ∃ args, a = .rel 1 args := by
  constructor
  · rintro ⟨S, args, rfl, hm⟩
    rw [hr] at hm
    rw [mutRec₁.mp hm]
    exact ⟨args, rfl⟩
  · rintro ⟨args, rfl⟩
    exact ⟨1, args, rfl, by rw [hr]; exact mutRec₁.mpr rfl⟩

theorem not_isRecAtom_eq {P : Program} {r : Rule} {x : ℕ} {α : Pattern} :
    ¬ P.IsRecAtom r (.eq x α) := by
  rintro ⟨S, args, h, -⟩; cases h

theorem wf₁ : P₁.WellFormedBoolean := by
  refine ⟨rfl, ?_⟩
  intro ρ hρ
  simp only [P₁, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl
  · refine ⟨rfl, by simp [ρ₁], ?_, ?_⟩
    · intro S args h; simp [ρ₁] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · intro x hx
      simp [ρ₁] at hx
      rcases hx with rfl | rfl
      · exact ⟨.eq 1 [.var 2], by simp [ρ₁], by simp [Atom.vars]⟩
      · exact ⟨.eq 1 [.var 2], by simp [ρ₁], by simp [Atom.vars]⟩
  · refine ⟨rfl, by simp [χ₁], ?_, ?_⟩
    · intro S args h; simp [χ₁] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro x hx
      simp [χ₁] at hx
      rcases hx with rfl | rfl
      · exact ⟨.rel 2 [1], by simp [χ₁], by simp [Atom.vars]⟩
      · exact ⟨.eq 2 [.var 3, .lit 1], by simp [χ₁], by simp [Atom.vars]⟩

theorem top₁ (r : Rule) (hr : r.headArgs = [1, 2]) : P₁.top r = [1, 2, 0] := by
  simp [Program.top, hr, P₁]

theorem not_leftOlla₁ {r : Rule} {x : ℕ} {α : Pattern}
    (hα : α = [.var 2] ∨ α = [.var 3, .lit 0] ∨ α = [.var 3, .lit 1]) :
    ¬ P₁.LeftOlla r x α := by
  rintro (⟨-, y, a, -, rfl⟩ | ⟨-, y, -, a, rfl⟩ | ⟨-, y, -, a, z, -, rfl⟩) <;> simp at hα

theorem olla₁ : P₁.IsOlla := by
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [P₁, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [Program.LinearRule]
      rw [show ρ₁.body = [.rel 1 [3, 3], .eq 1 [.var 2], .eq 1 [.var 3, .lit 0]] from rfl]
      simp [not_isRecAtom_eq]
    · have h2 : ¬ P₁.IsRecAtom χ₁ (.rel 2 [1]) := fun h => by
        rw [isRecAtom₁ rfl] at h; simp at h
      simp only [Program.LinearRule]
      rw [show χ₁.body = [.rel 1 [3, 3], .rel 2 [1], .eq 2 [.var 3, .lit 1]] from rfl]
      simp [not_isRecAtom_eq, h2]
  · intro r hr
    simp only [P₁, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨?_, ?_⟩
      · intro x α h
        simp [ρ₁] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨by simp [top₁ ρ₁ rfl], Or.inr ⟨2, by simp [top₁ ρ₁ rfl], rfl⟩⟩
        · exact Or.inr (Or.inl ⟨by simp [top₁ ρ₁ rfl], 3, some 0, inBottom_ρ₁.mpr rfl,
            Or.inl rfl⟩)
      · rintro v _ ⟨⟨x, α, h, hl, -⟩, -⟩
        simp [ρ₁] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact not_leftOlla₁ (Or.inl rfl) hl
        · exact not_leftOlla₁ (Or.inr (Or.inl rfl)) hl
    · refine ⟨?_, ?_⟩
      · intro x α h
        simp [χ₁] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inl ⟨by simp [top₁ χ₁ rfl], 3, some 1, inBottom_χ₁.mpr rfl,
          Or.inl rfl⟩)
      · rintro v _ ⟨⟨x, α, h, hl, -⟩, -⟩
        simp [χ₁] at h
        obtain ⟨rfl, rfl⟩ := h
        exact not_leftOlla₁ (Or.inr (Or.inr rfl)) hl

theorem locallyDet₁ : P₁.LocallyDet 2 := by
  intro r hr w _ θ₁ θ₂ _ _ h₁ h₂ htop y hy
  simp only [P₁, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [inBottom_ρ₁] at hy; subst hy
    have e₁ := (h₁ 1 [.var 3, .lit 0] (by simp [ρ₁])).1
    have e₂ := (h₂ 1 [.var 3, .lit 0] (by simp [ρ₁])).1
    rw [top₁ ρ₁ rfl] at htop
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at htop
    simp only [evalPat] at e₁ e₂
    exact List.append_cancel_right (e₁.symm.trans (htop.1.trans e₂))
  · rw [inBottom_χ₁] at hy; subst hy
    have e₁ := (h₁ 2 [.var 3, .lit 1] (by simp [χ₁])).1
    have e₂ := (h₂ 2 [.var 3, .lit 1] (by simp [χ₁])).1
    rw [top₁ χ₁ rfl] at htop
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at htop
    simp only [evalPat] at e₁ e₂
    rw [htop.2.1] at e₁
    exact List.append_cancel_right (e₁.symm.trans e₂)

/-- The heart of global determinism: `ρ₁` and `χ₁` never apply to the same top tuple. -/
theorem disjoint₁ (w : List ℕ) (θ₁ θ₂ : ℕ → List ℕ) (h₁ : PeHolds w θ₁ ρ₁)
    (h₂ : PeHolds w θ₂ χ₁) (htop : θ₁ 2 = θ₂ 2) : False := by
  have e₁ := (h₁ 1 [.var 2] (by simp [ρ₁])).1
  have e₂ := (h₁ 1 [.var 3, .lit 0] (by simp [ρ₁])).1
  have e₃ := (h₂ 2 [.var 3, .lit 1] (by simp [χ₁])).1
  simp only [evalPat, List.append_nil] at e₁ e₂ e₃
  have : θ₁ 3 ++ [0] = θ₂ 3 ++ [1] := by rw [← e₂, e₁, htop, e₃]
  have := congrArg List.getLast? this
  simp at this

theorem globallyDet₁ : P₁.GloballyDet 2 := by
  intro r hr c hc hne _ w _ ⟨θ₁, θ₂, _, _, h₁, h₂, htop⟩
  simp only [P₁, List.mem_cons, List.not_mem_nil, or_false] at hr hc
  rcases hr with rfl | rfl <;> rcases hc with rfl | rfl
  · exact hne rfl
  · rw [top₁ ρ₁ rfl, top₁ χ₁ rfl] at htop
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at htop
    exact disjoint₁ w θ₁ θ₂ h₁ h₂ htop.2.1
  · rw [top₁ ρ₁ rfl, top₁ χ₁ rfl] at htop
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at htop
    exact disjoint₁ w θ₂ θ₁ h₂ h₁ htop.2.1.symm
  · exact hne rfl

/-- `P₁` is a DOLLA program over `Σ = {0, 1}`, although the profiles of its two rules with
head `R` are not in conflict. -/
theorem P₁_isDolla : P₁.IsDolla 2 := ⟨wf₁, olla₁, locallyDet₁, globallyDet₁⟩

/-! ## 3. A counterexample to the local test of Proposition 4.11

`ρ₂ : R(x, v) ← R(x, x), T(v)` (`R = 1`, `T = 2`, `x = 1`, `v = 2`). Here `v ∈ top(ρ₂)`
occurs in no pattern equation and is not in `bottom(ρ₂) = (x, x)`, so the test of
Proposition 4.11 rejects the rule (the same holds of `u`). Yet `W_ρ₂` is a partial
function: the bottom tuple is made of a top variable. -/

def ρ₂ : Rule := ⟨1, [1, 2], [.rel 1 [1, 1], .rel 2 [2]]⟩
def P₂ : Program := ⟨0, [0, 2, 1], 0, [ρ₂]⟩

theorem dep₂ {R S : ℕ} : P₂.Dep R S ↔ (R = 1 ∧ (S = 1 ∨ S = 2)) := by
  constructor
  · rintro ⟨ρ, hρ, rfl, args, ha⟩
    simp [P₂] at hρ; subst hρ
    simp [ρ₂] at ha
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [ρ₂]
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨ρ₂, by simp [P₂], rfl, [1, 1], by simp [ρ₂]⟩
    · exact ⟨ρ₂, by simp [P₂], rfl, [2], by simp [ρ₂]⟩

theorem mutRec₂ {S : ℕ} : P₂.MutRec 1 S ↔ S = 1 := by
  have key : ∀ {R S}, Relation.TransGen P₂.Dep R S → R = 1 := by
    intro R S h
    induction h with
    | single h => exact (dep₂.mp h).1
    | tail _ _ ih => exact ih
  constructor
  · rintro ⟨-, h⟩; exact key h
  · rintro rfl; exact ⟨.single (dep₂.mpr ⟨rfl, Or.inl rfl⟩), .single (dep₂.mpr ⟨rfl, Or.inl rfl⟩)⟩

theorem inBottom_ρ₂ {y : ℕ} : P₂.InBottom ρ₂ y ↔ y = 1 := by
  constructor
  · rintro ⟨S, args, h, hm, hy⟩
    have hS : S = 1 := mutRec₂.mp hm
    subst hS
    simp [ρ₂] at h; subst h
    simpa using hy
  · rintro rfl; exact ⟨1, [1, 1], by simp [ρ₂], mutRec₂.mpr rfl, by simp⟩

/-- `v = 2` is a top variable of `ρ₂`, occurs in no pattern equation of `ρ₂` (there is
none), and is not a bottom variable: the situation Proposition 4.11 rejects. -/
theorem ρ₂_rejected_by_prop_4_11 :
    2 ∈ P₂.top ρ₂ ∧ (∀ x α, Atom.eq x α ∉ ρ₂.body) ∧ ¬ P₂.InBottom ρ₂ 2 := by
  refine ⟨by simp [Program.top, ρ₂], by simp [ρ₂], by rw [inBottom_ρ₂]; omega⟩

theorem P₂_isDolla (sigma : ℕ) : P₂.IsDolla sigma := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro r hr
    simp [P₂] at hr; subst hr
    refine ⟨rfl, by simp [ρ₂], ?_, ?_⟩
    · intro S args h; simp [ρ₂] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro x hx
      simp [ρ₂] at hx
      rcases hx with rfl | rfl
      · exact ⟨.rel 1 [1, 1], by simp [ρ₂], by simp [Atom.vars]⟩
      · exact ⟨.rel 2 [2], by simp [ρ₂], by simp [Atom.vars]⟩
  · intro r hr
    simp [P₂] at hr; subst hr
    have h2 : ¬ P₂.IsRecAtom ρ₂ (.rel 2 [2]) := by
      rintro ⟨S, args, h, hm⟩
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact absurd (mutRec₂.mp hm) (by decide)
    simp only [Program.LinearRule]
    rw [show ρ₂.body = [.rel 1 [1, 1], .rel 2 [2]] from rfl]
    simp [h2]
  · intro r hr
    simp [P₂] at hr; subst hr
    exact ⟨fun x α h => by simp [ρ₂] at h,
      fun v _ ⟨⟨x, α, h, _⟩, _⟩ => by simp [ρ₂] at h⟩
  · intro r hr w _ θ₁ θ₂ _ _ _ _ htop y hy
    simp [P₂] at hr; subst hr
    rw [inBottom_ρ₂] at hy; subst hy
    simp [Program.top, ρ₂] at htop
    exact htop.1
  · intro r hr c hc hne
    simp [P₂] at hr hc; subst hr hc
    exact absurd rfl hne

end Problem
