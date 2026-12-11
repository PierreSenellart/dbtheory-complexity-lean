import Proof.Hard2

/-!
# Hardness, part 3: the program accepts `[0]` iff a target state is reachable
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A] [Fintype A]

/-- The word of a bit. -/
noncomputable def bw (ν : A → Prop) (e : A) : List ℕ := if ν e then [0] else []

/-- The tuple of a valuation. -/
noncomputable def tup (ν : A → Prop) : List (List ℕ) := (els A).map (bw ν)

def ClauseOK (c : A) (ν : A → Prop) : Prop := ∃ x, (PosP c x ∧ ν x) ∨ (NegP c x ∧ ¬ ν x)

def Reachable (S : A → Prop) : Prop :=
  ∃ S0, IsStart A S0 ∧ Relation.ReflTransGen (StepRel A) S0 S

theorem factor01 {u : List ℕ} (h : u <:+: [0]) : u = [] ∨ u = [0] := by
  obtain ⟨s, t, hst⟩ := h
  have := congrArg List.length hst
  simp only [List.length_append, List.length_singleton] at this
  rcases Nat.eq_zero_or_pos u.length with h0 | h0
  · left; exact List.length_eq_zero_iff.mp h0
  · right
    have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst hs ht
    simpa using hst

theorem bw_of_factor {u : List ℕ} (h : u <:+: [0]) (e : A) : u = bw (fun _ => u = [0]) e := by
  unfold bw
  rcases factor01 h with rfl | rfl <;> simp

theorem bw_eq_one {ν : A → Prop} {e : A} : bw ν e = [0] ↔ ν e := by
  unfold bw; split <;> simp_all

theorem bw_eq_nil {ν : A → Prop} {e : A} : bw ν e = [] ↔ ¬ ν e := by
  unfold bw; split <;> simp_all

theorem tup_eq {θ : ℕ → List ℕ} {f : A → ℕ} {ν : A → Prop} (h : (els A).map (θ ∘ f) = tup ν)
    (e : A) : θ (f e) = bw ν e := by
  have := congrArg (fun L => L[rk e]?) h
  have e1 : (els A)[rk e]? = some e := by
    rw [List.getElem?_eq_getElem (rk_lt e)]; exact congrArg some (List.getElem_idxOf _)
  simp only [tup, List.getElem?_map, e1, Option.map_some, Function.comp] at this
  exact Option.some_injective _ this

theorem tup_of_factors {θ : ℕ → List ℕ} {f : A → ℕ} (h : ∀ e, θ (f e) <:+: [0]) :
    (els A).map (θ ∘ f) = tup (fun e => θ (f e) = [0]) := by
  unfold tup
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  rcases factor01 (h e) with h' | h' <;> simp [bw, h']

theorem derives_inv' {P : Program} {w : Word} {R : ℕ} {t : List Word} (h : Derives P w R t) :
    ∃ (ρ : Rule) (θ : ℕ → Word), ρ ∈ P.rules ∧ ρ.headRel = R ∧ ρ.headArgs.map θ = t ∧
      θ P.univ = w ∧ (∀ x ∈ ρ.bodyVars, θ x <:+: w) ∧
      (∀ x α, Atom.eq x α ∈ ρ.body → θ x = applySubst θ α ∧ θ x <:+: w ∧ applySubst θ α <:+: w) ∧
      (∀ R ys, Atom.rel R ys ∈ ρ.body → Derives P w R (ys.map θ)) := by
  cases h with
  | rule ρ θ h1 h2 h3 h4 _ h6 => exact ⟨ρ, θ, h1, rfl, rfl, h2, h3, h4, h6⟩

theorem bodyVar_of {ρ : Rule} {φ : Atom} (hφ : φ ∈ ρ.body) {x : ℕ} (hx : x ∈ φ.vars) :
    x ∈ ρ.bodyVars := List.mem_flatMap.mpr ⟨φ, hφ, hx⟩

theorem one_ne_cR (c : A) : (1 : ℕ) ≠ cR c := by have := nm_ge 0 c; unfold cR; omega
theorem zero_ne_cR (c : A) : (0 : ℕ) ≠ cR c := by have := nm_ge 0 c; unfold cR; omega

end FCD
