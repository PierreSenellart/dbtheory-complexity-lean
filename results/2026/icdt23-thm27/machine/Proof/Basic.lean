import Problem

/-!
# General facts about queries, substitutions and homomorphisms
-/

namespace Proof

open Problem

theorem qterm_ground_subst (σ : ℕ → QTerm) (τ : ℕ → GTerm) (t : QTerm) :
    (t.subst σ).ground τ = t.ground (fun n => (σ n).ground τ) := by
  cases t <;> rfl

theorem ground_subst (σ : ℕ → QTerm) (τ : ℕ → GTerm) (a : Atom QTerm) :
    (a.subst σ).ground τ = a.ground (fun n => (σ n).ground τ) := by
  obtain ⟨p, l⟩ := a
  simp only [Atom.subst, Atom.ground, List.map_map, Atom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t _
  exact qterm_ground_subst σ τ t

/-- A homomorphism gives containment. -/
theorem contained_of_hom {q₁ q₂ : Query} (h : Hom q₂ q₁) : Contained q₁ q₂ := by
  rintro D ⟨τ, hp, hn⟩
  obtain ⟨σ, hσp, hσn⟩ := h
  refine ⟨fun n => (σ n).ground τ, fun p hp' => ?_, fun n hn' => ?_⟩
  · rw [← ground_subst]; exact hp _ (hσp p hp')
  · rw [← ground_subst]; exact hn _ (hσn n hn')

/-- A contradiction gives containment. -/
theorem contained_of_contra {q₁ q₂ : Query} (h : ∃ P k : ℕ, Hom (contradictionQuery P k) q₁) :
    Contained q₁ q₂ := by
  rintro D ⟨τ, hp, hn⟩
  obtain ⟨P, k, σ, hσp, hσn⟩ := h
  have h1 := hσp _ (List.mem_singleton_self _)
  have h2 := hσn _ (List.mem_singleton_self _)
  exact absurd (hp _ h1) (hn _ h2)

theorem map_getD_range (l : List QTerm) (d : QTerm) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- An atom both positive and negated is a contradiction. -/
theorem contra_of_mem {q : Query} {b : Atom QTerm} (hp : b ∈ q.pos) (hn : b ∈ q.neg) :
    ∃ P k : ℕ, Hom (contradictionQuery P k) q := by
  refine ⟨b.pred, b.args.length, fun i => b.args.getD i (.cst 0), ?_, ?_⟩ <;>
  · intro a ha
    simp only [contradictionQuery, List.mem_singleton] at ha
    subst ha
    have : Atom.subst (fun i => b.args.getD i (.cst 0))
        ⟨b.pred, (List.range b.args.length).map QTerm.var⟩ = b := by
      simp only [Atom.subst, List.map_map]
      have : (QTerm.subst fun i => b.args.getD i (QTerm.cst 0)) ∘ QTerm.var =
          fun i => b.args.getD i (.cst 0) := rfl
      rw [this, map_getD_range]
    rwa [this]

/-! ### Freezing -/

/-- The freezing substitution: variable `v` becomes the null `v`. -/
def frz : ℕ → GTerm := GTerm.null

/-- Unfreezing a ground term. -/
def unfr : GTerm → QTerm
  | .null v => .var v
  | .cst c => .cst c

theorem ground_frz_unfr (g : GTerm) : (unfr g).ground frz = g := by
  cases g <;> rfl

theorem qground_frz_inj : Function.Injective (QTerm.ground frz) := by
  intro s t h
  cases s <;> cases t <;> simp_all [QTerm.ground, frz]

theorem ground_frz_inj : Function.Injective (Atom.ground frz) := by
  intro a b h
  obtain ⟨p, l⟩ := a
  obtain ⟨p', l'⟩ := b
  simp only [Atom.ground, Atom.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  rw [(List.map_injective_iff.2 qground_frz_inj) h2]

theorem ground_subst_unfr (s : ℕ → GTerm) (a : Atom QTerm) :
    (a.subst (fun n => unfr (s n))).ground frz = a.ground s := by
  rw [ground_subst]
  congr 1
  funext n
  exact ground_frz_unfr _

end Proof
