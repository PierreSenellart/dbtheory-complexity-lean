import Problem

/-!
# Lemma 4.10 of the full version fails for OLLA programs (Definition 4.3, per-rule reading)

Program over `Σ = {0, 1}` with `u = 0`, `x = 1`, `y = 2`, `Ans = 0` (arity 0), `R = 1` (arity 1):

* `Ans() ← R(u)`
* `ρ : R(x) ← R(y), x ≐ y 0`   (profile `pro_ρ(x) = 0`)
* `χ : R(x) ← R(y), x ≐ 1 y`   (profile `pro_χ(x) = 1`)

The program is well formed, Boolean, OLLA and guarded (no `x ≐ x'` equation), and the profiles
of `ρ` and `χ` are in conflict (`0 ≠ 1`). Lemma 4.10 then claims global determinism, but on
`w = 10` both rules apply with the same top tuple `(x, u) = (10, 10)`.
-/

namespace Report

open Problem

def ρA : Rule := ⟨0, [], [.rel 1 [0]]⟩
def ρ : Rule := ⟨1, [1], [.rel 1 [2], .eq 1 [.var 2, .lit 0]]⟩
def χ : Rule := ⟨1, [1], [.rel 1 [2], .eq 1 [.lit 1, .var 2]]⟩

def P : Program := ⟨0, [0, 1], 0, [ρA, ρ, χ]⟩

theorem dep11 : P.Dep 1 1 := ⟨ρ, by simp [P], rfl, [2], by simp [ρ]⟩

theorem mutRec11 : P.MutRec 1 1 := ⟨.single dep11, .single dep11⟩

theorem not_mutRec0 (S : ℕ) : ¬ P.MutRec 0 S := by
  rintro ⟨-, h⟩
  -- nothing depends on `Ans`
  have : ∀ a b, Relation.TransGen P.Dep a b → b ≠ 0 := by
    intro a b h
    induction h with
    | single h =>
      obtain ⟨r, hr, -, args, hargs⟩ := h
      simp [P, ρA, ρ, χ] at hr
      rcases hr with rfl | rfl | rfl <;> simp_all
    | tail _ h _ =>
      obtain ⟨r, hr, -, args, hargs⟩ := h
      simp [P, ρA, ρ, χ] at hr
      rcases hr with rfl | rfl | rfl <;> simp_all
  exact this _ _ h rfl

theorem wellFormed : P.WellFormedBoolean := by
  refine ⟨rfl, ?_⟩
  intro r hr
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
    refine ⟨rfl, by simp [ρA, ρ, χ], ?_, ?_⟩ <;> simp [Program.arity, P, Atom.vars, ρA, ρ, χ]

theorem isOlla : P.IsOlla := by
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [Program.LinearRule, Program.IsRecAtom, ρA, ρ, χ]
  · intro r hr
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · intro x α h; simp [ρA] at h
      · rintro v - ⟨⟨x, α, h, -⟩, -⟩; simp [ρA] at h
    · refine ⟨?_, ?_⟩
      · intro x α h
        simp only [ρ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Atom.eq.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine Or.inr (Or.inl ⟨by simp [Program.top, ρ], 2, some 0,
          ⟨1, [2], by simp [ρ], mutRec11, by simp⟩, Or.inl rfl⟩)
      · rintro v - ⟨⟨x, α, h, hl, -⟩, -⟩
        simp only [ρ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Atom.eq.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Program.LeftOlla] at hl
    · refine ⟨?_, ?_⟩
      · intro x α h
        simp only [χ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Atom.eq.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine Or.inr (Or.inl ⟨by simp [Program.top, χ], 2, some 1,
          ⟨1, [2], by simp [χ], mutRec11, by simp⟩, Or.inr rfl⟩)
      · rintro v - ⟨-, ⟨x, α, h, hr, -⟩⟩
        simp only [χ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Atom.eq.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Program.RightOlla] at hr

/-- `P` is not globally deterministic over `Σ = {0, 1}`: witness `w = 10`. -/
theorem not_globallyDet : ¬ P.GloballyDet 2 := by
  intro h
  let w : List ℕ := [1, 0]
  let θ₁ : ℕ → List ℕ := fun v => if v = 0 ∨ v = 1 then w else if v = 2 then [1] else []
  let θ₂ : ℕ → List ℕ := fun v => if v = 0 ∨ v = 1 then w else if v = 2 then [0] else []
  have hfac : ∀ l : List ℕ, l = w ∨ l = [1] ∨ l = [0] ∨ l = [] → l <:+: w := by
    rintro l (rfl | rfl | rfl | rfl)
    · exact List.infix_refl _
    · exact ⟨[], [0], rfl⟩
    · exact ⟨[1], [], rfl⟩
    · exact List.nil_infix
  have hθ₁ : IsWSubst P w θ₁ := ⟨rfl, fun v => hfac _ (by
    simp only [θ₁]; split_ifs <;> simp)⟩
  have hθ₂ : IsWSubst P w θ₂ := ⟨rfl, fun v => hfac _ (by
    simp only [θ₂]; split_ifs <;> simp)⟩
  refine h ρ (by simp [P]) χ (by simp [P]) (by decide) rfl w (by simp [w])
    ⟨θ₁, θ₂, hθ₁, hθ₂, ?_, ?_, ?_⟩
  · intro x α hx
    simp only [ρ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Atom.eq.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨by simp [θ₁, evalPat, w], hθ₁.2 _, ?_⟩
    simp only [θ₁, evalPat, w]; decide
  · intro x α hx
    simp only [χ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Atom.eq.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨by simp [θ₂, evalPat, w], hθ₂.2 _, ?_⟩
    simp only [θ₂, evalPat, w]; decide
  · simp [Program.top, ρ, χ, θ₁, θ₂, P]

end Report
