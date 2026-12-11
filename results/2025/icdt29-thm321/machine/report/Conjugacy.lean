import Problem

/-!
# Local determinism of OLLA rules depends on solving word equations

Variables `u = 0`, `X = 1`, `X₂ = 2`, `X₃ = 3`, `Y = 4`, `Y₂ = 5`, `F = 6`; `Ans = 0`, `R = 1`
(arity 3). For letters `a b`:

* `Ans() ← R(u, u, u)`
* `ρ : R(X, X₂, X₃) ← R(Y, Y₂, F), X ≐ a Y, X₂ ≐ X, X₂ ≐ Y₂ b, Y ≐ X₃, Y₂ ≐ X₃`

Every equation has an OLLA form, and the only left OLLA equation (`X ≐ a Y`) and the only right
OLLA equation (`X₂ ≐ Y₂ b`) share no variable, so the program is OLLA. The bottom variable `F` is
not a top variable and occurs in no equation. The equations imply `a X₃ = X₃ b`:

* for `a ≠ b` this has no solution, so `ρ` is (vacuously) locally deterministic;
* for `a = b` it has solutions (e.g. `w = a`), and `ρ` is not locally deterministic.

So deciding local determinism of an OLLA program needs to decide satisfiability of systems that
contain one-variable word equations of the form `p Z = Z q` (here with `|p| = 1`; longer cycles
of equations give longer `p`, `q`).
-/

namespace Report.Conj

open Problem

def ρA : Rule := ⟨0, [], [.rel 1 [0, 0, 0]]⟩
def ρ (a b : ℕ) : Rule :=
  ⟨1, [1, 2, 3], [.rel 1 [4, 5, 6], .eq 1 [.lit a, .var 4], .eq 2 [.var 1],
    .eq 2 [.var 5, .lit b], .eq 4 [.var 3], .eq 5 [.var 3]]⟩

def P (a b : ℕ) : Program := ⟨0, [0, 3], 0, [ρA, ρ a b]⟩

theorem mutRec11 (a b : ℕ) : (P a b).MutRec 1 1 :=
  have h : (P a b).Dep 1 1 := ⟨ρ a b, by simp [P], rfl, [4, 5, 6], by simp [ρ]⟩
  ⟨.single h, .single h⟩

theorem not_mutRec0 (a b S : ℕ) : ¬ (P a b).MutRec 0 S := by
  rintro ⟨-, h⟩
  have : ∀ c d, Relation.TransGen (P a b).Dep c d → d ≠ 0 := by
    intro c d h
    induction h with
    | single h =>
      obtain ⟨r, hr, -, args, hargs⟩ := h
      simp [P, ρA, ρ] at hr
      rcases hr with rfl | rfl <;> simp_all
    | tail _ h _ =>
      obtain ⟨r, hr, -, args, hargs⟩ := h
      simp [P, ρA, ρ] at hr
      rcases hr with rfl | rfl <;> simp_all
  exact this _ _ h rfl

theorem inBottom (a b y : ℕ) (hy : y ∈ [4, 5, 6]) : (P a b).InBottom (ρ a b) y :=
  ⟨1, [4, 5, 6], by simp [ρ], mutRec11 a b, hy⟩

theorem wellFormed (a b : ℕ) : (P a b).WellFormedBoolean := by
  refine ⟨rfl, ?_⟩
  intro r hr
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    refine ⟨rfl, by simp [ρA, ρ], ?_, ?_⟩ <;> simp [Program.arity, P, Atom.vars, ρA, ρ]

theorem isOlla (a b : ℕ) : (P a b).IsOlla := by
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Program.LinearRule, Program.IsRecAtom, ρA, ρ]
  · intro r hr
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨?_, ?_⟩
      · intro x α h; simp [ρA] at h
      · rintro v - ⟨⟨x, α, h, -⟩, -⟩; simp [ρA] at h
    · have htop : ∀ v ∈ [1, 2, 3], v ∈ (P a b).top (ρ a b) := by
        intro v hv; simp [Program.top, ρ] at hv ⊢; omega
      refine ⟨?_, ?_⟩
      · intro x α h
        simp only [ρ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Atom.eq.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨htop 1 (by simp), 4, some a, inBottom a b 4 (by simp),
            Or.inr rfl⟩)
        · exact Or.inl ⟨htop 2 (by simp), Or.inr ⟨1, htop 1 (by simp), rfl⟩⟩
        · exact Or.inr (Or.inl ⟨htop 2 (by simp), 5, some b, inBottom a b 5 (by simp),
            Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨inBottom a b 4 (by simp), 3, htop 3 (by simp), none,
            Or.inl rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨inBottom a b 5 (by simp), 3, htop 3 (by simp), none,
            Or.inl rfl⟩))
      · rintro v - ⟨⟨x, α, h, hl, hv⟩, ⟨x', α', h', hr, hv'⟩⟩
        simp only [ρ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Atom.eq.injEq] at h h'
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Program.LeftOlla] at hl
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Program.RightOlla] at hr
        simp [Atom.vars] at hv hv'
        omega

/-- The equations of `ρ` imply `a Z = Z b` for `Z = θ(X₃)`. -/
theorem pe_imp (a b : ℕ) (w : List ℕ) (θ : ℕ → List ℕ) (h : PeHolds w θ (ρ a b)) :
    a :: θ 3 = θ 3 ++ [b] := by
  have h1 := (h 1 [.lit a, .var 4] (by simp [ρ])).1
  have h2 := (h 2 [.var 1] (by simp [ρ])).1
  have h3 := (h 2 [.var 5, .lit b] (by simp [ρ])).1
  have h4 := (h 4 [.var 3] (by simp [ρ])).1
  have h5 := (h 5 [.var 3] (by simp [ρ])).1
  simp only [evalPat, List.append_nil] at h1 h2 h3 h4 h5
  rw [← h4, ← h1, ← h2, h3, h5, h4]

theorem no_solution {a b : ℕ} (hab : a ≠ b) (Z : List ℕ) : a :: Z ≠ Z ++ [b] := by
  intro h
  have := congrArg (List.count b) h
  simp [List.count_cons, List.count_append] at this
  exact hab this

/-- For `a ≠ b` the program is locally deterministic, although the bottom variable `F`
is not a top variable and occurs in no pattern equation. -/
theorem locallyDet {a b : ℕ} (hab : a ≠ b) (sigma : ℕ) : (P a b).LocallyDet sigma := by
  intro r hr w _ θ₁ θ₂ _ _ h₁ _ _ y hy
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨S, args, -, hS, -⟩ := hy
    exact absurd hS (not_mutRec0 a b S)
  · exact absurd (pe_imp a b w θ₁ h₁) (no_solution hab _)

/-- The bottom variable `F = 6` of `ρ` is not a top variable and occurs in no equation. -/
theorem F_free (a b : ℕ) : (P a b).InBottom (ρ a b) 6 ∧ 6 ∉ (P a b).top (ρ a b) ∧
    ∀ x α, Atom.eq x α ∈ (ρ a b).body → 6 ∉ (Atom.eq x α).vars := by
  refine ⟨inBottom a b 6 (by simp), by simp [Program.top, ρ, P], ?_⟩
  intro x α h
  simp only [ρ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Atom.eq.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Atom.vars]

/-- For `a = b = 0` the program is not locally deterministic (witness `w = 0`). -/
theorem not_locallyDet : ¬ (P 0 0).LocallyDet 1 := by
  intro h
  let θ₁ : ℕ → List ℕ := fun v => if v = 0 ∨ v = 1 ∨ v = 2 then [0] else []
  let θ₂ : ℕ → List ℕ := fun v => if v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 6 then [0] else []
  have hfac : ∀ l : List ℕ, l = [0] ∨ l = [] → l <:+: [0] := by
    rintro l (rfl | rfl)
    · exact List.infix_refl _
    · exact List.nil_infix
  have hθ₁ : IsWSubst (P 0 0) [0] θ₁ := ⟨rfl, fun v => hfac _ (by
    simp only [θ₁]; split_ifs <;> simp)⟩
  have hθ₂ : IsWSubst (P 0 0) [0] θ₂ := ⟨rfl, fun v => hfac _ (by
    simp only [θ₂]; split_ifs <;> simp)⟩
  have hpe : ∀ θ : ℕ → List ℕ, IsWSubst (P 0 0) [0] θ → θ 1 = [0] → θ 2 = [0] →
      θ 3 = [] → θ 4 = [] → θ 5 = [] → PeHolds [0] θ (ρ 0 0) := by
    intro θ hθ e1 e2 e3 e4 e5 x α hx
    simp only [ρ, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Atom.eq.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨?_, hθ.2 _, ?_⟩ <;> simp [evalPat, e1, e2, e3, e4, e5]
  have := h (ρ 0 0) (by simp [P]) [0] (by simp) θ₁ θ₂ hθ₁ hθ₂
    (hpe θ₁ hθ₁ rfl rfl rfl rfl rfl) (hpe θ₂ hθ₂ rfl rfl rfl rfl rfl)
    (by simp [Program.top, ρ, P, θ₁, θ₂]) 6 (inBottom 0 0 6 (by simp))
  simp [θ₁, θ₂] at this

end Report.Conj
