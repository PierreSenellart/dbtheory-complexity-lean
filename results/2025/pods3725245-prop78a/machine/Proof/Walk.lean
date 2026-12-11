import Proof.Db

/-! # Named facts of the construction and walks -/

namespace Red
open Problem

/-- The vertex fact `s_p --a--> t_p`. -/
def A (p : ℕ) : Fact := (2 * p, .a, 2 * p + 1)
/-- The fact `t_src --b--> 1` of gadget `j`. -/
def Bin (N : ℕ) (P : List (ℕ × ℕ)) (j : ℕ) : Fact := (2 * src P j + 1, .b, base N j)
/-- The fact `t_dst --b--> 11` of gadget `j`. -/
def Bout (N : ℕ) (P : List (ℕ × ℕ)) (j : ℕ) : Fact := (2 * dst P j + 1, .b, base N j + 10)
/-- An internal fact of gadget `j`. -/
def gf (N j r : ℕ) (x : Letter) (r' : ℕ) : Fact := (base N j + r, x, base N j + r')

macro "bo" : tactic => `(tactic| (simp only [base] at *; omega))

theorem sat_abcd {D : Database} {u v₁ v₂ v₃ v₄ : ℕ} (h₁ : (u, .a, v₁) ∈ D) (h₂ : (v₁, .b, v₂) ∈ D)
    (h₃ : (v₂, .c, v₃) ∈ D) (h₄ : (v₃, .d, v₄) ∈ D) : Satisfies D :=
  ⟨[.a, .b, .c, .d], by simp [lang], u, v₁, h₁, v₂, h₂, v₃, h₃, v₄, h₄, trivial⟩

theorem sat_be {D : Database} {u v₁ v₂ : ℕ} (h₁ : (u, .b, v₁) ∈ D) (h₂ : (v₁, .e, v₂) ∈ D) :
    Satisfies D :=
  ⟨[.b, .e], by simp [lang], u, v₁, h₁, v₂, h₂, trivial⟩

theorem sat_ef {D : Database} {u v₁ v₂ : ℕ} (h₁ : (u, .e, v₁) ∈ D) (h₂ : (v₁, .f, v₂) ∈ D) :
    Satisfies D :=
  ⟨[.e, .f], by simp [lang], u, v₁, h₁, v₂, h₂, trivial⟩

theorem satisfies_iff {D : Database} : Satisfies D ↔
    (∃ u v₁ v₂ v₃ v₄, (u, .a, v₁) ∈ D ∧ (v₁, .b, v₂) ∈ D ∧ (v₂, .c, v₃) ∈ D ∧ (v₃, .d, v₄) ∈ D) ∨
    (∃ u v₁ v₂, (u, .b, v₁) ∈ D ∧ (v₁, .e, v₂) ∈ D) ∨
    (∃ u v₁ v₂, (u, .e, v₁) ∈ D ∧ (v₁, .f, v₂) ∈ D) := by
  constructor
  · rintro ⟨α, hα, u, hw⟩
    simp only [lang, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl
    · obtain ⟨v₁, h₁, v₂, h₂, v₃, h₃, v₄, h₄, -⟩ := hw
      exact Or.inl ⟨u, v₁, v₂, v₃, v₄, h₁, h₂, h₃, h₄⟩
    · obtain ⟨v₁, h₁, v₂, h₂, -⟩ := hw
      exact Or.inr (Or.inl ⟨u, v₁, v₂, h₁, h₂⟩)
    · obtain ⟨v₁, h₁, v₂, h₂, -⟩ := hw
      exact Or.inr (Or.inr ⟨u, v₁, v₂, h₁, h₂⟩)
  · rintro (⟨u, v₁, v₂, v₃, v₄, h₁, h₂, h₃, h₄⟩ | ⟨u, v₁, v₂, h₁, h₂⟩ | ⟨u, v₁, v₂, h₁, h₂⟩)
    · exact sat_abcd h₁ h₂ h₃ h₄
    · exact sat_be h₁ h₂
    · exact sat_ef h₁ h₂

section
variable {N : ℕ} {P : List (ℕ × ℕ)}

theorem A_mem {p : ℕ} (hp : p < N) : A p ∈ db N P := mem_a.2 (Or.inl ⟨p, hp, rfl, rfl⟩)

theorem Bin_mem (hv : Valid N P) {j : ℕ} (hj : j < P.length) : Bin N P j ∈ db N P :=
  (mem_b hv).2 (Or.inl ⟨j, hj, rfl, rfl⟩)

theorem Bout_mem (hv : Valid N P) {j : ℕ} (hj : j < P.length) : Bout N P j ∈ db N P :=
  (mem_b hv).2 (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))

theorem gf_mem (hv : Valid N P) {j : ℕ} (hj : j < P.length) {r : ℕ} {x : Letter} {r' : ℕ}
    (h : (r, x, r') ∈ ([(0, .c, 1), (0, .e, 3), (1, .d, 2), (3, .f, 4), (5, .a, 6), (6, .b, 7),
      (7, .c, 8), (7, .e, 3), (8, .d, 9), (10, .c, 8)] : List (ℕ × Letter × ℕ))) :
    gf N j r x r' ∈ db N P := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact mem_c.2 ⟨j, hj, Or.inl ⟨by simp, rfl⟩⟩
  · exact mem_e.2 ⟨j, hj, Or.inl ⟨by simp, rfl⟩⟩
  · exact mem_d.2 ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
  · exact mem_f.2 ⟨j, hj, rfl, rfl⟩
  · exact mem_a.2 (Or.inr ⟨j, hj, rfl, rfl⟩)
  · exact (mem_b hv).2 (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))
  · exact mem_c.2 ⟨j, hj, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact mem_e.2 ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩
  · exact mem_d.2 ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩
  · exact mem_c.2 ⟨j, hj, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

end

end Red
