import Problem

/-!
# A counterexample to the reduction behind Corollary 26 (Oriol, ICDT 2026)

The proof of Theorem 25 maps an instance `⟨t, D, a⟩` of full-tgd fact entailment to the
full-ded `t₂ = d₁ ∧ … ∧ d_|D| ∧ LHS(t) → RHS(t) ∨ a`. Corollary 26 then follows by
Theorem 23: the query `q₂` with `ded(q₂) = t₂` would be in `CQ¬_HT` iff `⟨t, D⟩ ⊨ a`.

Instance used here (predicate `P` = name `0`, constants `A, B, C, D` = `0, 1, 2, 3`,
variables `x, y, z` = `0, 1, 2`):

* `t : P(x,y) ∧ P(y,z) → P(x,z)` (transitivity),
* `D = {P(A,B), P(B,C), P(C,D)}`,
* `a = P(A,D)`.

Then `⟨t, D⟩ ⊨ a` (`entailed`), and the paper's `t₂` is uniformly one-bounded
(`t2_models_contain_a`, `t2_insert_a_model`): every model of `t₂` containing `D` contains `a`,
and `D' ∪ {a}` is a model, so the only minimal model over `D' ⊇ D` is `D' ∪ {a}`, whose only new
atom `a` is in `RHS(t₂)[σ]` for every trigger `σ`. Yet the query
`q₂() :- P(A,B) ∧ P(B,C) ∧ P(C,D) ∧ P(x,y) ∧ P(y,z) ∧ ¬P(x,z) ∧ ¬P(A,D)` is **not** in
`CQ¬_HT` (`q2_not_InCQHT`). The witness is `q₁() :- P(A,B) ∧ P(B,C) ∧ P(C,D) ∧ ¬P(A,D)`.
-/

namespace Counterexample

open Problem

/-- `P(s, t)` for query terms. -/
def P (s t : Term) : Atom := ⟨0, [s, t]⟩

def cA : Term := .const 0
def cB : Term := .const 1
def cC : Term := .const 2
def cD : Term := .const 3
def vx : Term := .var 0
def vy : Term := .var 1
def vz : Term := .var 2

/-- The database `D` of the sirup instance, as (ground) query atoms. -/
def dAtoms : List Atom := [P cA cB, P cB cC, P cC cD]

/-- The query `q₂` produced by the paper's reduction: `ded(q₂) = t₂`. -/
def q2 : Query := ⟨dAtoms ++ [P vx vy, P vy vz], [P vx vz, P cA cD]⟩

/-- The witness query `q₁ = D ∧ ¬a`. -/
def q1 : Query := ⟨dAtoms, [P cA cD]⟩

theorem q2_safe : q2.Safe := by
  intro b hb v hv
  simp only [q2, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · simp only [Atom.vars, P, vx, vz, Set.mem_ofPred_eq, List.mem_cons, Term.var.injEq,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨P vx vy, by simp [q2], by simp [Atom.vars, P, vx]⟩
    · exact ⟨P vy vz, by simp [q2], by simp [Atom.vars, P, vz]⟩
  · simp [Atom.vars, P, cA, cD] at hv

theorem q1_safe : q1.Safe := by
  intro b hb v hv
  simp only [q1, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  simp [Atom.vars, P, cA, cD] at hv

/-- `q₁ ⊑ q₂`. -/
theorem contained : Contained q1 q2 := by
  rintro E ⟨σ, hpos, hneg⟩
  have hAB : (P cA cB).ground σ ∈ E := hpos _ (by simp [q1, dAtoms])
  have hBC : (P cB cC).ground σ ∈ E := hpos _ (by simp [q1, dAtoms])
  have hCD : (P cC cD).ground σ ∈ E := hpos _ (by simp [q1, dAtoms])
  have hAD : (P cA cD).ground σ ∉ E := hneg _ (by simp [q1])
  by_cases hAC : (P cA cC).ground σ ∈ E
  · -- x ↦ A, y ↦ C, z ↦ D
    let τ : ℕ → GroundTerm := fun v =>
      if v = 0 then .const 0 else if v = 1 then .const 2 else .const 3
    refine ⟨τ, ?_, ?_⟩
    · intro a ha
      simp only [q2, dAtoms, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · simpa [Atom.ground, P, cA, cB, Term.ground] using hAB
      · simpa [Atom.ground, P, cB, cC, Term.ground] using hBC
      · simpa [Atom.ground, P, cC, cD, Term.ground] using hCD
      · simpa [Atom.ground, P, vx, vy, Term.ground, τ, cA, cC] using hAC
      · simpa [Atom.ground, P, vy, vz, Term.ground, τ, cC, cD] using hCD
    · intro b hb
      simp only [q2, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simpa [Atom.ground, P, vx, vz, Term.ground, τ, cA, cD] using hAD
      · simpa [Atom.ground, P, cA, cD, Term.ground] using hAD
  · -- x ↦ A, y ↦ B, z ↦ C
    let τ : ℕ → GroundTerm := fun v =>
      if v = 0 then .const 0 else if v = 1 then .const 1 else .const 2
    refine ⟨τ, ?_, ?_⟩
    · intro a ha
      simp only [q2, dAtoms, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · simpa [Atom.ground, P, cA, cB, Term.ground] using hAB
      · simpa [Atom.ground, P, cB, cC, Term.ground] using hBC
      · simpa [Atom.ground, P, cC, cD, Term.ground] using hCD
      · simpa [Atom.ground, P, vx, vy, Term.ground, τ, cA, cB] using hAB
      · simpa [Atom.ground, P, vy, vz, Term.ground, τ, cB, cC] using hBC
    · intro b hb
      simp only [q2, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simpa [Atom.ground, P, vx, vz, Term.ground, τ, cA, cC] using hAC
      · simpa [Atom.ground, P, cA, cD, Term.ground] using hAD

/-- There is no homomorphism `q₂ ⇝ q₁`. -/
theorem not_hom : ¬ Hom q2 q1 := by
  rintro ⟨σ, hpos, hneg⟩
  have h1 := hneg (P vx vz) (by simp [q2])
  have h2 := hpos (P vx vy) (by simp [q2])
  have h3 := hpos (P vy vz) (by simp [q2])
  simp only [q1, dAtoms, List.mem_cons, List.not_mem_nil, or_false, Atom.subst, P, vx, vy, vz,
    List.map_cons, List.map_nil, Term.subst, cA, cB, cC, cD, Atom.mk.injEq, true_and,
    List.cons.injEq, and_true] at h1 h2 h3
  obtain ⟨hx, hz⟩ := h1
  rw [hx] at h2
  rw [hz] at h3
  rcases h2 with h2 | h2 | h2 <;> simp only [reduceCtorEq, false_and, Term.const.injEq] at h2
  rw [h2.2] at h3
  simp at h3

/-- `q₁` contains no contradiction `P(x) ∧ ¬P(x)`. -/
theorem no_contradiction : ¬ ∃ p n : ℕ, Hom (contradictionQuery p n) q1 := by
  rintro ⟨p, n, σ, hpos, hneg⟩
  have hp := hpos _ (List.mem_singleton_self _)
  have hn := hneg _ (List.mem_singleton_self _)
  simp only [q1, List.mem_singleton] at hn
  rw [hn] at hp
  simp [q1, dAtoms, P, cA, cB, cC, cD] at hp

/-- **The query produced by the paper's reduction is not in `CQ¬_HT`**, although the
sirup instance it comes from is a yes-instance (`entailed`). -/
theorem q2_not_InCQHT : ¬ InCQHT q2 := by
  rintro ⟨-, h⟩
  rcases (h q1 q1_safe).mp contained with h' | h'
  · exact not_hom h'
  · exact no_contradiction h'

/-! ### The sirup instance and the ded `t₂`, on databases -/

/-- `P(u, v)` as a ground atom. -/
def gP (u v : GroundTerm) : GroundAtom := ⟨0, [u, v]⟩

def gA : GroundTerm := .const 0
def gB : GroundTerm := .const 1
def gC : GroundTerm := .const 2
def gD : GroundTerm := .const 3

/-- The database `D`. -/
def dbD : Database := {gP gA gB, gP gB gC, gP gC gD}

/-- The ground atom `a = P(A, D)`. -/
def aG : GroundAtom := gP gA gD

/-- `E` satisfies the tgd `t : P(x,y) ∧ P(y,z) → P(x,z)`. -/
def SatT (E : Database) : Prop :=
  ∀ u v w, gP u v ∈ E → gP v w ∈ E → gP u w ∈ E

/-- `E` satisfies the ded `t₂ : D ∧ P(x,y) ∧ P(y,z) → P(x,z) ∨ P(A,D)`. -/
def SatT2 (E : Database) : Prop :=
  dbD ⊆ E → ∀ u v w, gP u v ∈ E → gP v w ∈ E → gP u w ∈ E ∨ aG ∈ E

/-- `⟨t, D⟩ ⊨ a`: every model of `t` containing `D` contains `a`. -/
theorem entailed (E : Database) (hD : dbD ⊆ E) (hE : SatT E) : aG ∈ E := by
  have hAB : gP gA gB ∈ E := hD (by simp [dbD])
  have hBC : gP gB gC ∈ E := hD (by simp [dbD])
  have hCD : gP gC gD ∈ E := hD (by simp [dbD])
  exact hE _ _ _ (hE _ _ _ hAB hBC) hCD

/-- `a` cannot be obtained from `D` in a single chase step of `t`, and `a ∉ D`. -/
theorem not_one_step :
    aG ∉ dbD ∧ ¬ ∃ u v w, gP u v ∈ dbD ∧ gP v w ∈ dbD ∧ gP u w = aG := by
  refine ⟨by decide, ?_⟩
  rintro ⟨u, v, w, h1, h2, h3⟩
  simp only [dbD, Finset.mem_insert, Finset.mem_singleton, gP, aG, gA, gB, gC, gD,
    GroundAtom.mk.injEq, true_and, List.cons.injEq, and_true] at h1 h2 h3
  obtain ⟨rfl, rfl⟩ := h3
  rcases h1 with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp_all

/-- Every model of `t₂` containing `D` contains `a` (paper's proof of Theorem 25, first half). -/
theorem t2_models_contain_a (E : Database) (hD : dbD ⊆ E) (hE : SatT2 E) : aG ∈ E := by
  by_contra ha
  exact ha (entailed E hD fun u v w h1 h2 => (hE hD u v w h1 h2).resolve_right ha)

/-- `D' ∪ {a}` is a model of `t₂` for every `D'`; with `t2_models_contain_a`, it is the only
minimal model of `⟨t₂, D'⟩` when `D ⊆ D'`, and its only possible new atom `a` lies in
`RHS(t₂)[σ]` for every trigger `σ`: `t₂` is uniformly one-bounded. -/
theorem t2_insert_a_model (E : Database) : SatT2 (insert aG E) :=
  fun _ _ _ _ _ _ => Or.inr (Finset.mem_insert_self _ _)

end Counterexample

#print axioms Counterexample.q2_not_InCQHT
#print axioms Counterexample.entailed
#print axioms Counterexample.not_one_step
#print axioms Counterexample.t2_models_contain_a
