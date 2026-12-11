import Proof.HardInterp

/-!
# Derivations of `Σ⋆`: inversion lemmas

Every rule of `Σ⋆` has an intensional head (name `≥ 20`), and the databases considered only
hold extensional facts (name `< 20`). A derivable intensional fact is therefore obtained by a
rule, and the shape of the fact pins the rule down.
-/

set_option linter.deprecated false

namespace WhyMin.Hard
open Problem

theorem der_cases {Sig : Program} {S : Set Fact} {f : Fact} (h : Der Sig S f) :
    f ∈ S ∨ ∃ r ∈ Sig, ∃ g : ℕ → ℕ, f = r.head.inst g ∧ ∀ b ∈ r.body, Der Sig S (b.inst g) := by
  cases h with
  | base hf => exact Or.inl hf
  | rule g hr hb => exact Or.inr ⟨_, hr, g, rfl, hb⟩

theorem mem_rulesL {r : Rule} : r ∈ rulesL ↔
    (((∃ a < 8, r = hPosRule a ∨ r = hNegRule a) ∨ r = allRule ∨ r = row1 ∨ r = row2 ∨
      r = col1 ∨ r = col2) ∨ r = gr1 ∨ r = gr2 ∨ r = gr3 ∨ r = gr4 ∨ r = gr5 ∨ r = gr6 ∨
      r = gr7 ∨ r = gr8 ∨ r = gr9 ∨ r = gr10) ∨ r = goalRule := by
  simp only [rulesL, chainRules, gateRules, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.mem_nil_iff, or_false]

/-- Only extensional facts. -/
def Low (S : Set Fact) : Prop := ∀ f ∈ S, f.pred.name < 20

variable {S : Set Fact}

theorem der_low (_hS : Low S) {f : Fact} (h : Der prog S f) (hf : f.pred.name < 20) : f ∈ S := by
  rcases der_cases h with h | ⟨r, hr, g, rfl, -⟩
  · exact h
  · have := head_name r (mem_prog.mp hr)
    simp only [Atom.inst] at hf
    omega

theorem der_high (hS : Low S) {f : Fact} (h : Der prog S f) (hf : 20 ≤ f.pred.name) :
    ∃ r ∈ rulesL, ∃ g : ℕ → ℕ, f = r.head.inst g ∧ ∀ b ∈ r.body, Der prog S (b.inst g) := by
  rcases der_cases h with h | ⟨r, hr, g, rfl, hb⟩
  · have := hS _ h; omega
  · exact ⟨r, mem_prog.mp hr, g, rfl, hb⟩

set_option hygiene false in
/-- Case analysis on the rule deriving a fact. -/
macro "rule_cases" hr:ident heq:ident : tactic => `(tactic| (
  rcases mem_rulesL.mp $hr with (((⟨j, hj, rfl | rfl⟩ | rfl | rfl | rfl | rfl | rfl) | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl) <;>
  simp only [hPosRule, hNegRule, allRule, row1, row2, col1, col2, gr1, gr2, gr3, gr4, gr5, gr6,
    gr7, gr8, gr9, gr10, goalRule, a1, a2, kindA, leftA, rightA, Atom.inst, Fact.mk.injEq,
    Pred.mk.injEq, List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_true,
    true_and, and_false, false_and, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat] at $heq:ident <;>
  (try (exfalso; omega))))

theorem m0 {α : Type} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self ..
theorem m1 {α : Type} {a b : α} {l : List α} : b ∈ a :: b :: l := List.mem_cons_of_mem _ m0
theorem m2 {α : Type} {a b c : α} {l : List α} : c ∈ a :: b :: c :: l := List.mem_cons_of_mem _ m1
theorem m3 {α : Type} {a b c d : α} {l : List α} : d ∈ a :: b :: c :: d :: l :=
  List.mem_cons_of_mem _ m2
theorem m4 {α : Type} {a b c d e : α} {l : List α} : e ∈ a :: b :: c :: d :: e :: l :=
  List.mem_cons_of_mem _ m3

theorem inv_H (hS : Low S) {i n m : ℕ} (hi : i < 8) (h : Der prog S ⟨hP i, [n, m]⟩) :
    (⟨posP i, [n, m]⟩ : Fact) ∈ S ∨ (⟨negP i, [n, m]⟩ : Fact) ∈ S := by
  obtain ⟨r, hr, g, heq, hb⟩ := der_high hS h (by simp)
  rule_cases hr heq
  all_goals
    obtain ⟨hij, rfl, rfl⟩ := heq
    obtain rfl : j = i := by omega
    first
    | exact Or.inl (der_low hS (hb _ m0) (by simp; omega))
    | exact Or.inr (der_low hS (hb _ m0) (by simp; omega))

theorem inv_All (hS : Low S) {n m : ℕ} (h : Der prog S ⟨allP, [n, m]⟩) :
    ∀ i < 8, Der prog S ⟨hP i, [n, m]⟩ := by
  obtain ⟨r, hr, g, heq, hb⟩ := der_high hS h (by simp)
  rule_cases hr heq
  obtain ⟨rfl, rfl⟩ := heq
  intro i hi
  exact hb (a2 (hP i) 0 1) (by
    simp only [allRule, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩)

theorem inv_Row (hS : Low S) {n m : ℕ} (h : Der prog S ⟨rowP, [n, m]⟩) :
    Der prog S ⟨allP, [n, m]⟩ ∧
      ((∃ k, (⟨nxP, [m, k]⟩ : Fact) ∈ S ∧ Der prog S ⟨rowP, [n, k]⟩) ∨
        (⟨lstP, [m]⟩ : Fact) ∈ S) := by
  obtain ⟨r, hr, g, heq, hb⟩ := der_high hS h (by simp)
  rule_cases hr heq
  · obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hb _ m0, Or.inl ⟨g 2, der_low hS (hb _ m1) (by simp), hb _ m2⟩⟩
  · obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hb _ m0, Or.inr (der_low hS (hb _ m1) (by simp))⟩

theorem inv_Col (hS : Low S) {n : ℕ} (h : Der prog S ⟨colP, [n]⟩) :
    ∃ y, (⟨fstP, [y]⟩ : Fact) ∈ S ∧ Der prog S ⟨rowP, [n, y]⟩ ∧
      ((∃ k, (⟨nxP, [n, k]⟩ : Fact) ∈ S ∧ Der prog S ⟨colP, [k]⟩) ∨
        (⟨lstP, [n]⟩ : Fact) ∈ S) := by
  obtain ⟨r, hr, g, heq, hb⟩ := der_high hS h (by simp)
  rule_cases hr heq
  · subst heq
    exact ⟨g 1, der_low hS (hb _ m0) (by simp), hb _ m1,
      Or.inl ⟨g 2, der_low hS (hb _ m2) (by simp), hb _ m3⟩⟩
  · subst heq
    exact ⟨g 1, der_low hS (hb _ m0) (by simp), hb _ m1, Or.inr (der_low hS (hb _ m2) (by simp))⟩

theorem inv_Goal (hS : Low S) (h : Der prog S ⟨goalP, []⟩) :
    ∃ n y, (⟨posP 5, [n, n]⟩ : Fact) ∈ S ∧ Der prog S ⟨tP, [n]⟩ ∧
      (⟨fstP, [y]⟩ : Fact) ∈ S ∧ Der prog S ⟨colP, [y]⟩ := by
  obtain ⟨r, hr, g, heq, hb⟩ := der_high hS h (by simp)
  rule_cases hr heq
  exact ⟨g 0, g 1, der_low hS (hb _ m0) (by simp), hb _ m1, der_low hS (hb _ m2) (by simp),
    hb _ m3⟩

end WhyMin.Hard
