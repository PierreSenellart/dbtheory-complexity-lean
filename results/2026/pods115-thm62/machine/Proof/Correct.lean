import Proof.Semantics

namespace FNNRed
open Cslib.Logic.PL Problem

variable {ψ : CNF ℕ}

/-- A point whose tent-map itinerary (above or below `1/2`) is the given list of bits. -/
noncomputable def start : List Bool → ℝ
  | [] => 1 / 2
  | b :: bs => if b then 1 - start bs / 2 else start bs / 2

theorem start_bounds : ∀ l, 0 < start l ∧ start l < 1
  | [] => by norm_num [start]
  | b :: l => by
    have := start_bounds l
    cases b <;> simp [start] <;> constructor <;> linarith

theorem start_true (l : List Bool) : 1 / 2 < start (true :: l) := by
  have := start_bounds l; simp [start]; linarith

theorem start_false (l : List Bool) : start (false :: l) < 1 / 2 := by
  have := start_bounds l; simp [start]; linarith

theorem tent_start (b : Bool) (l : List Bool) :
    max 0 (2 * start (b :: l) - 2 * max 0 (2 * start (b :: l) - 1)) = start l := by
  have := start_bounds l
  cases b <;> simp only [start, Bool.false_eq_true, ↓reduceIte]
  · rw [max_eq_left (show 2 * (start l / 2) - 1 ≤ 0 by linarith),
      max_eq_right (show (0 : ℝ) ≤ 2 * (start l / 2) - 2 * 0 by linarith)]; ring
  · rw [max_eq_right (show (0 : ℝ) ≤ 2 * (1 - start l / 2) - 1 by linarith)]
    rw [max_eq_right (by linarith)]; ring

theorem stage (hH : Compact ψ) {x : ℝ} {g : ℕ → ℝ} (hg : (build ψ).IsEvaluation x g)
    (bs : List Bool) (hbs : bs.length = ψ.vars.length) (hx : x = start (false :: bs)) :
    ∀ i ≤ ψ.vars.length, g (2 * i) = start ((false :: bs).drop i) := by
  intro i hi
  induction i with
  | zero => simpa [g_zero hH hg] using hx
  | succ i ih =>
    have hi' : i < ψ.vars.length := by omega
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, g_s hH hg hi', g_r hH hg hi', ih (by omega),
      List.drop_eq_getElem_cons (by simp; omega), tent_start]

theorem isYes_build_iff (hH : Compact ψ) : IsYes (build ψ) ↔ ψ.Satisfiable := by
  have hT : outNode ψ < numN ψ := by rw [numN_eq]; omega
  have hsink : ∀ (g : ℕ → ℝ), (∀ t, t < (build ψ).numNodes → (build ψ).IsSink t → g t ≠ 0) ↔
      g (outNode ψ) ≠ 0 := by
    intro g
    constructor
    · intro h; exact h _ (by rw [numNodes_build]; exact hT) ((isSink_iff hH hT).2 rfl)
    · intro h t ht hs
      rw [numNodes_build] at ht
      rw [(isSink_iff hH ht).1 hs]; exact h
  unfold IsYes Instance.ComputesNonZero
  simp only [hsink]
  constructor
  · rintro ⟨-, x, g, hg, hout⟩
    have hS := (out_ne_zero_iff hH hg).1 hout
    refine ⟨fun v => decide (1 / 2 < g (2 * (v + 1))), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨p, hp, hpk, hpos⟩ := (S_pos_iff hH hg k).1 (hS k hk)
    have hpo : p.1 ∈ occurrences ψ := by
      obtain ⟨o, j⟩ := p
      rw [List.mem_zipIdx_iff_getElem?] at hp
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 hp
      exact e ▸ List.getElem_mem h
    obtain ⟨h1, h2, hl⟩ := mem_occurrences.1 hpo
    rw [Clause.eval_eq_true_iff]
    refine ⟨p.1.lit, ?_, ?_⟩
    · have : ψ[p.1.clause] = ψ[k] := by simp [hpk]
      rw [hl, ← this]
      exact List.getElem_mem _
    · rcases (lit_pos_iff hH hg hp).1 hpos with ⟨hb, hy⟩ | ⟨hb, hy⟩
      · rw [hb]; simpa using hy
      · rw [hb]; simpa using hy.le
  · rintro ⟨σ, hσ⟩
    refine ⟨wellFormed hH, ?_⟩
    set bs := (List.range ψ.vars.length).map σ with hbs
    have hg := isEvaluation_ev (build ψ) (fun e he => (edge_spec hH he).1) (start (false :: bs))
    refine ⟨start (false :: bs), ev (build ψ) (start (false :: bs)), hg, ?_⟩
    have hst := stage hH hg bs (by simp [hbs]) rfl
    rw [out_ne_zero_iff hH hg]
    intro k hk
    rw [S_pos_iff hH hg]
    have hc := (CNF.eval_eq_true_iff σ ψ).1 hσ ψ[k] (List.getElem_mem hk)
    obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).1 hc
    obtain ⟨t, ht, hlt⟩ := List.getElem_of_mem hl
    have ho : (⟨k, t, l⟩ : Occurrence ℕ) ∈ occurrences ψ :=
      mem_occurrences.2 ⟨hk, ht, hlt.symm⟩
    obtain ⟨j, hj, hoj⟩ := List.getElem_of_mem ho
    have hp : ((⟨k, t, l⟩ : Occurrence ℕ), j) ∈ (occurrences ψ).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
      exact ⟨hj, hoj⟩
    refine ⟨_, hp, rfl, ?_⟩
    rw [lit_pos_iff hH hg hp]
    have hv : l.1 < ψ.vars.length := hH _ (var_mem_of_mem_occ ho)
    have hy : ev (build ψ) (start (false :: bs)) (2 * (l.1 + 1)) =
        start (σ l.1 :: bs.drop (l.1 + 1)) := by
      rw [hst _ (by omega), List.drop_succ_cons, List.drop_eq_getElem_cons (by simp [hbs]; omega)]
      simp [hbs]
    simp only
    rw [hy]
    rcases hb : l.2 with _ | _
    · rw [hb] at hσl; rw [hσl]; exact Or.inr ⟨rfl, start_false _⟩
    · rw [hb] at hσl; rw [hσl]; exact Or.inl ⟨rfl, start_true _⟩

theorem compact_compact (φ : CNF ℕ) : Compact φ.compact := by
  intro v hv
  have h := CNF.mem_vars_compact_lt φ hv
  have : φ.compact.vars.length = φ.vars.length := by
    simp [CNF.compact, CNF.vars_relabel]
  omega

theorem reduction_correct (φ : CNF ℕ) :
    φ ∈ Cslib.Complexity.SAT ↔ reduction φ ∈ {i | IsYes i} := by
  simp only [Set.mem_ofPred_eq, reduction, isYes_build_iff (compact_compact φ),
    Cslib.Complexity.mem_SAT, CNF.satisfiable_compact]

end FNNRed
