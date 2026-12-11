import Problem

namespace FNNRed
open Problem

theorem filter_flatMap_range {inE : ℕ → List Edge} (hinE : ∀ u, ∀ e ∈ inE u, e.tgt = u)
    {N u : ℕ} (hu : u < N) :
    ((List.range N).flatMap inE).filter (fun e => e.tgt = u) = inE u := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : u < N
    · rw [ih h]
      have : (inE N).filter (fun e => e.tgt = u) = [] :=
        List.filter_eq_nil_iff.2 (fun e he => by simp [hinE N e he]; omega)
      simp [this]
    · have hu' : u = N := by omega
      subst hu'
      have : ((List.range u).flatMap inE).filter (fun e => e.tgt = u) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        simp only [List.mem_flatMap, List.mem_range] at he
        obtain ⟨a, ha, he⟩ := he
        simp [hinE a e he]
        omega
      rw [this, List.filter_eq_self.2 (fun e he => by simp [hinE u e he])]
      simp

/-- A valuation built by recursion along the node order. -/
noncomputable def ev (N : Instance) (x : ℝ) (u : ℕ) : ℝ :=
  open Classical in
  if N.IsSource u then x else
    if N.IsSink u then
      N.biasOf u + ((N.edges.filter fun e => e.tgt = u).map fun e =>
        e.weight.toReal * (if h : e.src < u then ev N x e.src else 0)).sum
    else max 0 (N.biasOf u + ((N.edges.filter fun e => e.tgt = u).map fun e =>
        e.weight.toReal * (if h : e.src < u then ev N x e.src else 0)).sum)
termination_by u

theorem preact_ev (N : Instance) (hN : ∀ e ∈ N.edges, e.src < e.tgt) (x : ℝ) (u : ℕ) :
    N.preact (ev N x) u = N.biasOf u + ((N.edges.filter fun e => e.tgt = u).map fun e =>
        e.weight.toReal * (if h : e.src < u then ev N x e.src else 0)).sum := by
  unfold Instance.preact
  congr 2
  apply List.map_congr_left
  intro e he
  rw [List.mem_filter] at he
  have h1 := hN e he.1
  have h2 : e.tgt = u := by simpa using he.2
  rw [dif_pos (h2 ▸ h1)]

theorem isEvaluation_ev (N : Instance) (hN : ∀ e ∈ N.edges, e.src < e.tgt) (x : ℝ) :
    N.IsEvaluation x (ev N x) := by
  intro u _
  refine ⟨fun hs => ?_, fun hs hk => ?_, fun hs hk => ?_⟩
  · rw [ev]; simp [hs]
  · rw [preact_ev N hN, ev]; simp [hs, hk]
  · rw [preact_ev N hN, ev]; simp [hs, hk]

end FNNRed
