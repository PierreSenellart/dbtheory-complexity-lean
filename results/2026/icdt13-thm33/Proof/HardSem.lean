import Proof.Pattern

/-!
# The reachability query

The query of the lower bound: the Boolean output pattern
`(x)⟨0(x)⟩ (→)^{0..∞} (y)⟨1(y)⟩` with an empty output list. It returns the empty
tuple exactly when some node labelled `0` reaches some node labelled `1`.
-/

namespace GQLProof

open Problem

/-- The path pattern `(x₀)⟨0(x₀)⟩ (→)^{0..∞} (x₁)⟨1(x₁)⟩`. -/
def reachPat : PathPattern :=
  .concat (.concat (.filter (.node (some 0)) (.hasLabel 0 0)) (.rep (.fwd none) 0 none))
    (.filter (.node (some 1)) (.hasLabel 1 1))

theorem reachPat_wf : reachPat.WellFormed := by
  simp [reachPat, PathPattern.WellFormed, PathPattern.fv, Cond.fv]

/-- The query of the lower bound. -/
def reachQ : Param := ⟨.pat reachPat [], reachPat_wf⟩

theorem step1_fwd_iff (G : Graph) (u v : ℕ) :
    Step1 ((PathPattern.fwd none).sem G) u v ↔ ∃ e, (e, u, v) ∈ G.edges := by
  constructor
  · rintro ⟨q, μ, ⟨e, s, t, he, h⟩, rfl, rfl⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, _, ⟨e, u, v, he, rfl⟩, rfl, rfl⟩

theorem exists_sem_iff_patSem (G : Graph) (N : ℕ) (π : PathPattern) (hw : π.WellFormed) :
    (∃ p μ, (p, μ) ∈ π.sem G) ↔ ∃ s t, ∃ o : Fin N → Obj, PatSem G N π s t o := by
  constructor
  · rintro ⟨p, μ, h⟩
    refine ⟨p.src, p.tgt, fun x => (μ x).getD (.node 0), p, μ, h, rfl, rfl, fun x hx hfv => ?_⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ((sem_dom π hw p μ h x).mpr hfv)
    simp [ho]
  · rintro ⟨s, t, o, p, μ, h, -⟩
    exact ⟨p, μ, h⟩

theorem reach_sem_iff (G : Graph) (hG : G.WellFormed) :
    (∃ p μ, (p, μ) ∈ reachPat.sem G) ↔
      ∃ s t, (.node s, 0) ∈ G.labels ∧ (.node t, 1) ∈ G.labels ∧ s ∈ G.nodes ∧
        Relation.ReflTransGen (fun u v => ∃ e, (e, u, v) ∈ G.edges) s t := by
  have hS := fun q μ (h : (q, μ) ∈ (PathPattern.fwd none).sem G) => sem_ends hG _ q μ h
  have hstep : Step1 ((PathPattern.fwd none).sem G) = fun u v => ∃ e, (e, u, v) ∈ G.edges := by
    funext u v; exact propext (step1_fwd_iff G u v)
  rw [exists_sem_iff_patSem G 2 reachPat reachPat_wf]
  simp only [reachPat]
  have h0 : (0 : ℕ) < 2 := by norm_num
  have h1 : (1 : ℕ) < 2 := by norm_num
  constructor
  · rintro ⟨s, t, o, h⟩
    rw [patSem_concat _ _ (by simp [PathPattern.WellFormed, PathPattern.fv, Cond.fv])
      (by simp [PathPattern.WellFormed, PathPattern.fv, Cond.fv]) (by simp [VarsLt, Cond.fv])] at h
    obtain ⟨m, hm, h3⟩ := h
    rw [patSem_concat _ _ (by simp [PathPattern.WellFormed, PathPattern.fv, Cond.fv])
      (by simp [PathPattern.WellFormed, PathPattern.fv, Cond.fv]) (by simp [VarsLt, Cond.fv])] at hm
    obtain ⟨m', h1', h2'⟩ := hm
    rw [patSem_filter _ _ (by simp [PathPattern.fv, Cond.fv]) (by simp [PathPattern.fv]),
      patSem_node_some 0 h0] at h1'
    rw [patSem_filter _ _ (by simp [PathPattern.fv, Cond.fv]) (by simp [PathPattern.fv]),
      patSem_node_some 1 h1] at h3
    rw [patSem_rep hG] at h2'
    obtain ⟨⟨hs, rfl, ho0⟩, ob, hob, hl0⟩ := h1'
    obtain ⟨⟨hm, rfl, ho1⟩, ob', hob', hl1⟩ := h3
    simp only [omap, h0, h1, ↓reduceDIte, Option.some.injEq] at hob hob'
    subst hob hob'
    obtain ⟨i, -, -, hi⟩ := h2'
    refine ⟨s, m, ?_, ?_, hs, ?_⟩
    · rw [← ho0]; exact hl0
    · rw [← ho1]; exact hl1
    · have := ((exists_nchain_iff hS s m).mp ⟨i, hi⟩).2
      rwa [hstep] at this
  · rintro ⟨s, t, hl0, hl1, hs, hr⟩
    have ht : t ∈ G.nodes := hG.2.2.2.2 _ _ hl1
    refine ⟨s, t, ![.node s, .node t], ?_⟩
    rw [patSem_concat _ _ (by simp [PathPattern.WellFormed, PathPattern.fv, Cond.fv])
      (by simp [PathPattern.WellFormed, PathPattern.fv, Cond.fv]) (by simp [VarsLt, Cond.fv])]
    refine ⟨t, ?_, ?_⟩
    · rw [patSem_concat _ _ (by simp [PathPattern.WellFormed, PathPattern.fv, Cond.fv])
        (by simp [PathPattern.WellFormed, PathPattern.fv, Cond.fv]) (by simp [VarsLt, Cond.fv])]
      refine ⟨s, ?_, ?_⟩
      · rw [patSem_filter _ _ (by simp [PathPattern.fv, Cond.fv]) (by simp [PathPattern.fv]),
          patSem_node_some 0 h0]
        refine ⟨⟨hs, rfl, rfl⟩, .node s, ?_, hl0⟩
        simp [omap]
      · rw [patSem_rep hG]
        rw [← hstep] at hr
        obtain ⟨i, hi⟩ := (exists_nchain_iff hS s t).mpr ⟨hs, hr⟩
        exact ⟨i, Nat.zero_le _, by simp, hi⟩
    · rw [patSem_filter _ _ (by simp [PathPattern.fv, Cond.fv]) (by simp [PathPattern.fv]),
        patSem_node_some 1 h1]
      refine ⟨⟨ht, rfl, rfl⟩, .node t, ?_, hl1⟩
      simp [omap]

end GQLProof
