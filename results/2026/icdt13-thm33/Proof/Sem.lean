import Problem

/-!
# Facts about the semantics of path patterns

Endpoints of matched paths are nodes, the domain of a matched assignment is the
set of free variables of the pattern, its values are objects of the graph, and
the paths of a repetition are chains of matched paths.
-/

namespace GQLProof

open Problem

variable {G : Graph}

/-! ### Properties -/

theorem propOf_eq_some_iff (hG : G.WellFormed) (o : Obj) (k v : ℕ) :
    G.propOf o k = some v ↔ (o, k, v) ∈ G.props := by
  unfold Graph.propOf
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hmem := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    simp only [decide_eq_true_eq] at hp
    obtain ⟨o', k', v'⟩ := r
    simp only at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact hmem
  · intro h
    obtain ⟨r, hr⟩ : ∃ r, G.props.find? (fun r => decide (r.1 = o ∧ r.2.1 = k)) = some r := by
      refine Option.isSome_iff_exists.mp ?_
      rw [List.find?_isSome]
      exact ⟨(o, k, v), h, by simp⟩
    rw [hr]
    have hmem := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    simp only [decide_eq_true_eq] at hp
    obtain ⟨o', k', v'⟩ := r
    simp only at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [Option.map_some, Option.some.injEq]
    exact hG.2.2.2.1 _ _ _ _ hmem h

/-! ### Paths -/

theorem Path.src_append (p q : Path) : (p.append q).src = p.src := rfl

theorem Path.tgt_append {p q : Path} (h : p.tgt = q.src) : (p.append q).tgt = q.tgt := by
  unfold Path.tgt Path.append at *
  simp only at *
  rcases hq : q.steps.getLast? with _ | x
  · rw [List.getLast?_eq_none_iff] at hq
    simp [hq] at h ⊢
    simpa [Path.src] using h
  · rw [List.getLast?_append, hq]
    simp

theorem concatAll_cons_cons (p q : Path) (ps : List Path) (r : Path) :
    Path.concatAll (p :: q :: ps) = some r ↔
      ∃ r', Path.concatAll (q :: ps) = some r' ∧ p.tgt = r'.src ∧ r = p.append r' := by
  simp only [Path.concatAll]
  split
  · next h => simp [h]
  · next r' h =>
    rw [h]
    by_cases h' : p.tgt = r'.src
    · simp [h', eq_comm]
    · simp only [h', ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
      intro r'' h1 h2
      cases h1
      exact absurd h2 h'

/-! ### Basic facts on matches -/

/-- All the nodes of the path are nodes of the graph (stated for the endpoints). -/
theorem powPaths_ends {S : Set (Path × Mapping)}
    (hS : ∀ q μ, (q, μ) ∈ S → q.src ∈ G.nodes ∧ q.tgt ∈ G.nodes) :
    ∀ i p, p ∈ powPaths G S i → p.src ∈ G.nodes ∧ p.tgt ∈ G.nodes := by
  intro i p hp
  rcases i with _ | i
  · obtain ⟨n, hn, rfl⟩ := hp
    exact ⟨hn, hn⟩
  · obtain ⟨ps, hlen, hall, hcat⟩ := hp
    clear hlen
    induction ps generalizing p with
    | nil => simp [Path.concatAll] at hcat
    | cons q ps ih =>
      rcases ps with _ | ⟨q', ps⟩
      · simp only [Path.concatAll, Option.some.injEq] at hcat
        subst hcat
        obtain ⟨μ, hμ⟩ := hall q (by simp)
        exact hS q μ hμ
      · obtain ⟨r', hr', hqt, rfl⟩ := (concatAll_cons_cons q q' ps p).mp hcat
        have ih' := ih r' (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hr'
        obtain ⟨μ, hμ⟩ := hall q (by simp)
        refine ⟨(hS q μ hμ).1, ?_⟩
        rw [Path.tgt_append hqt]
        exact ih'.2

theorem sem_ends (hG : G.WellFormed) :
    ∀ (π : PathPattern) p μ, (p, μ) ∈ π.sem G → p.src ∈ G.nodes ∧ p.tgt ∈ G.nodes := by
  intro π
  induction π with
  | node x =>
    rintro p μ ⟨n, hn, h⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨hn, hn⟩
  | fwd x =>
    rintro p μ ⟨e, s, t, he, h⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hG.1 e s t he
  | bwd x =>
    rintro p μ ⟨e, s, t, he, h⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact (hG.1 e s t he).symm
  | concat π₁ π₂ ih₁ ih₂ =>
    rintro p μ ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, ht, -, h⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    refine ⟨(ih₁ _ _ h₁).1, ?_⟩
    rw [Path.tgt_append ht]
    exact (ih₂ _ _ h₂).2
  | disj π₁ π₂ ih₁ ih₂ =>
    rintro p μ (h | h)
    · exact ih₁ _ _ h
    · exact ih₂ _ _ h
  | rep π n m ih =>
    rintro p μ ⟨i, -, -, hp, -⟩
    exact powPaths_ends (fun q μ h => ih q μ h) i p hp
  | filter π θ ih =>
    rintro p μ ⟨h, -⟩
    exact ih _ _ h

/-- The domain of a matched assignment is the set of free variables. -/
theorem sem_dom : ∀ (π : PathPattern), π.WellFormed → ∀ p μ, (p, μ) ∈ π.sem G →
    ∀ x, (μ x).isSome ↔ x ∈ π.fv := by
  intro π
  induction π with
  | node x =>
    rintro - p μ ⟨n, hn, h⟩ y
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases x with _ | x
    · simp [Mapping.bind, Mapping.empty, PathPattern.fv]
    · by_cases hy : y = x <;> simp [Mapping.bind, PathPattern.fv, hy]
  | fwd x =>
    rintro - p μ ⟨e, s, t, he, h⟩ y
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases x with _ | x
    · simp [Mapping.bind, Mapping.empty, PathPattern.fv]
    · by_cases hy : y = x <;> simp [Mapping.bind, PathPattern.fv, hy]
  | bwd x =>
    rintro - p μ ⟨e, s, t, he, h⟩ y
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases x with _ | x
    · simp [Mapping.bind, Mapping.empty, PathPattern.fv]
    · by_cases hy : y = x <;> simp [Mapping.bind, PathPattern.fv, hy]
  | concat π₁ π₂ ih₁ ih₂ =>
    rintro ⟨hw₁, hw₂⟩ p μ ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, -, -, h⟩ y
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    have e₁ := ih₁ hw₁ _ _ h₁ y
    have e₂ := ih₂ hw₂ _ _ h₂ y
    simp only [PathPattern.fv, Finset.mem_union, ← e₁, ← e₂, Mapping.join]
    rcases μ₁ y with _ | o <;> simp
  | disj π₁ π₂ ih₁ ih₂ =>
    rintro ⟨hfv, hw₁, hw₂⟩ p μ (h | h) y
    · simpa [PathPattern.fv] using ih₁ hw₁ _ _ h y
    · simpa [PathPattern.fv, hfv] using ih₂ hw₂ _ _ h y
  | rep π n m ih =>
    rintro - p μ ⟨i, -, -, -, h⟩ y
    simp at h
    subst h
    simp [Mapping.empty, PathPattern.fv]
  | filter π θ ih =>
    rintro ⟨-, hw⟩ p μ ⟨h, -⟩ y
    simpa [PathPattern.fv] using ih hw _ _ h y

/-- The values of a matched assignment are objects of the graph. -/
theorem sem_obj : ∀ (π : PathPattern) p μ, (p, μ) ∈ π.sem G →
    ∀ x o, μ x = some o → G.IsObj o := by
  intro π
  induction π with
  | node x =>
    rintro p μ ⟨n, hn, h⟩ y o hy
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases x with _ | x
    · simp [Mapping.bind, Mapping.empty] at hy
    · by_cases h' : y = x <;> simp [Mapping.bind, h'] at hy
      subst hy; exact hn
  | fwd x =>
    rintro p μ ⟨e, s, t, he, h⟩ y o hy
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases x with _ | x
    · simp [Mapping.bind, Mapping.empty] at hy
    · by_cases h' : y = x <;> simp [Mapping.bind, h'] at hy
      subst hy; exact ⟨s, t, he⟩
  | bwd x =>
    rintro p μ ⟨e, s, t, he, h⟩ y o hy
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases x with _ | x
    · simp [Mapping.bind, Mapping.empty] at hy
    · by_cases h' : y = x <;> simp [Mapping.bind, h'] at hy
      subst hy; exact ⟨s, t, he⟩
  | concat π₁ π₂ ih₁ ih₂ =>
    rintro p μ ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, -, -, h⟩ y o hy
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    simp only [Mapping.join] at hy
    rcases h' : μ₁ y with _ | o'
    · rw [h'] at hy; exact ih₂ _ _ h₂ y o hy
    · rw [h'] at hy; cases hy; exact ih₁ _ _ h₁ y o h'
  | disj π₁ π₂ ih₁ ih₂ =>
    rintro p μ (h | h) y o hy
    · exact ih₁ _ _ h y o hy
    · exact ih₂ _ _ h y o hy
  | rep π n m ih =>
    rintro p μ ⟨i, -, -, -, h⟩ y o hy
    simp at h
    subst h
    simp [Mapping.empty] at hy
  | filter π θ ih =>
    rintro p μ ⟨h, -⟩ y o hy
    exact ih _ _ h y o hy

/-! ### Conditions only read their free variables -/

theorem Cond.eval_congr (θ : Cond) {μ μ' : Mapping} (h : ∀ x ∈ θ.fv, μ x = μ' x) :
    θ.eval G μ ↔ θ.eval G μ' := by
  induction θ with
  | propEq x k x' k' =>
    simp only [Cond.fv, Finset.mem_insert, Finset.mem_singleton] at h
    simp only [Cond.eval, h x (Or.inl rfl), h x' (Or.inr rfl)]
  | hasLabel l x =>
    simp only [Cond.fv, Finset.mem_singleton] at h
    simp only [Cond.eval, h x rfl]
  | or θ₁ θ₂ ih₁ ih₂ =>
    simp only [Cond.fv, Finset.mem_union] at h
    simp only [Cond.eval, ih₁ fun x hx => h x (Or.inl hx), ih₂ fun x hx => h x (Or.inr hx)]
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [Cond.fv, Finset.mem_union] at h
    simp only [Cond.eval, ih₁ fun x hx => h x (Or.inl hx), ih₂ fun x hx => h x (Or.inr hx)]
  | not θ ih =>
    simp only [Cond.eval, ih h]

/-! ### Repetitions are chains -/

/-- One matched path from `u` to `v`. -/
def Step1 (S : Set (Path × Mapping)) (u v : ℕ) : Prop :=
  ∃ q μ, (q, μ) ∈ S ∧ q.src = u ∧ q.tgt = v

/-- A chain of `i` matched paths from `u` to `v`, through nodes. -/
def NChain (G : Graph) (S : Set (Path × Mapping)) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u ∈ G.nodes ∧ u = v
  | i + 1, u, v => ∃ w, Step1 S u w ∧ NChain G S i w v

variable {S : Set (Path × Mapping)}
  (hS : ∀ q μ, (q, μ) ∈ S → q.src ∈ G.nodes ∧ q.tgt ∈ G.nodes)
include hS

theorem nchain_src : ∀ i u v, NChain G S i u v → u ∈ G.nodes
  | 0, _, _, h => h.1
  | _ + 1, _, _, ⟨_, ⟨q, μ, hq, rfl, _⟩, _⟩ => (hS q μ hq).1

omit hS in
theorem nchain_tgt : ∀ i u v, NChain G S i u v → v ∈ G.nodes
  | 0, _, _, ⟨h, rfl⟩ => h
  | i + 1, _, _, ⟨_, _, h⟩ => nchain_tgt i _ _ h

theorem powPaths_iff (i : ℕ) (u v : ℕ) :
    (∃ p ∈ powPaths G S i, p.src = u ∧ p.tgt = v) ↔ NChain G S i u v := by
  rcases i with _ | i
  · constructor
    · rintro ⟨p, ⟨n, hn, rfl⟩, rfl, rfl⟩
      exact ⟨hn, rfl⟩
    · rintro ⟨hu, rfl⟩
      exact ⟨⟨u, []⟩, ⟨u, hu, rfl⟩, rfl, rfl⟩
  · induction i generalizing u with
    | zero =>
      constructor
      · rintro ⟨p, ⟨ps, hlen, hall, hcat⟩, rfl, rfl⟩
        obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hlen
        simp only [Path.concatAll, Option.some.injEq] at hcat
        subst hcat
        obtain ⟨μ, hμ⟩ := hall q (by simp)
        exact ⟨q.tgt, ⟨q, μ, hμ, rfl, rfl⟩, (hS q μ hμ).2, rfl⟩
      · rintro ⟨w, ⟨q, μ, hμ, rfl, rfl⟩, -, rfl⟩
        exact ⟨q, ⟨[q], rfl, by simpa using ⟨μ, hμ⟩, rfl⟩, rfl, rfl⟩
    | succ i ih =>
      constructor
      · rintro ⟨p, ⟨ps, hlen, hall, hcat⟩, rfl, rfl⟩
        rcases ps with _ | ⟨q, _ | ⟨q', ps⟩⟩
        · simp at hlen
        · simp at hlen
        · obtain ⟨r', hr', hqt, rfl⟩ := (concatAll_cons_cons q q' ps p).mp hcat
          obtain ⟨μ, hμ⟩ := hall q (by simp)
          refine ⟨q.tgt, ⟨q, μ, hμ, rfl, rfl⟩, ?_⟩
          refine (ih q.tgt).mp ⟨r', ⟨q' :: ps, by simpa using hlen, fun x hx =>
            hall x (List.mem_cons_of_mem _ hx), hr'⟩, hqt.symm, ?_⟩
          rw [Path.tgt_append hqt]
      · rintro ⟨w, ⟨q, μ, hμ, rfl, rfl⟩, hrest⟩
        obtain ⟨r', ⟨ps, hlen, hall, hcat⟩, hsrc, rfl⟩ := (ih q.tgt).mpr hrest
        rcases ps with _ | ⟨q', ps⟩
        · simp at hlen
        refine ⟨q.append r', ⟨q :: q' :: ps, by simpa using hlen, ?_, ?_⟩, rfl, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨μ, hμ⟩
          · exact hall x hx
        · exact (concatAll_cons_cons q q' ps _).mpr ⟨r', hcat, hsrc.symm, rfl⟩
        · exact Path.tgt_append hsrc.symm

theorem nchain_add : ∀ a b u v,
    NChain G S (a + b) u v ↔ ∃ w, NChain G S a u w ∧ NChain G S b w v
  | 0, b, u, v => by
    simp only [Nat.zero_add, NChain]
    constructor
    · intro h; exact ⟨u, ⟨nchain_src hS b u v h, rfl⟩, h⟩
    · rintro ⟨w, ⟨-, rfl⟩, h⟩; exact h
  | a + 1, b, u, v => by
    rw [Nat.add_right_comm]
    simp only [NChain]
    constructor
    · rintro ⟨w, hs, h⟩
      obtain ⟨w', h1, h2⟩ := (nchain_add a b w v).mp h
      exact ⟨w', ⟨w, hs, h1⟩, h2⟩
    · rintro ⟨w', ⟨w, hs, h1⟩, h2⟩
      exact ⟨w, hs, (nchain_add a b w v).mpr ⟨w', h1, h2⟩⟩

theorem exists_nchain_iff (u v : ℕ) :
    (∃ j, NChain G S j u v) ↔ u ∈ G.nodes ∧ Relation.ReflTransGen (Step1 S) u v := by
  constructor
  · rintro ⟨j, h⟩
    refine ⟨nchain_src hS j u v h, ?_⟩
    induction j generalizing u with
    | zero => obtain ⟨-, rfl⟩ := h; exact Relation.ReflTransGen.refl
    | succ j ih =>
      obtain ⟨w, hs, h⟩ := h
      exact Relation.ReflTransGen.head hs (ih w h)
  · rintro ⟨hu, h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hu, rfl⟩
    | head hs _ ih =>
      obtain ⟨q, μ, hq, rfl, rfl⟩ := hs
      obtain ⟨j, hj⟩ := ih (hS q μ hq).2
      exact ⟨j + 1, _, ⟨q, μ, hq, rfl, rfl⟩, hj⟩

theorem exists_ge_nchain_iff (n u v : ℕ) :
    (∃ i, n ≤ i ∧ NChain G S i u v) ↔
      ∃ w, NChain G S n u w ∧ Relation.ReflTransGen (Step1 S) w v := by
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨w, h1, h2⟩ := (nchain_add hS n j u v).mp h
    exact ⟨w, h1, ((exists_nchain_iff hS w v).mp ⟨j, h2⟩).2⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨j, hj⟩ := (exists_nchain_iff hS w v).mpr ⟨nchain_tgt n u w h1, h2⟩
    exact ⟨n + j, Nat.le_add_right n j, (nchain_add hS n j u v).mpr ⟨w, h1, hj⟩⟩

end GQLProof
