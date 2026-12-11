import Problem

/-!
# Semantic lemmas about restrictor-free GQL
-/

namespace Proof

open Problem

/-! ### Paths -/

theorem Path.tgt_append {p q : Path} (h : p.tgt = q.src) : (p.append q).tgt = q.tgt := by
  rcases q with ⟨qs, qst⟩
  simp only [Path.tgt, Path.append, Path.src] at h ⊢
  rcases qst.eq_nil_or_concat with h' | ⟨L, b, rfl⟩
  · subst h'; simp [h]
  · simp

@[simp] theorem Path.src_append (p q : Path) : (p.append q).src = p.src := rfl

theorem concatAll_cons {q : Path} {qs : List Path} (hqs : qs ≠ []) (p : Path) :
    Path.concatAll (q :: qs) = some p ↔
      ∃ p', Path.concatAll qs = some p' ∧ q.tgt = p'.src ∧ p = q.append p' := by
  match qs, hqs with
  | r :: rs, _ =>
    simp only [Path.concatAll]
    cases h : Path.concatAll (r :: rs) with
    | none => simp
    | some p' =>
      simp only [Option.some.injEq, exists_eq_left']
      split <;> simp_all [eq_comm]

/-! ### Objects of a graph -/

/-- An object of the graph `G`. -/
def ObjIn (G : Graph) : Obj → Prop
  | .node n => n ∈ G.nodes
  | .edge e => ∃ s t, (e, s, t) ∈ G.edges

/-- A value of the active domain of `G`. -/
def ValIn (G : Graph) : Value → Prop
  | .node n => n ∈ G.nodes
  | .edge e => ∃ s t, (e, s, t) ∈ G.edges
  | .data d => ∃ o k, (o, k, d) ∈ G.props

theorem ObjIn.valIn {G : Graph} {o : Obj} (h : ObjIn G o) : ValIn G o.toValue := by
  cases o <;> exact h

/-! ### Mappings -/

@[simp] theorem Mapping.empty_apply (x : Var) : Mapping.empty x = none := rfl

theorem Mapping.bind_apply (x : Option Var) (o : Obj) (y : Var) :
    Mapping.bind x o y = if x = some y then some o else none := by
  cases x with
  | none => simp [Mapping.bind, Mapping.empty]
  | some x =>
    by_cases h : y = x
    · subst h; simp [Mapping.bind]
    · have h' : ¬ x = y := fun h' => h h'.symm
      simp [Mapping.bind, h, h']

theorem Mapping.join_apply (μ₁ μ₂ : Mapping) (x : Var) :
    Mapping.join μ₁ μ₂ x = (μ₁ x).or (μ₂ x) := by
  simp only [Mapping.join]; cases μ₁ x <;> rfl

/-- The finite set of variables of an optional variable. -/
def optFv : Option Var → Finset Var
  | some x => {x}
  | none => ∅

theorem fv_node (x : Option Var) : (PathPattern.node x).fv = optFv x := by cases x <;> rfl
theorem fv_fwd (x : Option Var) : (PathPattern.fwd x).fv = optFv x := by cases x <;> rfl
theorem fv_bwd (x : Option Var) : (PathPattern.bwd x).fv = optFv x := by cases x <;> rfl

theorem bind_isSome (x : Option Var) (o : Obj) (y : Var) :
    (Mapping.bind x o y).isSome ↔ y ∈ optFv x := by
  rw [Mapping.bind_apply]
  cases x with
  | none => simp [optFv]
  | some x =>
    simp only [optFv, Finset.mem_singleton, Option.some.injEq]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The domain of the mappings of a well-formed pattern is its set of free variables. -/
theorem sem_dom {G : Graph} : ∀ {π : PathPattern}, π.WellFormed → ∀ {p μ}, (p, μ) ∈ π.sem G →
    ∀ x, (μ x).isSome ↔ x ∈ π.fv
  | .node x, _, p, μ, h, y => by
    obtain ⟨n, -, he⟩ := h; cases he; rw [fv_node]; exact bind_isSome _ _ _
  | .fwd x, _, p, μ, h, y => by
    obtain ⟨e, s, t, -, he⟩ := h; cases he; rw [fv_fwd]; exact bind_isSome _ _ _
  | .bwd x, _, p, μ, h, y => by
    obtain ⟨e, s, t, -, he⟩ := h; cases he; rw [fv_bwd]; exact bind_isSome _ _ _
  | .concat π₁ π₂, hw, p, μ, h, y => by
    obtain ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, -, -, he⟩ := h
    cases he
    rw [Mapping.join_apply, PathPattern.fv, Finset.mem_union, ← sem_dom hw.1 h₁ y,
      ← sem_dom hw.2 h₂ y]
    cases μ₁ y <;> cases μ₂ y <;> simp
  | .disj π₁ π₂, hw, p, μ, h, y => by
    rcases h with h | h
    · exact sem_dom hw.2.1 h y
    · rw [sem_dom hw.2.2 h y]; simp only [PathPattern.fv]; rw [hw.1]
  | .rep π n m, _, p, μ, h, y => by
    obtain ⟨i, -, -, -, he⟩ := h
    simp only at he; subst he; simp [PathPattern.fv]
  | .filter π θ, hw, p, μ, h, y => by
    exact sem_dom hw.2 h.1 y

/-- The values of the mappings of a pattern are objects of the graph. -/
theorem sem_objIn {G : Graph} : ∀ {π : PathPattern} {p μ}, (p, μ) ∈ π.sem G →
    ∀ x o, μ x = some o → ObjIn G o
  | .node x, p, μ, h, y, o, ho => by
    obtain ⟨n, hn, he⟩ := h; cases he
    rw [Mapping.bind_apply] at ho; split at ho
    · cases ho; exact hn
    · simp at ho
  | .fwd x, p, μ, h, y, o, ho => by
    obtain ⟨e, s, t, hst, he⟩ := h; cases he
    rw [Mapping.bind_apply] at ho; split at ho
    · cases ho; exact ⟨s, t, hst⟩
    · simp at ho
  | .bwd x, p, μ, h, y, o, ho => by
    obtain ⟨e, s, t, hst, he⟩ := h; cases he
    rw [Mapping.bind_apply] at ho; split at ho
    · cases ho; exact ⟨s, t, hst⟩
    · simp at ho
  | .concat π₁ π₂, p, μ, h, y, o, ho => by
    obtain ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, -, -, he⟩ := h
    cases he
    rw [Mapping.join_apply] at ho
    cases h1 : μ₁ y with
    | none => rw [h1] at ho; exact sem_objIn h₂ y o ho
    | some o' => rw [h1] at ho; cases ho; exact sem_objIn h₁ y _ h1
  | .disj π₁ π₂, p, μ, h, y, o, ho => by
    rcases h with h | h
    · exact sem_objIn h y o ho
    · exact sem_objIn h y o ho
  | .rep π n m, p, μ, h, y, o, ho => by
    obtain ⟨i, -, -, -, he⟩ := h
    simp only at he; subst he; simp at ho
  | .filter π θ, p, μ, h, y, o, ho => sem_objIn h.1 y o ho

/-! ### Endpoints -/

theorem powPaths_endpoints {G : Graph} (hG : G.WellFormed) {S : Set (Path × Mapping)}
    (hS : ∀ q μ, (q, μ) ∈ S → q.src ∈ G.nodes ∧ q.tgt ∈ G.nodes) :
    ∀ i p, p ∈ powPaths G S i → p.src ∈ G.nodes ∧ p.tgt ∈ G.nodes
  | 0, p, ⟨n, hn, he⟩ => by subst he; exact ⟨hn, hn⟩
  | i + 1, p, ⟨ps, hlen, hps, hcat⟩ => by
    induction ps generalizing p i with
    | nil => simp at hlen
    | cons q qs ih =>
      obtain ⟨μ, hq⟩ := hps q List.mem_cons_self
      rcases qs with _ | ⟨r, rs⟩
      · simp only [Path.concatAll, Option.some.injEq] at hcat
        subst hcat; exact hS q μ hq
      · obtain ⟨p', hp', hqt, rfl⟩ := (concatAll_cons (List.cons_ne_nil r rs) p).mp hcat
        have := ih (i - 1) p' (by simp at hlen ⊢; omega)
          (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) hp'
        refine ⟨(hS q μ hq).1, ?_⟩
        rw [Path.tgt_append hqt]; exact this.2

/-- The endpoints of the paths of a pattern are nodes of a well-formed graph. -/
theorem sem_endpoints {G : Graph} (hG : G.WellFormed) : ∀ {π : PathPattern} {p μ},
    (p, μ) ∈ π.sem G → p.src ∈ G.nodes ∧ p.tgt ∈ G.nodes
  | .node x, p, μ, h => by
    obtain ⟨n, hn, he⟩ := h; cases he; exact ⟨hn, hn⟩
  | .fwd x, p, μ, h => by
    obtain ⟨e, s, t, hst, he⟩ := h; cases he
    exact ⟨(hG.1 _ _ _ hst).1, by simpa [Path.tgt] using (hG.1 _ _ _ hst).2⟩
  | .bwd x, p, μ, h => by
    obtain ⟨e, s, t, hst, he⟩ := h; cases he
    exact ⟨(hG.1 _ _ _ hst).2, by simpa [Path.tgt] using (hG.1 _ _ _ hst).1⟩
  | .concat π₁ π₂, p, μ, h => by
    obtain ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, ht, -, he⟩ := h
    cases he
    refine ⟨(sem_endpoints hG h₁).1, ?_⟩
    rw [Path.tgt_append ht]; exact (sem_endpoints hG h₂).2
  | .disj π₁ π₂, p, μ, h => by
    rcases h with h | h
    · exact sem_endpoints hG h
    · exact sem_endpoints hG h
  | .rep π n m, p, μ, h => by
    obtain ⟨i, -, -, hp, -⟩ := h
    exact powPaths_endpoints hG (fun q μ hq => sem_endpoints hG hq) i p hp
  | .filter π θ, p, μ, h => sem_endpoints hG h.1

/-! ### Properties -/

theorem propOf_eq_some_iff {G : Graph} (hG : G.WellFormed) (o : Obj) (k : Key) (d : PVal) :
    G.propOf o k = some d ↔ (o, k, d) ∈ G.props := by
  unfold Graph.propOf
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    simp only [decide_eq_true_eq] at hp
    obtain ⟨r1, r2, r3⟩ := r
    simp only at hp ⊢
    rw [hp.1, hp.2] at hm; exact hm
  · intro h
    have hex : ∃ r ∈ G.props, decide (r.1 = o ∧ r.2.1 = k) = true := ⟨_, h, by simp⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hm := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    simp only [decide_eq_true_eq] at hp
    obtain ⟨r1, r2, r3⟩ := r
    simp only at hp
    rw [hp.1, hp.2] at hm
    rw [hr]
    simp only [Option.map_some, Option.some.injEq]
    exact hG.2.2.2.1 _ _ _ _ hm h

theorem propOf_valIn {G : Graph} {o : Obj} {k : Key} {d : PVal} (h : G.propOf o k = some d) :
    ∃ o k, (o, k, d) ∈ G.props := by
  unfold Graph.propOf at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨r.1, r.2.1, List.mem_of_find?_eq_some hr⟩

/-! ### Endpoint semantics of patterns -/

/-- The triples (source, target, mapping) of the matches of a pattern. -/
def PS (G : Graph) (π : PathPattern) : Set (ℕ × ℕ × Mapping) :=
  {r | ∃ p, (p, r.2.2) ∈ π.sem G ∧ p.src = r.1 ∧ p.tgt = r.2.1}

/-- `R^(i+1)`. -/
def RelPos (R : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => R s t
  | i + 1, s, t => ∃ mid, R s mid ∧ RelPos R i mid t

/-- `R^i`, with `R^0` the identity on the nodes. -/
def RelPow (G : Graph) (R : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ∈ G.nodes ∧ t = s
  | i + 1, s, t => RelPos R i s t

/-- The one-step relation of a repetition. -/
def R1 (G : Graph) (π : PathPattern) (s t : ℕ) : Prop := ∃ μ, (s, t, μ) ∈ PS G π

variable {G : Graph}

theorem mem_PS_node (x : Option Var) (s t : ℕ) (μ : Mapping) :
    (s, t, μ) ∈ PS G (.node x) ↔ s ∈ G.nodes ∧ t = s ∧ μ = Mapping.bind x (.node s) := by
  constructor
  · rintro ⟨p, ⟨n, hn, he⟩, hs, ht⟩
    cases he; simp only [Path.src, Path.tgt, List.getLast?_nil, Option.map_none,
      Option.getD_none] at hs ht
    subst hs ht; exact ⟨hn, rfl, rfl⟩
  · rintro ⟨hs, ht, hμ⟩
    exact ⟨⟨s, []⟩, ⟨s, hs, by rw [hμ]⟩, rfl, ht.symm⟩

theorem mem_PS_fwd (x : Option Var) (s t : ℕ) (μ : Mapping) :
    (s, t, μ) ∈ PS G (.fwd x) ↔ ∃ e, (e, s, t) ∈ G.edges ∧ μ = Mapping.bind x (.edge e) := by
  constructor
  · rintro ⟨p, ⟨e, s', t', hst, he⟩, hs, ht⟩
    cases he; simp only [Path.src, Path.tgt] at hs ht; simp at ht
    subst hs ht; exact ⟨e, hst, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨s, [(e, t)]⟩, ⟨e, s, t, he, rfl⟩, rfl, by simp [Path.tgt]⟩

theorem mem_PS_bwd (x : Option Var) (s t : ℕ) (μ : Mapping) :
    (s, t, μ) ∈ PS G (.bwd x) ↔ ∃ e, (e, t, s) ∈ G.edges ∧ μ = Mapping.bind x (.edge e) := by
  constructor
  · rintro ⟨p, ⟨e, s', t', hst, he⟩, hs, ht⟩
    cases he; simp only [Path.src, Path.tgt] at hs ht; simp at ht
    subst hs ht; exact ⟨e, hst, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨s, [(e, t)]⟩, ⟨e, t, s, he, rfl⟩, rfl, by simp [Path.tgt]⟩

theorem mem_PS_concat (π₁ π₂ : PathPattern) (s t : ℕ) (μ : Mapping) :
    (s, t, μ) ∈ PS G (.concat π₁ π₂) ↔ ∃ m μ₁ μ₂, (s, m, μ₁) ∈ PS G π₁ ∧ (m, t, μ₂) ∈ PS G π₂ ∧
      Mapping.Compat μ₁ μ₂ ∧ μ = Mapping.join μ₁ μ₂ := by
  constructor
  · rintro ⟨p, ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, hm, hc, he⟩, hs, ht⟩
    cases he
    refine ⟨p₁.tgt, μ₁, μ₂, ⟨p₁, h₁, hs, rfl⟩, ⟨p₂, h₂, hm.symm, ?_⟩, hc, rfl⟩
    rw [← ht, Path.tgt_append hm]
  · rintro ⟨m, μ₁, μ₂, ⟨p₁, h₁, hs, hm₁⟩, ⟨p₂, h₂, hm₂, ht⟩, hc, rfl⟩
    refine ⟨p₁.append p₂, ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, by rw [hm₁, hm₂], hc, rfl⟩, hs, ?_⟩
    rw [Path.tgt_append (by rw [hm₁, hm₂]), ht]

theorem mem_PS_disj (π₁ π₂ : PathPattern) (r : ℕ × ℕ × Mapping) :
    r ∈ PS G (.disj π₁ π₂) ↔ r ∈ PS G π₁ ∨ r ∈ PS G π₂ := by
  constructor
  · rintro ⟨p, h | h, hs, ht⟩
    · exact Or.inl ⟨p, h, hs, ht⟩
    · exact Or.inr ⟨p, h, hs, ht⟩
  · rintro (⟨p, h, hs, ht⟩ | ⟨p, h, hs, ht⟩)
    · exact ⟨p, Or.inl h, hs, ht⟩
    · exact ⟨p, Or.inr h, hs, ht⟩

theorem mem_PS_filter (π : PathPattern) (θ : Cond) (s t : ℕ) (μ : Mapping) :
    (s, t, μ) ∈ PS G (.filter π θ) ↔ (s, t, μ) ∈ PS G π ∧ θ.eval G μ := by
  constructor
  · rintro ⟨p, ⟨h, hθ⟩, hs, ht⟩; exact ⟨⟨p, h, hs, ht⟩, hθ⟩
  · rintro ⟨⟨p, h, hs, ht⟩, hθ⟩; exact ⟨p, ⟨h, hθ⟩, hs, ht⟩

theorem powPaths_succ_iff (π : PathPattern) (i : ℕ) (s t : ℕ) :
    (∃ p ∈ powPaths G (π.sem G) (i + 1), p.src = s ∧ p.tgt = t) ↔ RelPos (R1 G π) i s t := by
  induction i generalizing s with
  | zero =>
    constructor
    · rintro ⟨p, ⟨ps, hlen, hps, hcat⟩, hs, ht⟩
      match ps, hlen with
      | [q], _ =>
        simp only [Path.concatAll, Option.some.injEq] at hcat; subst hcat
        obtain ⟨μ, hq⟩ := hps q List.mem_cons_self
        exact ⟨μ, q, hq, hs, ht⟩
    · rintro ⟨μ, q, hq, hs, ht⟩
      exact ⟨q, ⟨[q], rfl, by simpa using ⟨μ, hq⟩, rfl⟩, hs, ht⟩
  | succ i ih =>
    constructor
    · rintro ⟨p, ⟨ps, hlen, hps, hcat⟩, hs, ht⟩
      match ps, hlen with
      | q :: r :: rs, hlen =>
        obtain ⟨p', hp', hqt, rfl⟩ := (concatAll_cons (List.cons_ne_nil r rs) p).mp hcat
        obtain ⟨μ, hq⟩ := hps q List.mem_cons_self
        refine ⟨q.tgt, ⟨μ, q, hq, hs, rfl⟩, (ih q.tgt).mp ⟨p', ⟨r :: rs, by simpa using hlen,
          fun q' hq' => hps q' (List.mem_cons_of_mem _ hq'), hp'⟩, hqt.symm, ?_⟩⟩
        rw [← ht, Path.tgt_append hqt]
    · rintro ⟨mid, ⟨μ, q, hq, hs, hm⟩, hrest⟩
      obtain ⟨p', ⟨ps, hlen, hps, hcat⟩, hs', ht'⟩ := (ih mid).mpr hrest
      have hne : ps ≠ [] := by rintro rfl; simp at hlen
      refine ⟨q.append p', ⟨q :: ps, by simp [hlen], ?_, ?_⟩, hs, ?_⟩
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact ⟨μ, hq⟩
        · exact hps q' hq'
      · exact (concatAll_cons hne _).mpr ⟨p', hcat, by rw [hm, hs'], rfl⟩
      · rw [Path.tgt_append (by rw [hm, hs']), ht']

theorem powPaths_iff (π : PathPattern) (i : ℕ) (s t : ℕ) :
    (∃ p ∈ powPaths G (π.sem G) i, p.src = s ∧ p.tgt = t) ↔ RelPow G (R1 G π) i s t := by
  cases i with
  | zero =>
    constructor
    · rintro ⟨p, ⟨n, hn, rfl⟩, hs, ht⟩
      simp only [Path.src, Path.tgt, List.getLast?_nil, Option.map_none, Option.getD_none] at hs ht
      subst hs ht; exact ⟨hn, rfl⟩
    · rintro ⟨hs, ht⟩
      exact ⟨⟨s, []⟩, ⟨s, hs, rfl⟩, rfl, ht.symm⟩
  | succ i => exact powPaths_succ_iff π i s t

theorem mem_PS_rep (π : PathPattern) (n : ℕ) (m : Option ℕ) (s t : ℕ) (μ : Mapping) :
    (s, t, μ) ∈ PS G (.rep π n m) ↔ μ = Mapping.empty ∧
      ∃ i, n ≤ i ∧ (∀ m', m = some m' → i ≤ m') ∧ RelPow G (R1 G π) i s t := by
  constructor
  · rintro ⟨p, ⟨i, hn, hm, hp, he⟩, hs, ht⟩
    exact ⟨he, i, hn, hm, (powPaths_iff π i s t).mp ⟨p, hp, hs, ht⟩⟩
  · rintro ⟨rfl, i, hn, hm, hr⟩
    obtain ⟨p, hp, hs, ht⟩ := (powPaths_iff π i s t).mpr hr
    exact ⟨p, ⟨i, hn, hm, hp, rfl⟩, hs, ht⟩

theorem PS_endpoints (hG : G.WellFormed) {π : PathPattern} {s t : ℕ} {μ : Mapping}
    (h : (s, t, μ) ∈ PS G π) : s ∈ G.nodes ∧ t ∈ G.nodes := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  exact sem_endpoints hG hp

theorem PS_dom {π : PathPattern} (hπ : π.WellFormed) {s t : ℕ} {μ : Mapping}
    (h : (s, t, μ) ∈ PS G π) (x : Var) : (μ x).isSome ↔ x ∈ π.fv := by
  obtain ⟨p, hp, -, -⟩ := h
  exact sem_dom hπ hp x

theorem PS_objIn {π : PathPattern} {s t : ℕ} {μ : Mapping} (h : (s, t, μ) ∈ PS G π) (x : Var)
    (o : Obj) (ho : μ x = some o) : ObjIn G o := by
  obtain ⟨p, hp, -, -⟩ := h
  exact sem_objIn hp x o ho

/-- `R^(i+1)` is in the transitive closure. -/
theorem relPos_iff_transGen (R : ℕ → ℕ → Prop) (s t : ℕ) :
    Relation.TransGen R s t ↔ ∃ i, RelPos R i s t := by
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact ⟨0, h⟩
    | head h _ ih => obtain ⟨i, hi⟩ := ih; exact ⟨i + 1, _, h, hi⟩
  · rintro ⟨i, hi⟩
    induction i generalizing s with
    | zero => exact .single hi
    | succ i ih => obtain ⟨mid, h1, h2⟩ := hi; exact .head h1 (ih mid h2)

theorem relPos_comp (R : ℕ → ℕ → Prop) (i j : ℕ) (s t : ℕ) :
    (∃ mid, RelPos R i s mid ∧ RelPos R j mid t) ↔ RelPos R (i + j + 1) s t := by
  induction i generalizing s with
  | zero =>
    simp only [RelPos, Nat.zero_add]
  | succ i ih =>
    constructor
    · rintro ⟨mid, ⟨a, h1, h2⟩, h3⟩
      rw [show i + 1 + j + 1 = (i + j + 1) + 1 by omega]
      exact ⟨a, h1, (ih a).mp ⟨mid, h2, h3⟩⟩
    · intro h
      rw [show i + 1 + j + 1 = (i + j + 1) + 1 by omega] at h
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨mid, h3, h4⟩ := (ih a).mpr h2
      exact ⟨mid, ⟨a, h1, h3⟩, h4⟩

/-! ### Queries -/

theorem projectOmega_apply (μ : Mapping) (Ω : List Attr) (a : Attr) :
    projectOmega G μ Ω a = if a ∈ Ω then
      (match a with
        | .var x => (μ x).map Obj.toValue
        | .prop x k => (μ x).bind (fun o => (G.propOf o k).map Value.data)) else none := rfl

theorem eval_dom : ∀ {Q : Query}, Q.WellFormed → ∀ {t}, t ∈ Q.eval G →
    ∀ a, (t a).isSome ↔ a ∈ Q.sch
  | .pat π Ω, _, t, ⟨p, μ, hp, hc, ht⟩, a => by
    subst ht
    simp only [Query.sch, List.mem_dedup, projectOmega_apply]
    by_cases ha : a ∈ Ω
    · simp only [ha, ↓reduceIte, iff_true]
      have := hc a ha
      cases a with
      | var x => obtain ⟨o, ho⟩ := this; simp [ho]
      | prop x k => obtain ⟨o, d, ho, hd⟩ := this; simp [ho, hd]
    · simp [ha]
  | .union Q₁ Q₂, hw, t, h, a => by
    rcases h with h | h
    · exact eval_dom hw.1 h a
    · rw [eval_dom hw.2.1 h a]; exact (hw.2.2 a).symm
  | .prod Q₁ Q₂, hw, t, ⟨t₁, h₁, t₂, h₂, ht⟩, a => by
    subst ht
    simp only [Query.sch, List.mem_append]
    rw [← eval_dom hw.1 h₁ a, ← eval_dom hw.2.1 h₂ a]
    cases t₁ a <;> simp
  | .diff Q₁ Q₂, hw, t, h, a => eval_dom hw.1 h.1 a
  | .proj xs Q, hw, t, ⟨t', h', ht⟩, a => by
    subst ht
    simp only [Query.sch, List.mem_dedup]
    by_cases ha : a ∈ xs
    · simp only [ha, ↓reduceIte, iff_true]; exact (eval_dom hw.1 h' a).mpr (hw.2 a ha)
    · simp [ha]
  | .sel θ Q, hw, t, h, a => eval_dom hw.1 h.1 a

theorem eval_adom : ∀ {Q : Query} {t}, t ∈ Q.eval G → ∀ a v, t a = some v → ValIn G v
  | .pat π Ω, t, ⟨p, μ, hp, hc, ht⟩, a, v, hv => by
    subst ht
    rw [projectOmega_apply] at hv
    split at hv
    · split at hv
      · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact (sem_objIn hp _ o ho).valIn
      · obtain ⟨o, -, h2⟩ := Option.bind_eq_some_iff.mp hv
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h2
        exact propOf_valIn hd
    · simp at hv
  | .union Q₁ Q₂, t, h, a, v, hv => by
    rcases h with h | h
    · exact eval_adom h a v hv
    · exact eval_adom h a v hv
  | .prod Q₁ Q₂, t, ⟨t₁, h₁, t₂, h₂, ht⟩, a, v, hv => by
    subst ht
    simp only at hv
    cases h1 : t₁ a with
    | none => rw [h1] at hv; exact eval_adom h₂ a v hv
    | some v' => rw [h1] at hv; cases hv; exact eval_adom h₁ a v h1
  | .diff Q₁ Q₂, t, h, a, v, hv => eval_adom h.1 a v hv
  | .proj xs Q, t, ⟨t', h', ht⟩, a, v, hv => by
    subst ht
    simp only at hv
    split at hv
    · exact eval_adom h' a v hv
    · simp at hv
  | .sel θ Q, t, h, a, v, hv => eval_adom h.1 a v hv

theorem sch_nodup : ∀ {Q : Query}, Q.WellFormed → Q.sch.Nodup
  | .pat π Ω, _ => List.nodup_dedup Ω
  | .union Q₁ Q₂, hw => sch_nodup (Q := Q₁) hw.1
  | .prod Q₁ Q₂, hw => by
    simp only [Query.sch]
    exact List.nodup_append.mpr ⟨sch_nodup (Q := Q₁) hw.1, sch_nodup (Q := Q₂) hw.2.1,
      fun a ha b hb hab => hw.2.2 a ha (hab ▸ hb)⟩
  | .diff Q₁ Q₂, hw => sch_nodup (Q := Q₁) hw.1
  | .proj xs Q, _ => List.nodup_dedup xs
  | .sel θ Q, hw => sch_nodup (Q := Q) hw.1

end Proof
