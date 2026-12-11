import Proof.Redundancy

/-!
# Partial results towards Proposition 3.3: the paper's modifications of the hard instances

The paper strengthens a hard instance `x' —K→ y' ⫅? ⋀ᵢ x —Lᵢ→ y` of containment by replacing
`K` with `# · K · #` and each `Lᵢ` with `Lᵢ ∪ {@ᵢ}`, for fresh letters `#` and `@ᵢ`, and claims
that "these modifications preserve all the properties needed for the containment problem to still
be ExpSpace-hard". This file defines the modifications on NFAs (`Proof.NFA.wrap`,
`Proof.NFA.addWord1`), computes their languages, proves that they preserve containment
(`Proof.contained_modified_iff`), and combines this with `Proof.isYes_delta_iff`:
for every `K` and nonempty list of `ε`-free `Lᵢ`, the instance `Proof.reduce K Ls` is a
yes-instance (for both classes of queries) iff `x' —K→ y' ⊄ ⋀ᵢ x —Lᵢ→ y`
(`Proof.isYes_reduce_iff`).
-/

namespace Problem

/-! ## Letters and states of an NFA -/

/-- The letters occurring in the transitions of an NFA. -/
def NFA.letters (A : NFA) : List ℕ := A.trans.map fun t => t.2.1

/-- The states listed by an NFA. -/
def NFA.states (A : NFA) : List ℕ :=
  A.initial ++ A.final ++ A.trans.flatMap fun t => [t.1, t.2.2]

/-- A state larger than every state of the NFA. -/
def NFA.fresh (A : NFA) : ℕ := A.states.sum + 1

theorem NFA.lt_fresh {A : NFA} {p : ℕ} (h : p ∈ A.states) : p < A.fresh :=
  Nat.lt_succ_of_le (List.le_sum_of_mem h)

theorem NFA.initial_lt_fresh {A : NFA} {p : ℕ} (h : p ∈ A.initial) : p < A.fresh :=
  NFA.lt_fresh (List.mem_append_left _ (List.mem_append_left _ h))

theorem NFA.final_lt_fresh {A : NFA} {p : ℕ} (h : p ∈ A.final) : p < A.fresh :=
  NFA.lt_fresh (List.mem_append_left _ (List.mem_append_right _ h))

theorem NFA.src_lt_fresh {A : NFA} {t : ℕ × ℕ × ℕ} (h : t ∈ A.trans) : t.1 < A.fresh :=
  NFA.lt_fresh (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, h, by simp⟩))

theorem NFA.tgt_lt_fresh {A : NFA} {t : ℕ × ℕ × ℕ} (h : t ∈ A.trans) : t.2.2 < A.fresh :=
  NFA.lt_fresh (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, h, by simp⟩))

/-! ## Runs -/

theorem NFA.Run.tgt_lt {A : NFA} {N : ℕ} (hA : ∀ t ∈ A.trans, t.2.2 < N) :
    ∀ {p w q}, p < N → A.Run p w q → q < N
  | _, [], _, hp, h => h ▸ hp
  | _, _ :: _, _, _, ⟨_, ht, hr⟩ => NFA.Run.tgt_lt hA (hA _ ht) hr

theorem NFA.Run.letters {A : NFA} : ∀ {p w q}, A.Run p w q → ∀ a ∈ w, a ∈ A.letters
  | _, [], _, _, a, ha => by simp at ha
  | _, _ :: _, _, ⟨_, ht, hr⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact List.mem_map.2 ⟨_, ht, rfl⟩
    · exact NFA.Run.letters hr a ha

theorem NFA.Accepts.letters {A : NFA} {w : List ℕ} (h : A.Accepts w) :
    ∀ a ∈ w, a ∈ A.letters := by
  obtain ⟨_, -, _, -, hr⟩ := h
  exact hr.letters

/-- A run from a state without outgoing transitions is empty. -/
theorem NFA.Run.of_no_out {A : NFA} {p : ℕ} {w : List ℕ} {q : ℕ}
    (hp : ∀ t ∈ A.trans, t.1 ≠ p) (h : A.Run p w q) : w = [] ∧ p = q := by
  cases w with
  | nil => exact ⟨rfl, h⟩
  | cons a w =>
    obtain ⟨p', ht, -⟩ := h
    exact absurd rfl (hp _ ht)

/-- Adding transitions from fresh states does not change the runs from old states. -/
theorem NFA.run_ext_iff {A B : NFA} (E : List (ℕ × ℕ × ℕ)) (hB : B.trans = E ++ A.trans)
    (hE : ∀ e ∈ E, A.fresh ≤ e.1) : ∀ {p w q}, p < A.fresh → (B.Run p w q ↔ A.Run p w q)
  | _, [], _, _ => Iff.rfl
  | p, a :: w, q, hp => by
    simp only [NFA.Run, hB, List.mem_append]
    constructor
    · rintro ⟨p', ht | ht, hr⟩
      · exact absurd (hE _ ht) (Nat.not_le.2 hp)
      · exact ⟨p', ht, (NFA.run_ext_iff E hB hE (NFA.tgt_lt_fresh ht)).1 hr⟩
    · rintro ⟨p', ht, hr⟩
      exact ⟨p', Or.inr ht, (NFA.run_ext_iff E hB hE (NFA.tgt_lt_fresh ht)).2 hr⟩

/-! ## `L ∪ {c}` -/

/-- An NFA for `L(A) ∪ {c}`, with two fresh states. -/
def NFA.addWord1 (A : NFA) (c : ℕ) : NFA :=
  ⟨A.fresh :: A.initial, (A.fresh + 1) :: A.final, (A.fresh, c, A.fresh + 1) :: A.trans⟩

theorem NFA.accepts_addWord1 (A : NFA) (c : ℕ) (w : List ℕ) :
    (A.addWord1 c).Accepts w ↔ A.Accepts w ∨ w = [c] := by
  have hext : ∀ {p w q}, p < A.fresh → ((A.addWord1 c).Run p w q ↔ A.Run p w q) :=
    NFA.run_ext_iff [(A.fresh, c, A.fresh + 1)] rfl (by simp)
  have hnot : ∀ t ∈ (A.addWord1 c).trans, t.1 ≠ A.fresh + 1 := by
    intro t ht
    simp only [NFA.addWord1, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp
    · have := NFA.src_lt_fresh ht
      omega
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    simp only [NFA.addWord1, List.mem_cons] at hp hq
    rcases hp with rfl | hp
    · cases w with
      | nil =>
        have e : A.fresh = q := hr
        subst e
        rcases hq with h | h
        · omega
        · exact absurd (NFA.final_lt_fresh h) (lt_irrefl _)
      | cons a w =>
        obtain ⟨p', ht, hr'⟩ := hr
        simp only [NFA.addWord1, List.mem_cons] at ht
        rcases ht with ht | ht
        · simp only [Prod.mk.injEq] at ht
          obtain ⟨-, rfl, rfl⟩ := ht
          obtain ⟨rfl, -⟩ := NFA.Run.of_no_out hnot hr'
          exact Or.inr rfl
        · exact absurd (NFA.src_lt_fresh ht) (lt_irrefl _)
    · have hpA : p < A.fresh := NFA.initial_lt_fresh hp
      have hr' := (hext hpA).1 hr
      rcases hq with rfl | hq
      · have := NFA.Run.tgt_lt (fun t ht => NFA.tgt_lt_fresh ht) hpA hr'
        omega
      · exact Or.inl ⟨p, hp, q, hq, hr'⟩
  · rintro (⟨p, hp, q, hq, hr⟩ | rfl)
    · exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq,
        (hext (NFA.initial_lt_fresh hp)).2 hr⟩
    · exact ⟨A.fresh, List.mem_cons_self, A.fresh + 1, List.mem_cons_self, A.fresh + 1,
        List.mem_cons_self, rfl⟩

/-! ## `h · L · h` -/

/-- An NFA for `h · L(A) · h`, with two fresh states. -/
def NFA.wrap (A : NFA) (h : ℕ) : NFA :=
  ⟨[A.fresh], [A.fresh + 1],
    (A.initial.map fun p => (A.fresh, h, p)) ++ (A.final.map fun q => (q, h, A.fresh + 1)) ++
      A.trans⟩

theorem NFA.wrap_no_out (A : NFA) (h : ℕ) : ∀ t ∈ (A.wrap h).trans, t.1 ≠ A.fresh + 1 := by
  intro t ht
  simp only [NFA.wrap, List.mem_append, List.mem_map] at ht
  rcases ht with (⟨p, -, rfl⟩ | ⟨q, hq, rfl⟩) | ht
  · simp
  · have := NFA.final_lt_fresh hq
    simp only
    omega
  · have := NFA.src_lt_fresh ht
    omega

theorem NFA.wrap_run_iff (A : NFA) (h : ℕ) : ∀ {p w}, p < A.fresh →
    ((A.wrap h).Run p w (A.fresh + 1) ↔ ∃ v, ∃ q ∈ A.final, A.Run p v q ∧ w = v ++ [h])
  | p, [], hp => by
    simp only [NFA.Run]
    constructor
    · intro e
      omega
    · rintro ⟨v, -, -, -, hv⟩
      simp at hv
  | p, a :: w, hp => by
    constructor
    · rintro ⟨p', ht, hr⟩
      simp only [NFA.wrap, List.mem_append, List.mem_map] at ht
      rcases ht with (⟨p0, -, he⟩ | ⟨q, hq, he⟩) | ht
      · simp only [Prod.mk.injEq] at he
        omega
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨rfl, -⟩ := NFA.Run.of_no_out (NFA.wrap_no_out A h) hr
        exact ⟨[], q, hq, rfl, rfl⟩
      · obtain ⟨v, q, hq, hv, rfl⟩ := (NFA.wrap_run_iff A h (NFA.tgt_lt_fresh ht)).1 hr
        exact ⟨a :: v, q, hq, ⟨p', ht, hv⟩, rfl⟩
    · rintro ⟨v, q, hq, hv, hw⟩
      cases v with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have e : p = q := hv
        subst e
        exact ⟨A.fresh + 1,
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hq, rfl⟩)), rfl⟩
      | cons b v =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨p', ht, hv'⟩ := hv
        exact ⟨p', List.mem_append_right _ ht,
          (NFA.wrap_run_iff A h (NFA.tgt_lt_fresh ht)).2 ⟨v, q, hq, hv', rfl⟩⟩

theorem NFA.accepts_wrap (A : NFA) (h : ℕ) (w : List ℕ) :
    (A.wrap h).Accepts w ↔ ∃ v, A.Accepts v ∧ w = h :: (v ++ [h]) := by
  constructor
  · rintro ⟨s, hs, t, ht, hr⟩
    simp only [NFA.wrap, List.mem_singleton] at hs ht
    subst hs
    subst ht
    cases w with
    | nil =>
      have e : A.fresh = A.fresh + 1 := hr
      omega
    | cons a w =>
      obtain ⟨p', htr, hr'⟩ := hr
      simp only [NFA.wrap, List.mem_append, List.mem_map] at htr
      rcases htr with (⟨p0, hp0, he⟩ | ⟨q, hq, he⟩) | htr
      · simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        obtain ⟨v, q, hq, hv, rfl⟩ :=
          (NFA.wrap_run_iff A h (NFA.initial_lt_fresh hp0)).1 hr'
        exact ⟨v, ⟨p0, hp0, q, hq, hv⟩, rfl⟩
      · simp only [Prod.mk.injEq] at he
        have := NFA.final_lt_fresh hq
        omega
      · exact absurd (NFA.src_lt_fresh htr) (lt_irrefl _)
  · rintro ⟨v, ⟨p, hp, q, hq, hv⟩, rfl⟩
    refine ⟨A.fresh, List.mem_singleton_self _, A.fresh + 1, List.mem_singleton_self _, p,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)), ?_⟩
    exact (NFA.wrap_run_iff A h (NFA.initial_lt_fresh hp)).2 ⟨v, q, hq, hv, rfl⟩

end Problem

namespace Proof

open Problem

/-! ## More on paths -/

theorem GraphDB.path_append {G : GraphDB} : ∀ {u : ℕ} {w₁ w₂ : List ℕ} {v : ℕ},
    G.Path u (w₁ ++ w₂) v ↔ ∃ m, G.Path u w₁ m ∧ G.Path m w₂ v
  | u, [], w₂, v => by
    constructor
    · intro h
      exact ⟨u, rfl, h⟩
    · rintro ⟨m, h1, h2⟩
      change u = m at h1
      subst h1
      exact h2
  | u, a :: w₁, w₂, v => by
    simp only [List.cons_append, GraphDB.Path]
    constructor
    · rintro ⟨u', he, hp⟩
      obtain ⟨m, h1, h2⟩ := GraphDB.path_append.1 hp
      exact ⟨m, ⟨u', he, h1⟩, h2⟩
    · rintro ⟨m, ⟨u', he, h1⟩, h2⟩
      exact ⟨u', he, GraphDB.path_append.2 ⟨m, h1, h2⟩⟩

/-- A path whose letters all satisfy `P` is a path of the database restricted to the edges whose
label satisfies `P`. -/
theorem GraphDB.Path.filter {G : GraphDB} (P : ℕ → Prop) [DecidablePred P] :
    ∀ {u w v}, G.Path u w v → (∀ a ∈ w, P a) →
      GraphDB.Path ⟨G.nodes, G.edges.filter fun e => P e.2.1⟩ u w v
  | _, [], _, h, _ => h
  | _, a :: _, _, ⟨u', he, hp⟩, hP =>
    ⟨u', Finset.mem_filter.2 ⟨he, hP a List.mem_cons_self⟩,
      GraphDB.Path.filter P hp fun b hb => hP b (List.mem_cons_of_mem _ hb)⟩

/-! ## The modifications preserve containment -/

theorem mem_vars_gamma2 {Ls : List NFA} {z : ℕ} (hz : z ∈ (gamma2 Ls).vars) :
    Ls ≠ [] ∧ (z = 2 ∨ z = 3) := by
  rcases hz with hz | ⟨a, ha, hz⟩
  · simp [gamma2] at hz
  · simp only [gamma2, List.mem_map] at ha
    obtain ⟨L, hL, rfl⟩ := ha
    exact ⟨List.ne_nil_of_mem hL, by simpa [eq_comm] using hz⟩

theorem contained_modified_iff (K : NFA) (Ls : List NFA) (hash : ℕ) (at_ : ℕ → ℕ)
    (hK : hash ∉ K.letters) (hL : ∀ L ∈ Ls, hash ∉ L.letters)
    (hatK : ∀ i, at_ i ∉ K.letters) (hath : ∀ i, at_ i ≠ hash) :
    UCRPQ.Contained [gamma1 (K.wrap hash)] [gamma2 (Ls.mapIdx fun i L => L.addWord1 (at_ i))] ↔
      UCRPQ.Contained [gamma1 K] [gamma2 Ls] := by
  constructor
  · intro hcont G hG u hu
    rw [satisfies_singleton] at hu ⊢
    obtain ⟨f, hfv, rfl, hfa⟩ := hu
    obtain ⟨wK, hwK, hpK⟩ := hfa ⟨0, K, 1⟩ (by simp [gamma1])
    simp only at hwK hpK
    have hf0 : f 0 ∈ G.nodes := hfv 0 (Or.inr ⟨⟨0, K, 1⟩, by simp [gamma1], Or.inl rfl⟩)
    have hf1 : f 1 ∈ G.nodes := hfv 1 (Or.inr ⟨⟨0, K, 1⟩, by simp [gamma1], Or.inr rfl⟩)
    let N := G.nodes.sup id + 1
    have hN : ∀ v ∈ G.nodes, v < N := fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
    let E'' := G.edges.filter fun e => e.2.1 ∈ K.letters
    let gad : Finset (ℕ × ℕ × ℕ) := {(N, hash, f 0), (f 1, hash, N + 1)}
    let G3 : GraphDB := ⟨G.nodes ∪ {N, N + 1}, E'' ∪ gad⟩
    have hG3 : G3.WellFormed := by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨h1, h2⟩ := hG e (Finset.mem_filter.1 he).1
        exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
      · simp only [gad, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · simp [G3, hf0]
        · simp [G3, hf1]
    -- the new `γ₁` holds on `G3`
    have hsat : (gamma1 (K.wrap hash)).Satisfies G3 [] := by
      refine ⟨fun x => if x = 0 then N else N + 1, ?_, by simp [gamma1], ?_⟩
      · intro z _
        dsimp only
        split <;> simp [G3]
      · intro a ha
        simp only [gamma1, List.mem_singleton] at ha
        subst ha
        refine ⟨hash :: (wK ++ [hash]), (NFA.accepts_wrap K hash _).2 ⟨wK, hwK, rfl⟩, ?_⟩
        simp only [one_ne_zero, ite_true, ite_false]
        refine ⟨f 0, Finset.mem_union_right _ (by simp [gad]), ?_⟩
        refine GraphDB.path_append.2 ⟨f 1, ?_, ⟨N + 1,
          Finset.mem_union_right _ (by simp [gad]), rfl⟩⟩
        exact GraphDB.Path.mono Finset.subset_union_left
          (GraphDB.Path.filter (fun a => a ∈ K.letters) hpK (hwK.letters))
    obtain ⟨g, hgv, -, hga⟩ :=
      satisfies_singleton.1 (hcont G3 hG3 [] (satisfies_singleton.2 hsat))
    -- paths of `G3` avoiding `hash`
    have hback : ∀ {p w q}, hash ∉ w → G3.Path p w q →
        (p ∈ G.nodes ∧ G.Path p w q) ∨ (w = [] ∧ p = q) := by
      intro p w
      induction w generalizing p with
      | nil => intro q _ h; exact Or.inr ⟨rfl, h⟩
      | cons d w ih =>
        rintro q hw ⟨p', he, hp'⟩
        rcases Finset.mem_union.1 he with he | he
        · have he' := (Finset.mem_filter.1 he).1
          have hw' : hash ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
          rcases ih hw' hp' with ⟨-, hp''⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨(hG _ he').1, p', he', hp''⟩
          · exact Or.inl ⟨(hG _ he').1, p', he', rfl⟩
        · simp only [gad, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
          rcases he with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact absurd List.mem_cons_self hw
    -- each atom of the new `γ₂` is witnessed by a word of the old language
    have hL' := hL
    have hatom : ∀ L ∈ Ls, ∃ w, L.Accepts w ∧
        ((g 2 ∈ G.nodes ∧ G.Path (g 2) w (g 3)) ∨ (w = [] ∧ g 2 = g 3)) := by
      intro L hL
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hL
      obtain ⟨w, hw, hp⟩ := hga ⟨2, Ls[i].addWord1 (at_ i), 3⟩ (by
        simp only [gamma2, List.mem_map]
        exact ⟨_, List.mem_mapIdx.2 ⟨i, hi, rfl⟩, rfl⟩)
      simp only at hw hp
      rcases (NFA.accepts_addWord1 _ _ _).1 hw with hw | rfl
      · exact ⟨w, hw, hback (fun h => hL' _ hL (hw.letters _ h)) hp⟩
      · exfalso
        obtain ⟨p', he, -⟩ := hp
        rcases Finset.mem_union.1 he with he | he
        · exact hatK i (Finset.mem_filter.1 he).2
        · simp only [gad, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
          rcases he with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact hath i h
    by_cases h2 : g 2 ∈ G.nodes
    · have hpath : ∀ L ∈ Ls, ∃ w, L.Accepts w ∧ G.Path (g 2) w (g 3) := by
        intro L hL
        obtain ⟨w, hw, ⟨-, hp⟩ | ⟨rfl, he⟩⟩ := hatom L hL
        · exact ⟨w, hw, hp⟩
        · exact ⟨[], hw, he⟩
      refine ⟨g, ?_, by simp [gamma1, gamma2], ?_⟩
      · intro z hz
        obtain ⟨hne, hz⟩ := mem_vars_gamma2 hz
        obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil Ls hne
        obtain ⟨w, -, hp⟩ := hpath L hL
        rcases hz with rfl | rfl
        · exact h2
        · exact GraphDB.Path.mem_nodes hG h2 hp
      · intro a ha
        simp only [gamma2, List.mem_map] at ha
        obtain ⟨L, hL, rfl⟩ := ha
        exact hpath L hL
    · refine ⟨fun _ => f 0, fun _ _ => hf0, by simp [gamma1, gamma2], ?_⟩
      intro a ha
      simp only [gamma2, List.mem_map] at ha
      obtain ⟨L, hL, rfl⟩ := ha
      obtain ⟨w, hw, ⟨h2', -⟩ | ⟨rfl, -⟩⟩ := hatom L hL
      · exact absurd h2' h2
      · exact ⟨[], hw, rfl⟩
  · intro hcont G hG u hu
    rw [satisfies_singleton] at hu ⊢
    obtain ⟨f, hfv, rfl, hfa⟩ := hu
    obtain ⟨w, hw, hp⟩ := hfa ⟨0, K.wrap hash, 1⟩ (by simp [gamma1])
    simp only at hw hp
    obtain ⟨v, hv, rfl⟩ := (NFA.accepts_wrap K hash w).1 hw
    obtain ⟨m₁, he₁, hp₁⟩ := hp
    obtain ⟨m₂, hp₂, -⟩ := GraphDB.path_append.1 hp₁
    have hm₁ : m₁ ∈ G.nodes := (hG _ he₁).2
    have hm₂ : m₂ ∈ G.nodes := GraphDB.Path.mem_nodes hG hm₁ hp₂
    have h1 : (gamma1 K).Satisfies G [] := by
      refine ⟨fun x => if x = 0 then m₁ else m₂, fun z _ => by dsimp only; split <;> assumption,
        by simp [gamma1], ?_⟩
      intro a ha
      simp only [gamma1, List.mem_singleton] at ha
      subst ha
      exact ⟨v, hv, by simpa using hp₂⟩
    obtain ⟨g, hgv, -, hga⟩ :=
      satisfies_singleton.1 (hcont G hG [] (satisfies_singleton.2 h1))
    refine ⟨g, ?_, by simp [gamma1, gamma2], ?_⟩
    · intro z hz
      obtain ⟨hne, hz⟩ := mem_vars_gamma2 hz
      have hne' : Ls ≠ [] := by simpa using hne
      obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil Ls hne'
      exact hgv z (Or.inr ⟨⟨2, L, 3⟩, by simp [gamma2, hL], by rcases hz with rfl | rfl <;> simp⟩)
    · intro a ha
      simp only [gamma2, List.mem_map] at ha
      obtain ⟨L', hL', rfl⟩ := ha
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hL'
      obtain ⟨w, hw, hp⟩ := hga ⟨2, Ls[i], 3⟩ (by simp [gamma2])
      exact ⟨w, (NFA.accepts_addWord1 _ _ _).2 (Or.inl hw), hp⟩

/-! ## The complete reduction of the paper, from containment to non-redundancy -/

/-- A letter larger than all letters of `K` and of the `Lᵢ`. -/
def letterBound (K : NFA) (Ls : List NFA) : ℕ := (K.letters ++ Ls.flatMap NFA.letters).sum + 1

/-- The instance `δ` of the paper, built from `K` and the `Lᵢ` with `# = letterBound K Ls` and
`@ᵢ = # + 1 + i`. -/
def reduce (K : NFA) (Ls : List NFA) : Instance :=
  [delta (K.wrap (letterBound K Ls))
    (Ls.mapIdx fun i L => L.addWord1 (letterBound K Ls + 1 + i))]

theorem lt_letterBound_K {K : NFA} {Ls : List NFA} {a : ℕ} (h : a ∈ K.letters) :
    a < letterBound K Ls :=
  Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_append_left _ h))

theorem lt_letterBound_L {K : NFA} {Ls : List NFA} {L : NFA} (hL : L ∈ Ls) {a : ℕ}
    (h : a ∈ L.letters) : a < letterBound K Ls :=
  Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_append_right _ (List.mem_flatMap.2 ⟨L, hL, h⟩)))

/-- **The paper's reduction, checked**: for every NFA `K` and every nonempty list of NFAs `Lᵢ`
not accepting the empty word, `reduce K Ls` is a yes-instance of non-redundancy (for CRPQs and for
UCRPQs) iff `x' —K→ y' ⊄ ⋀ᵢ x —Lᵢ→ y`. -/
theorem isYes_reduce_iff (q : QueryClass) (K : NFA) (Ls : List NFA) (hLs : Ls ≠ [])
    (hε : ∀ L ∈ Ls, ¬ L.Accepts []) :
    IsYes q (reduce K Ls) ↔ ¬ UCRPQ.Contained [gamma1 K] [gamma2 Ls] := by
  set m := letterBound K Ls with hm
  rw [reduce, ← hm, isYes_delta_iff q _ _ (by simpa using hLs) ?hK (fun i => m + 1 + i) ?hc
    ?hsep ?hε, contained_modified_iff K Ls m (fun i => m + 1 + i)
    (fun h => lt_irrefl _ (lt_letterBound_K h))
    (fun L hL h => lt_irrefl _ (lt_letterBound_L hL h))
    (fun i h => by have := lt_letterBound_K (Ls := Ls) h; omega)
    (fun i => by omega)]
  case hK =>
    intro w hw
    obtain ⟨v, -, rfl⟩ := (NFA.accepts_wrap K m w).1 hw
    simp
  case hc =>
    intro i hi
    rw [List.getElem_mapIdx, NFA.accepts_addWord1]
    exact Or.inr rfl
  case hsep =>
    intro i j hi hj hij h
    rw [List.getElem_mapIdx, NFA.accepts_addWord1] at h
    rcases h with h | h
    · have := lt_letterBound_L (K := K) (List.getElem_mem (by simpa using hj))
        (h.letters _ List.mem_cons_self)
      omega
    · simp only [List.cons.injEq, and_true] at h
      omega
  case hε =>
    intro L hL h
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hL
    rcases (NFA.accepts_addWord1 _ _ _).1 h with h | h
    · exact hε _ (List.getElem_mem hi) h
    · simp at h

end Proof
