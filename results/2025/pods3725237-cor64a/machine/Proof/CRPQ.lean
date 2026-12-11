import Proof.Regex

/-!
# From the "common factor" problem to CRPQ / UCRPQ minimization

Given regular expressions `K` and `L₁, …, Lₚ` over an alphabet `A₀`, and a fresh letter `♯`,
the CRPQ `Q = (0 —K→ 1) ∧ ⋀ⱼ (2 —Lⱼ + ♯→ 3)` (a disjoint conjunction, of path-width 1) is
equivalent to a (U)CRPQ with at most one atom per disjunct iff every word of `K` has a factor
lying in every `Lⱼ` (provided `ε ∉ K` and `p ≥ 1`).
-/

namespace ProofCRPQ

open Problem ProofRegex RegularExpression

/-- Every word of `K` has a factor lying in all the languages of `Ls`. -/
def CF (K : RE) (Ls : List RE) : Prop :=
  ∀ u ∈ K.matches', ∃ v₁ x v₂, u = v₁ ++ x ++ v₂ ∧ ∀ L ∈ Ls, x ∈ L.matches'

/-- The query `(0 —K→ 1) ∧ ⋀ⱼ (2 —Lⱼ + ♯→ 3)`. -/
def theQuery (sharp : ℕ) (K : RE) (Ls : List RE) : CRPQ :=
  ⟨[], (0, K, 1) :: Ls.map (fun L => (2, RegularExpression.plus L (RegularExpression.char sharp), 3))⟩

/-- The instance: alphabet `A₀ ∪ {♯}`, the query above, bound `1`. -/
def theInstance (A0 : Finset ℕ) (sharp : ℕ) (K : RE) (Ls : List RE) : Instance :=
  ⟨insert sharp A0, [theQuery sharp K Ls], 1⟩

/-! ### Paths -/

theorem hasPath_append {E : Finset (ℕ × ℕ × ℕ)} :
    ∀ {p q : ℕ} (w₁ w₂ : List ℕ), HasPath E p (w₁ ++ w₂) q ↔
      ∃ r, HasPath E p w₁ r ∧ HasPath E r w₂ q
  | p, q, [], w₂ => by simp [HasPath]
  | p, q, a :: w₁, w₂ => by
      simp only [List.cons_append, HasPath]
      constructor
      · rintro ⟨r, hr, h⟩
        obtain ⟨s, h1, h2⟩ := (hasPath_append w₁ w₂).1 h
        exact ⟨s, ⟨r, hr, h1⟩, h2⟩
      · rintro ⟨s, ⟨r, hr, h1⟩, h2⟩
        exact ⟨r, hr, (hasPath_append w₁ w₂).2 ⟨s, h1, h2⟩⟩

theorem hasPath_mem_nodes {G : GraphDB} {A : Finset ℕ} (hG : G.IsOver A) :
    ∀ {p q : ℕ} (w : List ℕ), p ∈ G.nodes → HasPath G.edges p w q → q ∈ G.nodes
  | p, q, [], hp, h => by simp [HasPath] at h; subst h; exact hp
  | p, q, a :: w, _, h => by
      obtain ⟨r, hr, h⟩ := h
      exact hasPath_mem_nodes hG w (hG _ hr).2.2 h

theorem hasPath_mono {E E' : Finset (ℕ × ℕ × ℕ)} (hE : E ⊆ E') :
    ∀ {p q : ℕ} (w : List ℕ), HasPath E p w q → HasPath E' p w q
  | p, q, [], h => h
  | p, q, a :: w, h => by
      obtain ⟨r, hr, h⟩ := h
      exact ⟨r, hE hr, hasPath_mono hE w h⟩

theorem hasPath_letters {E : Finset (ℕ × ℕ × ℕ)} {A : Finset ℕ} (hE : ∀ e ∈ E, e.2.1 ∈ A) :
    ∀ {p q : ℕ} (w : List ℕ), HasPath E p w q → ∀ a ∈ w, a ∈ A
  | p, q, [], _ => by simp
  | p, q, b :: w, h => by
      obtain ⟨r, hr, h⟩ := h
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hE _ hr
      · exact hasPath_letters hE w h a ha

/-- Edges of the path labelled by `u`, on the nodes `0, …, |u|`. -/
def pathEdges (u : List ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((List.range u.length).map (fun i => (i, u.getD i 0, i + 1))).toFinset

theorem mem_pathEdges {u : List ℕ} {e : ℕ × ℕ × ℕ} :
    e ∈ pathEdges u ↔ e.1 < u.length ∧ e.2.1 = u.getD e.1 0 ∧ e.2.2 = e.1 + 1 := by
  obtain ⟨a, b, c⟩ := e
  simp only [pathEdges, List.mem_toFinset, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl, rfl⟩
    exact ⟨hi, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, h1, rfl, h2.symm, h3.symm⟩

theorem take_drop_succ {u : List ℕ} {p : ℕ} (hp : p < u.length) (n : ℕ) :
    (u.drop p).take (n + 1) = u.getD p 0 :: (u.drop (p + 1)).take n := by
  rw [List.drop_eq_getElem_cons hp, List.take_succ_cons]
  simp [List.getElem?_eq_getElem hp]

theorem hasPath_pathEdges_of (u : List ℕ) :
    ∀ (w : List ℕ) (p : ℕ), p + w.length ≤ u.length → w = (u.drop p).take w.length →
      HasPath (pathEdges u) p w (p + w.length)
  | [], p, _, _ => by simp [HasPath]
  | a :: w, p, hl, hw => by
      simp only [List.length_cons] at hl hw
      have hp : p < u.length := by omega
      rw [take_drop_succ hp] at hw
      simp only [List.cons.injEq] at hw
      refine ⟨p + 1, ?_, ?_⟩
      · rw [mem_pathEdges]
        exact ⟨hp, hw.1, rfl⟩
      · have := hasPath_pathEdges_of u w (p + 1) (by omega) hw.2
        rwa [show p + (a :: w).length = p + 1 + w.length by simp; omega]

theorem hasPath_pathEdges_full (u : List ℕ) : HasPath (pathEdges u) 0 u u.length := by
  simpa using hasPath_pathEdges_of u u 0 (by simp) (by simp)

/-- Paths in an edge set where every edge goes from `a` to `a + 1`. -/
theorem hasPath_succ_target {E : Finset (ℕ × ℕ × ℕ)} (hE : ∀ e ∈ E, e.2.2 = e.1 + 1) :
    ∀ {p q : ℕ} (w : List ℕ), HasPath E p w q → q = p + w.length
  | p, q, [], h => by simp [HasPath] at h; simp [h]
  | p, q, a :: w, h => by
      obtain ⟨r, hr, h⟩ := h
      have h1 := hE _ hr
      have h2 := hasPath_succ_target hE w h
      simp at h1 h2 ⊢
      omega

theorem pathEdges_succ (u : List ℕ) : ∀ e ∈ pathEdges u, e.2.2 = e.1 + 1 :=
  fun _ he => (mem_pathEdges.1 he).2.2

theorem hasPath_pathEdges_inv (u : List ℕ) :
    ∀ {p q : ℕ} (w : List ℕ), HasPath (pathEdges u) p w q →
      w = [] ∨ (p + w.length ≤ u.length ∧ w = (u.drop p).take w.length)
  | p, q, [], _ => Or.inl rfl
  | p, q, a :: w, h => by
      obtain ⟨r, hr, h⟩ := h
      have ih := hasPath_pathEdges_inv u w h
      rw [mem_pathEdges] at hr
      obtain ⟨hp, ha, hr⟩ := hr
      simp only at hp ha hr
      subst hr
      right
      rcases ih with rfl | ⟨hl, hw⟩
      · refine ⟨by simp; omega, ?_⟩
        rw [show ([a] : List ℕ).length = 0 + 1 from rfl, take_drop_succ hp, ha]
        rfl
      · refine ⟨by simp; omega, ?_⟩
        rw [List.length_cons, take_drop_succ hp, ← ha, ← hw]

theorem infix_of_take_drop {u w : List ℕ} {p : ℕ} (h : w = (u.drop p).take w.length) :
    w <:+: u := by
  rw [h]
  exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

/-- The path database of a word. -/
def pathDB (u : List ℕ) : GraphDB := ⟨Finset.range (u.length + 1), pathEdges u⟩

theorem pathDB_isOver {A : Finset ℕ} {u : List ℕ} (hu : ∀ a ∈ u, a ∈ A) : (pathDB u).IsOver A := by
  intro e he
  rw [pathDB, mem_pathEdges] at *
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨by simp [pathDB]; omega, ?_, by simp [pathDB]; omega⟩
  rw [h2, List.getD_eq_getElem _ _ h1]
  exact hu _ (List.getElem_mem _)

/-- The database `D`: the path labelled `u`, plus a disjoint edge `P —♯→ P + 1`. -/
def theD (sharp : ℕ) (u : List ℕ) : GraphDB :=
  ⟨Finset.range (u.length + 3), pathEdges u ∪ {(u.length + 1, sharp, u.length + 2)}⟩

theorem theD_succ (sharp : ℕ) (u : List ℕ) : ∀ e ∈ (theD sharp u).edges, e.2.2 = e.1 + 1 := by
  intro e he
  simp only [theD, Finset.mem_union, Finset.mem_singleton] at he
  rcases he with he | rfl
  · exact pathEdges_succ u e he
  · rfl

theorem hasPath_theD_inv (sharp : ℕ) (u : List ℕ) :
    ∀ {p q : ℕ} (w : List ℕ), HasPath (theD sharp u).edges p w q →
      w = [] ∨ (p = u.length + 1 ∧ w = [sharp]) ∨
        (p + w.length ≤ u.length ∧ w = (u.drop p).take w.length)
  | p, q, [], _ => Or.inl rfl
  | p, q, a :: w, h => by
      obtain ⟨r, hr, h⟩ := h
      have ih := hasPath_theD_inv sharp u w h
      simp only [theD, Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with hr | hr
      · rw [mem_pathEdges] at hr
        obtain ⟨hp, ha, hr⟩ := hr
        simp only at hp ha hr
        subst hr
        right; right
        rcases ih with rfl | ⟨h1, -⟩ | ⟨hl, hw⟩
        · refine ⟨by simp; omega, ?_⟩
          rw [show ([a] : List ℕ).length = 0 + 1 from rfl, take_drop_succ hp, ha]
          rfl
        · omega
        · refine ⟨by simp; omega, ?_⟩
          rw [List.length_cons, take_drop_succ hp, ← ha, ← hw]
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨hp, ha, hr⟩ := hr
        subst hp hr
        right; left
        refine ⟨rfl, ?_⟩
        rw [ha]
        rcases ih with rfl | ⟨h1, -⟩ | ⟨hl, -⟩
        · rfl
        · omega
        · cases w with
          | nil => rfl
          | cons b w => simp at hl <;> omega

/-! ### Variables of CRPQs -/

theorem mem_vars {γ : CRPQ} {x : ℕ} :
    x ∈ γ.vars ↔ x ∈ γ.outputs ∨ ∃ a ∈ γ.atoms, x = a.1 ∨ x = a.2.2 := by
  simp only [CRPQ.vars, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]

theorem vars_theQuery {sharp : ℕ} {K : RE} {Ls : List RE} (hne : Ls ≠ []) (x : ℕ) :
    x ∈ (theQuery sharp K Ls).vars ↔ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rw [mem_vars]
  simp only [theQuery, List.not_mem_nil, List.mem_cons, List.mem_map, false_or]
  obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil Ls hne
  constructor
  · rintro ⟨a, rfl | ⟨L', _, rfl⟩, h | h⟩ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨_, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨_, Or.inr ⟨L, hL, rfl⟩, Or.inl rfl⟩
    · exact ⟨_, Or.inr ⟨L, hL, rfl⟩, Or.inr rfl⟩

theorem pathWidth_theQuery {sharp : ℕ} {K : RE} {Ls : List RE} (hne : Ls ≠ []) :
    (theQuery sharp K Ls).PathWidthAtMost 1 := by
  refine ⟨[{0, 1}, {2, 3}], ?_, ?_, ?_, ?_⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · refine ⟨?_, by decide⟩
      intro x hx
      rw [vars_theQuery hne]
      simp at hx; omega
    · refine ⟨?_, by decide⟩
      intro x hx
      rw [vars_theQuery hne]
      simp at hx; omega
  · intro v hv
    rw [vars_theQuery hne] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  · intro e he
    simp only [CRPQ.edges, theQuery, List.map_cons, List.map_map, List.mem_cons, List.mem_map,
      Function.comp] at he
    rcases he with rfl | ⟨L, _, rfl⟩ <;> simp
  · intro v i j k hij hjk hk hi hk'
    simp only [List.length_cons, List.length_nil] at hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · have : i = 0 := by omega
      have : j = 0 := by omega
      subst_vars; exact hi
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · have : i = 0 := by omega
        subst this
        simp at hi hk'
        omega
      · exact hk'

/-! ### The equivalence -/

section Main

variable {A0 : Finset ℕ} {sharp : ℕ} {K : RE} {Ls : List RE}

theorem inputOK_theInstance (hs : sharp ∉ A0) (hK : RegexOver A0 K)
    (hLs : ∀ L ∈ Ls, RegexOver A0 L) (hne : Ls ≠ []) :
    InputOK (theInstance A0 sharp K Ls) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ
    simp only [theInstance, List.mem_cons, List.not_mem_nil, or_false] at hγ
    subst hγ
    refine ⟨?_, pathWidth_theQuery hne⟩
    intro a ha
    simp only [theQuery, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨L, hL, rfl⟩
    · exact regexOver_mono (Finset.subset_insert _ _) K hK
    · exact ⟨regexOver_mono (Finset.subset_insert _ _) L (hLs L hL), Finset.mem_insert_self _ _⟩
  · intro γ hγ γ' hγ'
    simp only [theInstance, List.mem_cons, List.not_mem_nil, or_false] at hγ hγ'
    subst hγ hγ'; rfl

/-- The single-atom query `0 —K→ 1`. -/
def oneAtom (K : RE) : CRPQ := ⟨[], [(0, K, 1)]⟩

theorem equiv_oneAtom (hcf : CF K Ls) :
    UCRPQ.Equiv (insert sharp A0) [theQuery sharp K Ls] [oneAtom K] := by
  constructor
  · intro G _ u hu
    obtain ⟨γ, hγ, f, hf1, hf2, hf3⟩ := hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    subst hγ
    refine ⟨oneAtom K, by simp, f, ?_, hf2, ?_⟩
    · intro x hx
      apply hf1
      rw [mem_vars] at hx ⊢
      simp only [oneAtom, theQuery, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left] at hx ⊢
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨_, Or.inl rfl, h⟩
    · intro a ha
      simp only [oneAtom, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact hf3 _ (by simp [theQuery])
  · intro G hG u hu
    obtain ⟨γ, hγ, f, hf1, hf2, hf3⟩ := hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    subst hγ
    obtain ⟨w, hw, hpath⟩ := hf3 (0, K, 1) (by simp [oneAtom])
    obtain ⟨v₁, x, v₂, rfl, hx⟩ := hcf w hw
    simp only at hpath
    rw [hasPath_append, ] at hpath
    obtain ⟨r2, hp12, hp3⟩ := hpath
    rw [hasPath_append] at hp12
    obtain ⟨r1, hp1, hp2⟩ := hp12
    have h0 : f 0 ∈ G.nodes := hf1 0 (by rw [mem_vars]; simp [oneAtom])
    have hr1 : r1 ∈ G.nodes := hasPath_mem_nodes hG v₁ h0 hp1
    have hr2 : r2 ∈ G.nodes := hasPath_mem_nodes hG x hr1 hp2
    let f' : ℕ → ℕ := fun v => if v = 2 then r1 else if v = 3 then r2 else f v
    refine ⟨theQuery sharp K Ls, by simp, f', ?_, ?_, ?_⟩
    · intro v hv
      by_cases h2 : v = 2
      · simp [f', h2, hr1]
      by_cases h3 : v = 3
      · simp [f', h3, hr2]
      simp only [f', h2, h3, ite_false]
      apply hf1
      rw [mem_vars] at hv ⊢
      simp only [theQuery, List.not_mem_nil, List.mem_cons, List.mem_map, false_or] at hv
      obtain ⟨a, ha, hva⟩ := hv
      rcases ha with rfl | ⟨L, _, rfl⟩
      · exact Or.inr ⟨(0, K, 1), by simp [oneAtom], hva⟩
      · simp at hva; omega
    · simpa [theQuery, oneAtom] using hf2
    · intro a ha
      simp only [theQuery, List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨L, hL, rfl⟩
      · refine ⟨v₁ ++ x ++ v₂, hw, ?_⟩
        simp only [f', show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
          show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, ite_false]
        exact (hasPath_append _ _).2 ⟨r2, (hasPath_append _ _).2 ⟨r1, hp1, hp2⟩, hp3⟩
      · refine ⟨x, ?_, ?_⟩
        · exact (mem_plus _ _ _).2 (Or.inl (hx L hL))
        · simpa [f'] using hp2

theorem candidate_oneAtom (hK : RegexOver A0 K) :
    Candidate (theInstance A0 sharp K Ls) [oneAtom K] := by
  refine ⟨fun _ h1 _ h2 => by simp at h1 h2; subst h1 h2; rfl, ?_⟩
  intro δ hδ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
  subst hδ
  refine ⟨?_, by simp [oneAtom, CRPQ.numAtoms, theInstance], ?_⟩
  · intro a ha
    simp only [oneAtom, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact regexOver_mono (Finset.subset_insert _ _) K hK
  · intro γ hγ
    simp only [theInstance, List.mem_cons, List.not_mem_nil, or_false] at hγ
    subst hγ; rfl

theorem not_satisfies_empty (hne : Ls ≠ []) :
    ¬ (theQuery sharp K Ls).Satisfies ⟨∅, ∅⟩ [] := by
  rintro ⟨f, hf, -, -⟩
  have := hf 0 (by rw [vars_theQuery hne]; simp)
  simp at this

/-- The converse direction: an equivalent (U)CRPQ with at most one atom per disjunct forces the
common-factor property. -/
theorem cf_of_equiv (hs : sharp ∉ A0) (hK : RegexOver A0 K) (hε : [] ∉ K.matches')
    (hne : Ls ≠ []) {Δ : UCRPQ} (hΔ : Candidate (theInstance A0 sharp K Ls) Δ)
    (heq : UCRPQ.Equiv (insert sharp A0) [theQuery sharp K Ls] Δ) : CF K Ls := by
  intro u hu
  have huA : ∀ a ∈ u, a ∈ A0 := letters_of_over K hK u hu
  -- the database `D`
  have hDover : (theD sharp u).IsOver (insert sharp A0) := by
    intro e he
    simp only [theD, Finset.mem_union, Finset.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨h1, h2, h3⟩ := mem_pathEdges.1 he
      refine ⟨by simp [theD]; omega, ?_, by simp [theD]; omega⟩
      rw [h2, List.getD_eq_getElem _ _ h1]
      exact Finset.mem_insert_of_mem (huA _ (List.getElem_mem _))
    · simp [theD]
  have hDsat : UCRPQ.Satisfies [theQuery sharp K Ls] (theD sharp u) [] := by
    let f : ℕ → ℕ := fun v => if v = 0 then 0 else if v = 1 then u.length else
      if v = 2 then u.length + 1 else u.length + 2
    refine ⟨theQuery sharp K Ls, by simp, f, ?_, rfl, ?_⟩
    · intro v hv
      rw [vars_theQuery hne] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [f, theD]
    · intro a ha
      simp only [theQuery, List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨L, hL, rfl⟩
      · refine ⟨u, hu, ?_⟩
        simp only [f, ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
        exact hasPath_mono Finset.subset_union_left u (hasPath_pathEdges_full u)
      · refine ⟨[sharp], (mem_plus _ _ _).2 (Or.inr ((mem_char _ _).2 rfl)), ?_⟩
        refine ⟨u.length + 2, ?_, rfl⟩
        simp [f, theD]
  obtain ⟨ζ, hζ, g, hg1, hg2, hg3⟩ := heq.1 _ hDover _ hDsat
  obtain ⟨_, hζ2⟩ := hΔ
  obtain ⟨hζover, hζat, hζar⟩ := hζ2 ζ hζ
  have hout : ζ.outputs = [] := by
    have := hζar (theQuery sharp K Ls) (by simp [theInstance])
    simpa [CRPQ.arity, theQuery] using this
  -- ζ has at most one atom
  rcases hatoms : ζ.atoms with _ | ⟨⟨x', r, y'⟩, rest⟩
  · -- no atom: ζ holds on the empty database
    exfalso
    have hsat : UCRPQ.Satisfies Δ ⟨∅, ∅⟩ [] := by
      refine ⟨ζ, hζ, fun _ => 0, ?_, by simp [hout], ?_⟩
      · intro v hv
        rw [mem_vars, hout, hatoms] at hv
        simp at hv
      · intro a ha; rw [hatoms] at ha; simp at ha
    obtain ⟨γ, hγ, hγs⟩ := heq.2 _ (by intro e he; simp at he) _ hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    subst hγ
    exact not_satisfies_empty hne hγs
  have hrest : rest = [] := by
    have : ζ.numAtoms ≤ 1 := hζat
    simp only [CRPQ.numAtoms, hatoms, List.length_cons] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hrest
  obtain ⟨m', hm', hpath⟩ := hg3 (x', r, y') (by simp [hatoms])
  simp only at hpath
  have hlen := hasPath_succ_target (theD_succ sharp u) m' hpath
  by_cases hxy : x' = y'
  · -- a self-loop: the label is empty, so ζ holds on a single node
    exfalso
    subst hxy
    have hm0 : m' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hm0
    have hsat : UCRPQ.Satisfies Δ ⟨{0}, ∅⟩ [] := by
      refine ⟨ζ, hζ, fun _ => 0, ?_, by simp [hout], ?_⟩
      · intro v _; simp
      · intro a ha
        rw [hatoms] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact ⟨[], hm', rfl⟩
    obtain ⟨γ, hγ, f, hf1, -, hf3⟩ := heq.2 _ (by intro e he; simp at he) _ hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    subst hγ
    obtain ⟨w, hw, hwp⟩ := hf3 (0, K, 1) (by simp [theQuery])
    cases w with
    | nil => exact hε hw
    | cons b w => obtain ⟨_, he, _⟩ := hwp; simp at he
  · -- a proper atom: the path database of `m'` satisfies ζ, hence the query
    have hm'A : ∀ a ∈ m', a ∈ insert sharp A0 := letters_of_over r (hζover (x', r, y') (by rw [hatoms]; simp)) m' hm'
    have hsat : UCRPQ.Satisfies Δ (pathDB m') [] := by
      let g' : ℕ → ℕ := fun v => if v = y' then m'.length else 0
      refine ⟨ζ, hζ, g', ?_, by simp [hout], ?_⟩
      · intro v _
        simp only [g', pathDB, Finset.mem_range]
        split_ifs <;> omega
      · intro a ha
        rw [hatoms] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        refine ⟨m', hm', ?_⟩
        simp only [g', if_neg hxy, ite_true]
        exact hasPath_pathEdges_full m'
    obtain ⟨γ, hγ, h, hh1, -, hh3⟩ := heq.2 _ (pathDB_isOver hm'A) _ hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    subst hγ
    -- the factor of `m'` in `K`
    obtain ⟨w, hw, hwp⟩ := hh3 (0, K, 1) (by simp [theQuery])
    have hwinf := hasPath_pathEdges_inv m' w hwp
    -- the label of the ζ-path in `D`
    rcases hasPath_theD_inv sharp u m' hpath with hm0 | ⟨-, hmsh⟩ | ⟨hml, hmu⟩
    · subst hm0
      rcases hwinf with rfl | ⟨hl, _⟩
      · exact absurd hw hε
      · cases w with
        | nil => exact absurd hw hε
        | cons _ _ => simp at hl
    · subst hmsh
      rcases hwinf with rfl | ⟨hl, hw'⟩
      · exact absurd hw hε
      · cases w with
        | nil => exact absurd hw hε
        | cons b w =>
          have hw0 : w = [] := by
            have : w.length = 0 := by simp at hl; omega
            exact List.eq_nil_of_length_eq_zero this
          subst hw0
          have hb : b = sharp := by
            have h0 : h 0 = 0 := by simp at hl; omega
            simp only at hw'
            rw [h0] at hw'
            simpa using hw'
          rw [hb] at hw
          exact (hs (letters_of_over K hK _ hw sharp (by simp))).elim
    · -- `m'` is a factor of `u`; the common factor of the `Lⱼ`-atoms
      obtain ⟨L₀, hL₀⟩ := List.exists_mem_of_ne_nil Ls hne
      have hpaths : ∀ L ∈ Ls, ∃ y ∈ (RegularExpression.plus L (RegularExpression.char sharp)).matches',
          HasPath (pathEdges m') (h 2) y (h 3) := by
        intro L hL
        exact hh3 (2, RegularExpression.plus L (RegularExpression.char sharp), 3)
          (by simp only [theQuery, List.mem_cons, List.mem_map]; exact Or.inr ⟨L, hL, rfl⟩)
      obtain ⟨y, hy, hyp⟩ := hpaths L₀ hL₀
      have hyinf : y <:+: u := by
        rcases hasPath_pathEdges_inv m' y hyp with rfl | ⟨_, hy'⟩
        · exact List.nil_infix
        · exact (infix_of_take_drop hy').trans (infix_of_take_drop hmu)
      have hysharp : sharp ∉ y := fun hm => hs (huA _ (hyinf.subset hm))
      obtain ⟨v₁, v₂, hv⟩ := hyinf
      refine ⟨v₁, y, v₂, hv.symm, ?_⟩
      intro L hL
      obtain ⟨y', hy', hy'p⟩ := hpaths L hL
      -- two paths between the same nodes of a path database have the same label
      have hyy : y' = y := by
        have e1 := hasPath_succ_target (pathEdges_succ m') y hyp
        have e2 := hasPath_succ_target (pathEdges_succ m') y' hy'p
        have hl : y'.length = y.length := by omega
        rcases hasPath_pathEdges_inv m' y hyp with h1 | ⟨_, h1⟩ <;>
          rcases hasPath_pathEdges_inv m' y' hy'p with h2 | ⟨_, h2⟩
        · rw [h1, h2]
        · subst h1; simp at hl; subst hl; rfl
        · subst h2; simp at hl; exact (List.eq_nil_of_length_eq_zero hl.symm).symm
        · rw [h1, h2, hl]
      subst hyy
      rcases (mem_plus _ _ _).1 hy' with h' | h'
      · exact h'
      · simp at h'; subst h'; simp at hysharp

/-- **The reduction.** For both problems, the instance is a yes-instance iff `K` and `Ls` have
the common-factor property. -/
theorem isYes_theInstance_iff (hs : sharp ∉ A0) (hK : RegexOver A0 K)
    (hLs : ∀ L ∈ Ls, RegexOver A0 L) (hε : [] ∉ K.matches') (hne : Ls ≠ []) (q : Param) :
    IsYes q (theInstance A0 sharp K Ls) ↔ CF K Ls := by
  have hok := inputOK_theInstance hs hK hLs hne
  cases q with
  | crpq =>
    constructor
    · rintro ⟨-, -, δ, hδ, heq⟩
      exact cf_of_equiv hs hK hε hne hδ heq
    · intro hcf
      exact ⟨hok, rfl, oneAtom K, candidate_oneAtom hK, equiv_oneAtom hcf⟩
  | ucrpq =>
    constructor
    · rintro ⟨-, Δ, hΔ, heq⟩
      exact cf_of_equiv hs hK hε hne hΔ heq
    · intro hcf
      exact ⟨hok, [oneAtom K], candidate_oneAtom hK, equiv_oneAtom hcf⟩

end Main

end ProofCRPQ
