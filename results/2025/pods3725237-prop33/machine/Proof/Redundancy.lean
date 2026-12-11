import Problem

/-!
# Partial results towards Proposition 3.3: the redundancy reduction

This file checks, in the semantics of `Problem.lean`, the parts of the paper's proof of
Proposition 3.3 that are not borrowed from other papers:

* removing an atom always yields a weaker query (`Proof.contained_removeAtom`), so a query is
  non-redundant iff no atom-removed query is contained in it (`Proof.nonRedundant_iff`). This is
  the logical content of "the upper bound is trivial: for every atom we remove it and check
  equivalence";
* the lower-bound gadget: for `δ = x' —K→ y' ∧ ⋀ᵢ x —Lᵢ→ y`, under the hypotheses that
  the paper's modifications (`#K#`, `Lᵢ ∪ {@ᵢ}`) provide, `δ` is non-redundant iff
  `x' —K→ y' ⊄ ⋀ᵢ x —Lᵢ→ y` (`Proof.isYes_delta_iff`).
-/

namespace Proof

open Problem

/-! ## Removing an atom weakens a query -/

theorem satisfies_eraseIdx {γ : CRPQ} {G : GraphDB} {u : List ℕ} (j : ℕ)
    (h : γ.Satisfies G u) : ({ γ with atoms := γ.atoms.eraseIdx j } : CRPQ).Satisfies G u := by
  obtain ⟨f, hv, hu, ha⟩ := h
  refine ⟨f, fun z hz => hv z ?_, hu, fun a ha' => ha a (List.eraseIdx_subset ha')⟩
  rcases hz with hz | ⟨a, ha', h⟩
  · exact Or.inl hz
  · exact Or.inr ⟨a, List.eraseIdx_subset ha', h⟩

/-- `Γ ⫅ Γ'` where `Γ'` is `Γ` with one atom removed. -/
theorem contained_removeAtom (Γ : UCRPQ) (i j : ℕ) : Γ.Contained (Γ.removeAtom i j) := by
  rintro G _ u ⟨γ, hγ, hs⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hγ
  have hk' : k < (Γ.removeAtom i j).length := by simp [UCRPQ.removeAtom, hk]
  by_cases hik : i = k
  · subst hik
    refine ⟨_, List.getElem_mem hk', ?_⟩
    simp only [UCRPQ.removeAtom, List.getElem_modify, ite_true]
    exact satisfies_eraseIdx j hs
  · refine ⟨_, List.getElem_mem hk', ?_⟩
    simp only [UCRPQ.removeAtom, List.getElem_modify, hik, ite_false]
    exact hs

theorem equivalent_removeAtom_iff (Γ : UCRPQ) (i j : ℕ) :
    (Γ.removeAtom i j).Equivalent Γ ↔ (Γ.removeAtom i j).Contained Γ :=
  ⟨fun h => h.1, fun h => ⟨h, contained_removeAtom Γ i j⟩⟩

/-- A query is non-redundant iff no query obtained by removing one atom is contained in it. -/
theorem nonRedundant_iff (Γ : UCRPQ) : Γ.NonRedundant ↔
    ∀ i (h : i < Γ.length), ∀ j < (Γ.get ⟨i, h⟩).atoms.length,
      ¬ (Γ.removeAtom i j).Contained Γ := by
  simp only [UCRPQ.NonRedundant, UCRPQ.Redundant, equivalent_removeAtom_iff]
  push Not
  rfl

/-! ## Paths -/

theorem GraphDB.Path.mono {G G' : GraphDB} (hE : G.edges ⊆ G'.edges) :
    ∀ {u w v}, G.Path u w v → G'.Path u w v
  | _, [], _, h => h
  | _, _ :: _, _, ⟨u', he, hp⟩ => ⟨u', hE he, GraphDB.Path.mono hE hp⟩

theorem GraphDB.Path.mem_nodes {G : GraphDB} (hG : G.WellFormed) :
    ∀ {u w v}, u ∈ G.nodes → G.Path u w v → v ∈ G.nodes
  | _, [], _, hu, h => h ▸ hu
  | _, _ :: _, _, _, ⟨_, he, hp⟩ => GraphDB.Path.mem_nodes hG (hG _ he).2 hp

/-- On a database whose edges all go from `0` to `1`, paths have length at most `1`. -/
theorem GraphDB.Path.length_le_one {G : GraphDB} (hG : ∀ e ∈ G.edges, e.1 = 0 ∧ e.2.2 = 1) :
    ∀ {u w v}, G.Path u w v → w.length ≤ 1
  | _, [], _, _ => by simp
  | _, [_], _, _ => by simp
  | _, _ :: _ :: _, _, ⟨_, he, _, he', _⟩ => by
    have h1 := (hG _ he).2
    have h2 := (hG _ he').1
    simp only at h1 h2
    omega

/-! ## The gadget of the paper -/

/-- `γ₁() = x' —K→ y'`, with `x' = 0` and `y' = 1`. -/
def gamma1 (K : NFA) : CRPQ := ⟨[], [⟨0, K, 1⟩]⟩

/-- `γ₂() = ⋀ᵢ x —Lᵢ→ y`, with `x = 2` and `y = 3`. -/
def gamma2 (Ls : List NFA) : CRPQ := ⟨[], Ls.map fun L => ⟨2, L, 3⟩⟩

/-- `δ() = x' —K→ y' ∧ ⋀ᵢ x —Lᵢ→ y`. -/
def delta (K : NFA) (Ls : List NFA) : CRPQ := ⟨[], ⟨0, K, 1⟩ :: Ls.map fun L => ⟨2, L, 3⟩⟩

theorem satisfies_singleton {γ : CRPQ} {G : GraphDB} {u : List ℕ} :
    UCRPQ.Satisfies [γ] G u ↔ γ.Satisfies G u := by
  simp [UCRPQ.Satisfies]

theorem removeAtom_delta_zero (K : NFA) (Ls : List NFA) :
    UCRPQ.removeAtom [delta K Ls] 0 0 = [gamma2 Ls] := by
  simp [UCRPQ.removeAtom, delta, gamma2]

theorem removeAtom_delta_succ (K : NFA) (Ls : List NFA) (j : ℕ) :
    UCRPQ.removeAtom [delta K Ls] 0 (j + 1) = [delta K (Ls.eraseIdx j)] := by
  simp [UCRPQ.removeAtom, delta, List.eraseIdx_map]

/-- Removing `x' —K→ y'` does not yield an equivalent query, when the words of `K` have length
at least `2` and each `Lᵢ` contains a one-letter word. -/
theorem not_contained_gamma2_delta (K : NFA) (Ls : List NFA)
    (hK : ∀ w, K.Accepts w → 2 ≤ w.length) (c : ℕ → ℕ)
    (hc : ∀ i (h : i < Ls.length), Ls[i].Accepts [c i]) :
    ¬ UCRPQ.Contained [gamma2 Ls] [delta K Ls] := by
  intro hcont
  let G : GraphDB := ⟨{0, 1}, ((List.range Ls.length).map fun i => (0, c i, 1)).toFinset⟩
  have hGe : ∀ e ∈ G.edges, e.1 = 0 ∧ e.2.2 = 1 := by
    intro e he
    simp only [G, List.mem_toFinset, List.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    simp
  have hWF : G.WellFormed := fun e he => by
    obtain ⟨h1, h2⟩ := hGe e he
    simp [G, h1, h2]
  have hsat : (gamma2 Ls).Satisfies G [] := by
    refine ⟨fun v => if v = 2 then 0 else 1, fun z _ => by simp only [G]; split <;> simp, by
      simp [gamma2], ?_⟩
    intro a ha
    simp only [gamma2, List.mem_map] at ha
    obtain ⟨L, hL, rfl⟩ := ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hL
    refine ⟨[c i], hc i hi, 1, ?_, rfl⟩
    simp [G]
    exact ⟨i, hi, rfl⟩
  have := satisfies_singleton.1 (hcont G hWF [] (satisfies_singleton.2 hsat))
  obtain ⟨f, _, _, ha⟩ := this
  obtain ⟨w, hw, hp⟩ := ha ⟨0, K, 1⟩ (by simp [delta])
  have := GraphDB.Path.length_le_one hGe hp
  have := hK w hw
  omega

/-- Removing `x —Lⱼ→ y` yields an equivalent query iff `γ₁ ⫅ γ₂`, when each `Lᵢ` contains a
one-letter word `c i` that no other `Lⱼ` contains, and no `Lᵢ` contains the empty word. -/
theorem contained_delta_eraseIdx_iff (K : NFA) (Ls : List NFA) (c : ℕ → ℕ)
    (hc : ∀ i (h : i < Ls.length), Ls[i].Accepts [c i])
    (hsep : ∀ i j (_ : i < Ls.length) (hj : j < Ls.length), i ≠ j → ¬ Ls[j].Accepts [c i])
    (hε : ∀ L ∈ Ls, ¬ L.Accepts []) (j : ℕ) (hj : j < Ls.length) :
    UCRPQ.Contained [delta K (Ls.eraseIdx j)] [delta K Ls] ↔
      UCRPQ.Contained [gamma1 K] [gamma2 Ls] := by
  constructor
  · intro hcont G hG u hu
    rw [satisfies_singleton] at hu ⊢
    obtain ⟨f, hfv, rfl, hfa⟩ := hu
    obtain ⟨wK, hwK, hpK⟩ := hfa ⟨0, K, 1⟩ (by simp [gamma1])
    have hf0 : f 0 ∈ G.nodes := hfv 0 (Or.inr ⟨⟨0, K, 1⟩, by simp [gamma1], Or.inl rfl⟩)
    -- the gadget: two fresh nodes `a`, `b` and edges `a —c i→ b` for `i ≠ j`
    let N := G.nodes.sup id + 1
    have hN : ∀ v ∈ G.nodes, v < N := fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
    let gad : Finset (ℕ × ℕ × ℕ) :=
      (((List.range Ls.length).filter (· ≠ j)).map fun i => (N, c i, N + 1)).toFinset
    have hgad : ∀ e ∈ gad, ∃ i, i < Ls.length ∧ i ≠ j ∧ e = (N, c i, N + 1) := by
      intro e he
      simp only [gad, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at he
      obtain ⟨i, ⟨hi, hij⟩, rfl⟩ := he
      exact ⟨i, hi, hij, rfl⟩
    let G' : GraphDB := ⟨G.nodes ∪ {N, N + 1}, G.edges ∪ gad⟩
    have hG' : G'.WellFormed := by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨h1, h2⟩ := hG e he
        exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
      · obtain ⟨i, _, _, rfl⟩ := hgad e he
        simp [G']
    let f' : ℕ → ℕ := fun v => if v = 2 then N else if v = 3 then N + 1 else f v
    have hsat : (delta K (Ls.eraseIdx j)).Satisfies G' [] := by
      refine ⟨f', ?_, by simp [delta], ?_⟩
      · rintro z (hz | ⟨a, ha, hz⟩)
        · simp [delta] at hz
        · simp only [delta, List.mem_cons, List.mem_map] at ha
          rcases ha with rfl | ⟨L, _, rfl⟩
          · have hz' : z = 0 ∨ z = 1 := by simpa [eq_comm] using hz
            rcases hz' with rfl | rfl
            · simp [f', G', hf0]
            · have := hfv 1 (Or.inr ⟨⟨0, K, 1⟩, by simp [gamma1], Or.inr rfl⟩)
              simp [f', G', this]
          · have hz' : z = 2 ∨ z = 3 := by simpa [eq_comm] using hz
            rcases hz' with rfl | rfl <;> simp [f', G']
      · intro a ha
        simp only [delta, List.mem_cons, List.mem_map] at ha
        rcases ha with rfl | ⟨L, hL, rfl⟩
        · exact ⟨wK, hwK, GraphDB.Path.mono Finset.subset_union_left (by simpa [f'] using hpK)⟩
        · obtain ⟨i, hi, hij, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hL
          refine ⟨[c i], hc i hi, N + 1, ?_, by simp [f', GraphDB.Path]⟩
          simp only [f', ite_true]
          refine Finset.mem_union_right _ ?_
          simp only [gad, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          exact ⟨i, ⟨hi, hij⟩, rfl⟩
    obtain ⟨h, hhv, -, hha⟩ := satisfies_singleton.1 (hcont G' hG' [] (satisfies_singleton.2 hsat))
    -- paths from a node of `G` in `G'` are paths of `G`
    have hback : ∀ {p w q}, p ∈ G.nodes → G'.Path p w q → G.Path p w q := by
      intro p w
      induction w generalizing p with
      | nil => intro q _ h; exact h
      | cons d w ih =>
        rintro q hp ⟨p', he, hp'⟩
        rcases Finset.mem_union.1 he with he | he
        · exact ⟨p', he, ih (hG _ he).2 hp'⟩
        · obtain ⟨i, _, _, he⟩ := hgad _ he
          simp only [Prod.mk.injEq] at he
          have := hN p hp
          omega
    -- the atom `x —Lⱼ→ y` is witnessed from a node of `G`
    obtain ⟨wj, hwj, hpj⟩ := hha ⟨2, Ls[j], 3⟩ (by simp [delta])
    have h2 : h 2 ∈ G.nodes := by
      by_contra hn
      cases wj with
      | nil => exact hε _ (List.getElem_mem hj) hwj
      | cons d w' =>
        obtain ⟨p', he, hp'⟩ := hpj
        rcases Finset.mem_union.1 he with he | he
        · exact hn (hG _ he).1
        · obtain ⟨i, hi, hij, he⟩ := hgad _ he
          simp only [Prod.mk.injEq] at he
          obtain ⟨-, rfl, rfl⟩ := he
          cases w' with
          | nil => exact hsep i j hi hj hij hwj
          | cons e w'' =>
            obtain ⟨p'', he', -⟩ := hp'
            rcases Finset.mem_union.1 he' with he' | he'
            · have := hN _ (hG _ he').1
              simp only at this
              omega
            · obtain ⟨_, _, _, he'⟩ := hgad _ he'
              simp only [Prod.mk.injEq] at he'
              omega
    have h3 : h 3 ∈ G.nodes := GraphDB.Path.mem_nodes hG h2 (hback h2 hpj)
    refine ⟨h, ?_, by simp [gamma1, gamma2], ?_⟩
    · rintro z (hz | ⟨a, ha, hz⟩)
      · simp [gamma2] at hz
      · simp only [gamma2, List.mem_map] at ha
        obtain ⟨L, _, rfl⟩ := ha
        have hz' : z = 2 ∨ z = 3 := by simpa [eq_comm] using hz
        rcases hz' with rfl | rfl
        · exact h2
        · exact h3
    · intro a ha
      simp only [gamma2, List.mem_map] at ha
      obtain ⟨L, hL, rfl⟩ := ha
      obtain ⟨w, hw, hp⟩ := hha ⟨2, L, 3⟩ (by simp [delta, hL])
      exact ⟨w, hw, hback h2 hp⟩
  · intro hcont G hG u hu
    rw [satisfies_singleton] at hu ⊢
    obtain ⟨f, hfv, rfl, hfa⟩ := hu
    have h1 : (gamma1 K).Satisfies G [] := by
      refine ⟨f, ?_, by simp [gamma1], ?_⟩
      · rintro z (hz | ⟨a, ha, hz⟩)
        · simp [gamma1] at hz
        · exact hfv z (Or.inr ⟨a, by simp_all [gamma1, delta], hz⟩)
      · intro a ha
        exact hfa a (by simp_all [gamma1, delta])
    obtain ⟨g, hgv, -, hga⟩ :=
      satisfies_singleton.1 (hcont G hG [] (satisfies_singleton.2 h1))
    let h : ℕ → ℕ := fun v => if v = 2 ∨ v = 3 then g v else f v
    refine ⟨h, ?_, by simp [delta], ?_⟩
    · rintro z (hz | ⟨a, ha, hz⟩)
      · simp [delta] at hz
      · simp only [delta, List.mem_cons, List.mem_map] at ha
        rcases ha with rfl | ⟨L, hL, rfl⟩
        · have hz' : z = 0 ∨ z = 1 := by simpa [eq_comm] using hz
          have : ¬ (z = 2 ∨ z = 3) := by omega
          simp only [h, this, ite_false]
          exact hfv z (Or.inr ⟨⟨0, K, 1⟩, by simp [delta], hz⟩)
        · have hz' : z = 2 ∨ z = 3 := by simpa [eq_comm] using hz
          simp only [h, hz', ite_true]
          exact hgv z (Or.inr ⟨⟨2, L, 3⟩, by simp [gamma2, hL], hz⟩)
    · intro a ha
      simp only [delta, List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨L, hL, rfl⟩
      · simpa [h] using hfa ⟨0, K, 1⟩ (by simp [delta])
      · simpa [h] using hga ⟨2, L, 3⟩ (by simp [gamma2, hL])

/-- **The reduction of the paper's lower bound**, under the hypotheses that the paper's
modifications of `K` and the `Lᵢ` provide: `δ` is non-redundant iff `γ₁ ⊄ γ₂`.
(The paper writes "`δ` is non-redundant iff `γ₁ ⫅ γ₂`"; its own two bullet points prove the
statement with `⊄`, i.e. `δ` is redundant iff `γ₁ ⫅ γ₂`.) -/
theorem nonRedundant_delta_iff (K : NFA) (Ls : List NFA) (hLs : Ls ≠ [])
    (hK : ∀ w, K.Accepts w → 2 ≤ w.length) (c : ℕ → ℕ)
    (hc : ∀ i (h : i < Ls.length), Ls[i].Accepts [c i])
    (hsep : ∀ i j (_ : i < Ls.length) (hj : j < Ls.length), i ≠ j → ¬ Ls[j].Accepts [c i])
    (hε : ∀ L ∈ Ls, ¬ L.Accepts []) :
    UCRPQ.NonRedundant [delta K Ls] ↔ ¬ UCRPQ.Contained [gamma1 K] [gamma2 Ls] := by
  rw [nonRedundant_iff]
  have hlen : 0 < Ls.length := List.length_pos_iff.2 hLs
  constructor
  · intro h hcont
    refine h 0 (by simp) 1 (by simp [delta, hlen]) ?_
    rw [removeAtom_delta_succ, contained_delta_eraseIdx_iff K Ls c hc hsep hε 0 hlen]
    exact hcont
  · intro hn i hi j hj
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    cases j with
    | zero =>
      rw [removeAtom_delta_zero]
      exact not_contained_gamma2_delta K Ls hK c hc
    | succ j =>
      have hj' : j < Ls.length := by simpa [delta] using hj
      rw [removeAtom_delta_succ, contained_delta_eraseIdx_iff K Ls c hc hsep hε j hj']
      exact hn

/-- For both classes of queries, the instance `δ` is a yes-instance iff `γ₁ ⊄ γ₂`. -/
theorem isYes_delta_iff (q : QueryClass) (K : NFA) (Ls : List NFA) (hLs : Ls ≠ [])
    (hK : ∀ w, K.Accepts w → 2 ≤ w.length) (c : ℕ → ℕ)
    (hc : ∀ i (h : i < Ls.length), Ls[i].Accepts [c i])
    (hsep : ∀ i j (_ : i < Ls.length) (hj : j < Ls.length), i ≠ j → ¬ Ls[j].Accepts [c i])
    (hε : ∀ L ∈ Ls, ¬ L.Accepts []) :
    IsYes q [delta K Ls] ↔ ¬ UCRPQ.Contained [gamma1 K] [gamma2 Ls] := by
  rw [← nonRedundant_delta_iff K Ls hLs hK c hc hsep hε]
  cases q with
  | crpq => simp [IsYes]
  | ucrpq => simp [IsYes, UCRPQ.WellFormed]

end Proof
