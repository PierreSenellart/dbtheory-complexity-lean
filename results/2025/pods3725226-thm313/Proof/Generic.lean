import Spec

/-!
# The counting core of the reduction, for an arbitrary weighted bipartite graph

The reduction of `Proof.Interp` produces graphs whose edge weights are `1` (heavy, numerator
`2` over the denominator `2`) or `1/2` (light, numerator `1`), together with a set `S` of
nodes such that

* every edge at a node of `S` is light, and no edge joins two nodes of `S`;
* every light edge has an endpoint in `S`;
* `|S| = 2 · (number of heavy edges)`, and there is at least one heavy edge.

This is the abstract form of Claim 3.17 of the paper, with the threshold normalised to
`q = 2/3`: for a partition `P` whose blocks satisfy condition (1) of Definition 3.3, every
node of `S` contributes a distinct light edge to `G_P` (`ℓ_P ≥ |S|`), so
`w(G_P) = (h + ℓ/2)/(h + ℓ) ≥ 2/3` forces `h_P = (number of heavy edges)`
(`heavy_subset_of_ge`). Conversely, a partition into "fans" (one centre adjacent to all the
other nodes of its block), with all heavy edges inside blocks and the nodes of `S` never
centres, is in `Sol(G, w)` and reaches `2/3` (`exists_sol_of_center`).
-/

open Spec

namespace GM

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- Adjacency on `V₁ ⊕ V₂`. -/
def Adj (E : Finset (V₁ × V₂)) : V₁ ⊕ V₂ → V₁ ⊕ V₂ → Prop
  | .inl i, .inr j => (i, j) ∈ E
  | .inr j, .inl i => (i, j) ∈ E
  | _, _ => False

/-- The hypotheses on the weighted graph and the set `S`. -/
structure Good (E : Finset (V₁ × V₂)) (num : V₁ × V₂ → ℕ) (S : Finset (V₁ ⊕ V₂)) : Prop where
  w12 : ∀ p ∈ E, num p = 1 ∨ num p = 2
  sLight : ∀ p ∈ E, (Sum.inl p.1 ∈ S ∨ Sum.inr p.2 ∈ S) → num p = 1
  noSS : ∀ p ∈ E, ¬ (Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S)
  lightS : ∀ p ∈ E, num p = 1 → (Sum.inl p.1 ∈ S ∨ Sum.inr p.2 ∈ S)
  card : S.card = 2 * (E.filter fun p => num p = 2).card
  ne : (E.filter fun p => num p = 2).Nonempty

variable {E : Finset (V₁ × V₂)} {num : V₁ × V₂ → ℕ} {S : Finset (V₁ ⊕ V₂)}

/-- The average weight of a nonempty set of edges, in terms of its heavy and light edges. -/
theorem avg_eq (hG : Good E num S) {F : Finset (V₁ × V₂)} (hF : F ⊆ E) (hne : F.Nonempty) :
    gAvg (fun p => (num p : ℚ) / ((2 : ℕ) : ℚ)) F =
      (((F.filter fun p => num p = 2).card : ℚ) +
          ((F.filter fun p => ¬ num p = 2).card : ℚ) / 2) /
        (((F.filter fun p => num p = 2).card : ℚ) +
          ((F.filter fun p => ¬ num p = 2).card : ℚ)) := by
  unfold gAvg
  rw [if_neg hne.ne_empty, ← Finset.sum_filter_add_sum_filter_not F (fun p => num p = 2)]
  conv_rhs => rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  have h1 : ∑ p ∈ F.filter (fun p => num p = 2), (num p : ℚ) / ((2 : ℕ) : ℚ) =
      ∑ _p ∈ F.filter (fun p => num p = 2), (1 : ℚ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [hp.2]; norm_num
  have h2 : ∑ p ∈ F.filter (fun p => ¬ num p = 2), (num p : ℚ) / ((2 : ℕ) : ℚ) =
      ∑ _p ∈ F.filter (fun p => ¬ num p = 2), (1 / 2 : ℚ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rcases hG.w12 p (hF hp.1) with h | h
    · rw [h]; norm_num
    · exact absurd h hp.2
  rw [h1, h2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- `2/3 ≤ (h + ℓ/2)/(h + ℓ)` iff `ℓ ≤ 2h`, for `h + ℓ > 0`. -/
theorem two_thirds_le_iff (h l : ℕ) (hpos : 0 < h + l) :
    ((2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) ≤ ((h : ℚ) + (l : ℚ) / 2) / ((h : ℚ) + (l : ℚ)) ↔ l ≤ 2 * h := by
  have hpos' : (0 : ℚ) < (h : ℚ) + (l : ℚ) := by exact_mod_cast hpos
  rw [le_div_iff₀ hpos']
  push_cast
  constructor
  · intro H
    have : (l : ℚ) ≤ 2 * h := by linarith
    exact_mod_cast this
  · intro H
    have : (l : ℚ) ≤ 2 * h := by exact_mod_cast H
    linarith

/-- **The counting argument** (Claim 3.17 of the paper, normalised): if the blocks of `P`
satisfy condition (1) of Definition 3.3 and `w(G_P) ≥ 2/3`, then every heavy edge lies inside
a block of `P`. -/
theorem heavy_subset_of_ge (hG : Good E num S)
    (P : Finpartition (Finset.univ : Finset (V₁ ⊕ V₂))) (hP : ∀ X ∈ P.parts, gBlock E X)
    (hq : ((2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) ≤
      gAvg (fun p => (num p : ℚ) / ((2 : ℕ) : ℚ)) (gInduced E P.parts)) :
    (E.filter fun p => num p = 2) ⊆ gInduced E P.parts := by
  classical
  set F := gInduced E P.parts with hFdef
  have hFE : F ⊆ E := Finset.filter_subset _ _
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have : gAvg (fun p => (num p : ℚ) / ((2 : ℕ) : ℚ)) F = 0 := by
      unfold gAvg; rw [if_pos h0]
    rw [this] at hq
    norm_num at hq
  set FH := F.filter fun p => num p = 2
  set FL := F.filter fun p => ¬ num p = 2
  set Hv := E.filter fun p => num p = 2
  have hcardF : 0 < FH.card + FL.card := by
    rw [Finset.card_filter_add_card_filter_not]
    exact hFne.card_pos
  have hLH : FL.card ≤ 2 * FH.card := by
    rw [avg_eq hG hFE hFne] at hq
    exact (two_thirds_le_iff _ _ hcardF).mp hq
  -- every node of `S` has a light edge of `G_P`
  have key : ∀ s ∈ S, ∃ e, e ∈ FL ∧ (s = Sum.inl e.1 ∨ s = Sum.inr e.2) := by
    intro s hs
    obtain ⟨X, hX, hsX⟩ := P.exists_mem (Finset.mem_univ s)
    obtain ⟨hc, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hP X hX
    have hmem : ∀ a b, Sum.inl a ∈ X → Sum.inr b ∈ X → (a, b) ∈ F := by
      intro a b ha hb
      rw [hFdef, gInduced, Finset.mem_filter]
      exact ⟨hc a b ha hb, X, hX, ha, hb⟩
    have hlight : ∀ e ∈ F, (Sum.inl e.1 ∈ S ∨ Sum.inr e.2 ∈ S) → e ∈ FL := by
      intro e he hS
      rw [Finset.mem_filter]
      refine ⟨he, ?_⟩
      rw [hG.sLight e (hFE he) hS]
      decide
    cases s with
    | inl a =>
      exact ⟨(a, j), hlight _ (hmem a j hsX hj) (Or.inl hs), Or.inl rfl⟩
    | inr b =>
      exact ⟨(i, b), hlight _ (hmem i b hi hsX) (Or.inr hs), Or.inr rfl⟩
  have hSL : S.card ≤ FL.card := by
    rcases S.eq_empty_or_nonempty with h0 | ⟨s0, hs0⟩
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨e0, _, _⟩ := key s0 hs0
    have : Nonempty (V₁ × V₂) := ⟨e0⟩
    choose! f hfL hfend using key
    refine Finset.card_le_card_of_injOn f (fun s hs => hfL s hs) ?_
    intro s hs s' hs' hss
    have hs1 := hfend s hs
    have hs2 := hfend s' hs'
    rw [← hss] at hs2
    have hE : f s ∈ E := hFE (Finset.mem_filter.mp (hfL s hs)).1
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
    · rw [h1, h2]
    · exfalso
      exact hG.noSS _ hE ⟨h1 ▸ hs, h2 ▸ hs'⟩
    · exfalso
      exact hG.noSS _ hE ⟨h2 ▸ hs', h1 ▸ hs⟩
    · rw [h1, h2]
  have hFHsub : FH ⊆ Hv := Finset.filter_subset_filter _ hFE
  have hcardH : Hv.card ≤ FH.card := by
    have hc : S.card = 2 * Hv.card := hG.card
    omega
  have hEq : FH = Hv := Finset.eq_of_subset_of_card_le hFHsub hcardH
  intro p hp
  rw [← hEq] at hp
  exact (Finset.mem_filter.mp hp).1

/-- An adjacency joins two nodes of different sides. -/
theorem adj_cases {E : Finset (V₁ × V₂)} {a b : V₁ ⊕ V₂} (h : Adj E a b) :
    (∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ (i, j) ∈ E) ∨
      (∃ i j, a = Sum.inr j ∧ b = Sum.inl i ∧ (i, j) ∈ E) := by
  rcases a with i | j <;> rcases b with i' | j'
  · exact absurd h id
  · exact Or.inl ⟨i, j', rfl, rfl, h⟩
  · exact Or.inr ⟨i', j, rfl, rfl, h⟩
  · exact absurd h id

/-- **Fan partitions** (the easy half of Theorem 3.7 of the paper, and the computation of
Claim 3.19): a partition given by a "centre" map `κ`, in which every node is adjacent to the
centre of its block, every centre has another node in its block, the nodes of `S` are never
centres and the heavy edges lie inside blocks, is in `Sol(G, w)` and has average weight at
least `2/3`. -/
theorem exists_sol_of_center (hG : Good E num S) (κ : V₁ ⊕ V₂ → V₁ ⊕ V₂)
    (k1 : ∀ a, κ (κ a) = κ a)
    (k2 : ∀ a, κ a ≠ a → Adj E a (κ a))
    (k3 : ∀ a, κ a = a → ∃ b, b ≠ a ∧ κ b = a)
    (k4 : ∀ s ∈ S, κ s ≠ s)
    (k5 : ∀ p ∈ E, num p = 2 → κ (Sum.inl p.1) = κ (Sum.inr p.2)) :
    ∃ P : Finpartition (Finset.univ : Finset (V₁ ⊕ V₂)),
      gInSol E (fun p => (num p : ℚ) / ((2 : ℕ) : ℚ)) P ∧
      ((2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) ≤
        gAvg (fun p => (num p : ℚ) / ((2 : ℕ) : ℚ)) (gInduced E P.parts) := by
  classical
  let P : Finpartition (Finset.univ : Finset (V₁ ⊕ V₂)) := Finpartition.ofSetoid (Setoid.ker κ)
  have hpart : ∀ a b, b ∈ P.part a ↔ κ a = κ b := fun a b =>
    Finpartition.mem_part_ofSetoid_iff_rel
  -- every block has a centre
  have hcenter : ∀ X ∈ P.parts, ∃ c, κ c = c ∧ ∀ b, b ∈ X ↔ κ b = c := by
    intro X hX
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hX
    refine ⟨κ x, k1 x, fun b => ?_⟩
    rw [← P.part_eq_of_mem hX hx, hpart]
    exact eq_comm
  -- the nodes of a block other than the centre are adjacent to it
  have hadj : ∀ c b, κ c = c → κ b = c → b ≠ c → Adj E b c := by
    intro c b _ hb hne
    have := k2 b (by rw [hb]; exact Ne.symm hne)
    rwa [hb] at this
  -- two nodes of one block, on different sides: one of them is the centre
  have hother : ∀ i j, κ (Sum.inl i) = κ (Sum.inr j) →
      Sum.inl i = κ (Sum.inl i) ∨ Sum.inr j = κ (Sum.inl i) := by
    intro i j h
    by_contra hc
    push Not at hc
    have h1 := k2 _ (Ne.symm hc.1)
    have h2 := k2 (Sum.inr j) (by rw [← h]; exact Ne.symm hc.2)
    rw [← h] at h2
    rcases adj_cases h1 with ⟨_, _, h, hb, _⟩ | ⟨_, _, h, _, _⟩
    · rcases adj_cases h2 with ⟨_, _, h', _, _⟩ | ⟨_, _, _, hb', _⟩
      · cases h'
      · rw [hb] at hb'; cases hb'
    · cases h
  refine ⟨P, ?_, ?_⟩
  · intro X hX
    obtain ⟨c, hcc, hmem⟩ := hcenter X hX
    have hblock : gBlock E X := by
      refine ⟨?_, ?_⟩
      · intro i j hi hj
        rw [hmem] at hi hj
        rcases hother i j (hi.trans hj.symm) with h | h
        · have hne : Sum.inr j ≠ c := by rw [← hi, ← h]; exact Sum.inr_ne_inl
          have := hadj c _ hcc hj hne
          rw [← hi, ← h] at this
          exact this
        · have hne : Sum.inl i ≠ c := by rw [← hi, ← h]; exact Sum.inl_ne_inr
          have := hadj c _ hcc hi hne
          rw [← hi, ← h] at this
          exact this
      · obtain ⟨b, hbc, hb⟩ := k3 c hcc
        have hcX : c ∈ X := (hmem c).mpr hcc
        have hbX : b ∈ X := (hmem b).mpr hb
        rcases adj_cases (hadj c b hcc hb hbc) with ⟨i, j, h1, h2, _⟩ | ⟨i, j, h1, h2, _⟩
        · exact ⟨⟨i, h1 ▸ hbX⟩, ⟨j, h2 ▸ hcX⟩⟩
        · exact ⟨⟨i, h2 ▸ hcX⟩, ⟨j, h1 ▸ hbX⟩⟩
    refine ⟨hblock, ?_⟩
    rintro ⟨Q, hQ, -, hQb⟩
    -- every block of `Q` contains the centre
    have hall : ∀ Y ∈ Q.parts, c ∈ Y := by
      intro Y hY
      obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hQb Y hY
      have hiX : Sum.inl i ∈ X := Q.le hY hi
      have hjX : Sum.inr j ∈ X := Q.le hY hj
      rw [hmem] at hiX hjX
      by_cases hic : Sum.inl i = c
      · exact hic ▸ hi
      by_cases hjc : Sum.inr j = c
      · exact hjc ▸ hj
      exfalso
      rcases adj_cases (hadj c _ hcc hiX hic) with ⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _, _⟩
      · rcases adj_cases (hadj c _ hcc hjX hjc) with ⟨_, _, h1', _, _⟩ | ⟨_, _, _, h2', _⟩
        · cases h1'
        · rw [h2] at h2'; cases h2'
      · cases h1
    obtain ⟨Y₁, hY₁, Y₂, hY₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hQ)
    exact hne (Q.eq_of_mem_parts hY₁ hY₂ (hall Y₁ hY₁) (hall Y₂ hY₂))
  · set F := gInduced E P.parts with hFdef
    have hFE : F ⊆ E := Finset.filter_subset _ _
    set Hv := E.filter fun p => num p = 2
    have hHF : Hv ⊆ F := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [hFdef, gInduced, Finset.mem_filter]
      refine ⟨hp.1, P.part (Sum.inl p.1), P.part_mem.mpr (Finset.mem_univ _), ?_, ?_⟩
      · exact (hpart _ _).mpr rfl
      · exact (hpart _ _).mpr (k5 p hp.1 hp.2)
    have hFne : F.Nonempty := hG.ne.mono hHF
    set FH := F.filter fun p => num p = 2
    set FL := F.filter fun p => ¬ num p = 2
    have hFH : FH = Hv := by
      apply le_antisymm (Finset.filter_subset_filter _ hFE)
      intro p hp
      exact Finset.mem_filter.mpr ⟨hHF hp, (Finset.mem_filter.mp hp).2⟩
    -- a light edge of `G_P` at a node `s ∈ S` joins `s` to its centre
    have huniq : ∀ e ∈ F, (Sum.inl e.1 ∈ S → Sum.inr e.2 = κ (Sum.inl e.1)) ∧
        (Sum.inr e.2 ∈ S → Sum.inl e.1 = κ (Sum.inr e.2)) := by
      intro e he
      rw [hFdef, gInduced, Finset.mem_filter] at he
      obtain ⟨-, Y, hY, h1, h2⟩ := he
      obtain ⟨c, _, hmem⟩ := hcenter Y hY
      have hk : κ (Sum.inl e.1) = κ (Sum.inr e.2) :=
        ((hmem _).mp h1).trans ((hmem _).mp h2).symm
      constructor
      · intro hs
        rcases hother _ _ hk with h | h
        · exact absurd h.symm (k4 _ hs)
        · exact h
      · intro hs
        rcases hother _ _ hk with h | h
        · rw [h, hk]
        · exact absurd (h.trans hk).symm (k4 _ hs)
    have hLS : FL.card ≤ S.card := by
      let f : V₁ × V₂ → V₁ ⊕ V₂ := fun e =>
        if Sum.inl e.1 ∈ S then Sum.inl e.1 else Sum.inr e.2
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        have hE := hFE he.1
        have h1 : num e = 1 := (hG.w12 e hE).resolve_right he.2
        rcases hG.lightS e hE h1 with h | h
        · simp only [f, if_pos h]; exact h
        · by_cases h' : Sum.inl e.1 ∈ S
          · simp only [f, if_pos h']; exact h'
          · simp only [f, if_neg h']; exact h
      · intro e he e' he' hee
        rw [Finset.mem_coe] at he he'
        have heF := (Finset.mem_filter.mp he).1
        have heF' := (Finset.mem_filter.mp he').1
        simp only [f] at hee
        by_cases h : Sum.inl e.1 ∈ S <;> by_cases h' : Sum.inl e'.1 ∈ S <;>
          simp only [h, h', if_true, if_false] at hee
        · have h1 := Sum.inl_injective hee
          have := (huniq e heF).1 h
          have h' := (huniq e' heF').1 h'
          rw [hee] at this
          rw [← h'] at this
          exact Prod.ext h1 (Sum.inr_injective this)
        · cases hee
        · cases hee
        · have h2 := Sum.inr_injective hee
          have hS : Sum.inr e.2 ∈ S := by
            have hE := hFE heF
            have hn : num e = 1 :=
              (hG.w12 e hE).resolve_right (Finset.mem_filter.mp he).2
            exact (hG.lightS e hE hn).resolve_left h
          have hS' : Sum.inr e'.2 ∈ S := hee ▸ hS
          have := (huniq e heF).2 hS
          have h'' := (huniq e' heF').2 hS'
          rw [hee] at this
          rw [← h''] at this
          exact Prod.ext (Sum.inl_injective this) h2
    have hcard : FL.card ≤ 2 * FH.card := by
      rw [hFH, ← hG.card]; exact hLS
    have hpos : 0 < FH.card + FL.card := by
      rw [Finset.card_filter_add_card_filter_not]
      exact hFne.card_pos
    rw [avg_eq hG hFE hFne]
    exact (two_thirds_le_iff _ _ hpos).mpr hcard

end GM
