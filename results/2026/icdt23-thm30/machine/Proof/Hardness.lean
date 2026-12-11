import Proof.Charact
import CslibFrontier.Computability.Complexity.Problems.Coloring

/-!
# NP-hardness: reduction from 3-colourability

For a graph `G`, the query `redQ G` has the negated atom `R(x)` and the positive atoms
`R(y)`, `Y(y, v)` and `X(x, v)` for every declared vertex `v`, `E(u, v)` for every edge between
distinct declared vertices, and a triangle `E(i, j)` (`i ≠ j < 3`) on three constants, which are
attached to `y` by `Y(y, i)` and to `x` by `X(x, i)`. Only `R(y)` can unify with `R(x)`, so the
bound is `k = 1`. Its tgd is one-bounded exactly when `G` is 3-colourable.
-/

open Problem Cslib.Complexity

namespace Problem

/-- The variable of vertex `v`. -/
def vv (v : ℕ) : Term := .var (ren 1 v)

/-- The negated atom `R(x)`. -/
def nAtom : Atom := ⟨0, [.var 0]⟩

/-- The atom `R(y)`. -/
def rAtom : Atom := ⟨0, [.var 1]⟩

/-- The pairs of distinct colours. -/
def colourPairs : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- The edges between distinct declared vertices. -/
def goodEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e => decide (e.1 ≠ e.2) && decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices)

/-- The positive atoms of the reduced query. -/
def posList (G : Graph) : List Atom :=
  [rAtom] ++
  G.vertices.map (fun v => ⟨2, [.var 1, vv v]⟩) ++
  G.vertices.map (fun v => ⟨3, [.var 0, vv v]⟩) ++
  (goodEdges G).map (fun e => ⟨1, [vv e.1, vv e.2]⟩) ++
  [0, 1, 2].map (fun i => ⟨2, [.var 1, .const i]⟩) ++
  [0, 1, 2].map (fun i => ⟨3, [.var 0, .const i]⟩) ++
  colourPairs.map (fun p => ⟨1, [.const p.1, .const p.2]⟩)

/-- The reduced query. -/
def redQ (G : Graph) : Query := ⟨(posList G).toFinset, {nAtom}⟩

theorem ren_one_ge (v : ℕ) : 2 ≤ ren 1 v := by
  by_contra h
  push Not at h
  have hb := bits_ren 1 v
  interval_cases (ren 1 v) <;> simp at hb

theorem mem_posList {G : Graph} {a : Atom} : a ∈ posList G ↔
    a = rAtom ∨ (∃ v ∈ G.vertices, a = ⟨2, [.var 1, vv v]⟩) ∨
    (∃ v ∈ G.vertices, a = ⟨3, [.var 0, vv v]⟩) ∨
    (∃ e ∈ goodEdges G, a = ⟨1, [vv e.1, vv e.2]⟩) ∨
    (∃ i < 3, a = ⟨2, [.var 1, .const i]⟩) ∨ (∃ i < 3, a = ⟨3, [.var 0, .const i]⟩) ∨
    (∃ i < 3, ∃ j < 3, i ≠ j ∧ a = ⟨1, [.const i, .const j]⟩) := by
  simp only [posList, List.mem_append, List.mem_singleton, List.mem_map, colourPairs,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((((((h | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨e, he, rfl⟩) | ⟨i, hi, rfl⟩) |
      ⟨i, hi, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, rfl⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ?_, rfl⟩))))
      rcases hi with rfl | rfl | rfl <;> norm_num
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ?_, rfl⟩)))))
      rcases hi with rfl | rfl | rfl <;> norm_num
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p.1, ?_, p.2, ?_, ?_, rfl⟩)))))
      all_goals rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro (h | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
      ⟨i, hi, j, hj, hij, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨i, ?_, rfl⟩))
      interval_cases i <;> simp
    · refine Or.inl (Or.inr ⟨i, ?_, rfl⟩)
      interval_cases i <;> simp
    · refine Or.inr ⟨(i, j), ?_, rfl⟩
      interval_cases i <;> interval_cases j <;> simp_all

theorem mem_goodEdges {G : Graph} {e : ℕ × ℕ} : e ∈ goodEdges G ↔
    e ∈ G.edges ∧ e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  simp [goodEdges, and_assoc]

/-! ### The easy facts: `CQ¹¬` and the bound -/

theorem redQ_inCQ1 (G : Graph) : (redQ G).InCQ1 := by
  refine ⟨?_, by simp [redQ]⟩
  intro b hb v hv
  simp only [redQ, Finset.mem_singleton] at hb
  subst hb
  simp only [nAtom, List.mem_singleton, Term.var.injEq] at hv
  subst hv
  refine ⟨⟨3, [.var 0, .const 0]⟩, ?_, by simp⟩
  simp only [redQ, List.mem_toFinset, mem_posList]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by norm_num, rfl⟩)))))

theorem canUnify_pred {a b : Atom} (h : CanUnify a b) : a.pred = b.pred := by
  obtain ⟨σ, τ, h⟩ := h
  have := congrArg Atom.pred h
  simpa using this

theorem redQ_numUnifiable (G : Graph) : (redQ G).numUnifiable ≤ 1 := by
  have hsub : {a : Atom | a ∈ (redQ G).pos ∧ ∃ b ∈ (redQ G).neg, CanUnify a b} ⊆ {rAtom} := by
    rintro a ⟨ha, b, hb, hc⟩
    simp only [redQ, Finset.mem_singleton] at hb
    subst hb
    have hp := canUnify_pred hc
    simp only [redQ, List.mem_toFinset, mem_posList] at ha
    simp only [Set.mem_singleton_iff]
    rcases ha with h | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ |
      ⟨i, -, j, -, -, rfl⟩
    · exact h
    all_goals simp [nAtom] at hp
  calc (redQ G).numUnifiable ≤ ({rAtom} : Set Atom).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

/-! ### Colourable graphs give one-bounded queries -/

theorem tset_pred {P : Finset Atom} {n : Atom} {D : Set GroundAtom} {g : GroundAtom}
    (h : g ∈ Tset P n D) : g.pred = n.pred := by
  obtain ⟨τ, -, rfl⟩ := h
  rfl

theorem inCQ1HT_of_colourable {G : Graph} (hG : G ∈ ThreeColoring) : (redQ G).InCQ1HT := by
  classical
  obtain ⟨c, hc3, hcadj⟩ := mem_KColoring_iff.1 hG
  apply HT_of_closure (redQ_inCQ1 G) rfl
  intro F τ hτ
  -- atoms whose predicate is not `R` are in `F`
  have hF : ∀ a ∈ (redQ G).pos, a.pred ≠ 0 → a.ground τ ∈ F := by
    intro a ha hp
    rcases hτ a ha with h | h
    · exact h
    · exact absurd (tset_pred h) hp
  have hR : rAtom ∈ (redQ G).pos := by simp [redQ, mem_posList]
  have hpos : ∀ a, a ∈ (redQ G).pos ↔ a ∈ posList G := by simp [redQ]
  right
  rcases hτ rAtom hR with h0 | ⟨τ₁, hτ₁, he⟩
  · -- every positive atom is sent into `F`
    refine ⟨τ, fun a ha => ?_, rfl⟩
    by_cases hp : a.pred = 0
    · have : a = rAtom := by
        rw [hpos, mem_posList] at ha
        rcases ha with h | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ |
          ⟨i, -, j, -, -, rfl⟩
        · exact h
        all_goals simp at hp
      subst this; exact h0
    · exact hF a ha hp
  · -- `R(τ y)` was derived by `τ₁`
    have hy : τ₁ 0 = τ 1 := by
      have := congrArg GroundAtom.args he
      simpa [nAtom, rAtom] using this
    let τ₂ : ℕ → GroundTerm := fun w =>
      if w = 0 then τ 0 else if w = 1 then τ₁ 1 else
        if h : ∃ v, ren 1 v = w then GroundTerm.const (c (Classical.choose h)) else τ w
    have hτ₂v : ∀ v, τ₂ (ren 1 v) = GroundTerm.const (c v) := by
      intro v
      have h2 := ren_one_ge v
      have h : ∃ v', ren 1 v' = ren 1 v := ⟨v, rfl⟩
      simp only [τ₂, if_neg (show ren 1 v ≠ 0 by omega), if_neg (show ren 1 v ≠ 1 by omega),
        dif_pos h]
      rw [(ren_inj (Classical.choose_spec h)).2]
    have hτ₂0 : τ₂ 0 = τ 0 := by simp [τ₂]
    have hτ₂1 : τ₂ 1 = τ₁ 1 := by simp [τ₂]
    refine ⟨τ₂, fun a ha => ?_, ?_⟩
    · have hτ₁a : ∀ b ∈ posList G, b.ground τ₁ ∈ F := fun b hb => hτ₁ b ((hpos b).2 hb)
      have hτa : ∀ b ∈ posList G, b.pred ≠ 0 → b.ground τ ∈ F :=
        fun b hb hp => hF b ((hpos b).2 hb) hp
      rw [hpos, mem_posList] at ha
      rcases ha with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩ | ⟨i, hi, rfl⟩ |
        ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, rfl⟩
      · have := hτ₁a rAtom (by simp [mem_posList])
        simpa [rAtom, Atom.ground, hτ₂1] using this
      · have := hτ₁a ⟨2, [.var 1, .const (c v)]⟩ (by
          rw [mem_posList]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c v, hc3 v hv, rfl⟩)))))
        simpa [Atom.ground, vv, hτ₂1, hτ₂v] using this
      · have := hτa ⟨3, [.var 0, .const (c v)]⟩ (by
          rw [mem_posList]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c v, hc3 v hv, rfl⟩)))))) (by simp)
        simpa [Atom.ground, vv, hτ₂0, hτ₂v] using this
      · obtain ⟨hE, hne, h1, h2⟩ := mem_goodEdges.1 he
        have hadj : G.toSimpleGraph.Adj e.1 e.2 := Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl hE⟩
        have := hτa ⟨1, [.const (c e.1), .const (c e.2)]⟩ (by
          rw [mem_posList]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c e.1, hc3 _ h1, c e.2, hc3 _ h2,
            hcadj _ h1 _ h2 hadj, rfl⟩)))))) (by simp)
        simpa [Atom.ground, vv, hτ₂v] using this
      · have := hτ₁a ⟨2, [.var 1, .const i]⟩ (by
          rw [mem_posList]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))
        simpa [Atom.ground, hτ₂1] using this
      · have := hτa ⟨3, [.var 0, .const i]⟩ (by
          rw [mem_posList]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))) (by simp)
        simpa [Atom.ground, hτ₂0] using this
      · have := hτa ⟨1, [.const i, .const j]⟩ (by
          rw [mem_posList]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hij, rfl⟩)))))) (by simp)
        simpa [Atom.ground] using this
    · simp [nAtom, Atom.ground, hτ₂0]

/-! ### One-bounded queries come from colourable graphs -/

/-- An unfolding of `q` with respect to `a₀`, with substitutions `μo` for the original atoms and
`μc` for the copy, is contained in `q`. -/
theorem contained_unfold {q : Query} {n a₀ : Atom} (hn : q.neg = {n}) (ha₀ : a₀ ∈ q.pos)
    (μo μc : ℕ → Term) (hμ : a₀.subst μo = n.subst μc) :
    Contained ⟨(q.pos.erase a₀).image (Atom.subst μo) ∪ q.pos.image (Atom.subst μc),
      {n.subst μo}⟩ q := by
  classical
  rintro D ⟨τ, hτp, hτn⟩
  by_contra hq
  rw [trueIn_iff_of_neg hn] at hq
  push Not at hq
  have hc : n.ground (fun v => (μc v).ground τ) ∈ D := by
    apply hq
    intro a ha
    rw [← Atom.ground_subst]
    exact hτp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have ho : n.ground (fun v => (μo v).ground τ) ∈ D := by
    apply hq
    intro a ha
    rw [← Atom.ground_subst]
    by_cases h : a = a₀
    · subst h
      rw [hμ, Atom.ground_subst]
      exact hc
    · exact hτp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h, ha⟩)))
  rw [← Atom.ground_subst] at ho
  exact hτn _ (Finset.mem_singleton_self _) ho

/-- Substitution of the original atoms. -/
def μo : ℕ → Term := fun w => .var (2 * w)

/-- Substitution of the copy. -/
def μc : ℕ → Term := fun w => if w = 0 then .var 2 else .var (2 * w + 1)

theorem colourable_of_inCQ1HT {G : Graph} (h : (redQ G).InCQ1HT) : G ∈ ThreeColoring := by
  classical
  have hR : rAtom ∈ (redQ G).pos := by simp [redQ, mem_posList]
  let q₁ : Query := ⟨((redQ G).pos.erase rAtom).image (Atom.subst μo) ∪
      (redQ G).pos.image (Atom.subst μc), {nAtom.subst μo}⟩
  have hcont : Contained q₁ (redQ G) := contained_unfold rfl hR μo μc (by
    simp [rAtom, nAtom, Atom.subst, μo, μc])
  have hq₁ : q₁.InCQ1 := by
    refine ⟨?_, by simp [q₁]⟩
    intro b hb v hv
    simp only [q₁, Finset.mem_singleton] at hb
    subst hb
    simp only [nAtom, μo, Atom.subst, List.map, Term.subst_var', List.mem_singleton,
      Term.var.injEq] at hv
    subst hv
    refine ⟨Atom.subst μo ⟨3, [.var 0, .const 0]⟩, ?_, by simp [Atom.subst, μo]⟩
    refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨by
      simp [rAtom], ?_⟩))
    simp only [redQ, List.mem_toFinset, mem_posList]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by norm_num, rfl⟩)))))
  have hpos : ∀ a, a ∈ (redQ G).pos ↔ a ∈ posList G := by simp [redQ]
  have hmem₁ : ∀ a, a ∈ q₁.pos ↔ (a ∈ (posList G).map (Atom.subst μo) ∧
      ∃ b ∈ posList G, b ≠ rAtom ∧ b.subst μo = a) ∨ a ∈ (posList G).map (Atom.subst μc) := by
    intro a
    simp only [q₁, Finset.mem_union, Finset.mem_image, Finset.mem_erase, hpos, List.mem_map]
    constructor
    · rintro (⟨b, ⟨hb1, hb2⟩, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨⟨b, hb2, rfl⟩, b, hb2, hb1, rfl⟩
      · exact Or.inr ⟨b, hb, rfl⟩
    · rintro (⟨-, b, hb, hb1, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨b, ⟨hb1, hb⟩, rfl⟩
      · exact Or.inr ⟨b, hb, rfl⟩
  rcases ((inCQ1HT_iff _).1 h).2 q₁ hq₁ hcont with ⟨σ, hσp, hσn⟩ | ⟨a, ha1, ha2⟩
  · -- a homomorphism gives a colouring
    have hσ0 : σ 0 = .var 0 := by
      have := hσn nAtom (by simp [redQ])
      simp only [q₁, Finset.mem_singleton] at this
      simpa [nAtom, Atom.subst, μo] using this
    have hσ1 : σ 1 = .var 3 := by
      have := (hmem₁ _).1 (hσp rAtom hR)
      simp only [List.mem_map, mem_posList] at this
      rcases this with ⟨-, b, hb, hbR, he⟩ | ⟨b, hb, he⟩
      · rcases hb with rfl | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ |
          ⟨i, -, j, -, -, rfl⟩
        · exact absurd rfl hbR
        all_goals simp [rAtom, Atom.subst] at he
      · rcases hb with rfl | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ |
          ⟨i, -, j, -, -, rfl⟩
        · simpa [rAtom, Atom.subst, μc] using he.symm
        all_goals simp [rAtom, Atom.subst] at he
    -- every vertex is sent to a constant below 3
    have hcol : ∀ v ∈ G.vertices, ∃ i < 3, σ (ren 1 v) = .const i := by
      intro v hv
      have hY := (hmem₁ _).1 (hσp ⟨2, [.var 1, vv v]⟩ ((hpos _).2 (by
        rw [mem_posList]; exact Or.inr (Or.inl ⟨v, hv, rfl⟩))))
      have hX := (hmem₁ _).1 (hσp ⟨3, [.var 0, vv v]⟩ ((hpos _).2 (by
        rw [mem_posList]; exact Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩)))))
      simp only [List.mem_map, mem_posList] at hY hX
      -- from `X(x, v)`, the image is `var (2 * ren 1 w)` or a constant
      have hX' : (∃ w, σ (ren 1 v) = .var (2 * ren 1 w)) ∨ ∃ i < 3, σ (ren 1 v) = .const i := by
        rcases hX with ⟨-, b, hb, -, he⟩ | ⟨b, hb, he⟩
        · rcases hb with rfl | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, hi, rfl⟩ |
            ⟨i, hi, rfl⟩ | ⟨i, -, j, -, -, rfl⟩
          all_goals simp [Atom.subst, rAtom, vv, μo, hσ0] at he
          · exact Or.inl ⟨w, he.symm⟩
          · exact Or.inr ⟨i, hi, he.symm⟩
        · rcases hb with rfl | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, hi, rfl⟩ |
            ⟨i, hi, rfl⟩ | ⟨i, -, j, -, -, rfl⟩
          all_goals simp [Atom.subst, rAtom, vv, μc, hσ0] at he
      rcases hX' with ⟨w, hw⟩ | hi
      · exfalso
        rcases hY with ⟨-, b, hb, -, he⟩ | ⟨b, hb, he⟩
        · rcases hb with rfl | ⟨w', -, rfl⟩ | ⟨w', -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, hi, rfl⟩ |
            ⟨i, hi, rfl⟩ | ⟨i, -, j, -, -, rfl⟩
          all_goals simp [Atom.subst, rAtom, vv, μo, hσ1] at he
        · rcases hb with rfl | ⟨w', -, rfl⟩ | ⟨w', -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, hi, rfl⟩ |
            ⟨i, hi, rfl⟩ | ⟨i, -, j, -, -, rfl⟩
          all_goals simp [Atom.subst, rAtom, vv, μc, hσ1, hw] at he
          · have h2 := ren_one_ge w'
            rw [if_neg (by omega)] at he
            simp only [Term.var.injEq] at he
            omega
      · exact hi
    choose! c hc3 hcv using hcol
    apply mem_KColoring_iff.2
    refine ⟨c, hc3, fun u hu v hv hadj => ?_⟩
    obtain ⟨hne, he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 hadj
    -- the edge atom
    have key : ∀ e ∈ G.edges, e.1 ≠ e.2 → e.1 ∈ G.vertices → e.2 ∈ G.vertices →
        c e.1 ≠ c e.2 := by
      intro e he hne h1 h2
      have hE := (hmem₁ _).1 (hσp ⟨1, [vv e.1, vv e.2]⟩ ((hpos _).2 (by
        rw [mem_posList]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, mem_goodEdges.2 ⟨he, hne, h1, h2⟩, rfl⟩))))))
      simp only [List.mem_map, mem_posList] at hE
      have hs : Atom.subst σ ⟨1, [vv e.1, vv e.2]⟩ =
          ⟨1, [.const (c e.1), .const (c e.2)]⟩ := by
        simp [Atom.subst, vv, hcv _ h1, hcv _ h2]
      rw [hs] at hE
      rcases hE with ⟨-, b, hb, -, he'⟩ | ⟨b, hb, he'⟩
      · rcases hb with rfl | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨e', -, rfl⟩ | ⟨i, -, rfl⟩ |
          ⟨i, -, rfl⟩ | ⟨i, -, j, -, hij, rfl⟩
        all_goals simp [Atom.subst, rAtom, vv, μo] at he'
        · rw [← he'.1, ← he'.2]; exact hij
      · rcases hb with rfl | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨e', -, rfl⟩ | ⟨i, -, rfl⟩ |
          ⟨i, -, rfl⟩ | ⟨i, -, j, -, hij, rfl⟩
        all_goals simp [Atom.subst, rAtom, vv, μc] at he'
        · split_ifs at he' <;> simp at he'
        · rw [← he'.1, ← he'.2]; exact hij
    rcases he with he | he
    · exact key (u, v) he hne hu hv
    · exact (key (v, u) he (Ne.symm hne) hv hu).symm
  · -- no contradiction in the unfolding
    exfalso
    simp only [q₁, Finset.mem_singleton] at ha2
    subst ha2
    rcases (hmem₁ _).1 ha1 with ⟨-, b, hb, hbR, he⟩ | h'
    · rw [mem_posList] at hb
      rcases hb with rfl | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ |
        ⟨i, -, j, -, -, rfl⟩
      · exact hbR rfl
      all_goals simp [Atom.subst, nAtom] at he
    · obtain ⟨b, hb, he⟩ := List.mem_map.1 h'
      rw [mem_posList] at hb
      rcases hb with rfl | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ |
        ⟨i, -, j, -, -, rfl⟩
      all_goals simp [Atom.subst, nAtom, rAtom, μo, μc] at he

theorem redQ_isYes_iff (G : Graph) : IsYes 1 (redQ G) ↔ G ∈ ThreeColoring := by
  constructor
  · rintro ⟨-, -, h⟩
    exact colourable_of_inCQ1HT h
  · intro h
    exact ⟨redQ_inCQ1 G, redQ_numUnifiable G, inCQ1HT_of_colourable h⟩

end Problem
