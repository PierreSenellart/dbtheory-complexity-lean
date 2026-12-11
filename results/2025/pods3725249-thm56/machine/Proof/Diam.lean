import Proof.DiamRow
import Proof.WalkFacts

/-!
# Hamiltonian paths of the diamond graph and permutations

The arcs of the diamond graph, coded as facts through an injective code `cd` of the nodes, form
the set `Hs`. A simple walk from `top 0` to `fin` with `10 |R| + 2 n + 1` arcs visits every node,
so its arcs satisfy `Ham`.
-/

namespace Proof

open Problem

namespace Diam

variable (R : List (ℕ × ℕ)) (n : ℕ)

/-- The arcs of row `r`. -/
def rowEdges (r : ℕ) : List (Node × Node) :=
  [(.top r, .row r 0), (.top r, .row r 8), (.row r 0, .top (r + 1)), (.row r 8, .top (r + 1)),
    (.row r 2, .cu (rU R r)), (.cu (rU R r), .row r 3), (.row r 5, .cv (rV R r)),
    (.cv (rV R r), .row r 6)] ++
  (List.range 8).flatMap fun a => [(.row r a, .row r (a + 1)), (.row r (a + 1), .row r a)]

/-- The arcs of the diamond graph. -/
def edgeList : List (Node × Node) :=
  (List.range R.length).flatMap (rowEdges R) ++ [(.top R.length, .fin)]

variable {R n}

lemma mem_rowEdges {r : ℕ} {x y : Node} : (x, y) ∈ rowEdges R r ↔
    (x = .top r ∧ (y = .row r 0 ∨ y = .row r 8)) ∨
    ((x = .row r 0 ∨ x = .row r 8) ∧ y = .top (r + 1)) ∨
    (x = .row r 2 ∧ y = .cu (rU R r)) ∨ (x = .cu (rU R r) ∧ y = .row r 3) ∨
    (x = .row r 5 ∧ y = .cv (rV R r)) ∨ (x = .cv (rV R r) ∧ y = .row r 6) ∨
    (∃ a < 8, (x = .row r a ∧ y = .row r (a + 1)) ∨ (x = .row r (a + 1) ∧ y = .row r a)) := by
  simp only [rowEdges, List.mem_append, List.mem_cons, Prod.mk.injEq, List.mem_flatMap,
    List.mem_range, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with h | ⟨a, ha, h⟩
    · rcases h with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> simp
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, Or.inl h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, Or.inr h⟩)))))
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨a, ha, h | h⟩)
    all_goals first
      | simp
      | exact Or.inr ⟨a, ha, Or.inl h⟩
      | exact Or.inr ⟨a, ha, Or.inr h⟩

lemma mem_edgeList {x y : Node} : (x, y) ∈ edgeList R ↔ IsEdge R x y := by
  simp only [edgeList, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton,
    Prod.mk.injEq, mem_rowEdges]
  constructor
  · rintro (⟨r, hr, h⟩ | ⟨rfl, rfl⟩)
    · rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [IsEdge, hr] <;> omega
    · simp [IsEdge]
  · intro h
    cases x <;> cases y <;> simp only [IsEdge] at h
    · obtain ⟨rfl, hr, rfl | rfl⟩ := h
      · exact Or.inl ⟨_, hr, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · exact Or.inl ⟨_, hr, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact Or.inr ⟨by rw [h], rfl⟩
    · obtain ⟨rfl, hr, rfl | rfl⟩ := h
      · exact Or.inl ⟨_, hr, Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)⟩
      · exact Or.inl ⟨_, hr, Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)⟩
    · rename_i r a r' a'
      obtain ⟨rfl, hr, ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩ := h
      · exact Or.inl ⟨_, hr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩)))))⟩
      · exact Or.inl ⟨_, hr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨a', ha, Or.inr ⟨rfl, rfl⟩⟩)))))⟩
    · obtain ⟨hr, rfl, rfl⟩ := h
      exact Or.inl ⟨_, hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · obtain ⟨hr, rfl, rfl⟩ := h
      exact Or.inl ⟨_, hr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · obtain ⟨hr, rfl, rfl⟩ := h
      exact Or.inl ⟨_, hr, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · obtain ⟨hr, rfl, rfl⟩ := h
      exact Or.inl ⟨_, hr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩

/-! ### Coding the arcs as facts -/

variable (cd : Node → ℕ)

/-- The fact of an arc. -/
def cdE (e : Node × Node) : Fact := (0, cd e.1, cd e.2)

/-- The arcs used by a list of facts. -/
def usedOf (p : List Fact) (x y : Node) : Prop := cdE cd (x, y) ∈ p

variable (R) in
/-- The arcs of the diamond graph, as facts. -/
def Hs : Finset Fact := ((edgeList R).map (cdE cd)).toFinset

variable {cd}
variable (hcd : Function.Injective cd)
include hcd

lemma cdE_injective : Function.Injective (cdE cd) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [cdE, Prod.mk.injEq, true_and] at h
  rw [hcd h.1, hcd h.2]

omit hcd in
lemma mem_Hs {f : Fact} : f ∈ Hs R cd ↔ ∃ x y, IsEdge R x y ∧ f = cdE cd (x, y) := by
  simp only [Hs, List.mem_toFinset, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨x, y, h, rfl⟩; exact ⟨x, y, mem_edgeList.1 h, rfl⟩
  · rintro ⟨x, y, h, rfl⟩; exact ⟨x, y, mem_edgeList.2 h, rfl⟩

lemma cdE_mem_Hs {x y : Node} : cdE cd (x, y) ∈ Hs R cd ↔ IsEdge R x y := by
  rw [mem_Hs]
  constructor
  · rintro ⟨x', y', h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ cdE_injective hcd he
    exact h
  · intro h; exact ⟨x, y, h, rfl⟩

omit hcd in
lemma card_Vset_le : (Vset R n).card ≤ 10 * R.length + 2 * n + 2 := by
  unfold Vset
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := (Finset.card_union_le ((Finset.range (R.length + 1)).image Node.top ∪
    ((Finset.range R.length ×ˢ Finset.range 9).image fun p => Node.row p.1 p.2) ∪
    (Finset.range n).image Node.cu) ((Finset.range n).image Node.cv))
  have h2 := (Finset.card_union_le ((Finset.range (R.length + 1)).image Node.top ∪
    ((Finset.range R.length ×ˢ Finset.range 9).image fun p => Node.row p.1 p.2))
    ((Finset.range n).image Node.cu))
  have h3 := (Finset.card_union_le ((Finset.range (R.length + 1)).image Node.top)
    ((Finset.range R.length ×ˢ Finset.range 9).image fun p => Node.row p.1 p.2))
  have h4 := Finset.card_image_le (s := Finset.range (R.length + 1)) (f := Node.top)
  have h5 := Finset.card_image_le (s := Finset.range R.length ×ˢ Finset.range 9)
    (f := fun p => Node.row p.1 p.2)
  have h6 := Finset.card_image_le (s := Finset.range n) (f := Node.cu)
  have h7 := Finset.card_image_le (s := Finset.range n) (f := Node.cv)
  simp only [Finset.card_range, Finset.card_product, Finset.card_singleton] at *
  omega

/-! ### Long simple walks are Hamiltonian -/

omit hcd in
lemma nodup_vertices {a b : ℕ} {p : List Fact} (hp : SW a p b) (hab : a ≠ b) :
    (a :: p.map Fact.tgt).Nodup :=
  List.nodup_cons.2 ⟨hp.start_not_mem_tgt hab, hp.2.2.2⟩

omit hcd in
lemma getElem_vertices {a b : ℕ} {p : List Fact} (hp : IsWalk a p b) (i : ℕ)
    (hi : i < p.length) :
    p[i].src = (a :: p.map Fact.tgt)[i]'(by simp; omega) ∧
      p[i].tgt = (a :: p.map Fact.tgt)[i + 1]'(by simp; omega) := by
  refine ⟨?_, by simp⟩
  have h := map_src_eq hp
  have : (p.map Fact.src)[i]'(by simpa using hi) = p[i].src := by simp
  rw [← this]
  simp only [h, List.getElem_dropLast]

theorem ham_of_long {p : List Fact} (hR : InRange R n)
    (hp : SWin (Hs R cd) (cd (.top 0)) (cd .fin) p)
    (hlen : p.length = 10 * R.length + 2 * n + 1) :
    Ham R n (usedOf cd p) := by
  obtain ⟨hsw, hHs⟩ := hp
  have hne : cd (.top 0) ≠ cd .fin := fun h => by simpa using hcd h
  have hdec : ∀ f ∈ p, ∃ x y, IsEdge R x y ∧ f = cdE cd (x, y) :=
    fun f hf => mem_Hs.1 (hHs f hf)
  have hvis := nodup_vertices hsw hne
  -- every node is visited
  have hall : ∀ v ∈ Vset R n, cd v ∈ cd (.top 0) :: p.map Fact.tgt := by
    classical
    have hsub : (cd (.top 0) :: p.map Fact.tgt).toFinset ⊆ (Vset R n).image cd := by
      intro z hz
      rw [List.mem_toFinset, List.mem_cons] at hz
      rw [Finset.mem_image]
      rcases hz with rfl | hz
      · exact ⟨_, top_mem (by omega), rfl⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hz
        obtain ⟨x, y, he, rfl⟩ := hdec f hf
        exact ⟨y, he.mem_right hR, rfl⟩
    have hcard : (Vset R n).image cd = (cd (.top 0) :: p.map Fact.tgt).toFinset := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [List.toFinset_card_of_nodup hvis, Finset.card_image_of_injective _ hcd]
      simp only [List.length_cons, List.length_map, hlen]
      have := card_Vset_le (R := R) (n := n)
      omega
    intro v hv
    have : cd v ∈ (Vset R n).image cd := Finset.mem_image_of_mem cd hv
    rw [hcard, List.mem_toFinset] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact (cdE_mem_Hs hcd).1 (hHs _ h)
  · intro x y y' h h'
    have := List.inj_on_of_nodup_map hsw.2.2.1 h h' rfl
    exact (Prod.mk.injEq _ _ _ _ ▸ cdE_injective hcd this).2
  · intro x x' y h h'
    have := List.inj_on_of_nodup_map hsw.2.2.2 h h' rfl
    exact (Prod.mk.injEq _ _ _ _ ▸ cdE_injective hcd this).1
  · intro v hv hvf
    have hm := hall v hv
    have hlast : (cd (.top 0) :: p.map Fact.tgt).getLast (by simp) = cd .fin := by
      rw [List.getLast_cons (by simpa using hsw.2.1), List.getLast_map]
      exact hsw.1.getLast_tgt hsw.2.1
    have hsplit := List.dropLast_append_getLast (l := cd (.top 0) :: p.map Fact.tgt) (by simp)
    rw [hlast, ← map_src_eq hsw.1] at hsplit
    rw [← hsplit, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · obtain ⟨f, hf, hfv⟩ := List.mem_map.1 hm
      obtain ⟨x, y, he, rfl⟩ := hdec f hf
      have : x = v := hcd hfv
      subst this
      exact ⟨y, hf⟩
    · exact absurd (hcd hm) hvf
  · intro v hv hv0
    have hm := hall v hv
    rcases List.mem_cons.1 hm with hm | hm
    · exact absurd (hcd hm) hv0
    · obtain ⟨f, hf, hfv⟩ := List.mem_map.1 hm
      obtain ⟨x, y, he, rfl⟩ := hdec f hf
      have : y = v := hcd hfv
      subst this
      exact ⟨x, hf⟩
  · intro x y h h'
    obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem h
    obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem h'
    have hvi := getElem_vertices hsw.1 i hi
    have hvj := getElem_vertices hsw.1 j hj
    rw [hfi] at hvi
    rw [hfj] at hvj
    simp only [cdE] at hvi hvj
    -- `x` is at positions `i` and `j + 1`, `y` at positions `i + 1` and `j`
    have h1 := (hvis.getElem_inj_iff (i := i) (j := j + 1) (hi := by simp; omega)
      (hj := by simp; omega)).1 (hvi.1.symm.trans hvj.2)
    have h2 := (hvis.getElem_inj_iff (i := i + 1) (j := j) (hi := by simp; omega)
      (hj := by simp; omega)).1 (hvi.2.symm.trans hvj.1)
    omega

end Diam

end Proof
