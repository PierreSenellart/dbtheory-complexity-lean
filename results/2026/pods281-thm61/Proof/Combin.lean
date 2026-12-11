import Problem

/-!
# The combinatorial core of the reduction

An abstract 3-dimensional matching instance `(X, Y, Z, T)` over an index type `ι`, together
with an injective assignment `val` of data values to the pairs (value class, element), gives
the database

* `T(val(x, a), val(y₁, b), val(z₁, c), val(y₂, b), val(z₂, c))` (relation name `0`) for each
  triple `(a, b, c) ∈ T`;
* `U(val(κ, a))` (relation name `1`) for each value class `κ` and element `a` of its class.

For the fixed query `Q(x₀,…,x₄) ← T(x₀,…,x₄), U(x₀), …, U(x₄)`, a `k`-subset of answers with
`k = |X|` reaches the threshold `3|X| + |Y| + |Z|` (`V_elem`, `V_pos`), `4|X| + |Y| + |Z|`
(`V_{Q,D}`), or `1` (the weighted ones, with weight `1 / ν₂(v)` and every value of 2-adic
valuation `3|X| + |Y| + |Z|`) exactly when `T` contains a perfect matching.
-/

namespace Proof

open Problem

/-- The value classes: the first coordinate, and two copies of each of the two others. -/
inductive VC
  | x
  | y1
  | z1
  | y2
  | z2
  deriving DecidableEq

instance : Fintype VC where
  elems := {.x, .y1, .z1, .y2, .z2}
  complete := by intro c; cases c <;> decide

theorem VC.sum_univ {M : Type} [AddCommMonoid M] (f : VC → M) :
    ∑ c, f c = f .x + f .y1 + f .z1 + f .y2 + f .z2 := by
  rw [show (Finset.univ : Finset VC) = {.x, .y1, .z1, .y2, .z2} from rfl]
  simp [Finset.sum_insert, add_assoc]

/-- The position (from `0`) of a value class in the answers. -/
def VC.idx : VC → ℕ
  | .x => 0
  | .y1 => 1
  | .z1 => 2
  | .y2 => 3
  | .z2 => 4

theorem VC.idx_injective : Function.Injective VC.idx := by
  intro a b h; cases a <;> cases b <;> simp_all [VC.idx]

/-- The coordinate of a triple that a value class reads. -/
def coord {ι : Type} : VC → ι × ι × ι → ι
  | .x, t => t.1
  | .y1, t => t.2.1
  | .y2, t => t.2.1
  | .z1, t => t.2.2
  | .z2, t => t.2.2

/-! ### The fixed part -/

/-- The schema: relation `0` (the triples) of arity `5`, relation `1` (the values) of arity
`1`. -/
def schema : Schema := ⟨{0, 1}, fun n => if n = 0 then 5 else 1⟩

/-- The query `Q(x₀,…,x₄) ← T(x₀,…,x₄), U(x₀), U(x₁), U(x₂), U(x₃), U(x₄)`. -/
def query : CQ :=
  ⟨[0, 1, 2, 3, 4], [(0, [0, 1, 2, 3, 4]), (1, [0]), (1, [1]), (1, [2]), (1, [3]), (1, [4])]⟩

theorem query_isOver : query.IsOver schema := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [query, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [schema]
  · intro x hx
    refine ⟨(0, [0, 1, 2, 3, 4]), by simp [query], ?_⟩
    simpa [query] using hx

/-- The weight `1 / ν₂(v)` (the exponent of `2` in `v`) of the weighted cases. -/
noncomputable def wE (v : ℕ) : NNReal := ((v.factorization 2 : ℕ) : NNReal)⁻¹

/-- The weight of a pair (value, position): the weight of the value. -/
noncomputable def wP (p : ℕ × ℕ) : NNReal := wE p.1

/-- The fixed part, for a volume assignment. -/
def param (V : VolumeAssignment) : Param := ⟨schema, V, query, query_isOver⟩

/-! ### The database -/

section Db

variable {ι : Type} [DecidableEq ι]

/-- The class of elements a value class ranges over. -/
def cls (X Y Z : Finset ι) : VC → Finset ι
  | .x => X
  | .y1 => Y
  | .y2 => Y
  | .z1 => Z
  | .z2 => Z

/-- The answer list of a triple. -/
def tl (val : VC → ι → ℕ) (t : ι × ι × ι) : List ℕ :=
  [val .x t.1, val .y1 t.2.1, val .z1 t.2.2, val .y2 t.2.1, val .z2 t.2.2]

/-- The pairs (value class, element of the class). -/
def vals (X Y Z : Finset ι) : Finset (VC × ι) :=
  Finset.univ.biUnion fun c => (cls X Y Z c).image fun a => (c, a)

theorem mem_vals {X Y Z : Finset ι} {p : VC × ι} : p ∈ vals X Y Z ↔ p.2 ∈ cls X Y Z p.1 := by
  obtain ⟨c, a⟩ := p
  simp [vals]

/-- The database. -/
def db (val : VC → ι → ℕ) (X Y Z : Finset ι) (T : Finset (ι × ι × ι)) : Database :=
  T.image (fun t => ((0 : ℕ), tl val t)) ∪ (vals X Y Z).image fun p => ((1 : ℕ), [val p.1 p.2])

/-- The pairs (value class, coordinate) used by a set of triples. -/
def pr (S : Finset (ι × ι × ι)) : Finset (VC × ι) :=
  Finset.univ.biUnion fun c => (S.image (coord c)).image fun a => (c, a)

theorem mem_pr {S : Finset (ι × ι × ι)} {p : VC × ι} :
    p ∈ pr S ↔ ∃ t ∈ S, coord p.1 t = p.2 := by
  obtain ⟨c, a⟩ := p
  simp [pr]

theorem card_pr (S : Finset (ι × ι × ι)) :
    (pr S).card = (S.image (coord .x)).card + 2 * (S.image (coord .y1)).card +
      2 * (S.image (coord .z1)).card := by
  rw [pr, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (Prod.mk_right_injective _)]
    rw [VC.sum_univ]
    have h1 : S.image (coord (ι := ι) .y2) = S.image (coord .y1) := rfl
    have h2 : S.image (coord (ι := ι) .z2) = S.image (coord .z1) := rfl
    rw [h1, h2]
    ring
  · intro c _ c' _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩ ⟨a', -, h⟩
    exact hne (congrArg Prod.fst h).symm

variable {val : VC → ι → ℕ} {X Y Z : Finset ι} {T : Finset (ι × ι × ι)}

/-- The hypotheses: the triples lie in the classes, and `val` is injective on the pairs. -/
structure Good (val : VC → ι → ℕ) (X Y Z : Finset ι) (T : Finset (ι × ι × ι)) : Prop where
  hT : ∀ t ∈ T, t.1 ∈ X ∧ t.2.1 ∈ Y ∧ t.2.2 ∈ Z
  inj : ∀ p ∈ vals X Y Z, ∀ q ∈ vals X Y Z, val p.1 p.2 = val q.1 q.2 → p = q

theorem Good.coord_mem (h : Good val X Y Z T) {t : ι × ι × ι} (ht : t ∈ T) (c : VC) :
    (c, coord c t) ∈ vals X Y Z := by
  rw [mem_vals]
  obtain ⟨h1, h2, h3⟩ := h.hT t ht
  cases c <;> assumption

theorem Good.pr_subset (h : Good val X Y Z T) {S : Finset (ι × ι × ι)} (hS : S ⊆ T) :
    pr S ⊆ vals X Y Z := by
  intro p hp
  obtain ⟨t, ht, he⟩ := mem_pr.mp hp
  obtain ⟨c, a⟩ := p
  simp only at he
  subst he
  exact h.coord_mem (hS ht) c

theorem mem_tl {t : ι × ι × ι} {v : ℕ} : v ∈ tl val t ↔ ∃ c, v = val c (coord c t) := by
  simp only [tl, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h)
    exacts [⟨.x, h⟩, ⟨.y1, h⟩, ⟨.z1, h⟩, ⟨.y2, h⟩, ⟨.z2, h⟩]
  · rintro ⟨c, h⟩
    cases c <;> simp_all [coord]

theorem Good.tl_inj (h : Good val X Y Z T) {t t' : ι × ι × ι} (ht : t ∈ T) (ht' : t' ∈ T)
    (he : tl val t = tl val t') : t = t' := by
  simp only [tl, List.cons.injEq, and_true] at he
  obtain ⟨e1, e2, e3, -, -⟩ := he
  have k1 := h.inj _ (h.coord_mem ht .x) _ (h.coord_mem ht' .x) e1
  have k2 := h.inj _ (h.coord_mem ht .y1) _ (h.coord_mem ht' .y1) e2
  have k3 := h.inj _ (h.coord_mem ht .z1) _ (h.coord_mem ht' .z1) e3
  simp only [coord, Prod.mk.injEq, true_and] at k1 k2 k3
  exact Prod.ext k1 (Prod.ext k2 k3)

/-! ### The answers -/

theorem Good.answers_eq (h : Good val X Y Z T) :
    query.answers (db val X Y Z T) = ↑(T.image (tl val)) := by
  ext a
  simp only [CQ.answers, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h0 := hg (0, [0, 1, 2, 3, 4]) (by simp [query])
    simp only [db, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at h0
    rcases h0 with ⟨t, ht, -, he⟩ | ⟨p, -, h01, -⟩
    · exact ⟨t, ht, by rw [he]; rfl⟩
    · exact absurd h01 (by norm_num)
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun n => (tl val t).getD n 0, fun b hb => ?_, rfl⟩
    simp only [query, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [db, Finset.mem_union, Finset.mem_image]
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨_, h.coord_mem ht .x, rfl⟩
    · exact Or.inr ⟨_, h.coord_mem ht .y1, rfl⟩
    · exact Or.inr ⟨_, h.coord_mem ht .z1, rfl⟩
    · exact Or.inr ⟨_, h.coord_mem ht .y2, rfl⟩
    · exact Or.inr ⟨_, h.coord_mem ht .z2, rfl⟩

theorem Good.isOver (h : Good val X Y Z T) : (db val X Y Z T).IsOver schema := by
  intro t ht
  simp only [db, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with ⟨t', -, rfl⟩ | ⟨p, -, rfl⟩
  · simp [schema, tl]
  · simp [schema]

/-! ### The diversities -/

theorem biUnion_ballElem (S : Finset (ι × ι × ι)) :
    (S.image (tl val)).biUnion ballElem = (pr S).image fun p => val p.1 p.2 := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_image, ballElem, List.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩
    obtain ⟨c, rfl⟩ := mem_tl.mp hv
    exact ⟨(c, coord c t), mem_pr.mpr ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨⟨c, a⟩, hp, rfl⟩
    obtain ⟨t, ht, he⟩ := mem_pr.mp hp
    simp only at he
    subst he
    exact ⟨_, ⟨t, ht, rfl⟩, mem_tl.mpr ⟨c, rfl⟩⟩

theorem mem_ballPos_tl {t : ι × ι × ι} {q : ℕ × ℕ} :
    q ∈ ballPos (tl val t) ↔ ∃ c, q = (val c (coord c t), c.idx + 1) := by
  simp only [ballPos, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨⟨n, hn⟩, rfl⟩
    have hn' : n < 5 := by simpa [tl] using hn
    interval_cases n
    · exact ⟨.x, by simp [tl, coord, VC.idx]⟩
    · exact ⟨.y1, by simp [tl, coord, VC.idx]⟩
    · exact ⟨.z1, by simp [tl, coord, VC.idx]⟩
    · exact ⟨.y2, by simp [tl, coord, VC.idx]⟩
    · exact ⟨.z2, by simp [tl, coord, VC.idx]⟩
  · rintro ⟨c, rfl⟩
    cases c
    · exact ⟨⟨0, by simp [tl]⟩, by simp [tl, coord, VC.idx]⟩
    · exact ⟨⟨1, by simp [tl]⟩, by simp [tl, coord, VC.idx]⟩
    · exact ⟨⟨2, by simp [tl]⟩, by simp [tl, coord, VC.idx]⟩
    · exact ⟨⟨3, by simp [tl]⟩, by simp [tl, coord, VC.idx]⟩
    · exact ⟨⟨4, by simp [tl]⟩, by simp [tl, coord, VC.idx]⟩

theorem biUnion_ballPos (S : Finset (ι × ι × ι)) :
    (S.image (tl val)).biUnion ballPos = (pr S).image fun p => (val p.1 p.2, p.1.idx + 1) := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hq⟩
    obtain ⟨c, rfl⟩ := mem_ballPos_tl.mp hq
    exact ⟨(c, coord c t), mem_pr.mpr ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨⟨c, a⟩, hp, rfl⟩
    obtain ⟨t, ht, he⟩ := mem_pr.mp hp
    simp only at he
    subst he
    exact ⟨_, ⟨t, ht, rfl⟩, mem_ballPos_tl.mpr ⟨c, rfl⟩⟩

theorem Good.card_elem (h : Good val X Y Z T) {S : Finset (ι × ι × ι)} (hS : S ⊆ T) :
    ((pr S).image fun p => val p.1 p.2).card = (pr S).card :=
  Finset.card_image_of_injOn fun p hp q hq he =>
    h.inj p (h.pr_subset hS hp) q (h.pr_subset hS hq) he

theorem Good.card_pos (h : Good val X Y Z T) {S : Finset (ι × ι × ι)} (hS : S ⊆ T) :
    ((pr S).image fun p => (val p.1 p.2, p.1.idx + 1)).card = (pr S).card :=
  Finset.card_image_of_injOn fun p hp q hq he =>
    h.inj p (h.pr_subset hS hp) q (h.pr_subset hS hq) (congrArg Prod.fst he)

theorem ballProv_tl (h : Good val X Y Z T) {t : ι × ι × ι} (ht : t ∈ T) :
    ballProv query (db val X Y Z T) (tl val t) =
      {(0, tl val t)} ∪ {τ | ∃ c, τ = (1, [val c (coord c t)])} := by
  ext τ
  simp only [ballProv, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, -, hg, b, hb, rfl⟩
    simp only [query, List.map_cons, List.map_nil] at hg
    simp only [tl, List.cons.injEq, and_true] at hg
    obtain ⟨e0, e1, e2, e3, e4⟩ := hg
    simp only [query, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · left; simp [tl, e0, e1, e2, e3, e4]
    · right; exact ⟨.x, by simp [e0, coord]⟩
    · right; exact ⟨.y1, by simp [e1, coord]⟩
    · right; exact ⟨.z1, by simp [e2, coord]⟩
    · right; exact ⟨.y2, by simp [e3, coord]⟩
    · right; exact ⟨.z2, by simp [e4, coord]⟩
  · have hans : tl val t ∈ query.answers (db val X Y Z T) := by
      rw [h.answers_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht)
    obtain ⟨g, hg, hgh⟩ := hans
    have hgh' := hgh
    simp only [query, List.map_cons, List.map_nil, tl, List.cons.injEq, and_true] at hgh'
    obtain ⟨e0, e1, e2, e3, e4⟩ := hgh'
    rintro (rfl | ⟨c, rfl⟩)
    · refine ⟨g, hg, hgh, (0, [0, 1, 2, 3, 4]), by simp [query], ?_⟩
      simp [tl, e0, e1, e2, e3, e4]
    · refine ⟨g, hg, hgh, ?_⟩
      cases c
      · exact ⟨(1, [0]), by simp [query], by simp [e0, coord]⟩
      · exact ⟨(1, [1]), by simp [query], by simp [e1, coord]⟩
      · exact ⟨(1, [2]), by simp [query], by simp [e2, coord]⟩
      · exact ⟨(1, [3]), by simp [query], by simp [e3, coord]⟩
      · exact ⟨(1, [4]), by simp [query], by simp [e4, coord]⟩

theorem Good.union_ballProv (h : Good val X Y Z T) {S : Finset (ι × ι × ι)} (hS : S ⊆ T) :
    (⋃ a ∈ ((S.image (tl val) : Finset (List ℕ)) : Set (List ℕ)),
        ballProv query (db val X Y Z T) a) =
      ↑(S.image (fun t => ((0 : ℕ), tl val t)) ∪
        (pr S).image fun p => ((1 : ℕ), [val p.1 p.2])) := by
  ext τ
  simp only [Set.mem_iUnion, Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_prop,
    Finset.coe_union, Set.mem_union]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hτ⟩
    rw [ballProv_tl h (hS ht)] at hτ
    rcases hτ with hτ | ⟨c, rfl⟩
    · exact Or.inl ⟨t, ht, (Set.mem_singleton_iff.mp hτ).symm⟩
    · exact Or.inr ⟨(c, coord c t), mem_pr.mpr ⟨t, ht, rfl⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨⟨c, a⟩, hp, rfl⟩)
    · exact ⟨_, ⟨t, ht, rfl⟩, by rw [ballProv_tl h (hS ht)]; exact Or.inl rfl⟩
    · obtain ⟨t, ht, he⟩ := mem_pr.mp hp
      simp only at he
      subst he
      exact ⟨_, ⟨t, ht, rfl⟩, by rw [ballProv_tl h (hS ht)]; exact Or.inr ⟨c, rfl⟩⟩

theorem Good.card_prov (h : Good val X Y Z T) {S : Finset (ι × ι × ι)} (hS : S ⊆ T) :
    (S.image (fun t => ((0 : ℕ), tl val t)) ∪
        (pr S).image fun p => ((1 : ℕ), [val p.1 p.2])).card = S.card + (pr S).card := by
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · intro p hp q hq he
      simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at he
      exact h.inj p (h.pr_subset hS hp) q (h.pr_subset hS hq) he
    · intro t ht t' ht' he
      simp only [Prod.mk.injEq, true_and] at he
      exact h.tl_inj (hS ht) (hS ht') he
  · simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨t, -, rfl⟩ ⟨p, -, he⟩
    simp at he

/-! ### Perfect matchings -/

/-- A perfect matching: a set of triples of `T` whose three projections are bijections onto
`X`, `Y`, `Z`. -/
def PM (X Y Z : Finset ι) (T : Finset (ι × ι × ι)) : Prop :=
  ∃ M ⊆ T, M.image (coord .x) = X ∧ M.image (coord .y1) = Y ∧ M.image (coord .z1) = Z ∧
    M.card = X.card ∧ M.card = Y.card ∧ M.card = Z.card

/-- Subsets of answers of size `k` are the images of subsets of triples of size `k`. -/
theorem Good.exists_sub (h : Good val X Y Z T) {S : Finset (List ℕ)}
    (hS : (S : Set (List ℕ)) ⊆ query.answers (db val X Y Z T)) :
    ∃ S' ⊆ T, S = S'.image (tl val) ∧ S'.card = S.card := by
  classical
  rw [h.answers_eq] at hS
  refine ⟨T.filter fun t => tl val t ∈ S, Finset.filter_subset _ _, ?_, ?_⟩
  · ext a
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hS ha))
      exact ⟨t, ⟨ht, ha⟩, rfl⟩
    · rintro ⟨t, ⟨-, ha⟩, rfl⟩
      exact ha
  · have himg : S = (T.filter fun t => tl val t ∈ S).image (tl val) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro ha
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hS ha))
        exact ⟨t, ⟨ht, ha⟩, rfl⟩
      · rintro ⟨t, ⟨-, ha⟩, rfl⟩
        exact ha
    conv_rhs => rw [himg]
    rw [Finset.card_image_of_injOn]
    intro t ht t' ht' he
    exact h.tl_inj (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht').1 he

theorem Good.card_image_tl (h : Good val X Y Z T) {S : Finset (ι × ι × ι)} (hS : S ⊆ T) :
    (S.image (tl val)).card = S.card :=
  Finset.card_image_of_injOn fun t ht t' ht' he => h.tl_inj (hS ht) (hS ht') he

/-- The counting core: the measure `a + 2b + 2c` of `|X|` triples reaches `3|X| + |Y| + |Z|`
exactly for perfect matchings. -/
theorem Good.count_iff (h : Good val X Y Z T) :
    (∃ S ⊆ T, S.card = X.card ∧ 3 * X.card + Y.card + Z.card ≤ (pr S).card) ↔ PM X Y Z T := by
  constructor
  · rintro ⟨S, hST, hcard, hle⟩
    rw [card_pr] at hle
    have hx : S.image (coord .x) ⊆ X := fun a ha => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
      exact (h.hT t (hST ht)).1
    have hy : S.image (coord .y1) ⊆ Y := fun a ha => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
      exact (h.hT t (hST ht)).2.1
    have hz : S.image (coord .z1) ⊆ Z := fun a ha => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
      exact (h.hT t (hST ht)).2.2
    have cx := Finset.card_le_card hx
    have cy := Finset.card_le_card hy
    have cz := Finset.card_le_card hz
    have cy' := Finset.card_image_le (s := S) (f := coord .y1)
    have cz' := Finset.card_image_le (s := S) (f := coord .z1)
    have ex : (S.image (coord .x)).card = X.card := by omega
    have ey : (S.image (coord .y1)).card = Y.card := by omega
    have ez : (S.image (coord .z1)).card = Z.card := by omega
    refine ⟨S, hST, Finset.eq_of_subset_of_card_le hx (by omega),
      Finset.eq_of_subset_of_card_le hy (by omega),
      Finset.eq_of_subset_of_card_le hz (by omega), hcard, by omega, by omega⟩
  · rintro ⟨M, hMT, hx, hy, hz, cx, cy, cz⟩
    refine ⟨M, hMT, cx, ?_⟩
    rw [card_pr, hx, hy, hz]
    omega

/-! ### The five volume assignments -/

/-- The instance produced from the matching instance, for a threshold. -/
def inst (val : VC → ι → ℕ) (X Y Z : Finset ι) (T : Finset (ι × ι × ι)) (th : ℚ) :
    Instance := ⟨db val X Y Z T, X.card, th⟩

/-- The common shape of the five proofs: the diversity of the image of a set of triples is a
function of `|S|` and `|pr S|`. -/
theorem Good.isYes_iff (h : Good val X Y Z T) (hX : X.Nonempty) (V : VolumeAssignment) (th : ℚ)
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ S ⊆ T, diversity V query (db val X Y Z T) (S.image (tl val)) = f S.card (pr S).card)
    (hth : ∀ n m, n = X.card → ((th : ℝ) ≤ f n m ↔ 3 * X.card + Y.card + Z.card ≤ m)) :
    IsYes (param V) (inst val X Y Z T th) ↔ PM X Y Z T := by
  rw [← h.count_iff]
  unfold IsYes
  simp only [param, inst]
  constructor
  · rintro ⟨-, -, S, hS, hcard, hdiv⟩
    obtain ⟨S', hS'T, rfl, hc⟩ := h.exists_sub hS
    refine ⟨S', hS'T, by omega, ?_⟩
    rw [hf S' hS'T] at hdiv
    exact (hth _ _ (by omega)).mp hdiv
  · rintro ⟨S, hST, hcard, hle⟩
    refine ⟨h.isOver, Finset.card_pos.mpr hX, S.image (tl val), ?_, ?_, ?_⟩
    · rw [h.answers_eq]
      exact Finset.coe_subset.mpr (Finset.image_subset_image hST)
    · rw [h.card_image_tl hST, hcard]
    · rw [hf S hST]
      exact (hth _ _ hcard).mpr hle

theorem Good.isYes_elem (h : Good val X Y Z T) (hX : X.Nonempty) :
    IsYes (param .elem) (inst val X Y Z T ((3 * X.card + Y.card + Z.card : ℕ) : ℚ)) ↔
      PM X Y Z T := by
  refine h.isYes_iff hX _ _ (fun _ m => (m : ℝ)) (fun S hS => ?_) (fun n m _ => ?_)
  · simp only [diversity]
    rw [biUnion_ballElem, h.card_elem hS]
  · push_cast
    exact_mod_cast Iff.rfl

theorem Good.isYes_pos (h : Good val X Y Z T) (hX : X.Nonempty) :
    IsYes (param .pos) (inst val X Y Z T ((3 * X.card + Y.card + Z.card : ℕ) : ℚ)) ↔
      PM X Y Z T := by
  refine h.isYes_iff hX _ _ (fun _ m => (m : ℝ)) (fun S hS => ?_) (fun n m _ => ?_)
  · simp only [diversity]
    rw [biUnion_ballPos, h.card_pos hS]
  · push_cast
    exact_mod_cast Iff.rfl

theorem Good.isYes_prov (h : Good val X Y Z T) (hX : X.Nonempty) :
    IsYes (param .provenance)
        (inst val X Y Z T ((4 * X.card + Y.card + Z.card : ℕ) : ℚ)) ↔ PM X Y Z T := by
  refine h.isYes_iff hX _ _ (fun n m => ((n + m : ℕ) : ℝ)) (fun S hS => ?_) (fun n m hn => ?_)
  · simp only [diversity]
    rw [h.union_ballProv hS, Set.ncard_coe_finset, h.card_prov hS]
  · subst hn
    push_cast
    constructor
    · intro hle
      have : 4 * X.card + Y.card + Z.card ≤ X.card + m := by exact_mod_cast hle
      omega
    · intro hle
      have : 4 * X.card + Y.card + Z.card ≤ X.card + m := by omega
      exact_mod_cast this

/-- The weighted sums, when every value has 2-adic valuation `L`. -/
theorem sum_wE {s : Finset ℕ} {L : ℕ} (hs : ∀ v ∈ s, v.factorization 2 = L) :
    ∑ v ∈ s, (wE v : ℝ) = s.card / L := by
  rw [Finset.sum_congr rfl fun v hv => by rw [wE, hs v hv], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [div_eq_mul_inv]

theorem sum_wP {s : Finset (ℕ × ℕ)} {L : ℕ} (hs : ∀ v ∈ s, v.1.factorization 2 = L) :
    ∑ v ∈ s, (wP v : ℝ) = s.card / L := by
  rw [Finset.sum_congr rfl fun v hv => by rw [wP, wE, hs v hv], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [div_eq_mul_inv]

theorem weighted_th {L m : ℕ} (hL : 0 < L) : ((1 : ℚ) : ℝ) ≤ (m : ℝ) / L ↔ L ≤ m := by
  rw [Rat.cast_one, one_le_div (by exact_mod_cast hL)]
  exact_mod_cast Iff.rfl

theorem Good.isYes_elemW (h : Good val X Y Z T) (hX : X.Nonempty)
    (hv : ∀ p ∈ vals X Y Z, (val p.1 p.2).factorization 2 = 3 * X.card + Y.card + Z.card) :
    IsYes (param (.elemW wE)) (inst val X Y Z T 1) ↔ PM X Y Z T := by
  have hL : 0 < 3 * X.card + Y.card + Z.card := by
    have := Finset.card_pos.mpr hX
    omega
  refine h.isYes_iff hX _ _ (fun _ m => (m : ℝ) / (3 * X.card + Y.card + Z.card : ℕ))
    (fun S hS => ?_) (fun n m _ => weighted_th hL)
  simp only [diversity]
  rw [biUnion_ballElem, sum_wE, h.card_elem hS]
  intro v hv'
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv'
  exact hv p (h.pr_subset hS hp)

theorem Good.isYes_posW (h : Good val X Y Z T) (hX : X.Nonempty)
    (hv : ∀ p ∈ vals X Y Z, (val p.1 p.2).factorization 2 = 3 * X.card + Y.card + Z.card) :
    IsYes (param (.posW wP)) (inst val X Y Z T 1) ↔ PM X Y Z T := by
  have hL : 0 < 3 * X.card + Y.card + Z.card := by
    have := Finset.card_pos.mpr hX
    omega
  refine h.isYes_iff hX _ _ (fun _ m => (m : ℝ) / (3 * X.card + Y.card + Z.card : ℕ))
    (fun S hS => ?_) (fun n m _ => weighted_th hL)
  simp only [diversity]
  rw [biUnion_ballPos, sum_wP, h.card_pos hS]
  intro v hv'
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv'
  exact hv p (h.pr_subset hS hp)

end Db

end Proof
