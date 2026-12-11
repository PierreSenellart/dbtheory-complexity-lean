import Spec

/-!
# The instance built from a graph, and its correctness

From a directed graph on the vertices `0, …, n - 1` (given by `G : ℕ → ℕ → Bool`)
we build an instance of the problem of Theorem 14:

* the source tree `t` (and the target tree `t⋆ = t`) has a root labelled `2` with
  one child `D_{u,v}` (labelled `0`) per pair of vertices `(u, v)`, in
  lexicographic order; `D_{u,v}` has nine children `P_{u,v,c}`, `c < 9`, and
  `P_{u,v,c}` has two leaf children labelled `c / 3 + 1` and `c % 3 + 1` (a pair of
  colours); `P_{u,v,c}` is labelled `1` (bad) if `(u, v)` is an edge and both
  colours are equal, and `0` (good) otherwise;
* the body `σ` (and the head `σ⋆ = σ`) has a root labelled `2` with one child per
  pair `(u, v)`, which is labelled `0` and has three children: an interval
  variable `W_{u,v}`, a node labelled `0` whose children are the tree variables
  `X_u` and `X_v`, and an interval variable `W'_{u,v}`.

Each interval variable occurs once in `σ` and once in `σ⋆`. A match chooses, for
each pair, one good child `P_{u,v,c}`, which binds `X_u` and `X_v` to the leaves of
colours `c / 3 + 1`, `c % 3 + 1`. So the transformation transforms `t` into `t⋆`
iff the graph is 3-colourable.

This is a variant of the reduction of the paper (which goes through the problem
PartitionedRewriting and perfect codes): as in the paper, all the hardness comes
from the choice of the interval variables, each used once; here the tree
variables, which may be repeated, carry the colours.
-/

namespace Thm14

open Problem Spec

/-- The index of the tree variable `X_w`. -/
def xv (n w : ℕ) : ℕ := 2 ^ (2 + n * w + w)

/-- The index of the interval variable `W_k` (and `W'_k` is `wv k + 1`). -/
def wv (k : ℕ) : ℕ := 2 ^ (2 + k)

/-- A leaf of a tree. -/
def leaf (a : ℕ) : OTree ℕ := .node a []

/-- A leaf of a pattern. -/
def pleaf (l : PLabel) : Pattern := .node l []

/-- The label of `P_{u,v,c}`. -/
def pLabel (G : ℕ → ℕ → Bool) (u v c : ℕ) : ℕ :=
  if (G u v && c / 3 == c % 3) = true then 1 else 0

/-- `P_{u,v,c}`. -/
def dataP (G : ℕ → ℕ → Bool) (u v c : ℕ) : OTree ℕ :=
  .node (pLabel G u v c) [leaf (c / 3 + 1), leaf (c % 3 + 1)]

/-- The children of `D_{u,v}`. -/
def dataPs (G : ℕ → ℕ → Bool) (u v : ℕ) : List (OTree ℕ) :=
  (List.range 9).map (dataP G u v)

/-- `D_{u,v}`. -/
def dataD (G : ℕ → ℕ → Bool) (u v : ℕ) : OTree ℕ := .node 0 (dataPs G u v)

/-- The children of the root of the source tree. -/
def dataDs (n : ℕ) (G : ℕ → ℕ → Bool) : List (OTree ℕ) :=
  (List.range (n * n)).map fun k => dataD G (k / n) (k % n)

/-- The source (and target) tree. -/
def dataT (n : ℕ) (G : ℕ → ℕ → Bool) : OTree ℕ := .node 2 (dataDs n G)

/-- The middle child of the body gadget of the pair `(u, v)`. -/
def patM (n u v : ℕ) : Pattern :=
  .node (.lab 0) [pleaf (.tvar (xv n u)), pleaf (.tvar (xv n v))]

/-- The body gadget of the pair `(u, v)` of index `k`. -/
def patD (n u v k : ℕ) : Pattern :=
  .node (.lab 0) [pleaf (.ivar (wv k)), patM n u v, pleaf (.ivar (wv k + 1))]

/-- The children of the root of the body. -/
def patDs (n : ℕ) : List Pattern :=
  (List.range (n * n)).map fun k => patD n (k / n) (k % n) k

/-- The body (and head). -/
def patT (n : ℕ) : Pattern := .node (.lab 2) (patDs n)

/-- The instance built from the graph. -/
def inst (n : ℕ) (G : ℕ → ℕ → Bool) : Instance := ⟨patT n, patT n, dataT n G, dataT n G⟩

/-- 3-colourability of the graph on `0, …, n - 1`. -/
def Colorable (n : ℕ) (G : ℕ → ℕ → Bool) : Prop :=
  ∃ c : ℕ → ℕ, (∀ w, c w < 3) ∧ ∀ u < n, ∀ v < n, G u v = true → c u ≠ c v

/-! ### Arithmetic -/

theorem xv_injective (n : ℕ) : Function.Injective (xv n) := by
  intro a b h
  have h' := Nat.pow_right_injective (le_refl 2) h
  have : (n + 1) * a = (n + 1) * b := by simp only [Nat.add_mul, one_mul]; ring_nf; ring_nf at h'; omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this

theorem wv_eq (k : ℕ) : wv k = 4 * 2 ^ k := by
  rw [wv, pow_add]; norm_num

theorem wv_injective : Function.Injective wv := by
  intro a b h
  exact by
    have := Nat.pow_right_injective (le_refl 2) h
    omega

theorem wv1_injective : Function.Injective (fun k => wv k + 1) := by
  intro a b h
  exact wv_injective (by simpa using h)

theorem wv_ne_wv1 (a b : ℕ) : wv a ≠ wv b + 1 := by
  rw [wv_eq, wv_eq]; omega

theorem wv_mod_two (k : ℕ) : wv k % 2 = 0 := by
  rw [wv_eq]; omega

theorem wv1_mod_two (k : ℕ) : (wv k + 1) % 2 = 1 := by
  rw [wv_eq]; omega

/-! ### Matching lemmas -/

theorem forest_map {θ : Valuation} {f : ℕ → Pattern} {g : ℕ → OTree ℕ} :
    ∀ {l : List ℕ}, (∀ k ∈ l, MatchTree θ (f k) (g k)) → MatchForest θ (l.map f) (l.map g)
  | [], _ => MatchForest.nil
  | k :: l, h => MatchForest.cons _ _ _ _ (h k (by simp)) (forest_map fun k' hk' => h k' (by simp [hk']))

theorem forest_cons_inv {θ : Valuation} {p : Pattern} {ps : List Pattern} {cs : List (OTree ℕ)}
    (hp : ∀ Z qs, p ≠ .node (.ivar Z) qs) (h : MatchForest θ (p :: ps) cs) :
    ∃ c cs', cs = c :: cs' ∧ MatchTree θ p c ∧ MatchForest θ ps cs' := by
  cases h with
  | ivar Z qs rest cs h => exact absurd rfl (hp Z qs)
  | cons p rest c cs h1 h2 => exact ⟨c, cs, rfl, h1, h2⟩

theorem forest_map_inv {θ : Valuation} {f : ℕ → Pattern} {g : ℕ → OTree ℕ}
    (hf : ∀ k Z qs, f k ≠ .node (.ivar Z) qs) :
    ∀ {l : List ℕ}, MatchForest θ (l.map f) (l.map g) → ∀ k ∈ l, MatchTree θ (f k) (g k)
  | [], _ => by simp
  | k :: l, h => by
    obtain ⟨c, cs', hcs, h1, h2⟩ := forest_cons_inv (hf k) h
    simp only [List.map_cons, List.cons.injEq] at hcs
    obtain ⟨rfl, rfl⟩ := hcs
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact h1
    · exact forest_map_inv hf h2 k' hk'

theorem tree_lab_inv {θ : Valuation} {a : ℕ} {ps : List Pattern} {s : OTree ℕ}
    (h : MatchTree θ (.node (.lab a) ps) s) : ∃ cs, s = .node a cs ∧ MatchForest θ ps cs := by
  cases h with
  | lab a ps cs h => exact ⟨cs, rfl, h⟩

theorem tree_tvar_inv {θ : Valuation} {X : ℕ} {ps : List Pattern} {s : OTree ℕ}
    (h : MatchTree θ (.node (.tvar X) ps) s) : s = θ.treeVal X := by
  cases h
  rfl

theorem tree_ivar_not {θ : Valuation} {Z : ℕ} {ps : List Pattern} {s : OTree ℕ} :
    ¬ MatchTree θ (.node (.ivar Z) ps) s := by
  intro h
  cases h

/-! ### From a colouring to a match -/

section Forward

variable (n : ℕ) (G : ℕ → ℕ → Bool) (c : ℕ → ℕ)

/-- The child chosen in the gadget of index `k`. -/
def chosen (k : ℕ) : ℕ := 3 * c (k / n) + c (k % n)

/-- The valuation built from a colouring. -/
noncomputable def valOf : Valuation where
  nodeVal _ := 0
  treeVal X := leaf (c (Function.invFun (xv n) X) + 1)
  intervalVal Z :=
    if Z % 2 = 0 then
      let k := Function.invFun wv Z
      (dataPs G (k / n) (k % n)).take (chosen n c k)
    else
      let k := Function.invFun (fun k => wv k + 1) Z
      (dataPs G (k / n) (k % n)).drop (chosen n c k + 1)

theorem valOf_tree (w : ℕ) : (valOf n G c).treeVal (xv n w) = leaf (c w + 1) := by
  simp only [valOf, Function.leftInverse_invFun (xv_injective n) w]

theorem valOf_W (k : ℕ) :
    (valOf n G c).intervalVal (wv k) = (dataPs G (k / n) (k % n)).take (chosen n c k) := by
  simp only [valOf, wv_mod_two, ite_true, Function.leftInverse_invFun wv_injective k]

theorem valOf_W1 (k : ℕ) :
    (valOf n G c).intervalVal (wv k + 1) =
      (dataPs G (k / n) (k % n)).drop (chosen n c k + 1) := by
  simp only [valOf, wv1_mod_two, one_ne_zero, ite_false]
  rw [Function.leftInverse_invFun wv1_injective k]

theorem length_dataPs (u v : ℕ) : (dataPs G u v).length = 9 := by simp [dataPs]

theorem getElem_dataPs (u v j : ℕ) (hj : j < (dataPs G u v).length) :
    (dataPs G u v)[j] = dataP G u v j := by simp [dataPs]

theorem match_gadget (hc : ∀ w, c w < 3) (hcol : ∀ u < n, ∀ v < n, G u v = true → c u ≠ c v)
    (k : ℕ) (hk : k < n * n) :
    MatchTree (valOf n G c) (patD n (k / n) (k % n) k) (dataD G (k / n) (k % n)) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hk
    · exact h
  have hu : k / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn]; exact hk
  have hv : k % n < n := Nat.mod_lt _ hn
  have hjdef : chosen n c k = 3 * c (k / n) + c (k % n) := rfl
  set u := k / n
  set v := k % n
  set j := chosen n c k with hj
  have hj9 : j < (dataPs G u v).length := by
    rw [length_dataPs, hjdef]
    have := hc u; have := hc v; omega
  have hsplit : dataPs G u v = (dataPs G u v).take j ++
      (dataP G u v j :: (dataPs G u v).drop (j + 1)) := by
    rw [← getElem_dataPs G u v j hj9, List.getElem_cons_drop, List.take_append_drop]
  unfold dataD patD
  apply MatchTree.lab
  have hP : MatchTree (valOf n G c) (patM n u v) (dataP G u v j) := by
    have hlab : pLabel G u v j = 0 := by
      unfold pLabel
      have h1 : j / 3 = c u := by rw [hjdef]; have := hc v; omega
      have h2 : j % 3 = c v := by rw [hjdef]; have := hc v; omega
      rw [h1, h2]
      by_cases hg : G u v = true
      · have := hcol u hu v hv hg
        simp [hg, this]
      · simp [hg]
    have h1 : j / 3 = c u := by rw [hjdef]; have := hc v; omega
    have h2 : j % 3 = c v := by rw [hjdef]; have := hc v; omega
    unfold patM dataP
    rw [hlab]
    apply MatchTree.lab
    have t1 := MatchTree.tvar (θ := valOf n G c) (xv n u) []
    have t2 := MatchTree.tvar (θ := valOf n G c) (xv n v) []
    rw [valOf_tree] at t1 t2
    rw [h1, h2]
    exact MatchForest.cons _ _ _ _ t1 (MatchForest.cons _ _ _ _ t2 MatchForest.nil)
  have hW1 := MatchForest.ivar (θ := valOf n G c) (wv k + 1) [] [] [] MatchForest.nil
  rw [valOf_W1, List.append_nil] at hW1
  have hW := MatchForest.ivar (θ := valOf n G c) (wv k) []
    [patM n u v, pleaf (.ivar (wv k + 1))] _ (MatchForest.cons _ _ _ _ hP hW1)
  rw [valOf_W, ← hsplit] at hW
  exact hW

theorem match_of_colorable (hc : ∀ w, c w < 3)
    (hcol : ∀ u < n, ∀ v < n, G u v = true → c u ≠ c v) :
    MatchTree (valOf n G c) (patT n) (dataT n G) := by
  unfold patT dataT patDs dataDs
  apply MatchTree.lab
  exact forest_map fun k hk => match_gadget n G c hc hcol k (List.mem_range.mp hk)

end Forward

/-! ### From a match to a colouring -/

section Backward

variable {n : ℕ} {G : ℕ → ℕ → Bool}

theorem gadget_inv {θ : Valuation} {u v k : ℕ}
    (h : MatchTree θ (patD n u v k) (dataD G u v)) :
    ∃ a < 3, ∃ b < 3, θ.treeVal (xv n u) = leaf (a + 1) ∧ θ.treeVal (xv n v) = leaf (b + 1) ∧
      ¬ (G u v = true ∧ a = b) := by
  obtain ⟨cs, hcs, hf⟩ := tree_lab_inv h
  simp only [dataD, OTree.node.injEq, true_and] at hcs
  cases hf with
  | cons p rest c cs h1 h2 => exact absurd h1 tree_ivar_not
  | ivar Z qs rest cs0 hf =>
    obtain ⟨c, cs', hcs', hM, -⟩ := forest_cons_inv (by intro Z qs; simp [patM]) hf
    have hmem : c ∈ dataPs G u v := by
      rw [hcs, hcs']
      simp
    simp only [dataPs, List.mem_map, List.mem_range] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    unfold patM dataP at hM
    obtain ⟨cs2, hcs2, hf2⟩ := tree_lab_inv hM
    simp only [OTree.node.injEq] at hcs2
    obtain ⟨hl, rfl⟩ := hcs2
    obtain ⟨c1, cs1, h1, hm1, hf1⟩ := forest_cons_inv (by intro Z qs; simp [pleaf]) hf2
    obtain ⟨c2, cs3, h3, hm2, -⟩ := forest_cons_inv (by intro Z qs; simp [pleaf]) hf1
    simp only [List.cons.injEq] at h1 h3
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h3
    have e1 := tree_tvar_inv hm1
    have e2 := tree_tvar_inv hm2
    refine ⟨j / 3, by omega, j % 3, by omega, e1.symm, e2.symm, ?_⟩
    · rintro ⟨hg, hab⟩
      unfold pLabel at hl
      simp [hg, hab] at hl

theorem div_mod_pair {n u v : ℕ} (hv : v < n) : (n * u + v) / n = u ∧ (n * u + v) % n = v := by
  have hn : 0 < n := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem pair_lt {n u v : ℕ} (hu : u < n) (hv : v < n) : n * u + v < n * n := by
  have : n * u + n ≤ n * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu
  omega

theorem colorable_of_match (θ : Valuation) (h : MatchTree θ (patT n) (dataT n G)) :
    Colorable n G := by
  obtain ⟨cs, hcs, hf⟩ := tree_lab_inv h
  simp only [dataT, OTree.node.injEq, true_and] at hcs
  rw [← hcs] at hf
  have hall := forest_map_inv (f := fun k => patD n (k / n) (k % n) k)
    (g := fun k => dataD G (k / n) (k % n)) (by intro k Z qs; simp [patD]) hf
  have key : ∀ u < n, ∀ v < n, ∃ a < 3, ∃ b < 3, θ.treeVal (xv n u) = leaf (a + 1) ∧
      θ.treeVal (xv n v) = leaf (b + 1) ∧ ¬ (G u v = true ∧ a = b) := by
    intro u hu v hv
    have := hall (n * u + v) (List.mem_range.mpr (pair_lt hu hv))
    obtain ⟨h1, h2⟩ := div_mod_pair (u := u) hv
    simp only [h1, h2] at this
    exact gadget_inv this
  refine ⟨fun w => if w < n then (θ.treeVal (xv n w)).label - 1 else 0, ?_, ?_⟩
  · intro w
    show (if w < n then _ else 0) < 3
    split_ifs with hw
    · obtain ⟨a, ha, -, -, h, -, -⟩ := key w hw w hw
      rw [h]; simp [leaf, OTree.label]; omega
    · omega
  · intro u hu v hv hg
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := key u hu v hv
    simp only [hu, hv, ite_true, h1, h2, leaf, OTree.label, Nat.add_sub_cancel]
    intro hab
    exact h3 ⟨hg, hab⟩

/-- `s` is a proper descendant of a tree. -/
inductive Below : OTree ℕ → OTree ℕ → Prop
  | here (a : ℕ) (l r : List (OTree ℕ)) (s : OTree ℕ) : Below s (.node a (l ++ s :: r))
  | inside (a : ℕ) (l r : List (OTree ℕ)) (c s : OTree ℕ) :
      Below s c → Below s (.node a (l ++ c :: r))

theorem inContext_below {R : OTree ℕ → OTree ℕ → Prop} {t t' : OTree ℕ}
    (h : InContext R t t') : ∃ s s', R s s' ∧ Below s t := by
  induction h with
  | here a l r s s' hR => exact ⟨s, s', hR, .here a l r s⟩
  | inside a l r c c' _ ih =>
    obtain ⟨s, s', hR, hb⟩ := ih
    exact ⟨s, s', hR, .inside a l r c s hb⟩

theorem below_mem {s : OTree ℕ} {a : ℕ} {cs : List (OTree ℕ)} (h : Below s (.node a cs)) :
    s ∈ cs ∨ ∃ c ∈ cs, Below s c := by
  cases h with
  | here a l r s => left; simp
  | inside a l r c s hb => right; exact ⟨c, by simp, hb⟩

theorem below_leaf {s : OTree ℕ} {a : ℕ} (h : Below s (leaf a)) : False := by
  rcases below_mem h with h | ⟨c, hc, -⟩ <;> simp at *

theorem below_dataT {s : OTree ℕ} (h : Below s (dataT n G)) (hl : s.label = 2) :
    s.children = [] := by
  rcases below_mem h with h | ⟨c, hc, h⟩
  · simp only [dataDs, List.mem_map] at h
    obtain ⟨k, -, rfl⟩ := h
    simp [dataD, OTree.label] at hl
  · simp only [dataDs, List.mem_map] at hc
    obtain ⟨k, -, rfl⟩ := hc
    rcases below_mem h with h | ⟨c, hc, h⟩
    · simp only [dataPs, List.mem_map] at h
      obtain ⟨j, -, rfl⟩ := h
      simp only [dataP, OTree.label, pLabel] at hl
      split_ifs at hl
      omega
    · simp only [dataPs, List.mem_map] at hc
      obtain ⟨j, -, rfl⟩ := hc
      rcases below_mem h with h | ⟨c, hc, h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · rfl
        · rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact (below_leaf h).elim

theorem patDs_ne_nil (hn : 0 < n) : ∃ p ps, patDs n = p :: ps ∧ ∀ Z qs, p ≠ .node (.ivar Z) qs := by
  obtain ⟨m, hm⟩ : ∃ m, n * n = m + 1 := ⟨n * n - 1, by have := Nat.mul_pos hn hn; omega⟩
  refine ⟨_, _, by rw [patDs, hm, List.range_succ_eq_map, List.map_cons], ?_⟩
  intro Z qs
  simp [patD]

theorem colorable_of_transforms (hn : 0 < n)
    (h : Transforms (patT n) (patT n) (dataT n G) (dataT n G)) : Colorable n G := by
  obtain ⟨θ, h1 | h2⟩ := h
  · exact colorable_of_match θ h1.1
  · exfalso
    obtain ⟨s, s', ⟨hr, -⟩, hb⟩ := inContext_below h2
    rcases hr with hm | ⟨Z, ps, heq, -⟩
    · obtain ⟨cs, rfl, hf⟩ := tree_lab_inv hm
      have hcs := below_dataT hb rfl
      simp only [OTree.children] at hcs
      subst hcs
      obtain ⟨p, ps, hps, hp⟩ := patDs_ne_nil hn
      rw [hps] at hf
      obtain ⟨c, cs', h, -⟩ := forest_cons_inv hp hf
      simp at h
    · simp [patT] at heq

end Backward

/-! ### The conditions on the transformation -/

section Conditions

variable {α : Type}

theorem leavesOnlyList_map {P : α → Prop} {f : ℕ → OTree α} :
    ∀ {l : List ℕ}, (∀ k ∈ l, (f k).LeavesOnly P) → OTree.LeavesOnlyList P (l.map f)
  | [], _ => trivial
  | k :: l, h => ⟨h k (by simp), leavesOnlyList_map fun k' hk' => h k' (by simp [hk'])⟩

theorem labelsList_map (f : ℕ → OTree α) :
    ∀ l : List ℕ, OTree.labelsList (l.map f) = l.flatMap fun k => (f k).labels
  | [] => by simp [OTree.labelsList]
  | k :: l => by rw [List.map_cons, OTree.labelsList, labelsList_map f l, List.flatMap_cons]

theorem wellFormed_patT (n : ℕ) : (patT n).WellFormed := by
  unfold Pattern.WellFormed patT
  refine ⟨by simp, leavesOnlyList_map fun k _ => ?_⟩
  simp [patD, patM, pleaf, OTree.LeavesOnly, OTree.LeavesOnlyList]

theorem labels_patD (n u v k : ℕ) : (patD n u v k).labels =
    [.lab 0, .ivar (wv k), .lab 0, .tvar (xv n u), .tvar (xv n v), .ivar (wv k + 1)] := by
  simp [patD, patM, pleaf, OTree.labels, OTree.labelsList]

theorem ivars_patT (n : ℕ) : (patT n).labels.filter (fun l => isIVar l) =
    (List.range (n * n)).flatMap fun k => [PLabel.ivar (wv k), .ivar (wv k + 1)] := by
  rw [patT, OTree.labels, patDs, labelsList_map, List.filter_cons]
  simp only [isIVar, Bool.false_eq_true, ite_false, List.filter_flatMap, labels_patD]
  rfl

theorem nodup_ivars (n : ℕ) : ((patT n).labels.filter (fun l => isIVar l)).Nodup := by
  rw [ivars_patT, List.nodup_flatMap]
  refine ⟨fun k _ => ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, PLabel.ivar.injEq, List.not_mem_nil, or_false,
      List.nodup_nil, and_true]
    exact ⟨by omega, not_false⟩
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro a b hab
    simp only [List.disjoint_cons_left, List.mem_cons, PLabel.ivar.injEq, List.not_mem_nil,
      or_false, List.disjoint_nil_left, and_true]
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · exact hab (wv_injective h)
      · exact wv_ne_wv1 _ _ h
    · rintro (h | h)
      · exact wv_ne_wv1 _ _ h.symm
      · exact hab (wv1_injective h)

theorem ivarCount_patT (n Z : ℕ) : (patT n).ivarCount Z ≤ 1 := by
  unfold Pattern.ivarCount
  have h1 : (patT n).labels.filter (fun l => decide (l = .ivar Z)) =
      ((patT n).labels.filter (fun l => isIVar l)).filter (fun l => decide (l = .ivar Z)) := by
    rw [List.filter_filter]
    congr 1
    funext l
    cases l <;> simp [isIVar]
  rw [h1]
  have hnd := (nodup_ivars n).filter (fun l => decide (l = .ivar Z))
  have hmem : ∀ x ∈ ((patT n).labels.filter (fun l => isIVar l)).filter
      (fun l => decide (l = .ivar Z)), x = .ivar Z := fun x hx => by
    simpa using (List.mem_filter.mp hx).2
  generalize ((patT n).labels.filter (fun l => isIVar l)).filter (fun l => decide (l = .ivar Z))
    = L at hnd hmem ⊢
  match L, hnd, hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hnd, hmem =>
    exfalso
    have hx := hmem x (by simp)
    have hy := hmem y (by simp)
    simp only [List.nodup_cons, List.mem_cons] at hnd
    exact hnd.1 (Or.inl (hx.trans hy.symm))

end Conditions

/-- **The instance is a yes-instance iff the graph is 3-colourable.** -/
theorem isYes_iff {n : ℕ} {G : ℕ → ℕ → Bool} (hn : 0 < n) : IsYes (inst n G) ↔ Colorable n G := by
  constructor
  · exact fun h => colorable_of_transforms hn h.2.2.2.2
  · rintro ⟨c, hc, hcol⟩
    exact ⟨wellFormed_patT n, wellFormed_patT n, fun l hl _ => hl,
      fun Z => ⟨ivarCount_patT n Z, ivarCount_patT n Z⟩,
      valOf n G c, Or.inl ⟨match_of_colorable n G c hc hcol, match_of_colorable n G c hc hcol⟩⟩

end Thm14
