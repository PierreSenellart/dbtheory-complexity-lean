import Proof.Match

/-! # Correctness of the reduction -/

open Problem Cslib.Complexity Cslib.Logic.PL

namespace Thm14

variable {θ : Valuation}

/-- The five children of the clause tree. -/
abbrev G5 : List (OTree ℕ) := [leafT 0, leafT 0, leafT 1, leafT 0, leafT 0]

theorem leafT_inj {a b : ℕ} : leafT a = leafT b ↔ a = b := by simp [leafT]

/-- A window of three consecutive children of `0(0,0,1,0,0)` has exactly one `1`. -/
theorem window {p q r : ℕ} {A B : List (OTree ℕ)}
    (h : G5 = A ++ (leafT p :: leafT q :: leafT r :: B)) :
    (p = 1 ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 1 ∧ r = 0) ∨ (p = 0 ∧ q = 0 ∧ r = 1) := by
  rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, A⟩⟩⟩
  · simp only [G5, List.nil_append, List.cons.injEq, leafT_inj] at h
    omega
  · simp only [G5, List.cons_append, List.nil_append, List.cons.injEq, leafT_inj] at h
    omega
  · simp only [G5, List.cons_append, List.nil_append, List.cons.injEq, leafT_inj] at h
    omega
  · have := congrArg List.length h
    simp at this
    omega

theorem clausePat_three (x y z : Literal ℕ) (j : ℕ) :
    clausePat [x, y, z] j = .node (.lab 0)
      [leafP (.ivar (2 * j + 2)), leafP (.nvar x.1), leafP (.nvar y.1), leafP (.nvar z.1),
        leafP (.ivar (2 * j + 3))] := by
  simp [clausePat]

theorem matchTree_clause_iff (x y z : Literal ℕ) (j : ℕ) :
    MatchTree θ (clausePat [x, y, z] j) gadget ↔
      G5 = θ.intervalVal (2 * j + 2) ++ (leafT (θ.nodeVal x.1) :: leafT (θ.nodeVal y.1) ::
        leafT (θ.nodeVal z.1) :: θ.intervalVal (2 * j + 3)) := by
  have hn : ∀ v : ℕ, ∀ Z ps, (leafP (.nvar v) : Pattern) ≠ .node (.ivar Z) ps := by
    intro v Z ps h; simp [leafP] at h
  rw [clausePat_three, gadget, matchTree_lab_iff]
  simp only [OTree.node.injEq, true_and, exists_eq_left', matchForest_ivar_iff,
    matchForest_cons_iff _ (hn _), matchTree_nvar_leaf_iff, matchForest_nil_iff]
  constructor
  · rintro ⟨w, hw, c1, cs1, rfl, rfl, c2, cs2, rfl, rfl, c3, cs3, rfl, rfl, cs4, rfl, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, [], by simp, rfl⟩

theorem matchForest_clauses_iff (φ : CNF ℕ) (k : ℕ) :
    MatchForest θ ((φ.zipIdx k).map fun p => clausePat p.1 p.2) (φ.map fun _ => gadget) ↔
      ∀ p ∈ φ.zipIdx k, MatchTree θ (clausePat p.1 p.2) gadget := by
  induction φ generalizing k with
  | nil => simp [matchForest_nil_iff]
  | cons c φ ih =>
    have hc : ∀ Z ps, clausePat c k ≠ .node (.ivar Z) ps := by
      intro Z ps h; simp [clausePat] at h
    simp only [List.zipIdx_cons, List.map_cons, matchForest_cons_iff _ hc, List.cons.injEq,
      List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, (ih (k + 1)).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, _, ⟨rfl, rfl⟩, h1, (ih (k + 1)).2 h2⟩

theorem transforms_good_iff (φ : CNF ℕ) :
    Transforms (body φ) head (source φ) target ↔
      ∃ θ : Valuation, ∀ p ∈ φ.zipIdx, MatchTree θ (clausePat p.1 p.2) gadget := by
  have hhead : ∀ θ : Valuation, MatchTree θ head target := fun θ => .lab 0 [] [] .nil
  unfold Transforms
  apply exists_congr
  intro θ
  rw [← matchForest_clauses_iff φ 0]
  simp only [target] at hhead ⊢
  simp only [hhead, and_true, or_iff_left (not_inContext_leaf _ _ _), body, source,
    matchTree_lab_iff, OTree.node.injEq, true_and, exists_eq_left']

/-! ### Exact-one satisfiability -/

theorem countP_three (τ : ℕ → Bool) (x y z : ℕ) :
    List.countP (Literal.eval τ) [(x, true), (y, true), (z, true)] =
      (if τ x then 1 else 0) + (if τ y then 1 else 0) + (if τ z then 1 else 0) := by
  cases hx : τ x <;> cases hy : τ y <;> cases hz : τ z <;>
    simp [Literal.eval, hx, hy, hz]

/-- Syntactic shape of a clause of a positive exact-three formula. -/
theorem clause_shape {c : Clause ℕ} (hlen : c.length = 3) (hpos : ∀ l ∈ c, l.2 = true) :
    ∃ x y z : ℕ, c = [(x, true), (y, true), (z, true)] := by
  rcases c with _ | ⟨⟨x, bx⟩, _ | ⟨⟨y, byy⟩, _ | ⟨⟨z, bz⟩, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpos
  obtain ⟨rfl, rfl, rfl⟩ := hpos
  exact ⟨x, y, z, rfl⟩

def pre (τ : ℕ → Bool) (c : Clause ℕ) : List (OTree ℕ) :=
  if τ (c.getD 0 (0, true)).1 then [leafT 0, leafT 0]
  else if τ (c.getD 1 (0, true)).1 then [leafT 0] else []

def post (τ : ℕ → Bool) (c : Clause ℕ) : List (OTree ℕ) :=
  if τ (c.getD 0 (0, true)).1 then []
  else if τ (c.getD 1 (0, true)).1 then [leafT 0] else [leafT 0, leafT 0]

def valOf (τ : ℕ → Bool) (φ : CNF ℕ) : Valuation where
  nodeVal v := if τ v then 1 else 0
  treeVal _ := leafT 0
  intervalVal Z :=
    if Z % 2 = 0 then pre τ (φ.getD ((Z - 2) / 2) []) else post τ (φ.getD ((Z - 3) / 2) [])

theorem oneSat_iff (φ : CNF ℕ) (hlen : ∀ c ∈ φ, c.length = 3)
    (hpos : ∀ c ∈ φ, ∀ l ∈ c, l.2 = true) :
    φ.OneSatisfiable ↔
      ∃ θ : Valuation, ∀ p ∈ φ.zipIdx, MatchTree θ (clausePat p.1 p.2) gadget := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨valOf τ φ, ?_⟩
    rintro ⟨c, j⟩ hp
    rw [List.mem_zipIdx_iff_getElem?] at hp
    have hcφ : c ∈ φ := List.mem_of_getElem? hp
    have hget : φ.getD j [] = c := by simp [List.getD_eq_getElem?_getD, hp]
    obtain ⟨x, y, z, rfl⟩ := clause_shape (hlen c hcφ) (hpos c hcφ)
    have hone := (CNF.evalOne_eq_true_iff τ φ).1 hτ _ hcφ
    rw [Clause.evalOne_eq_true_iff, countP_three] at hone
    rw [matchTree_clause_iff]
    have hL : (2 * j + 2) % 2 = 0 := by omega
    have hR : ¬ (2 * j + 3) % 2 = 0 := by omega
    have hL' : (2 * j + 2 - 2) / 2 = j := by omega
    have hR' : (2 * j + 3 - 3) / 2 = j := by omega
    simp only [valOf, hL, hR, hL', hR', ite_true, ite_false, hget, pre, post]
    cases hx : τ x <;> cases hy : τ y <;> cases hz : τ z <;> simp [hx, hy, hz] at hone ⊢
  · rintro ⟨θ, hθ⟩
    refine ⟨fun v => decide (θ.nodeVal v = 1), ?_⟩
    rw [CNF.evalOne_eq_true_iff]
    intro c hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hc
    have hp : (c, j) ∈ φ.zipIdx := List.mem_zipIdx_iff_getElem?.2 hj
    have hm := hθ _ hp
    obtain ⟨x, y, z, rfl⟩ := clause_shape (hlen c hc) (hpos c hc)
    rw [matchTree_clause_iff] at hm
    rw [Clause.evalOne_eq_true_iff, countP_three]
    rcases window hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

end Thm14
