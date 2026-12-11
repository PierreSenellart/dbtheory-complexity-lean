import Proof.Match

/-!
# The reduction from exact-one satisfiability

A CNF `φ` (literals `(v, b)`) is mapped to the following instance. The literal `(v, true)` is
represented by the interval variable `2v`, the literal `(v, false)` by `2v + 1`.

* body: a `0`-labelled root whose children are, for every literal occurrence `(v, b)` of `φ`, a
  node `1(Z_{2v}, Z_{2v+1})`, followed, for every clause `c`, by a node `2(Z_l, l ∈ c)`;
* source tree: a `0`-labelled root whose children are, for every literal occurrence, a node
  `1(0)`, followed, for every clause, by a node `2(0)`;
* head and target: a single node labelled `3`.

The variable gadgets force each pair `Z_{2v}, Z_{2v+1}` to be `([0], [])` or `([], [0])`, and the
clause gadgets force exactly one literal of each clause to be true.
-/

namespace Proof

open Problem Spec Cslib.Logic.PL

/-- The interval variable of a literal. -/
def litName (l : ℕ × Bool) : ℕ := 2 * l.1 + if l.2 then 0 else 1

/-- An interval-variable leaf. -/
def intLeaf (Z : ℕ) : Pattern := .node (.intVar Z) []

/-- The gadget of a literal occurrence `(v, b)`. -/
def varGadget (l : ℕ × Bool) : Pattern :=
  .node (.sym 1) [intLeaf (2 * l.1), intLeaf (2 * l.1 + 1)]

/-- The gadget of a clause. -/
def clauseGadget (c : List (ℕ × Bool)) : Pattern :=
  .node (.sym 2) (c.map fun l => intLeaf (litName l))

/-- The leaf `0`. -/
def leaf0 : OTree ℕ := .node 0 []

def redBody (φ : CNF ℕ) : Pattern :=
  .node (.sym 0) (φ.flatten.map varGadget ++ φ.map clauseGadget)

def redSource (φ : CNF ℕ) : OTree ℕ :=
  .node 0 (φ.flatten.map (fun _ => .node 1 [leaf0]) ++ φ.map (fun _ => .node 2 [leaf0]))

def redHead : Pattern := .node (.sym 3) []

def redTarget : OTree ℕ := .node 3 []

/-- The reduction. -/
def red (φ : CNF ℕ) : Instance := ⟨redBody φ, redHead, redSource φ, redTarget⟩

/-! ## Correctness -/

theorem varGadget_matches (θ : Valuation) (l : ℕ × Bool) :
    Matches θ (varGadget l) (.node 1 [leaf0]) ↔
      θ.intVal (2 * l.1) ++ θ.intVal (2 * l.1 + 1) = [leaf0] := by
  rw [varGadget, matches_sym_iff]
  have := matchesSeq_ints θ [2 * l.1, 2 * l.1 + 1] [leaf0]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at this
  simp only [OTree.node.injEq, true_and, exists_eq_left', intLeaf]
  rw [this]
  exact eq_comm

theorem clauseGadget_matches (θ : Valuation) (c : List (ℕ × Bool)) :
    Matches θ (clauseGadget c) (.node 2 [leaf0]) ↔
      (c.map fun l => θ.intVal (litName l)).flatten = [leaf0] := by
  rw [clauseGadget, matches_sym_iff]
  have := matchesSeq_ints θ (c.map litName) [leaf0]
  simp only [List.map_map] at this
  simp only [OTree.node.injEq, true_and, exists_eq_left']
  rw [show (c.map fun l => intLeaf (litName l)) =
      ((c.map litName).map fun Z => OTree.node (PLabel.intVar Z) []) by
    simp [intLeaf, Function.comp_def]]
  simp only [List.map_map] at this ⊢
  rw [this]
  simp only [Function.comp_def]
  exact eq_comm

theorem varGadget_notIntLeaf (l : ℕ × Bool) : NotIntLeaf (varGadget l) := by
  intro Z h; cases h

theorem clauseGadget_notIntLeaf (c : List (ℕ × Bool)) : NotIntLeaf (clauseGadget c) := by
  intro Z h; cases h

theorem forall₂_append_iff_of_length {α β : Type} (R : α → β → Prop) :
    ∀ (a : List α) (b : List α) (c : List β) (d : List β), a.length = c.length →
      (List.Forall₂ R (a ++ b) (c ++ d) ↔ List.Forall₂ R a c ∧ List.Forall₂ R b d)
  | [], b, [], d, _ => by simp
  | x :: a, b, y :: c, d, h => by
    simp only [List.cons_append, List.forall₂_cons]
    rw [forall₂_append_iff_of_length R a b c d (by simpa using h), and_assoc]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem forall₂_map_map {α β γ : Type} (R : α → β → Prop) (f : γ → α) (g : γ → β) (l : List γ) :
    List.Forall₂ R (l.map f) (l.map g) ↔ ∀ x ∈ l, R (f x) (g x) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]

theorem redBody_matches (θ : Valuation) (φ : CNF ℕ) :
    Matches θ (redBody φ) (redSource φ) ↔
      (∀ l ∈ φ.flatten, θ.intVal (2 * l.1) ++ θ.intVal (2 * l.1 + 1) = [leaf0]) ∧
      ∀ c ∈ φ, (c.map fun l => θ.intVal (litName l)).flatten = [leaf0] := by
  rw [redBody, redSource, matches_sym_iff]
  simp only [OTree.node.injEq, true_and, exists_eq_left']
  rw [matchesSeq_forall₂, forall₂_append_iff_of_length _ _ _ _ _ (by simp only [List.length_map]),
    forall₂_map_map, forall₂_map_map]
  · simp only [varGadget_matches, clauseGadget_matches]
  · intro c hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with ⟨l, -, rfl⟩ | ⟨c, -, rfl⟩
    · exact varGadget_notIntLeaf l
    · exact clauseGadget_notIntLeaf c

theorem flatten_map_ite {β : Type} (c : List (ℕ × Bool)) (p : ℕ × Bool → Bool) (x : β) :
    (c.map fun l => if p l then [x] else []).flatten = List.replicate (c.countP p) x := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [List.map_cons, List.flatten_cons, ih, List.countP_cons]
    by_cases h : p l
    · simp [h, List.replicate_succ]
    · simp [h]

theorem replicate_eq_singleton {β : Type} (n : ℕ) (x : β) :
    List.replicate n x = [x] ↔ n = 1 := by
  constructor
  · intro h
    simpa using congrArg List.length h
  · rintro rfl; rfl

/-- The valuation of the interval variables given by an assignment. -/
def assignVal (τ : ℕ → Bool) : Valuation where
  nodeVal _ := 0
  treeVal _ := leaf0
  intVal n := if (τ (n / 2) == (n % 2 == 0)) then [leaf0] else []

theorem assignVal_lit (τ : ℕ → Bool) (l : ℕ × Bool) :
    (assignVal τ).intVal (litName l) = if Literal.eval τ l then [leaf0] else [] := by
  obtain ⟨v, b⟩ := l
  simp only [assignVal, litName, Literal.eval]
  cases b <;> simp [Nat.mul_add_div]

theorem oneSatisfiable_iff_exists_matches (φ : CNF ℕ) :
    φ.OneSatisfiable ↔ ∃ θ, Matches θ (redBody φ) (redSource φ) := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨assignVal τ, (redBody_matches _ φ).2 ⟨fun l _ => ?_, fun c hc => ?_⟩⟩
    · have h0 := assignVal_lit τ (l.1, true)
      have h1 := assignVal_lit τ (l.1, false)
      simp only [litName, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at h0 h1
      rw [h0, h1]
      cases h : τ l.1 <;> simp [Literal.eval, h]
    · simp only [CNF.evalOne, List.all_eq_true] at hτ
      have := hτ c hc
      simp only [Clause.evalOne, beq_iff_eq] at this
      simp only [assignVal_lit, flatten_map_ite, replicate_eq_singleton]
      exact this
  · rintro ⟨θ, h⟩
    obtain ⟨hv, hc⟩ := (redBody_matches θ φ).1 h
    let τ : ℕ → Bool := fun v => !(θ.intVal (2 * v)).isEmpty
    have hlit : ∀ l ∈ φ.flatten, θ.intVal (litName l) = if Literal.eval τ l then [leaf0] else [] := by
      intro l hl
      have := hv l hl
      rw [List.append_eq_singleton_iff] at this
      obtain ⟨v, b⟩ := l
      rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> cases b <;>
        simp [litName, Literal.eval, τ, h0, h1]
    refine ⟨τ, ?_⟩
    simp only [CNF.evalOne, List.all_eq_true]
    intro c hcφ
    have := hc c hcφ
    rw [List.map_congr_left (fun l hl => hlit l (List.mem_flatten.2 ⟨c, hcφ, hl⟩)),
      flatten_map_ite, replicate_eq_singleton] at this
    simpa [Clause.evalOne] using this

theorem red_wellFormed (φ : CNF ℕ) : (redBody φ).WellFormed := by
  unfold Pattern.WellFormed redBody
  rw [OTreeLemmas.leavesOnly_node]
  refine ⟨fun h => h.elim, fun c hc => ?_⟩
  simp only [List.mem_append, List.mem_map] at hc
  rcases hc with ⟨l, -, rfl⟩ | ⟨c, -, rfl⟩
  · rw [varGadget, OTreeLemmas.leavesOnly_node]
    refine ⟨fun h => h.elim, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      · rw [intLeaf, OTreeLemmas.leavesOnly_node]; simp
  · rw [clauseGadget, OTreeLemmas.leavesOnly_node]
    refine ⟨fun h => h.elim, fun c hc => ?_⟩
    simp only [List.mem_map] at hc
    obtain ⟨l, -, rfl⟩ := hc
    rw [intLeaf, OTreeLemmas.leavesOnly_node]; simp

theorem red_isYes_iff (φ : CNF ℕ) : IsYes (red φ) ↔ φ.OneSatisfiable := by
  rw [oneSatisfiable_iff_exists_matches]
  constructor
  · rintro ⟨-, -, -, θ, v, hb, -, s', hs', -⟩
    have hv : v = [] := by
      cases v with
      | nil => rfl
      | cons i p => simp [red, redTarget, OTree.subtreeAt] at hs'
    subst hv
    obtain ⟨s, hs, hm⟩ := hb
    simp only [red, OTree.subtreeAt, Option.some.injEq] at hs
    subst hs
    exact ⟨θ, hm⟩
  · rintro ⟨θ, h⟩
    refine ⟨red_wellFormed φ, ?_, ?_, θ, [], ⟨_, rfl, h⟩, ⟨_, rfl, ?_⟩, _, rfl, rfl⟩
    · unfold Pattern.WellFormed
      show OTree.LeavesOnly _ redHead
      rw [redHead, OTreeLemmas.leavesOnly_node]; simp
    · intro l hl hvar
      simp only [red, redHead, OTreeLemmas.labels_node, List.flatMap_nil,
        List.mem_singleton] at hl
      subst hl
      exact hvar.elim
    · exact .sym 3 [] [] .nil

end Proof
