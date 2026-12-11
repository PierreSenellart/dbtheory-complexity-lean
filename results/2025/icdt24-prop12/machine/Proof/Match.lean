import Proof.Basic

/-!
# Elementary facts about trees, patterns and matches
-/

namespace Proof

open Problem Spec

namespace OTreeLemmas

variable {α : Type}

theorem subtrees_node (a : α) (cs : List (OTree α)) :
    (OTree.node a cs).subtrees = OTree.node a cs :: cs.flatMap OTree.subtrees := by
  rw [OTree.subtrees]
  congr 1
  show (cs.attach.flatMap fun x => x.1.subtrees) = _
  simp only [List.flatMap_def]
  congr 1
  exact List.attach_map_val (f := OTree.subtrees)

theorem labels_node (a : α) (cs : List (OTree α)) :
    (OTree.node a cs).labels = a :: cs.flatMap OTree.labels := by
  rw [OTree.labels]
  congr 1
  show (cs.attach.flatMap fun x => x.1.labels) = _
  simp only [List.flatMap_def]
  congr 1
  exact List.attach_map_val (f := OTree.labels)

theorem leavesOnly_node (P : α → Prop) (a : α) (cs : List (OTree α)) :
    OTree.LeavesOnly P (.node a cs) ↔ (P a → cs = []) ∧ ∀ c ∈ cs, OTree.LeavesOnly P c := by
  simp only [OTree.LeavesOnly, subtrees_node, List.mem_cons, List.mem_flatMap,
    forall_eq_or_imp, OTree.label, OTree.children]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc s hs => h2 s ⟨c, hc, hs⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s ⟨c, hc, hs⟩ => h2 c hc s hs⟩

end OTreeLemmas

open OTreeLemmas

/-! ## Inversion of matches -/

theorem matches_sym_iff (θ : Valuation) (a : ℕ) (cs : List Pattern) (s : OTree ℕ) :
    Matches θ (.node (.sym a) cs) s ↔ ∃ ds, s = .node a ds ∧ MatchesSeq θ cs ds := by
  constructor
  · intro h
    cases h with
    | sym _ _ ds h => exact ⟨ds, rfl, h⟩
  · rintro ⟨ds, rfl, h⟩
    exact .sym a cs ds h

theorem matches_nodeVar_iff (θ : Valuation) (x : ℕ) (cs : List Pattern) (s : OTree ℕ) :
    Matches θ (.node (.nodeVar x) cs) s ↔
      ∃ ds, s = .node (θ.nodeVal x) ds ∧ MatchesSeq θ cs ds := by
  constructor
  · intro h
    cases h with
    | nodeVar _ _ ds h => exact ⟨ds, rfl, h⟩
  · rintro ⟨ds, rfl, h⟩
    exact .nodeVar x cs ds h

theorem matches_treeVar_iff (θ : Valuation) (X : ℕ) (cs : List Pattern) (s : OTree ℕ) :
    Matches θ (.node (.treeVar X) cs) s ↔ cs = [] ∧ s = θ.treeVal X := by
  constructor
  · intro h
    cases h with
    | treeVar _ => exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .treeVar X

theorem not_matches_intVar (θ : Valuation) (Z : ℕ) (cs : List Pattern) (s : OTree ℕ) :
    ¬ Matches θ (.node (.intVar Z) cs) s := by
  intro h
  cases h

theorem matchesSeq_nil_iff (θ : Valuation) (ds : List (OTree ℕ)) :
    MatchesSeq θ [] ds ↔ ds = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil

/-- A pattern node that is not an interval-variable leaf. -/
def NotIntLeaf (c : Pattern) : Prop := ∀ Z, c ≠ .node (.intVar Z) []

theorem matchesSeq_cons_iff (θ : Valuation) (c : Pattern) (cs : List Pattern)
    (ds : List (OTree ℕ)) (hc : NotIntLeaf c) :
    MatchesSeq θ (c :: cs) ds ↔ ∃ d ds', ds = d :: ds' ∧ Matches θ c d ∧ MatchesSeq θ cs ds' := by
  constructor
  · intro h
    cases h with
    | interval Z _ ds h => exact absurd rfl (hc Z)
    | single _ _ d ds h1 h2 => exact ⟨d, ds, rfl, h1, h2⟩
  · rintro ⟨d, ds', rfl, h1, h2⟩
    exact .single c cs d ds' h1 h2

theorem matchesSeq_cons_int_iff (θ : Valuation) (Z : ℕ) (cs : List Pattern)
    (ds : List (OTree ℕ)) :
    MatchesSeq θ (.node (.intVar Z) [] :: cs) ds ↔
      ∃ ds', ds = θ.intVal Z ++ ds' ∧ MatchesSeq θ cs ds' := by
  constructor
  · intro h
    cases h with
    | interval _ _ ds h => exact ⟨ds, rfl, h⟩
    | single _ _ d ds h1 h2 => exact absurd h1 (not_matches_intVar θ Z [] d)
  · rintro ⟨ds', rfl, h⟩
    exact .interval Z cs ds' h

theorem matchesSeq_forall₂ (θ : Valuation) :
    ∀ (cs : List Pattern) (ds : List (OTree ℕ)), (∀ c ∈ cs, NotIntLeaf c) →
      (MatchesSeq θ cs ds ↔ List.Forall₂ (Matches θ) cs ds)
  | [], ds, _ => by rw [matchesSeq_nil_iff]; simp [List.forall₂_nil_left_iff]
  | c :: cs, ds, h => by
    rw [matchesSeq_cons_iff θ c cs ds (h c (by simp))]
    constructor
    · rintro ⟨d, ds', rfl, h1, h2⟩
      exact .cons h1 ((matchesSeq_forall₂ θ cs ds' fun c hc => h c (by simp [hc])).1 h2)
    · intro h'
      cases h' with
      | cons h1 h2 =>
        exact ⟨_, _, rfl, h1, (matchesSeq_forall₂ θ cs _ fun c hc => h c (by simp [hc])).2 h2⟩

theorem matchesSeq_ints (θ : Valuation) :
    ∀ (Zs : List ℕ) (ds : List (OTree ℕ)),
      MatchesSeq θ (Zs.map fun Z => .node (.intVar Z) []) ds ↔ ds = (Zs.map θ.intVal).flatten
  | [], ds => by simp [matchesSeq_nil_iff]
  | Z :: Zs, ds => by
    simp only [List.map_cons, List.flatten_cons]
    rw [matchesSeq_cons_int_iff]
    constructor
    · rintro ⟨ds', rfl, h⟩
      rw [(matchesSeq_ints θ Zs ds').1 h]
    · rintro rfl
      exact ⟨_, rfl, (matchesSeq_ints θ Zs _).2 rfl⟩

end Proof
