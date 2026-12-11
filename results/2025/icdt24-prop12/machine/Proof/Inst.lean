import Proof.Trees
import Proof.Growth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Instantiation of patterns

`instF θ σ` is the forest obtained from `σ` by replacing every variable by its value under `θ`
(a pattern rooted at an interval variable gives a forest, any other pattern a single tree). For a
well-formed pattern `σ` not rooted at an interval variable, `Matches θ σ s ↔ instF θ σ = [s]`. The
fold `inst` of the verifier computes the serialisation of the instantiation.
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

mutual
/-- Instantiation of a pattern. -/
def instF (θ : Valuation) : Pattern → List (OTree ℕ)
  | .node (.sym a) cs => [.node a (instL θ cs)]
  | .node (.nodeVar x) cs => [.node (θ.nodeVal x) (instL θ cs)]
  | .node (.treeVar X) _ => [θ.treeVal X]
  | .node (.intVar Z) _ => θ.intVal Z

/-- Instantiation of a list of sibling patterns. -/
def instL (θ : Valuation) : List Pattern → List (OTree ℕ)
  | [] => []
  | c :: cs => instF θ c ++ instL θ cs
end

/-- The pattern is rooted at an interval variable. -/
def IsIntRoot : Pattern → Prop
  | .node (.intVar _) _ => True
  | _ => False

theorem instF_single (θ : Valuation) (σ : Pattern) (h : ¬ IsIntRoot σ) :
    ∃ d, instF θ σ = [d] := by
  obtain ⟨l, cs⟩ := σ
  cases l with
  | sym a => exact ⟨.node a (instL θ cs), by simp [instF]⟩
  | nodeVar x => exact ⟨.node (θ.nodeVal x) (instL θ cs), by simp [instF]⟩
  | treeVar X => exact ⟨θ.treeVal X, by simp [instF]⟩
  | intVar Z => exact absurd trivial h

theorem wf_node (l : PLabel) (cs : List Pattern) :
    (Pattern.WellFormed (.node l cs)) ↔
      (l.IsTreeOrIntVar → cs = []) ∧ ∀ c ∈ cs, c.WellFormed :=
  OTreeLemmas.leavesOnly_node _ _ _

mutual
theorem matches_iff (θ : Valuation) : ∀ (σ : Pattern), σ.WellFormed → ¬ IsIntRoot σ →
    ∀ s, (Matches θ σ s ↔ instF θ σ = [s])
  | .node (.sym a) cs, hwf, _, s => by
    rw [matches_sym_iff]
    have hcs := ((wf_node _ _).1 hwf).2
    simp only [instF, List.cons.injEq, and_true]
    constructor
    · rintro ⟨ds, rfl, h⟩
      rw [(matchesL_iff θ cs hcs ds).1 h]
    · rintro rfl
      exact ⟨_, rfl, (matchesL_iff θ cs hcs _).2 rfl⟩
  | .node (.nodeVar x) cs, hwf, _, s => by
    rw [matches_nodeVar_iff]
    have hcs := ((wf_node _ _).1 hwf).2
    simp only [instF, List.cons.injEq, and_true]
    constructor
    · rintro ⟨ds, rfl, h⟩
      rw [(matchesL_iff θ cs hcs ds).1 h]
    · rintro rfl
      exact ⟨_, rfl, (matchesL_iff θ cs hcs _).2 rfl⟩
  | .node (.treeVar X) cs, hwf, _, s => by
    rw [matches_treeVar_iff]
    have hcs := ((wf_node _ _).1 hwf).1 trivial
    simp only [instF, List.cons.injEq, and_true, hcs, true_and]
    exact eq_comm
  | .node (.intVar Z) cs, _, h, _ => absurd trivial h

theorem matchesL_iff (θ : Valuation) : ∀ (cs : List Pattern), (∀ c ∈ cs, c.WellFormed) →
    ∀ ds, (MatchesSeq θ cs ds ↔ instL θ cs = ds)
  | [], _, ds => by rw [matchesSeq_nil_iff, instL]; exact eq_comm
  | .node (.intVar Z) cs' :: cs, hwf, ds => by
    have hc := hwf _ List.mem_cons_self
    have hcs' := ((wf_node _ _).1 hc).1 trivial
    subst hcs'
    have hrest : ∀ c ∈ cs, c.WellFormed := fun c hc => hwf c (List.mem_cons_of_mem _ hc)
    rw [matchesSeq_cons_int_iff, instL, instF]
    constructor
    · rintro ⟨ds', rfl, h⟩
      rw [(matchesL_iff θ cs hrest ds').1 h]
    · rintro rfl
      exact ⟨_, rfl, (matchesL_iff θ cs hrest _).2 rfl⟩
  | .node (.sym a) cs' :: cs, hwf, ds => matchesL_cons θ _ cs hwf ds (fun h => h) (by
      intro Z h; cases h) (matches_iff θ _ (hwf _ List.mem_cons_self) (fun h => h))
      (matchesL_iff θ cs (fun c hc => hwf c (List.mem_cons_of_mem _ hc)))
  | .node (.nodeVar x) cs' :: cs, hwf, ds => matchesL_cons θ _ cs hwf ds (fun h => h) (by
      intro Z h; cases h) (matches_iff θ _ (hwf _ List.mem_cons_self) (fun h => h))
      (matchesL_iff θ cs (fun c hc => hwf c (List.mem_cons_of_mem _ hc)))
  | .node (.treeVar X) cs' :: cs, hwf, ds => matchesL_cons θ _ cs hwf ds (fun h => h) (by
      intro Z h; cases h) (matches_iff θ _ (hwf _ List.mem_cons_self) (fun h => h))
      (matchesL_iff θ cs (fun c hc => hwf c (List.mem_cons_of_mem _ hc)))

theorem matchesL_cons (θ : Valuation) (c : Pattern) (cs : List Pattern)
    (_ : ∀ c' ∈ c :: cs, c'.WellFormed) (ds : List (OTree ℕ)) (hint : ¬ IsIntRoot c)
    (hc : NotIntLeaf c) (hm : ∀ s, (Matches θ c s ↔ instF θ c = [s]))
    (hl : ∀ ds, (MatchesSeq θ cs ds ↔ instL θ cs = ds)) :
    (MatchesSeq θ (c :: cs) ds ↔ instL θ (c :: cs) = ds) := by
  rw [matchesSeq_cons_iff θ c cs ds hc, instL]
  obtain ⟨d₀, hd₀⟩ := instF_single θ c hint
  rw [hd₀]
  constructor
  · rintro ⟨d, ds', rfl, h1, h2⟩
    rw [(hm d).1 h1] at hd₀
    rw [(hl ds').1 h2]
    simp only [List.cons.injEq, and_true] at hd₀
    simp [hd₀]
  · rintro rfl
    exact ⟨d₀, _, rfl, (hm d₀).2 hd₀, (hl _).2 rfl⟩
end

/-! ## The valuation given by a witness -/

open Classical in
/-- The tree serialised by a token list, if any. -/
noncomputable def parseT (L : List TTok) : OTree ℕ :=
  if h : ∃ t, ser t = L then h.choose else .node 0 []

theorem ser_parseT {L : List TTok} (h : ∃ t, ser t = L) : ser (parseT L) = L := by
  unfold parseT
  split
  · rename_i h'; exact h'.choose_spec
  · exact absurd h ‹_›

theorem parseT_ser (t : OTree ℕ) : parseT (ser t) = t :=
  ser_injective (ser_parseT ⟨t, rfl⟩)

/-- The valuation described by witness entries. -/
noncomputable def thetaE (E : List Entry) : Valuation where
  nodeVal x := (((lookup E (plabelBits (.nodeVar x))).headD []).headD (0, 0)).1
  treeVal X := parseT ((lookup E (plabelBits (.treeVar X))).headD [(0, 0)])
  intVal Z := (lookup E (plabelBits (.intVar Z))).map parseT

/-- All token lists of the witness are serialisations of trees. -/
def EValid (E : List Entry) : Prop := ∀ e ∈ E, ∀ L ∈ e.2, ∃ t : OTree ℕ, ser t = L

theorem lookup_valid {E : List Entry} (hE : EValid E) (l : List Bool) :
    ∀ L ∈ lookup E l, ∃ t : OTree ℕ, ser t = L := by
  rcases lookup_cases E l with h | ⟨e, he, h⟩
  · rw [h]; simp
  · rw [h]; exact hE e he

theorem headD_valid {E : List Entry} (hE : EValid E) (l : List Bool) :
    ∃ t : OTree ℕ, ser t = (lookup E l).headD [(0, 0)] := by
  have := lookup_valid hE l
  cases h : lookup E l with
  | nil => exact ⟨.node 0 [], rfl⟩
  | cons L _ => exact this L (by simp [h])

theorem pser_node (l : PLabel) (cs : List Pattern) :
    pser (.node l cs) = (plabelBits l, cs.length) :: cs.flatMap pser := by
  simp only [pser, ser_node, List.map_cons, List.map_flatMap]
  rfl

theorem flatten_map_instF (θ : Valuation) : ∀ cs : List Pattern,
    (cs.map fun c => (instF θ c).map ser).flatten = (instL θ cs).map ser
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons, List.flatten_cons, flatten_map_instF θ cs, instL, List.map_append]

theorem flatten_map_ser (L : List (OTree ℕ)) : (L.map ser).flatten = L.flatMap ser := by
  rw [List.flatMap_def]

section Fold

variable (E : List Entry) (hE : EValid E)
include hE

mutual
theorem inst_fold : ∀ (σ : Pattern), σ.WellFormed → ∀ st : Stack,
    (pser σ).reverse.foldl (istep E) st = ((instF (thetaE E) σ).map ser) :: st
  | .node l cs, hwf, st => by
    have hcs := ((wf_node _ _).1 hwf).2
    rw [pser_node, List.reverse_cons, List.foldl_append, instL_fold cs hcs st, List.foldl_cons,
      List.foldl_nil]
    set g := fun c => (instF (thetaE E) c).map ser
    cases l with
    | intVar Z =>
      have h0 := ((wf_node _ _).1 hwf).1 trivial
      subst h0
      simp only [istep, plabelBits, isIntB, List.headD_cons, List.tail_cons, Bool.and_self,
        ite_true, List.map_nil, List.nil_append, instF, thetaE, List.map_map]
      congr 1
      conv_lhs => rw [← List.map_id (lookup E _)]
      refine List.map_congr_left fun L hL => ?_
      exact (ser_parseT (lookup_valid hE _ L hL)).symm
    | treeVar X =>
      have h0 := ((wf_node _ _).1 hwf).1 trivial
      subst h0
      simp only [istep, plabelBits, isIntB, isTreeB, List.headD_cons, List.tail_cons,
        Bool.and_false, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_self, ite_true,
        List.map_nil, List.nil_append, instF, thetaE, List.map_cons]
      rw [ser_parseT (headD_valid hE _)]
    | sym a =>
      have hk : (cs.map g).length = cs.length := List.length_map _
      simp only [istep, plabelBits, isIntB, isTreeB, List.headD_cons, List.tail_cons,
        Bool.and_false, Bool.false_eq_true, ite_false, takeB_eq, dropB_eq,
        List.take_left' hk, List.drop_left' hk, instF, List.map_cons, List.map_nil]
      simp only [buildTree, nodeLabel, isNodeB, List.headD_cons, List.tail_cons, Bool.not_false,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, List.drop_succ_cons,
        List.drop_zero, ofBits_encNat, ser_node, g, flatten_map_instF, List.length_map,
        flatten_map_ser]
    | nodeVar x =>
      have hk : (cs.map g).length = cs.length := List.length_map _
      simp only [istep, plabelBits, isIntB, isTreeB, List.headD_cons, List.tail_cons,
        Bool.and_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.and_false, takeB_eq,
        dropB_eq, List.take_left' hk, List.drop_left' hk, instF, List.map_cons, List.map_nil]
      simp only [buildTree, nodeLabel, isNodeB, List.headD_cons, List.tail_cons, Bool.not_false,
        Bool.and_true, ite_true, ser_node, g, flatten_map_instF, List.length_map,
        flatten_map_ser, thetaE]
      rfl

theorem instL_fold : ∀ (cs : List Pattern), (∀ c ∈ cs, c.WellFormed) → ∀ st : Stack,
    (cs.flatMap pser).reverse.foldl (istep E) st =
      (cs.map fun c => (instF (thetaE E) c).map ser) ++ st
  | [], _, st => rfl
  | c :: cs, hwf, st => by
    rw [List.flatMap_cons, List.reverse_append, List.foldl_append,
      instL_fold cs (fun c hc => hwf c (List.mem_cons_of_mem _ hc)) st,
      inst_fold c (hwf c List.mem_cons_self)]
    rfl
end

theorem inst_eq (σ : Pattern) (hwf : σ.WellFormed) :
    inst E (pser σ) = [(instF (thetaE E) σ).map ser] := by
  rw [inst, inst_fold E hE σ hwf]

end Fold

end Proof
