import Spec
import Proof.Forest

/-!
# Proof trees as multisets of ground hyperedges

The ground hypergraph of the paper (Section 5.1): a hyperedge is a rule of the program with
an assignment of constants to its variables, its source is the instantiated head, its targets
the instantiated intensional body atoms, and its label the instantiated extensional body atoms.

* `Proof.tree_of_multiset`: a multiset of hyperedges with conservation and reachability is
  the multiset of hyperedges of a proof tree (via `Proof.exists_forest`);
* `Proof.multiset_of_tree`: conversely, a proof tree gives such a multiset.
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem

/-! ### Basic facts about proof trees -/

theorem leavesList_eq : ∀ cs : List PTree, PTree.leavesList cs = cs.flatMap PTree.leaves
  | [] => rfl
  | c :: cs => by simp [PTree.leavesList, leavesList_eq cs]

theorem leaves_node_of_ne {α : Fact} {cs : List PTree} (h : cs ≠ []) :
    (PTree.node α cs).leaves = cs.flatMap PTree.leaves := by
  obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [PTree.leaves]
  exact leavesList_eq _

theorem leaves_leaf (α : Fact) : (PTree.node α []).leaves = [α] := by simp [PTree.leaves]

/-! ### Hyperedges -/

/-- The variables of a rule, without repetitions. -/
def varsOf (σ : Rule) : List ℕ := (σ.head.args ++ σ.body.flatMap (·.args)).dedup

/-- The assignment of a list of values to the variables of a rule. -/
def hOf (σ : Rule) (vals : List ℕ) : ℕ → ℕ := fun x => vals.getD ((varsOf σ).idxOf x) 0

/-- A ground hyperedge: a rule of the program (by index) and the values of its variables. -/
abbrev Edge (P : Program) := Fin P.length × List ℕ

variable {P : Program}

/-- The rule of a hyperedge. -/
def Edge.rule (e : Edge P) : Rule := P.get e.1

/-- The assignment of a hyperedge. -/
def Edge.h (e : Edge P) : ℕ → ℕ := hOf e.rule e.2

variable (P)

/-- The source of a hyperedge: its instantiated head. -/
def esrc (e : Edge P) : Fact := e.rule.head.inst e.h

/-- The targets of a hyperedge: its instantiated intensional body atoms, in order. -/
def etg (e : Edge P) : List Fact :=
  (e.rule.body.filter (fun a => decide (idb P a.pred))).map (RAtom.inst e.h)

/-- The leaves of a hyperedge: its instantiated extensional body atoms, in order. -/
def elv (e : Edge P) : List Fact :=
  (e.rule.body.filter (fun a => !decide (idb P a.pred))).map (RAtom.inst e.h)

/-- A hyperedge of the ground hypergraph of `D`: its values are the values of the variables,
taken in `dom(D)`, and its extensional atoms are facts of `D`. -/
def EOk (D : List Fact) (e : Edge P) : Prop :=
  e.2.length = (varsOf e.rule).length ∧ (∀ c ∈ e.2, inDom D c) ∧
    ∀ a ∈ e.rule.body, ¬ idb P a.pred → a.inst e.h ∈ D

variable {P}

theorem mem_varsOf_head {σ : Rule} {x : ℕ} (hx : x ∈ σ.head.args) : x ∈ varsOf σ := by
  simp [varsOf, hx]

theorem mem_varsOf_body {σ : Rule} {a : RAtom} (ha : a ∈ σ.body) {x : ℕ} (hx : x ∈ a.args) :
    x ∈ varsOf σ := by
  simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨a, ha, hx⟩

theorem hOf_mem {σ : Rule} {vals : List ℕ} (hlen : vals.length = (varsOf σ).length)
    {x : ℕ} (hx : x ∈ varsOf σ) : hOf σ vals x ∈ vals := by
  have hi : (varsOf σ).idxOf x < vals.length := hlen ▸ List.idxOf_lt_length_of_mem hx
  simp only [hOf, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem hOf_map {σ : Rule} (h : ℕ → ℕ) {x : ℕ} (hx : x ∈ varsOf σ) :
    hOf σ ((varsOf σ).map h) x = h x := by
  have hi : (varsOf σ).idxOf x < ((varsOf σ).map h).length := by
    simpa using List.idxOf_lt_length_of_mem hx
  simp only [hOf, List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_idxOf]

theorem inst_congr {a : RAtom} {h h' : ℕ → ℕ} (hh : ∀ x ∈ a.args, h x = h' x) :
    a.inst h = a.inst h' := by
  simp only [RAtom.inst, Fact.mk.injEq, true_and]
  exact List.map_congr_left hh

/-! ### Assembling the children of a node -/

/-- The children of a node using a rule with body `as` under `h`, the intensional ones being
given by `subs` in order and the extensional ones being leaves. -/
def assemble (h : ℕ → ℕ) : List RAtom → List PTree → List PTree
  | [], _ => []
  | a :: as, subs =>
    if idb P a.pred then subs.headD (.node (a.inst h) []) :: assemble h as subs.tail
    else .node (a.inst h) [] :: assemble h as subs

theorem assemble_labels (h : ℕ → ℕ) :
    ∀ (as : List RAtom) (subs : List PTree),
      subs.map PTree.label = (as.filter (fun a => decide (idb P a.pred))).map (RAtom.inst h) →
      (assemble (P := P) h as subs).map PTree.label = as.map (RAtom.inst h)
  | [], _, _ => rfl
  | a :: as, subs, hs => by
    by_cases ha : idb P a.pred
    · simp only [List.filter_cons, ha, decide_true, if_true, List.map_cons] at hs
      obtain ⟨s, ss, rfl⟩ : ∃ s ss, subs = s :: ss := by
        cases subs with
        | nil => simp at hs
        | cons s ss => exact ⟨s, ss, rfl⟩
      simp only [List.map_cons, List.cons.injEq] at hs
      simp only [assemble, ha, if_true, List.headD_cons, List.tail_cons, List.map_cons, hs.1,
        assemble_labels h as ss hs.2]
    · simp only [List.filter_cons, ha, decide_false] at hs
      simp only [assemble, ha, if_false, List.map_cons, PTree.label,
        assemble_labels h as subs hs]

theorem assemble_leaves (h : ℕ → ℕ) :
    ∀ (as : List RAtom) (subs : List PTree),
      subs.length = (as.filter (fun a => decide (idb P a.pred))).length →
      (((assemble (P := P) h as subs).flatMap PTree.leaves : List Fact) : Multiset Fact) =
        (((as.filter (fun a => !decide (idb P a.pred))).map (RAtom.inst h) : List Fact) :
          Multiset Fact) + ((subs.map (fun s => (s.leaves : Multiset Fact))).sum)
  | [], subs, hs => by
    have : subs = [] := List.eq_nil_of_length_eq_zero (by simpa using hs)
    subst this; simp [assemble]
  | a :: as, subs, hs => by
    by_cases ha : idb P a.pred
    · simp only [List.filter_cons, ha, decide_true, if_true, List.length_cons] at hs
      obtain ⟨s, ss, rfl⟩ : ∃ s ss, subs = s :: ss := by
        cases subs with
        | nil => simp at hs
        | cons s ss => exact ⟨s, ss, rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hs
      have ih := assemble_leaves h as ss hs
      simp only [assemble, ha, if_true, List.headD_cons, List.tail_cons, List.flatMap_cons,
        List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, if_false,
        List.map_cons, List.sum_cons]
      rw [← Multiset.coe_add, ih]
      abel
    · simp only [List.filter_cons, ha, decide_false, Bool.not_false, if_true, if_false,
        List.length_cons] at hs ⊢
      have ih := assemble_leaves h as subs hs
      simp only [assemble, ha, if_false, List.flatMap_cons, leaves_leaf, List.map_cons]
      rw [← Multiset.coe_add, ih]
      erw [← Multiset.cons_coe]
      rw [Multiset.coe_nil, ← add_assoc, Multiset.cons_zero, Multiset.singleton_add]
      rfl

theorem mem_assemble {h : ℕ → ℕ} :
    ∀ {as : List RAtom} {subs : List PTree} {t : PTree},
      subs.length = (as.filter (fun a => decide (idb P a.pred))).length →
      t ∈ assemble (P := P) h as subs →
      t ∈ subs ∨ ∃ a ∈ as, ¬ idb P a.pred ∧ t = .node (a.inst h) []
  | [], _, _, _, ht => by simp [assemble] at ht
  | a :: as, subs, t, hs, ht => by
    by_cases ha : idb P a.pred
    · simp only [List.filter_cons, ha, decide_true, if_true, List.length_cons] at hs
      obtain ⟨s, ss, rfl⟩ : ∃ s ss, subs = s :: ss := by
        cases subs with
        | nil => simp at hs
        | cons s ss => exact ⟨s, ss, rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hs
      simp only [assemble, ha, if_true, List.headD_cons, List.tail_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Or.inl List.mem_cons_self
      · rcases mem_assemble hs ht with h1 | ⟨b, hb, h2⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h2⟩
    · simp only [List.filter_cons, ha, decide_false] at hs
      simp only [assemble, ha, if_false, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Or.inr ⟨a, List.mem_cons_self, ha, rfl⟩
      · rcases mem_assemble hs ht with h1 | ⟨b, hb, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h2⟩

theorem assemble_ne_nil {h : ℕ → ℕ} {as : List RAtom} (has : as ≠ []) (subs : List PTree) :
    assemble (P := P) h as subs ≠ [] := by
  obtain ⟨a, as', rfl⟩ := List.exists_cons_of_ne_nil has
  simp only [assemble]
  split <;> simp

/-- The node built from a hyperedge and the trees of its targets. -/
def mkNode (e : Edge P) (subs : List PTree) : PTree :=
  .node (esrc P e) (assemble (P := P) e.h e.rule.body subs)

theorem edge_rule_mem (e : Edge P) : e.rule ∈ P := List.get_mem P e.1

/-- Instantiated atoms of an edge are in `base(D, Σ)`. -/
theorem inBase_inst {D : List Fact} (hwf : ∀ σ ∈ P, σ.WellFormed) {e : Edge P}
    (hok : EOk P D e) {a : RAtom} (ha : a = e.rule.head ∨ a ∈ e.rule.body) :
    inBase P D (a.inst e.h) := by
  have hσ := edge_rule_mem e
  obtain ⟨_, hhwf, hbwf, _⟩ := hwf _ hσ
  refine ⟨?_, ?_, ?_⟩
  · rcases ha with rfl | ha
    · exact ⟨e.rule, hσ, Or.inl rfl⟩
    · exact ⟨e.rule, hσ, Or.inr ⟨a, ha, rfl⟩⟩
  · rcases ha with rfl | ha
    · simpa [RAtom.inst, RAtom.WellFormed] using hhwf
    · simpa [RAtom.inst, RAtom.WellFormed] using hbwf a ha
  · intro c hc
    simp only [RAtom.inst, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    have hxv : x ∈ varsOf e.rule := by
      rcases ha with rfl | ha
      · exact mem_varsOf_head hx
      · exact mem_varsOf_body ha hx
    exact hok.2.1 _ (hOf_mem hok.1 hxv)

theorem mkNode_spec {D : List Fact} (hwf : ∀ σ ∈ P, σ.WellFormed) (e : Edge P)
    (subs : List PTree) (hok : EOk P D e) (hsubs : subs.map PTree.label = etg P e)
    (hgood : ∀ s ∈ subs, IsProofTree P D s) :
    IsProofTree P D (mkNode e subs) ∧ (mkNode e subs).label = esrc P e ∧
      ((mkNode e subs).leaves : Multiset Fact) =
        ((elv P e : List Fact) : Multiset Fact) + (subs.map (fun s => (s.leaves : Multiset Fact))).sum := by
  have hσ := edge_rule_mem e
  have hbne : e.rule.body ≠ [] := (hwf _ hσ).1
  have hlen : subs.length = (e.rule.body.filter (fun a => decide (idb P a.pred))).length := by
    have := congrArg List.length hsubs
    simpa [etg] using this
  refine ⟨?_, rfl, ?_⟩
  · refine IsProofTree.step _ _ e.rule e.h (inBase_inst hwf hok (Or.inl rfl))
      (assemble_ne_nil hbne _) hσ rfl ?_ ?_
    · exact (assemble_labels e.h _ subs hsubs).symm
    · intro t ht
      rcases mem_assemble hlen ht with ht | ⟨a, ha, hna, rfl⟩
      · exact hgood t ht
      · exact IsProofTree.leaf _ (inBase_inst hwf hok (Or.inr ha)) (hok.2.2 a ha hna)
  · rw [mkNode, leaves_node_of_ne (assemble_ne_nil hbne _), assemble_leaves e.h _ subs hlen]
    rfl

/-- **From multisets to proof trees.** -/
theorem tree_of_multiset {D : List Fact} (hwf : ∀ σ ∈ P, σ.WellFormed) (M : Multiset (Edge P))
    (r : Fact) (hok : ∀ e ∈ M, EOk P D e)
    (hcons : M.map (esrc P) = {r} + M.bind (fun e => ((etg P e : List Fact) : Multiset Fact)))
    (hreach : ∀ e ∈ M, Reach (esrc P) (etg P) {r} M (esrc P e)) :
    ∃ T : PTree, IsProofTree P D T ∧ T.label = r ∧
      (T.leaves : Multiset Fact) = M.bind (fun e => ((elv P e : List Fact) : Multiset Fact)) := by
  classical
  obtain ⟨Fs, hgood, hroots, hleaves⟩ :=
    exists_forest (esrc P) (etg P) (fun e => ((elv P e : List Fact) : Multiset Fact))
      PTree.label (fun T => (T.leaves : Multiset Fact)) (IsProofTree P D) (EOk P D) mkNode
      (fun e subs hok hs hg => mkNode_spec hwf e subs hok hs hg) M {r} hok hcons hreach
  obtain ⟨T, rfl⟩ : ∃ T, Fs = [T] := by
    have h1 := congrArg Multiset.card hroots
    simp only [Multiset.coe_card, List.length_map, Multiset.card_singleton] at h1
    exact List.length_eq_one_iff.mp h1
  refine ⟨T, hgood T List.mem_cons_self, ?_, ?_⟩
  · simpa using hroots
  · simpa using hleaves

/-! ### From proof trees to multisets -/

mutual
/-- The number of internal nodes labeled `v`. -/
def cntI (v : Fact) : PTree → ℕ
  | .node _ [] => 0
  | .node α (c :: cs) => (if α = v then 1 else 0) + cntIL v (c :: cs)
/-- The number of internal nodes labeled `v` in a list of trees. -/
def cntIL (v : Fact) : List PTree → ℕ
  | [] => 0
  | c :: cs => cntI v c + cntIL v cs
end

theorem cntIL_eq (v : Fact) : ∀ cs, cntIL v cs = (cs.map (cntI v)).sum
  | [] => rfl
  | c :: cs => by rw [cntIL, cntIL_eq v cs]; rfl

theorem cntI_node {v α : Fact} {cs : List PTree} (h : cs ≠ []) :
    cntI v (.node α cs) = (if α = v then 1 else 0) + (cs.map (cntI v)).sum := by
  obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil h
  rw [cntI, cntIL_eq]

theorem cntI_leaf (v α : Fact) : cntI v (.node α []) = 0 := by rw [cntI]

theorem Reach.mono_edges {V E : Type} {src : E → V} {tg : E → List V} {ρ : Multiset V}
    {M M' : Multiset E} {x : V} (h : Reach src tg ρ M x) (hM : ∀ e ∈ M, e ∈ M') :
    Reach src tg ρ M' x := by
  induction h with
  | base hv => exact .base hv
  | step _ he hv ih => exact .step ih (hM _ he) hv

/-- The intensional children of a node. -/
def idbKids (P : Program) (cs : List PTree) : List PTree :=
  cs.filter (fun c => decide (idb P c.label.pred))

theorem filter_inst_map (h : ℕ → ℕ) (body : List RAtom) (cs : List PTree)
    (hb : body.map (RAtom.inst h) = cs.map PTree.label) (p : Pred → Bool) :
    (cs.filter (fun c => p c.label.pred)).map PTree.label =
      (body.filter (fun a => p a.pred)).map (RAtom.inst h) := by
  induction body generalizing cs with
  | nil =>
    have : cs = [] := by simpa using hb.symm
    subst this; rfl
  | cons a as ih =>
    obtain ⟨c, cs', rfl⟩ : ∃ c cs', cs = c :: cs' := by
      cases cs with
      | nil => simp at hb
      | cons c cs' => exact ⟨c, cs', rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hb
    have hp : c.label.pred = a.pred := by rw [← hb.1]; rfl
    by_cases hpa : p a.pred
    · simp [hp, hpa, ih cs' hb.2, hb.1]
    · simp [hp, hpa, ih cs' hb.2]

theorem _root_.Problem.IsProofTree.inBase_label {D : List Fact} {T : PTree} (h : IsProofTree P D T) :
    inBase P D T.label := by
  cases h with
  | leaf _ hb _ => exact hb
  | step _ _ _ _ hb _ _ _ _ _ => exact hb

section Sums

variable {X E F : Type}

theorem map_list_sum (l : List X) (f : X → Multiset E) (g : E → F) :
    (l.map f).sum.map g = (l.map (fun x => (f x).map g)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Multiset.map_add, ih]

theorem bind_list_sum (l : List X) (f : X → Multiset E) (g : E → Multiset F) :
    (l.map f).sum.bind g = (l.map (fun x => (f x).bind g)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Multiset.add_bind, ih]

theorem count_list_sum [DecidableEq E] (l : List X) (f : X → Multiset E) (v : E) :
    Multiset.count v (l.map f).sum = (l.map (fun x => Multiset.count v (f x))).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem mem_list_sum {l : List X} {f : X → Multiset E} {e : E} (h : e ∈ (l.map f).sum) :
    ∃ x ∈ l, e ∈ f x := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hy'⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

theorem le_list_sum {l : List X} {f : X → Multiset E} {x : X} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Multiset.le_add_right _ _
    · exact (ih hx).trans (Multiset.le_add_left _ _)

theorem coe_flatMap (l : List X) (f : X → List E) :
    ((l.flatMap f : List E) : Multiset E) = (l.map (fun x => ((f x : List E) : Multiset E))).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [← Multiset.coe_add, ih]

theorem sum_filter_split {M : Type} [AddCommMonoid M] (p : X → Bool) (f : X → M) (l : List X) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : p x
    · simp [List.filter_cons, hx, ← ih, add_assoc]
    · simp [List.filter_cons, hx, ← ih, add_left_comm]

theorem coe_list_singletons (l : List X) (g : X → E) :
    ((l.map g : List E) : Multiset E) = (l.map (fun x => ({g x} : Multiset E))).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← Multiset.cons_coe, ih, Multiset.singleton_add]

end Sums

/-- **From proof trees to multisets.** -/
theorem multiset_of_tree {D : List Fact} (hwf : ∀ σ ∈ P, σ.WellFormed)
    (hD : ∀ f ∈ D, ¬ idb P f.pred) {T : PTree}
    (hT : IsProofTree P D T) (hidb : idb P T.label.pred) :
    ∃ M : Multiset (Edge P), (∀ e ∈ M, EOk P D e) ∧
      M.map (esrc P) = {T.label} + M.bind (fun e => ((etg P e : List Fact) : Multiset Fact)) ∧
      (∀ e ∈ M, Reach (esrc P) (etg P) {T.label} M (esrc P e)) ∧
      M.bind (fun e => ((elv P e : List Fact) : Multiset Fact)) = (T.leaves : Multiset Fact) ∧
      ∀ v, Multiset.count v (M.map (esrc P)) = cntI v T := by
  classical
  induction hT with
  | leaf α _ hα => exact absurd hidb (hD α hα)
  | step α cs σ h hbase hne hσ hhead hbody hkids ih =>
    -- the children that are leaves of `D`
    have hleafkid : ∀ c ∈ cs, ¬ idb P c.label.pred → ∃ β, c = .node β [] ∧ β ∈ D := by
      intro c hc hnc
      have := hkids c hc
      cases this with
      | leaf β _ hβ => exact ⟨β, rfl, hβ⟩
      | step β cs' σ' h' _ _ hσ' hhead' _ _ =>
        exfalso; apply hnc
        simp only [PTree.label]
        rw [← hhead']
        exact ⟨σ', hσ', rfl⟩
    -- the hyperedge used at the root
    obtain ⟨i, hi⟩ := List.get_of_mem hσ
    let e : Edge P := (i, (varsOf σ).map h)
    have he_rule : e.rule = σ := hi
    have hagree : ∀ x ∈ varsOf σ, e.h x = h x := by
      intro x hx
      simp only [Edge.h, e]
      rw [show (Edge.rule ((i, (varsOf σ).map h) : Edge P)) = σ from hi]
      exact hOf_map h hx
    have hinst : ∀ a, (a = σ.head ∨ a ∈ σ.body) → a.inst e.h = a.inst h := by
      intro a ha
      apply inst_congr
      intro x hx
      rcases ha with rfl | ha
      · exact hagree x (mem_varsOf_head hx)
      · exact hagree x (mem_varsOf_body ha hx)
    have hsrc : esrc P e = α := by
      simp only [esrc, he_rule, hinst _ (Or.inl rfl), hhead]
    have htg : etg P e = (idbKids P cs).map PTree.label := by
      simp only [etg, idbKids, he_rule]
      rw [filter_inst_map h σ.body cs hbody (fun R => decide (idb P R))]
      exact List.map_congr_left fun a ha => hinst a (Or.inr (List.mem_of_mem_filter ha))
    have hlv : elv P e = (cs.filter (fun c => !decide (idb P c.label.pred))).map PTree.label := by
      simp only [elv, he_rule]
      rw [filter_inst_map h σ.body cs hbody (fun R => !decide (idb P R))]
      exact List.map_congr_left fun a ha => hinst a (Or.inr (List.mem_of_mem_filter ha))
    -- every body atom is the label of a child
    have hchild : ∀ a ∈ σ.body, ∃ c ∈ cs, c.label = a.inst h := by
      intro a ha
      have : a.inst h ∈ cs.map PTree.label := hbody ▸ List.mem_map_of_mem ha
      obtain ⟨c, hc, hcl⟩ := List.mem_map.mp this
      exact ⟨c, hc, hcl⟩
    have hok : EOk P D e := by
      refine ⟨by simp [e, he_rule], ?_, ?_⟩
      · intro c hc
        simp only [e, List.mem_map] at hc
        obtain ⟨x, hx, rfl⟩ := hc
        have hxb : ∃ a ∈ σ.body, x ∈ a.args := by
          simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap] at hx
          rcases hx with hx | hx
          · exact (hwf σ hσ).2.2.2 x hx
          · exact hx
        obtain ⟨a, ha, hxa⟩ := hxb
        obtain ⟨c, hc, hcl⟩ := hchild a ha
        have hb := (hkids c hc).inBase_label
        rw [hcl] at hb
        exact hb.2.2 _ (by simp only [RAtom.inst]; exact List.mem_map_of_mem hxa)
      · intro a ha hna
        rw [he_rule] at ha
        obtain ⟨c, hc, hcl⟩ := hchild a ha
        have hcp : c.label.pred = a.pred := by rw [hcl]; rfl
        obtain ⟨β, rfl, hβ⟩ := hleafkid c hc (by rw [hcp]; exact hna)
        rw [hinst a (Or.inr ha), ← hcl]
        exact hβ
    -- the multisets of the intensional children
    have hex : ∀ c, ∃ Mc : Multiset (Edge P), c ∈ cs → idb P c.label.pred →
        (∀ e ∈ Mc, EOk P D e) ∧
        Mc.map (esrc P) = {c.label} + Mc.bind (fun e => ((etg P e : List Fact) : Multiset Fact)) ∧
        (∀ e ∈ Mc, Reach (esrc P) (etg P) {c.label} Mc (esrc P e)) ∧
        Mc.bind (fun e => ((elv P e : List Fact) : Multiset Fact)) = (c.leaves : Multiset Fact) ∧
        ∀ v, Multiset.count v (Mc.map (esrc P)) = cntI v c := by
      intro c
      by_cases hc : c ∈ cs ∧ idb P c.label.pred
      · obtain ⟨Mc, hMc⟩ := ih c hc.1 hc.2
        exact ⟨Mc, fun _ _ => hMc⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
    choose Mk hMk using hex
    have hMkK : ∀ c ∈ idbKids P cs, _ := fun c hc =>
      hMk c (List.mem_of_mem_filter hc) (by simpa [idbKids] using (List.mem_filter.mp hc).2)
    set K := idbKids P cs with hK
    let M : Multiset (Edge P) := e ::ₘ (K.map Mk).sum
    have hMmem : ∀ c ∈ K, ∀ f ∈ Mk c, f ∈ M := fun c hc f hf =>
      Multiset.mem_cons_of_mem (Multiset.mem_of_le (le_list_sum hc) hf)
    refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rcases Multiset.mem_cons.mp hf with rfl | hf
      · exact hok
      · obtain ⟨c, hc, hfc⟩ := mem_list_sum hf
        exact (hMkK c hc).1 f hfc
    · simp only [M, Multiset.map_cons, Multiset.cons_bind, hsrc, htg, PTree.label]
      rw [map_list_sum, bind_list_sum]
      have : (K.map (fun c => (Mk c).map (esrc P))).sum =
          (K.map (fun c => ({c.label} : Multiset Fact))).sum +
            (K.map (fun c => (Mk c).bind (fun e => ((etg P e : List Fact) : Multiset Fact)))).sum := by
        rw [← List.sum_map_add]
        exact congrArg List.sum (List.map_congr_left fun c hc => (hMkK c hc).2.1)
      rw [this, ← coe_list_singletons, Multiset.singleton_add]
    · intro f hf
      have hroot : Reach (esrc P) (etg P) {α} M (esrc P e) := .base (by simp [hsrc])
      rcases Multiset.mem_cons.mp hf with rfl | hf
      · simpa [PTree.label] using hroot
      · obtain ⟨c, hc, hfc⟩ := mem_list_sum hf
        have hr := ((hMkK c hc).2.2.1 f hfc).mono_edges (hMmem c hc)
        refine hr.trans fun y hy => ?_
        rw [Multiset.mem_singleton.mp hy]
        refine .step hroot (Multiset.mem_cons_self _ _) ?_
        rw [htg]
        exact List.mem_map_of_mem hc
    · simp only [M, Multiset.cons_bind]
      rw [bind_list_sum, leaves_node_of_ne hne, coe_flatMap, hlv]
      have h1 : (K.map (fun c => (Mk c).bind (fun e => ((elv P e : List Fact) : Multiset Fact)))).sum
          = (K.map (fun c => ((c.leaves : List Fact) : Multiset Fact))).sum :=
        congrArg List.sum (List.map_congr_left fun c hc => (hMkK c hc).2.2.2.1)
      rw [h1, coe_list_singletons]
      have h2 : ((cs.filter (fun c => !decide (idb P c.label.pred))).map
            (fun c => ({c.label} : Multiset Fact))).sum =
          ((cs.filter (fun c => !decide (idb P c.label.pred))).map
            (fun c => ((c.leaves : List Fact) : Multiset Fact))).sum := by
        refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
        have hc' := List.mem_filter.mp hc
        obtain ⟨β, rfl, _⟩ := hleafkid c hc'.1 (by simpa using hc'.2)
        simp [leaves_leaf, PTree.label]
      rw [h2, hK, idbKids]
      rw [add_comm]
      exact sum_filter_split _ _ _
    · intro v
      simp only [M, Multiset.map_cons, Multiset.count_cons, hsrc]
      rw [map_list_sum, count_list_sum, cntI_node hne]
      have h1 : (K.map (fun c => Multiset.count v ((Mk c).map (esrc P)))).sum =
          (K.map (cntI v)).sum :=
        congrArg List.sum (List.map_congr_left fun c hc => (hMkK c hc).2.2.2.2 v)
      have h2 : (cs.map (cntI v)).sum = (K.map (cntI v)).sum := by
        rw [← sum_filter_split (fun c => decide (idb P c.label.pred)) (cntI v) cs]
        have : ((cs.filter (fun c => !decide (idb P c.label.pred))).map (cntI v)).sum = 0 := by
          apply List.sum_eq_zero
          intro n hn
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
          have hc' := List.mem_filter.mp hc
          obtain ⟨β, rfl, _⟩ := hleafkid c hc'.1 (by simpa using hc'.2)
          exact cntI_leaf v β
        rw [this, add_zero, hK, idbKids]
      rw [h1, h2]
      by_cases hv : v = α
      · simp [hv, add_comm]
      · simp [hv, Ne.symm hv]

end Proof
