import Problem
import DescriptiveComplexity.PSpace
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum

/-!
# `WhyMultiplicity_NR[Q]` on finite structures

The statement of Theorem 3.6 (2) of Calautti, Livshits, Pieris, Schneider, "Below and Above
Why-Provenance for Datalog Queries" (PODS 2024): for every Datalog query `q`, the problem
`WhyMultiplicity_NR[q]` of `Problem` is in PSPACE, and for some `q` it is PSPACE-hard.

* `Spec.L q`: the vocabulary, with for every extensional predicate `p` of `q` the relations
  `db p` and `bag p` (of the arity of `p`) and `bit p` (one more), and the relations `ans`
  (of the arity of the answer predicate), `pos`, `le` and `junk`;
* `Spec.problem q`: the problem on structures, the elements being the constants and the
  multiplicities being read in binary off the bit positions;
* `Spec.wfSentence q`, `Spec.wellFormed q`: the structures representing well-formed instances;
* `Spec.encoding q`, `Spec.faithful q`, `Spec.decoding q`: the encoding of the instances of
  `Problem`, its faithfulness, and the decoding of well-formed structures;
* `MainStatement`: the result.

The notions of `Problem` (proof trees, non-recursiveness, bag supports) are restated for an
arbitrary type of constants (`Spec.GFact`, `Spec.GTree`, `Spec.Inst`), so that they can be
read both on the concrete instances (`Spec.cInst`, constants in `ℕ`) and on structures
(`Spec.sInst`, constants the elements).
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

open Problem

/-! ## The schema of a query -/

/-- The predicate names occurring in the program. -/
def predsOf (q : Param) : Finset ℕ :=
  q.program.biUnion fun σ => (σ.atoms.map RAtom.pred).toFinset

/-- The intensional predicates: those occurring in a rule head. -/
def idbOf (q : Param) : Finset ℕ := q.program.image fun σ => σ.head.pred

/-- The extensional predicates `edb(Σ)`. -/
def edbPreds (q : Param) : Finset ℕ := predsOf q \ idbOf q

/-- All atoms of the program. -/
def atomsOf (q : Param) : Finset RAtom := q.program.biUnion fun σ => σ.atoms.toFinset

/-- The arity of a predicate of the program (`0` for a predicate not occurring in it). -/
def arity (q : Param) (p : ℕ) : ℕ :=
  (atomsOf q).sup fun a => if a.pred = p then a.vars.length else 0

/-- The extensional predicates, as a type. -/
abbrev Edb (q : Param) : Type := {p // p ∈ edbPreds q}

theorem mem_atomsOf {q : Param} {a : RAtom} : a ∈ atomsOf q ↔ ∃ σ ∈ q.program, a ∈ σ.atoms := by
  simp [atomsOf]

theorem arity_eq {q : Param} {p n : ℕ} (h : HasArity q p n) : arity q p = n := by
  obtain ⟨σ, hσ, a, ha, hp, hn⟩ := h
  apply le_antisymm
  · refine Finset.sup_le fun b hb => ?_
    obtain ⟨τ, hτ, hb⟩ := mem_atomsOf.mp hb
    split_ifs with hbp
    · exact (q.arity_consistent τ hτ σ hσ b hb a ha (hbp.trans hp.symm)).le.trans hn.le
    · exact Nat.zero_le _
  · have := Finset.le_sup (f := fun a => if a.pred = p then a.vars.length else 0)
      (mem_atomsOf.mpr ⟨σ, hσ, ha⟩)
    simp only [hp, ite_true] at this
    rw [arity]; omega

theorem mem_predsOf {q : Param} {p : ℕ} : p ∈ predsOf q ↔ ∃ n, HasArity q p n := by
  simp only [predsOf, Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨σ, hσ, a, ha, rfl⟩
    exact ⟨_, σ, hσ, a, ha, rfl, rfl⟩
  · rintro ⟨n, σ, hσ, a, ha, rfl, -⟩
    exact ⟨σ, hσ, a, ha, rfl⟩

theorem mem_idbOf {q : Param} {p : ℕ} : p ∈ idbOf q ↔ IsIdb q p := by
  simp [idbOf, IsIdb]

theorem mem_edbPreds {q : Param} {p : ℕ} : p ∈ edbPreds q ↔ IsEdb q p := by
  simp only [edbPreds, Finset.mem_sdiff, mem_predsOf, mem_idbOf, IsEdb]

theorem hasArity_iff {q : Param} {p n : ℕ} :
    HasArity q p n ↔ p ∈ predsOf q ∧ n = arity q p := by
  constructor
  · intro h
    exact ⟨mem_predsOf.mpr ⟨n, h⟩, (arity_eq h).symm⟩
  · rintro ⟨hp, rfl⟩
    obtain ⟨m, hm⟩ := mem_predsOf.mp hp
    rwa [arity_eq hm]

theorem overEdb_iff {q : Param} {f : Fact} :
    OverEdb q f ↔ f.pred ∈ edbPreds q ∧ f.args.length = arity q f.pred := by
  rw [OverEdb, mem_edbPreds, OverSch, hasArity_iff]
  constructor
  · rintro ⟨he, -, hn⟩
    exact ⟨he, hn⟩
  · rintro ⟨he, hn⟩
    exact ⟨he, mem_predsOf.mpr he.1, hn⟩

theorem hasArity_answer (q : Param) : HasArity q q.answer (arity q q.answer) := by
  obtain ⟨σ, hσ, hh⟩ := q.answer_idb
  have h : HasArity q q.answer σ.head.vars.length :=
    ⟨σ, hσ, σ.head, List.mem_cons_self .., hh, rfl⟩
  rwa [arity_eq h]

/-! ## The vocabulary -/

/-- The relation symbols, for a fixed query `q`:
* `db p`, for each extensional predicate `p`, of the arity of `p`: the facts of `D` over `p`;
* `bag p`, of the arity of `p`: the facts over `p` of the underlying set `D'` of the bag;
* `bit p`, of the arity of `p` plus one: `bit p (c̄, x)` states that the bit of the position
  `x` of the multiplicity `μ(p(c̄))` is set;
* `ans`, of the arity of the answer predicate: the tuple `t̄`;
* `pos` (unary): the bit positions;
* `le` (binary): the order of the bit positions, giving the place values;
* `junk` (unary): marks the encodings of instances that the vocabulary cannot represent. -/
inductive Rel (q : Param) : ℕ → Type
  | db (p : Edb q) : Rel q (arity q p)
  | bag (p : Edb q) : Rel q (arity q p)
  | bit (p : Edb q) : Rel q (arity q p + 1)
  | ans : Rel q (arity q q.answer)
  | pos : Rel q 1
  | le : Rel q 2
  | junk : Rel q 1

/-- The vocabulary of the instances of `WhyMultiplicity_NR[q]`: relational, with the symbols
of `Rel q`. -/
def L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `db p`. -/
def rDb {q : Param} (p : Edb q) : (L q).Relations (arity q p) := Rel.db p
/-- The symbol `bag p`. -/
def rBag {q : Param} (p : Edb q) : (L q).Relations (arity q p) := Rel.bag p
/-- The symbol `bit p`. -/
def rBit {q : Param} (p : Edb q) : (L q).Relations (arity q p + 1) := Rel.bit p
/-- The symbol `ans`. -/
def rAns (q : Param) : (L q).Relations (arity q q.answer) := Rel.ans
/-- The symbol `pos`. -/
def rPos (q : Param) : (L q).Relations 1 := Rel.pos
/-- The symbol `le`. -/
def rLe (q : Param) : (L q).Relations 2 := Rel.le
/-- The symbol `junk`. -/
def rJunk (q : Param) : (L q).Relations 1 := Rel.junk

/-! ## Proof trees over an arbitrary set of constants

The notions of `Problem` (facts, proof trees, non-recursiveness, bag supports), restated for
facts whose constants range over an arbitrary type `α`. With `α = ℕ` they are the notions of
`Problem`; on a structure `A` of the vocabulary they are read with the elements of `A` as
constants. -/

/-- A fact whose constants are taken from `α`: a predicate name and a tuple of constants. -/
structure GFact (α : Type) where
  pred : ℕ
  args : List α

/-- Renaming the constants of a fact. -/
def GFact.map {α β : Type} (f : α → β) (a : GFact α) : GFact β := ⟨a.pred, a.args.map f⟩

/-- `R(h(x̄))` for a map `h` from variables to constants of `α`. -/
def ginst {α : Type} (h : ℕ → α) (a : RAtom) : GFact α := ⟨a.pred, a.vars.map h⟩

/-- Finite rooted trees whose nodes are labeled with facts over `α`, children in order. -/
inductive GTree (α : Type) where
  | node : GFact α → List (GTree α) → GTree α

/-- The label of the root. -/
def GTree.label {α : Type} : GTree α → GFact α
  | .node a _ => a

mutual
/-- The list of the leaf labels of a tree. -/
def GTree.leaves {α : Type} : GTree α → List (GFact α)
  | .node a [] => [a]
  | .node _ (c :: cs) => GTree.leaves c ++ GTree.leavesList cs
/-- The concatenation of the leaf labels of a list of trees. -/
def GTree.leavesList {α : Type} : List (GTree α) → List (GFact α)
  | [] => []
  | c :: cs => GTree.leaves c ++ GTree.leavesList cs
end

/-- `GOccurs b T`: some node of `T` is labeled with `b`. -/
inductive GOccurs {α : Type} : GFact α → GTree α → Prop
  | root (a : GFact α) (cs : List (GTree α)) : GOccurs a (.node a cs)
  | child (b a : GFact α) (cs : List (GTree α)) (c : GTree α) :
      c ∈ cs → GOccurs b c → GOccurs b (.node a cs)

/-- Non-recursive trees: no node has a proper descendant with the same label. -/
inductive GNonRec {α : Type} : GTree α → Prop
  | node (a : GFact α) (cs : List (GTree α)) :
      (∀ c ∈ cs, ¬ GOccurs a c) → (∀ c ∈ cs, GNonRec c) → GNonRec (.node a cs)

/-- The data of an instance, over constants from `α`: the facts of the database, the
candidate tuples `t̄`, the facts of the underlying set `D'` of the bag, and the
multiplicities. -/
structure Inst (α : Type) where
  db : GFact α → Prop
  ans : List α → Prop
  inBag : GFact α → Prop
  mult : GFact α → ℕ

namespace Inst

variable {α : Type} (q : Param) (X : Inst α)

/-- The active domain: the constants occurring in a fact of the database. -/
def InDom (c : α) : Prop := ∃ f, X.db f ∧ c ∈ f.args

/-- `base(D, Σ)`: facts over `sch(Σ)` with constants from the active domain. -/
def InBase (f : GFact α) : Prop :=
  HasArity q f.pred f.args.length ∧ ∀ c ∈ f.args, X.InDom c

/-- Proof trees w.r.t. the database and `Σ` (Definition 2.1), as in `Problem.IsProofTree`. -/
inductive IsPT : GTree α → Prop
  | leaf (a : GFact α) : X.InBase q a → X.db a → IsPT (.node a [])
  | step (a : GFact α) (cs : List (GTree α)) (σ : Rule) (h : ℕ → α) :
      X.InBase q a → cs ≠ [] → σ ∈ q.program →
      a = ginst h σ.head → cs.map GTree.label = σ.body.map (ginst h) →
      (∀ c ∈ cs, IsPT c) → IsPT (.node a cs)

open Classical in
/-- The bag condition: the leaf labels of `T` are exactly the facts of the bag, each with
its multiplicity as number of occurrences. -/
def BagEq (T : GTree α) : Prop :=
  (∀ a, a ∈ T.leaves ↔ X.inBag a) ∧ ∀ a, X.inBag a → T.leaves.count a = X.mult a

/-- The yes-instances: for some candidate tuple `t̄`, there is a non-recursive proof tree of
`R(t̄)` whose bag support is the bag. -/
def Yes : Prop :=
  ∃ t, X.ans t ∧ ∃ T : GTree α, X.IsPT q T ∧ T.label = ⟨q.answer, t⟩ ∧ GNonRec T ∧ X.BagEq T

end Inst

/-! ### Renaming constants -/

mutual
/-- Renaming the constants of all labels of a tree. -/
def GTree.map {α β : Type} (f : α → β) : GTree α → GTree β
  | .node a cs => .node (a.map f) (GTree.mapList f cs)
/-- Renaming the constants of all labels of a list of trees. -/
def GTree.mapList {α β : Type} (f : α → β) : List (GTree α) → List (GTree β)
  | [] => []
  | c :: cs => GTree.map f c :: GTree.mapList f cs
end

section Rename

variable {α β : Type}

theorem GTree.mapList_eq (f : α → β) : ∀ cs : List (GTree α), GTree.mapList f cs = cs.map (GTree.map f)
  | [] => rfl
  | c :: cs => by simp [GTree.mapList, GTree.mapList_eq f cs]

theorem GTree.map_node (f : α → β) (a : GFact α) (cs : List (GTree α)) :
    GTree.map f (.node a cs) = .node (a.map f) (cs.map (GTree.map f)) := by
  rw [GTree.map, GTree.mapList_eq]

theorem GTree.label_map (f : α → β) (T : GTree α) : (T.map f).label = T.label.map f := by
  cases T; rfl

theorem GTree.leavesList_eq : ∀ cs : List (GTree α), GTree.leavesList cs = cs.flatMap GTree.leaves
  | [] => rfl
  | c :: cs => by simp [GTree.leavesList, GTree.leavesList_eq cs]

theorem GTree.leaves_node_ne (a : GFact α) (cs : List (GTree α)) (h : cs ≠ []) :
    (GTree.node a cs).leaves = cs.flatMap GTree.leaves := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => simp [GTree.leaves, GTree.leavesList_eq]

theorem GTree.leaves_map (f : α → β) (T : GTree α) :
    (T.map f).leaves = T.leaves.map (GFact.map f) := by
  match T with
  | .node a [] => simp [GTree.map, GTree.mapList, GTree.leaves]
  | .node a (c :: cs) =>
    rw [GTree.map_node, GTree.leaves_node_ne _ _ (by simp),
      GTree.leaves_node_ne _ _ (by simp), List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun d hd => ?_
    have : sizeOf d < sizeOf (GTree.node a (c :: cs)) := by
      have := List.sizeOf_lt_of_mem hd
      simp only [GTree.node.sizeOf_spec]
      omega
    exact GTree.leaves_map f d
termination_by sizeOf T

theorem GOccurs.map (f : α → β) {b : GFact α} {T : GTree α} (h : GOccurs b T) :
    GOccurs (b.map f) (T.map f) := by
  induction h with
  | root cs => rw [GTree.map_node]; exact .root _ _
  | child a cs c hc _ ih =>
    rw [GTree.map_node]; exact .child _ _ _ _ (List.mem_map_of_mem hc) ih

theorem GOccurs.of_map (f : α → β) {b' : GFact β} {T' : GTree β} (h : GOccurs b' T') :
    ∀ T : GTree α, T' = T.map f → ∃ b, GOccurs b T ∧ b.map f = b' := by
  induction h with
  | root cs =>
    rintro ⟨a₀, cs₀⟩ hT
    rw [GTree.map_node] at hT
    cases hT
    exact ⟨a₀, .root _ _, rfl⟩
  | child a cs c hc _ ih =>
    rintro ⟨a₀, cs₀⟩ hT
    rw [GTree.map_node] at hT
    cases hT
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨b₀, hb₀, hb⟩ := ih c₀ rfl
    exact ⟨b₀, .child _ _ _ _ hc₀ hb₀, hb⟩

/-- Renaming is injective on facts whose constants lie in a set on which the renaming is
injective. -/
theorem GFact.map_injOn (f : α → β) (S : α → Prop)
    (hinj : ∀ c d, S c → S d → f c = f d → c = d) {a b : GFact α}
    (ha : ∀ c ∈ a.args, S c) (hb : ∀ c ∈ b.args, S c) (h : a.map f = b.map f) : a = b := by
  obtain ⟨p, xs⟩ := a
  obtain ⟨p', ys⟩ := b
  simp only [GFact.map, GFact.mk.injEq] at h ha hb
  obtain ⟨rfl, h⟩ := h
  suffices xs = ys by rw [this]
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.mem_cons, forall_eq_or_imp] at ha hb
      rw [hinj x y ha.1 hb.1 h.1, ih ha.2 ys hb.2 h.2]

theorem count_map_injOn {γ δ : Type} [DecidableEq γ] [DecidableEq δ] (g : γ → δ) (S : γ → Prop)
    (hinj : ∀ a b, S a → S b → g a = g b → a = b) (a : γ) (ha : S a) :
    ∀ l : List γ, (∀ b ∈ l, S b) → (l.map g).count (g a) = l.count a
  | [] => fun _ => rfl
  | b :: l => fun hl => by
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    rw [count_map_injOn g S hinj a ha l (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    congr 1
    by_cases hab : b = a
    · simp [hab]
    · have : g b ≠ g a := fun h => hab (hinj b a (hl b (List.mem_cons_self ..)) ha h)
      simp [hab, this]

end Rename

namespace Inst

variable {α β : Type} {q : Param}

theorem InBase.map {X : Inst α} {Y : Inst β} (f : α → β)
    (hdb : ∀ a, X.db a → Y.db (a.map f)) {a : GFact α} (h : X.InBase q a) :
    Y.InBase q (a.map f) := by
  refine ⟨by simpa [GFact.map] using h.1, fun c hc => ?_⟩
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨g, hg, hcg⟩ := h.2 c₀ hc₀
  exact ⟨g.map f, hdb g hg, List.mem_map_of_mem hcg⟩

theorem IsPT.map {X : Inst α} {Y : Inst β} (f : α → β)
    (hdb : ∀ a, X.db a → Y.db (a.map f)) {T : GTree α} (h : X.IsPT q T) :
    Y.IsPT q (T.map f) := by
  induction h with
  | leaf a hb hd =>
    rw [GTree.map_node]; exact .leaf _ (hb.map f hdb) (hdb a hd)
  | step a cs σ h hb hne hσ ha hcs _ ih =>
    rw [GTree.map_node]
    refine .step _ _ σ (f ∘ h) (hb.map f hdb) (by simpa using hne) hσ ?_ ?_ ?_
    · subst ha; simp [GFact.map, ginst, List.map_map]
    · rw [List.map_map, show GTree.label ∘ GTree.map f = GFact.map f ∘ GTree.label from
        funext fun T => GTree.label_map f T, ← List.map_map, hcs, List.map_map]
      exact List.map_congr_left fun a _ => by simp [GFact.map, ginst, List.map_map]
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ih c₀ hc₀

/-- Every label of a proof tree is in `base(D, Σ)`. -/
theorem IsPT.inBase {X : Inst α} {T : GTree α} (h : X.IsPT q T) :
    ∀ b, GOccurs b T → X.InBase q b := by
  induction h with
  | leaf a hb _ =>
    intro b hocc
    cases hocc with
    | root => exact hb
    | child _ _ c hc _ => simp at hc
  | step a cs σ h hb _ _ _ _ _ ih =>
    intro b hocc
    cases hocc with
    | root => exact hb
    | child _ _ c hc hoc => exact ih c hc b hoc

/-- The leaves of a proof tree are facts of the database, in `base(D, Σ)`. -/
theorem IsPT.leaves {X : Inst α} {T : GTree α} (h : X.IsPT q T) :
    ∀ b ∈ T.leaves, X.db b ∧ X.InBase q b := by
  induction h with
  | leaf a hb hd =>
    intro b hbm
    simp only [GTree.leaves, List.mem_singleton] at hbm
    subst hbm
    exact ⟨hd, hb⟩
  | step a cs σ h hb hne _ _ _ _ ih =>
    intro b hbm
    rw [GTree.leaves_node_ne _ _ hne, List.mem_flatMap] at hbm
    obtain ⟨c, hc, hbc⟩ := hbm
    exact ih c hc b hbc

theorem GNonRec.map {X : Inst α} (f : α → β)
    (hinj : ∀ c d, X.InDom c → X.InDom d → f c = f d → c = d) {T : GTree α}
    (h : X.IsPT q T) (hn : GNonRec T) : GNonRec (T.map f) := by
  induction h with
  | leaf a _ _ =>
    rw [GTree.map_node]; exact .node _ _ (by simp) (by simp)
  | step a cs σ h hb _ _ _ _ hcs ih =>
    rw [GTree.map_node]
    cases hn with
    | node _ _ hno hnc =>
    refine .node _ _ (fun c' hc' hocc => ?_) (fun c' hc' => ?_)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨b, hbo, hbe⟩ := GOccurs.of_map f hocc c rfl
      have hbb := (hcs c hc).inBase b hbo
      have := GFact.map_injOn f X.InDom hinj hbb.2 hb.2 hbe
      exact hno c hc (this ▸ hbo)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ih c hc (hnc c hc)

/-- **Transport.** A renaming of constants that is injective on the active domain and maps
the database, the tuples, the bag and the multiplicities of `X` to those of `Y` maps
yes-instances to yes-instances. -/
theorem Yes.map {X : Inst α} {Y : Inst β} (f : α → β)
    (hinj : ∀ c d, X.InDom c → X.InDom d → f c = f d → c = d)
    (hdb : ∀ a, X.db a → Y.db (a.map f))
    (hans : ∀ t, X.ans t → Y.ans (t.map f))
    (hbag : ∀ b, Y.inBag b ↔ ∃ a, X.inBag a ∧ a.map f = b)
    (hmult : ∀ a, X.inBag a → Y.mult (a.map f) = X.mult a) :
    X.Yes q → Y.Yes q := by
  classical
  rintro ⟨t, ht, T, hT, hroot, hnr, hmem, hcount⟩
  refine ⟨t.map f, hans t ht, T.map f, hT.map f hdb, ?_, GNonRec.map f hinj hT hnr, ?_, ?_⟩
  · rw [GTree.label_map, hroot]; rfl
  · intro b
    rw [GTree.leaves_map, hbag, List.mem_map]
    exact exists_congr fun a => and_congr_left fun _ => hmem a
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := (hbag b).mp hb
    have hal := (hT.leaves a ((hmem a).mpr ha)).2
    rw [GTree.leaves_map, hmult a ha, ← hcount a ha]
    exact count_map_injOn (GFact.map f) (fun b => ∀ c ∈ b.args, X.InDom c)
      (fun a b ha hb => GFact.map_injOn f X.InDom hinj ha hb) a hal.2 _
      fun b hb => (hT.leaves b hb).2.2

end Inst

/-! ## The problem on structures -/

section Str

variable {q : Param} {A : Type} [(L q).Structure A]

/-- A list of elements is in the relation `R`: it has the arity of `R`, and the tuple it lists
is related by `R`. -/
def RelOn {n : ℕ} (R : (L q).Relations n) (xs : List A) : Prop :=
  ∃ h : xs.length = n, RelMap R (fun j => xs.get (Fin.cast h.symm j))

variable (q) in
/-- The element `x` is a bit position. -/
def IsPos (x : A) : Prop := RelMap (rPos q) ![x]

variable (q) in
/-- The order `x ≤ y` of bit positions. -/
def LeRel (x y : A) : Prop := RelMap (rLe q) ![x, y]

variable (q) in
/-- The element `x` carries the junk mark. -/
def IsJunk (x : A) : Prop := RelMap (rJunk q) ![x]

variable (q A) in
open Classical in
/-- The instance a structure represents, with its elements as constants:
* the facts of the database are the facts `p(c̄)` with `p` extensional and `db p (c̄)`;
* the candidate tuples `t̄` are those with `ans (t̄)`;
* the facts of the bag are the facts `p(c̄)` with `p` extensional and `bag p (c̄)`;
* the multiplicity of `p(c̄)` is the number whose binary digits are the positions `x` with
  `bit p (c̄, x)`, the place value of a position being `2 ^ r` with `r` the number of positions
  strictly below it for `le` (`DescriptiveComplexity.binNum`). -/
noncomputable def sInst : Inst A where
  db f := ∃ hp : f.pred ∈ edbPreds q, RelOn (rDb ⟨f.pred, hp⟩) f.args
  ans t := RelOn (rAns q) t
  inBag f := ∃ hp : f.pred ∈ edbPreds q, RelOn (rBag ⟨f.pred, hp⟩) f.args
  mult f := if hp : f.pred ∈ edbPreds q then
      binNum (LeRel q (A := A)) (IsPos q)
        (fun x => RelOn (rBit ⟨f.pred, hp⟩) (f.args ++ [x]))
    else 0

end Str

section Iso

variable {q : Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]

theorem relOn_map_equiv (e : A ≃[L q] B) {n : ℕ} (R : (L q).Relations n) (xs : List A) :
    RelOn R (xs.map e) ↔ RelOn R xs := by
  unfold RelOn
  simp only [List.length_map]
  refine exists_congr fun h => ?_
  have : (fun j : Fin n => (xs.map e).get (Fin.cast (by simpa using h.symm) j)) =
      e ∘ fun j => xs.get (Fin.cast h.symm j) := by
    funext j; simp
  rw [this]
  exact StrongHomClass.map_rel e R _

theorem sInst_yes_of_equiv (e : A ≃[L q] B) : (sInst q A).Yes q → (sInst q B).Yes q := by
  refine Inst.Yes.map e (fun c d _ _ h => e.injective h) ?_ ?_ ?_ ?_
  · rintro ⟨p, xs⟩ ⟨hp, h⟩
    exact ⟨hp, (relOn_map_equiv e _ xs).mpr h⟩
  · intro t h
    exact (relOn_map_equiv e _ t).mpr h
  · rintro ⟨p, ys⟩
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨⟨p, ys.map e.symm⟩, ⟨hp, ?_⟩, ?_⟩
      · rw [← relOn_map_equiv e]
        simpa [List.map_map, Function.comp_def, e.apply_symm_apply] using h
      · simp [GFact.map, List.map_map, Function.comp_def, e.apply_symm_apply]
    · rintro ⟨⟨p, xs⟩, ⟨hp, h⟩, he⟩
      simp only [GFact.map, GFact.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hp, (relOn_map_equiv e _ xs).mpr h⟩
  · rintro ⟨p, xs⟩ ⟨hp, -⟩
    simp only [sInst, GFact.map, dite_eq_left, hp]
    refine (binNum_equiv e.toEquiv (fun x y => ?_) (fun x => ?_) (fun x => ?_)).symm
    · simp only [LeRel]
      rw [← StrongHomClass.map_rel e]
      congr! 1; funext j; fin_cases j <;> rfl
    · simp only [IsPos]
      rw [← StrongHomClass.map_rel e]
      congr! 1; funext j; fin_cases j; rfl
    · rw [← relOn_map_equiv e]; simp; rfl

end Iso

/-- **The problem on finite structures**: the structure, read as an instance with its
elements as constants (`sInst`), has a candidate tuple `t̄` such that `R(t̄)` has a
non-recursive proof tree w.r.t. its database and `Σ` whose bag support is its bag. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := (sInst q A).Yes q
  iso_invariant e := ⟨sInst_yes_of_equiv e, sInst_yes_of_equiv e.symm⟩

/-! ## The concrete instances, read with the generic notions -/

/-- A fact of `Problem`, as a fact over `ℕ`. -/
def toGF (f : Fact) : GFact ℕ := ⟨f.pred, f.args⟩

/-- A fact over `ℕ`, as a fact of `Problem`. -/
def ofGF (f : GFact ℕ) : Fact := ⟨f.pred, f.args⟩

@[simp] theorem ofGF_toGF (f : Fact) : ofGF (toGF f) = f := rfl
@[simp] theorem toGF_ofGF (f : GFact ℕ) : toGF (ofGF f) = f := rfl

mutual
/-- A proof tree of `Problem`, as a tree over `ℕ`. -/
def toG : PTree → GTree ℕ
  | .node a cs => .node (toGF a) (toGList cs)
/-- A list of trees of `Problem`, as trees over `ℕ`. -/
def toGList : List PTree → List (GTree ℕ)
  | [] => []
  | c :: cs => toG c :: toGList cs
end

mutual
/-- A tree over `ℕ`, as a tree of `Problem`. -/
def ofG : GTree ℕ → PTree
  | .node a cs => .node (ofGF a) (ofGList cs)
/-- A list of trees over `ℕ`, as trees of `Problem`. -/
def ofGList : List (GTree ℕ) → List PTree
  | [] => []
  | c :: cs => ofG c :: ofGList cs
end

/-- The instance `I`, read with the generic notions: its database, its tuple, the facts of
its bag and their multiplicities (the largest one given for the fact). -/
def cInst (I : Instance) : Inst ℕ where
  db f := ofGF f ∈ I.db
  ans t := t = I.tuple
  inBag f := ∃ k, (ofGF f, k) ∈ I.bag
  mult f := (I.bag.filter fun p => p.1 = ofGF f).sup Prod.snd

section Bridge

theorem toGList_eq : ∀ cs : List PTree, toGList cs = cs.map toG
  | [] => rfl
  | c :: cs => by simp [toGList, toGList_eq cs]

theorem ofGList_eq : ∀ cs : List (GTree ℕ), ofGList cs = cs.map ofG
  | [] => rfl
  | c :: cs => by simp [ofGList, ofGList_eq cs]

theorem toG_node (a : Fact) (cs : List PTree) :
    toG (.node a cs) = .node (toGF a) (cs.map toG) := by rw [toG, toGList_eq]

theorem ofG_node (a : GFact ℕ) (cs : List (GTree ℕ)) :
    ofG (.node a cs) = .node (ofGF a) (cs.map ofG) := by rw [ofG, ofGList_eq]

theorem ofG_toG (T : PTree) : ofG (toG T) = T := by
  match T with
  | .node a cs =>
    rw [toG_node, ofG_node, List.map_map, ofGF_toGF]
    congr 1
    conv_rhs => rw [← List.map_id cs]
    refine List.map_congr_left fun c hc => ?_
    have : sizeOf c < sizeOf (PTree.node a cs) := by
      have := List.sizeOf_lt_of_mem hc
      simp only [PTree.node.sizeOf_spec]
      omega
    exact ofG_toG c
termination_by sizeOf T

theorem toG_ofG (T : GTree ℕ) : toG (ofG T) = T := by
  match T with
  | .node a cs =>
    rw [ofG_node, toG_node, List.map_map, toGF_ofGF]
    congr 1
    conv_rhs => rw [← List.map_id cs]
    refine List.map_congr_left fun c hc => ?_
    have : sizeOf c < sizeOf (GTree.node a cs) := by
      have := List.sizeOf_lt_of_mem hc
      simp only [GTree.node.sizeOf_spec]
      omega
    exact toG_ofG c
termination_by sizeOf T

theorem label_toG (T : PTree) : (toG T).label = toGF T.label := by cases T; rfl

theorem label_ofG (T : GTree ℕ) : (ofG T).label = ofGF T.label := by cases T; rfl

theorem leavesList_eq : ∀ cs : List PTree, PTree.leavesList cs = cs.flatMap PTree.leaves
  | [] => rfl
  | c :: cs => by simp [PTree.leavesList, leavesList_eq cs]

theorem leaves_node_ne (a : Fact) (cs : List PTree) (h : cs ≠ []) :
    (PTree.node a cs).leaves = cs.flatMap PTree.leaves := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => simp [PTree.leaves, leavesList_eq]

theorem leaves_toG (T : PTree) : (toG T).leaves = T.leaves.map toGF := by
  match T with
  | .node a [] => simp [toG_node, GTree.leaves, PTree.leaves]
  | .node a (c :: cs) =>
    rw [toG_node, GTree.leaves_node_ne _ _ (by simp), leaves_node_ne _ _ (by simp),
      List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun d hd => ?_
    have : sizeOf d < sizeOf (PTree.node a (c :: cs)) := by
      have := List.sizeOf_lt_of_mem hd
      simp only [PTree.node.sizeOf_spec]
      omega
    exact leaves_toG d
termination_by sizeOf T

theorem leaves_ofG (T : GTree ℕ) : (ofG T).leaves = T.leaves.map ofGF := by
  have := leaves_toG (ofG T)
  rw [toG_ofG] at this
  rw [this, List.map_map]
  exact (List.map_id _).symm

theorem occurs_toG {b : Fact} {T : PTree} (h : Occurs b T) : GOccurs (toGF b) (toG T) := by
  induction h with
  | root cs => rw [toG_node]; exact .root _ _
  | child a cs c hc _ ih => rw [toG_node]; exact .child _ _ _ _ (List.mem_map_of_mem hc) ih

theorem occurs_ofG {b : GFact ℕ} {T : GTree ℕ} (h : GOccurs b T) : Occurs (ofGF b) (ofG T) := by
  induction h with
  | root cs => rw [ofG_node]; exact .root _ _
  | child a cs c hc _ ih => rw [ofG_node]; exact .child _ _ _ _ (List.mem_map_of_mem hc) ih

theorem nonRec_toG {T : PTree} (h : NonRecursive T) : GNonRec (toG T) := by
  induction h with
  | node a cs hno _ ih =>
    rw [toG_node]
    refine .node _ _ (fun c' hc' hocc => ?_) (fun c' hc' => ?_)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have := occurs_ofG hocc
      rw [ofG_toG, ofGF_toGF] at this
      exact hno c hc this
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ih c hc

theorem nonRec_ofG {T : GTree ℕ} (h : GNonRec T) : NonRecursive (ofG T) := by
  induction h with
  | node a cs hno _ ih =>
    rw [ofG_node]
    refine .node _ _ (fun c' hc' hocc => ?_) (fun c' hc' => ?_)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have := occurs_toG hocc
      rw [toG_ofG, toGF_ofGF] at this
      exact hno c hc this
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ih c hc

variable {q : Param} {I : Instance}

theorem inDom_cInst {c : ℕ} : (cInst I).InDom c ↔ InDom I.db c := by
  constructor
  · rintro ⟨f, hf, hc⟩; exact ⟨ofGF f, hf, hc⟩
  · rintro ⟨f, hf, hc⟩; exact ⟨toGF f, hf, hc⟩

theorem inBase_cInst {f : GFact ℕ} : (cInst I).InBase q f ↔ InBase q I.db (ofGF f) := by
  simp only [Inst.InBase, InBase, OverSch, inDom_cInst]
  rfl

theorem isPT_toG {T : PTree} (h : IsProofTree q I.db T) : (cInst I).IsPT q (toG T) := by
  induction h with
  | leaf a hb hd =>
    rw [toG_node]; exact .leaf _ (inBase_cInst.mpr hb) hd
  | step a cs σ h hb hne hσ ha hcs _ ih =>
    rw [toG_node]
    refine .step _ _ σ h (inBase_cInst.mpr hb) (by simpa using hne) hσ (by subst ha; rfl) ?_ ?_
    · rw [List.map_map, show GTree.label ∘ toG = toGF ∘ PTree.label from
        funext fun T => label_toG T, ← List.map_map, hcs, List.map_map]
      rfl
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ih c₀ hc₀

theorem isPT_ofG {T : GTree ℕ} (h : (cInst I).IsPT q T) : IsProofTree q I.db (ofG T) := by
  induction h with
  | leaf a hb hd =>
    rw [ofG_node]; exact .leaf _ (inBase_cInst.mp hb) hd
  | step a cs σ h hb hne hσ ha hcs _ ih =>
    rw [ofG_node]
    refine .step _ _ σ h (inBase_cInst.mp hb) (by simpa using hne) hσ (by subst ha; rfl) ?_ ?_
    · rw [List.map_map, show PTree.label ∘ ofG = ofGF ∘ GTree.label from
        funext fun T => label_ofG T, ← List.map_map, hcs, List.map_map]
      rfl
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ih c₀ hc₀

/-- With a functional bag, the multiplicity read by `cInst` is the one of the bag. -/
theorem mult_cInst (hfun : ∀ p ∈ I.bag, ∀ p' ∈ I.bag, p.1 = p'.1 → p.2 = p'.2)
    {f : Fact} {k : ℕ} (hk : (f, k) ∈ I.bag) : (cInst I).mult (toGF f) = k := by
  simp only [cInst, ofGF_toGF]
  apply le_antisymm
  · refine Finset.sup_le fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    exact (hfun p hp'.1 (f, k) hk hp'.2).le
  · exact Finset.le_sup (f := Prod.snd) (s := I.bag.filter fun p => p.1 = f) (b := (f, k))
      (by simp [Finset.mem_filter, hk])

/-- **Bridge.** With a functional bag, `InWhyMultNR` is the generic `Yes` of `cInst`. -/
theorem inWhyMultNR_iff (hfun : ∀ p ∈ I.bag, ∀ p' ∈ I.bag, p.1 = p'.1 → p.2 = p'.2) :
    InWhyMultNR q I ↔ (cInst I).Yes q := by
  classical
  constructor
  · rintro ⟨T, hT, hroot, hnr, hmem, hcount⟩
    refine ⟨I.tuple, rfl, toG T, isPT_toG hT, by rw [label_toG, hroot]; rfl, nonRec_toG hnr,
      fun a => ?_, fun a ha => ?_⟩
    · rw [leaves_toG, List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact (hmem b).mp hb
      · intro h; exact ⟨ofGF a, (hmem _).mpr h, rfl⟩
    · obtain ⟨k, hk⟩ := ha
      have hc := hcount _ hk
      simp only at hc
      rw [leaves_toG, show a = toGF (ofGF a) from rfl, mult_cInst hfun hk, ← hc]
      exact count_map_injOn toGF (fun _ => True) (fun a b _ _ h => by
        rw [← ofGF_toGF a, h, ofGF_toGF]) _ trivial _ (fun _ _ => trivial)
  · rintro ⟨t, rfl, T, hT, hroot, hnr, hmem, hcount⟩
    refine ⟨ofG T, isPT_ofG hT, by rw [label_ofG, hroot]; rfl, nonRec_ofG hnr,
      fun a => ?_, fun p hp => ?_⟩
    · rw [leaves_ofG, List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact (hmem b).mp hb
      · intro h; exact ⟨toGF a, (hmem _).mpr h, rfl⟩
    · have hb : (cInst I).inBag (toGF p.1) := ⟨p.2, hp⟩
      rw [leaves_ofG, ← ofGF_toGF p.1,
        count_map_injOn ofGF (fun _ => True) (fun a b _ _ h => by
          rw [← toGF_ofGF a, h, toGF_ofGF]) _ trivial _ (fun _ _ => trivial),
        hcount _ hb, mult_cInst hfun hp]

end Bridge

/-! ## Input restrictions -/

section Restrictions

variable {q : Param} {I : Instance}

theorem inBase_root {D : Finset Fact} {T : PTree} (h : IsProofTree q D T) : InBase q D T.label := by
  cases h with
  | leaf a hb _ => exact hb
  | step a cs σ h hb => exact hb

theorem leaves_mem_db {T : PTree} (h : IsProofTree q I.db T) : ∀ b ∈ T.leaves, b ∈ I.db := by
  intro b hb
  have := ((isPT_toG h).leaves (toGF b) (by rw [leaves_toG]; exact List.mem_map_of_mem hb)).1
  exact this

/-- The yes-instances of `InWhyMultNR` satisfy the input restrictions `t̄ ∈ dom(D)^ar(R)`,
`D' ⊆ D` and `μ > 0`. -/
theorem restrictions_of_inWhyMultNR (h : InWhyMultNR q I) :
    (∀ c ∈ I.tuple, InDom I.db c) ∧ (∀ p ∈ I.bag, p.1 ∈ I.db ∧ 0 < p.2) := by
  obtain ⟨T, hT, hroot, -, hmem, hcount⟩ := h
  refine ⟨fun c hc => ?_, fun p hp => ?_⟩
  · have := (inBase_root hT).2
    rw [hroot] at this
    exact this c hc
  · have hl : p.1 ∈ T.leaves := (hmem p.1).mpr ⟨p.2, hp⟩
    refine ⟨leaves_mem_db hT _ hl, ?_⟩
    rw [← hcount p hp]
    exact List.count_pos_iff.mpr hl

/-- The input restrictions that the structures of `L q` cannot represent: every fact of `D`
and of the bag is over `edb(Σ)`, `t̄` has the arity of `R`, and the bag gives a single
multiplicity to each fact. An instance violating one of them is encoded with the junk mark;
the other input restrictions (`t̄ ∈ dom(D)^ar(R)`, `D' ⊆ D`, `μ > 0`) are represented in the
structure and checked by `wfSentence`. -/
def Representable (q : Param) (I : Instance) : Prop :=
  (∀ f ∈ I.db, f.pred ∈ edbPreds q ∧ f.args.length = arity q f.pred) ∧
  I.tuple.length = arity q q.answer ∧
  (∀ p ∈ I.bag, p.1.pred ∈ edbPreds q ∧ p.1.args.length = arity q p.1.pred) ∧
  (∀ p ∈ I.bag, ∀ p' ∈ I.bag, p.1 = p'.1 → p.2 = p'.2)

instance (q : Param) (I : Instance) : Decidable (Representable q I) := by
  unfold Representable; infer_instance

theorem representable_of_wellFormed (h : WellFormed q I) : Representable q I := by
  obtain ⟨hdb, har, -, hbag, hfun⟩ := h
  refine ⟨fun f hf => overEdb_iff.mp (hdb f hf), arity_eq har ▸ rfl, fun p hp => ?_, hfun⟩
  exact overEdb_iff.mp (hdb _ (hbag p hp).1)

theorem wellFormed_of (hr : Representable q I) (h : InWhyMultNR q I) : WellFormed q I := by
  obtain ⟨hdom, hbag⟩ := restrictions_of_inWhyMultNR h
  obtain ⟨hdb, har, -, hfun⟩ := hr
  refine ⟨fun f hf => overEdb_iff.mpr (hdb f hf), ?_, hdom, hbag, hfun⟩
  rw [har]; exact hasArity_answer q

end Restrictions

/-! ## The encoding -/

/-- The constants of an instance: those of the facts of `D`, of `t̄`, and of the facts of the
bag. -/
def consts (I : Instance) : Finset ℕ :=
  I.db.biUnion (fun f => f.args.toFinset) ∪ I.tuple.toFinset ∪
    I.bag.biUnion (fun p => p.1.args.toFinset)

/-- The universe of the encoding of an instance: one element per constant, and
`size I + 1` bit positions. -/
abbrev Univ (I : Instance) : Type := {c // c ∈ consts I} ⊕ Fin (size I + 1)

/-- The constant carried by an element (`0` for a bit position). -/
def val {I : Instance} : Univ I → ℕ
  | .inl c => c.1
  | .inr _ => 0

/-- The element carrying a constant (an arbitrary bit position for a number that is not a
constant of the instance). -/
def enc {I : Instance} (c : ℕ) : Univ I :=
  if h : c ∈ consts I then .inl ⟨c, h⟩ else .inr 0

/-- The relations of the encoding, on the list of the arguments:
* `db p (c̄)` iff `p(c̄) ∈ D`, `bag p (c̄)` iff `p(c̄)` is in the bag, and `ans (c̄)` iff
  `c̄ = t̄`, the arguments being constants;
* `bit p (c̄, x)` iff `x` is the position of index `j` and the bag has a pair `(p(c̄), k)` with
  bit `j` of `k` set;
* `pos (x)` iff `x` is a position, `le (x, y)` iff `x`, `y` are positions of indices `j ≤ j'`;
* `junk` holds of every element if the instance is not `Representable`, and of none
  otherwise. -/
def encList (q : Param) (I : Instance) : ∀ {n : ℕ}, Rel q n → List (Univ I) → Bool
  | _, .db p, l => l.all Sum.isLeft && decide ((⟨p, l.map val⟩ : Fact) ∈ I.db)
  | _, .bag p, l => l.all Sum.isLeft && decide (∃ pr ∈ I.bag, pr.1 = ⟨p, l.map val⟩)
  | _, .bit p, l =>
    match l.reverse with
    | .inr j :: rest => rest.all Sum.isLeft &&
        decide (∃ pr ∈ I.bag, pr.1 = ⟨p, rest.reverse.map val⟩ ∧ pr.2.testBit j)
    | _ => false
  | _, .ans, l => l.all Sum.isLeft && decide (l.map val = I.tuple)
  | _, .pos, l =>
    match l with
    | [.inr _] => true
    | _ => false
  | _, .le, l =>
    match l with
    | [.inr j, .inr j'] => decide (j ≤ j')
    | _ => false
  | _, .junk, _ => !decide (Representable q I)

theorem length_le_sum_numSize (l : List ℕ) : l.length ≤ (l.map numSize).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ numSize c := le_max_left _ _
    omega

theorem length_le_size (f : Fact) : f.args.length ≤ f.size := by
  have := length_le_sum_numSize f.args
  simp only [Fact.size]
  omega

theorem card_consts_le (I : Instance) : (consts I).card ≤ size I := by
  have h1 : (I.db.biUnion fun f => f.args.toFinset).card ≤ ∑ f ∈ I.db, f.size :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun f _ =>
      (List.toFinset_card_le _).trans (length_le_size f))
  have h2 : I.tuple.toFinset.card ≤ (I.tuple.map numSize).sum :=
    (List.toFinset_card_le _).trans (length_le_sum_numSize _)
  have h3 : (I.bag.biUnion fun p => p.1.args.toFinset).card ≤
      ∑ p ∈ I.bag, (p.1.size + numSize p.2) :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun p _ =>
      (List.toFinset_card_le _).trans ((length_le_size p.1).trans (Nat.le_add_right _ _)))
  have := Finset.card_union_le ((I.db.biUnion fun f => f.args.toFinset) ∪ I.tuple.toFinset)
    (I.bag.biUnion fun p => p.1.args.toFinset)
  have := Finset.card_union_le (I.db.biUnion fun f => f.args.toFinset) I.tuple.toFinset
  unfold consts size
  omega

theorem card_univ (I : Instance) : Nat.card (Univ I) = (consts I).card + (size I + 1) := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum]

/-- The relations of the encoding on a tuple of elements: the symbol is analysed first, so
that the tuple is turned into a list of the arity of that symbol, which is fixed by `q`; the
relation is then `encList` on that list. -/
def encFn (q : Param) (I : Instance) : ∀ {n : ℕ}, Rel q n → (Fin n → Univ I) → Bool
  | _, .db p, x => encList q I (.db p) (List.ofFn x)
  | _, .bag p, x => encList q I (.bag p) (List.ofFn x)
  | _, .bit p, x => encList q I (.bit p) (List.ofFn x)
  | _, .ans, x => encList q I .ans (List.ofFn x)
  | _, .pos, x => encList q I .pos [x 0]
  | _, .le, x => encList q I .le [x 0, x 1]
  | _, .junk, x => encList q I .junk [x 0]

theorem encFn_eq (q : Param) (I : Instance) {n : ℕ} (R : Rel q n) (x : Fin n → Univ I) :
    encFn q I R x = encList q I R (List.ofFn x) := by
  cases R <;> simp [encFn, List.ofFn_succ]

/-- **The encoding** of the instances of `WhyMultiplicity_NR[q]`: the constants of the
instance, and `size I + 1` bit positions carrying the multiplicities in binary. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encFn q I R x
  card_le := Encoding.linear_bound (c := 2) fun I => by
    rw [card_univ]; have := card_consts_le I; omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]; omega

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ### The encoded structures -/

section Encoded

variable {q : Param} {I : Instance}

theorem mem_consts_db {f : Fact} (hf : f ∈ I.db) {c : ℕ} (hc : c ∈ f.args) : c ∈ consts I := by
  simp only [consts, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inl (Or.inl ⟨f, hf, hc⟩)

theorem mem_consts_tuple {c : ℕ} (hc : c ∈ I.tuple) : c ∈ consts I := by
  simp only [consts, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inl (Or.inr hc)

theorem mem_consts_bag {p : Fact × ℕ} (hp : p ∈ I.bag) {c : ℕ} (hc : c ∈ p.1.args) :
    c ∈ consts I := by
  simp only [consts, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨p, hp, hc⟩

theorem val_enc {c : ℕ} (h : c ∈ consts I) : val (enc (I := I) c) = c := by
  simp [enc, h, val]

theorem enc_val {x : Univ I} (h : x.isLeft) : enc (val x) = x := by
  cases x with
  | inl c => simp [val, enc, c.2]
  | inr _ => simp at h

theorem map_val_enc {xs : List ℕ} (h : ∀ c ∈ xs, c ∈ consts I) :
    (xs.map (enc (I := I))).map val = xs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun c hc => val_enc (h c hc)

theorem map_enc_val {xs : List (Univ I)} (h : ∀ x ∈ xs, x.isLeft) :
    (xs.map val).map enc = xs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun x hx => enc_val (h x hx)

theorem all_isLeft_enc {xs : List ℕ} (h : ∀ c ∈ xs, c ∈ consts I) :
    (xs.map (enc (I := I))).all Sum.isLeft = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  intro c hc
  simp [enc, h c hc]

variable (q) in
/-- The encoded structure on the universe of an instance (the structure of `encoding q`). -/
instance encStr (I : Instance) : (L q).Structure (Univ I) where
  funMap f := isEmptyElim f
  RelMap R x := encFn q I R x = true

theorem relMap_univ {n : ℕ} (R : (L q).Relations n) (x : Fin n → Univ I) :
    RelMap R x ↔ encList q I R (List.ofFn x) = true := by
  show encFn q I R x = true ↔ _
  exact iff_of_eq (congrArg (· = true) (encFn_eq q I (R : Rel q n) x))

theorem relOn_enc {n : ℕ} (R : (L q).Relations n) (xs : List (Univ I)) :
    RelOn (A := Univ I) R xs ↔ xs.length = n ∧ encList q I R xs = true := by
  unfold RelOn
  simp only [relMap_univ]
  constructor
  · rintro ⟨h, hR⟩
    subst h
    exact ⟨rfl, by simpa using hR⟩
  · rintro ⟨h, hR⟩
    subst h
    exact ⟨rfl, by simpa using hR⟩

theorem isPos_enc (x : Univ I) : IsPos q x ↔ x.isRight := by
  rw [IsPos, relMap_univ]
  cases x <;> simp [rPos, encList]

theorem leRel_enc (j j' : Fin (size I + 1)) :
    LeRel q (A := Univ I) (.inr j) (.inr j') ↔ j ≤ j' := by
  rw [LeRel, relMap_univ]
  simp [rLe, encList]

theorem binEnum_enc :
    BinEnum (LeRel q (A := Univ I)) (IsPos q) (Sum.inr : Fin (size I + 1) → Univ I) where
  injective := Sum.inr_injective
  posn_iff x := by
    rw [isPos_enc]
    cases x with
    | inl c => simp
    | inr j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => rfl⟩
  le_iff j j' := leRel_enc j j'

theorem lt_two_pow_of_bag {p : Fact × ℕ} (hp : p ∈ I.bag) : p.2 < 2 ^ (size I + 1) := by
  refine lt_of_lt_of_le (Nat.lt_size_self p.2) (Nat.pow_le_pow_right (by norm_num) ?_)
  have h1 : Nat.size p.2 ≤ numSize p.2 := le_max_right _ _
  have h2 : p.1.size + numSize p.2 ≤ ∑ p ∈ I.bag, (p.1.size + numSize p.2) :=
    Finset.single_le_sum (f := fun p : Fact × ℕ => p.1.size + numSize p.2)
      (fun _ _ => Nat.zero_le _) hp
  unfold size
  omega

/-- The bag facts of the encoded structure are the encodings of the bag facts. -/
theorem inBag_enc_iff (hr : Representable q I) (b : GFact (Univ I)) :
    (sInst q (Univ I)).inBag b ↔ ∃ a, (cInst I).inBag a ∧ a.map enc = b := by
  obtain ⟨p, ys⟩ := b
  constructor
  · rintro ⟨hp, h⟩
    rw [relOn_enc] at h
    obtain ⟨-, h⟩ := h
    simp only [rBag, encList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, pr, hpr, he⟩ := h
    refine ⟨⟨p, ys.map val⟩, ⟨pr.2, ?_⟩, ?_⟩
    · have : ofGF ⟨p, ys.map val⟩ = pr.1 := he.symm
      rw [this]; exact hpr
    · simp only [GFact.map, map_enc_val hl]
  · rintro ⟨⟨p', xs⟩, ⟨k, hk⟩, he⟩
    simp only [GFact.map, GFact.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hp, hlen⟩ := hr.2.2.1 _ hk
    have hc : ∀ c ∈ xs, c ∈ consts I := fun c hc => mem_consts_bag hk hc
    refine ⟨hp, (relOn_enc _ _).mpr ⟨by simpa [ofGF] using hlen, ?_⟩⟩
    simp only [rBag, encList, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨all_isLeft_enc hc, _, hk, by rw [map_val_enc hc]; rfl⟩

/-- The multiplicities of the encoded structure are those of the bag. -/
theorem mult_enc (hr : Representable q I) {a : GFact ℕ} (ha : (cInst I).inBag a) :
    (sInst q (Univ I)).mult (a.map enc) = (cInst I).mult a := by
  obtain ⟨p, xs⟩ := a
  obtain ⟨k, hk⟩ := ha
  have hk' : ((⟨p, xs⟩ : Fact), k) ∈ I.bag := hk
  obtain ⟨hp, hlen⟩ := hr.2.2.1 _ hk'
  simp only at hp hlen
  have hc : ∀ c ∈ xs, c ∈ consts I := fun c hc => mem_consts_bag hk' hc
  rw [show (⟨p, xs⟩ : GFact ℕ) = toGF ⟨p, xs⟩ from rfl, mult_cInst hr.2.2.2 hk']
  simp only [sInst, GFact.map, toGF, hp, dite_true]
  refine binEnum_enc.binNum_eq_of_testBit k (lt_two_pow_of_bag hk') _ fun j => ?_
  rw [relOn_enc]
  simp only [rBit, encList, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse, Bool.and_eq_true,
    decide_eq_true_eq, List.all_reverse, all_isLeft_enc hc, map_val_enc hc, true_and,
    List.length_append, List.length_map, List.length_singleton, hlen]
  constructor
  · rintro ⟨pr, hpr, he, hb⟩
    rwa [hr.2.2.2 pr hpr _ hk' he] at hb
  · intro hb
    exact ⟨_, hk', rfl, hb⟩

/-- **The encoded structure is the instance.** For a representable instance, the generic
reading of the instance and the reading of its encoding have the same yes-answer. -/
theorem yes_enc_iff (hr : Representable q I) :
    (cInst I).Yes q ↔ (sInst q (Univ I)).Yes q := by
  constructor
  · refine Inst.Yes.map enc ?_ ?_ ?_ (inBag_enc_iff hr) (fun a ha => mult_enc hr ha)
    · rintro c d ⟨f, hf, hc⟩ ⟨g, hg, hd⟩ h
      rw [← val_enc (mem_consts_db hf hc), h, val_enc (mem_consts_db hg hd)]
    · rintro ⟨p, xs⟩ hf
      obtain ⟨hp, hlen⟩ := hr.1 _ hf
      have hc : ∀ c ∈ xs, c ∈ consts I := fun c hc => mem_consts_db hf hc
      show (sInst q (Univ I)).db ⟨p, xs.map enc⟩
      refine ⟨hp, (relOn_enc _ _).mpr ⟨by simpa [ofGF] using hlen, ?_⟩⟩
      simp only [rDb, encList, Bool.and_eq_true, decide_eq_true_eq, all_isLeft_enc hc,
        map_val_enc hc]
      exact ⟨trivial, hf⟩
    · rintro t rfl
      have hc : ∀ c ∈ I.tuple, c ∈ consts I := fun c hc => mem_consts_tuple hc
      refine (relOn_enc _ _).mpr ⟨by simpa using hr.2.1, ?_⟩
      simp only [rAns, encList, Bool.and_eq_true, decide_eq_true_eq, all_isLeft_enc hc,
        map_val_enc hc]
      exact ⟨trivial, trivial⟩
  · refine Inst.Yes.map val ?_ ?_ ?_ ?_ ?_
    · rintro x y ⟨⟨p, xs⟩, ⟨hp, hf⟩, hx⟩ ⟨⟨p', ys⟩, ⟨hp', hg⟩, hy⟩ h
      rw [relOn_enc] at hf hg
      simp only [rDb, encList, Bool.and_eq_true, List.all_eq_true] at hf hg
      rw [← enc_val (hf.2.1 x hx), h, enc_val (hg.2.1 y hy)]
    · rintro ⟨p, xs⟩ ⟨hp, hf⟩
      rw [relOn_enc] at hf
      simp only [rDb, encList, Bool.and_eq_true, decide_eq_true_eq] at hf
      exact hf.2.2
    · intro t ht
      have ht' : RelOn (rAns q) t := ht
      rw [relOn_enc] at ht'
      simp only [rAns, encList, Bool.and_eq_true, decide_eq_true_eq] at ht'
      exact ht'.2.2
    · rintro ⟨p, xs⟩
      constructor
      · rintro ⟨k, hk⟩
        have hab : (cInst I).inBag ⟨p, xs⟩ := ⟨k, hk⟩
        refine ⟨_, (inBag_enc_iff hr _).mpr ⟨_, hab, rfl⟩, ?_⟩
        have hc : ∀ c ∈ xs, c ∈ consts I := fun c hc => mem_consts_bag hk hc
        simp [GFact.map, map_val_enc hc]
      · rintro ⟨b, hb, he⟩
        obtain ⟨a, ha, rfl⟩ := (inBag_enc_iff hr b).mp hb
        obtain ⟨k, hk⟩ := ha
        have hc : ∀ c ∈ a.args, c ∈ consts I := fun c hc => mem_consts_bag hk hc
        have : (a.map (enc (I := I))).map val = a := by
          obtain ⟨p', ys⟩ := a; simp [GFact.map, map_val_enc hc]
        rw [this] at he; subst he; exact ⟨k, hk⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := (inBag_enc_iff hr b).mp hb
      obtain ⟨k, hk⟩ := ha
      have hc : ∀ c ∈ a.args, c ∈ consts I := fun c hc => mem_consts_bag hk hc
      rw [mult_enc hr ⟨k, hk⟩]
      congr 1
      obtain ⟨p, xs⟩ := a
      simp [GFact.map, map_val_enc hc]

end Encoded

/-! ## Well-formedness -/

section WF

variable (q : Param) (A : Type) [(L q).Structure A]

/-- The well-formed structures, those representing well-formed instances:
* no element carries the junk mark;
* `le` relates bit positions only, and is a linear order on them;
* exactly one tuple `t̄` is in `ans`; its elements are not positions, and each occurs in a fact
  of the database (`t̄ ∈ dom(D)^ar(R)`);
* the arguments of the facts of the database are not positions;
* every fact of the bag is a fact of the database (`D' ⊆ D`), with a positive multiplicity
  (some bit is set);
* the bits are set at positions only, and only for facts of the bag. -/
structure WF : Prop where
  noJunk : ∀ x : A, ¬ IsJunk q x
  le_pos : ∀ x y : A, LeRel q x y → IsPos q x ∧ IsPos q y
  le_refl : ∀ x : A, IsPos q x → LeRel q x x
  le_trans : ∀ x y z : A, LeRel q x y → LeRel q y z → LeRel q x z
  le_antisymm : ∀ x y : A, LeRel q x y → LeRel q y x → x = y
  le_total : ∀ x y : A, IsPos q x → IsPos q y → LeRel q x y ∨ LeRel q y x
  ans_exists : ∃ t : Fin (arity q q.answer) → A, RelMap (rAns q) t
  ans_unique : ∀ t t' : Fin (arity q q.answer) → A,
    RelMap (rAns q) t → RelMap (rAns q) t' → ∀ j, t j = t' j
  ans_dom : ∀ t : Fin (arity q q.answer) → A, RelMap (rAns q) t → ∀ j,
    ¬ IsPos q (t j) ∧ ∃ (p : Edb q) (m : Fin (arity q p)) (y : Fin (arity q p) → A),
      RelMap (rDb p) y ∧ y m = t j
  db_nonpos : ∀ (p : Edb q) (y : Fin (arity q p) → A), RelMap (rDb p) y → ∀ j, ¬ IsPos q (y j)
  bag_db : ∀ (p : Edb q) (y : Fin (arity q p) → A), RelMap (rBag p) y →
    RelMap (rDb p) y ∧ ∃ z : A, IsPos q z ∧ RelMap (rBit p) (Fin.snoc y z)
  bit_bag : ∀ (p : Edb q) (w : Fin (arity q p + 1) → A), RelMap (rBit p) w →
    RelMap (rBag p) (fun j => w (Fin.castSucc j)) ∧ IsPos q (w (Fin.last _))

end WF

section Sentence

variable (q : Param)

open BoundedFormula in
/-- The atom `R(v₀, …, vₙ₋₁)` on variables. -/
def atomF {α : Type} {n : ℕ} (R : (L q).Relations n) (v : Fin n → α) : (L q).Formula α :=
  Relations.formula R fun j => Term.var (v j)

/-- The atom `pos(x)`. -/
def posF {α : Type} (x : α) : (L q).Formula α := (rPos q).formula₁ (Term.var x)

/-- The atom `le(x, y)`. -/
def leF {α : Type} (x y : α) : (L q).Formula α := (rLe q).formula₂ (Term.var x) (Term.var y)

/-- The atom `junk(x)`. -/
def junkF {α : Type} (x : α) : (L q).Formula α := (rJunk q).formula₁ (Term.var x)

/-- The equality `x = y`. -/
def eqF {α : Type} (x y : α) : (L q).Formula α := Term.equal (Term.var x) (Term.var y)

/-- The variable of index `j` of the innermost block of quantifiers. -/
abbrev vr {α β : Type} (j : β) : α ⊕ β := Sum.inr j

/-- The variable of index `j` of the block of quantifiers just outside the innermost one. -/
abbrev vr₁ {α β γ : Type} (j : β) : (α ⊕ β) ⊕ γ := Sum.inl (Sum.inr j)

/-- The variable of index `j` of the second block of quantifiers outside the innermost one. -/
abbrev vr₂ {α β γ δ : Type} (j : β) : ((α ⊕ β) ⊕ γ) ⊕ δ := Sum.inl (Sum.inl (Sum.inr j))

/-- `∀ x, ¬ junk(x)`. -/
noncomputable def sNoJunk : (L q).Sentence :=
  Formula.iAlls (Fin 1) ((junkF q (vr 0)).not)

/-- `∀ x y, le(x, y) → pos(x) ∧ pos(y)`. -/
noncomputable def sLePos : (L q).Sentence :=
  Formula.iAlls (Fin 2) ((leF q (vr 0) (vr 1)).imp (posF q (vr 0) ⊓ posF q (vr 1)))

/-- `∀ x, pos(x) → le(x, x)`. -/
noncomputable def sLeRefl : (L q).Sentence :=
  Formula.iAlls (Fin 1) ((posF q (vr 0)).imp (leF q (vr 0) (vr 0)))

/-- `∀ x y z, le(x, y) → le(y, z) → le(x, z)`. -/
noncomputable def sLeTrans : (L q).Sentence :=
  Formula.iAlls (Fin 3)
    ((leF q (vr 0) (vr 1)).imp ((leF q (vr 1) (vr 2)).imp (leF q (vr 0) (vr 2))))

/-- `∀ x y, le(x, y) → le(y, x) → x = y`. -/
noncomputable def sLeAntisymm : (L q).Sentence :=
  Formula.iAlls (Fin 2)
    ((leF q (vr 0) (vr 1)).imp ((leF q (vr 1) (vr 0)).imp (eqF q (vr 0) (vr 1))))

/-- `∀ x y, pos(x) → pos(y) → le(x, y) ∨ le(y, x)`. -/
noncomputable def sLeTotal : (L q).Sentence :=
  Formula.iAlls (Fin 2)
    ((posF q (vr 0)).imp ((posF q (vr 1)).imp (leF q (vr 0) (vr 1) ⊔ leF q (vr 1) (vr 0))))

/-- `∃ t̄, ans(t̄)`. -/
noncomputable def sAnsExists : (L q).Sentence :=
  Formula.iExs (Fin (arity q q.answer)) (atomF q (rAns q) vr)

/-- `∀ t̄ t̄', ans(t̄) → ans(t̄') → ⋀ⱼ tⱼ = t'ⱼ`. -/
noncomputable def sAnsUnique : (L q).Sentence :=
  Formula.iAlls (Fin (arity q q.answer)) <| Formula.iAlls (Fin (arity q q.answer)) <|
    (atomF q (rAns q) vr₁).imp ((atomF q (rAns q) vr).imp
      (Formula.iInf fun j => eqF q (vr₁ j) (vr j)))

/-- `∀ t̄, ans(t̄) → ⋀ⱼ (¬ pos(tⱼ) ∧ ⋁ₚ ⋁ₘ ∃ ȳ, db p (ȳ) ∧ yₘ = tⱼ)`. -/
noncomputable def sAnsDom : (L q).Sentence :=
  Formula.iAlls (Fin (arity q q.answer)) <|
    (atomF q (rAns q) vr).imp <| Formula.iInf fun j =>
      (posF q (vr j)).not ⊓ Formula.iSup fun p : Edb q => Formula.iSup fun m : Fin (arity q p) =>
        Formula.iExs (Fin (arity q p)) (atomF q (rDb p) vr ⊓ eqF q (vr m) (vr₁ j))

/-- `⋀ₚ ∀ ȳ, db p (ȳ) → ⋀ⱼ ¬ pos(yⱼ)`. -/
noncomputable def sDbNonpos : (L q).Sentence :=
  Formula.iInf fun p : Edb q => Formula.iAlls (Fin (arity q p)) <|
    (atomF q (rDb p) vr).imp (Formula.iInf fun j => (posF q (vr j)).not)

/-- `⋀ₚ ∀ ȳ, bag p (ȳ) → db p (ȳ) ∧ ∃ z, pos(z) ∧ bit p (ȳ, z)`. -/
noncomputable def sBagDb : (L q).Sentence :=
  Formula.iInf fun p : Edb q => Formula.iAlls (Fin (arity q p)) <|
    (atomF q (rBag p) vr).imp (atomF q (rDb p) vr ⊓ Formula.iExs (Fin 1)
      (posF q (vr 0) ⊓ atomF q (rBit p) (Fin.snoc vr₁ (vr 0))))

/-- `⋀ₚ ∀ ȳ z, bit p (ȳ, z) → bag p (ȳ) ∧ pos(z)`. -/
noncomputable def sBitBag : (L q).Sentence :=
  Formula.iInf fun p : Edb q => Formula.iAlls (Fin (arity q p + 1)) <|
    (atomF q (rBit p) vr).imp
      (atomF q (rBag p) (fun j => vr (Fin.castSucc j)) ⊓ posF q (vr (Fin.last _)))

/-- **The well-formedness sentence**: the conjunction of the sentences above, expressing
`WF`. -/
noncomputable def wfSentence : (L q).Sentence :=
  sNoJunk q ⊓ sLePos q ⊓ sLeRefl q ⊓ sLeTrans q ⊓ sLeAntisymm q ⊓ sLeTotal q ⊓
    sAnsExists q ⊓ sAnsUnique q ⊓ sAnsDom q ⊓ sDbNonpos q ⊓ sBagDb q ⊓ sBitBag q

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem (L q) := DecisionProblem.ofSentence (wfSentence q)

end Sentence

section Realize

variable {q : Param} {A : Type} [(L q).Structure A]

@[simp] theorem realize_atomF {α : Type} {n : ℕ} (R : (L q).Relations n) (v : Fin n → α)
    (e : α → A) : (atomF q R v).Realize e ↔ RelMap R (fun j => e (v j)) := by
  simp [atomF]

@[simp] theorem realize_posF {α : Type} (x : α) (e : α → A) :
    (posF q x).Realize e ↔ IsPos q (e x) := by
  simp [posF, IsPos]

@[simp] theorem realize_leF {α : Type} (x y : α) (e : α → A) :
    (leF q x y).Realize e ↔ LeRel q (e x) (e y) := by
  simp [leF, LeRel]

@[simp] theorem realize_junkF {α : Type} (x : α) (e : α → A) :
    (junkF q x).Realize e ↔ IsJunk q (e x) := by
  simp [junkF, IsJunk]

@[simp] theorem realize_eqF {α : Type} (x y : α) (e : α → A) :
    (eqF q x y).Realize e ↔ e x = e y := by
  simp [eqF]

theorem snoc_elim {n : ℕ} (f : Empty → A) (y : Fin n → A) (z : Fin 1 → A) :
    (fun j : Fin (n + 1) => Sum.elim (fun a : Empty ⊕ Fin n => Sum.elim f y a) z
      (Fin.snoc (α := fun _ => (Empty ⊕ Fin n) ⊕ Fin 1) vr₁ (vr 0) j)) = Fin.snoc y (z 0) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]

theorem realize_wfSentence : A ⊨ wfSentence q ↔ WF q A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  simp only [sNoJunk, sLePos, sLeRefl, sLeTrans, sLeAntisymm, sLeTotal, sAnsExists, sAnsUnique,
    sAnsDom, sDbNonpos, sBagDb, sBitBag, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iInf, Formula.realize_iSup, realize_atomF, realize_posF, realize_leF,
    realize_junkF, realize_eqF, Sum.elim_inr, Sum.elim_inl, snoc_elim]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨fun x => h1 fun _ => x, fun x y => h2 ![x, y], fun x => h3 fun _ => x,
      fun x y z => h4 ![x, y, z], fun x y => h5 ![x, y], fun x y => h6 ![x, y], h7, h8, h9,
      h10, fun p y hy => by
        obtain ⟨h, z, hz, hb⟩ := h11 p y hy
        exact ⟨h, z 0, hz, hb⟩, h12⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun i => h1 _, fun i => h2 _ _⟩, fun i => h3 _⟩, fun i => h4 _ _ _⟩,
      fun i => h5 _ _⟩, fun i => h6 _ _⟩, h7⟩, h8⟩, h9⟩, h10⟩, fun p y hy => by
        obtain ⟨h, z, hz, hb⟩ := h11 p y hy
        exact ⟨h, fun _ => z, hz, hb⟩⟩, h12⟩

end Realize

/-! ### Well-formedness of the encoded structures -/

section EncodedWF

variable {q : Param} {I : Instance}

theorem relMap_db (p : Edb q) (y : Fin (arity q p) → Univ I) :
    RelMap (rDb p) y ↔ (∀ x ∈ List.ofFn y, x.isLeft) ∧
      (⟨p, (List.ofFn y).map val⟩ : Fact) ∈ I.db := by
  rw [relMap_univ]; simp [rDb, encList]

theorem relMap_bag (p : Edb q) (y : Fin (arity q p) → Univ I) :
    RelMap (rBag p) y ↔ (∀ x ∈ List.ofFn y, x.isLeft) ∧
      ∃ pr ∈ I.bag, pr.1 = ⟨p, (List.ofFn y).map val⟩ := by
  rw [relMap_univ]; simp [rBag, encList]

theorem relMap_ans (t : Fin (arity q q.answer) → Univ I) :
    RelMap (rAns q) t ↔ (∀ x ∈ List.ofFn t, x.isLeft) ∧ (List.ofFn t).map val = I.tuple := by
  rw [relMap_univ]; simp [rAns, encList]

theorem relMap_bit (p : Edb q) (y : Fin (arity q p) → Univ I) (z : Univ I) :
    RelMap (rBit p) (Fin.snoc y z) ↔ ∃ j, z = .inr j ∧ (∀ x ∈ List.ofFn y, x.isLeft) ∧
      ∃ pr ∈ I.bag, pr.1 = ⟨p, (List.ofFn y).map val⟩ ∧ pr.2.testBit j := by
  rw [relMap_univ, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, rBit]
  cases z with
  | inl c => simp [encList]
  | inr j => simp [encList]

theorem ofFn_enc {n : ℕ} (l : List ℕ) (h : l.length = n) :
    List.ofFn (fun j : Fin n => (enc (I := I) (l.get (Fin.cast h.symm j)))) = l.map enc := by
  subst h
  apply List.ext_get <;> simp

theorem isLeft_not_pos {x : Univ I} (h : x.isLeft) : ¬ IsPos q x := by
  rw [isPos_enc]; cases x <;> simp_all

theorem enc_isLeft {c : ℕ} (h : c ∈ consts I) : (enc (I := I) c).isLeft := by
  simp [enc, h]

theorem exists_testBit {k : ℕ} (hk : 0 < k) : ∃ j, k.testBit j = true ∧ 2 ^ j ≤ k := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  refine ⟨j, hj, ?_⟩
  by_contra hlt
  rw [Nat.testBit_eq_false_of_lt (by omega)] at hj
  exact Bool.false_ne_true hj

/-- The encoding of a well-formed instance is well-formed. -/
theorem wf_enc (h : WellFormed q I) : WF q (Univ I) := by
  have hr := representable_of_wellFormed h
  obtain ⟨_, _, hdom, hbagdb, _⟩ := h
  refine ⟨fun x => ?_, fun x y => ?_, fun x => ?_, fun x y z => ?_, fun x y => ?_, fun x y => ?_,
    ?_, fun t t' ht ht' => ?_, fun t ht j => ?_, fun p y hy j => ?_, fun p y hy => ?_,
    fun p w hw => ?_⟩
  · rw [IsJunk, relMap_univ]; simp [rJunk, encList, hr]
  · rw [LeRel, relMap_univ, isPos_enc, isPos_enc]
    cases x <;> cases y <;> simp [rLe, encList]
  · rw [isPos_enc]
    cases x with
    | inl c => simp
    | inr j => intro; exact (leRel_enc j j).mpr le_rfl
  · rw [LeRel, LeRel, LeRel, relMap_univ, relMap_univ, relMap_univ]
    cases x <;> cases y <;> cases z <;> simp [rLe, encList]
    exact le_trans
  · rw [LeRel, LeRel, relMap_univ, relMap_univ]
    cases x <;> cases y <;> simp [rLe, encList]
    exact fun h1 h2 => le_antisymm h1 h2
  · rw [isPos_enc, isPos_enc, LeRel, LeRel, relMap_univ, relMap_univ]
    cases x <;> cases y <;> simp [rLe, encList]
    exact le_total _ _
  · refine ⟨fun j => enc (I.tuple.get (Fin.cast hr.2.1.symm j)), ?_⟩
    rw [relMap_ans, ofFn_enc _ hr.2.1]
    exact ⟨fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact enc_isLeft (mem_consts_tuple hc), map_val_enc fun c hc => mem_consts_tuple hc⟩
  · rw [relMap_ans] at ht ht'
    have : List.ofFn t = List.ofFn t' := by
      rw [← map_enc_val ht.1, ← map_enc_val ht'.1, ht.2, ht'.2]
    rw [List.ofFn_inj] at this
    rw [this]; exact fun _ => rfl
  · rw [relMap_ans] at ht
    have hl : (t j).isLeft := ht.1 _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    refine ⟨isLeft_not_pos hl, ?_⟩
    have hc : val (t j) ∈ I.tuple := by
      rw [← ht.2]; exact List.mem_map_of_mem (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨f, hf, hcf⟩ := hdom _ hc
    obtain ⟨hp, hlen⟩ := hr.1 f hf
    obtain ⟨m, hm⟩ := List.mem_iff_get.mp hcf
    refine ⟨⟨f.pred, hp⟩, Fin.cast hlen m, fun m => enc (f.args.get (Fin.cast hlen.symm m)), ?_, ?_⟩
    · rw [relMap_db, ofFn_enc _ hlen]
      have hcs : ∀ c ∈ f.args, c ∈ consts I := fun c hc => mem_consts_db hf hc
      refine ⟨fun x hx => ?_, by rw [map_val_enc hcs]; exact hf⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact enc_isLeft (hcs c hc)
    · simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hm, enc_val hl]
  · rw [relMap_db] at hy
    exact isLeft_not_pos (hy.1 _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  · rw [relMap_bag] at hy
    obtain ⟨hl, pr, hpr, he⟩ := hy
    obtain ⟨hdb, hpos⟩ := hbagdb pr hpr
    refine ⟨(relMap_db p y).mpr ⟨hl, he ▸ hdb⟩, ?_⟩
    obtain ⟨j, hj, hjk⟩ := exists_testBit hpos
    have hjlt : j < size I + 1 := by
      have := lt_two_pow_of_bag hpr
      have : 2 ^ j < 2 ^ (size I + 1) := lt_of_le_of_lt hjk this
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    refine ⟨.inr ⟨j, hjlt⟩, (isPos_enc _).mpr rfl, (relMap_bit p y _).mpr ⟨_, rfl, hl, pr, hpr, he, hj⟩⟩
  · rw [← Fin.snoc_init_self w, relMap_bit] at hw
    obtain ⟨j, hj, hl, pr, hpr, he, -⟩ := hw
    refine ⟨(relMap_bag p _).mpr ⟨hl, pr, hpr, he⟩, ?_⟩
    rw [hj, isPos_enc]; rfl

/-- A well-formed encoded structure is the encoding of a representable instance (the encoding
of an instance that is not representable carries the junk mark). -/
theorem representable_of_wf (h : WF q (Univ I)) : Representable q I := by
  have := h.noJunk (.inr 0)
  rw [IsJunk, relMap_univ] at this
  simpa [rJunk, encList] using this

end EncodedWF

/-- **Faithfulness**: an instance is a yes-instance of `WhyMultiplicity_NR[q]` iff its
encoding is well-formed and a yes-instance of `problem q`. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  change IsYes q I ↔ (Univ I) ⊨ wfSentence q ∧ (sInst q (Univ I)).Yes q
  rw [realize_wfSentence]
  constructor
  · rintro ⟨hwf, hy⟩
    have hr := representable_of_wellFormed hwf
    exact ⟨wf_enc hwf, (yes_enc_iff hr).mp ((inWhyMultNR_iff hr.2.2.2).mp hy)⟩
  · rintro ⟨hwf, hy⟩
    have hr := representable_of_wf hwf
    have hy' := (inWhyMultNR_iff hr.2.2.2).mpr ((yes_enc_iff hr).mpr hy)
    exact ⟨wellFormed_of hr hy', hy'⟩

/-! ## The decoding -/

section Lists

variable {q : Param} {A : Type} [(L q).Structure A]

theorem relOn_ofFn {n : ℕ} (R : (L q).Relations n) (y : Fin n → A) :
    RelOn R (List.ofFn y) ↔ RelMap R y := by
  unfold RelOn
  simp

theorem relOn_iff {n : ℕ} (R : (L q).Relations n) (ys : List A) :
    RelOn R ys ↔ ∃ y : Fin n → A, ys = List.ofFn y ∧ RelMap R y := by
  constructor
  · rintro ⟨h, hR⟩
    refine ⟨_, ?_, hR⟩
    subst h
    simp
  · rintro ⟨y, rfl, hy⟩
    exact (relOn_ofFn R y).mpr hy

theorem ofFn_snoc {α : Type} {n : ℕ} (y : Fin n → α) (x : α) :
    List.ofFn (Fin.snoc y x : Fin (n + 1) → α) = List.ofFn y ++ [x] := by
  rw [List.ofFn_succ']
  simp

end Lists

theorem binNum_eq_finsetSum {A : Type} [Fintype A] (Le : A → A → Prop) (Pos b : A → Prop)
    [DecidableRel Le] [DecidablePred Pos] [DecidablePred b] [DecidableEq A] :
    binNum Le Pos b = ∑ p ∈ Finset.univ.filter (fun p => Pos p ∧ b p),
      2 ^ (Finset.univ.filter fun r => Pos r ∧ Le r p ∧ r ≠ p).card := by
  rw [binNum, show {p | Pos p ∧ b p} = ↑(Finset.univ.filter fun p => Pos p ∧ b p) by
    ext p; simp, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bitRank, show {r | Pos r ∧ Le r p ∧ r ≠ p} = ↑(Finset.univ.filter fun r => Pos r ∧ Le r p ∧ r ≠ p)
    by ext r; simp, Set.ncard_coe_finset]

section Decoder

variable {q : Param} (S : FinPresentation (L q))

/-- The bit positions of a presentation. -/
def posB (x : Fin S.card) : Bool := S.relBool (rPos q) ![x]

/-- The order of the bit positions of a presentation. -/
def leB (x y : Fin S.card) : Bool := S.relBool (rLe q) ![x, y]

/-- The rank of a bit position: the number of positions strictly below it. -/
def rankB (x : Fin S.card) : ℕ :=
  (Finset.univ.filter fun z => posB S z = true ∧ leB S z x = true ∧ z ≠ x).card

/-- The multiplicity of the fact `p(ȳ)`, read in binary off the presentation. -/
def numB (p : Edb q) (y : Fin (arity q p) → Fin S.card) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => posB S x = true ∧ S.relBool (rBit p) (Fin.snoc y x) = true),
    2 ^ rankB S x

/-- The fact `p(ȳ)`, the elements being read as the constants `0, 1, …`. -/
def factOf (p : Edb q) (y : Fin (arity q p) → Fin S.card) : Fact :=
  ⟨p.1, List.ofFn fun j => (y j : ℕ)⟩

/-- The database of a presentation: the facts `p(ȳ)` with `db p (ȳ)`. -/
def decDb : Finset Fact :=
  Finset.univ.biUnion fun p : Edb q =>
    (Finset.univ.filter fun y => S.relBool (rDb p) y = true).image (factOf S p)

/-- The bag of a presentation: the pairs `(p(ȳ), μ)` with `bag p (ȳ)` and `μ` read in binary
off the positions `x` with `bit p (ȳ, x)`. -/
def decBag : Finset (Fact × ℕ) :=
  Finset.univ.biUnion fun p : Edb q =>
    (Finset.univ.filter fun y => S.relBool (rBag p) y = true).image fun y =>
      (factOf S p y, numB S p y)

theorem existsUnique_of_card {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : (Finset.univ.filter P).card = 1) : ∃! a, P a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  refine ⟨a, ?_, fun b hb => ?_⟩
  · have : a ∈ Finset.univ.filter P := by rw [ha]; exact Finset.mem_singleton_self a
    exact (Finset.mem_filter.mp this).2
  · have : b ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    rw [ha] at this
    exact Finset.mem_singleton.mp this

/-- **The decoder.** On a nonempty presentation with exactly one tuple in `ans`, the
instance with the database `decDb`, this tuple as `t̄`, and the bag `decBag`; `none`
otherwise. -/
def decode (S : FinPresentation (L q)) : Option Instance :=
  if h : (Finset.univ.filter fun t => S.relBool (rAns q) t = true).card = 1 ∧ 0 < S.card then
    some ⟨decDb S,
      List.ofFn fun j => (Fintype.choose (fun t => S.relBool (rAns q) t = true)
        (existsUnique_of_card _ h.1) j : ℕ),
      decBag S⟩
  else none

end Decoder

section DecoderSound

variable {q : Param} (S : FinPresentation (L q))

theorem mem_decDb {f : Fact} :
    f ∈ decDb S ↔ ∃ (p : Edb q) (y : Fin (arity q p) → Fin S.card),
      RelMap (rDb p) y ∧ factOf S p y = f := by
  simp only [decDb, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter]
  rfl

theorem mem_decBag {pr : Fact × ℕ} :
    pr ∈ decBag S ↔ ∃ (p : Edb q) (y : Fin (arity q p) → Fin S.card),
      RelMap (rBag p) y ∧ (factOf S p y, numB S p y) = pr := by
  simp only [decBag, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter]
  rfl

theorem factOf_inj {p p' : Edb q} {y : Fin (arity q p) → Fin S.card}
    {y' : Fin (arity q p') → Fin S.card} (h : factOf S p y = factOf S p' y') :
    ∃ hp : p = p', hp ▸ y = y' := by
  have hp : p = p' := Subtype.ext (congrArg Fact.pred h)
  subst hp
  refine ⟨rfl, ?_⟩
  have := congrArg Fact.args h
  simp only [factOf, List.ofFn_inj] at this
  funext j
  exact Fin.ext (congrFun this j)

theorem numB_eq (p : Edb q) (y : Fin (arity q p) → Fin S.card) :
    (sInst q (Fin S.card)).mult ⟨p, List.ofFn y⟩ = numB S p y := by
  classical
  simp only [sInst, p.2, dite_true]
  rw [binNum_congr (b' := fun x => RelMap (rBit p) (Fin.snoc y x)) fun x => by
    rw [← ofFn_snoc, relOn_ofFn], binNum_eq_finsetSum]
  unfold numB rankB
  refine Finset.sum_congr (Finset.filter_congr fun x _ => Iff.rfl) fun x _ => ?_
  congr 2
  exact Finset.filter_congr fun z _ => Iff.rfl

/-- The constant `n`, as an element of the presentation. -/
def toElem (hpos : 0 < S.card) (n : ℕ) : Fin S.card := if h : n < S.card then ⟨n, h⟩ else ⟨0, hpos⟩

@[simp] theorem toElem_val (hpos : 0 < S.card) (x : Fin S.card) : toElem S hpos x = x := by
  simp [toElem, x.2]

theorem map_toElem (hpos : 0 < S.card) {k : ℕ} (y : Fin k → Fin S.card) :
    (List.ofFn fun j => (y j : ℕ)).map (toElem S hpos) = List.ofFn y := by
  simp [toElem, List.map_ofFn, Function.comp_def]

theorem map_val_ofFn {k : ℕ} (y : Fin k → Fin S.card) :
    (List.ofFn y).map Fin.val = List.ofFn fun j => (y j : ℕ) := by
  simp [List.map_ofFn, Function.comp_def]

theorem decode_sound (I : Instance) (hI : I ∈ decode S) :
    IsYes q I ↔ problem q (Fin S.card) := by
  unfold decode at hI
  split at hI
  case isFalse => exact absurd hI (by simp)
  case isTrue h =>
  have hpos := h.2
  set t0 := Fintype.choose (fun t => S.relBool (rAns q) t = true) (existsUnique_of_card _ h.1)
    with ht0def
  have ht0 : RelMap (rAns q) t0 := Fintype.choose_spec _ _
  have huniq : ∀ t, RelMap (rAns q) t → t = t0 := fun t ht =>
    (existsUnique_of_card _ h.1).unique ht ht0
  simp only [Option.mem_def, Option.some.injEq] at hI
  subst hI
  set I : Instance := ⟨decDb S, List.ofFn fun j => (t0 j : ℕ), decBag S⟩ with hIdef
  have hr : Representable q I := by
    refine ⟨fun f hf => ?_, by simp [I], fun pr hpr => ?_, fun pr hpr pr' hpr' he => ?_⟩
    · obtain ⟨p, y, -, rfl⟩ := (mem_decDb S).mp hf
      exact ⟨p.2, by simp [factOf]⟩
    · obtain ⟨p, y, -, rfl⟩ := (mem_decBag S).mp hpr
      exact ⟨p.2, by simp [factOf]⟩
    · obtain ⟨p, y, -, rfl⟩ := (mem_decBag S).mp hpr
      obtain ⟨p', y', -, rfl⟩ := (mem_decBag S).mp hpr'
      obtain ⟨rfl, rfl⟩ := factOf_inj S he
      rfl
  have hfun := hr.2.2.2
  change IsYes q I ↔ (sInst q (Fin S.card)).Yes q
  rw [show IsYes q I ↔ InWhyMultNR q I from ⟨And.right, fun h => ⟨wellFormed_of hr h, h⟩⟩,
    inWhyMultNR_iff hfun]
  have hmultI : ∀ (p : Edb q) (y : Fin (arity q p) → Fin S.card), RelMap (rBag p) y →
      (cInst I).mult (toGF (factOf S p y)) = numB S p y := fun p y hy =>
    mult_cInst hfun ((mem_decBag S).mpr ⟨p, y, hy, rfl⟩)
  constructor
  · refine Inst.Yes.map (toElem S hpos) ?_ ?_ ?_ ?_ ?_
    · rintro c d ⟨f, hf, hc⟩ ⟨g, hg, hd⟩ he
      obtain ⟨p, y, -, hfe⟩ := (mem_decDb S).mp hf
      obtain ⟨p', y', -, hge⟩ := (mem_decDb S).mp hg
      have hc' : c < S.card := by
        rw [show f.args = (ofGF f).args from rfl, ← hfe] at hc
        simp only [factOf, List.mem_ofFn] at hc
        obtain ⟨j, rfl⟩ := hc; exact (y j).2
      have hd' : d < S.card := by
        rw [show g.args = (ofGF g).args from rfl, ← hge] at hd
        simp only [factOf, List.mem_ofFn] at hd
        obtain ⟨j, rfl⟩ := hd; exact (y' j).2
      simpa [toElem, hc', hd'] using he
    · rintro ⟨pn, xs⟩ hf
      obtain ⟨p, y, hy, hfe⟩ := (mem_decDb S).mp hf
      simp only [factOf, ofGF, Fact.mk.injEq] at hfe
      obtain ⟨rfl, rfl⟩ := hfe
      refine ⟨p.2, ?_⟩
      simp only [GFact.map, map_toElem]
      exact (relOn_ofFn _ y).mpr hy
    · rintro t rfl
      show RelOn (rAns q) ((List.ofFn fun j => (t0 j : ℕ)).map (toElem S hpos))
      rw [map_toElem]
      exact (relOn_ofFn _ t0).mpr ht0
    · rintro ⟨pn, ys⟩
      constructor
      · rintro ⟨hp, hR⟩
        dsimp only at hp hR
        obtain ⟨y, rfl, hy⟩ := (relOn_iff _ ys).mp hR
        refine ⟨toGF (factOf S ⟨pn, hp⟩ y),
          ⟨numB S ⟨pn, hp⟩ y, (mem_decBag S).mpr ⟨⟨pn, hp⟩, y, hy, rfl⟩⟩, ?_⟩
        simp [toGF, factOf, GFact.map, Function.comp_def]
      · rintro ⟨a, ⟨k, hk⟩, hae⟩
        rw [← hae]
        obtain ⟨p, y, hy, he⟩ := (mem_decBag S).mp hk
        simp only [Prod.mk.injEq] at he
        obtain ⟨he, -⟩ := he
        rw [← toGF_ofGF a, ← he]
        exact ⟨p.2, by simpa [toGF, factOf, GFact.map, Function.comp_def] using
          (relOn_ofFn _ y).mpr hy⟩
    · rintro a ⟨k, hk⟩
      obtain ⟨p, y, hy, he⟩ := (mem_decBag S).mp hk
      simp only [Prod.mk.injEq] at he
      obtain ⟨he, -⟩ := he
      rw [← toGF_ofGF a, ← he, hmultI p y hy, ← numB_eq]
      simp [toGF, factOf, GFact.map, Function.comp_def]
  · refine Inst.Yes.map Fin.val (fun c d _ _ h => Fin.ext h) ?_ ?_ ?_ ?_
    · rintro ⟨pn, ys⟩ ⟨hp, hR⟩
      dsimp only at hp hR
      obtain ⟨y, rfl, hy⟩ := (relOn_iff _ ys).mp hR
      exact (mem_decDb S).mpr ⟨⟨pn, hp⟩, y, hy,
        by simp [factOf, ofGF, GFact.map, Function.comp_def]⟩
    · intro t ht
      obtain ⟨y, rfl, hy⟩ := (relOn_iff _ t).mp ht
      rw [huniq y hy, map_val_ofFn]
      rfl
    · rintro ⟨pn, xs⟩
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨p, y, hy, he⟩ := (mem_decBag S).mp hk
        simp only [Prod.mk.injEq, factOf, ofGF, Fact.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, -⟩ := he
        exact ⟨⟨p, List.ofFn y⟩, ⟨p.2, (relOn_ofFn _ y).mpr hy⟩,
          by simp [GFact.map, Function.comp_def]⟩
      · rintro ⟨⟨pn', ys⟩, ⟨hp, hR⟩, he⟩
        dsimp only at hp hR
        obtain ⟨y, rfl, hy⟩ := (relOn_iff _ ys).mp hR
        simp only [GFact.map, GFact.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨numB S ⟨pn', hp⟩ y, (mem_decBag S).mpr ⟨⟨pn', hp⟩, y, hy,
          by simp [factOf, ofGF, Function.comp_def]⟩⟩
    · rintro ⟨pn, ys⟩ ⟨hp, hR⟩
      dsimp only at hp hR
      obtain ⟨y, rfl, hy⟩ := (relOn_iff _ ys).mp hR
      have := hmultI ⟨pn, hp⟩ y hy
      rw [show (sInst q (Fin S.card)).mult ⟨pn, List.ofFn y⟩ = numB S ⟨pn, hp⟩ y from
        numB_eq S ⟨pn, hp⟩ y, ← this]
      simp [toGF, factOf, GFact.map, Function.comp_def]

theorem decode_total (hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode S).isSome := by
  have hwf : WF q (Fin S.card) := realize_wfSentence.mp hW
  have hcard : (Finset.univ.filter fun t => S.relBool (rAns q) t = true).card = 1 := by
    obtain ⟨t, ht⟩ := hwf.ans_exists
    rw [Finset.card_eq_one]
    refine ⟨t, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩,
      fun t' ht' => funext fun j => (hwf.ans_unique t' t (Finset.mem_filter.mp ht').2 ht j)⟩⟩
  unfold decode
  simp [hcard, hpos]

end DecoderSound

/-- **The decoding** of well-formed presentations into instances of `WhyMultiplicity_NR[q]`. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- **Theorem 3.6 (2).** `WhyMultiplicity_NR[Dat]` is PSPACE-complete in data complexity:
in PSPACE for every Datalog query, and PSPACE-hard for some Datalog query, on well-formed
instances. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.PSPACE) ∧
  (∃ q, DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q))
