import Spec

/-! Generic lemmas on proof trees over an arbitrary constant type. -/

open Problem Spec

set_option linter.unusedSectionVars false

namespace Spec

variable {α : Type}

def GTree.children : GTree α → List (GTree α)
  | .node _ cs => cs

@[simp] theorem GTree.children_node (a : GFact α) (cs : List (GTree α)) :
    (GTree.node a cs).children = cs := rfl

@[simp] theorem GTree.label_node (a : GFact α) (cs : List (GTree α)) :
    (GTree.node a cs).label = a := rfl

/-- `SubAt T S v`: `v` is a subtree of `T`, and `S` lists the labels of its proper
ancestors (innermost first). -/
inductive SubAt (T : GTree α) : List (GFact α) → GTree α → Prop
  | root : SubAt T [] T
  | down {S : List (GFact α)} {a : GFact α} {cs : List (GTree α)} {c : GTree α} :
      SubAt T S (.node a cs) → c ∈ cs → SubAt T (a :: S) c

theorem GNonRec.child {a : GFact α} {cs : List (GTree α)} (h : GNonRec (.node a cs))
    {c : GTree α} (hc : c ∈ cs) : GNonRec c := by
  cases h with
  | node _ _ _ hnc => exact hnc c hc

theorem GNonRec.not_occ {a : GFact α} {cs : List (GTree α)} (h : GNonRec (.node a cs))
    {c : GTree α} (hc : c ∈ cs) : ¬ GOccurs a c := by
  cases h with
  | node _ _ hno _ => exact hno c hc

theorem SubAt.nonrec {T v : GTree α} {S : List (GFact α)} (hn : GNonRec T)
    (h : SubAt T S v) : GNonRec v := by
  induction h with
  | root => exact hn
  | down _ hc ih => exact ih.child hc

theorem SubAt.ctx {T v : GTree α} {S : List (GFact α)} (hn : GNonRec T)
    (h : SubAt T S v) : ∀ b ∈ S, ¬ GOccurs b v := by
  induction h with
  | root => simp
  | @down S a cs c hsub hc ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hsub.nonrec hn).not_occ hc
    · exact fun ho => ih b hb (.child b a cs c hc ho)

theorem SubAt.pt {q : Param} {X : Inst α} {T v : GTree α} {S : List (GFact α)}
    (hT : X.IsPT q T) (h : SubAt T S v) : X.IsPT q v := by
  induction h with
  | root => exact hT
  | down _ hc ih =>
    cases ih with
    | leaf => simp at hc
    | step _ _ _ _ _ _ _ _ _ hch => exact hch _ hc

theorem GOccurs.self (a : GFact α) (cs : List (GTree α)) : GOccurs a (.node a cs) := .root a cs

theorem GOccurs.label_self (v : GTree α) : GOccurs v.label v := by
  cases v; exact .root _ _

theorem GOccurs.child_label {a : GFact α} {cs : List (GTree α)} {c : GTree α} (hc : c ∈ cs) :
    GOccurs c.label (.node a cs) := .child _ a cs c hc (GOccurs.label_self c)

end Spec

namespace Spec

variable {α : Type}

theorem GTree.ind {P : GTree α → Prop} (h : ∀ a cs, (∀ c ∈ cs, P c) → P (.node a cs)) :
    ∀ T, P T := fun T =>
  @GTree.rec α (fun T => P T) (fun cs => ∀ c ∈ cs, P c) (fun a cs ih => h a cs ih)
    (by simp) (fun c cs hc hcs => by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact hcs d hd) T

theorem GTree.leaves_flat (a : GFact α) (cs : List (GTree α)) (h : cs ≠ []) :
    (GTree.node a cs).leaves = cs.flatMap GTree.leaves := GTree.leaves_node_ne a cs h

end Spec
