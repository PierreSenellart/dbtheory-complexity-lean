import Spec

/-!
# Proof trees of linear programs as chains of rule applications

A proof tree of a linear Datalog program is a *spine* of intensional nodes, each with
extensional leaves hanging off.  A chain is the list of the rule applications along the
spine, each given by a rule index and an assignment of the (finitely many) variables of the
program.  This file proves that non-recursive proof trees and chains with pairwise distinct
heads correspond, with the same leaf multiplicities.
-/

namespace WM

open Spec Problem

variable (q : Param)

/-- The rule with index `i`. -/
def rule (i : Fin q.program.length) : Rule := q.program.get i

theorem rule_mem (i : Fin q.program.length) : rule q i ∈ q.program := List.get_mem _ _

/-- The largest variable of the program. -/
def maxVar : ℕ :=
  (q.program.flatMap fun σ => (σ.head :: σ.body).flatMap Atom.args).foldr max 0

/-- Number of variable slots. -/
abbrev NV : ℕ := maxVar q + 1

/-- The slot of a variable. -/
def clampV (v : ℕ) : Fin (NV q) := if h : v < NV q then ⟨v, h⟩ else 0

/-- An assignment of the slots, extended to all variables. -/
def ext {A : Type} (a : Fin (NV q) → A) : ℕ → A := fun v => a (clampV q v)

/-- Restriction of an assignment to the slots. -/
def restr {A : Type} (h : ℕ → A) : Fin (NV q) → A := fun k => h k.val

theorem var_lt {σ : Rule} (hσ : σ ∈ q.program) {t : Atom} (ht : t ∈ σ.head :: σ.body)
    {v : ℕ} (hv : v ∈ t.args) : v < NV q := by
  have : v ≤ maxVar q := by
    apply le_foldr_max
    simp only [List.mem_flatMap]
    exact ⟨σ, hσ, t, ht, hv⟩
  show v < maxVar q + 1; omega

theorem ext_restr {A : Type} (h : ℕ → A) {v : ℕ} (hv : v < NV q) : ext q (restr q h) v = h v := by
  simp [ext, restr, clampV, hv]

theorem ginst_ext_restr {A : Type} (h : ℕ → A) {σ : Rule} (hσ : σ ∈ q.program) {t : Atom}
    (ht : t ∈ σ.head :: σ.body) : ginst (ext q (restr q h)) t = ginst h t := by
  simp only [ginst, GFact.mk.injEq, true_and]
  exact List.map_congr_left fun v hv => ext_restr q h (var_lt q hσ ht hv)

/-- Whether an atom is intensional. -/
def isIdb (a : Atom) : Bool := isIntensionalB q.program a.pred

variable {A : Type}

/-- A node of a chain: a rule index and an assignment of the slots. -/
abbrev Node (A : Type) := Fin q.program.length × (Fin (NV q) → A)

/-- The head of a rule application. -/
def hd (n : Node q A) : GFact A := ginst (ext q n.2) (rule q n.1).head

/-- The extensional body atoms of a rule application, instantiated (the leaves). -/
def edbL (n : Node q A) : List (GFact A) :=
  ((rule q n.1).body.filter (fun a => !isIdb q a)).map (ginst (ext q n.2))

/-- The intensional body atoms of a rule application, instantiated (at most one). -/
def idbL (n : Node q A) : List (GFact A) :=
  ((rule q n.1).body.filter (isIdb q)).map (ginst (ext q n.2))

/-- Consecutive rule applications are linked by the intensional body atom; the last one
has none. -/
def Linked : List (Node q A) → Prop
  | [] => True
  | [n] => idbL q n = []
  | n :: m :: rest => idbL q n = [hd q m] ∧ Linked (m :: rest)

/-- The proof tree of a chain. -/
def build : List (Node q A) → GTree A
  | [] => .node ⟨0, []⟩ []
  | n :: rest => .node (hd q n) ((rule q n.1).body.map fun t =>
      if isIdb q t then build rest else .node (ginst (ext q n.2) t) [])

theorem idbL_length_le (n : Node q A) : (idbL q n).length ≤ 1 := by
  rw [idbL, List.length_map]
  exact q.linear _ (rule_mem q n.1)

theorem isIdb_hd (n : Node q A) : isIntensionalB q.program (hd q n).pred = true :=
  isIntensionalB_of_mem (rule_mem q n.1)

theorem pred_ginst {C : Type} (h : ℕ → C) (a : Atom) : (ginst h a).pred = a.pred := rfl

/-- Counting in a list built by a conditional `flatMap`. -/
theorem count_flatMap_ite {α β : Type} [DecidableEq β] (l : List α) (p : α → Bool)
    (X : List β) (g : α → β) (b : β) :
    (l.flatMap fun x => if p x then X else [g x]).count b =
      (l.filter p).length * X.count b + ((l.filter fun x => !p x).map g).count b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : p x
    · simp [hx, List.filter_cons, ih, List.count_append]; ring
    · simp [hx, List.filter_cons, ih, List.count_append, List.count_cons]; ring


theorem body_ne_nil (i : Fin q.program.length) : (rule q i).body ≠ [] :=
  (q.rules_wellFormed _ (rule_mem q i)).1

variable {q}

theorem idb_mem_eq {n m : Node q A} (h : idbL q n = [hd q m]) {t : Atom}
    (ht : t ∈ (rule q n.1).body) (hi : isIdb q t = true) : ginst (ext q n.2) t = hd q m := by
  have : ginst (ext q n.2) t ∈ idbL q n := List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, hi⟩)
  rw [h] at this
  simpa using this

theorem no_idb {n : Node q A} (h : idbL q n = []) {t : Atom} (ht : t ∈ (rule q n.1).body) :
    isIdb q t = false := by
  by_contra hi
  have : ginst (ext q n.2) t ∈ idbL q n :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, by simpa using hi⟩)
  rw [h] at this
  simp at this

theorem mem_edbL {n : Node q A} {t : Atom} (ht : t ∈ (rule q n.1).body)
    (hi : isIdb q t = false) : ginst (ext q n.2) t ∈ edbL q n :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, by simp [hi]⟩)

theorem inBase_body {DB : GFact A → Prop} {σ : Rule} (hσ : σ ∈ q.program) {t : Atom}
    (ht : t ∈ σ.body) (h : ℕ → A) (hdb : ∀ x ∈ (ginst h t).args, ∃ f, DB f ∧ x ∈ f.args) :
    GInBase q DB (ginst h t) :=
  ⟨⟨σ, hσ, t, List.mem_cons_of_mem _ ht, rfl⟩,
    by simpa [ginst] using q.arity_consistent σ hσ t (List.mem_cons_of_mem _ ht), hdb⟩

theorem inBase_hd {DB : GFact A → Prop} (n : Node q A)
    (hch : ∀ t ∈ (rule q n.1).body, ∀ x ∈ (ginst (ext q n.2) t).args, ∃ f, DB f ∧ x ∈ f.args) :
    GInBase q DB (hd q n) := by
  have hσ := rule_mem q n.1
  refine ⟨⟨_, hσ, _, List.mem_cons_self .., rfl⟩,
    by simpa [hd, ginst] using q.arity_consistent _ hσ _ (List.mem_cons_self ..), ?_⟩
  intro x hx
  simp only [hd, ginst, List.mem_map] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨t, ht, hvt⟩ := (q.rules_wellFormed _ hσ).2 v hv
  exact hch t ht _ (List.mem_map_of_mem hvt)

theorem labelOccurs_leaf {C : Type} {a b : GFact C} (h : GLabelOccurs b (.node a [])) : b = a := by
  cases h with
  | root => rfl
  | child _ _ c hc => simp at hc

theorem labelOccurs_build : ∀ (n : Node q A) (rest : List (Node q A)), Linked q (n :: rest) →
    ∀ b, GLabelOccurs b (build q (n :: rest)) →
      b ∈ (n :: rest).map (hd q) ∨ isIntensionalB q.program b.pred = false := by
  intro n rest
  induction rest generalizing n with
  | nil =>
    intro hL b hb
    cases hb with
    | root => simp
    | child _ _ c hc hocc =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      have hi := no_idb hL ht
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at hocc
      rw [labelOccurs_leaf hocc]
      right; simpa [isIdb, pred_ginst] using hi
  | cons m rest ih =>
    intro hL b hb
    cases hb with
    | root => simp
    | child _ _ c hc hocc =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      by_cases hi : isIdb q t = true
      · simp only [hi, ↓reduceIte] at hocc
        rcases ih m hL.2 b hocc with h | h
        · left; exact List.mem_cons_of_mem _ h
        · right; exact h
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hocc
        rw [labelOccurs_leaf hocc]
        right; simpa [isIdb, pred_ginst] using hi

open Classical in
theorem build_spec {DB : GFact A → Prop} : ∀ (n : Node q A) (rest : List (Node q A)),
    Linked q (n :: rest) → (∀ m ∈ n :: rest, ∀ α ∈ edbL q m, DB α) →
    ((n :: rest).map (hd q)).Nodup →
    IsGPT q DB (build q (n :: rest)) ∧ GNonRec (build q (n :: rest)) ∧
      ∀ α, (build q (n :: rest)).leaves.count α = ((n :: rest).flatMap (edbL q)).count α := by
  intro n rest
  induction rest generalizing n with
  | nil =>
    intro hL hDB hnd
    have hcs : ∀ t ∈ (rule q n.1).body, (if isIdb q t then build q ([] : List (Node q A))
        else .node (ginst (ext q n.2) t) []) = .node (ginst (ext q n.2) t) [] := by
      intro t ht; simp [no_idb hL ht]
    have hleafdb : ∀ t ∈ (rule q n.1).body, DB (ginst (ext q n.2) t) := fun t ht =>
      hDB n (List.mem_cons_self ..) _ (mem_edbL ht (no_idb hL ht))
    refine ⟨?_, ?_, ?_⟩
    · refine .step _ _ (rule q n.1) (ext q n.2) (inBase_hd n fun t ht x hx => ⟨_, hleafdb t ht, hx⟩)
        (by simpa using body_ne_nil q n.1) (rule_mem q n.1) rfl ?_ ?_
      · rw [List.map_map]
        refine List.map_congr_left fun t ht => ?_
        simp only [Function.comp_apply, hcs t ht, GTree.label]
      · intro c hc
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        rw [hcs t ht]
        exact .leaf _ (inBase_body (rule_mem q n.1) ht _ fun x hx => ⟨_, hleafdb t ht, hx⟩)
          (hleafdb t ht)
    · refine .mk _ _ (fun c hc hocc => ?_) (fun c hc => ?_)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        rw [hcs t ht] at hocc
        have := congrArg GFact.pred (labelOccurs_leaf hocc)
        have h1 := isIdb_hd q n
        have h2 := no_idb hL ht
        rw [this] at h1
        simp only [isIdb, pred_ginst] at h2 h1
        rw [h1] at h2; exact Bool.noConfusion h2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        rw [hcs t ht]
        exact .mk _ _ (by simp) (by simp)
    · intro α
      rw [build, GTree.leaves_node _ _ (by simpa using body_ne_nil q n.1), List.flatMap_map]
      have : ∀ t ∈ (rule q n.1).body, GTree.leaves (if isIdb q t then build q ([] : List (Node q A))
          else .node (ginst (ext q n.2) t) []) =
          if isIdb q t then (build q ([] : List (Node q A))).leaves else [ginst (ext q n.2) t] := by
        intro t ht; simp [no_idb hL ht, GTree.leaves]
      rw [List.flatMap_congr this, count_flatMap_ite]
      have h0 : ((rule q n.1).body.filter (isIdb q)).length = 0 := by
        have := congrArg List.length hL
        simpa [idbL] using this
      rw [h0]
      simp [edbL]
  | cons m rest ih =>
    intro hL hDB hnd
    obtain ⟨hlink, hL'⟩ := hL
    obtain ⟨ihG, ihN, ihC⟩ := ih m hL' (fun m' hm' => hDB m' (List.mem_cons_of_mem _ hm'))
      (List.nodup_cons.mp hnd).2
    have hleafdb : ∀ t ∈ (rule q n.1).body, isIdb q t = false → DB (ginst (ext q n.2) t) :=
      fun t ht hi => hDB n (List.mem_cons_self ..) _ (mem_edbL ht hi)
    have hlab : ∀ t ∈ (rule q n.1).body, (if isIdb q t then build q (m :: rest)
        else .node (ginst (ext q n.2) t) []).label = ginst (ext q n.2) t := by
      intro t ht
      by_cases hi : isIdb q t = true
      · simp only [hi, ↓reduceIte]; exact (idb_mem_eq hlink ht hi).symm
      · simp [hi, GTree.label]
    have hargs : ∀ t ∈ (rule q n.1).body, ∀ x ∈ (ginst (ext q n.2) t).args,
        ∃ f, DB f ∧ x ∈ f.args := by
      intro t ht x hx
      by_cases hi : isIdb q t = true
      · rw [idb_mem_eq hlink ht hi] at hx
        exact ihG.label_inBase.2.2 x hx
      · exact ⟨_, hleafdb t ht (by simpa using hi), hx⟩
    refine ⟨?_, ?_, ?_⟩
    · refine .step _ _ (rule q n.1) (ext q n.2) (inBase_hd n hargs)
        (by simpa using body_ne_nil q n.1) (rule_mem q n.1) rfl ?_ ?_
      · rw [List.map_map]
        exact List.map_congr_left fun t ht => hlab t ht
      · intro c hc
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        by_cases hi : isIdb q t = true
        · simp only [hi, ↓reduceIte]; exact ihG
        · simp only [hi, Bool.false_eq_true, ↓reduceIte]
          exact .leaf _ (inBase_body (rule_mem q n.1) ht _ (hargs t ht))
            (hleafdb t ht (by simpa using hi))
    · refine .mk _ _ (fun c hc hocc => ?_) (fun c hc => ?_)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        by_cases hi : isIdb q t = true
        · simp only [hi, ↓reduceIte] at hocc
          rcases labelOccurs_build m rest hL' _ hocc with h | h
          · exact (List.nodup_cons.mp hnd).1 h
          · rw [isIdb_hd q n] at h; exact Bool.noConfusion h
        · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hocc
          have := congrArg GFact.pred (labelOccurs_leaf hocc)
          have h1 := isIdb_hd q n
          rw [this] at h1
          simp only [isIdb, pred_ginst] at hi h1
          exact hi h1
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        by_cases hi : isIdb q t = true
        · simp only [hi, ↓reduceIte]; exact ihN
        · simp only [hi, Bool.false_eq_true, ↓reduceIte]
          exact .mk _ _ (by simp) (by simp)
    · intro α
      rw [build, GTree.leaves_node _ _ (by simpa using body_ne_nil q n.1), List.flatMap_map]
      have : ∀ t ∈ (rule q n.1).body, GTree.leaves (if isIdb q t then build q (m :: rest)
          else .node (ginst (ext q n.2) t) []) =
          if isIdb q t then (build q (m :: rest)).leaves else [ginst (ext q n.2) t] := by
        intro t ht
        by_cases hi : isIdb q t = true
        · simp [hi]
        · simp [hi, GTree.leaves]
      rw [List.flatMap_congr this, count_flatMap_ite, ihC]
      have h1 : ((rule q n.1).body.filter (isIdb q)).length = 1 := by
        have := congrArg List.length hlink
        simpa [idbL] using this
      rw [h1, List.flatMap_cons, List.count_append]
      simp [edbL]
      ring


theorem filter_map_label {C : Type} (cs : List (GTree C)) (p : ℕ → Bool) :
    (cs.filter fun c => p c.label.pred).map GTree.label =
      (cs.map GTree.label).filter fun b => p b.pred := by
  rw [List.filter_map]; rfl

open Classical in
theorem count_children {C : Type} (cs : List (GTree C)) (p : ℕ → Bool)
    (hleaf : ∀ c ∈ cs, p c.label.pred = false → c = .node c.label []) (α : GFact C) :
    (cs.flatMap GTree.leaves).count α =
      ((cs.filter fun c => !p c.label.pred).map GTree.label).count α +
        ((cs.filter fun c => p c.label.pred).flatMap GTree.leaves).count α := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have ih' := ih fun c' hc' => hleaf c' (List.mem_cons_of_mem _ hc')
    by_cases hc : p c.label.pred = true
    · simp only [List.flatMap_cons, List.count_append, List.filter_cons, hc, ↓reduceIte,
        Bool.not_true, Bool.false_eq_true, ih']
      ring
    · have hc' : p c.label.pred = false := by simpa using hc
      have hcl := hleaf c (List.mem_cons_self ..) hc'
      have hl : c.leaves = [c.label] := by rw [hcl]; rfl
      simp only [List.flatMap_cons, List.count_append, List.filter_cons, hc', Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, List.map_cons, hl, ih', List.count_cons, List.count_nil]
      split_ifs <;> omega

open Classical in
theorem tree_chain {DB : GFact A → Prop}
    (hDB : ∀ α, DB α → isIntensionalB q.program α.pred = false) (T : GTree A)
    (hT : IsGPT q DB T) : GNonRec T → isIntensionalB q.program T.label.pred = true →
    ∃ n rest, hd q n = T.label ∧ Linked q (n :: rest) ∧
      (∀ m ∈ n :: rest, ∀ α ∈ edbL q m, DB α) ∧ (∀ m ∈ n :: rest, GLabelOccurs (hd q m) T) ∧
      ((n :: rest).map (hd q)).Nodup ∧
      ∀ α, T.leaves.count α = ((n :: rest).flatMap (edbL q)).count α := by
  induction hT with
  | leaf a _ hd =>
    intro _ hi
    have := hDB a hd
    simp only [GTree.label] at hi
    rw [hi] at this; exact absurd this (by simp)
  | step a cs σ h _ hne hσ ha hcs hch ih =>
    intro hnr _
    obtain ⟨_, _, hno, hnrc⟩ := hnr
    obtain ⟨i, rfl⟩ : ∃ i, rule q i = σ := List.mem_iff_get.mp hσ
    let n : Node q A := (i, restr q h)
    have hhd : hd q n = a := by
      rw [ha]; exact ginst_ext_restr q h hσ (List.mem_cons_self ..)
    have hcs' : cs.map GTree.label = (rule q i).body.map (ginst (ext q n.2)) := by
      rw [hcs]
      exact List.map_congr_left fun t ht =>
        (ginst_ext_restr q h hσ (List.mem_cons_of_mem _ ht)).symm
    have hleaf : ∀ c ∈ cs, isIntensionalB q.program c.label.pred = false →
        c = .node c.label [] ∧ DB c.label := by
      intro c hc hci
      cases hch c hc with
      | leaf b _ hd' => exact ⟨rfl, hd'⟩
      | step b cs' σ' h' _ _ hσ' hb' _ _ =>
        exfalso
        simp only [GTree.label, hb', pred_ginst] at hci
        rw [isIntensionalB_of_mem hσ'] at hci
        exact Bool.noConfusion hci
    have hI : idbL q n =
        (cs.filter fun c => isIntensionalB q.program c.label.pred).map GTree.label := by
      rw [filter_map_label, hcs', List.filter_map]; rfl
    have hE : edbL q n =
        (cs.filter fun c => !isIntensionalB q.program c.label.pred).map GTree.label := by
      rw [filter_map_label (p := fun x => !isIntensionalB q.program x), hcs', List.filter_map]
      rfl
    have hEdb : ∀ α ∈ edbL q n, DB α := by
      intro α hα
      rw [hE] at hα
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hα
      obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
      exact (hleaf c hc1 (by simpa using hc2)).2
    have hcnt := count_children cs (isIntensionalB q.program)
      (fun c hc hci => (hleaf c hc hci).1)
    have hlen := idbL_length_le q n
    rw [hI, List.length_map] at hlen
    match hfl : cs.filter fun c => isIntensionalB q.program c.label.pred, hlen with
    | [], _ =>
      refine ⟨n, [], hhd, ?_, ?_, ?_, by simp, ?_⟩
      · show idbL q n = []; rw [hI, hfl]; rfl
      · intro m hm; rw [List.mem_singleton.mp hm]; exact hEdb
      · intro m hm; rw [List.mem_singleton.mp hm, hhd]; exact .root _
      · intro α
        rw [GTree.leaves_node _ _ hne, hcnt, hfl, ← hE]
        simp
    | [t], _ =>
      have htm : t ∈ cs.filter fun c => isIntensionalB q.program c.label.pred := by
        rw [hfl]; exact List.mem_singleton_self t
      have ht : t ∈ cs := (List.mem_filter.mp htm).1
      have hti : isIntensionalB q.program t.label.pred = true := (List.mem_filter.mp htm).2
      obtain ⟨m, rest, hm, hL, hD, hO, hN, hC⟩ := ih t ht (hnrc t ht) hti
      refine ⟨n, m :: rest, hhd, ⟨?_, hL⟩, ?_, ?_, ?_, ?_⟩
      · rw [hI, hfl, hm]; rfl
      · intro m' hm'
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact hEdb
        · exact hD m' hm'
      · intro m' hm'
        rcases List.mem_cons.mp hm' with rfl | hm'
        · rw [hhd]; exact .root _
        · exact .child _ _ _ ht (hO m' hm')
      · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hN⟩
        obtain ⟨m', hm', he⟩ := List.mem_map.mp hmem
        rw [hhd] at he
        exact hno t ht (he ▸ hO m' hm')
      · intro α
        rw [GTree.leaves_node _ _ hne, hcnt, hfl, ← hE, List.flatMap_cons (x := n),
          List.count_append, List.flatMap_singleton, hC]
    | _ :: _ :: _, h => rw [hfl] at h; simp at h


section HoldsChain

variable (q) (A) [FirstOrder.Language.Structure (L q) A]

open FirstOrder Language Structure

open Classical in
/-- The problem, read on chains. -/
def HoldsChain : Prop :=
  ∃ x : Fin (q.ar q.answer) → A, RelMap (tupleR q) x ∧
    ∃ (n : Node q A) (rest : List (Node q A)), hd q n = ⟨q.answer, List.ofFn x⟩ ∧
      Linked q (n :: rest) ∧ (∀ m ∈ n :: rest, ∀ α ∈ edbL q m, DBOf q A α) ∧
      ((n :: rest).map (hd q)).Nodup ∧
      ∀ α, ((n :: rest).flatMap (edbL q)).count α = Nat.card {u : A // MultOf q A α u}

variable {q A}

theorem dbOf_not_idb {α : GFact A} (h : DBOf q A α) :
    isIntensionalB q.program α.pred = false := by
  obtain ⟨p, hp, x, -, rfl⟩ := h
  have := ((mem_edbF q p).mp hp).2
  rw [← isIntensionalB_iff] at this
  simpa using this

theorem holds_iff_chain : Holds q A ↔ HoldsChain q A := by
  classical
  constructor
  · rintro ⟨x, hx, T, hroot, hT, hnr, hcount⟩
    have hi : isIntensionalB q.program T.label.pred = true := by
      rw [hroot, isIntensionalB_iff]; exact q.answer_intensional
    obtain ⟨n, rest, hn, hL, hD, -, hN, hC⟩ := tree_chain (fun α h => dbOf_not_idb h) T hT hnr hi
    exact ⟨x, hx, n, rest, hn.trans hroot, hL, hD, hN, fun α => (hC α).symm.trans (hcount α)⟩
  · rintro ⟨x, hx, n, rest, hn, hL, hD, hN, hC⟩
    obtain ⟨hG, hNR, hcnt⟩ := build_spec n rest hL hD hN
    exact ⟨x, hx, build q (n :: rest), hn, hG, hNR, fun α => (hcnt α).trans (hC α)⟩

end HoldsChain

end WM
