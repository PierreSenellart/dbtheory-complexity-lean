import Proof.Defs
import Proof.Forest

/-! # Semantics of the certificate check -/

open Problem Proof.Forest

namespace Proof.Mem

theorem filter_zipIdx_lt {β : Type} (l : List β) (k n : ℕ) (h : n < k) :
    (l.zipIdx k).filter (fun p => decide (n = p.2)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  have := (List.mem_zipIdx hp).1
  simp; omega

theorem filter_zipIdx {β : Type} (l : List β) (k i : ℕ) (hi : i < l.length) :
    (l.zipIdx k).filter (fun p => decide (k + i = p.2)) = [(l[i], k + i)] := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.zipIdx_cons, List.filter_cons]
    cases i with
    | zero =>
      simp only [Nat.add_zero, decide_true, ite_true, List.getElem_cons_zero, List.cons.injEq,
        true_and]
      exact filter_zipIdx_lt l (k + 1) k (by omega)
    | succ j =>
      have : ¬ (k + (j + 1) = k) := by omega
      simp only [this, decide_false]
      have := ih (k + 1) j (by simpa using hi)
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      simpa using this

theorem filter_zipIdx_zero {β : Type} (l : List β) (i : ℕ) (hi : i < l.length) :
    l.zipIdx.filter (fun p => decide (i = p.2)) = [(l[i], i)] := by
  simpa using filter_zipIdx l 0 i hi

/-- The variable assignment of an entry. -/
def asg (e : Entry) : ℕ → ℕ := fun x => e.2.1.getD x 0

theorem instAtom_eq (hs : List ℕ) (a : RAtom) :
    instAtom hs a = a.inst (fun x => hs.getD x 0) := rfl

theorem headOf_eq (P : Program) (e : Entry) (h : e.1 < P.length) :
    headOf P e = (P[e.1]'h).head.inst (asg e) := by
  simp only [headOf, headsOf, filter_zipIdx_zero P e.1 h, instAtom_eq, List.map_cons,
    List.map_nil, List.headD_cons]
  rfl

theorem bodyOf_eq (P : Program) (e : Entry) (h : e.1 < P.length) :
    bodyOf P e = (P[e.1]'h).body.map (RAtom.inst (asg e)) := by
  simp only [bodyOf, filter_zipIdx_zero P e.1 h, instAtom_eq, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

theorem bagMu_eq_zero {bag : List (Fact × ℕ)} {α : Fact} (h : ∀ k, (α, k) ∉ bag) :
    bagMu bag α = 0 := by
  unfold bagMu
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro q hq
    simp only [decide_eq_true_eq]
    rintro rfl
    exact h q.2 hq

theorem bagMu_eq {bag : List (Fact × ℕ)} {α : Fact} {k : ℕ} (hk : (α, k) ∈ bag)
    (hfun : ∀ α k k', (α, k) ∈ bag → (α, k') ∈ bag → k = k') : bagMu bag α = k := by
  unfold bagMu
  have hne : bag.filter (fun q => decide (q.1 = α)) ≠ [] := by
    intro h
    have := List.filter_eq_nil_iff.1 h _ hk
    simp at this
  obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil hne
  have hmem : q ∈ bag.filter (fun q => decide (q.1 = α)) := by rw [hq]; exact List.mem_cons_self ..
  rw [List.mem_filter] at hmem
  obtain ⟨hq1, hq2⟩ := hmem
  simp only [decide_eq_true_eq] at hq2
  rw [hq]
  simp only [List.map_cons, List.headD_cons]
  subst hq2
  exact hfun _ _ _ hq1 hk

/-! ### The edge multiset of a certificate -/

/-- Edges: certificate entries (rule instances) and database facts (leaves). -/
abbrev Edge := Entry ⊕ Fact

def hd (P : Program) : Edge → Fact
  | .inl e => headOf P e
  | .inr β => β

def kd (P : Program) : Edge → List Fact
  | .inl e => bodyOf P e
  | .inr _ => []

def bagFacts (bag : List (Fact × ℕ)) : List Fact := (bag.map Prod.fst).dedup

def Mlist (bag : List (Fact × ℕ)) (C : List Entry) : List Edge :=
  C.flatMap (fun e => List.replicate e.2.2 (Sum.inl e)) ++
    (bagFacts bag).flatMap (fun β => List.replicate (bagMu bag β) (Sum.inr β))

theorem sum_map_ite_filter {β : Type} (l : List β) (p : β → Prop) [DecidablePred p]
    (f : β → ℕ) :
    (l.map (fun x => if p x then f x else 0)).sum = ((l.filter (fun x => decide (p x))).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih, List.filter_cons]

theorem sum_map_ite_eq {β : Type} [DecidableEq β] (l : List β) (a : β) (f : β → ℕ) :
    (l.map (fun x => if x = a then f x else 0)).sum = l.count a * f a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : b = a
    · subst h; simp [ih, List.count_cons]; ring
    · simp [h, ih, List.count_cons_of_ne h]

theorem bagMu_eq_zero_of_not_mem {bag : List (Fact × ℕ)} {α : Fact} (h : α ∉ bag.map Prod.fst) :
    bagMu bag α = 0 :=
  bagMu_eq_zero fun k hk => h (List.mem_map.2 ⟨_, hk, rfl⟩)

theorem count_map_hd (P : Program) (bag : List (Fact × ℕ)) (C : List Entry) (a : Fact) :
    ((Mlist bag C).map (hd P)).count a =
      ((C.filter (fun e => decide (headOf P e = a))).map (fun e => e.2.2)).sum + bagMu bag a := by
  simp only [Mlist, List.map_append, List.map_flatMap, List.map_replicate, List.count_append,
    List.count_flatMap, List.count_replicate, Function.comp_def, hd, beq_iff_eq]
  rw [sum_map_ite_filter C (fun e => headOf P e = a), sum_map_ite_eq]
  congr 1
  rw [bagFacts, List.count_dedup]
  split_ifs with h
  · simp
  · simp [bagMu_eq_zero_of_not_mem h]

theorem sum_flatMap' {β γ : Type} (l : List β) (f : β → List γ) (g : γ → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem count_replicate_flatMap {β : Type} (n : ℕ) (x : β) (f : β → List Fact) (a : Fact) :
    ((List.replicate n x).flatMap f).count a = n * (f x).count a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]; ring

theorem count_flatMap_kd (P : Program) (bag : List (Fact × ℕ)) (C : List Entry) (a : Fact) :
    ((Mlist bag C).flatMap (kd P)).count a =
      (C.flatMap (fun e => ((bodyOf P e).filter (fun β => decide (β = a))).map
        (fun _ => e.2.2))).sum := by
  have h2 : ((bagFacts bag).flatMap (fun β => List.replicate (bagMu bag β) (Sum.inr β : Edge))).flatMap
      (kd P) = [] := by
    simp [List.flatMap_eq_nil_iff, kd]
  rw [Mlist, List.flatMap_append, List.count_append, h2, List.count_nil, add_zero]
  induction C with
  | nil => simp
  | cons e C ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.count_append, ih, List.flatMap_cons,
      List.sum_append, count_replicate_flatMap]
    congr 1
    simp only [kd, List.map_const', List.sum_replicate, smul_eq_mul, List.count_eq_countP,
      List.countP_eq_length_filter]
    have : ∀ l : List Fact, (l.filter (fun x => x == a)) = l.filter (fun β => decide (β = a)) :=
      fun l => List.filter_congr (fun x _ => by by_cases h : x = a <;> simp [h])
    rw [this, mul_comm]

theorem outDeg_eq_inDeg {P : Program} {R : Pred} {I : Instance} {C : List Entry}
    (h : balanced P R I C = true) (a : Fact) : outDeg P I C a = inDeg P R I C a := by
  by_cases ha : a ∈ relevant P R I C
  · exact of_decide_eq_true (List.all_eq_true.1 h a ha)
  · simp only [relevant, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      not_or, not_exists, not_and] at ha
    obtain ⟨hr, ⟨hh, hb⟩, hbag⟩ := ha
    unfold outDeg inDeg
    rw [List.filter_eq_nil_iff.2 (fun e he => by simpa using hh e he),
      bagMu_eq_zero (fun k hk => hbag _ hk rfl), if_neg hr]
    simp only [List.map_nil, List.sum_nil, add_zero, zero_add]
    symm
    rw [List.sum_eq_zero]
    intro x hx
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨e, he, β, ⟨hβ, rfl⟩, -⟩ := hx
    exact absurd hβ (hb e he)

theorem balance_multiset {P : Program} {R : Pred} {I : Instance} {C : List Entry}
    (h : balanced P R I C = true) :
    (↑(Mlist I.bag C) : Multiset Edge).map (hd P) =
      {(⟨R, I.tuple⟩ : Fact)} + (↑(Mlist I.bag C) : Multiset Edge).bind (fun x => ↑(kd P x)) := by
  ext a
  rw [Multiset.coe_bind, Multiset.map_coe, Multiset.coe_count, Multiset.count_add,
    Multiset.coe_count, Multiset.count_singleton, count_map_hd, count_flatMap_kd]
  have := outDeg_eq_inDeg h a
  unfold outDeg inDeg at this
  rw [this]
  split_ifs <;> simp_all <;> omega

theorem mem_Mlist {bag : List (Fact × ℕ)} {C : List Entry} {x : Edge} :
    x ∈ Mlist bag C ↔ (∃ e ∈ C, e.2.2 ≠ 0 ∧ x = .inl e) ∨
      (∃ β ∈ bagFacts bag, bagMu bag β ≠ 0 ∧ x = .inr β) := by
  simp only [Mlist, List.mem_append, List.mem_flatMap, List.mem_replicate]

theorem validEntries_spec {P : Program} {I : Instance} {C : List Entry}
    (h : validEntries P I C = true) {e : Entry} (he : e ∈ C) :
    e.1 < P.length ∧ e.2.2 ≠ 0 ∧ ∀ c ∈ (headOf P e).args, inDomB I.db c = true := by
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem reach_entries {P : Program} {R : Pred} {I : Instance} {C : List Entry}
    (hv : validEntries P I C = true) (ho : ordered P R I C = true) :
    ∀ i (hi : i < C.length), Reach (hd P) (kd P) (↑(Mlist I.bag C) : Multiset Edge)
      {(⟨R, I.tuple⟩ : Fact)} (headOf P C[i]) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hmem : (C[i], i) ∈ C.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
  have hstep := List.all_eq_true.1 ho _ hmem
  simp only [ordStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hstep
  rcases hstep with hroot | ⟨e', he', hin⟩
  · exact .base (by rw [hroot]; exact Multiset.mem_singleton_self _)
  · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 he'
    have hj' : j < i := by omega
    have hjC : j < C.length := by omega
    have hM : (Sum.inl C[j] : Edge) ∈ (↑(Mlist I.bag C) : Multiset Edge) :=
      Multiset.mem_coe.2 (mem_Mlist.2 (Or.inl ⟨C[j], List.getElem_mem _,
        (validEntries_spec hv (List.getElem_mem _)).2.1, rfl⟩))
    exact .step hM (ih j hj' hjC) (by simpa [kd] using hin)

theorem reach_all {P : Program} {R : Pred} {I : Instance} {C : List Entry}
    (hv : validEntries P I C = true) (ho : ordered P R I C = true)
    (hb : balanced P R I C = true) :
    ∀ x ∈ (↑(Mlist I.bag C) : Multiset Edge),
      Reach (hd P) (kd P) (↑(Mlist I.bag C) : Multiset Edge) {(⟨R, I.tuple⟩ : Fact)} (hd P x) := by
  intro x hx
  have hpos : 0 < ((↑(Mlist I.bag C) : Multiset Edge).map (hd P)).count (hd P x) :=
    Multiset.count_pos.2 (Multiset.mem_map_of_mem _ hx)
  rw [balance_multiset hb, Multiset.count_pos, Multiset.mem_add] at hpos
  rcases hpos with h | h
  · exact .base h
  · obtain ⟨y, hy, hxy⟩ := Multiset.mem_bind.1 h
    rcases mem_Mlist.1 (Multiset.mem_coe.1 hy) with ⟨e, he, hne, rfl⟩ | ⟨β, hβ, hne, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact .step hy (reach_entries hv ho i hi) (Multiset.mem_coe.1 hxy)
    · simp [kd] at hxy

/-! ### From labeled trees to proof trees -/

section ToP

variable {ε : Type} (f : ε → Fact)

mutual
def toP : GTree ε → PTree
  | .node x cs => .node (f x) (toPL cs)
def toPL : List (GTree ε) → List PTree
  | [] => []
  | c :: cs => toP c :: toPL cs
end

theorem toPL_eq_map (cs : List (GTree ε)) : toPL f cs = cs.map (toP f) := by
  induction cs with
  | nil => simp [toPL]
  | cons c cs ih => simp [toPL, ih]

@[simp] theorem toP_node (x : ε) (cs : List (GTree ε)) :
    toP f (.node x cs) = .node (f x) (cs.map (toP f)) := by
  rw [toP, toPL_eq_map]

theorem label_toP (T : GTree ε) : (toP f T).label = f T.edge := by
  cases T; simp [PTree.label]

end ToP

theorem leavesList_count (cs : List PTree) (a : Fact) :
    (PTree.leavesList cs).count a = (cs.map fun c => c.leaves.count a).sum := by
  induction cs with
  | nil => simp [PTree.leavesList]
  | cons c cs ih => simp [PTree.leavesList, ih]

theorem leaves_count_cons (α : Fact) (c : PTree) (cs : List PTree) (a : Fact) :
    (PTree.node α (c :: cs)).leaves.count a = ((c :: cs).map fun c => c.leaves.count a).sum := by
  rw [← leavesList_count]; simp [PTree.leaves]

theorem mem_edgesList {l : List (GTree Edge)} {c : GTree Edge} (hc : c ∈ l) {x : Edge}
    (hx : x ∈ c.edges) : x ∈ GTree.edgesList l := by
  induction l with
  | nil => simp at hc
  | cons d l ih =>
    rw [GTree.edgesList_cons, Multiset.mem_add]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inl hx
    · exact Or.inr (ih hc)

theorem count_toP_leaves {P : Program} :
    ∀ T : GTree Edge, GTree.WF (hd P) (kd P) T →
      (∀ e, Sum.inl e ∈ T.edges → bodyOf P e ≠ []) →
      ∀ a, (toP (hd P) T).leaves.count a = T.edges.count (Sum.inr a) := by
  intro T hT
  induction hT with
  | node x cs hcs _ ih =>
    intro hbody a
    rcases cs with _ | ⟨c, cs⟩
    · cases x with
      | inl e =>
        exfalso
        exact hbody e (by simp) (by simpa [kd] using hcs.symm)
      | inr β =>
        simp only [toP_node, List.map_nil, GTree.edges_node, GTree.edgesList_nil]
        rcases eq_or_ne β a with rfl | h
        · simp [PTree.leaves, hd]
        · simp [PTree.leaves, hd, h, Ne.symm h]
    · rw [toP_node, List.map_cons, leaves_count_cons, GTree.edges_node, Multiset.count_cons]
      have hx : x ≠ Sum.inr a := by
        rintro rfl
        simp [kd] at hcs
      rw [if_neg (Ne.symm hx), add_zero]
      have key : ∀ l, (∀ d ∈ l, d ∈ c :: cs) →
          ((l.map (toP (hd P))).map fun d => d.leaves.count a).sum =
            (GTree.edgesList l).count (Sum.inr a) := by
        intro l hl
        induction l with
        | nil => simp
        | cons d l ihl =>
          rw [List.map_cons, List.map_cons, List.sum_cons, GTree.edgesList_cons,
            Multiset.count_add, ihl (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd'))]
          congr 1
          exact ih d (hl d (List.mem_cons_self ..)) (fun e he => hbody e (by
            rw [GTree.edges_node]
            exact Multiset.mem_cons_of_mem (mem_edgesList (hl d (List.mem_cons_self ..)) he))) a
      exact key _ (fun d hd => hd)

theorem mem_idbList {P : Program} {p : Pred} : p ∈ idbList P ↔ idb P p := by
  simp [idbList, idb]

theorem mem_schList {P : Program} {p : Pred} : p ∈ schList P ↔ sch P p := by
  simp only [schList, List.mem_append, mem_idbList, idb, sch, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, hσ, a, ha, rfl⟩)
    · exact ⟨σ, hσ, Or.inl rfl⟩
    · exact ⟨σ, hσ, Or.inr ⟨a, ha, rfl⟩⟩
  · rintro ⟨σ, hσ, rfl | ⟨a, ha, rfl⟩⟩
    · exact Or.inl ⟨σ, hσ, rfl⟩
    · exact Or.inr ⟨σ, hσ, a, ha, rfl⟩

theorem edbB_iff {P : Program} {p : Pred} : edbB P p = true ↔ edb P p := by
  simp [edbB, edb, mem_idbList, mem_schList]

theorem inDomB_iff {D : List Fact} {c : ℕ} : inDomB D c = true ↔ inDom D c := by
  simp [inDomB, inDom]

theorem validInput_iff {P : Program} {R : Pred} {I : Instance} :
    validInput P R I = true ↔
      (∀ f ∈ I.db, edb P f.pred ∧ f.args.length = f.pred.arity) ∧
      I.tuple.length = R.arity ∧ (∀ c ∈ I.tuple, inDom I.db c) ∧
      (∀ q ∈ I.bag, q.1 ∈ I.db ∧ 0 < q.2) ∧
      (∀ α k k', (α, k) ∈ I.bag → (α, k') ∈ I.bag → k = k') := by
  simp only [validInput, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, edbB_iff,
    inDomB_iff, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_filter]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, fun q hq => ⟨(h4 q hq).1, Nat.pos_of_ne_zero (h4 q hq).2⟩, ?_⟩
    intro α k k' hk hk'
    exact h5 (α, k) hk (α, k') ⟨hk', rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun q hq => ⟨(h4 q hq).1, Nat.pos_iff_ne_zero.1 (h4 q hq).2⟩⟩, ?_⟩
    rintro ⟨α, k⟩ hk ⟨α', k'⟩ ⟨hk', h⟩
    simp only at h
    subst h
    exact h5 α k k' hk hk'

theorem mem_bagFacts {bag : List (Fact × ℕ)} {β : Fact} :
    β ∈ bagFacts bag ↔ ∃ k, (β, k) ∈ bag := by
  simp [bagFacts]

theorem isProofTree_toP {P : Program} {R : Pred} {I : Instance} {C : List Entry}
    (hwf : ∀ σ ∈ P, σ.WellFormed) (hval : validInput P R I = true)
    (hvE : validEntries P I C = true) :
    ∀ T : GTree Edge, GTree.WF (hd P) (kd P) T → (∀ x ∈ T.edges, x ∈ Mlist I.bag C) →
      IsProofTree P I.db (toP (hd P) T) := by
  obtain ⟨hdb, -, -, hbag, -⟩ := validInput_iff.1 hval
  intro T hT
  induction hT with
  | node x cs hcs _ ih =>
    intro hedges
    have hx : x ∈ Mlist I.bag C := hedges x (by simp)
    have hch : ∀ c ∈ cs, IsProofTree P I.db (toP (hd P) c) := fun c hc =>
      ih c hc fun y hy => hedges y (by
        rw [GTree.edges_node]; exact Multiset.mem_cons_of_mem (mem_edgesList hc hy))
    rcases mem_Mlist.1 hx with ⟨e, he, -, rfl⟩ | ⟨β, hβ, -, rfl⟩
    · obtain ⟨hi, -, hdom⟩ := validEntries_spec hvE he
      set σ := P[e.1]'hi
      have hσ : σ ∈ P := List.getElem_mem _
      obtain ⟨hne, hhwf, -, -⟩ := hwf σ hσ
      have hhead := headOf_eq P e hi
      have hbody := bodyOf_eq P e hi
      rw [toP_node]
      refine .step _ _ σ (asg e) ⟨?_, ?_, ?_⟩ ?_ hσ ?_ ?_ ?_
      · simp only [hd, hhead, RAtom.inst]; exact ⟨σ, hσ, Or.inl rfl⟩
      · simp only [hd, hhead, RAtom.inst, List.length_map]; exact hhwf
      · intro c hc; exact inDomB_iff.1 (hdom c hc)
      · intro h
        rw [List.map_eq_nil_iff] at h
        subst h
        simp only [List.map_nil, kd, hbody] at hcs
        exact hne (List.map_eq_nil_iff.1 hcs.symm)
      · simp [hd, hhead]; rfl
      · rw [List.map_map]
        have : (PTree.label ∘ toP (hd P)) = fun c => hd P c.edge := by
          funext c; exact label_toP _ c
        rw [this, hcs]
        simp [kd, hbody]; rfl
      · intro c hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        exact hch c' hc'
    · have hnil : cs = [] := by simpa [kd] using hcs
      subst hnil
      obtain ⟨k, hk⟩ := mem_bagFacts.1 hβ
      have hβD := (hbag _ hk).1
      obtain ⟨hedb, harity⟩ := hdb β hβD
      simp only [toP_node, List.map_nil, hd]
      exact .leaf β ⟨hedb.1, harity, fun c hc => ⟨β, hβD, hc⟩⟩ hβD

theorem count_Mlist_inr (bag : List (Fact × ℕ)) (C : List Entry) (a : Fact) :
    (Mlist bag C).count (Sum.inr a) = if a ∈ bag.map Prod.fst then bagMu bag a else 0 := by
  simp only [Mlist, List.count_append, List.count_flatMap, Function.comp_def, List.count_replicate]
  have h1 : (C.map fun e => if (Sum.inl e : Edge) == Sum.inr a then e.2.2 else 0).sum = 0 := by
    simp
  rw [h1, zero_add]
  have h2 : ((bagFacts bag).map fun β =>
      if (Sum.inr β : Edge) == Sum.inr a then bagMu bag β else 0) =
      (bagFacts bag).map fun β => if β = a then bagMu bag β else 0 := by
    congr 1; funext β; by_cases h : β = a <;> simp [h]
  rw [h2, sum_map_ite_eq, bagFacts, List.count_dedup]
  split_ifs <;> simp

/-- **Soundness of the check.** -/
theorem sound {P : Program} {R : Pred} (hwf : ∀ σ ∈ P, σ.WellFormed) {I : Instance}
    {C : List Entry} (h : check P R (I, C) = true) :
    (∀ f ∈ I.db, edb P f.pred ∧ f.args.length = f.pred.arity) ∧
    I.tuple.length = R.arity ∧ (∀ c ∈ I.tuple, inDom I.db c) ∧
    (∀ q ∈ I.bag, q.1 ∈ I.db ∧ 0 < q.2) ∧
    (∀ α k k', (α, k) ∈ I.bag → (α, k') ∈ I.bag → k = k') ∧
    ∃ T : PTree, IsProofTree P I.db T ∧ T.label = ⟨R, I.tuple⟩ ∧
      (∀ α k, (α, k) ∈ I.bag → T.leaves.count α = k) ∧
      (∀ α, (∀ k, (α, k) ∉ I.bag) → T.leaves.count α = 0) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hval, hvE⟩, hord⟩, hbal⟩ := h
  have hval' := validInput_iff.1 hval
  refine ⟨hval'.1, hval'.2.1, hval'.2.2.1, hval'.2.2.2.1, hval'.2.2.2.2, ?_⟩
  obtain ⟨F, hroots, hwfF, hedges⟩ := exists_forest _ _ _ rfl
    (balance_multiset hbal) (reach_all hvE hord hbal)
  obtain ⟨T, rfl⟩ : ∃ T, F = [T] := by
    have := congrArg Multiset.card hroots
    simp only [Multiset.coe_card, List.length_map, Multiset.card_singleton] at this
    match F, this with
    | [T], _ => exact ⟨T, rfl⟩
  simp only [List.map_cons, List.map_nil, Multiset.coe_singleton,
    Multiset.singleton_inj] at hroots
  simp only [GTree.edgesList_cons, GTree.edgesList_nil, add_zero] at hedges
  have hT := hwfF T (List.mem_singleton_self _)
  have hmem : ∀ x ∈ T.edges, x ∈ Mlist I.bag C := fun x hx => by
    rw [hedges] at hx; exact Multiset.mem_coe.1 hx
  have hcount : ∀ a, (toP (hd P) T).leaves.count a =
      if a ∈ I.bag.map Prod.fst then bagMu I.bag a else 0 := by
    intro a
    rw [count_toP_leaves T hT, hedges, Multiset.coe_count]
    · convert count_Mlist_inr I.bag C a
    intro e he
    rw [hedges] at he
    rcases mem_Mlist.1 (Multiset.mem_coe.1 he) with ⟨e', he', -, h⟩ | ⟨β, -, -, h⟩
    · cases h
      obtain ⟨hi, -, -⟩ := validEntries_spec hvE he'
      rw [bodyOf_eq P e hi]
      intro hnil
      exact (hwf _ (List.getElem_mem hi)).1 (List.map_eq_nil_iff.1 hnil)
    · cases h
  refine ⟨toP (hd P) T, isProofTree_toP hwf hval hvE T hT hmem, by rw [label_toP, hroots], ?_, ?_⟩
  · intro α k hk
    rw [hcount, if_pos (List.mem_map.2 ⟨_, hk, rfl⟩)]
    exact bagMu_eq hk hval'.2.2.2.2
  · intro α hα
    rw [hcount, if_neg]
    simp only [List.mem_map, not_exists, not_and]
    rintro ⟨β, k⟩ hk rfl
    exact hα k hk

end Proof.Mem
