import Proof.HStep2

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem isLeafOf_Q_zero (x : A) {v : GTree (Cst A)} (h : v.label.pred ≠ 12)
    (h' : v.label.pred ≠ 13) : isLeafOf (Qf x) v = 0 := by
  apply isLeafOf_pred; rcases Qf_pred x with e | e <;> rw [e] <;> assumption

theorem isLeafOf_F_zero (x : A) {v : GTree (Cst A)} (h : v.label.pred ≠ 14)
    (h' : v.label.pred ≠ 15) : isLeafOf (Ff x) v = 0 := by
  apply isLeafOf_pred; rcases Ff_pred x with e | e <;> rw [e] <;> assumption

theorem isLeafOf_Q12 (x x' : A) :
    isLeafOf (Qf x) (.node ⟨12, [.var x', .z, .o]⟩ []) = if x' = x ∧ ¬ IsQAll x then 1 else 0 := by
  rw [isLeafOf_leaf]; unfold Qf; split_ifs <;> simp_all

theorem isLeafOf_Q13 (x x' : A) :
    isLeafOf (Qf x) (.node ⟨13, [.var x', .z, .o]⟩ []) = if x' = x ∧ IsQAll x then 1 else 0 := by
  rw [isLeafOf_leaf]; unfold Qf; split_ifs <;> simp_all

theorem isLeafOf_F14 (hwf : QsatWf A) (x : A) {x' y : A} (hs : QSucc x' y) :
    isLeafOf (Ff x) (.node ⟨14, [.var x', .z, .o, .var y]⟩ []) = if x' = x then 1 else 0 := by
  rw [isLeafOf_leaf]
  by_cases hx : x' = x
  · subst hx; rw [Ff_succ hwf hs]; simp
  · rw [if_neg hx, if_neg]
    intro h
    have := congrArg (fun g => g.args.head?) h
    simp [Ff_head] at this
    exact hx this

theorem isLeafOf_F15 (x : A) {x' : A} {u : Cst A} (hl : QLast x') (hu : ClStart u) :
    isLeafOf (Ff x) (.node ⟨15, [.var x', .z, .o, u]⟩ []) = if x' = x then 1 else 0 := by
  rw [isLeafOf_leaf]
  by_cases hx : x' = x
  · subst hx; rw [Ff_last hl hu]; simp
  · rw [if_neg hx, if_neg]
    intro h
    have := congrArg (fun g => g.args.head?) h
    simp [Ff_head] at this
    exact hx this

theorem mainRoot_A (x : A) {v : GTree (Cst A)} {x' : A} {b : Cst A}
    (hl : v.label = ⟨2, [.var x', b]⟩) :
    mainRoot x v = if x' = x ∧ v.children.length = 2 then 1 else 0 := by
  unfold mainRoot; rw [hl]; simp

theorem A_len {v : GTree (Cst A)} (hv : (absInst A).IsPT qH v) (hl : v.label.pred = 2) :
    v.children.length = 1 ∨ v.children.length = 2 := by
  obtain ⟨⟨p, l⟩, cs⟩ := v
  simp only [GTree.label_node] at hl
  subst hl
  rcases shape_A hv with ⟨x, y, b, T', -, rfl, -, rfl, -, -⟩ |
    ⟨x, u, b, T', -, rfl, -, -, rfl, -, -⟩ | ⟨cc, x, n, rfl, -, rfl⟩ <;> simp

theorem isLeafOf_Q_node (x : A) (g : GFact (Cst A)) (cs : List (GTree (Cst A)))
    (h : g.pred ≠ 12) (h' : g.pred ≠ 13) : isLeafOf (Qf x) (.node g cs) = 0 :=
  isLeafOf_Q_zero x h h'

theorem isLeafOf_F_node (x : A) (g : GFact (Cst A)) (cs : List (GTree (Cst A)))
    (h : g.pred ≠ 14) (h' : g.pred ≠ 15) : isLeafOf (Ff x) (.node g cs) = 0 :=
  isLeafOf_F_zero x h h'

theorem mainRoot_node (x : A) (g : GFact (Cst A)) (cs : List (GTree (Cst A)))
    (h : g.pred ≠ 2) : mainRoot x (.node g cs) = 0 := mainRoot_pred x h

theorem mainRoot_nodeA (x x' : A) (b : Cst A) (cs : List (GTree (Cst A))) :
    mainRoot x (.node ⟨2, [.var x', b]⟩ cs) = if x' = x ∧ cs.length = 2 then 1 else 0 :=
  mainRoot_A x rfl

theorem claim_all (hwf : QsatWf A) {T : GTree (Cst A)} (hT : (absInst A).IsPT qH T)
    (hroot : T.label = ⟨0, [.s]⟩) (hn : GNonRec T) (x : A) :
    ∀ v S, SubAt T S v → Claim x v := by
  refine GTree.ind (P := fun v => ∀ S, SubAt T S v → Claim x v) ?_
  intro a cs ih S hsub
  by_cases hcs : cs = []
  · subst hcs; exact claim_leaf x a
  have hv := hsub.pt hT
  have hp := pt_internal_pred hv hcs
  refine claim_step x hcs (fun c hc => ih c hc (a :: S) (hsub.down hc)) ?_
  obtain ⟨p, l⟩ := a
  simp only at hp
  interval_cases p
  · rcases shape_R hv with ⟨x1, ⟨_, _⟩, rfl, -, rfl, hl, -⟩ | ⟨u, ⟨_, _⟩, rfl, -, -, rfl, hl, -⟩ <;>
    simp only [GTree.label_node] at hl <;> subst hl <;>
    simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_node]
  · obtain ⟨x', rfl, -, h⟩ := shape_P hv
    rcases h with ⟨hq, b, ⟨g, cs'⟩, -, rfl, hl, hT'⟩ |
      ⟨hq, ⟨g1, cs1⟩, ⟨g2, cs2⟩, rfl, hl1, hl2, hT1, hT2⟩
    · simp only [GTree.label_node] at hl; subst hl
      have hlen := A_len hT' rfl
      simp only [GTree.children_node] at hlen
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheapCnt,
        List.countP_cons, List.countP_nil, isLeafOf_Q12, mainRoot_nodeA, mainRoot_leaf,
        isLeafOf_Q_node x ⟨2, [.var x', b]⟩ cs' (by simp) (by simp),
        isLeafOf_F_node x ⟨2, [.var x', b]⟩ cs' (by simp) (by simp),
        isLeafOf_F_node x ⟨12, [.var x', .z, .o]⟩ [] (by simp) (by simp),
        mainRoot_node x ⟨1, [.var x']⟩ _ (by simp), GTree.children_node,
        List.length_nil, GFact.mk.injEq, List.cons.injEq, Cst.var.injEq, and_true, kOf]
      by_cases hx : x' = x
      · subst hx
        rcases hlen with h | h <;> simp [h, hq]
      · simp [hx]
    · simp only [GTree.label_node] at hl1 hl2; subst hl1 hl2
      have hlen1 := A_len hT1 rfl
      have hlen2 := A_len hT2 rfl
      simp only [GTree.children_node] at hlen1 hlen2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheapCnt,
        List.countP_cons, List.countP_nil, isLeafOf_Q13, mainRoot_nodeA, mainRoot_leaf,
        isLeafOf_Q_node x ⟨2, [.var x', .z]⟩ cs1 (by simp) (by simp),
        isLeafOf_F_node x ⟨2, [.var x', .z]⟩ cs1 (by simp) (by simp),
        isLeafOf_Q_node x ⟨2, [.var x', .o]⟩ cs2 (by simp) (by simp),
        isLeafOf_F_node x ⟨2, [.var x', .o]⟩ cs2 (by simp) (by simp),
        isLeafOf_F_node x ⟨13, [.var x', .z, .o]⟩ [] (by simp) (by simp),
        mainRoot_node x ⟨1, [.var x']⟩ _ (by simp), GTree.children_node,
        List.length_nil, GFact.mk.injEq, List.cons.injEq, Cst.var.injEq, and_true, kOf]
      by_cases hx : x' = x
      · subst hx
        rcases hlen1 with h | h <;> rcases hlen2 with h' | h' <;> simp [h, h', hq]
      · simp [hx]
  · rcases shape_A hv with ⟨x', y, b, ⟨g, cs'⟩, hb, rfl, hs, rfl, hl, -⟩ |
      ⟨x', u, b, ⟨g, cs'⟩, hb, rfl, hlast, hu, rfl, hl, -⟩ | ⟨cc, x', n, rfl, -, rfl⟩
    · simp only [GTree.label_node] at hl; subst hl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        isLeafOf_F14 hwf x hs, mainRoot_leaf,
        isLeafOf_Q_node x ⟨1, [.var y]⟩ cs' (by simp) (by simp),
        isLeafOf_F_node x ⟨1, [.var y]⟩ cs' (by simp) (by simp),
        isLeafOf_Q_node x ⟨14, [.var x', .z, .o, .var y]⟩ [] (by simp) (by simp),
        mainRoot_node x ⟨1, [.var y]⟩ cs' (by simp), mainRoot_nodeA,
        List.length_cons, List.length_nil]
      simp
    · simp only [GTree.label_node] at hl; subst hl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        isLeafOf_F15 x hlast hu, mainRoot_leaf,
        isLeafOf_Q_node x ⟨3, [u]⟩ cs' (by simp) (by simp),
        isLeafOf_F_node x ⟨3, [u]⟩ cs' (by simp) (by simp),
        isLeafOf_Q_node x ⟨15, [.var x', .z, .o, u]⟩ [] (by simp) (by simp),
        mainRoot_node x ⟨3, [u]⟩ cs' (by simp), mainRoot_nodeA,
        List.length_cons, List.length_nil]
      simp
    · simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_leaf, mainRoot_nodeA]
  · rcases shape_Chk hv with ⟨cc, u, ⟨g1, cs1⟩, ⟨g2, cs2⟩, rfl, -, -, rfl, hl1, hl2, -, -⟩ |
      ⟨rfl, rfl⟩
    · simp only [GTree.label_node] at hl1 hl2; subst hl1 hl2
      simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_node, mainRoot_leaf]
    · simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_node, mainRoot_leaf]
  · obtain ⟨cc, x', n, ⟨g, cs'⟩, rfl, -, rfl, hl, -⟩ := shape_Sat hv
    simp only [GTree.label_node] at hl; subst hl
    simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_node, mainRoot_leaf]
  · rcases shape_Sc hv with ⟨cc, x', n, u, ⟨g, cs'⟩, rfl, -, -, rfl, hl, -⟩ |
      ⟨cc, x', n, u, ⟨g1, cs1⟩, ⟨g2, cs2⟩, rfl, -, -, rfl, hl1, hl2, -, -⟩
    · simp only [GTree.label_node] at hl; subst hl
      simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_node, mainRoot_leaf]
    · simp only [GTree.label_node] at hl1 hl2; subst hl1 hl2
      have hc1 := witness_cheap hwf hT hroot hn hsub rfl
      simp only [GTree.children_node] at hc1
      simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_node, mainRoot_leaf, mainRoot_nodeA, hc1]
  · rcases shape_Sd hv with ⟨cc, x', n, u, ⟨g, cs'⟩, rfl, -, -, rfl, hl, -⟩ | ⟨cc, rfl, -, rfl⟩
    · simp only [GTree.label_node] at hl; subst hl
      simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_node, mainRoot_leaf]
    · simp [isLeafOf_Q_node, isLeafOf_F_node, mainRoot_node, mainRoot_leaf]

end Hard
