import Proof.Sem
import Proof.Normal

/-! # Completeness: proof trees give short accepted certificates -/

open Problem Proof.Forest Proof.Forest.GTree

namespace Proof.Mem

/-- The variables of the body of a rule. -/
def bodyVars (σ : Rule) : List ℕ := σ.body.flatMap (·.args)

/-- All variables of a program. -/
def allVars (P : Program) : List ℕ :=
  P.flatMap (fun σ => σ.head.args ++ bodyVars σ)

/-- An upper bound on the variables of a program. -/
def maxVar (P : Program) : ℕ := (allVars P).sum

/-- The values of the variables `0, …, maxVar P` used in a certificate entry. -/
def hsOf (P : Program) (σ : Rule) (h : ℕ → ℕ) : List ℕ :=
  (List.range (maxVar P + 1)).map (fun x => if x ∈ bodyVars σ then h x else 0)

theorem le_maxVar {P : Program} {σ : Rule} (hσ : σ ∈ P) {x : ℕ}
    (hx : x ∈ σ.head.args ∨ x ∈ bodyVars σ) : x ≤ maxVar P :=
  List.le_sum_of_mem (List.mem_flatMap.2 ⟨σ, hσ, List.mem_append.2 hx⟩)

theorem inst_hsOf {P : Program} (hwf : ∀ σ ∈ P, σ.WellFormed) {σ : Rule} (hσ : σ ∈ P)
    (h : ℕ → ℕ) (a : RAtom) (ha : a = σ.head ∨ a ∈ σ.body) (c : ℕ) :
    a.inst (asg (c, (hsOf P σ h, 0))) = a.inst h := by
  simp only [RAtom.inst, Fact.mk.injEq, true_and]
  apply List.map_congr_left
  intro x hx
  have hxb : x ∈ bodyVars σ := by
    rcases ha with rfl | ha
    · obtain ⟨b, hb, hxb⟩ := (hwf σ hσ).2.2.2 x hx
      exact List.mem_flatMap.2 ⟨b, hb, hxb⟩
    · exact List.mem_flatMap.2 ⟨a, ha, hx⟩
  have hle := le_maxVar hσ (Or.inr hxb)
  simp [asg, hsOf, List.getD_eq_getElem?_getD, List.getElem?_map, hxb, Nat.lt_succ_of_le hle]

theorem inBase_label {P : Program} {D : List Fact} {T : PTree} (hT : IsProofTree P D T) :
    inBase P D T.label := by
  cases hT with
  | leaf _ h _ => exact h
  | step _ _ _ _ h => exact h

/-- Properties of the edges of the trees built from proof trees. -/
def EProp (P : Program) (D : List Fact) : Edge → Prop
  | .inl e => e.1 < P.length ∧ e.2.2 = 0 ∧ e.2.1.length = maxVar P + 1 ∧
      (∀ v ∈ e.2.1, v = 0 ∨ inDom D v) ∧ (∀ c ∈ (headOf P e).args, inDom D c) ∧ bodyOf P e ≠ []
  | .inr β => β ∈ D

theorem exists_gtree {P : Program} (hwf : ∀ σ ∈ P, σ.WellFormed) {D : List Fact} :
    ∀ T : PTree, IsProofTree P D T → ∃ G : GTree Edge, WF (hd P) (kd P) G ∧
      toP (hd P) G = T ∧ ∀ x ∈ G.edges, EProp P D x := by
  intro T hT
  induction hT with
  | leaf α _ hα =>
    refine ⟨.node (.inr α) [], .node _ _ (by simp [kd]) (by simp), by simp [hd], ?_⟩
    intro x hx
    simp only [edges_node, edgesList_nil, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    subst hx
    exact hα
  | step α cs σ h hb hne hσ hhead hbody hcs ih =>
    obtain ⟨Gs, hGs⟩ := exists_forall₂ (R := fun c G => WF (hd P) (kd P) G ∧ toP (hd P) G = c ∧
      ∀ x ∈ G.edges, EProp P D x) cs ih
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hσ
    set σ := P[i]
    set e : Entry := (i, (hsOf P σ h, 0))
    have hmapP : Gs.map (toP (hd P)) = cs := by
      clear ih hcs hbody hne
      induction hGs with
      | nil => rfl
      | cons h _ ih => simp [ih, h.2.1]
    have hmapL : Gs.map (fun G => hd P G.edge) = cs.map PTree.label := by
      rw [← hmapP, List.map_map]
      exact List.map_congr_left fun G _ => (label_toP _ G).symm
    have hheadOf : headOf P e = α := by
      rw [headOf_eq P e hi, ← hhead]
      exact inst_hsOf hwf hσ h _ (Or.inl rfl) _
    have hbodyOf : bodyOf P e = σ.body.map (RAtom.inst h) := by
      rw [bodyOf_eq P e hi]
      exact List.map_congr_left fun a ha => inst_hsOf hwf hσ h a (Or.inr ha) _
    have hGwf : ∀ G ∈ Gs, WF (hd P) (kd P) G ∧ ∀ x ∈ G.edges, EProp P D x := by
      clear ih hcs hbody hne hmapP hmapL
      induction hGs with
      | nil => simp
      | cons h _ ih =>
        intro G hG
        rcases List.mem_cons.1 hG with rfl | hG
        · exact ⟨h.1, h.2.2⟩
        · exact ih G hG
    refine ⟨.node (.inl e) Gs, .node _ _ ?_ fun G hG => (hGwf G hG).1, ?_, ?_⟩
    · rw [hmapL, ← hbody]; simp [kd, hbodyOf]
    · simp [hd, hheadOf, hmapP]
    · intro x hx
      rw [edges_node, Multiset.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨hi, rfl, by simp [e, hsOf], ?_, by rw [hheadOf]; exact hb.2.2, ?_⟩
        · intro v hv
          simp only [e, hsOf, List.mem_map, List.mem_range] at hv
          obtain ⟨x, -, rfl⟩ := hv
          split_ifs with hx
          · right
            obtain ⟨b, hbσ, hxb⟩ := List.mem_flatMap.1 hx
            have hmem : b.inst h ∈ cs.map PTree.label := by
              rw [← hbody]; exact List.mem_map.2 ⟨b, hbσ, rfl⟩
            obtain ⟨c, hc, hcl⟩ := List.mem_map.1 hmem
            have := (inBase_label (hcs c hc)).2.2 (h x)
            rw [hcl] at this
            exact this (List.mem_map.2 ⟨x, hxb, rfl⟩)
          · left; rfl
        · rw [hbodyOf]
          intro hnil
          exact (hwf σ hσ).1 (List.map_eq_nil_iff.1 hnil)
      · obtain ⟨G, hG, hxG⟩ := mem_edgesList_iff.1 hx
        exact (hGwf G hG).2 x hxG

/-- Leaf edges: those without children. -/
def isLeafE (P : Program) (x : Edge) : Prop := kd P x = []

instance (P : Program) : DecidablePred (isLeafE P) := fun x => by
  unfold isLeafE; infer_instance

theorem isLeafE_inr (P : Program) (β : Fact) : isLeafE P (.inr β) := rfl

theorem exists_good_gtree {P : Program} (hwf : ∀ σ ∈ P, σ.WellFormed) {D : List Fact}
    {T : PTree} (hT : IsProofTree P D T) :
    ∃ G : GTree Edge, WF (hd P) (kd P) G ∧ hd P G.edge = T.label ∧
      (∀ a, G.edges.count (.inr a) = T.leaves.count a) ∧ (∀ x ∈ G.edges, EProp P D x) ∧
      Good (hd P) (isLeafE P) G ∧ nl (isLeafE P) G = T.leaves.length := by
  obtain ⟨G0, hwf0, hG0, hE0⟩ := exists_gtree hwf T hT
  obtain ⟨G, hwfG, hhead, hle, hfil, hgood⟩ := exists_good (p := isLeafE P) G0 hwf0
  have hE : ∀ x ∈ G.edges, EProp P D x := fun x hx => hE0 x (Multiset.mem_of_le hle hx)
  have hbody : ∀ e, Sum.inl e ∈ G0.edges → bodyOf P e ≠ [] := fun e he => (hE0 _ he).2.2.2.2.2
  have hcount : ∀ a, G.edges.count (.inr a) = T.leaves.count a := by
    intro a
    rw [← Multiset.count_filter_of_pos (p := isLeafE P) (isLeafE_inr P a), hfil,
      Multiset.count_filter_of_pos (isLeafE_inr P a), ← count_toP_leaves G0 hwf0 hbody, hG0]
  refine ⟨G, hwfG, by rw [hhead, ← hG0, label_toP], hcount, hE, hgood, ?_⟩
  -- the number of leaf edges is the number of leaves
  have : ∀ x ∈ G.edges, isLeafE P x → ∃ a, x = .inr a := by
    intro x hx hl
    cases x with
    | inl e => exact absurd hl (hE _ hx).2.2.2.2.2
    | inr a => exact ⟨a, rfl⟩
  unfold nl
  rw [← Multiset.coe_card, ← Multiset.map_id (Multiset.filter (isLeafE P) G.edges)]
  have hmap : (G.edges.filter (isLeafE P)) = (↑T.leaves : Multiset Fact).map Sum.inr := by
    ext x
    cases x with
    | inl e =>
      rw [Multiset.count_eq_zero.2, Multiset.count_eq_zero.2]
      · simp
      · intro h
        obtain ⟨a, ha⟩ := (Multiset.mem_filter.1 h) |> fun h => this _ h.1 h.2
        cases ha
    | inr a =>
      rw [Multiset.count_filter_of_pos (isLeafE_inr P a), hcount,
        Multiset.count_map_eq_count' _ _ Sum.inr_injective, Multiset.coe_count]
  rw [Multiset.map_id, hmap, Multiset.card_map]

/-! ### Lists over a finite set -/

def listsOver (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (S ×ˢ listsOver S n).image (fun p => p.1 :: p.2)

theorem mem_listsOver {S : Finset ℕ} : ∀ {n : ℕ} {l : List ℕ},
    l.length = n → (∀ v ∈ l, v ∈ S) → l ∈ listsOver S n
  | 0, [], _, _ => by simp [listsOver]
  | n + 1, a :: l, hl, hS => by
    simp only [listsOver, Finset.mem_image, Finset.mem_product, Prod.exists]
    exact ⟨a, l, ⟨hS a (List.mem_cons_self ..), mem_listsOver (by simpa using hl)
      fun v hv => hS v (List.mem_cons_of_mem _ hv)⟩, rfl⟩

theorem card_listsOver (S : Finset ℕ) : ∀ n, (listsOver S n).card ≤ S.card ^ n
  | 0 => by simp [listsOver]
  | n + 1 => by
    simp only [listsOver]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (card_listsOver S n)

/-- The constants of a database. -/
def domS (D : List Fact) : Finset ℕ := (D.flatMap (·.args)).toFinset

theorem mem_domS {D : List Fact} {c : ℕ} (h : inDom D c) : c ∈ domS D := by
  obtain ⟨f, hf, hc⟩ := h
  simp only [domS, List.mem_toFinset, List.mem_flatMap]
  exact ⟨f, hf, hc⟩

/-- The candidate rule instances (without counts). -/
def keys (P : Program) (D : List Fact) : Finset (ℕ × List ℕ) :=
  Finset.range P.length ×ˢ listsOver (insert 0 (domS D)) (maxVar P + 1)

/-- The candidate node labels. -/
def labels (P : Program) (D : List Fact) : Finset Fact :=
  (keys P D).image (fun k => headOf P (k.1, (k.2, 0))) ∪ D.toFinset

theorem key_mem {P : Program} {D : List Fact} {e : Entry} (h : EProp P D (.inl e)) :
    (e.1, e.2.1) ∈ keys P D := by
  obtain ⟨hi, -, hlen, hv, -⟩ := h
  refine Finset.mem_product.2 ⟨Finset.mem_range.2 hi, mem_listsOver hlen fun v hvl => ?_⟩
  rcases hv v hvl with rfl | hv
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_domS hv)

theorem hd_mem_labels {P : Program} {D : List Fact} {x : Edge} (h : EProp P D x) :
    hd P x ∈ labels P D := by
  cases x with
  | inl e =>
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, key_mem h, ?_⟩)
    obtain ⟨-, h0, -⟩ := h
    obtain ⟨i, hs, c⟩ := e
    simp only at h0
    subst h0
    rfl
  | inr β => exact Finset.mem_union_right _ (List.mem_toFinset.2 h)

theorem _root_.Proof.Forest.GTree.IsSub.edge_mem {ε : Type} {u G : GTree ε} (h : IsSub u G) : u.edge ∈ G.edges := by
  refine Multiset.mem_of_le h.edges_le ?_
  cases u; simp

/-- **Size of the normalized tree.** -/
theorem card_edges_bound {P : Program} {D : List Fact} {G : GTree Edge}
    (hwf : WF (hd P) (kd P) G) (hgood : Good (hd P) (isLeafE P) G)
    (hE : ∀ x ∈ G.edges, EProp P D x) :
    G.edges.card ≤ nl (isLeafE P) G *
      ((labels P D).card * (nl (isLeafE P) G + 1) + 1) := by
  have h := card_edges_le (p := isLeafE P) (fun x hx => hx) G hwf hgood
    (labels P D ×ˢ Finset.range (nl (isLeafE P) G + 1)) (fun u hu => by
      refine Finset.mem_product.2 ⟨hd_mem_labels (hE _ hu.edge_mem), ?_⟩
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (nl_le_of_sub hu)))
  rwa [Finset.card_product, Finset.card_range] at h

theorem sum_map_ite_eq' {β : Type} [DecidableEq β] (l : List β) (a : β) (f : β → ℕ) :
    (l.map (fun x => if a = x then f x else 0)).sum = l.count a * f a := by
  rw [← sum_map_ite_eq]
  congr 1
  exact List.map_congr_left fun x _ => by
    by_cases h : x = a
    · simp [h]
    · simp [h, Ne.symm h]

theorem sum_map_ite_eq_nodup {β : Type} [DecidableEq β] {l : List β} (hl : l.Nodup) (a : β)
    (f : β → ℕ) : (l.map (fun x => if x = a then f x else 0)).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    by_cases h : b = a
    · subst h
      have : (l.map (fun x => if x = b then f x else 0)).sum = 0 := by
        rw [ih hl, if_neg hb]
      simp [this]
    · simp [h, ih hl, Ne.symm h]

/-! ### The certificate -/

def psi (M : Multiset Edge) (e : Entry) : Entry := (e.1, (e.2.1, M.count (.inl e)))

def phi (M : Multiset Edge) : Edge → Edge
  | .inl e => .inl (psi M e)
  | .inr β => .inr β

theorem headOf_cnt (P : Program) (i : ℕ) (hs : List ℕ) (c c' : ℕ) :
    headOf P (i, (hs, c)) = headOf P (i, (hs, c')) := rfl

theorem bodyOf_cnt (P : Program) (i : ℕ) (hs : List ℕ) (c c' : ℕ) :
    bodyOf P (i, (hs, c)) = bodyOf P (i, (hs, c')) := rfl

theorem hd_phi (P : Program) (M : Multiset Edge) (x : Edge) : hd P (phi M x) = hd P x := by
  cases x <;> rfl

theorem kd_phi (P : Program) (M : Multiset Edge) (x : Edge) : kd P (phi M x) = kd P x := by
  cases x <;> rfl

/-- The rule instances of a multiset of edges. -/
noncomputable def entriesOf (M : Multiset Edge) : List Entry := M.toFinset.toList.filterMap (fun x => x.getLeft?)

theorem mem_entriesOf {M : Multiset Edge} {e : Entry} : e ∈ entriesOf M ↔ Sum.inl e ∈ M := by
  simp [entriesOf]

theorem nodup_entriesOf (M : Multiset Edge) : (entriesOf M).Nodup := by
  refine (Finset.nodup_toList _).filterMap ?_
  intro x y e hx hy
  cases x <;> cases y <;> simp_all

theorem Mlist_eq_map {P : Program} {bag : List (Fact × ℕ)} {M : Multiset Edge} {O : List Entry}
    (hO : O.Nodup) (hOM : ∀ e, e ∈ O ↔ Sum.inl e ∈ M)
    (hinr : ∀ β, M.count (.inr β) = if β ∈ bag.map Prod.fst then bagMu bag β else 0) :
    (↑(Mlist bag (O.map (psi M))) : Multiset Edge) = M.map (phi M) := by
  have h1 : (↑((O.map (psi M)).flatMap (fun e => List.replicate e.2.2 (Sum.inl e : Edge))) :
      Multiset Edge) = (M.filter (fun x => x.isLeft)).map (phi M) := by
    have : (O.map (psi M)).flatMap (fun e => List.replicate e.2.2 (Sum.inl e : Edge)) =
        (O.flatMap (fun e => List.replicate (M.count (.inl e)) (Sum.inl e : Edge))).map
          (phi M) := by
      simp only [List.flatMap_map, List.map_flatMap, List.map_replicate]
      rfl
    rw [this, ← Multiset.map_coe]
    congr 1
    ext x
    rw [Multiset.coe_count]
    simp only [List.count_flatMap]
    cases x with
    | inl e =>
      rw [Multiset.count_filter_of_pos (by rfl)]
      simp only [Function.comp_def, List.count_replicate, beq_iff_eq, Sum.inl.injEq]
      rw [sum_map_ite_eq_nodup hO e]
      by_cases he : e ∈ O
      · rw [if_pos he]
      · rw [if_neg he, eq_comm, Multiset.count_eq_zero]
        exact fun h => he ((hOM e).2 h)
    | inr β =>
      rw [Multiset.count_filter_of_neg (by simp)]
      simp [Function.comp_def, List.count_replicate]
  have h2 : (↑((bagFacts bag).flatMap
      (fun β => List.replicate (bagMu bag β) (Sum.inr β : Edge))) :
      Multiset Edge) = (M.filter (fun x => ¬ x.isLeft)).map (phi M) := by
    have hid : (M.filter (fun x => ¬ x.isLeft)).map (phi M) = M.filter (fun x => ¬ x.isLeft) := by
      conv_rhs => rw [← Multiset.map_id (M.filter _)]
      refine Multiset.map_congr rfl fun x hx => ?_
      cases x with
      | inl e => simp at hx
      | inr β => rfl
    rw [hid]
    ext x
    rw [Multiset.coe_count]
    cases x with
    | inl e =>
      rw [Multiset.count_filter_of_neg (by simp)]
      simp [List.count_flatMap, Function.comp_def, List.count_replicate]
    | inr β =>
      rw [Multiset.count_filter_of_pos (by simp), hinr β]
      have := count_Mlist_inr bag [] β
      simp only [Mlist, List.flatMap_nil, List.nil_append] at this
      convert this
  rw [Mlist, ← Multiset.coe_add, h1, h2, ← Multiset.map_add, Multiset.filter_add_not]

theorem subperm_sum_le {l l' : List ℕ} (h : l.Subperm l') : l.sum ≤ l'.sum := by
  obtain ⟨l0, hp, hs⟩ := h
  rw [← hp.sum_eq]
  exact hs.sum_le_sum (fun _ _ => Nat.zero_le _)

theorem leaves_length_le {T : PTree} {bag : List (Fact × ℕ)}
    (h1 : ∀ α k, (α, k) ∈ bag → T.leaves.count α = k)
    (h2 : ∀ α, (∀ k, (α, k) ∉ bag) → T.leaves.count α = 0) :
    T.leaves.length ≤ (bag.map Prod.snd).sum := by
  rw [← List.sum_map_count_dedup_eq_length]
  have hsub : (T.leaves.dedup.map fun α => (α, T.leaves.count α)) ⊆ bag := by
    intro q hq
    obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hq
    by_contra hn
    have hpos := List.count_pos_iff.2 (List.mem_dedup.1 hα)
    by_cases hk : ∃ k, (α, k) ∈ bag
    · obtain ⟨k, hk⟩ := hk
      rw [h1 α k hk] at hn
      exact hn hk
    · push Not at hk
      rw [h2 α hk] at hpos
      omega
  have hnd : (T.leaves.dedup.map fun α => (α, T.leaves.count α)).Nodup :=
    (List.nodup_dedup _).map fun _ _ h => congrArg Prod.fst h
  obtain ⟨l0, hp, hs⟩ := List.subperm_of_subset hnd hsub
  have := (hs.map Prod.snd).sum_le_sum (fun _ _ => Nat.zero_le _)
  rw [(hp.map Prod.snd).sum_eq, List.map_map] at this
  exact this

/-- **Completeness of the check**, with the bounds needed for the certificate length. -/
theorem complete {P : Program} {R : Pred} (hwf : ∀ σ ∈ P, σ.WellFormed) {I : Instance}
    (hval : validInput P R I = true) {T : PTree} (hT : IsProofTree P I.db T)
    (hl : T.label = ⟨R, I.tuple⟩) (h1 : ∀ α k, (α, k) ∈ I.bag → T.leaves.count α = k)
    (h2 : ∀ α, (∀ k, (α, k) ∉ I.bag) → T.leaves.count α = 0) :
    ∃ C : List Entry, check P R (I, C) = true ∧ C.length ≤ (keys P I.db).card ∧
      ∀ c ∈ C, c.1 < P.length ∧ c.2.1.length = maxVar P + 1 ∧
        (∀ v ∈ c.2.1, v = 0 ∨ inDom I.db v) ∧
        c.2.2 ≤ (I.bag.map Prod.snd).sum *
          ((labels P I.db).card * ((I.bag.map Prod.snd).sum + 1) + 1) := by
  have hvalI := validInput_iff.1 hval
  obtain ⟨G, hGwf, hGhead, hGcount, hGE, hgood, hGnl⟩ := exists_good_gtree hwf hT
  set M := G.edges with hM
  set root : Fact := ⟨R, I.tuple⟩
  have hbalM := wf_balance G hGwf
  rw [hGhead, hl] at hbalM
  -- the rule instances, ordered
  set L := entriesOf M
  have hLreach : ∀ e ∈ L, Reach (headOf P) (bodyOf P) (↑L : Multiset Entry) {root} (headOf P e) := by
    have key : ∀ a, Reach (hd P) (kd P) M {hd P G.edge} a →
        Reach (headOf P) (bodyOf P) (↑L : Multiset Entry) {root} a := by
      intro a ha
      induction ha with
      | base h => rw [Multiset.mem_singleton, hGhead, hl] at h; exact .base (by simp [h])
      | @step y a hy _ ha ih =>
        cases y with
        | inl e => exact .step (Multiset.mem_coe.2 (mem_entriesOf.2 hy)) ih ha
        | inr β => simp [kd] at ha
    intro e he
    exact key _ (wf_reach G hGwf (.inl e) (mem_entriesOf.1 he))
  obtain ⟨O, hOL, hOord⟩ := exists_ordered (nodup_entriesOf M) hLreach
  have hOM : ∀ e, e ∈ O ↔ Sum.inl e ∈ M := fun e => hOL.mem_iff.trans mem_entriesOf
  have hOnd : O.Nodup := hOL.nodup_iff.2 (nodup_entriesOf M)
  have hinr : ∀ β, M.count (.inr β) = if β ∈ I.bag.map Prod.fst then bagMu I.bag β else 0 := by
    intro β
    rw [hGcount]
    split_ifs with hβ
    · obtain ⟨⟨β', k⟩, hk, rfl⟩ := List.mem_map.1 hβ
      rw [h1 _ k hk, bagMu_eq hk hvalI.2.2.2.2]
    · exact h2 β fun k hk => hβ (List.mem_map.2 ⟨_, hk, rfl⟩)
  set C := O.map (psi M)
  have hMl := Mlist_eq_map (P := P) hOnd hOM hinr
  -- balance
  have hout : ∀ a, outDeg P I C a = inDeg P R I C a := by
    intro a
    have e1 := count_map_hd P I.bag C a
    have e2 := count_flatMap_kd P I.bag C a
    have m1 : ((Mlist I.bag C).map (hd P)).count a = (M.map (hd P)).count a := by
      rw [← Multiset.coe_count, ← Multiset.map_coe, hMl, Multiset.map_map]
      congr 2
      funext x; exact hd_phi P M x
    have m2 : ((Mlist I.bag C).flatMap (kd P)).count a =
        (M.bind fun x => ↑(kd P x)).count a := by
      rw [← Multiset.coe_count, ← Multiset.coe_bind, hMl, Multiset.bind_map]
      congr 2
      funext x; rw [kd_phi]
    unfold outDeg inDeg
    rw [← e1, ← e2, m1, m2, hbalM, Multiset.count_add, Multiset.count_singleton]
    rw [← hM] at *
    (try split_ifs) <;> omega
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true]
    refine ⟨⟨⟨hval, ?_⟩, ?_⟩, ?_⟩
    · -- valid entries
      refine List.all_eq_true.2 fun c hc => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      have hem := (hOM e).1 he
      obtain ⟨hi, -, -, -, hdom, -⟩ := hGE _ hem
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        List.all_eq_true, inDomB_iff]
      refine ⟨⟨hi, ?_⟩, fun c hc => hdom c (by rwa [psi, ← headOf_cnt] at hc)⟩
      exact (Multiset.count_pos.2 hem).ne'
    · -- ordered
      refine List.all_eq_true.2 fun ci hci => ?_
      rw [List.mem_zipIdx_iff_getElem?] at hci
      obtain ⟨hi, hci⟩ := List.getElem?_eq_some_iff.1 hci
      have hiO : ci.2 < O.length := by simpa [C] using hi
      have hc : ci.1 = psi M O[ci.2] := by rw [← hci]; simp [C]
      simp only [ordStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      rw [hc]
      rcases hOord ci.2 hiO with h | ⟨g, hg, hin⟩
      · exact Or.inl (by rw [psi, ← headOf_cnt]; exact h)
      · refine Or.inr ⟨psi M g, ?_, ?_⟩
        · simp only [C, ← List.map_take]; exact List.mem_map_of_mem hg
        · rw [psi, ← headOf_cnt, psi, ← bodyOf_cnt]; exact hin
    · -- balanced
      exact List.all_eq_true.2 fun a _ => decide_eq_true (hout a)
  · -- number of entries
    have hlen : C.length = L.length := by rw [List.length_map]; exact hOL.length_eq
    rw [hlen]
    have hinj : (L.map fun e => (e.1, e.2.1)).Nodup := by
      refine (nodup_entriesOf M).map_on fun e he e' he' h => ?_
      have h0 := (hGE _ (mem_entriesOf.1 he)).2.1
      have h0' := (hGE _ (mem_entriesOf.1 he')).2.1
      obtain ⟨i, hs, c⟩ := e
      obtain ⟨i', hs', c'⟩ := e'
      simp only [Prod.mk.injEq] at h h0 h0' ⊢
      exact ⟨h.1, h.2, h0.trans h0'.symm⟩
    rw [← List.length_map (f := fun e : Entry => (e.1, e.2.1)), ← List.toFinset_card_of_nodup hinj]
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
    exact key_mem (hGE _ (mem_entriesOf.1 he))
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hi, -, hlen, hv, -⟩ := hGE _ ((hOM e).1 he)
    refine ⟨hi, hlen, hv, ?_⟩
    have hN := leaves_length_le h1 h2
    have hcard := card_edges_bound hGwf hgood hGE
    rw [hGnl] at hcard
    calc M.count (.inl e) ≤ M.card := Multiset.count_le_card _ _
      _ ≤ _ := hcard
      _ ≤ _ := by gcongr

end Proof.Mem
