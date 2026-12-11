import Proof.HardDefs

open Cslib.Complexity Problem

namespace ProofAux

def pathF (y : ℕ) : Fact := ⟨0, [y]⟩
def markF (k : ℕ) : Fact := ⟨1, [k]⟩
def asg (l : List ℕ) (n : ℕ) : ℕ := l.getD n 0

section Fwd
variable (G : Graph) (U : List ℕ)

def eIdx (x y : ℕ) : ℕ := G.edges.idxOf (x, y)

def EF (i : ℕ) : Fact :=
  edgeF G.edges.length (G.edges.getD i (0, 0)).1 (G.edges.getD i (0, 0)).2 i

def markTree : ℕ → PTree
  | 0 => .node (markF 1) [.node firstF []]
  | i + 1 => .node (markF (i + 2))
      (if i ∈ U then [.node (EF G i) [], markTree i]
        else [.node (EF G i) [], .node (EF G i) [], markTree i])

def pathTree : List ℕ → ℕ → PTree
  | [], _ => .node firstF []
  | [x], y => .node (pathF y)
      [.node (EF G (eIdx G x y)) [], markTree G U G.edges.length, .node (nodeF x) []]
  | x :: x' :: xs, y => .node (pathF y)
      [.node (EF G (eIdx G x y)) [], pathTree (x' :: xs) x, .node (nodeF x) []]

/-- The database of the reduction. -/
abbrev DB : Finset Fact := (dbList G).toFinset

variable {G}

theorem EF_eq {x y : ℕ} (h : (x, y) ∈ G.edges) :
    EF G (eIdx G x y) = edgeF G.edges.length x y (eIdx G x y) := by
  have hl : eIdx G x y < G.edges.length := List.idxOf_lt_length_iff.2 h
  have : G.edges.getD (eIdx G x y) (0, 0) = (x, y) := by
    rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_idxOf hl
  simp only [EF, this]

theorem EF_mem_db {i : ℕ} (hi : i < G.edges.length) : EF G i ∈ DB G := by
  simp only [DB, List.mem_toFinset, dbList, List.mem_cons, List.mem_append]
  right; right
  simp only [edgeFacts, List.mem_map]
  refine ⟨(G.edges[i], i), ?_, ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
  · simp [EF, List.getElem?_eq_getElem hi]

theorem nodeF_mem_db {v : ℕ} (hv : v ∈ G.vertices) : nodeF v ∈ DB G := by
  simp only [DB, List.mem_toFinset, dbList, List.mem_cons, List.mem_append, nodeFacts,
    List.mem_map]
  exact Or.inr (Or.inl ⟨v, hv, rfl⟩)

theorem firstF_mem_db : firstF ∈ DB G := by simp [DB, dbList]

theorem inDom_of_mem {α : Fact} (hα : α ∈ DB G) {c : ℕ} (hc : c ∈ α.args) : InDom (DB G) c :=
  ⟨α, hα, hc⟩

theorem occurs_hamProg {p : ℕ} (hp : p ≤ 4) : OccursIn hamProg p := by
  unfold OccursIn
  interval_cases p <;> decide

theorem inBase_of_mem_db {α : Fact} (hα : α ∈ DB G) (hp : α.pred ≤ 4)
    (hl : α.args.length = hamAr α.pred) : InBase hamQ (DB G) α :=
  ⟨occurs_hamProg hp, hl, fun _ hc => inDom_of_mem hα hc⟩

theorem EF_inBase {i : ℕ} (hi : i < G.edges.length) : InBase hamQ (DB G) (EF G i) :=
  inBase_of_mem_db (EF_mem_db hi) (by simp [EF, edgeF]) (by simp [EF, edgeF, hamAr])

theorem nodeF_inBase {v : ℕ} (hv : v ∈ G.vertices) : InBase hamQ (DB G) (nodeF v) :=
  inBase_of_mem_db (nodeF_mem_db hv) (by simp [nodeF]) (by simp [nodeF, hamAr])

theorem firstF_inBase : InBase hamQ (DB G) firstF :=
  inBase_of_mem_db firstF_mem_db (by simp [firstF]) (by simp [firstF, hamAr])

theorem pathF_inBase {v : ℕ} (hv : v ∈ G.vertices) : InBase hamQ (DB G) (pathF v) :=
  ⟨occurs_hamProg (by simp [pathF]), by simp [pathF, hamQ, hamAr], fun c hc => by
    simp only [pathF, List.mem_singleton] at hc
    subst hc; exact inDom_of_mem (nodeF_mem_db hv) (by simp [nodeF])⟩

theorem markF_inBase {k : ℕ} (hk : k = 1 ∨ ∃ i < G.edges.length, k = i + 2) :
    InBase hamQ (DB G) (markF k) :=
  ⟨occurs_hamProg (by simp [markF]), by simp [markF, hamQ, hamAr], fun c hc => by
    simp only [markF, List.mem_singleton] at hc
    subst hc
    rcases hk with rfl | ⟨i, hi, rfl⟩
    · exact inDom_of_mem firstF_mem_db (by simp [firstF])
    · exact inDom_of_mem (EF_mem_db hi) (by simp [EF, edgeF])⟩

variable (G)

theorem label_markTree : ∀ i, (markTree G U i).label = markF (i + 1)
  | 0 => rfl
  | i + 1 => rfl

theorem label_pathTree : ∀ (xs : List ℕ) (y : ℕ), xs ≠ [] → (pathTree G U xs y).label = pathF y
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | _ :: _ :: _, _, _ => rfl

variable {G}

theorem markTree_proof : ∀ i, i ≤ G.edges.length → IsProofTree hamQ (DB G) (markTree G U i)
  | 0, _ => by
    refine .step _ _ σ5 (asg [1]) (markF_inBase (Or.inl rfl)) (by simp) (by simp [hamQ, hamProg])
      rfl rfl ?_
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact .leaf _ firstF_inBase firstF_mem_db
  | i + 1, hi => by
    have hi' : i < G.edges.length := by omega
    have ih := markTree_proof i (by omega)
    have hmark : markF (i + 2) = Atom.inst (asg [i + 1, i + 2, 0, (G.edges.getD i (0, 0)).1,
        (G.edges.getD i (0, 0)).2, G.edges.length + 1]) σ3.head := rfl
    have hleaf := IsProofTree.leaf (Q := hamQ) _ (EF_inBase hi') (EF_mem_db hi')
    unfold markTree
    split_ifs
    · refine .step _ _ σ3 _ (markF_inBase (Or.inr ⟨i, hi', rfl⟩)) (by simp)
        (by simp [hamQ, hamProg]) hmark ?_ ?_
      · simp only [List.map, label_node, label_markTree]; rfl
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> assumption
    · refine .step _ _ σ4 _ (markF_inBase (Or.inr ⟨i, hi', rfl⟩)) (by simp)
        (by simp [hamQ, hamProg]) hmark ?_ ?_
      · simp only [List.map, label_node, label_markTree]; rfl
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> assumption

theorem pathTree_proof : ∀ (xs : List ℕ) (y : ℕ), xs ≠ [] →
    List.IsChain (fun a b => (b, a) ∈ G.edges) (y :: xs) →
    (∀ x ∈ xs, x ∈ G.vertices) → y ∈ G.vertices →
    IsProofTree hamQ (DB G) (pathTree G U xs y)
  | [], _, h, _, _, _ => absurd rfl h
  | [x], y, _, hc, hxs, hy => by
    rw [List.isChain_cons_cons] at hc
    have he := hc.1
    have hl : eIdx G x y < G.edges.length := List.idxOf_lt_length_iff.2 he
    have hx := hxs x (by simp)
    refine .step _ _ σ2 (asg [x, y, G.edges.length + 1, eIdx G x y + 1, eIdx G x y + 2])
      (pathF_inBase hy) (by simp) (by simp [hamQ, hamProg]) rfl ?_ ?_
    · simp only [List.map, label_node, label_markTree, EF_eq he]; rfl
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact .leaf _ (EF_inBase hl) (EF_mem_db hl)
      · exact markTree_proof U _ le_rfl
      · exact .leaf _ (nodeF_inBase hx) (nodeF_mem_db hx)
  | x :: x' :: xs, y, _, hc, hxs, hy => by
    rw [List.isChain_cons_cons] at hc
    have he := hc.1
    have hl : eIdx G x y < G.edges.length := List.idxOf_lt_length_iff.2 he
    have hx := hxs x (by simp)
    have ih := pathTree_proof (x' :: xs) x (by simp) hc.2
      (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hx
    refine .step _ _ σ1 (asg [x, y, 0, eIdx G x y + 1, eIdx G x y + 2, G.edges.length + 1])
      (pathF_inBase hy) (by simp) (by simp [hamQ, hamProg]) rfl ?_ ?_
    · simp only [List.map, label_node, label_pathTree G U (x' :: xs) x (by simp), EF_eq he]; rfl
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact .leaf _ (EF_inBase hl) (EF_mem_db hl)
      · exact ih
      · exact .leaf _ (nodeF_inBase hx) (nodeF_mem_db hx)


variable (G)

theorem labels_markTree {b : Fact} : ∀ i, LabelOccurs b (markTree G U i) →
    2 ≤ b.pred ∨ ∃ k ≤ i + 1, b = markF k
  | 0, h => by
    rcases labelOccurs_node.1 h with rfl | ⟨c, hc, h⟩
    · exact Or.inr ⟨1, le_rfl, rfl⟩
    · simp only [List.mem_singleton] at hc; subst hc
      rw [labelOccurs_leaf h]; left; simp [firstF]
  | i + 1, h => by
    have hE : ∀ c, c = PTree.node (EF G i) [] → LabelOccurs b c → 2 ≤ b.pred := by
      rintro c rfl h; rw [labelOccurs_leaf h]; simp [EF, edgeF]
    have hrec : LabelOccurs b (markTree G U i) → 2 ≤ b.pred ∨ ∃ k ≤ i + 1 + 1, b = markF k := by
      intro h
      rcases labels_markTree i h with h | ⟨k, hk, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, rfl⟩
    unfold markTree at h
    rcases labelOccurs_node.1 h with rfl | ⟨c, hc, h⟩
    · exact Or.inr ⟨i + 2, le_rfl, rfl⟩
    · split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | rfl
        · exact Or.inl (hE c hc h)
        · exact hrec h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | rfl
        · exact Or.inl (hE c hc h)
        · exact Or.inl (hE c hc h)
        · exact hrec h

theorem nonRec_markTree : ∀ i, NonRecursive (markTree G U i)
  | 0 => by
    refine .mk _ _ ?_ ?_
    · intro c hc h
      simp only [List.mem_singleton] at hc; subst hc
      have := labelOccurs_leaf h; simp [markF, firstF] at this
    · intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      exact nonRecursive_leaf _
  | i + 1 => by
    have hE : ¬ LabelOccurs (markF (i + 2)) (PTree.node (EF G i) []) := by
      intro h; have := labelOccurs_leaf h; simp [markF, EF, edgeF] at this
    have hrec : ¬ LabelOccurs (markF (i + 2)) (markTree G U i) := by
      intro h
      rcases labels_markTree G U i h with h | ⟨k, hk, hk'⟩
      · simp [markF] at h
      · simp only [markF, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hk'; omega
    unfold markTree
    split_ifs
    · refine .mk _ _ ?_ ?_
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hE
        · exact hrec
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact nonRecursive_leaf _
        · exact nonRec_markTree i
    · refine .mk _ _ ?_ ?_
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact hE
        · exact hE
        · exact hrec
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact nonRecursive_leaf _
        · exact nonRecursive_leaf _
        · exact nonRec_markTree i

theorem labels_pathTree {b : Fact} : ∀ (xs : List ℕ) (y : ℕ), xs ≠ [] →
    LabelOccurs b (pathTree G U xs y) →
    b.pred ≠ 0 ∨ b = pathF y ∨ ∃ x ∈ xs.dropLast, b = pathF x
  | [], _, h, _ => absurd rfl h
  | [x], y, _, h => by
    rcases labelOccurs_node.1 h with rfl | ⟨c, hc, h⟩
    · exact Or.inr (Or.inl rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · rw [labelOccurs_leaf h]; left; simp [EF, edgeF]
      · rcases labels_markTree G U _ h with h | ⟨k, _, rfl⟩
        · left; omega
        · left; simp [markF]
      · rw [labelOccurs_leaf h]; left; simp [nodeF]
  | x :: x' :: xs, y, _, h => by
    rcases labelOccurs_node.1 h with rfl | ⟨c, hc, h⟩
    · exact Or.inr (Or.inl rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · rw [labelOccurs_leaf h]; left; simp [EF, edgeF]
      · rcases labels_pathTree (x' :: xs) x (by simp) h with h | rfl | ⟨z, hz, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨x, by simp, rfl⟩)
        · refine Or.inr (Or.inr ⟨z, ?_, rfl⟩)
          rw [List.dropLast_cons₂]; exact List.mem_cons_of_mem _ hz
      · rw [labelOccurs_leaf h]; left; simp [nodeF]


theorem nonRec_pathTree : ∀ (xs : List ℕ) (y : ℕ), xs ≠ [] → (y :: xs.dropLast).Nodup →
    NonRecursive (pathTree G U xs y)
  | [], _, h, _ => absurd rfl h
  | [x], y, _, _ => by
    refine .mk _ _ ?_ ?_
    · intro c hc h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · have := labelOccurs_leaf h; simp [pathF, EF, edgeF] at this
      · rcases labels_markTree G U _ h with h | ⟨k, _, hk⟩
        · simp [pathF] at h
        · simp [pathF, markF] at hk
      · have := labelOccurs_leaf h; simp [pathF, nodeF] at this
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact nonRecursive_leaf _
      · exact nonRec_markTree G U _
      · exact nonRecursive_leaf _
  | x :: x' :: xs, y, _, hnd => by
    rw [List.dropLast_cons₂] at hnd
    have hnd' : (x :: (x' :: xs).dropLast).Nodup := (List.nodup_cons.1 hnd).2
    refine .mk _ _ ?_ ?_
    · intro c hc h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · have := labelOccurs_leaf h; simp [pathF, EF, edgeF] at this
      · rcases labels_pathTree G U (x' :: xs) x (by simp) h with h | h | ⟨z, hz, hz'⟩
        · simp [pathF] at h
        · simp only [pathF, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at h
          subst h; simp at hnd
        · simp only [pathF, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hz'
          subst hz'
          exact (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ hz)
      · have := labelOccurs_leaf h; simp [pathF, nodeF] at this
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact nonRecursive_leaf _
      · exact nonRec_pathTree (x' :: xs) x (by simp) hnd'
      · exact nonRecursive_leaf _

def markLeaves : ℕ → List Fact
  | 0 => [firstF]
  | i + 1 => (if i ∈ U then [EF G i] else [EF G i, EF G i]) ++ markLeaves i

theorem leaves_markTree : ∀ i, (markTree G U i).leaves = markLeaves G U i
  | 0 => by simp [markTree, markLeaves]
  | i + 1 => by
    unfold markTree markLeaves
    split_ifs <;> simp [leaves_markTree i]

def pathIdx : List ℕ → ℕ → List ℕ
  | [], _ => []
  | [x], y => [eIdx G x y]
  | x :: x' :: xs, y => eIdx G x y :: pathIdx (x' :: xs) x

theorem leaves_pathTree : ∀ (xs : List ℕ) (y : ℕ), xs ≠ [] →
    (pathTree G U xs y).leaves.Perm
      ((pathIdx G xs y).map (EF G) ++ xs.map nodeF ++ markLeaves G U G.edges.length)
  | [], _, h => absurd rfl h
  | [x], y, _ => by
    simp only [pathTree, leaves_cons, List.flatMap_cons, leaves_nil, List.flatMap_nil,
      List.append_nil, pathIdx, List.map_cons, List.map_nil, leaves_markTree]
    simp only [List.singleton_append, List.cons_append, List.nil_append, List.perm_cons]
    exact List.perm_append_comm
  | x :: x' :: xs, y, _ => by
    have ih := leaves_pathTree (x' :: xs) x (by simp)
    simp only [pathTree, leaves_cons, List.flatMap_cons, leaves_nil, List.flatMap_nil,
      List.append_nil, pathIdx, List.map_cons]
    refine List.perm_iff_count.2 fun a => ?_
    have := List.perm_iff_count.1 ih a
    simp only [List.count_append, List.count_cons, List.map_cons, List.count_nil] at this ⊢
    omega


variable {G U}

theorem EF_inj {i j : ℕ} (h : EF G i = EF G j) : i = j := by
  simp only [EF, edgeF, Fact.mk.injEq, List.cons.injEq] at h
  omega

theorem EF_ne_firstF (i : ℕ) : EF G i ≠ firstF := by simp [EF, edgeF, firstF]
theorem EF_ne_nodeF (i v : ℕ) : EF G i ≠ nodeF v := by simp [EF, edgeF, nodeF]
theorem nodeF_ne_firstF (v : ℕ) : nodeF v ≠ firstF := by simp [nodeF, firstF]
theorem nodeF_inj : Function.Injective nodeF := fun a b h => by simpa [nodeF] using h

theorem mem_markLeaves {α : Fact} : ∀ {i}, α ∈ markLeaves G U i → α = firstF ∨ ∃ j < i, α = EF G j
  | 0, h => by simp [markLeaves] at h; exact Or.inl h
  | i + 1, h => by
    unfold markLeaves at h
    rw [List.mem_append] at h
    rcases h with h | h
    · split_ifs at h <;> simp at h <;> exact Or.inr ⟨i, by omega, h⟩
    · rcases mem_markLeaves h with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩

theorem count_markLeaves_firstF : ∀ i, (markLeaves G U i).count firstF = 1
  | 0 => by simp [markLeaves]
  | i + 1 => by
    unfold markLeaves
    rw [List.count_append, count_markLeaves_firstF i]
    split_ifs <;> simp [List.count_cons, EF_ne_firstF]

theorem count_markLeaves_nodeF (i v : ℕ) : (markLeaves G U i).count (nodeF v) = 0 := by
  rw [List.count_eq_zero]
  intro h
  rcases mem_markLeaves h with h | ⟨j, _, h⟩
  · exact nodeF_ne_firstF v h
  · exact EF_ne_nodeF j v h.symm

theorem count_markLeaves_EF (j : ℕ) : ∀ i, (markLeaves G U i).count (EF G j) =
    if j < i then (if j ∈ U then 1 else 2) else 0
  | 0 => by simp [markLeaves, List.count_singleton, (EF_ne_firstF j).symm]
  | i + 1 => by
    unfold markLeaves
    rw [List.count_append, count_markLeaves_EF j i]
    by_cases hji : j = i
    · subst hji
      split_ifs <;> simp_all [List.count_cons]
    · have hne : EF G i ≠ EF G j := fun h => hji (EF_inj h).symm
      have h1 : List.count (EF G j) (if i ∈ U then [EF G i] else [EF G i, EF G i]) = 0 := by
        split_ifs <;> simp [List.count_cons, hne]
      rw [h1, zero_add]
      rcases Nat.lt_or_ge j i with h | h
      · simp [h, show j < i + 1 by omega]
      · simp [show ¬ j < i by omega, show ¬ j < i + 1 by omega]


theorem mem_pathIdx : ∀ {xs : List ℕ} {y j : ℕ}, List.IsChain (fun a b => (b, a) ∈ G.edges) (y :: xs) → j ∈ pathIdx G xs y →
    ∃ a ∈ xs, ∃ b, (a, b) ∈ G.edges ∧ j = eIdx G a b
  | [], _, _, _, h => by simp [pathIdx] at h
  | [x], y, j, hc, h => by
    simp only [pathIdx, List.mem_singleton] at h
    rw [List.isChain_cons_cons] at hc
    exact ⟨x, by simp, y, hc.1, h⟩
  | x :: x' :: xs, y, j, hc, h => by
    simp only [pathIdx, List.mem_cons] at h
    rw [List.isChain_cons_cons] at hc
    rcases h with h | h
    · exact ⟨x, by simp, y, hc.1, h⟩
    · obtain ⟨a, ha, b, hab, rfl⟩ := mem_pathIdx hc.2 h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, hab, rfl⟩

theorem pathIdx_lt {xs : List ℕ} {y j : ℕ} (hc : List.IsChain (fun a b => (b, a) ∈ G.edges) (y :: xs)) (h : j ∈ pathIdx G xs y) :
    j < G.edges.length := by
  obtain ⟨a, _, b, hab, rfl⟩ := mem_pathIdx hc h
  exact List.idxOf_lt_length_iff.2 hab

theorem nodup_pathIdx : ∀ {xs : List ℕ} {y : ℕ}, xs.Nodup → List.IsChain (fun a b => (b, a) ∈ G.edges) (y :: xs) →
    (pathIdx G xs y).Nodup
  | [], _, _, _ => by simp [pathIdx]
  | [x], y, _, _ => by simp [pathIdx]
  | x :: x' :: xs, y, hnd, hc => by
    simp only [pathIdx]
    have hc' := List.isChain_cons_cons.1 hc
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, nodup_pathIdx (List.nodup_cons.1 hnd).2 hc'.2⟩
    obtain ⟨a, ha, b, hab, heq⟩ := mem_pathIdx hc'.2 h
    have := (List.idxOf_inj hc'.1).1 heq
    simp only [Prod.mk.injEq] at this
    rw [this.1] at hnd
    exact (List.nodup_cons.1 hnd).1 ha

end Fwd

end ProofAux
