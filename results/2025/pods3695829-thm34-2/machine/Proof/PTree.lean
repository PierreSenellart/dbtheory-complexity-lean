import Problem

/-!
# Inductive proof trees and their conversion to `LabeledTree`
-/

namespace WM
open Problem

/-- A finite tree labeled with facts; children indexed by `Fin n`. -/
inductive PTree
  | node (f : Fact) (n : ℕ) (cs : Fin n → PTree)

namespace PTree

def label : PTree → Fact
  | node f _ _ => f

def nch : PTree → ℕ
  | node _ n _ => n

/-- The subtree at an address (a path of child indices from the root). -/
def get : PTree → List ℕ → Option PTree
  | t, [] => some t
  | node _ n cs, i :: p => if h : i < n then get (cs ⟨i, h⟩) p else none

@[simp] theorem get_nil (t : PTree) : get t [] = some t := by cases t <;> rfl

theorem get_cons (f : Fact) (n : ℕ) (cs : Fin n → PTree) (i : ℕ) (p : List ℕ) :
    get (node f n cs) (i :: p) = if h : i < n then get (cs ⟨i, h⟩) p else none := rfl

theorem get_append : ∀ (t : PTree) (p q : List ℕ), get t (p ++ q) = (get t p).bind (get · q)
  | t, [], q => by simp
  | node f n cs, i :: p, q => by
    rw [List.cons_append, get_cons, get_cons]
    split_ifs with h
    · exact get_append _ p q
    · rfl

/-- The finite set of valid addresses. -/
def addrs : PTree → Finset (List ℕ)
  | node _ n cs => insert [] (Finset.univ.biUnion fun i : Fin n => (addrs (cs i)).image (i.val :: ·))

theorem mem_addrs : ∀ {t : PTree} {p : List ℕ}, p ∈ addrs t ↔ (get t p).isSome
  | node f n cs, [] => by simp [addrs]
  | node f n cs, i :: p => by
    simp only [addrs, Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, List.cons.injEq, true_and, false_or, get_cons]
    constructor
    · rintro ⟨j, q, hq, rfl, rfl⟩
      simp only [j.isLt, dite_true]
      exact mem_addrs.mp hq
    · intro h
      split_ifs at h with hi
      · exact ⟨⟨i, hi⟩, p, mem_addrs.mpr h, rfl, rfl⟩
      · simp at h

theorem get_isSome_of_prefix {t : PTree} {p q : List ℕ} (hpq : p <+: q) (hq : (get t q).isSome) :
    (get t p).isSome := by
  obtain ⟨r, rfl⟩ := hpq
  rw [get_append] at hq
  cases h : get t p with
  | none => simp [h] at hq
  | some s => simp

/-- Label at an address, with a default. -/
def labelAt (t : PTree) (p : List ℕ) : Fact :=
  match get t p with
  | some s => s.label
  | none => ⟨⟨0, 0⟩, []⟩

theorem labelAt_of_get {t s : PTree} {p : List ℕ} (h : get t p = some s) :
    labelAt t p = s.label := by
  simp [labelAt, h]

/-- Number of children at an address. -/
def nchAt (t : PTree) (p : List ℕ) : ℕ :=
  match get t p with
  | some s => s.nch
  | none => 0

theorem nchAt_of_get {t s : PTree} {p : List ℕ} (h : get t p = some s) :
    nchAt t p = s.nch := by
  simp [nchAt, h]

theorem get_snoc_isSome {t : PTree} {p : List ℕ} {i : ℕ} :
    (get t (p ++ [i])).isSome ↔ (get t p).isSome ∧ i < nchAt t p := by
  rw [get_append]
  cases h : get t p with
  | none => simp
  | some s =>
    obtain ⟨f, n, cs⟩ := s
    simp only [Option.bind_some, Option.isSome_some, true_and, nchAt_of_get h, nch, get_cons,
      get_nil]
    split_ifs with hi <;> simp [hi]

/-- The child of `s` at index `i`. -/
theorem get_snoc_of_get {t s : PTree} {p : List ℕ} (h : get t p = some s) (i : ℕ) :
    get t (p ++ [i]) = get s [i] := by
  rw [get_append, h]; rfl

/-! ### Conversion to `LabeledTree` -/

abbrev Addr (t : PTree) := {p : List ℕ // p ∈ addrs t}

noncomputable def E (t : PTree) : Fin (Fintype.card (Addr t)) ≃ Addr t :=
  (Fintype.equivFin (Addr t)).symm

theorem nil_mem (t : PTree) : [] ∈ addrs t := mem_addrs.mpr (by simp)

theorem dropLast_mem {t : PTree} {p : List ℕ} (h : p ∈ addrs t) : p.dropLast ∈ addrs t :=
  mem_addrs.mpr (get_isSome_of_prefix (List.dropLast_prefix p) (mem_addrs.mp h))

noncomputable def toLT (t : PTree) : LabeledTree where
  size := Fintype.card (Addr t)
  root := (E t).symm ⟨[], nil_mem t⟩
  parent k := if ((E t) k).val = [] then none
    else some ((E t).symm ⟨((E t) k).val.dropLast, dropLast_mem ((E t) k).2⟩)
  label k := labelAt t ((E t) k).val

variable {t : PTree}

/-- The address of a node of `toLT t`. -/
noncomputable def addr (t : PTree) (k : Fin (toLT t).size) : List ℕ := ((E t) k).val

theorem addr_mem (k : Fin (toLT t).size) : addr t k ∈ addrs t := ((E t) k).2

theorem addr_injective : Function.Injective (addr t) := fun a b h =>
  (E t).injective (Subtype.ext h)

/-- The node at a valid address. -/
noncomputable def nodeOf (t : PTree) (p : List ℕ) (hp : p ∈ addrs t) : Fin (toLT t).size :=
  (E t).symm ⟨p, hp⟩

@[simp] theorem addr_nodeOf {p : List ℕ} (hp : p ∈ addrs t) : addr t (nodeOf t p hp) = p := by
  simp [addr, nodeOf]

theorem nodeOf_addr (k : Fin (toLT t).size) : nodeOf t (addr t k) (addr_mem k) = k := by
  simp only [addr, nodeOf]; exact (E t).symm_apply_apply k

theorem exists_node {p : List ℕ} (hp : p ∈ addrs t) : ∃ k, addr t k = p :=
  ⟨nodeOf t p hp, addr_nodeOf hp⟩

@[simp] theorem toLT_label (k : Fin (toLT t).size) : (toLT t).label k = labelAt t (addr t k) := rfl

theorem addr_root : addr t (toLT t).root = [] := by
  simp [addr, toLT]

theorem parent_eq (k : Fin (toLT t).size) :
    (toLT t).parent k = if addr t k = [] then none
      else some (nodeOf t (addr t k).dropLast (dropLast_mem (addr_mem k))) := rfl

theorem edge_iff {u w : Fin (toLT t).size} :
    (toLT t).Edge u w ↔ addr t w ≠ [] ∧ (addr t w).dropLast = addr t u := by
  simp only [LabeledTree.Edge, parent_eq]
  split_ifs with h
  · simp [h]
  · simp only [Option.some.injEq, ne_eq, h, not_false_eq_true, true_and]
    constructor
    · rintro rfl; simp
    · intro e
      apply addr_injective
      simp [e]

theorem edge_iff' {u w : Fin (toLT t).size} :
    (toLT t).Edge u w ↔ ∃ i, addr t w = addr t u ++ [i] := by
  rw [edge_iff]
  constructor
  · rintro ⟨hne, hd⟩
    exact ⟨(addr t w).getLast hne, by rw [← hd, List.dropLast_append_getLast]⟩
  · rintro ⟨i, hi⟩
    rw [hi]
    simp

theorem isTree : (toLT t).IsTree := by
  refine ⟨?_, ?_, fun k => (addr t k).length, ?_⟩
  · rw [parent_eq]; simp [addr_root]
  · intro v hv
    rw [parent_eq] at hv
    split_ifs at hv with h
    · apply addr_injective; rw [h, addr_root]
  · intro v p hv
    have : (toLT t).Edge p v := hv
    rw [edge_iff] at this
    obtain ⟨hne, hd⟩ := this
    show (addr t p).length < (addr t v).length
    rw [← hd, List.length_dropLast]
    have := List.length_pos_iff.mpr hne
    omega

theorem inSubtree_iff {v w : Fin (toLT t).size} :
    (toLT t).InSubtree v w ↔ addr t v <+: addr t w := by
  constructor
  · intro h
    induction h with
    | refl => exact List.prefix_refl _
    | tail _ he ih =>
      obtain ⟨i, hi⟩ := edge_iff'.mp he
      rw [hi]
      exact ih.trans (List.prefix_append _ _)
  · intro h
    -- induction on the length of `addr w`
    suffices ∀ m (w : Fin (toLT t).size), (addr t w).length = m → addr t v <+: addr t w →
        (toLT t).InSubtree v w from this _ w rfl h
    intro m
    induction m with
    | zero =>
      intro w hw hp
      have h0 : addr t w = [] := List.eq_nil_of_length_eq_zero hw
      have : addr t v = [] := by rw [h0] at hp; exact List.prefix_nil.mp hp
      have : v = w := addr_injective (by rw [h0, this])
      subst this; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro w hw hp
      by_cases heq : addr t v = addr t w
      · have := addr_injective heq; subst this; exact Relation.ReflTransGen.refl
      · have hne : addr t w ≠ [] := by intro h; rw [h] at hw; simp at hw
        obtain ⟨w', hw'⟩ := exists_node (dropLast_mem (addr_mem w))
        have hpre : addr t v <+: addr t w' := by
          rw [hw']
          obtain ⟨r, hr⟩ := hp
          have hr' : r ≠ [] := by rintro rfl; simp at hr; exact heq hr
          rw [← hr, List.dropLast_append_of_ne_nil hr']
          exact List.prefix_append _ _
        refine Relation.ReflTransGen.tail (ih w' (by rw [hw', List.length_dropLast, hw]; rfl)
          hpre) ?_
        rw [edge_iff]; exact ⟨hne, hw'.symm⟩

theorem transGen_iff {v w : Fin (toLT t).size} :
    Relation.TransGen (toLT t).Edge v w ↔ addr t v <+: addr t w ∧ addr t v ≠ addr t w := by
  constructor
  · intro h
    obtain ⟨u, hvu, huw⟩ := Relation.TransGen.tail'_iff.mp h
    have h1 := inSubtree_iff.mp hvu
    obtain ⟨i, hi⟩ := edge_iff'.mp huw
    refine ⟨by rw [hi]; exact h1.trans (List.prefix_append _ _), fun he => ?_⟩
    have := h1.length_le
    rw [he, hi] at this
    simp at this
  · rintro ⟨hp, hne⟩
    have hne' : addr t w ≠ [] := by
      intro h; rw [h] at hp hne; exact hne (List.prefix_nil.mp hp)
    obtain ⟨w', hw'⟩ := exists_node (dropLast_mem (addr_mem w))
    have hpre : addr t v <+: addr t w' := by
      rw [hw']
      obtain ⟨r, hr⟩ := hp
      have hr' : r ≠ [] := by rintro rfl; simp at hr; exact hne hr
      rw [← hr, List.dropLast_append_of_ne_nil hr']
      exact List.prefix_append _ _
    exact Relation.TransGen.tail' (inSubtree_iff.mpr hpre) (edge_iff.mpr ⟨hne', hw'.symm⟩)

theorem get_addr_isSome (k : Fin (toLT t).size) : (get t (addr t k)).isSome :=
  mem_addrs.mp (addr_mem k)

/-- The subtree at a node. -/
noncomputable def sub (t : PTree) (k : Fin (toLT t).size) : PTree :=
  (get t (addr t k)).get (get_addr_isSome k)

theorem get_addr (k : Fin (toLT t).size) : get t (addr t k) = some (sub t k) := by
  simp [sub]

theorem label_eq (k : Fin (toLT t).size) : (toLT t).label k = (sub t k).label := by
  rw [toLT_label, labelAt_of_get (get_addr k)]

theorem child_mem {k : Fin (toLT t).size} {i : ℕ} (hi : i < (sub t k).nch) :
    addr t k ++ [i] ∈ addrs t := by
  rw [mem_addrs, get_snoc_isSome, nchAt_of_get (get_addr k)]
  exact ⟨get_addr_isSome k, hi⟩

theorem edge_iff_child {u w : Fin (toLT t).size} :
    (toLT t).Edge u w ↔ ∃ i, i < (sub t u).nch ∧ addr t w = addr t u ++ [i] := by
  rw [edge_iff']
  constructor
  · rintro ⟨i, hi⟩
    have := get_addr_isSome w
    rw [hi, get_snoc_isSome, nchAt_of_get (get_addr u)] at this
    exact ⟨i, this.2, hi⟩
  · rintro ⟨i, -, hi⟩; exact ⟨i, hi⟩

theorem isLeaf_iff {v : Fin (toLT t).size} : (toLT t).IsLeaf v ↔ (sub t v).nch = 0 := by
  constructor
  · intro h
    by_contra hne
    have hm := child_mem (k := v) (i := 0) (by omega)
    obtain ⟨w, hw⟩ := exists_node hm
    exact h w (edge_iff_child.mpr ⟨0, by omega, hw⟩)
  · intro h w hw
    obtain ⟨i, hi, -⟩ := edge_iff_child.mp hw
    omega

/-- The child subtree. -/
theorem sub_child {u w : Fin (toLT t).size} {i : ℕ} (hw : addr t w = addr t u ++ [i]) :
    get (sub t u) [i] = some (sub t w) := by
  rw [← get_snoc_of_get (get_addr u), ← hw, get_addr]

theorem get_single {f : Fact} {n : ℕ} {cs : Fin n → PTree} {i : ℕ} {s : PTree}
    (h : get (node f n cs) [i] = some s) : ∃ hi : i < n, cs ⟨i, hi⟩ = s := by
  simp only [get_cons, get_nil] at h
  split_ifs at h with hi
  · exact ⟨hi, Option.some.inj h⟩

end PTree

end WM

namespace WM
namespace PTree
open Problem

/-- A valid proof tree w.r.t. `prog` and `D` (Definition 2.1, inductive form). -/
def Valid (prog : Program) (D : Database) : PTree → Prop
  | node f n cs => f ∈ base D prog ∧ (n = 0 → f ∈ D) ∧
      (0 < n → ∃ σ ∈ prog, ∃ h : Var → Const, ∃ hn : σ.body.length = n,
        f = σ.head.subst h ∧ ∀ i : Fin n, (cs i).label = (σ.body.get (i.cast hn.symm)).subst h) ∧
      ∀ i, Valid prog D (cs i)

variable {prog : Program} {D : Database}

theorem Valid.get : ∀ {t : PTree} {p : List ℕ} {s : PTree}, Valid prog D t → get t p = some s →
    Valid prog D s
  | t, [], s, ht, h => by simp at h; exact h ▸ ht
  | node f n cs, i :: p, s, ht, h => by
    rw [get_cons] at h
    split_ifs at h with hi
    exact Valid.get (ht.2.2.2 _) h

/-- Non-recursiveness for `PTree`s. -/
def NRp (t : PTree) : Prop :=
  ∀ p q s s', q ≠ [] → get t p = some s → get s q = some s' → s.label ≠ s'.label

/-- Unambiguity for `PTree`s: equal labels give equal subtrees. -/
def UNp (t : PTree) : Prop :=
  ∀ p p' s s', get t p = some s → get t p' = some s' → s.label = s'.label → s = s'

/-- Leaf labels. -/
def Supp (t : PTree) : Set Fact := {f | ∃ p s, get t p = some s ∧ s.nch = 0 ∧ s.label = f}

variable {t : PTree}

theorem support_toLT : (toLT t).support = Supp t := by
  ext f
  simp only [LabeledTree.support, Set.mem_setOf_eq, Supp]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨addr t v, sub t v, get_addr v, isLeaf_iff.mp hv, (label_eq v).symm⟩
  · rintro ⟨p, s, hp, hs, rfl⟩
    have hm : p ∈ addrs t := mem_addrs.mpr (by simp [hp])
    obtain ⟨v, rfl⟩ := exists_node hm
    have : sub t v = s := by have := get_addr v; rw [hp] at this; exact (Option.some.inj this).symm
    exact ⟨v, isLeaf_iff.mpr (this ▸ hs), by rw [label_eq, this]⟩

theorem isProofTree (hv : Valid prog D t) {α : Fact} (hα : t.label = α) :
    (toLT t).IsProofTree prog D α := by
  have hsub : ∀ k, Valid prog D (sub t k) := fun k => hv.get (get_addr k)
  refine ⟨isTree, fun v => ?_, ?_, fun v hv' => ?_, fun v ⟨u, hu⟩ => ?_⟩
  · rw [label_eq]
    rcases hs : sub t v with ⟨f, n, cs⟩
    have := hsub v; rw [hs] at this
    exact this.1
  · rw [label_eq]
    have : sub t (toLT t).root = t := by
      have := get_addr (t := t) (toLT t).root
      rw [addr_root, get_nil] at this
      exact (Option.some.inj this).symm
    rw [this, hα]
  · rw [label_eq]
    have hl := isLeaf_iff.mp hv'
    rcases hs : sub t v with ⟨f, n, cs⟩
    have := hsub v; rw [hs] at this
    rw [hs] at hl
    exact this.2.1 hl
  · obtain ⟨i, hi, hiu⟩ := edge_iff_child.mp hu
    rcases hs : sub t v with ⟨f, n, cs⟩
    have hval := hsub v; rw [hs] at hval
    have hn : 0 < n := by rw [hs] at hi; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    obtain ⟨σ, hσ, h, hlen, hf, hlab⟩ := hval.2.2.1 hn
    have hnch : (sub t v).nch = n := by rw [hs]; rfl
    have hmem : ∀ j : Fin σ.body.length, addr t v ++ [j.val] ∈ addrs t := fun j =>
      child_mem (by rw [hnch]; omega)
    let toF : Fin σ.body.length → {u // (toLT t).Edge v u} := fun j =>
      ⟨nodeOf t _ (hmem j), edge_iff'.mpr ⟨j, by simp⟩⟩
    have hinv : ∀ u : {u // (toLT t).Edge v u}, ∃ j : Fin σ.body.length,
        addr t u.1 = addr t v ++ [j.val] := by
      intro u
      obtain ⟨j, hj, hju⟩ := edge_iff_child.mp u.2
      exact ⟨⟨j, by omega⟩, hju⟩
    have hinj : Function.Injective toF := by
      intro a b hab
      have := congrArg (fun x : {u // (toLT t).Edge v u} => addr t x.1) hab
      simp only [toF, addr_nodeOf, List.append_cancel_left_eq, List.cons.injEq, and_true] at this
      exact Fin.ext this
    have hsurj : Function.Surjective toF := by
      intro u
      obtain ⟨j, hj⟩ := hinv u
      refine ⟨j, Subtype.ext ?_⟩
      apply addr_injective
      simp [toF, hj]
    refine ⟨σ, hσ, h, Equiv.ofBijective toF ⟨hinj, hsurj⟩, ?_, fun j => ?_⟩
    · rw [label_eq, hs]; exact hf
    · show (toLT t).label (toF j).1 = _
      rw [label_eq]
      have hc := sub_child (t := t) (u := v) (w := nodeOf t _ (hmem j)) (i := j.val) (by simp)
      rw [hs] at hc
      obtain ⟨hi', hcs⟩ := get_single hc
      rw [← hcs, hlab ⟨j.val, hi'⟩]
      rfl

theorem nonRecursive (h : NRp t) : (toLT t).NonRecursive := by
  intro v u hvu
  obtain ⟨hp, hne⟩ := transGen_iff.mp hvu
  obtain ⟨q, hq⟩ := hp
  have hq0 : q ≠ [] := by rintro rfl; simp at hq; exact hne hq
  rw [label_eq, label_eq]
  have := get_addr u
  rw [← hq, get_append, get_addr v] at this
  exact h _ q _ _ hq0 (get_addr v) this

/-- Shifting a subtree of `v` to the corresponding node below `u`, when the subtrees agree. -/
theorem shift_mem {v u w : Fin (toLT t).size} (hvu : sub t v = sub t u)
    (hw : addr t v <+: addr t w) :
    addr t u ++ (addr t w).drop (addr t v).length ∈ addrs t := by
  obtain ⟨q, hq⟩ := hw
  rw [mem_addrs, get_append, get_addr u, ← hvu]
  have := get_addr w
  rw [← hq, get_append, get_addr v] at this
  simp [← hq, this]

noncomputable def shiftFun {v u : Fin (toLT t).size} (hvu : sub t v = sub t u) :
    {w // (toLT t).InSubtree v w} → {w // (toLT t).InSubtree u w} := fun w =>
  ⟨nodeOf t _ (shift_mem hvu (inSubtree_iff.mp w.2)),
    inSubtree_iff.mpr (by simp)⟩

theorem addr_shiftFun {v u : Fin (toLT t).size} (hvu : sub t v = sub t u)
    (w : {w // (toLT t).InSubtree v w}) :
    addr t (shiftFun hvu w).1 = addr t u ++ (addr t w.1).drop (addr t v).length := by
  simp [shiftFun]

theorem get_shift {v u w : Fin (toLT t).size} (hvu : sub t v = sub t u)
    (hw : addr t v <+: addr t w) :
    get t (addr t u ++ (addr t w).drop (addr t v).length) = get t (addr t w) := by
  obtain ⟨q, hq⟩ := hw
  rw [get_append, get_addr u, ← hvu, ← hq, get_append, get_addr v]
  simp

theorem unambiguous (h : UNp t) : (toLT t).Unambiguous := by
  intro v u hl
  rw [label_eq, label_eq] at hl
  have hvu : sub t v = sub t u := h _ _ _ _ (get_addr v) (get_addr u) hl
  have linv : ∀ (v u : Fin (toLT t).size) (hvu : sub t v = sub t u),
      Function.LeftInverse (shiftFun hvu.symm) (shiftFun hvu) := by
    intro v u hvu w
    apply Subtype.ext
    apply addr_injective
    rw [addr_shiftFun, addr_shiftFun]
    obtain ⟨q, hq⟩ := inSubtree_iff.mp w.2
    simp [← hq]
  refine ⟨⟨shiftFun hvu, shiftFun hvu.symm, linv v u hvu, linv u v hvu.symm⟩, fun w => ?_,
    fun a b => ?_⟩
  · simp only [Equiv.coe_fn_mk, toLT_label, labelAt, addr_shiftFun]
    rw [get_shift hvu (inSubtree_iff.mp w.2)]
  · simp only [Equiv.coe_fn_mk, edge_iff']
    rw [addr_shiftFun, addr_shiftFun]
    obtain ⟨qa, hqa⟩ := inSubtree_iff.mp a.2
    obtain ⟨qb, hqb⟩ := inSubtree_iff.mp b.2
    rw [← hqa, ← hqb]
    simp
