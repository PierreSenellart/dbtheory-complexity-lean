import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Hierarchy

/-!
# Schedulability as a problem on finite structures

Theorem 10 of Baccaert, Vandevoort, Ketsman, "Bounding the Makespan of Transaction
Schedules" (ICDT 2026): Schedulability is NP-complete.

An instance `(T, k)` of `Problem.Instance` is encoded as a finite structure of the
vocabulary `Spec.L` with four sorts of elements:

* one element per transaction of `T`;
* one element per operation of `T`, attached to its transaction (`inTxn`), ordered
  inside its transaction (`prec`), and marked when it is a write (`write`);
* one element per bit position of the object names, the object name of each operation
  being written in binary through `bit`;
* a marked set (`bound`) whose cardinality is the bound `k`, capped at the size of the
  instance.

See `Spec.NOTES.md` for the description of the encoding and of the choices made.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ### The vocabulary -/

/-- The relational vocabulary of encoded Schedulability instances. -/
fo_language L with sc where
  /-- `txn t`: `t` is a transaction. -/
  txn : 1
  /-- `op o`: `o` is an operation. -/
  op : 1
  /-- `pos b`: `b` is a bit position of object names. -/
  pos : 1
  /-- `bound c`: `c` belongs to the marked set whose cardinality is the bound `k`. -/
  bound : 1
  /-- `inTxn o t`: the operation `o` belongs to the transaction `t`. -/
  inTxn : 2
  /-- `prec o o'`: the operation `o` comes strictly before the operation `o'` in their
  transaction. -/
  prec : 2
  /-- `write o`: the operation `o` is a write (operations not marked are reads). -/
  write : 1
  /-- `bit o b`: the bit at position `b` of the name of the object of the operation `o`
  is `1`. -/
  bit : 2

fo_predicates Spec.L sc

/-! ### Schedulability over an abstract frame

The semantics of Schedulability only uses: which elements are operations, which
operations are in the same transaction, the order of the operations inside a
transaction, which operations are writes, which operations are on the same object, and
the bound. A `Frame` bundles these; `Frame.Holds` is Schedulability read on a frame,
clause by clause as in `Problem.IsYes`. -/

/-- The data Schedulability is about, over a type `α` of candidate operations. -/
structure Frame (α : Type) where
  /-- Being an operation. -/
  op : α → Prop
  /-- Two operations are in the same transaction. -/
  sameTxn : α → α → Prop
  /-- The first operation comes strictly before the second in their transaction. -/
  prec : α → α → Prop
  /-- Being a write operation (other operations are reads). -/
  write : α → Prop
  /-- Two operations are on the same object. -/
  sameObj : α → α → Prop
  /-- The bound `k` on the makespan. -/
  bound : ℕ

namespace Frame

variable {α : Type} (F : Frame α)

/-- Conflicting operations: from different transactions, on the same object, at least
one of them a write. -/
def Conflict (x y : α) : Prop :=
  F.op x ∧ F.op y ∧ ¬ F.sameTxn x y ∧ F.sameObj x y ∧ (F.write x ∨ F.write y)

/-- Each transaction reads each object at most once and writes each object at most
once: two different operations of one transaction, of the same type, are on different
objects. -/
def RWOnce : Prop :=
  ∀ x y, F.op x → F.op y → x ≠ y → F.sameTxn x y → (F.write x ↔ F.write y) →
    ¬ F.sameObj x y

/-- A schedule: the order inside transactions is preserved strictly, and conflicting
operations are executed at different times. -/
def IsSched (s : α → ℕ) : Prop :=
  (∀ x y, F.op x → F.op y → F.prec x y → s x < s y) ∧
  (∀ x y, F.Conflict x y → s x < s y ∨ s y < s x)

/-- A serial schedule: a schedule with no concurrent operations that is
non-interleaving. -/
def IsSerial (s : α → ℕ) : Prop :=
  F.IsSched s ∧
  (∀ x y, F.op x → F.op y → x ≠ y → s x < s y ∨ s y < s x) ∧
  (∀ x x' y, F.op x → F.op x' → F.op y → F.sameTxn x x' → x ≠ x' → ¬ F.sameTxn y x →
      s x < s x' → ¬ (s x < s y ∧ s y < s x'))

/-- `y` depends on `x` in the schedule `s`. -/
def Depends (s : α → ℕ) (x y : α) : Prop :=
  F.Conflict x y ∧ s x < s y

/-- Conflict equivalence of two schedules. -/
def ConflictEquiv (s s' : α → ℕ) : Prop :=
  ∀ x y, F.Conflict x y → (F.Depends s x y ↔ F.Depends s' x y)

/-- Schedulability on a frame: each transaction reads and writes each object at most
once, and some conflict-serializable schedule finishes every operation by time
`bound` (the time of each operation plus one is at most the bound). -/
def Holds : Prop :=
  F.RWOnce ∧ ∃ s : α → ℕ, F.IsSched s ∧ (∃ s' : α → ℕ, F.IsSerial s' ∧ F.ConflictEquiv s s') ∧
    ∀ x, F.op x → s x + 1 ≤ F.bound

end Frame

/-! ### The problem on structures -/

section Structures

variable {M : Type} [Spec.L.Structure M]

/-- Two elements are attached to a common transaction element. -/
def SameTxn (x y : M) : Prop := ∃ t, SCInTxn x t ∧ SCInTxn y t

/-- Two elements have the same bits set, i.e. name the same object. -/
def SameObj (x y : M) : Prop := ∀ b, SCBit x b ↔ SCBit y b

variable (M) in
/-- The frame read off an `L`-structure: the bound is the cardinality of the marked
set `bound`. -/
noncomputable def structFrame : Frame M where
  op := SCOp
  sameTxn := SameTxn
  prec := SCPrec
  write := SCWrite
  sameObj := SameObj
  bound := Nat.card {c : M // SCBound c}

end Structures

/-! ### Transport of `Frame.Holds` -/

namespace Frame

variable {α β : Type}

theorem holds_of_pull {F : Frame α} {G : Frame β} (f : {x // F.op x} → β)
    (hop : ∀ x, G.op (f x)) (hinj : Function.Injective f)
    (htxn : ∀ x y, F.sameTxn x.1 y.1 ↔ G.sameTxn (f x) (f y))
    (hprec : ∀ x y, F.prec x.1 y.1 ↔ G.prec (f x) (f y))
    (hw : ∀ x, F.write x.1 ↔ G.write (f x))
    (hobj : ∀ x y, F.sameObj x.1 y.1 ↔ G.sameObj (f x) (f y))
    (hb : F.bound = G.bound) : G.Holds → F.Holds := by
  classical
  rintro ⟨hrw, s, ⟨hs1, hs2⟩, ⟨s3, ⟨⟨h31, h32⟩, h3c, h3n⟩, hce⟩, hspan⟩
  let pull : (β → ℕ) → α → ℕ := fun t x => if h : F.op x then t (f ⟨x, h⟩) else 0
  have hp : ∀ t x (h : F.op x), pull t x = t (f ⟨x, h⟩) := fun t x h => by simp [pull, h]
  have hne : ∀ x y (hx : F.op x) (hy : F.op y), x ≠ y → f ⟨x, hx⟩ ≠ f ⟨y, hy⟩ :=
    fun x y hx hy h e => h (congrArg Subtype.val (hinj e))
  have hconf : ∀ x y (hx : F.op x) (hy : F.op y),
      F.Conflict x y ↔ G.Conflict (f ⟨x, hx⟩) (f ⟨y, hy⟩) := by
    intro x y hx hy
    exact ⟨fun ⟨_, _, a, b, c⟩ => ⟨hop _, hop _, mt (htxn ⟨x, hx⟩ ⟨y, hy⟩).2 a,
        (hobj ⟨x, hx⟩ ⟨y, hy⟩).1 b, c.imp (hw ⟨x, hx⟩).1 (hw ⟨y, hy⟩).1⟩,
      fun ⟨_, _, a, b, c⟩ => ⟨hx, hy, mt (htxn ⟨x, hx⟩ ⟨y, hy⟩).1 a,
        (hobj ⟨x, hx⟩ ⟨y, hy⟩).2 b, c.imp (hw ⟨x, hx⟩).2 (hw ⟨y, hy⟩).2⟩⟩
  refine ⟨?_, pull s, ⟨?_, ?_⟩, ⟨pull s3, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y hx hy hxy hsame hwr hob
    exact hrw _ _ (hop _) (hop _) (hne x y hx hy hxy) ((htxn ⟨x, hx⟩ ⟨y, hy⟩).1 hsame)
      ((hw ⟨x, hx⟩).symm.trans (hwr.trans (hw ⟨y, hy⟩))) ((hobj ⟨x, hx⟩ ⟨y, hy⟩).1 hob)
  · intro x y hx hy h
    rw [hp s x hx, hp s y hy]
    exact hs1 _ _ (hop _) (hop _) ((hprec ⟨x, hx⟩ ⟨y, hy⟩).1 h)
  · intro x y hc
    have hx := hc.1
    have hy := hc.2.1
    rw [hp s x hx, hp s y hy]
    exact hs2 _ _ ((hconf x y hx hy).1 hc)
  · intro x y hx hy h
    rw [hp s3 x hx, hp s3 y hy]
    exact h31 _ _ (hop _) (hop _) ((hprec ⟨x, hx⟩ ⟨y, hy⟩).1 h)
  · intro x y hc
    have hx := hc.1
    have hy := hc.2.1
    rw [hp s3 x hx, hp s3 y hy]
    exact h32 _ _ ((hconf x y hx hy).1 hc)
  · intro x y hx hy hxy
    rw [hp s3 x hx, hp s3 y hy]
    exact h3c _ _ (hop _) (hop _) (hne x y hx hy hxy)
  · intro x x' y hx hx' hy hsame hxx' hny
    rw [hp s3 x hx, hp s3 x' hx', hp s3 y hy]
    exact h3n _ _ _ (hop _) (hop _) (hop _) ((htxn ⟨x, hx⟩ ⟨x', hx'⟩).1 hsame)
      (hne x x' hx hx' hxx') (mt (htxn ⟨y, hy⟩ ⟨x, hx⟩).2 hny)
  · intro x y hc
    have hx := hc.1
    have hy := hc.2.1
    have hc' := (hconf x y hx hy).1 hc
    have h := hce _ _ hc'
    unfold Depends at h ⊢
    rw [hp s x hx, hp s y hy, hp s3 x hx, hp s3 y hy]
    exact ⟨fun ⟨_, hl⟩ => ⟨hc, (h.1 ⟨hc', hl⟩).2⟩, fun ⟨_, hl⟩ => ⟨hc, (h.2 ⟨hc', hl⟩).2⟩⟩
  · intro x hx
    rw [hp s x hx, hb]
    exact hspan _ (hop _)

/-- `Frame.Holds` is the same on two frames whose operations are both indexed by `ι`,
the indexing preserving every predicate of the frames. -/
theorem holds_iff_of_index {ι : Type} {F : Frame α} {G : Frame β}
    (a : ι ≃ {x // F.op x}) (b : ι ≃ {y // G.op y})
    (htxn : ∀ i j, F.sameTxn (a i).1 (a j).1 ↔ G.sameTxn (b i).1 (b j).1)
    (hprec : ∀ i j, F.prec (a i).1 (a j).1 ↔ G.prec (b i).1 (b j).1)
    (hw : ∀ i, F.write (a i).1 ↔ G.write (b i).1)
    (hobj : ∀ i j, F.sameObj (a i).1 (a j).1 ↔ G.sameObj (b i).1 (b j).1)
    (hb : F.bound = G.bound) : F.Holds ↔ G.Holds := by
  constructor
  · refine holds_of_pull (F := G) (G := F) (fun y => (a (b.symm y)).1) (fun y => (a _).2)
      (fun y y' h => b.symm.injective (a.injective (Subtype.ext h))) (fun y y' => ?_)
      (fun y y' => ?_) (fun y => ?_) (fun y y' => ?_) hb.symm
    · have := htxn (b.symm y) (b.symm y')
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    · have := hprec (b.symm y) (b.symm y')
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    · have := hw (b.symm y)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    · have := hobj (b.symm y) (b.symm y')
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
  · refine holds_of_pull (fun x => (b (a.symm x)).1) (fun x => (b _).2)
      (fun x x' h => a.symm.injective (b.injective (Subtype.ext h))) (fun x x' => ?_)
      (fun x x' => ?_) (fun x => ?_) (fun x x' => ?_) hb
    · have := htxn (a.symm x) (a.symm x')
      simp only [Equiv.apply_symm_apply] at this
      exact this
    · have := hprec (a.symm x) (a.symm x')
      simp only [Equiv.apply_symm_apply] at this
      exact this
    · have := hw (a.symm x)
      simp only [Equiv.apply_symm_apply] at this
      exact this
    · have := hobj (a.symm x) (a.symm x')
      simp only [Equiv.apply_symm_apply] at this
      exact this

end Frame

/-! ### Isomorphism invariance and the problem -/

section Iso

variable {M N : Type} [Spec.L.Structure M] [Spec.L.Structure N]

theorem holds_of_iso (e : M ≃[Spec.L] N) :
    (structFrame N).Holds → (structFrame M).Holds := by
  have h1 : ∀ (r : Spec.L.Relations 1) (x : M), RelMap r ![e x] ↔ RelMap r ![x] :=
    fun r x => (relMap_equiv₁ e r x).symm
  have h2 : ∀ (r : Spec.L.Relations 2) (x y : M), RelMap r ![e x, e y] ↔ RelMap r ![x, y] :=
    fun r x y => (relMap_equiv₂ e r x y).symm
  refine Frame.holds_of_pull (G := structFrame N) (fun x => e x.1) (fun x => (h1 scOp x.1).2 x.2)
    (fun x y h => Subtype.ext (e.injective h)) (fun x y => ?_) (fun x y => (h2 scPrec x y).symm)
    (fun x => (h1 scWrite x).symm) (fun x y => ?_) ?_
  · change SameTxn x.1 y.1 ↔ SameTxn (e x.1) (e y.1)
    constructor
    · rintro ⟨t, hx, hy⟩
      exact ⟨e t, (h2 scInTxn _ _).2 hx, (h2 scInTxn _ _).2 hy⟩
    · rintro ⟨t, hx, hy⟩
      refine ⟨e.symm t, (h2 scInTxn _ _).1 ?_, (h2 scInTxn _ _).1 ?_⟩
      · simpa [SCInTxn] using hx
      · simpa [SCInTxn] using hy
  · change SameObj x.1 y.1 ↔ SameObj (e x.1) (e y.1)
    constructor
    · intro h b
      have := h (e.symm b)
      have hx := h2 scBit x.1 (e.symm b)
      have hy := h2 scBit y.1 (e.symm b)
      simp only [Language.Equiv.apply_symm_apply] at hx hy
      exact hx.trans (this.trans hy.symm)
    · intro h b
      exact (h2 scBit x.1 b).symm.trans ((h (e b)).trans (h2 scBit y.1 b))
  · exact Nat.card_congr (e.toEquiv.subtypeEquiv fun c => (h1 scBound c).symm)

end Iso

/-- Schedulability on `L`-structures: every transaction reads and writes each object at
most once (two different operations attached to a common transaction, both writes or
both not, never have the same bits), and there is a conflict-serializable schedule of
the operations under which every operation finishes by time `|bound|`. -/
def problem : DecisionProblem Spec.L where
  Holds := fun M _ => (structFrame M).Holds
  iso_invariant := fun e => ⟨holds_of_iso e.symm, holds_of_iso e⟩

/-! ### The concrete instances as frames -/

section Concrete

open Problem

/-- Whether the operation at position `p` exists and is a write. -/
def writeAt (T : List Transaction) (p : ℕ × ℕ) : Bool :=
  match opAt T p with
  | some o => decide (o.type = OpType.W)
  | none => false

/-- The object of the operation at position `p` (`0` if there is none). -/
def objAt (T : List Transaction) (p : ℕ × ℕ) : ℕ :=
  match opAt T p with
  | some o => o.obj
  | none => 0

/-- The frame of a concrete instance, over operation positions. -/
def concFrame (I : Instance) : Frame (ℕ × ℕ) where
  op := IsOp I.txns
  sameTxn := fun p q => p.1 = q.1
  prec := fun p q => p.1 = q.1 ∧ p.2 < q.2
  write := fun p => writeAt I.txns p = true
  sameObj := fun p q => objAt I.txns p = objAt I.txns q
  bound := I.k

theorem opAt_eq_some {T : List Transaction} {p : ℕ × ℕ} {o : Operation} :
    opAt T p = some o ↔ ∃ (h1 : p.1 < T.length) (h2 : p.2 < T[p.1].length), T[p.1][p.2] = o := by
  simp [opAt, Option.bind_eq_some_iff, List.getElem?_eq_some_iff]

theorem isOp_iff {T : List Transaction} {p : ℕ × ℕ} :
    IsOp T p ↔ ∃ h1 : p.1 < T.length, p.2 < T[p.1].length := by
  unfold IsOp
  rw [Option.isSome_iff_exists]
  simp only [opAt_eq_some]
  constructor
  · rintro ⟨o, h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2, rfl⟩

theorem mem_ops {T : List Transaction} {p : ℕ × ℕ} : p ∈ ops T ↔ IsOp T p := by
  rw [isOp_iff]
  obtain ⟨i, j⟩ := p
  simp only [ops, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', hj', rfl, rfl⟩
    refine ⟨hi', ?_⟩
    simpa [List.getElem?_eq_getElem hi'] using hj'
  · rintro ⟨hi, hj⟩
    exact ⟨i, hi, j, by simpa [List.getElem?_eq_getElem hi] using hj, rfl, rfl⟩

theorem ops_nodup (T : List Transaction) : (ops T).Nodup := by
  unfold ops
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map (fun j j' h => (Prod.mk.inj h).2), ?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_range (n := T.length))
  intro i i' hne
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
  rintro _ ⟨j, -, rfl⟩ ⟨j', -, h⟩
  exact hne (Prod.mk.inj h).1.symm

theorem ops_length (T : List Transaction) : (ops T).length = (T.map List.length).sum := by
  unfold ops
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp at h1
    simp [List.getElem?_eq_getElem h1]

theorem conflicting_iff (I : Instance) (p q : ℕ × ℕ) :
    Conflicting I.txns p q ↔ (concFrame I).Conflict p q := by
  simp only [Conflicting, Frame.Conflict, concFrame, IsOp, writeAt, objAt]
  cases hp : opAt I.txns p <;> cases hq : opAt I.txns q <;> simp [and_comm, and_left_comm]

theorem foldr_max_le_iff (l : List ℕ) (k : ℕ) : l.foldr max 0 ≤ k ↔ ∀ a ∈ l, a ≤ k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem span_le_iff (T : List Transaction) (s : Schedule) (k : ℕ) :
    span T s ≤ k ↔ ∀ p, IsOp T p → s p + 1 ≤ k := by
  unfold span
  rw [foldr_max_le_iff]
  constructor
  · intro h p hp
    exact h _ (List.mem_map.2 ⟨p, mem_ops.2 hp, rfl⟩)
  · intro h a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact h p (mem_ops.1 hp)

theorem opAt_of_lt {T : List Transaction} {i j : ℕ} (hi : i < T.length)
    (hj : j < T[i].length) : opAt T (i, j) = some T[i][j] :=
  opAt_eq_some.2 ⟨hi, hj, rfl⟩

theorem writeAt_of_lt {T : List Transaction} {i j : ℕ} (hi : i < T.length)
    (hj : j < T[i].length) : writeAt T (i, j) = decide (T[i][j].type = OpType.W) := by
  simp [writeAt, opAt_of_lt hi hj]

theorem objAt_of_lt {T : List Transaction} {i j : ℕ} (hi : i < T.length)
    (hj : j < T[i].length) : objAt T (i, j) = T[i][j].obj := by
  simp [objAt, opAt_of_lt hi hj]

theorem operation_eq_iff {o o' : Operation} :
    o = o' ↔ ((o.type = OpType.W ↔ o'.type = OpType.W) ∧ o.obj = o'.obj) := by
  obtain ⟨t, x⟩ := o
  obtain ⟨t', x'⟩ := o'
  cases t <;> cases t' <;> simp

theorem rwOnce_iff (I : Instance) : WellFormed I.txns ↔ (concFrame I).RWOnce := by
  constructor
  · rintro hwf ⟨i, j⟩ ⟨i', j'⟩ hp hq hne (h1 : i = i') hw hobj
    subst h1
    obtain ⟨hi, hj⟩ := isOp_iff.1 hp
    obtain ⟨hi', hj'⟩ := isOp_iff.1 hq
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    have hnd := hwf _ (List.getElem_mem hi)
    apply hjj
    rw [← hnd.getElem_inj_iff (hi := hj) (hj := hj'), operation_eq_iff]
    change writeAt _ _ = true ↔ writeAt _ _ = true at hw
    change objAt _ _ = objAt _ _ at hobj
    rw [writeAt_of_lt hi hj, writeAt_of_lt hi hj', decide_eq_true_iff, decide_eq_true_iff] at hw
    rw [objAt_of_lt hi hj, objAt_of_lt hi hj'] at hobj
    exact ⟨hw, hobj⟩
  · intro hrw t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    rw [List.nodup_iff_injective_get]
    rintro ⟨j, hj⟩ ⟨j', hj'⟩ h
    simp only [List.get_eq_getElem] at h
    by_contra hne
    have hne' : (i, j) ≠ (i, j') := fun e => hne (Fin.ext (Prod.mk.inj e).2)
    refine hrw (i, j) (i, j') (isOp_iff.2 ⟨hi, hj⟩) (isOp_iff.2 ⟨hi, hj'⟩) hne' rfl ?_ ?_
    · change writeAt _ _ = true ↔ writeAt _ _ = true
      rw [writeAt_of_lt hi hj, writeAt_of_lt hi hj', h]
    · change objAt _ _ = objAt _ _
      rw [objAt_of_lt hi hj, objAt_of_lt hi hj', h]

theorem isSchedule_iff (I : Instance) (s : Schedule) :
    IsSchedule I.txns s ↔ (concFrame I).IsSched s := by
  simp only [IsSchedule, Frame.IsSched, conflicting_iff]
  simp only [concFrame, and_imp]

theorem isSerial_iff (I : Instance) (s : Schedule) :
    IsSerial I.txns s ↔ (concFrame I).IsSerial s := by
  simp only [IsSerial, Frame.IsSerial, isSchedule_iff]
  simp only [concFrame]

theorem conflictEquivalent_iff (I : Instance) (s s' : Schedule) :
    ConflictEquivalent I.txns s s' ↔ (concFrame I).ConflictEquiv s s' := by
  simp only [ConflictEquivalent, Frame.ConflictEquiv, Problem.DependsOn, Frame.Depends, conflicting_iff]

theorem isYes_iff (I : Instance) : IsYes I ↔ (concFrame I).Holds := by
  unfold IsYes Frame.Holds ConflictSerializable
  rw [rwOnce_iff]
  refine and_congr Iff.rfl (exists_congr fun s => and_congr (isSchedule_iff I s) ?_)
  refine and_congr (exists_congr fun s' => and_congr (isSerial_iff I s')
    (conflictEquivalent_iff I s s')) (span_le_iff _ _ _)

end Concrete

/-! ### Capping the bound -/

namespace Frame

variable {α : Type} (F : Frame α)

/-- The same frame with another bound. -/
def withBound (b : ℕ) : Frame α := { F with bound := b }

variable {F}

theorem isSched_congr {s r : α → ℕ} (h : ∀ x y, F.op x → F.op y → (r x < r y ↔ s x < s y)) :
    F.IsSched r ↔ F.IsSched s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y hx hy hp => (h x y hx hy).1 (h1 x y hx hy hp), fun x y hc => ?_⟩
    exact (h2 x y hc).imp (h x y hc.1 hc.2.1).1 (h y x hc.2.1 hc.1).1
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y hx hy hp => (h x y hx hy).2 (h1 x y hx hy hp), fun x y hc => ?_⟩
    exact (h2 x y hc).imp (h x y hc.1 hc.2.1).2 (h y x hc.2.1 hc.1).2

theorem conflictEquiv_congr {s r : α → ℕ} (s' : α → ℕ)
    (h : ∀ x y, F.op x → F.op y → (r x < r y ↔ s x < s y)) :
    F.ConflictEquiv r s' ↔ F.ConflictEquiv s s' := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun hc => ?_
  unfold Depends
  rw [h x y hc.1 hc.2.1]

theorem holds_cap (l : List α) (hl : ∀ x, F.op x ↔ x ∈ l) (c : ℕ) (hc : l.length ≤ c) :
    F.Holds ↔ (F.withBound (min F.bound c)).Holds := by
  classical
  constructor
  · rintro ⟨hrw, s, hs, ⟨s3, hs3, hce⟩, hspan⟩
    let A : Finset ℕ := (l.map s).toFinset
    let r : α → ℕ := fun x => (A.filter (· < s x)).card
    have hA : ∀ x, F.op x → s x ∈ A := fun x hx =>
      List.mem_toFinset.2 (List.mem_map.2 ⟨x, (hl x).1 hx, rfl⟩)
    have key : ∀ x y, F.op x → F.op y → (r x < r y ↔ s x < s y) := by
      intro x y hx hy
      constructor
      · intro hr
        by_contra hn
        have hsub : A.filter (· < s y) ⊆ A.filter (· < s x) := by
          intro a ha
          simp only [Finset.mem_filter] at ha ⊢
          exact ⟨ha.1, lt_of_lt_of_le ha.2 (not_lt.1 hn)⟩
        exact absurd (Finset.card_le_card hsub) (not_le.2 hr)
      · intro hlt
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨s x, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            exact ⟨hA x hx, hlt⟩
          · simp
        · intro a ha
          simp only [Finset.mem_filter] at ha ⊢
          exact ⟨ha.1, lt_trans ha.2 hlt⟩
    have hrs : ∀ x, r x ≤ s x := by
      intro x
      calc r x ≤ (Finset.range (s x)).card := by
            apply Finset.card_le_card
            intro a ha
            simp only [Finset.mem_filter] at ha
            exact Finset.mem_range.2 ha.2
        _ = s x := Finset.card_range _
    have hrl : ∀ x, F.op x → r x + 1 ≤ l.length := by
      intro x hx
      have h1 : r x < A.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨s x, hA x hx, by simp⟩
      have h2 : A.card ≤ l.length := (List.toFinset_card_le _).trans (by simp)
      omega
    refine ⟨hrw, r, (isSched_congr key).2 hs, ⟨s3, hs3, (conflictEquiv_congr s3 key).2 hce⟩,
      fun x hx => le_min ((Nat.add_le_add_right (hrs x) 1).trans (hspan x hx)) ?_⟩
    exact (hrl x hx).trans hc
  · rintro ⟨hrw, s, hs, hser, hspan⟩
    exact ⟨hrw, s, hs, hser, fun x hx => (hspan x hx).trans (min_le_left _ _)⟩

end Frame

/-! ### The encoding -/

section Encoding

open Problem

/-- The number of bit positions used to write object names: the largest binary length
of an object name of an operation (`0` when there is no operation). -/
def width (T : List Transaction) : ℕ :=
  (T.flatten.map (fun o => bitLength o.obj)).foldr max 0

/-- The bound `k`, capped at the size of the instance. -/
def cap (I : Instance) : ℕ := min I.k (size I)

/-- The universe of an encoded instance: its transactions, its operations (indexed by
their positions in `Problem.ops`), the bit positions of object names, and the elements
of the marked set carrying the capped bound. -/
abbrev Univ (I : Instance) : Type :=
  Fin I.txns.length ⊕ Fin (ops I.txns).length ⊕ Fin (width I.txns) ⊕ Fin (cap I)

/-- The relations of an encoded instance. The operation with index `m` is the one at
position `(ops I.txns)[m] = (i, j)`, the `j`-th operation of the `i`-th transaction. -/
def encRel (I : Instance) {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Univ I) : Bool :=
  match n, R with
  | _, .txn => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .op => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .pos => match x 0 with
    | .inr (.inr (.inl _)) => true
    | _ => false
  | _, .bound => match x 0 with
    | .inr (.inr (.inr _)) => true
    | _ => false
  | _, .inTxn => match x 0, x 1 with
    | .inr (.inl m), .inl i => decide ((ops I.txns)[m].1 = i.val)
    | _, _ => false
  | _, .prec => match x 0, x 1 with
    | .inr (.inl m), .inr (.inl m') =>
      decide ((ops I.txns)[m].1 = (ops I.txns)[m'].1 ∧ (ops I.txns)[m].2 < (ops I.txns)[m'].2)
    | _, _ => false
  | _, .write => match x 0 with
    | .inr (.inl m) => writeAt I.txns (ops I.txns)[m]
    | _ => false
  | _, .bit => match x 0, x 1 with
    | .inr (.inl m), .inr (.inr (.inl b)) => (objAt I.txns (ops I.txns)[m]).testBit b
    | _, _ => false

theorem foldr_max_le_sum (l : List ℕ) : l.foldr max 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, List.sum_cons]; omega

theorem size_eq (I : Instance) :
    size I = bitLength I.k + I.txns.length + (ops I.txns).length +
      (I.txns.flatten.map (fun o => bitLength o.obj)).sum := by
  rw [size, ops_length]
  have : ∀ T : List Transaction,
      (T.map (fun t => 1 + (t.map (fun o => 1 + bitLength o.obj)).sum)).sum =
        T.length + (T.map List.length).sum + (T.flatten.map (fun o => bitLength o.obj)).sum := by
    intro T
    induction T with
    | nil => simp
    | cons t T ih =>
      have ht : (t.map (fun o => 1 + bitLength o.obj)).sum =
          t.length + (t.map (fun o => bitLength o.obj)).sum := by
        rw [List.sum_map_add]
        simp
      rw [List.map_cons, List.sum_cons, ih, ht, List.flatten_cons, List.map_append,
        List.sum_append, List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [this]
  omega

theorem bitLength_le_width {T : List Transaction} {o : Operation} (ho : o ∈ T.flatten) :
    bitLength o.obj ≤ width T :=
  (foldr_max_le_iff _ _).1 le_rfl _ (List.mem_map.2 ⟨o, ho, rfl⟩)

theorem bitLength_le_succ (n : ℕ) : bitLength n ≤ n + 1 := by
  have := Nat.log_le_self 2 n
  unfold bitLength
  omega

theorem card_univ (I : Instance) :
    Nat.card (Univ I) = I.txns.length + (ops I.txns).length + width I.txns + cap I := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  omega

theorem size_le_univ (I : Instance) : size I ≤ (Nat.card (Univ I) + 1) ^ 2 := by
  rw [card_univ, size_eq]
  have hsum : (I.txns.flatten.map (fun o => bitLength o.obj)).sum ≤
      (ops I.txns).length * width I.txns := by
    have h := List.sum_le_length_nsmul (I.txns.flatten.map (fun o => bitLength o.obj))
      (width I.txns) (fun a ha => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
        exact bitLength_le_width ho)
    rw [List.length_map, List.length_flatten, ← ops_length, smul_eq_mul] at h
    exact h
  have hk : bitLength I.k ≤ cap I + 1 := by
    unfold cap
    rcases le_total I.k (size I) with h | h
    · rw [min_eq_left h]
      exact bitLength_le_succ _
    · rw [min_eq_right h, size_eq]
      omega
  set a := I.txns.length
  set b := (ops I.txns).length
  set w := width I.txns
  set c := cap I
  have hbw : b * w ≤ (a + b + w + c) * (a + b + w + c) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem univ_le_size (I : Instance) : Nat.card (Univ I) ≤ 4 * (size I + 1) := by
  rw [card_univ]
  have hs := size_eq I
  have hw : width I.txns ≤ (I.txns.flatten.map (fun o => bitLength o.obj)).sum :=
    foldr_max_le_sum _
  have hc : cap I ≤ size I := min_le_right _ _
  omega

/-- The encoding of Schedulability instances. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 4) univ_le_size
  le_card := ⟨1, 2, fun I => by simpa using size_le_univ I⟩

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

end Encoding

/-! ### Well-formedness -/

section WellFormed

variable (M : Type) [Spec.L.Structure M]

/-- Well-formed structures: every element is of exactly one sort (transaction,
operation, bit position, element of the bound set); every operation is attached to
exactly one transaction, and only operations are attached, to transactions only; `prec`
relates operations of a common transaction and is a strict total order on the operations
of each transaction; only operations are writes; `bit` relates operations to bit
positions. -/
def WF : Prop :=
  (∀ x : M, SCTxn x ∨ SCOp x ∨ SCPos x ∨ SCBound x) ∧
  (∀ x : M, SCTxn x → ¬ SCOp x ∧ ¬ SCPos x ∧ ¬ SCBound x) ∧
  (∀ x : M, SCOp x → ¬ SCPos x ∧ ¬ SCBound x) ∧
  (∀ x : M, SCPos x → ¬ SCBound x) ∧
  (∀ x t : M, SCInTxn x t → SCOp x ∧ SCTxn t) ∧
  (∀ x : M, SCOp x → ∃ t, SCInTxn x t) ∧
  (∀ x t t' : M, SCInTxn x t → SCInTxn x t' → t = t') ∧
  (∀ x y : M, SCPrec x y → ∃ t, SCInTxn x t ∧ SCInTxn y t) ∧
  (∀ x : M, ¬ SCPrec x x) ∧
  (∀ x y z : M, SCPrec x y → SCPrec y z → SCPrec x z) ∧
  (∀ x y t : M, SCInTxn x t → SCInTxn y t → ¬ x = y → SCPrec x y ∨ SCPrec y x) ∧
  (∀ x : M, SCWrite x → SCOp x) ∧
  (∀ x b : M, SCBit x b → SCOp x ∧ SCPos b)

end WellFormed

/-- The well-formedness sentence: `Spec.WF`, in first-order logic. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∀ x, scTxn(x) ∨ scOp(x) ∨ scPos(x) ∨ scBound(x)) ∧
    (∀ x, scTxn(x) → ¬ scOp(x) ∧ ¬ scPos(x) ∧ ¬ scBound(x)) ∧
    (∀ x, scOp(x) → ¬ scPos(x) ∧ ¬ scBound(x)) ∧
    (∀ x, scPos(x) → ¬ scBound(x)) ∧
    (∀ x t, scInTxn(x, t) → scOp(x) ∧ scTxn(t)) ∧
    (∀ x, scOp(x) → ∃ t, scInTxn(x, t)) ∧
    (∀ x t u, scInTxn(x, t) → scInTxn(x, u) → t ≐ u) ∧
    (∀ x y, scPrec(x, y) → ∃ t, scInTxn(x, t) ∧ scInTxn(y, t)) ∧
    (∀ x, ¬ scPrec(x, x)) ∧
    (∀ x y z, scPrec(x, y) → scPrec(y, z) → scPrec(x, z)) ∧
    (∀ x y t, scInTxn(x, t) → scInTxn(y, t) → ¬ x ≐ y → scPrec(x, y) ∨ scPrec(y, x)) ∧
    (∀ x, scWrite(x) → scOp(x)) ∧
    (∀ x b, scBit(x, b) → scOp(x) ∧ scPos(b))

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence (M : Type) [Spec.L.Structure M] : M ⊨ wfSentence ↔ WF M := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero]
  exact Iff.rfl

theorem wellFormed_iff (M : Type) [Spec.L.Structure M] : wellFormed M ↔ WF M :=
  realize_wfSentence M

section Faithful

open Problem

variable {I : Instance}

instance univStr (I : Instance) : Spec.L.Structure (Univ I) := encoding.str I

theorem scTxn_enc (x : Univ I) : SCTxn x ↔ ∃ i, x = .inl i := by
  change encRel I scTxn ![x] = true ↔ _
  rcases x with i | m | b | c <;> simp [encRel]

theorem scOp_enc (x : Univ I) : SCOp x ↔ ∃ m, x = .inr (.inl m) := by
  change encRel I scOp ![x] = true ↔ _
  rcases x with i | m | b | c <;> simp [encRel]

theorem scPos_enc (x : Univ I) : SCPos x ↔ ∃ b, x = .inr (.inr (.inl b)) := by
  change encRel I scPos ![x] = true ↔ _
  rcases x with i | m | b | c <;> simp [encRel]

theorem scBound_enc (x : Univ I) : SCBound x ↔ ∃ c, x = .inr (.inr (.inr c)) := by
  change encRel I scBound ![x] = true ↔ _
  rcases x with i | m | b | c <;> simp [encRel]

theorem scInTxn_enc (x t : Univ I) : SCInTxn x t ↔
    ∃ m i, x = .inr (.inl m) ∧ t = .inl i ∧ (ops I.txns)[m].1 = i.val := by
  change encRel I scInTxn ![x, t] = true ↔ _
  rcases x with i | m | b | c <;> rcases t with i' | m' | b' | c' <;> simp [encRel]

theorem scPrec_enc (x y : Univ I) : SCPrec x y ↔
    ∃ m m', x = .inr (.inl m) ∧ y = .inr (.inl m') ∧
      (ops I.txns)[m].1 = (ops I.txns)[m'].1 ∧ (ops I.txns)[m].2 < (ops I.txns)[m'].2 := by
  change encRel I scPrec ![x, y] = true ↔ _
  rcases x with i | m | b | c <;> rcases y with i' | m' | b' | c' <;> simp [encRel]

theorem scWrite_enc (x : Univ I) : SCWrite x ↔
    ∃ m, x = .inr (.inl m) ∧ writeAt I.txns (ops I.txns)[m] = true := by
  change encRel I scWrite ![x] = true ↔ _
  rcases x with i | m | b | c <;> simp [encRel]

theorem scBit_enc (x b : Univ I) : SCBit x b ↔
    ∃ m c, x = .inr (.inl m) ∧ b = .inr (.inr (.inl c)) ∧
      (objAt I.txns (ops I.txns)[m]).testBit c.val = true := by
  change encRel I scBit ![x, b] = true ↔ _
  rcases x with i | m | b | c <;> rcases b with i' | m' | b' | c' <;> simp [encRel]

theorem ops_fst_lt (I : Instance) (m : Fin (ops I.txns).length) :
    (ops I.txns)[m].1 < I.txns.length :=
  (isOp_iff.1 (mem_ops.1 (List.getElem_mem m.2))).1

theorem wf_enc (I : Instance) : WF (Univ I) := by
  simp only [WF, scTxn_enc, scOp_enc, scPos_enc, scBound_enc, scInTxn_enc, scPrec_enc,
    scWrite_enc, scBit_enc]
  refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_, by simp, ?_, ?_, by simp,
    by simp⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl ⟨_, ops_fst_lt I a⟩, a, ⟨_, ops_fst_lt I a⟩, rfl, rfl, rfl⟩
  · rintro _ t t' ⟨a, i, rfl, rfl, h1⟩ ⟨a', i', h, rfl, h2⟩
    cases h
    exact congrArg Sum.inl (Fin.ext (h1.symm.trans h2))
  · rintro _ _ ⟨a, a', rfl, rfl, h, -⟩
    exact ⟨.inl ⟨_, ops_fst_lt I a⟩, ⟨a, _, rfl, rfl, rfl⟩, ⟨a', _, rfl, rfl, h.symm⟩⟩
  · rintro _ _ _ ⟨a, b, rfl, rfl, h1, h2⟩ ⟨b', c, h, rfl, h3, h4⟩
    cases h
    exact ⟨a, c, rfl, rfl, h1.trans h3, h2.trans h4⟩
  · rintro _ _ _ ⟨a, i, rfl, rfl, h1⟩ ⟨a', i', rfl, h, h2⟩ hne
    cases h
    have hne' : (ops I.txns)[a] ≠ (ops I.txns)[a'] := fun h =>
      hne (by rw [Fin.ext ((ops_nodup _).getElem_inj_iff.1 h)])
    rcases lt_trichotomy (ops I.txns)[a].2 (ops I.txns)[a'].2 with h | h | h
    · exact Or.inl ⟨a, a', rfl, rfl, h1.trans h2.symm, h⟩
    · exact absurd (Prod.ext (h1.trans h2.symm) h) hne'
    · exact Or.inr ⟨a', a, rfl, rfl, h2.trans h1.symm, h⟩

theorem eq_iff_testBit {n n' W : ℕ} (hn : n < 2 ^ W) (hn' : n' < 2 ^ W) :
    n = n' ↔ ∀ b < W, n.testBit b = n'.testBit b := by
  refine ⟨fun h _ _ => h ▸ rfl, fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  by_cases hi : i < W
  · exact h i hi
  · have hW : 2 ^ W ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn hW),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn' hW)]

theorem objAt_lt {T : List Transaction} {p : ℕ × ℕ} (hp : IsOp T p) :
    objAt T p < 2 ^ width T := by
  obtain ⟨i, j⟩ := p
  obtain ⟨hi, hj⟩ := isOp_iff.1 hp
  rw [objAt_of_lt hi hj]
  have hmem : T[i][j] ∈ T.flatten :=
    List.mem_flatten.2 ⟨T[i], List.getElem_mem hi, List.getElem_mem hj⟩
  have h1 := bitLength_le_width hmem
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) T[i][j].obj
  unfold bitLength at h1
  exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h1)

/-- The operation positions of an instance, indexed as in `Problem.ops`. -/
noncomputable def posIndex (I : Instance) : Fin (ops I.txns).length ≃ {p // IsOp I.txns p} :=
  Equiv.ofBijective (fun m => ⟨(ops I.txns)[m], mem_ops.1 (List.getElem_mem _)⟩)
    ⟨fun m m' h => Fin.ext ((ops_nodup _).getElem_inj_iff.1 (congrArg Subtype.val h)),
      fun ⟨p, hp⟩ => by
        obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.1 (mem_ops.2 hp)
        exact ⟨⟨m, hm⟩, Subtype.ext e⟩⟩

/-- The operation elements of an encoded instance, indexed as in `Problem.ops`. -/
noncomputable def opIndex (I : Instance) : Fin (ops I.txns).length ≃ {x : Univ I // SCOp x} :=
  Equiv.ofBijective (fun m => ⟨.inr (.inl m), (scOp_enc _).2 ⟨m, rfl⟩⟩)
    ⟨fun m m' h => by simpa using congrArg Subtype.val h,
      fun ⟨x, hx⟩ => by
        obtain ⟨m, rfl⟩ := (scOp_enc x).1 hx
        exact ⟨m, rfl⟩⟩

theorem card_bound_enc (I : Instance) : Nat.card {x : Univ I // SCBound x} = cap I := by
  rw [← Nat.card_fin (cap I)]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : Fin (cap I) => (⟨.inr (.inr (.inr c)), (scBound_enc _).2 ⟨c, rfl⟩⟩ :
      {x : Univ I // SCBound x})) ⟨fun c c' h => ?_, fun ⟨x, hx⟩ => ?_⟩)).symm
  · simpa using congrArg Subtype.val h
  · obtain ⟨c, rfl⟩ := (scBound_enc x).1 hx
    exact ⟨c, rfl⟩

theorem holds_enc (I : Instance) :
    ((concFrame I).withBound (cap I)).Holds ↔ (structFrame (Univ I)).Holds := by
  refine Frame.holds_iff_of_index (posIndex I) (opIndex I) (fun m m' => ?_) (fun m m' => ?_)
    (fun m => ?_) (fun m m' => ?_) (card_bound_enc I).symm
  · change (ops I.txns)[m].1 = (ops I.txns)[m'].1 ↔
      ∃ t, SCInTxn (.inr (.inl m) : Univ I) t ∧ SCInTxn (.inr (.inl m') : Univ I) t
    constructor
    · intro h
      exact ⟨.inl ⟨_, ops_fst_lt I m⟩, (scInTxn_enc _ _).2 ⟨m, _, rfl, rfl, rfl⟩,
        (scInTxn_enc _ _).2 ⟨m', _, rfl, rfl, h.symm⟩⟩
    · rintro ⟨t, h1, h2⟩
      obtain ⟨a, i, e1, rfl, h1⟩ := (scInTxn_enc _ _).1 h1
      obtain ⟨a', i', e2, e3, h2⟩ := (scInTxn_enc _ _).1 h2
      simp only [Sum.inr.injEq, Sum.inl.injEq] at e1 e2 e3
      subst e1 e2 e3
      exact h1.trans h2.symm
  · change ((ops I.txns)[m].1 = (ops I.txns)[m'].1 ∧ (ops I.txns)[m].2 < (ops I.txns)[m'].2) ↔
      SCPrec (.inr (.inl m) : Univ I) (.inr (.inl m'))
    rw [scPrec_enc]
    simp
  · change writeAt I.txns (ops I.txns)[m] = true ↔ SCWrite (.inr (.inl m) : Univ I)
    rw [scWrite_enc]
    simp
  · change objAt I.txns (ops I.txns)[m] = objAt I.txns (ops I.txns)[m'] ↔
      ∀ b, SCBit (.inr (.inl m) : Univ I) b ↔ SCBit (.inr (.inl m') : Univ I) b
    have h1 : objAt I.txns (ops I.txns)[m] < 2 ^ width I.txns :=
      objAt_lt (mem_ops.1 (List.getElem_mem _))
    have h2 : objAt I.txns (ops I.txns)[m'] < 2 ^ width I.txns :=
      objAt_lt (mem_ops.1 (List.getElem_mem _))
    rw [eq_iff_testBit h1 h2]
    simp only [scBit_enc]
    constructor
    · intro h b
      simp only [Sum.inr.injEq, Sum.inl.injEq, exists_and_left, exists_eq_left']
      constructor
      · rintro ⟨c, rfl, hc⟩
        exact ⟨c, rfl, (h c c.2) ▸ hc⟩
      · rintro ⟨c, rfl, hc⟩
        exact ⟨c, rfl, (h c c.2) ▸ hc⟩
    · intro h b hb
      have := h (.inr (.inr (.inl ⟨b, hb⟩)))
      simpa using this

/-- The encoding is faithful: an instance is a yes-instance iff its encoding is well-formed
and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  have hc : (ops I.txns).length ≤ size I := by
    rw [size_eq]
    omega
  rw [isYes_iff, Frame.holds_cap (ops I.txns) (fun _ => mem_ops.symm) (size I) hc]
  change _ ↔ wellFormed (Univ I) ∧ (structFrame (Univ I)).Holds
  rw [wellFormed_iff]
  exact ⟨fun h => ⟨wf_enc I, (holds_enc I).1 h⟩, fun h => (holds_enc I).2 h.2⟩

end Faithful

/-! ### The decoding -/

section Decoding

open Problem

variable (S : FinPresentation Spec.L)

instance (S : FinPresentation Spec.L) {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

/-- A unary relation of a presented structure, as a computation. -/
def r1 (R : Spec.L.Relations 1) (x : Fin S.card) : Bool := S.relBool R ![x]

/-- A binary relation of a presented structure, as a computation. -/
def r2 (R : Spec.L.Relations 2) (x y : Fin S.card) : Bool := S.relBool R ![x, y]

/-- The transactions of a presented structure, in increasing order of the elements. -/
def txList : List (Fin S.card) := (List.finRange S.card).filter (r1 S scTxn)

/-- The number of operations before `a` in its transaction (the `prec`-predecessors of
`a`). -/
def rank (a : Fin S.card) : ℕ := (Finset.univ.filter fun c => r2 S scPrec c a).card

/-- The operations of the transaction `t`, sorted by their number of predecessors. -/
def opsOf (t : Fin S.card) : List (Fin S.card) :=
  ((List.finRange S.card).filter fun x => r1 S scOp x && r2 S scInTxn x t).mergeSort
    fun a b => decide (rank S a ≤ rank S b)

/-- Two elements have the same bits set. -/
def sameBits (x y : Fin S.card) : Bool :=
  (List.finRange S.card).all fun b => r2 S scBit x b == r2 S scBit y b

/-- The object name of an operation: the least element with the same bits set as it. -/
def objName (x : Fin S.card) : ℕ :=
  (((List.finRange S.card).find? (sameBits S x)).map Fin.val).getD 0

/-- The operation an operation element stands for. -/
def opRec (x : Fin S.card) : Operation :=
  ⟨if r1 S scWrite x then OpType.W else OpType.R, objName S x⟩

/-- The instance read off a presented structure: one transaction per transaction
element, with its operations in `prec` order, and the bound `k` the cardinality of the
marked set `bound`. -/
def decodeInst : Instance :=
  ⟨(txList S).map fun t => (opsOf S t).map (opRec S),
    (Finset.univ.filter fun b => r1 S scBound b).card⟩

set_option synthInstance.maxSize 2048 in
/-- Well-formedness of a presented structure is decidable. -/
instance decWF : Decidable (WF (Fin S.card)) := by
  unfold WF SCTxn SCOp SCPos SCBound SCInTxn SCPrec SCWrite SCBit
  infer_instance

/-- The decoder: the instance read off a well-formed presented structure, `none` on
structures that are not well-formed. -/
def dec : Option Instance := if WF (Fin S.card) then some (decodeInst S) else none

/-! Basic facts on the decoder. -/

/-- The operation element at position `p` of the decoded instance. -/
def elemAt (p : ℕ × ℕ) : Option (Fin S.card) :=
  ((txList S)[p.1]?).bind fun t => (opsOf S t)[p.2]?

variable {S}

theorem mem_txList {x : Fin S.card} : x ∈ txList S ↔ SCTxn x := by
  simp [txList, r1, SCTxn]

theorem txList_nodup : (txList S).Nodup := (List.nodup_finRange _).filter _

theorem mem_opsOf {x t : Fin S.card} : x ∈ opsOf S t ↔ SCOp x ∧ SCInTxn x t := by
  rw [opsOf, (List.mergeSort_perm _ _).mem_iff, List.mem_filter]
  simp [r1, r2, SCOp, SCInTxn]

theorem opsOf_nodup (t : Fin S.card) : (opsOf S t).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange _).filter _)

theorem opsOf_sorted (t : Fin S.card) :
    (opsOf S t).Pairwise fun a b => decide (rank S a ≤ rank S b) = true :=
  List.pairwise_mergeSort (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
    (fun a b => by simp; omega) _

theorem elemAt_eq_some {p : ℕ × ℕ} {x : Fin S.card} :
    elemAt S p = some x ↔ ∃ (h1 : p.1 < (txList S).length)
      (h2 : p.2 < (opsOf S (txList S)[p.1]).length), (opsOf S (txList S)[p.1])[p.2] = x := by
  simp [elemAt, Option.bind_eq_some_iff, List.getElem?_eq_some_iff]

theorem opAt_decode (p : ℕ × ℕ) : opAt (decodeInst S).txns p = (elemAt S p).map (opRec S) := by
  simp [opAt, elemAt, decodeInst, List.getElem?_map, Option.bind_map, Option.map_bind]

theorem isOp_decode {p : ℕ × ℕ} : IsOp (decodeInst S).txns p ↔ (elemAt S p).isSome := by
  unfold IsOp
  rw [opAt_decode, Option.isSome_map]

theorem writeAt_decode {p : ℕ × ℕ} {x : Fin S.card} (h : elemAt S p = some x) :
    writeAt (decodeInst S).txns p = true ↔ SCWrite x := by
  change _ ↔ r1 S scWrite x = true
  cases hw : r1 S scWrite x <;> simp [writeAt, opAt_decode, h, opRec, hw]

theorem objAt_decode {p : ℕ × ℕ} {x : Fin S.card} (h : elemAt S p = some x) :
    objAt (decodeInst S).txns p = objName S x := by
  simp [objAt, opAt_decode, h, opRec]

theorem sameBits_iff {x y : Fin S.card} : sameBits S x y = true ↔ SameObj x y := by
  unfold sameBits SameObj
  rw [List.all_eq_true]
  simp only [List.mem_finRange, true_implies, beq_iff_eq]
  exact forall_congr' fun b => Bool.eq_iff_iff

theorem find_sameBits (x : Fin S.card) :
    ∃ z, (List.finRange S.card).find? (sameBits S x) = some z ∧ SameObj x z := by
  have : ((List.finRange S.card).find? (sameBits S x)).isSome :=
    List.find?_isSome.2 ⟨x, List.mem_finRange x, sameBits_iff.2 fun _ => Iff.rfl⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 this
  exact ⟨z, hz, sameBits_iff.1 (List.find?_some hz)⟩

theorem objName_eq_iff (x y : Fin S.card) : objName S x = objName S y ↔ SameObj x y := by
  obtain ⟨z, hz, hxz⟩ := find_sameBits x
  obtain ⟨z', hz', hyz'⟩ := find_sameBits y
  constructor
  · intro h
    unfold objName at h
    rw [hz, hz'] at h
    have e : z = z' := Fin.ext h
    subst e
    exact fun b => (hxz b).trans (hyz' b).symm
  · intro hxy
    have hfun : sameBits S x = sameBits S y := funext fun w => Bool.eq_iff_iff.2 (by
      rw [sameBits_iff, sameBits_iff]
      exact ⟨fun h b => (hxy b).symm.trans (h b), fun h b => (hxy b).trans (h b)⟩)
    unfold objName
    rw [hfun]

theorem elemAt_inTxn {p : ℕ × ℕ} {x : Fin S.card} (h : elemAt S p = some x) :
    SCOp x ∧ ∃ h1 : p.1 < (txList S).length, SCInTxn x (txList S)[p.1] := by
  obtain ⟨h1, h2, rfl⟩ := elemAt_eq_some.1 h
  exact ⟨(mem_opsOf.1 (List.getElem_mem h2)).1, h1, (mem_opsOf.1 (List.getElem_mem h2)).2⟩

section WellFormed

variable (hW : WF (Fin S.card))
include hW

theorem rank_lt {a b : Fin S.card} (h : SCPrec a b) : rank S a < rank S b := by
  obtain ⟨-, -, -, -, -, -, -, -, hirr, htrans, -, -, -⟩ := id hW
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
      fun ha => hirr a (Finset.mem_filter.1 ha).2⟩
  · intro c hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, htrans c a b (Finset.mem_filter.1 hc).2 h⟩

theorem opsOf_prec_of_lt (t : Fin S.card) {j j' : ℕ} (hj : j < (opsOf S t).length)
    (hj' : j' < (opsOf S t).length) (hlt : j < j') :
    SCPrec (opsOf S t)[j] (opsOf S t)[j'] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htot, -, -⟩ := id hW
  have hs := List.pairwise_iff_getElem.1 (opsOf_sorted t) j j' hj hj' hlt
  have hne : (opsOf S t)[j] ≠ (opsOf S t)[j'] := fun h =>
    (Nat.ne_of_lt hlt) ((opsOf_nodup t).getElem_inj_iff.1 h)
  have h1 := (mem_opsOf.1 (List.getElem_mem hj)).2
  have h2 := (mem_opsOf.1 (List.getElem_mem hj')).2
  rcases htot _ _ t h1 h2 hne with h | h
  · exact h
  · have := rank_lt hW h
    simp only [decide_eq_true_eq] at hs
    omega

theorem opsOf_prec_iff (t : Fin S.card) {j j' : ℕ} (hj : j < (opsOf S t).length)
    (hj' : j' < (opsOf S t).length) :
    SCPrec (opsOf S t)[j] (opsOf S t)[j'] ↔ j < j' := by
  obtain ⟨-, -, -, -, -, -, -, -, hirr, htrans, -, -, -⟩ := id hW
  refine ⟨fun h => ?_, opsOf_prec_of_lt hW t hj hj'⟩
  by_contra hn
  rcases lt_or_eq_of_le (not_lt.1 hn) with hlt | heq
  · exact hirr _ (htrans _ _ _ h (opsOf_prec_of_lt hW t hj' hj hlt))
  · subst heq
    exact hirr _ h

theorem elemAt_sameTxn {p q : ℕ × ℕ} {x y : Fin S.card} (hx : elemAt S p = some x)
    (hy : elemAt S q = some y) : p.1 = q.1 ↔ SameTxn x y := by
  obtain ⟨-, -, -, -, -, -, huniq, -, -, -, -, -, -⟩ := id hW
  obtain ⟨-, h1, hx'⟩ := elemAt_inTxn hx
  obtain ⟨-, h1', hy'⟩ := elemAt_inTxn hy
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  dsimp only at h1 h1' hx' hy' ⊢
  constructor
  · rintro rfl
    exact ⟨_, hx', hy'⟩
  · rintro ⟨t, ht1, ht2⟩
    have e1 := huniq x _ _ hx' ht1
    have e2 := huniq y _ _ hy' ht2
    exact txList_nodup.getElem_inj_iff.1 (e1.trans e2.symm)

theorem elemAt_prec {p q : ℕ × ℕ} {x y : Fin S.card} (hx : elemAt S p = some x)
    (hy : elemAt S q = some y) : (p.1 = q.1 ∧ p.2 < q.2) ↔ SCPrec x y := by
  obtain ⟨-, -, -, -, -, -, -, hpt, -, -, -, -, -⟩ := id hW
  have hst := elemAt_sameTxn hW hx hy
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  obtain ⟨h1, h2, rfl⟩ := elemAt_eq_some.1 hx
  obtain ⟨h1', h2', rfl⟩ := elemAt_eq_some.1 hy
  dsimp only at h1 h2 h1' h2' hst ⊢
  constructor
  · rintro ⟨rfl, hlt⟩
    exact opsOf_prec_of_lt hW _ h2 h2' hlt
  · intro h
    have hi : i = i' := hst.2 (hpt _ _ h)
    subst hi
    exact ⟨rfl, (opsOf_prec_iff hW _ h2 h2').1 h⟩

theorem elemAt_inj {p q : ℕ × ℕ} {x : Fin S.card} (hx : elemAt S p = some x)
    (hy : elemAt S q = some x) : p = q := by
  have h1 : p.1 = q.1 := (elemAt_sameTxn hW hx hy).2
    (let ⟨_, _, h⟩ := elemAt_inTxn hx; ⟨_, h, h⟩)
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  dsimp only at h1
  subst h1
  obtain ⟨_, h2, e⟩ := elemAt_eq_some.1 hx
  obtain ⟨_, h2', e'⟩ := elemAt_eq_some.1 hy
  have := (opsOf_nodup _).getElem_inj_iff.1 (e.trans e'.symm)
  simp only at this
  rw [this]

theorem elemAt_surj {x : Fin S.card} (hx : SCOp x) : ∃ p, elemAt S p = some x := by
  obtain ⟨-, -, -, -, htyp, hex, -, -, -, -, -, -, -⟩ := id hW
  obtain ⟨t, ht⟩ := hex x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (mem_txList.2 (htyp x t ht).2)
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 (mem_opsOf.2 ⟨hx, ht⟩)
  exact ⟨(i, j), elemAt_eq_some.2 ⟨hi, hj, e⟩⟩

/-- The operation elements of a well-formed presented structure, indexed by the
operation positions of the decoded instance. -/
noncomputable def decIndex : {p // IsOp (decodeInst S).txns p} ≃ {x : Fin S.card // SCOp x} :=
  Equiv.ofBijective
    (fun p => ⟨(elemAt S p.1).get (isOp_decode.1 p.2),
      (elemAt_inTxn (Option.some_get _).symm).1⟩)
    ⟨fun p q h => by
        have h' : (elemAt S p.1).get (isOp_decode.1 p.2) = (elemAt S q.1).get (isOp_decode.1 q.2) :=
          congrArg Subtype.val h
        refine Subtype.ext (elemAt_inj hW (Option.some_get (isOp_decode.1 p.2)).symm ?_)
        rw [h']
        exact (Option.some_get _).symm,
      fun ⟨x, hx⟩ => by
        obtain ⟨p, hp⟩ := elemAt_surj hW hx
        exact ⟨⟨p, isOp_decode.2 (by rw [hp]; rfl)⟩, Subtype.ext (by simp [hp])⟩⟩

theorem holds_decode : (concFrame (decodeInst S)).Holds ↔ (structFrame (Fin S.card)).Holds := by
  refine Frame.holds_iff_of_index (Equiv.refl _) (decIndex hW)
    (fun p q => elemAt_sameTxn hW (Option.some_get _).symm (Option.some_get _).symm)
    (fun p q => elemAt_prec hW (Option.some_get _).symm (Option.some_get _).symm)
    (fun p => by
      change writeAt _ p.1 = true ↔ SCWrite ((elemAt S p.1).get (isOp_decode.1 p.2))
      exact writeAt_decode (Option.some_get _).symm)
    (fun p q => ?_) ?_
  · change objAt _ _ = objAt _ _ ↔ _
    rw [objAt_decode (Option.some_get _).symm, objAt_decode (Option.some_get _).symm]
    exact objName_eq_iff _ _
  · change (Finset.univ.filter fun b => r1 S scBound b).card = Nat.card {b // SCBound b}
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun b _ => Iff.rfl)

end WellFormed

/-- The decoding of well-formed structures into Schedulability instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := dec
  sound := fun S i hi => by
    unfold dec at hi
    split_ifs at hi with hW
    · rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact (isYes_iff _).trans (holds_decode hW)
    · exact absurd hi (by simp)
  total := fun S _ hW => by
    rw [wellFormed_iff] at hW
    simp [dec, hW]

end Decoding

end Spec

/-- Theorem 10 (Baccaert, Vandevoort, Ketsman, ICDT 2026): Schedulability, on
well-formed structures, is NP-complete. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
