import Spec
import Proof.Fml
import Proof.Sorted

/-!
# Reading an instance off a well-formed structure, in first-order logic

On a structure with a listing, the numbers of the instance read off the listing
are compared, against each other and against constants, by first-order
formulas; the first elements of a kind, and the exact list of the tuple
components, are first-order definable too.
-/

namespace GQLProof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-! ### Binary numbers -/

theorem ofBits_lt : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | b :: bs => by
    have := ofBits_lt bs
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [ofBits, List.length_cons, pow_succ]
    omega

theorem ofBits_inj : ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → ofBits l₁ = ofBits l₂ →
    l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: bs, b' :: bs', h, h' => by
    simp only [ofBits] at h'
    have hb : b = b' := by
      cases b <;> cases b' <;> simp at h' ⊢ <;> omega
    subst hb
    have : ofBits bs = ofBits bs' := by omega
    rw [ofBits_inj (by simpa using h) this]

theorem ofBits_eq_iff {l₁ l₂ : List Bool} (h : l₁.length = l₂.length) :
    ofBits l₁ = ofBits l₂ ↔ l₁ = l₂ :=
  ⟨ofBits_inj h, fun h => h ▸ rfl⟩

theorem range_map_testBit_ofBits (l : List Bool) :
    (List.range l.length).map (ofBits l).testBit = l :=
  ofBits_inj (by simp) (by rw [ofBits_testBit, Nat.mod_eq_of_lt (ofBits_lt l)])

theorem testBit_ofBits (l : List Bool) (j : ℕ) (hj : j < l.length) :
    (ofBits l).testBit j = l[j] := by
  have := congrArg (fun l' => l'[j]?) (range_map_testBit_ofBits l)
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some] at this
  rw [List.getElem?_eq_getElem hj] at this
  exact Option.some.inj this

/-! ### Formulas over the vocabulary -/

/-- The vocabulary. -/
abbrev PG : Language := Language.propGraph

namespace Fml

/-- A unary atom. -/
noncomputable def rel1 {β : Type} (R : PG.Relations 1) (x : β) : Fml PG β := rel R ![x]
/-- A binary atom. -/
noncomputable def rel2 {β : Type} (R : PG.Relations 2) (x y : β) : Fml PG β := rel R ![x, y]
/-- A formula guarded by a static condition. -/
noncomputable def guard {β : Type} (c : Prop) [Decidable c] (φ : Fml PG β) : Fml PG β :=
  if c then φ else tru

variable {A : Type} [PG.Structure A] {β : Type} (v : β → A)

@[simp] theorem eval_rel1 (R : PG.Relations 1) (x : β) :
    (rel1 R x).eval v ↔ RelMap R ![v x] := by
  rw [rel1, eval_rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i; rfl

@[simp] theorem eval_rel2 (R : PG.Relations 2) (x y : β) :
    (rel2 R x y).eval v ↔ RelMap R ![v x, v y] := by
  rw [rel2, eval_rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

@[simp] theorem eval_guard (c : Prop) [Decidable c] (φ : Fml PG β) :
    (guard c φ).eval v ↔ (c → φ.eval v) := by
  unfold guard; split_ifs with h <;> simp [h]

end Fml

/-! ### Reading along a listing -/

section Listing

variable {A : Type} [PG.Structure A]

theorem relOf_eq_true {n : ℕ} (R : PG.Relations n) (xs : Fin n → A) :
    relOf A R xs = true ↔ RelMap R xs := by
  unfold relOf; simp

/-- The number of a relation at an element, read along `l`. -/
noncomputable abbrev num (l : List A) (R : PG.Relations 2) (x : A) : ℕ := readNum (relOf A) l R x

variable {l : List A} (hl : IsListing A l)
include hl

theorem mem_ofKind (K : PG.Relations 1) (x : A) :
    x ∈ ofKind (relOf A) l K ↔ RelMap K ![x] := by
  simp [ofKind, List.mem_filter, hl.2.1 x, relOf_eq_true]

theorem mem_positions (x : A) : x ∈ positions (relOf A) l ↔ PGPosn x :=
  mem_ofKind hl pgPosn x

theorem num_eq_iff (R R' : PG.Relations 2) (x y : A) :
    num l R x = num l R' y ↔ ∀ p, PGPosn p → (RelMap R ![x, p] ↔ RelMap R' ![y, p]) := by
  unfold num readNum
  rw [ofBits_eq_iff (by simp), List.map_inj_left]
  refine forall_congr' fun p => ?_
  rw [mem_positions hl]
  refine imp_congr_right fun _ => ?_
  rw [Bool.eq_iff_iff, relOf_eq_true, relOf_eq_true]

theorem ofKind_nodup (K : PG.Relations 1) : (ofKind (relOf A) l K).Nodup :=
  hl.1.filter _

theorem ofKind_sorted (K : PG.Relations 1) :
    (ofKind (relOf A) l K).Pairwise (fun a b => PGLe a b) :=
  hl.2.2.filter _

end Listing

/-! ### First elements of a kind, numbers equal to constants -/

namespace Fml

/-- “`p 0, …, p (m-1)` are the first `m` elements of kind `K`.” -/
noncomputable def firstF {β : Type} (K : PG.Relations 1) (m : ℕ) (p : Fin m → β) : Fml PG β :=
  andF m fun i => andL
    [rel1 K (p i),
     guard ((i : ℕ) = 0) (all1 (imp (rel1 K (Sum.inr ())) (rel2 pgLe (Sum.inl (p i)) (Sum.inr ())))),
     andF m fun j => guard ((j : ℕ) + 1 = i)
      (and (and (rel2 pgLe (p j) (p i)) (not (eq (p j) (p i))))
        (all1 (imp (and (rel1 K (Sum.inr ())) (and (rel2 pgLe (Sum.inl (p j)) (Sum.inr ()))
          (not (eq (Sum.inl (p j)) (Sum.inr ())))))
          (rel2 pgLe (Sum.inl (p i)) (Sum.inr ())))))]

variable {A : Type} [PG.Structure A] {β : Type} (v : β → A)

theorem eval_firstF (K : PG.Relations 1) (m : ℕ) (p : Fin m → β) :
    (firstF K m p).eval v ↔ FirstSem (fun a b : A => PGLe a b) (fun x => RelMap K ![x]) m (v ∘ p) := by
  simp only [firstF, eval_andF, eval_andL, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, eval_rel1, eval_guard, eval_all1, eval_imp, eval_rel2,
    Sum.elim_inl, Sum.elim_inr, eval_and, eval_not, eval_eq, FirstSem, Function.comp_apply, PGLe,
    and_imp, ne_eq]

end Fml

section Const

variable {A : Type} [PG.Structure A] {l : List A} (hl : IsListing A l)
  (hlin : IsLinOrd (fun a b : A => PGLe a b))
include hl hlin

theorem firstSem_iff_kind (K : PG.Relations 1) (m : ℕ) (p : Fin m → A) :
    FirstSem (fun a b : A => PGLe a b) (fun x => RelMap K ![x]) m p ↔
      ∀ i : Fin m, (ofKind (relOf A) l K)[(i : ℕ)]? = some (p i) :=
  firstSem_iff hlin.1 hlin.2.2.1 (ofKind_nodup hl K) (ofKind_sorted hl K) (mem_ofKind hl K) m p

theorem ofKind_eq_ofFn_iff (K : PG.Relations 1) (m : ℕ) (p : Fin m → A) :
    ofKind (relOf A) l K = List.ofFn p ↔
      FirstSem (fun a b : A => PGLe a b) (fun x => RelMap K ![x]) m p ∧
        ∀ q, RelMap K ![q] → ∃ i, q = p i :=
  eq_ofFn_iff hlin.1 hlin.2.2.1 (ofKind_nodup hl K) (ofKind_sorted hl K) (mem_ofKind hl K) m p

theorem num_eq_const_iff (R : PG.Relations 2) (x : A) (c : ℕ) :
    num l R x = c ↔ ∃ p : Fin c.size → A,
      FirstSem (fun a b : A => PGLe a b) (fun x => RelMap pgPosn ![x]) c.size p ∧
      ∀ q, PGPosn q → (RelMap R ![x, q] ↔ ∃ i : Fin c.size, c.testBit i = true ∧ q = p i) := by
  set ps := positions (relOf A) l with hps
  have hps' : ps = ofKind (relOf A) l pgPosn := rfl
  have hnd : ps.Nodup := ofKind_nodup hl pgPosn
  set bs := ps.map fun p => relOf A R ![x, p] with hbs
  have hnum : num l R x = ofBits bs := rfl
  have hbit : ∀ j (hj : j < ps.length), (RelMap R ![x, (ps[j])] ↔ bs[j]'(by simpa [hbs]) = true) := by
    intro j hj
    simp [hbs, relOf_eq_true]
  have hidx : ∀ q, PGPosn q → ∃ j, ∃ hj : j < ps.length, ps[j] = q := by
    intro q hq
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem ((mem_positions hl q).mpr hq)
    exact ⟨j, hj, h⟩
  have hfirst := firstSem_iff_kind hl hlin pgPosn c.size
  rw [← hps'] at hfirst
  constructor
  · intro hc
    have hlt : c < 2 ^ ps.length := by
      rw [← hc, hnum]; simpa [hbs] using ofBits_lt bs
    have hsize : c.size ≤ ps.length := Nat.size_le.mpr hlt
    refine ⟨fun i => ps[(i : ℕ)], (hfirst _).mpr fun i => by simp, fun q hq => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hidx q hq
    rw [hbit j hj]
    have htb : c.testBit j = bs[j]'(by simpa [hbs]) := by
      rw [← hc, hnum]; exact testBit_ofBits bs j (by simpa [hbs])
    constructor
    · intro hb
      have hcj : c.testBit j = true := htb.trans hb
      have hjs : j < c.size := by
        by_contra hjs
        have : c < 2 ^ j := lt_of_lt_of_le (Nat.lt_size_self c)
          (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hjs))
        rw [Nat.testBit_lt_two_pow this] at hcj
        exact Bool.false_ne_true hcj
      exact ⟨⟨j, hjs⟩, hcj, rfl⟩
    · rintro ⟨i, hci, heq⟩
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      subst this
      exact htb.symm.trans hci
  · rintro ⟨p, hp, hbits⟩
    have hp' := (hfirst p).mp hp
    have hsize : c.size ≤ ps.length := by
      rcases h : c.size with _ | m
      · exact Nat.zero_le _
      · have := hp' ⟨m, by omega⟩
        rw [List.getElem?_eq_some_iff] at this
        obtain ⟨h1, -⟩ := this
        simp only at h1
        omega
    have hlt : c < 2 ^ ps.length :=
      lt_of_lt_of_le (Nat.lt_size_self c) (Nat.pow_le_pow_right (by norm_num) hsize)
    have hbs_eq : bs = (List.range ps.length).map c.testBit := by
      refine List.ext_getElem (by simp [hbs]) fun j h1 h2 => ?_
      have hj : j < ps.length := by simpa [hbs] using h1
      simp only [List.getElem_map, List.getElem_range]
      have := hbits ps[j] ((mem_positions hl _).mp (List.getElem_mem hj))
      rw [hbit j hj] at this
      rw [Bool.eq_iff_iff, this]
      constructor
      · rintro ⟨i, hci, heq⟩
        have hi := hp' i
        rw [List.getElem?_eq_some_iff] at hi
        obtain ⟨hi1, hi2⟩ := hi
        rw [← hi2] at heq
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        subst this
        exact hci
      · intro hcj
        have hjs : j < c.size := by
          by_contra hjs
          have : c < 2 ^ j := lt_of_lt_of_le (Nat.lt_size_self c)
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hjs))
          rw [Nat.testBit_lt_two_pow this] at hcj
          exact Bool.false_ne_true hcj
        refine ⟨⟨j, hjs⟩, hcj, ?_⟩
        have hi := hp' ⟨j, hjs⟩
        rw [List.getElem?_eq_some_iff] at hi
        exact hi.2
    rw [hnum, hbs_eq, ofBits_testBit, Nat.mod_eq_of_lt hlt]

end Const

namespace Fml

/-- “The number of `R` at `x` equals the number of `R'` at `y`.” -/
noncomputable def numEqF {β : Type} (R : PG.Relations 2) (x : β) (R' : PG.Relations 2) (y : β) :
    Fml PG β :=
  all1 (imp (rel1 pgPosn (Sum.inr ()))
    (iff (rel2 R (Sum.inl x) (Sum.inr ())) (rel2 R' (Sum.inl y) (Sum.inr ()))))

/-- “The number of `R` at `x` is the constant `c`.” -/
noncomputable def numConstF {β : Type} (R : PG.Relations 2) (x : β) (c : ℕ) : Fml PG β :=
  ex c.size (and (firstF pgPosn c.size Sum.inr)
    (all1 (imp (rel1 pgPosn (Sum.inr ()))
      (iff (rel2 R (Sum.inl (Sum.inl x)) (Sum.inr ()))
        (orF c.size fun i => guardF (c.testBit i = true)
          (eq (Sum.inr ()) (Sum.inl (Sum.inr i))))))))
where
  /-- A formula guarded by a static condition, false when the condition fails. -/
  guardF {γ : Type} (c : Prop) [Decidable c] (φ : Fml PG γ) : Fml PG γ := if c then φ else fls

/-- “The components of the tuple are, in order, `c 0, …, c (n-1)`.” -/
noncomputable def compsF {β : Type} (n : ℕ) (c : Fin n → β) : Fml PG β :=
  and (firstF pgComp n c)
    (all1 (imp (rel1 pgComp (Sum.inr ())) (orF n fun i => eq (Sum.inr ()) (Sum.inl (c i)))))

variable {A : Type} [PG.Structure A] {l : List A} (hl : IsListing A l) {β : Type} (v : β → A)
include hl

theorem eval_numEqF (R : PG.Relations 2) (x : β) (R' : PG.Relations 2) (y : β) :
    (numEqF R x R' y).eval v ↔ num l R (v x) = num l R' (v y) := by
  rw [num_eq_iff hl]
  simp [numEqF, PGPosn]

theorem eval_numConstF (hlin : IsLinOrd (fun a b : A => PGLe a b)) (R : PG.Relations 2) (x : β)
    (c : ℕ) : (numConstF R x c).eval v ↔ num l R (v x) = c := by
  rw [num_eq_const_iff hl hlin]
  simp only [numConstF, eval_ex, eval_and, eval_firstF, eval_all1, eval_imp, eval_rel1,
    eval_iff, eval_rel2, eval_orF, Sum.elim_inr, Sum.elim_inl]
  refine exists_congr fun p => and_congr (by rfl) (forall_congr' fun q => imp_congr Iff.rfl
    (iff_congr Iff.rfl (exists_congr fun i => ?_)))
  unfold numConstF.guardF
  split_ifs with h <;> simp [h]

theorem eval_compsF (hlin : IsLinOrd (fun a b : A => PGLe a b)) (n : ℕ) (c : Fin n → β) :
    (compsF n c).eval v ↔ ofKind (relOf A) l pgComp = List.ofFn (v ∘ c) := by
  rw [ofKind_eq_ofFn_iff hl hlin]
  simp [compsF, eval_firstF]

end Fml

/-! ### The instance read along a listing -/

section Instance

variable {A : Type} [PG.Structure A] (l : List A)

/-- The instance read along `l`. -/
noncomputable abbrev inst : Problem.Instance := read (relOf A) l

/-- The object an element stands for: an edge if it is an edge entry, a node
otherwise, with its first number as identifier. -/
noncomputable def objOf (x : A) : Problem.Obj :=
  open Classical in if PGEdge x then .edge (num l pgBitA x) else .node (num l pgBitA x)

/-- The object of a property or label entry. -/
noncomputable def entryObj (x : A) : Problem.Obj :=
  readObj (relOf A pgIsEdge ![x]) (num l pgBitA x)

variable {l} (hl : IsListing A l)
include hl

theorem mem_nodes (n : ℕ) :
    n ∈ (inst l).graph.nodes ↔ ∃ x, PGNode x ∧ num l pgBitA x = n := by
  simp [inst, Spec.read, mem_ofKind hl, PGNode]

theorem mem_edges (e s t : ℕ) :
    (e, s, t) ∈ (inst l).graph.edges ↔
      ∃ x, PGEdge x ∧ num l pgBitA x = e ∧ num l pgBitB x = s ∧ num l pgBitC x = t := by
  simp [inst, Spec.read, mem_ofKind hl, PGEdge]

theorem mem_props (o : Problem.Obj) (k v : ℕ) :
    (o, k, v) ∈ (inst l).graph.props ↔
      ∃ x, PGProp x ∧ entryObj l x = o ∧ num l pgBitB x = k ∧ num l pgBitC x = v := by
  simp [inst, Spec.read, mem_ofKind hl, PGProp, entryObj]

theorem mem_labels (o : Problem.Obj) (k : ℕ) :
    (o, k) ∈ (inst l).graph.labels ↔
      ∃ x, PGLabel x ∧ entryObj l x = o ∧ num l pgBitB x = k := by
  simp [inst, Spec.read, mem_ofKind hl, PGLabel, entryObj]

omit hl in
theorem entryObj_eq_objOf (x y : A) :
    entryObj l x = objOf l y ↔ (PGIsEdge x ↔ PGEdge y) ∧ num l pgBitA x = num l pgBitA y := by
  classical
  unfold entryObj objOf readObj
  by_cases hx : PGIsEdge x <;> by_cases hy : PGEdge y <;>
    simp [hy, relOf_eq_true, PGIsEdge] at * <;> simp_all [eq_comm]

end Instance

end GQLProof
