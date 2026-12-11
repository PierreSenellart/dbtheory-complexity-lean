import Proof.Pattern
import Proof.QSem

/-!
# Queries in FO(TC)

The translation of restrictor-free GQL queries into FO(TC) formulas whose free
variables stand for the components of a tuple (the paper's Lemmas 2 and 3 of
Appendix B.1), and its correctness.
-/

namespace GQLProof

open FirstOrder Language Structure DescriptiveComplexity Spec Problem Fml

/-! ### Values of elements -/

section Values

variable {A : Type} [PG.Structure A] (l : List A)

/-- The value an element stands for: the value of a tuple component, the
property value of a property entry, the edge of an edge entry, and otherwise
the node with its first number. -/
noncomputable def valOf (x : A) : Value :=
  open Classical in
  if PGComp x then readValue (relOf A pgIsEdge ![x]) (relOf A pgIsData ![x]) (num l pgBitA x)
  else if PGProp x then .data (num l pgBitC x)
  else if PGEdge x then .edge (num l pgBitA x)
  else .node (num l pgBitA x)

/-- The element reads its number in the third relation. -/
def UsesC (x : A) : Prop := ¬ PGComp x ∧ PGProp x
/-- The element stands for an edge. -/
def TagE (x : A) : Prop := (PGComp x ∧ PGIsEdge x) ∨ (¬ PGComp x ∧ ¬ PGProp x ∧ PGEdge x)
/-- The element stands for a property value. -/
def TagD (x : A) : Prop := ¬ TagE x ∧ ((PGComp x ∧ PGIsData x) ∨ (¬ PGComp x ∧ PGProp x))

/-- The number of the value an element stands for. -/
noncomputable def numV (x : A) : ℕ :=
  open Classical in if UsesC x then num l pgBitC x else num l pgBitA x

theorem valOf_eq (x : A) : valOf l x =
    open Classical in
    if TagE x then .edge (numV l x) else if TagD x then .data (numV l x) else .node (numV l x) := by
  classical
  have hE : relOf A pgIsEdge ![x] = decide (PGIsEdge x) := by
    rcases h : relOf A pgIsEdge ![x] with _ | _
    · have : ¬ PGIsEdge x := fun h' => by simp [(relOf_eq_true _ _).mpr h'] at h
      simp [this]
    · rw [eq_comm, decide_eq_true_iff]; exact (relOf_eq_true _ _).mp h
  have hD : relOf A pgIsData ![x] = decide (PGIsData x) := by
    rcases h : relOf A pgIsData ![x] with _ | _
    · have : ¬ PGIsData x := fun h' => by simp [(relOf_eq_true _ _).mpr h'] at h
      simp [this]
    · rw [eq_comm, decide_eq_true_iff]; exact (relOf_eq_true _ _).mp h
  unfold valOf numV TagE TagD UsesC readValue
  rw [hE, hD]
  by_cases hc : PGComp x <;> by_cases hp : PGProp x <;> by_cases he : PGEdge x <;>
    by_cases hie : PGIsEdge x <;> by_cases hid : PGIsData x <;>
    simp [hc, hp, he, hie, hid, TagE]

theorem valOf_eq_iff (x y : A) : valOf l x = valOf l y ↔
    (TagE x ↔ TagE y) ∧ (TagD x ↔ TagD y) ∧ numV l x = numV l y := by
  classical
  rw [valOf_eq, valOf_eq]
  have hx : TagD x → ¬ TagE x := fun h => h.1
  have hy : TagD y → ¬ TagE y := fun h => h.1
  by_cases a : TagE x <;> by_cases b : TagE y <;> by_cases c : TagD x <;> by_cases d : TagD y <;>
    simp_all

theorem valOf_eq_obj (x y : A) : valOf l x = (objOf l y).toValue ↔
    (TagE x ↔ PGEdge y) ∧ ¬ TagD x ∧ numV l x = num l pgBitA y := by
  classical
  rw [valOf_eq]
  unfold objOf
  have hx : TagD x → ¬ TagE x := fun h => h.1
  by_cases a : TagE x <;> by_cases b : PGEdge y <;> by_cases c : TagD x <;>
    simp_all [Obj.toValue]

theorem valOf_eq_data (x : A) (n : ℕ) : valOf l x = .data n ↔
    ¬ TagE x ∧ TagD x ∧ numV l x = n := by
  classical
  rw [valOf_eq]
  have hx : TagD x → ¬ TagE x := fun h => h.1
  by_cases a : TagE x <;> by_cases c : TagD x <;> simp_all

variable {l} (hl : IsListing A l) (hwf : Spec.WF A)
include hl hwf

/-- Every value occurring in the graph is the value of some element. -/
theorem exists_valOf {v : Value} (h : InGraph (inst l).graph v) : ∃ x, valOf l x = v := by
  classical
  have excl := hwf.2.2.1
  rcases v with n | e | d
  · obtain ⟨x, hx, rfl⟩ := (mem_nodes hl n).mp h
    obtain ⟨h1, h2, h3, h4, -⟩ := (excl x).1 hx
    exact ⟨x, by simp [valOf, h1, h2, h4]⟩
  · obtain ⟨s, t, h⟩ := h
    obtain ⟨x, hx, rfl, -, -⟩ := (mem_edges hl _ s t).mp h
    obtain ⟨h2, -, h4, -⟩ := (excl x).2.1 hx
    exact ⟨x, by simp [valOf, hx, h2, h4]⟩
  · obtain ⟨o, k, h⟩ := h
    obtain ⟨x, hx, -, -, rfl⟩ := (mem_props hl o k _).mp h
    obtain ⟨-, h4, -⟩ := (excl x).2.2.1 hx
    exact ⟨x, by simp [valOf, hx, h4]⟩

end Values

/-! ### Formulas for values -/

namespace Fml

/-- “`x` stands for an edge.” -/
noncomputable def tagEF {β : Type} (x : β) : Fml PG β :=
  or (and (rel1 pgComp x) (rel1 pgIsEdge x))
    (andL [not (rel1 pgComp x), not (rel1 pgProp x), rel1 pgEdge x])

/-- “`x` stands for a property value.” -/
noncomputable def tagDF {β : Type} (x : β) : Fml PG β :=
  and (not (tagEF x)) (or (and (rel1 pgComp x) (rel1 pgIsData x))
    (and (not (rel1 pgComp x)) (rel1 pgProp x)))

/-- “`x` reads its number in the third relation.” -/
noncomputable def usesCF {β : Type} (x : β) : Fml PG β :=
  and (not (rel1 pgComp x)) (rel1 pgProp x)

/-- “The number of the value of `x` is the number of `R` at `y`.” -/
noncomputable def numVEqF {β : Type} (x : β) (R : PG.Relations 2) (y : β) : Fml PG β :=
  and (imp (usesCF x) (numEqF pgBitC x R y)) (imp (not (usesCF x)) (numEqF pgBitA x R y))

/-- “`x` and `y` stand for the same value.” -/
noncomputable def valEqF {β : Type} (x y : β) : Fml PG β :=
  andL [iff (tagEF x) (tagEF y), iff (tagDF x) (tagDF y),
    and (imp (usesCF y) (numVEqF x pgBitC y)) (imp (not (usesCF y)) (numVEqF x pgBitA y))]

/-- “`c` stands for the value of the object that `e` stands for.” -/
noncomputable def valObjF {β : Type} (c e : β) : Fml PG β :=
  andL [iff (tagEF c) (rel1 pgEdge e), not (tagDF c), numVEqF c pgBitA e]

/-- “`c` stands for the property value of the property entry `r`.” -/
noncomputable def valDataF {β : Type} (c r : β) : Fml PG β :=
  andL [not (tagEF c), tagDF c, numVEqF c pgBitC r]

variable {A : Type} [PG.Structure A] {l : List A} (hl : IsListing A l) {β : Type} (v : β → A)

@[simp] theorem eval_tagEF (x : β) : (tagEF x).eval v ↔ TagE (v x) := by
  simp [tagEF, TagE, PGComp, PGIsEdge, PGProp, PGEdge]

@[simp] theorem eval_tagDF (x : β) : (tagDF x).eval v ↔ TagD (v x) := by
  simp [tagDF, TagD, PGComp, PGIsData, PGProp]

@[simp] theorem eval_usesCF (x : β) : (usesCF x).eval v ↔ UsesC (v x) := by
  simp [usesCF, UsesC, PGComp, PGProp]

include hl

theorem eval_numVEqF (x : β) (R : PG.Relations 2) (y : β) :
    (numVEqF x R y).eval v ↔ numV l (v x) = num l R (v y) := by
  classical
  unfold numV
  by_cases h : UsesC (v x) <;> simp [numVEqF, eval_numEqF hl, h]

theorem eval_valEqF (x y : β) : (valEqF x y).eval v ↔ valOf l (v x) = valOf l (v y) := by
  classical
  rw [valOf_eq_iff]
  have : numV l (v y) = if UsesC (v y) then num l pgBitC (v y) else num l pgBitA (v y) := rfl
  by_cases h : UsesC (v y) <;> simp [valEqF, eval_numVEqF hl, h, this]

theorem eval_valObjF (c e : β) : (valObjF c e).eval v ↔ valOf l (v c) = (objOf l (v e)).toValue := by
  rw [valOf_eq_obj]
  simp [valObjF, eval_numVEqF hl, PGEdge]

theorem eval_valDataF (c r : β) : (valDataF c r).eval v ↔ valOf l (v c) = .data (num l pgBitC (v r)) := by
  rw [valOf_eq_data]
  simp [valDataF, eval_numVEqF hl]

end Fml

/-! ### The query formulas -/

namespace Fml

/-- A formula about the position of `a` in `s`, false if `a` is not in `s`. -/
noncomputable def withIdx {β : Type} (s : List Attr) (a : Attr) (φ : Fin s.length → Fml PG β) :
    Fml PG β :=
  if h : s.idxOf a < s.length then φ ⟨s.idxOf a, h⟩ else fls

/-- A formula on tuples along `s₂`, read on tuples along `s₁`. -/
noncomputable def transport (s₁ s₂ : List Attr) (φ : Fml PG (Fin s₂.length)) :
    Fml PG (Fin s₁.length) :=
  ex s₂.length (and (sub φ Sum.inr)
    (andF s₂.length fun j => withIdx s₁ s₂[(j : ℕ)] fun i => eq (Sum.inr j) (Sum.inl i)))

/-- The translation of an attribute of an output list: the component `c`, the
objects `ξ` of the pattern's variables. -/
noncomputable def attrF {β : Type} (π : PathPattern) (N : ℕ) (a : Attr) (c : β)
    (ξ : Fin N → β) : Fml PG β :=
  match a with
  | .var x => if h : x ∈ π.fv ∧ x < N then valObjF c (ξ ⟨x, h.2⟩) else fls
  | .prop x k =>
      if h : x ∈ π.fv ∧ x < N then
        ex1 (andL [rel1 pgProp (Sum.inr ()), objMatchF (Sum.inr ()) (Sum.inl (ξ ⟨x, h.2⟩)),
          numConstF pgBitB (Sum.inr ()) k, valDataF (Sum.inl c) (Sum.inr ())])
      else fls

/-- The translation of a selection condition. -/
noncomputable def selF (s : List Attr) : SelCond → Fml PG (Fin s.length)
  | .eq a b => withIdx s a fun i => withIdx s b fun j => valEqF i j
  | .or θ₁ θ₂ => or (selF s θ₁) (selF s θ₂)
  | .and θ₁ θ₂ => and (selF s θ₁) (selF s θ₂)
  | .not θ => not (selF s θ)

/-- The positions of the left schema in a concatenation. -/
def finL (s₁ s₂ : List Attr) (i : Fin s₁.length) : Fin (s₁ ++ s₂).length :=
  ⟨i, by simp; omega⟩

/-- The positions of the right schema in a concatenation. -/
def finR (s₁ s₂ : List Attr) (j : Fin s₂.length) : Fin (s₁ ++ s₂).length :=
  ⟨s₁.length + j, by simp⟩

/-- The translation of a query: one free variable per attribute of the
schema. -/
noncomputable def queryF : (Q : Query) → Fml PG (Fin Q.sch.length)
  | .pat π Ω =>
      ex 2 (ex (varBound π) (and
        (sub (patF (varBound π) π) (Sum.elim Sum.inr fun j => Sum.inl (Sum.inr j)))
        (andF Ω.dedup.length fun i =>
          attrF π (varBound π) Ω.dedup[(i : ℕ)] (Sum.inl (Sum.inl i)) Sum.inr)))
  | .union Q₁ Q₂ => or (queryF Q₁) (transport Q₁.sch Q₂.sch (queryF Q₂))
  | .diff Q₁ Q₂ => and (queryF Q₁) (not (transport Q₁.sch Q₂.sch (queryF Q₂)))
  | .prod Q₁ Q₂ =>
      and (sub (queryF Q₁) (finL Q₁.sch Q₂.sch)) (sub (queryF Q₂) (finR Q₁.sch Q₂.sch))
  | .proj xs Q =>
      ex Q.sch.length (and (sub (queryF Q) Sum.inr)
        (andF xs.dedup.length fun j => withIdx Q.sch xs.dedup[(j : ℕ)] fun i =>
          valEqF (Sum.inl j) (Sum.inr i)))
  | .sel θ Q => and (queryF Q) (selF Q.sch θ)

variable {A : Type} [PG.Structure A] {β : Type} (v : β → A)

theorem eval_withIdx (s : List Attr) (a : Attr) (ha : a ∈ s) (φ : Fin s.length → Fml PG β) :
    (withIdx s a φ).eval v ↔ (φ ⟨s.idxOf a, List.idxOf_lt_length_iff.mpr ha⟩).eval v := by
  unfold withIdx
  rw [dif_pos (List.idxOf_lt_length_iff.mpr ha)]

theorem eval_transport (s₁ s₂ : List Attr) (h : ∀ a ∈ s₂, a ∈ s₁) (φ : Fml PG (Fin s₂.length))
    (c : Fin s₁.length → A) :
    (transport s₁ s₂ φ).eval c ↔
      φ.eval fun j => c ⟨s₁.idxOf s₂[(j : ℕ)], List.idxOf_lt_length_iff.mpr (h _ (List.getElem_mem _))⟩ := by
  have hm : ∀ j : Fin s₂.length, s₂[(j : ℕ)] ∈ s₂ := fun j => List.getElem_mem _
  simp only [transport, eval_ex, eval_and, eval_sub, eval_andF]
  constructor
  · rintro ⟨d, hd, heq⟩
    convert hd using 1
    funext j
    have := heq j
    rw [eval_withIdx _ _ _ (h _ (hm j))] at this
    simpa using this.symm
  · intro hφ
    refine ⟨_, hφ, fun j => ?_⟩
    rw [eval_withIdx _ _ _ (h _ (hm j))]
    simp

end Fml

/-! ### Correctness -/

section Correct

variable {A : Type} [PG.Structure A] {l : List A} (hl : IsListing A l) (hwf : Spec.WF A)
  (hG : (inst l).graph.WellFormed)

/-- What an attribute of an output list says about an assignment and a value. -/
def AttrSem (G : Graph) (a : Attr) (μ : Mapping) (w : Value) : Prop :=
  match a with
  | .var x => (μ x).map Obj.toValue = some w
  | .prop x k => (μ x).bind (fun o => (G.propOf o k).map Value.data) = some w

theorem pat_tuple_iff (G : Graph) (μ : Mapping) (Ω : List Attr) (g : Fin Ω.dedup.length → Value) :
    (Compatible G μ Ω ∧ tupleOf Ω.dedup (List.ofFn g) = projectOmega G μ Ω) ↔
      ∀ i : Fin Ω.dedup.length, AttrSem G Ω.dedup[(i : ℕ)] μ (g i) := by
  have hnd := List.nodup_dedup Ω
  constructor
  · rintro ⟨-, heq⟩ i
    have := congrFun heq Ω.dedup[(i : ℕ)]
    rw [tupleOf_getElem hnd rfl g i i.2] at this
    have hmem : Ω.dedup[(i : ℕ)] ∈ Ω := List.mem_dedup.mp (List.getElem_mem _)
    simp only [projectOmega, hmem, if_true] at this
    revert this
    rcases Ω.dedup[(i : ℕ)] with x | ⟨x, k⟩ <;> exact fun h => h.symm
  · intro h
    have hget : ∀ a ∈ Ω, ∃ i : Fin Ω.dedup.length, Ω.dedup[(i : ℕ)] = a := by
      intro a ha
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_dedup.mpr ha)
      exact ⟨⟨i, hi⟩, he⟩
    refine ⟨fun a ha => ?_, funext fun a => ?_⟩
    · obtain ⟨i, rfl⟩ := hget a ha
      have := h i
      revert this
      rcases Ω.dedup[(i : ℕ)] with x | ⟨x, k⟩
      · intro this
        obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.mp this
        exact ⟨o, ho⟩
      · intro this
        obtain ⟨o, ho, h'⟩ := Option.bind_eq_some_iff.mp this
        obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp h'
        exact ⟨o, w, ho, hw⟩
    · by_cases ha : a ∈ Ω
      · obtain ⟨i, rfl⟩ := hget a ha
        rw [tupleOf_getElem hnd rfl g i i.2]
        simp only [projectOmega, ha, if_true]
        have := h i
        revert this
        rcases Ω.dedup[(i : ℕ)] with x | ⟨x, k⟩ <;> exact fun h => h.symm
      · rw [tupleOf_not_mem _ _ (fun h' => ha (List.mem_dedup.mp h'))]
        simp [projectOmega, ha]

include hl hwf in
/-- Objects for the variables of a match. -/
theorem exists_xi (N : ℕ) (π : PathPattern) (hw : π.WellFormed) {p : Path} {μ : Mapping}
    (hp : (p, μ) ∈ π.sem (inst l).graph) (d : A) :
    ∃ ξ : Fin N → A, ∀ x (hx : x < N), x ∈ π.fv → μ x = some (objOf l (ξ ⟨x, hx⟩)) := by
  classical
  refine ⟨fun x => if h : (μ x).isSome then
    Classical.choose (exists_objOf hl hwf (sem_obj π p μ hp x _ (Option.some_get h).symm))
    else d, fun x hx hfv => ?_⟩
  have hsome := (sem_dom π hw p μ hp x).mpr hfv
  simp only [hsome, ↓reduceDIte]
  rw [Classical.choose_spec (exists_objOf hl hwf (sem_obj π p μ hp x _
    (Option.some_get hsome).symm)), Option.some_get]

include hl hwf hG in
theorem eval_attrF (π : PathPattern) (N : ℕ) (hV : ∀ x ∈ π.fv, x < N) (a : Attr) {β : Type}
    (c : β) (ξ : Fin N → β) (v : β → A) (μ : Mapping)
    (hdom : ∀ x, (μ x).isSome ↔ x ∈ π.fv)
    (hμ : ∀ x (hx : x < N), x ∈ π.fv → μ x = some (objOf l (v (ξ ⟨x, hx⟩)))) :
    (attrF π N a c ξ).eval v ↔ AttrSem (inst l).graph a μ (valOf l (v c)) := by
  rcases a with x | ⟨x, k⟩
  · simp only [attrF, AttrSem]
    split_ifs with h
    · rw [eval_valObjF hl, hμ x h.2 h.1]
      simp [eq_comm]
    · simp only [eval_fls, false_iff]
      intro h'
      have hs : (μ x).isSome := by
        rcases hx : μ x with _ | o
        · rw [hx] at h'; simp at h'
        · simp
      have hfv := (hdom x).mp hs
      exact h ⟨hfv, hV x hfv⟩
  · simp only [attrF, AttrSem]
    split_ifs with h
    · rw [hμ x h.2 h.1]
      simp only [eval_ex1, eval_andL, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, eval_rel1, eval_objMatchF hl, eval_numConstF hl _ hwf.1,
        eval_valDataF hl, Sum.elim_inl, Sum.elim_inr, Option.bind_some]
      constructor
      · rintro ⟨r, hr, hro, hrk, hval⟩
        rw [hval, Option.map_eq_some_iff]
        refine ⟨_, (propOf_eq_some_iff hG _ _ _).mpr ((mem_props hl _ _ _).mpr ⟨r, hr, hro, hrk, rfl⟩),
          rfl⟩
      · intro h'
        obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.mp h'
        obtain ⟨r, hr, hro, hrk, rfl⟩ := (mem_props hl _ _ _).mp ((propOf_eq_some_iff hG _ _ _).mp hw)
        exact ⟨r, hr, hro, hrk, hwv.symm⟩
    · simp only [eval_fls, false_iff]
      intro h'
      have hs : (μ x).isSome := by
        rcases hx : μ x with _ | o
        · rw [hx] at h'; simp at h'
        · simp
      have hfv := (hdom x).mp hs
      exact h ⟨hfv, hV x hfv⟩

/-- A tuple defined on a schema, with given values on it. -/
theorem tuple_eq_of {s : List Attr} (hnd : s.Nodup) (t : Tuple) (hdom : ∀ a, (t a).isSome ↔ a ∈ s)
    (g : Fin s.length → Value) (h : ∀ i : Fin s.length, t s[(i : ℕ)] = some (g i)) :
    t = tupleOf s (List.ofFn g) := by
  funext a
  by_cases ha : a ∈ s
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [tupleOf_getElem hnd rfl g i hi]; exact h ⟨i, hi⟩
  · rw [tupleOf_not_mem s _ ha]
    exact Option.not_isSome_iff_eq_none.mp fun h' => ha ((hdom a).mp h')

include hl hwf hG in
theorem tuple_rep (Q : Query) (hQ : Q.WellFormed) (t : Tuple) (ht : t ∈ Q.eval (inst l).graph) :
    ∃ b : Fin Q.sch.length → A, t = tupleOf Q.sch (List.ofFn (valOf l ∘ b)) := by
  have hdom := eval_dom Q hQ t ht
  have hval : ∀ i : Fin Q.sch.length, ∃ x, some (valOf l x) = t Q.sch[(i : ℕ)] := by
    intro i
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((hdom _).mpr (List.getElem_mem i.2))
    obtain ⟨x, hx⟩ := exists_valOf hl hwf (eval_inGraph hG Q t ht _ w hw)
    exact ⟨x, by rw [hx, hw]⟩
  choose b hb using hval
  exact ⟨b, tuple_eq_of (sch_nodup Q hQ) t hdom _ fun i => (hb i).symm⟩

theorem tupleOf_transport {s₁ s₂ : List Attr} (hnd₁ : s₁.Nodup) (hnd₂ : s₂.Nodup)
    (h : ∀ a, a ∈ s₁ ↔ a ∈ s₂) (g : Fin s₁.length → Value) :
    tupleOf s₁ (List.ofFn g) = tupleOf s₂ (List.ofFn fun j =>
      g ⟨s₁.idxOf s₂[(j : ℕ)], List.idxOf_lt_length_iff.mpr ((h _).mpr (List.getElem_mem _))⟩) := by
  funext a
  by_cases ha : a ∈ s₂
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [tupleOf_getElem hnd₂ rfl _ j hj]
    have hi : s₁.idxOf s₂[(j : ℕ)] < s₁.length := List.idxOf_lt_length_iff.mpr ((h _).mpr ha)
    have := tupleOf_getElem hnd₁ rfl g _ hi
    rw [List.getElem_idxOf hi] at this
    exact this
  · rw [tupleOf_not_mem _ _ ha, tupleOf_not_mem _ _ (fun h' => ha ((h a).mp h'))]

include hl in
theorem eval_selF (s : List Attr) (hnd : s.Nodup) (θ : SelCond) (hθ : ∀ a ∈ θ.attrs, a ∈ s)
    (c : Fin s.length → A) :
    (selF s θ).eval c ↔ θ.eval (tupleOf s (List.ofFn (valOf l ∘ c))) := by
  induction θ with
  | eq a b =>
    have ha : a ∈ s := hθ a (by simp [SelCond.attrs])
    have hb : b ∈ s := hθ b (by simp [SelCond.attrs])
    simp only [selF, SelCond.eval]
    rw [eval_withIdx _ _ _ ha, eval_withIdx _ _ _ hb, eval_valEqF hl,
      tupleOf_apply hnd rfl, tupleOf_apply hnd rfl,
      dif_pos (List.idxOf_lt_length_iff.mpr ha), dif_pos (List.idxOf_lt_length_iff.mpr hb)]
    simp
  | or θ₁ θ₂ ih₁ ih₂ =>
    simp only [SelCond.attrs, List.mem_append] at hθ
    simp only [selF, eval_or, SelCond.eval, ih₁ fun a h => hθ a (Or.inl h),
      ih₂ fun a h => hθ a (Or.inr h)]
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [SelCond.attrs, List.mem_append] at hθ
    simp only [selF, eval_and, SelCond.eval, ih₁ fun a h => hθ a (Or.inl h),
      ih₂ fun a h => hθ a (Or.inr h)]
  | not θ ih =>
    simp only [selF, eval_not, SelCond.eval, ih hθ]

theorem tupleOf_append {s₁ s₂ : List Attr} (hnd : (s₁ ++ s₂).Nodup)
    (g : Fin (s₁ ++ s₂).length → Value) :
    tupleOf (s₁ ++ s₂) (List.ofFn g) = fun a =>
      match tupleOf s₁ (List.ofFn (g ∘ finL s₁ s₂)) a with
      | some v => some v
      | none => tupleOf s₂ (List.ofFn (g ∘ finR s₁ s₂)) a := by
  have hnd₁ := (List.nodup_append.mp hnd).1
  have hnd₂ := (List.nodup_append.mp hnd).2.1
  have hdis := (List.nodup_append.mp hnd).2.2
  funext a
  by_cases ha₁ : a ∈ s₁
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha₁
    rw [tupleOf_getElem hnd₁ rfl _ i hi]
    have h1 : (s₁ ++ s₂)[i]'(by simp; omega) = s₁[i] := List.getElem_append_left hi
    have := tupleOf_getElem hnd rfl g i (by simp; omega)
    rw [h1] at this
    rw [this]
    rfl
  · rw [tupleOf_not_mem _ _ ha₁]
    by_cases ha₂ : a ∈ s₂
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha₂
      rw [tupleOf_getElem hnd₂ rfl _ j hj]
      have h1 : (s₁ ++ s₂)[s₁.length + j]'(by simp; omega) = s₂[j] := by
        rw [List.getElem_append_right (by omega)]
        simp
      have := tupleOf_getElem hnd rfl g (s₁.length + j) (by simp; omega)
      rw [h1] at this
      rw [this]
      rfl
    · rw [tupleOf_not_mem _ _ ha₂, tupleOf_not_mem _ _ (by simp [ha₁, ha₂])]

include hl hwf hG in
theorem eval_queryF : ∀ (Q : Query), Q.WellFormed → ∀ c : Fin Q.sch.length → A,
    (queryF Q).eval c ↔ tupleOf Q.sch (List.ofFn (valOf l ∘ c)) ∈ Q.eval (inst l).graph
  | .pat π Ω, hw, c => by
    have hV := varsLt_varBound π
    have hVfv := varsLt_fv π hV
    simp only [queryF, eval_ex, eval_and, eval_sub, eval_andF, Query.eval, Set.mem_setOf_eq]
    constructor
    · rintro ⟨st, ξ, hpat, hattr⟩
      rw [eval_patF hl hwf hG _ π hw hV] at hpat
      obtain ⟨p, μ, hp, -, -, hμ⟩ := hpat
      refine ⟨p, μ, hp, (pat_tuple_iff _ μ Ω _).mpr fun i => ?_⟩
      exact (eval_attrF hl hwf hG π _ hVfv _ _ Sum.inr (Sum.elim (Sum.elim c st) ξ) μ
        (sem_dom π hw p μ hp) hμ).mp (hattr i)
    · rintro ⟨p, μ, hp, hct⟩
      have hattr := (pat_tuple_iff _ μ Ω _).mp hct
      obtain ⟨s0, -, hs0⟩ := (mem_nodes hl _).mp (sem_ends hG π p μ hp).1
      obtain ⟨t0, -, ht0⟩ := (mem_nodes hl _).mp (sem_ends hG π p μ hp).2
      obtain ⟨ξ, hξ⟩ := exists_xi hl hwf (varBound π) π hw hp s0
      refine ⟨![s0, t0], ξ, ?_, fun i => ?_⟩
      · rw [eval_patF hl hwf hG _ π hw hV]
        exact ⟨p, μ, hp, hs0.symm, ht0.symm, hξ⟩
      · exact (eval_attrF hl hwf hG π _ hVfv _ _ Sum.inr (Sum.elim (Sum.elim c ![s0, t0]) ξ) μ
          (sem_dom π hw p μ hp) hξ).mpr (hattr i)
  | .union Q₁ Q₂, ⟨h₁, h₂, he⟩, c => by
    revert c
    show ∀ c : Fin Q₁.sch.length → A,
      (or (queryF Q₁) (transport Q₁.sch Q₂.sch (queryF Q₂))).eval c ↔
        tupleOf Q₁.sch (List.ofFn (valOf l ∘ c)) ∈ Q₁.eval (inst l).graph ∪ Q₂.eval (inst l).graph
    intro c
    rw [eval_or, eval_queryF Q₁ h₁, eval_transport _ _ (fun a ha => (he a).mpr ha), eval_queryF Q₂ h₂,
      Set.mem_union]
    refine or_congr Iff.rfl ?_
    rw [tupleOf_transport (sch_nodup Q₁ h₁) (sch_nodup Q₂ h₂) he]
    rfl
  | .diff Q₁ Q₂, ⟨h₁, h₂, he⟩, c => by
    revert c
    show ∀ c : Fin Q₁.sch.length → A,
      (queryF Q₁).eval c ∧ ¬ (transport Q₁.sch Q₂.sch (queryF Q₂)).eval c ↔
        tupleOf Q₁.sch (List.ofFn (valOf l ∘ c)) ∈ Q₁.eval (inst l).graph \ Q₂.eval (inst l).graph
    intro c
    rw [eval_queryF Q₁ h₁, eval_transport _ _ (fun a ha => (he a).mpr ha), eval_queryF Q₂ h₂,
      Set.mem_diff]
    refine and_congr Iff.rfl (not_congr ?_)
    rw [tupleOf_transport (sch_nodup Q₁ h₁) (sch_nodup Q₂ h₂) he]
    rfl
  | .prod Q₁ Q₂, ⟨h₁, h₂, hd⟩, c => by
    revert c
    show ∀ c : Fin (Q₁.sch ++ Q₂.sch).length → A,
      (queryF Q₁).eval (c ∘ finL Q₁.sch Q₂.sch) ∧ (queryF Q₂).eval (c ∘ finR Q₁.sch Q₂.sch) ↔
        tupleOf (Q₁.sch ++ Q₂.sch) (List.ofFn (valOf l ∘ c)) ∈
          {t | ∃ t₁ ∈ Q₁.eval (inst l).graph, ∃ t₂ ∈ Q₂.eval (inst l).graph,
            t = fun a => match t₁ a with
              | some v => some v
              | none => t₂ a}
    intro c
    have hnd : (Q₁.sch ++ Q₂.sch).Nodup := sch_nodup (.prod Q₁ Q₂) ⟨h₁, h₂, hd⟩
    rw [eval_queryF Q₁ h₁, eval_queryF Q₂ h₂, Set.mem_setOf_eq]
    constructor
    · rintro ⟨ht₁, ht₂⟩
      exact ⟨_, ht₁, _, ht₂, tupleOf_append hnd _⟩
    · rintro ⟨t₁, ht₁, t₂, ht₂, heq⟩
      have e₁ : t₁ = tupleOf Q₁.sch (List.ofFn (valOf l ∘ c ∘ finL Q₁.sch Q₂.sch)) := by
        refine tuple_eq_of (sch_nodup Q₁ h₁) t₁ (eval_dom Q₁ h₁ t₁ ht₁) _ fun i => ?_
        have hi : (i : ℕ) < (Q₁.sch ++ Q₂.sch).length := by simp; omega
        have := congrFun heq (Q₁.sch ++ Q₂.sch)[(i : ℕ)]
        rw [tupleOf_getElem hnd rfl _ _ hi] at this
        have h1 : (Q₁.sch ++ Q₂.sch)[(i : ℕ)] = Q₁.sch[(i : ℕ)] := List.getElem_append_left i.2
        rw [h1] at this
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
          ((eval_dom Q₁ h₁ t₁ ht₁ _).mpr (List.getElem_mem i.2))
        rw [hw] at this
        simp only at this
        rw [hw, ← this]
        rfl
      have e₂ : t₂ = tupleOf Q₂.sch (List.ofFn (valOf l ∘ c ∘ finR Q₁.sch Q₂.sch)) := by
        refine tuple_eq_of (sch_nodup Q₂ h₂) t₂ (eval_dom Q₂ h₂ t₂ ht₂) _ fun j => ?_
        have hj : Q₁.sch.length + (j : ℕ) < (Q₁.sch ++ Q₂.sch).length := by simp
        have := congrFun heq (Q₁.sch ++ Q₂.sch)[Q₁.sch.length + (j : ℕ)]
        rw [tupleOf_getElem hnd rfl _ _ hj] at this
        have h1 : (Q₁.sch ++ Q₂.sch)[Q₁.sch.length + (j : ℕ)] = Q₂.sch[(j : ℕ)] := by
          rw [List.getElem_append_right (by omega)]
          simp
        rw [h1] at this
        have hn : t₁ Q₂.sch[(j : ℕ)] = none := by
          refine Option.not_isSome_iff_eq_none.mp fun h' => ?_
          exact hd _ ((eval_dom Q₁ h₁ t₁ ht₁ _).mp h') (List.getElem_mem j.2)
        rw [hn] at this
        simp only at this
        rw [← this]
        rfl
      rw [e₁] at ht₁
      rw [e₂] at ht₂
      exact ⟨ht₁, ht₂⟩
  | .proj xs Q, ⟨h, hxs⟩, c => by
    revert c
    show ∀ c : Fin xs.dedup.length → A,
      (ex Q.sch.length (and (sub (queryF Q) Sum.inr)
        (andF xs.dedup.length fun j => withIdx Q.sch xs.dedup[(j : ℕ)] fun i =>
          valEqF (Sum.inl j) (Sum.inr i)))).eval c ↔
        tupleOf xs.dedup (List.ofFn (valOf l ∘ c)) ∈
          {t | ∃ t' ∈ Q.eval (inst l).graph, t = fun a => if a ∈ xs then t' a else none}
    intro c
    have hnd := sch_nodup Q h
    have hm : ∀ j : Fin xs.dedup.length, xs.dedup[(j : ℕ)] ∈ Q.sch :=
      fun j => hxs _ (List.mem_dedup.mp (List.getElem_mem _))
    simp only [eval_ex, eval_and, eval_sub, eval_andF, Set.mem_setOf_eq]
    have hj : ∀ (b : Fin Q.sch.length → A) (j : Fin xs.dedup.length),
        (withIdx Q.sch xs.dedup[(j : ℕ)] fun i => valEqF (Sum.inl j) (Sum.inr i)).eval
          (Sum.elim c b) ↔
        valOf l (c j) = valOf l (b ⟨Q.sch.idxOf xs.dedup[(j : ℕ)],
          List.idxOf_lt_length_iff.mpr (hm j)⟩) := by
      intro b j
      rw [eval_withIdx _ _ _ (hm j), eval_valEqF hl]
      rfl
    simp only [hj]
    constructor
    · rintro ⟨b, hb, heq⟩
      rw [Function.comp_def, eval_queryF Q h] at hb
      refine ⟨_, hb, funext fun a => ?_⟩
      by_cases ha : a ∈ xs
      · obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem (List.mem_dedup.mpr ha)
        rw [if_pos ha, tupleOf_getElem (List.nodup_dedup xs) rfl _ _ hj',
          tupleOf_apply hnd rfl, dif_pos (List.idxOf_lt_length_iff.mpr (hm ⟨j, hj'⟩))]
        simp only [Function.comp_apply]
        rw [heq ⟨j, hj'⟩]
        rfl
      · rw [if_neg ha, tupleOf_not_mem _ _ (fun h' => ha (List.mem_dedup.mp h'))]
    · rintro ⟨t', ht', heq⟩
      obtain ⟨b, rfl⟩ := tuple_rep hl hwf hG Q h t' ht'
      refine ⟨b, ?_, fun j => ?_⟩
      · rw [Function.comp_def, eval_queryF Q h]
        exact ht'
      · have := congrFun heq xs.dedup[(j : ℕ)]
        rw [tupleOf_getElem (List.nodup_dedup xs) rfl _ _ j.2,
          if_pos (List.mem_dedup.mp (List.getElem_mem _)), tupleOf_apply hnd rfl,
          dif_pos (List.idxOf_lt_length_iff.mpr (hm j))] at this
        exact Option.some.inj this
  | .sel θ Q, ⟨h, hθ⟩, c => by
    revert c
    show ∀ c : Fin Q.sch.length → A,
      (queryF Q).eval c ∧ (selF Q.sch θ).eval c ↔
        tupleOf Q.sch (List.ofFn (valOf l ∘ c)) ∈
          {t | t ∈ Q.eval (inst l).graph ∧ θ.eval t}
    intro c
    rw [eval_queryF Q h, eval_selF hl Q.sch (sch_nodup Q h) θ hθ]
    rfl

end Correct

end GQLProof
