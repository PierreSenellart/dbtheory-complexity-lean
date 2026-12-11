import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.PSpace
import DescriptiveComplexity.Syntax

/-!
# Answering datalog^○◇ queries over finite structures

For a fixed well-formed datalog^○◇ query `q = (π, G)`, an input `I = (D, d̄, ℓ)` of the
answering problem (`Problem.Instance`) is encoded as a finite structure over the
relational vocabulary `Spec.L q`:

* the timeline: one element per slice of `D`, marked by `time`, and ordered by the
  strict linear order `lt` (slice `l + i` is the element of rank `i`);
* the objects: one element per distinct object occurring in an atom of `D` or in `d̄`;
* the padding: `Problem.size I` elements marked by `pad`, the size of the input in unary;
* for every EDB relation symbol `R` of `π` of arity `m`, an `(m+1)`-ary relation
  `edb R m`, holding of `(t, e₁, …, eₘ)` when `R(e₁, …, eₘ)` belongs to the slice `t`;
* `now`, marking the time point `ℓ` (no element is marked when `ℓ ∉ tem(D)`);
* `goal i` for `i < k` (`k` the arity of `G`), marking the `i`-th object of `d̄`;
* `bad`, a nullary relation, holding when an atom of `D` is not over `EDB(π)` with the
  arity used in `π`, or when the length of `d̄` is not `k`.

The problem `Spec.problem q` reads the time points as the integers `0, …, n - 1` given by
their ranks in `lt`, and asks for the certain answer over the timeline `ℤ`, with the same
semantics as `Problem.CertainAnswer` (`Spec.GCertain`, generic in the type of objects).
-/

open FirstOrder FirstOrder.Language Structure DescriptiveComplexity

namespace Spec

open Problem

/-! ## Schema of a query -/

/-- The EDB relation symbols of a query, each with the arity it is used with in `π`. -/
def edbSyms (q : Query) : List (ℕ × ℕ) :=
  (q.atoms.filter (fun a => decide (a.rel ∉ q.idb))).map (fun a => (a.rel, a.args.length))

/-- The arity of the goal predicate `G` (the length of the arguments of the first atom of
`π` over `G`, and `0` if there is none). -/
def goalArity (q : Query) : ℕ :=
  match q.atoms.find? (fun a => decide (a.rel = q.goal)) with
  | some a => a.args.length
  | none => 0

theorem mem_edbSyms (q : Query) (R m : ℕ) :
    (R, m) ∈ edbSyms q ↔ q.IsEDB R ∧ q.HasArity R m := by
  simp only [edbSyms, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
    Query.IsEDB, Query.HasArity]
  constructor
  · rintro ⟨a, ⟨ha, hi⟩, rfl, rfl⟩
    exact ⟨⟨⟨a, ha, rfl⟩, hi⟩, a, ha, rfl, rfl⟩
  · rintro ⟨⟨-, hi⟩, a, ha, rfl, rfl⟩
    exact ⟨a, ⟨ha, hi⟩, rfl, rfl⟩

theorem hasArity_goalArity (q : Query) (hq : q.WellFormed) : q.HasArity q.goal (goalArity q) := by
  have hex : ∃ a ∈ q.atoms, a.rel = q.goal := by
    obtain ⟨r, hr, hg⟩ := List.mem_map.mp hq.2.2
    exact ⟨r.head, List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_self⟩, hg⟩
  unfold goalArity
  split
  · next a h =>
    have := List.find?_some h
    exact ⟨a, List.mem_of_find?_eq_some h, by simpa using this, rfl⟩
  · next h =>
    obtain ⟨a, ha, hg⟩ := hex
    exact absurd hg (by simpa using List.find?_eq_none.mp h a ha)

theorem hasArity_goal_iff (q : Query) (hq : q.WellFormed) (n : ℕ) :
    q.HasArity q.goal n ↔ n = goalArity q := by
  constructor
  · rintro ⟨a, ha, hg, hn⟩
    obtain ⟨b, hb, hbg, hbn⟩ := hasArity_goalArity q hq
    rw [← hn, ← hbn]
    exact hq.1 a ha b hb (hg.trans hbg.symm)
  · rintro rfl
    exact hasArity_goalArity q hq

/-! ## The vocabulary -/

/-- The relation symbols of the vocabulary for the query `q`, indexed by their arity. -/
inductive Rel (q : Param) : ℕ → Type
  /-- `time x`: `x` is a time point of the timeline `tem(D)`. -/
  | time : Rel q 1
  /-- `lt x y`: the time point `x` is before the time point `y`. -/
  | lt : Rel q 2
  /-- `now x`: `x` is the time point `ℓ`. -/
  | now : Rel q 1
  /-- `pad x`: `x` is a padding element. -/
  | pad : Rel q 1
  /-- `bad`: the input is ill-typed (an atom outside the schema `EDB(π)`, or a tuple whose
  length is not the arity of `G`). -/
  | bad : Rel q 0
  /-- `goal i x`: `x` is the `i`-th object of the tuple `d̄`. -/
  | goal : Fin (goalArity q.1) → Rel q 1
  /-- `edb R m (t, e₁, …, eₘ)`: the atom `R(e₁, …, eₘ)` belongs to the slice `t`, for an
  EDB relation symbol `R` of `π` of arity `m`. -/
  | edb (R m : ℕ) : (R, m) ∈ edbSyms q.1 → Rel q (m + 1)

/-- The relational vocabulary for the query `q`. -/
def L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

/-- `L q` has no function symbols. -/
instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ## Semantics, generic in the type of objects -/

/-- A temporal database over a type `O` of objects: its EDB atoms at every time point of
`ℤ`, and its active domain. -/
structure TDB (O : Type) where
  /-- `fact t R ds`: the atom `R(ds)` belongs to the slice at time `t`. -/
  fact : ℤ → ℕ → List O → Prop
  /-- The active domain. -/
  dom : O → Prop

variable {O O' : Type}

/-- As `Problem.Holds`, for a temporal database over `O`. -/
def GHolds (q : Query) (D : TDB O) (E : ℤ → ℕ → List O → Prop)
    (t : ℤ) (R : ℕ) (args : List O) : Prop :=
  (R ∈ q.idb ∧ E t R args) ∨ (R ∉ q.idb ∧ D.fact t R args)

/-- As `Problem.IsModel`, for a temporal database over `O`. -/
def GIsModel (q : Query) (D : TDB O) (E : ℤ → ℕ → List O → Prop) : Prop :=
  (∀ t R args, E t R args →
      R ∈ q.idb ∧ q.HasArity R args.length ∧ ∀ d ∈ args, D.dom d) ∧
  (∀ r ∈ q.rules, ∀ t : ℤ, ∀ ν : ℕ → O, (∀ v ∈ r.vars, D.dom (ν v)) →
      (∀ l ∈ r.body,
        evalOps (fun t' => GHolds q D E t' l.atom.rel (l.atom.args.map ν)) l.ops t) →
      GHolds q D E t r.head.rel (r.head.args.map ν))

/-- As `Problem.CertainAnswer`, for a temporal database over `O`: `G(tuple)` holds at `ℓ`
in every model. -/
def GCertain (q : Query) (D : TDB O) (ℓ : ℤ) (tuple : List O) : Prop :=
  ∀ E : ℤ → ℕ → List O → Prop, GIsModel q D E → E ℓ q.goal tuple

/-- The temporal database of a concrete input. -/
def tdbOf (I : Instance) : TDB ℕ := ⟨I.Fact, I.InDomain⟩

theorem certainAnswer_iff (q : Query) (I : Instance) :
    CertainAnswer q I ↔ GCertain q (tdbOf I) I.time I.tuple := Iff.rfl

/-! ## Transport along a correspondence of objects and a shift of time -/

theorem evalOps_shift (P Q : ℤ → Prop) (δ : ℤ) (h : ∀ t, P t ↔ Q (t - δ)) :
    ∀ (os : List Op) (t : ℤ), evalOps P os t ↔ evalOps Q os (t - δ)
  | [], t => h t
  | Op.next :: os, t => by
    simp only [evalOps]
    rw [evalOps_shift P Q δ h os, show t + 1 - δ = t - δ + 1 by ring]
  | Op.prev :: os, t => by
    simp only [evalOps]
    rw [evalOps_shift P Q δ h os, show t - 1 - δ = t - δ - 1 by ring]
  | Op.future :: os, t => by
    simp only [evalOps]
    constructor
    · rintro ⟨t', ht, hp⟩
      exact ⟨t' - δ, by omega, (evalOps_shift P Q δ h os t').mp hp⟩
    · rintro ⟨t', ht, hp⟩
      refine ⟨t' + δ, by omega, (evalOps_shift P Q δ h os (t' + δ)).mpr ?_⟩
      simpa using hp
  | Op.past :: os, t => by
    simp only [evalOps]
    constructor
    · rintro ⟨t', ht, hp⟩
      exact ⟨t' - δ, by omega, (evalOps_shift P Q δ h os t').mp hp⟩
    · rintro ⟨t', ht, hp⟩
      refine ⟨t' + δ, by omega, (evalOps_shift P Q δ h os (t' + δ)).mpr ?_⟩
      simpa using hp

/-- A correspondence between two temporal databases: a bijection between their active
domains, given as a relation, that maps the atoms at time `t` of the first to the atoms
at time `t - δ` of the second. -/
structure Corr (D : TDB O) (D' : TDB O') (δ : ℤ) where
  /-- The bijection between the active domains. -/
  rel : O → O' → Prop
  /-- Only objects of the active domain of `D` are related. -/
  dom_left : ∀ x y, rel x y → D.dom x
  /-- Only objects of the active domain of `D'` are related. -/
  dom_right : ∀ x y, rel x y → D'.dom y
  /-- The relation is functional. -/
  func : ∀ x y y', rel x y → rel x y' → y = y'
  /-- The relation is injective. -/
  inj : ∀ x x' y, rel x y → rel x' y → x = x'
  /-- Every object of the active domain of `D` is related. -/
  total : ∀ x, D.dom x → ∃ y, rel x y
  /-- Every object of the active domain of `D'` is related. -/
  surj : ∀ y, D'.dom y → ∃ x, rel x y
  /-- The atoms at time `t` of `D` are those at time `t - δ` of `D'`. -/
  fact : ∀ t R xs ys, List.Forall₂ rel xs ys → (D.fact t R xs ↔ D'.fact (t - δ) R ys)

namespace Corr

variable {D : TDB O} {D' : TDB O'} {δ : ℤ}

/-- The inverse correspondence. -/
def symm (C : Corr D D' δ) : Corr D' D (-δ) where
  rel y x := C.rel x y
  dom_left y x h := C.dom_right x y h
  dom_right y x h := C.dom_left x y h
  func y x x' h h' := C.inj x x' y h h'
  inj y y' x h h' := C.func x y y' h h'
  total y hy := C.surj y hy
  surj x hx := C.total x hx
  fact t R ys xs h := by
    rw [C.fact (t - -δ) R xs ys (List.Forall₂.flip h), sub_neg_eq_add, add_sub_cancel_right]

theorem forall₂_func (C : Corr D D' δ) :
    ∀ {xs : List O} {ys ys' : List O'}, List.Forall₂ C.rel xs ys →
      List.Forall₂ C.rel xs ys' → ys = ys'
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [C.func _ _ _ h1 h2, C.forall₂_func t1 t2]

theorem forall₂_dom_left (C : Corr D D' δ) :
    ∀ {xs : List O} {ys : List O'}, List.Forall₂ C.rel xs ys → ∀ x ∈ xs, D.dom x
  | [], [], _ => by simp
  | _ :: _, _ :: _, .cons h1 t1 => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact C.dom_left _ _ h1
    · exact C.forall₂_dom_left t1 x hx

theorem transport [Nonempty O'] (C : Corr D D' δ) (q : Query) (ℓ : ℤ) (xs : List O)
    (ys : List O') (hxy : List.Forall₂ C.rel xs ys) :
    GCertain q D ℓ xs → GCertain q D' (ℓ - δ) ys := by
  classical
  intro h E' hE'
  let E : ℤ → ℕ → List O → Prop := fun t R as => ∃ bs, List.Forall₂ C.rel as bs ∧ E' (t - δ) R bs
  have key : ∀ (ν : ℕ → O) (ν' : ℕ → O') (args : List ℕ), (∀ v ∈ args, C.rel (ν v) (ν' v)) →
      ∀ t R, GHolds q D E t R (args.map ν) ↔ GHolds q D' E' (t - δ) R (args.map ν') := by
    intro ν ν' args hargs t R
    have hf : List.Forall₂ C.rel (args.map ν) (args.map ν') := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr hargs
    simp only [GHolds]
    refine or_congr (and_congr Iff.rfl ⟨?_, fun he => ⟨_, hf, he⟩⟩) (and_congr Iff.rfl
      (C.fact t R _ _ hf))
    rintro ⟨bs, hbs, he⟩
    rwa [C.forall₂_func hf hbs]
  have hE : GIsModel q D E := by
    refine ⟨?_, ?_⟩
    · rintro t R as ⟨bs, hbs, he⟩
      obtain ⟨h1, h2, -⟩ := hE'.1 _ _ _ he
      exact ⟨h1, hbs.length_eq ▸ h2, C.forall₂_dom_left hbs⟩
    · intro r hr t ν hν hbody
      let ν' : ℕ → O' := fun v =>
        if hv : ∃ y, C.rel (ν v) y then hv.choose else Classical.arbitrary O'
      have hrel : ∀ v ∈ r.vars, C.rel (ν v) (ν' v) := by
        intro v hv
        have hex := C.total _ (hν v hv)
        simp only [ν', hex, ↓reduceDIte]
        exact hex.choose_spec
      have hbodyv : ∀ l ∈ r.body, ∀ v ∈ l.atom.args, v ∈ r.vars := by
        intro l hl v hv
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, hv⟩)
      have hhead : ∀ v ∈ r.head.args, v ∈ r.vars := fun v hv => List.mem_append_left _ hv
      have := hE'.2 r hr (t - δ) ν' (fun v hv => C.dom_right _ _ (hrel v hv)) (by
        intro l hl
        exact (evalOps_shift _ _ δ
          (key ν ν' _ (fun v hv => hrel v (hbodyv l hl v hv)) · _) l.ops t).mp (hbody l hl))
      exact (key ν ν' _ (fun v hv => hrel v (hhead v hv)) t _).mpr this
  obtain ⟨bs, hbs, he⟩ := h E hE
  rwa [C.forall₂_func hbs hxy] at he

theorem certain_iff [Nonempty O] [Nonempty O'] (C : Corr D D' δ) (q : Query) (ℓ : ℤ)
    (xs : List O) (ys : List O') (hxy : List.Forall₂ C.rel xs ys) :
    GCertain q D ℓ xs ↔ GCertain q D' (ℓ - δ) ys := by
  refine ⟨C.transport q ℓ xs ys hxy, fun h => ?_⟩
  have := C.symm.transport q (ℓ - δ) ys xs (List.Forall₂.flip (R := fun y x => C.rel x y) hxy) h
  rwa [sub_neg_eq_add, sub_add_cancel] at this

end Corr

theorem forall₂_graph {α β : Type} (f : α → β) (P : α → Prop) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun a b => b = f a ∧ P a) xs ys →
      ys = xs.map f
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h t => by rw [h.1, forall₂_graph f P t, List.map_cons]

theorem forall₂_graph_of {α β : Type} (f : α → β) (P : α → Prop) :
    ∀ {xs : List α}, (∀ x ∈ xs, P x) → List.Forall₂ (fun a b => b = f a ∧ P a) xs (xs.map f)
  | [], _ => .nil
  | x :: _, h => .cons ⟨rfl, h x List.mem_cons_self⟩
      (forall₂_graph_of f P (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-! ## The problem on finite structures -/

/-- The symbol `time`. -/
def timeR (q : Param) : (L q).Relations 1 := Rel.time
/-- The symbol `lt`. -/
def ltR (q : Param) : (L q).Relations 2 := Rel.lt
/-- The symbol `now`. -/
def nowR (q : Param) : (L q).Relations 1 := Rel.now
/-- The symbol `pad`. -/
def padR (q : Param) : (L q).Relations 1 := Rel.pad
/-- The symbol `bad`. -/
def badR (q : Param) : (L q).Relations 0 := Rel.bad
/-- The symbol `goal i`. -/
def goalR (q : Param) (i : Fin (goalArity q.1)) : (L q).Relations 1 := Rel.goal i
/-- The symbol `edb R m`. -/
def edbR (q : Param) (R m : ℕ) (h : (R, m) ∈ edbSyms q.1) : (L q).Relations (m + 1) :=
  Rel.edb R m h

section Abstract

variable (q : Param) {A : Type} [(L q).Structure A]

/-- `a` is a time point. -/
def IsTime (a : A) : Prop := RelMap (timeR q) ![a]
/-- `a` is before `b`. -/
def Lt (a b : A) : Prop := RelMap (ltR q) ![a, b]
/-- `a` is the time point `ℓ`. -/
def IsNow (a : A) : Prop := RelMap (nowR q) ![a]
/-- `a` is a padding element. -/
def IsPad (a : A) : Prop := RelMap (padR q) ![a]
/-- `a` is the `i`-th object of the tuple. -/
def IsGoal (i : Fin (goalArity q.1)) (a : A) : Prop := RelMap (goalR q i) ![a]
/-- The input is flagged as ill-typed. -/
def IsBad (A : Type) [(L q).Structure A] : Prop := RelMap (badR q) (![] : Fin 0 → A)

/-- The atom `R(ds)` belongs to the slice of the time point `a`: `R` is an EDB relation
symbol of `π` of arity `m = |ds|`, and `edb R m (a, ds)` holds. -/
def EdbAt (a : A) (R : ℕ) (ds : List A) : Prop :=
  ∃ (m : ℕ) (h : (R, m) ∈ edbSyms q.1) (es : Fin m → A),
    List.ofFn es = ds ∧ RelMap (edbR q R m h) (Matrix.vecCons a es)

/-- The rank of a time point: the number of time points before it. The time point of rank
`i` stands for the integer `i`. -/
noncomputable def rank (a : A) : ℕ := Nat.card {b : A // IsTime q b ∧ Lt q b a}

/-- The atom `R(ds)` belongs to the slice at time `t ∈ ℤ`. -/
def AbsFact (A : Type) [(L q).Structure A] (t : ℤ) (R : ℕ) (ds : List A) : Prop :=
  ∃ a : A, IsTime q a ∧ (rank q a : ℤ) = t ∧ EdbAt q a R ds

/-- The temporal database represented by a structure: its atoms are given by `edb`, at
the integers given by the ranks of the time points, and its active domain is the set of
elements occurring in these atoms. -/
def absTDB (A : Type) [(L q).Structure A] : TDB A where
  fact := AbsFact q A
  dom d := ∃ t R ds, AbsFact q A t R ds ∧ d ∈ ds

/-- The yes-instances among structures: the input is not flagged as ill-typed, there are
at least two time points, a time point is marked as `ℓ`, each position `i < k` of the tuple
is marked on an element of the active domain, and the tuple so marked is a certain answer
at `ℓ` to `(π, G)` over the represented temporal database. -/
def AbsYes (A : Type) [(L q).Structure A] : Prop :=
  ¬ IsBad q A ∧
  (∃ a b : A, IsTime q a ∧ IsTime q b ∧ a ≠ b) ∧
  ∃ a : A, IsTime q a ∧ IsNow q a ∧
    ∃ tup : Fin (goalArity q.1) → A, (∀ i, IsGoal q i (tup i)) ∧
      (∀ i, (absTDB q A).dom (tup i)) ∧
      GCertain q.1 (absTDB q A) (rank q a) (List.ofFn tup)

end Abstract

section Iso

variable {q : Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]

theorem vecCons_map (e : A → B) {m : ℕ} (a : A) (es : Fin m → A) :
    Matrix.vecCons (e a) (fun i => e (es i)) = fun i => e (Matrix.vecCons a es i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem relMap_equiv (e : A ≃[L q] B) {n : ℕ} (r : (L q).Relations n) (x : Fin n → A) :
    RelMap r (fun i => e (x i)) ↔ RelMap r x :=
  e.map_rel r x

theorem relMap1_equiv (e : A ≃[L q] B) (r : (L q).Relations 1) (a : A) :
    RelMap r ![e a] ↔ RelMap r ![a] := by
  rw [← relMap_equiv e r (![a])]
  exact iff_of_eq (congrArg _ (by funext i; fin_cases i; rfl))

theorem isTime_equiv (e : A ≃[L q] B) (a : A) : IsTime q (e a) ↔ IsTime q a :=
  relMap1_equiv e _ a

theorem isNow_equiv (e : A ≃[L q] B) (a : A) : IsNow q (e a) ↔ IsNow q a :=
  relMap1_equiv e _ a

theorem isGoal_equiv (e : A ≃[L q] B) (i) (a : A) : IsGoal q i (e a) ↔ IsGoal q i a :=
  relMap1_equiv e _ a

theorem lt_equiv (e : A ≃[L q] B) (a b : A) : Lt q (e a) (e b) ↔ Lt q a b := by
  unfold Lt
  rw [← relMap_equiv e _ (![a, b])]
  exact iff_of_eq (congrArg _ (by funext i; fin_cases i <;> rfl))

theorem isBad_equiv (e : A ≃[L q] B) : IsBad q B ↔ IsBad q A := by
  unfold IsBad
  rw [← relMap_equiv e _ (![])]
  exact iff_of_eq (congrArg _ (funext fun i => i.elim0))

theorem rank_equiv (e : A ≃[L q] B) (a : A) : rank q (e a) = rank q a := by
  unfold rank
  refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun b => ?_)).symm
  change _ ↔ IsTime q (e b) ∧ Lt q (e b) (e a)
  rw [isTime_equiv, lt_equiv]

theorem edbAt_map (e : A ≃[L q] B) {a : A} {R : ℕ} {ds : List A} (h : EdbAt q a R ds) :
    EdbAt q (e a) R (ds.map e) := by
  obtain ⟨m, hm, es, hes, hr⟩ := h
  refine ⟨m, hm, fun i => e (es i), ?_, ?_⟩
  · rw [← hes, List.map_ofFn]
    rfl
  · rw [vecCons_map]
    exact (relMap_equiv e _ _).mpr hr

theorem absFact_map (e : A ≃[L q] B) {t : ℤ} {R : ℕ} {ds : List A}
    (h : AbsFact q A t R ds) : AbsFact q B t R (ds.map e) := by
  obtain ⟨a, ha, hr, hf⟩ := h
  exact ⟨e a, (isTime_equiv e a).mpr ha, by rw [rank_equiv]; exact hr, edbAt_map e hf⟩

theorem absFact_map_iff (e : A ≃[L q] B) {t : ℤ} {R : ℕ} {ds : List A} :
    AbsFact q B t R (ds.map e) ↔ AbsFact q A t R ds := by
  refine ⟨fun h => ?_, absFact_map e⟩
  have := absFact_map e.symm h
  simpa [List.map_map, Function.comp_def] using this

theorem dom_map (e : A ≃[L q] B) {d : A} (h : (absTDB q A).dom d) : (absTDB q B).dom (e d) := by
  obtain ⟨t, R, ds, hf, hd⟩ := h
  exact ⟨t, R, ds.map e, absFact_map e hf, List.mem_map_of_mem hd⟩

theorem dom_map_iff (e : A ≃[L q] B) {d : A} : (absTDB q B).dom (e d) ↔ (absTDB q A).dom d := by
  refine ⟨fun h => ?_, dom_map e⟩
  have := dom_map e.symm h
  simpa using this

/-- The correspondence given by an isomorphism. -/
def isoCorr (e : A ≃[L q] B) : Corr (absTDB q A) (absTDB q B) 0 where
  rel a b := b = e a ∧ (absTDB q A).dom a
  dom_left _ _ h := h.2
  dom_right a b h := h.1 ▸ dom_map e h.2
  func _ _ _ h h' := h.1.trans h'.1.symm
  inj _ _ _ h h' := e.injective (h.1.symm.trans h'.1)
  total a ha := ⟨e a, rfl, ha⟩
  surj b hb := ⟨e.symm b, by simp, by
    rw [← dom_map_iff e]; simpa using hb⟩
  fact t R xs ys h := by
    rw [forall₂_graph e _ h, sub_zero]
    exact absFact_map_iff e |>.symm

theorem absYes_of_equiv (e : A ≃[L q] B) (h : AbsYes q A) : AbsYes q B := by
  obtain ⟨hbad, ⟨a, b, ha, hb, hab⟩, n0, hn0, hn0', tup, hg, hd, hc⟩ := h
  have : Nonempty B := ⟨e a⟩
  refine ⟨(isBad_equiv e).not.mpr hbad,
    ⟨e a, e b, (isTime_equiv e a).mpr ha, (isTime_equiv e b).mpr hb, e.injective.ne hab⟩,
    e n0, (isTime_equiv e _).mpr hn0, (isNow_equiv e _).mpr hn0', fun i => e (tup i),
    fun i => (isGoal_equiv e i _).mpr (hg i), fun i => dom_map e (hd i), ?_⟩
  have hf : List.Forall₂ (isoCorr e).rel (List.ofFn tup) (List.ofFn fun i => e (tup i)) := by
    have he : List.ofFn (fun i => e (tup i)) = (List.ofFn tup).map e := by
      rw [List.map_ofFn]; rfl
    rw [he]
    refine forall₂_graph_of e _ ?_
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hd i
  have := (isoCorr e).transport q.1 _ _ _ hf hc
  rwa [sub_zero, ← rank_equiv e] at this

end Iso

/-- The answering problem for `(π, G)` on finite structures over `L q` (see `AbsYes`). -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := AbsYes q A
  iso_invariant e := ⟨absYes_of_equiv e, absYes_of_equiv e.symm⟩

/-! ## The encoding -/

section Encoding

/-- The distinct objects of an input: those occurring in an atom of `D` or in `d̄`. -/
def objs (I : Instance) : List ℕ := (I.slices.flatten.flatMap GroundAtom.args ++ I.tuple).dedup

/-- The universe of the encoding of an input: one time point per slice of `D`, one element
per distinct object, and `Problem.size I` padding elements. -/
abbrev Univ (I : Instance) : Type :=
  Fin I.slices.length ⊕ Fin (objs I).length ⊕ Fin (Problem.size I)

/-- The object an element of the universe stands for (`0` for the other elements). -/
def objVal {I : Instance} : Univ I → ℕ
  | .inr (.inl j) => (objs I).get j
  | _ => 0

/-- Whether an element of the universe stands for an object. -/
def isObj {I : Instance} : Univ I → Bool
  | .inr (.inl _) => true
  | _ => false

/-- Whether an input is well-typed for `q`: every atom of `D` is over an EDB relation symbol
of `π`, with the arity it has in `π`, and the tuple has the arity of `G`. -/
def good (q : Param) (I : Instance) : Bool :=
  decide ((∀ s ∈ I.slices, ∀ a ∈ s, (a.rel, a.args.length) ∈ edbSyms q.1) ∧
    I.tuple.length = goalArity q.1)

/-- The relations of the encoding of an input. -/
def encRel (q : Param) (I : Instance) : ∀ {n : ℕ}, Rel q n → (Fin n → Univ I) → Bool
  | _, .time, x => (x 0).isLeft
  | _, .lt, x =>
    match x 0, x 1 with
    | .inl i, .inl j => decide (i < j)
    | _, _ => false
  | _, .now, x =>
    match x 0 with
    | .inl i => decide (I.start + (i : ℤ) = I.time)
    | _ => false
  | _, .pad, x =>
    match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .bad, _ => !good q I
  | _, .goal i, x =>
    match x 0 with
    | .inr (.inl j) => decide (I.tuple[(i : ℕ)]? = some ((objs I).get j))
    | _ => false
  | _, .edb R m _, x =>
    match x 0 with
    | .inl i => (I.slices.get i).any fun a =>
        decide (a.rel = R) && decide (a.args.length = m) &&
        (List.finRange a.args.length).all fun k =>
          if hk : (k : ℕ) + 1 < m + 1 then
            isObj (x ⟨k + 1, hk⟩) && decide (objVal (x ⟨k + 1, hk⟩) = a.args.get k)
          else false
    | _ => false

theorem length_le_sum_map {α : Type} (f : α → ℕ) (hf : ∀ x, 1 ≤ f x) :
    ∀ l : List α, l.length ≤ (l.map f).sum
  | [] => le_refl _
  | x :: l => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := length_le_sum_map f hf l
    have := hf x
    omega

theorem args_le_atomSize (a : GroundAtom) : a.args.length ≤ atomSize a := by
  unfold atomSize
  have := length_le_sum_map (fun d => 1 + natBits d) (fun _ => by omega) a.args
  omega

theorem slice_bound : ∀ s : List GroundAtom,
    (s.flatMap GroundAtom.args).length ≤ (s.map atomSize).sum
  | [] => le_refl _
  | a :: s => by
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := slice_bound s
    have := args_le_atomSize a
    omega

theorem slices_bound : ∀ ss : List (List GroundAtom),
    ss.length + (ss.flatten.flatMap GroundAtom.args).length ≤
      (ss.map fun s => 1 + (s.map atomSize).sum).sum
  | [] => le_refl _
  | s :: ss => by
    simp only [List.length_cons, List.flatten_cons, List.flatMap_append, List.length_append,
      List.map_cons, List.sum_cons]
    have := slices_bound ss
    have := slice_bound s
    omega

theorem univ_bound (I : Instance) : I.slices.length + (objs I).length ≤ Problem.size I := by
  have h1 : (objs I).length ≤ (I.slices.flatten.flatMap GroundAtom.args).length +
      I.tuple.length := by
    unfold objs
    exact (List.dedup_sublist _).length_le.trans (by simp)
  have h2 := slices_bound I.slices
  have h3 := length_le_sum_map (fun d => 1 + natBits d) (fun _ => by omega) I.tuple
  unfold Problem.size
  omega

theorem card_univ (I : Instance) :
    Nat.card (Univ I) = I.slices.length + (objs I).length + Problem.size I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, add_assoc]

/-- The encoding of the inputs of the answering problem for `q`. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ := Univ
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {_} R x := encRel q I R x
  card_le := Encoding.linear_bound (c := 2) fun I => by
    rw [card_univ]
    have := univ_bound I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

end Encoding

/-! ## Well-formedness -/

/-- For the EDB symbol `edb R m`: its first argument is a time point and its other
arguments are neither time points nor padding elements. -/
noncomputable def edbClause (q : Param) (R m : ℕ) (h : (R, m) ∈ edbSyms q.1) :
    (L q).Sentence :=
  Formula.iAlls (Fin (m + 1))
    ((Relations.formula (edbR q R m h) fun i => Term.var (Sum.inr i)).imp
      (Relations.formula₁ (timeR q) (Term.var (Sum.inr 0)) ⊓
        Formula.iInf fun j : Fin m =>
          ∼(Relations.formula₁ (timeR q) (Term.var (Sum.inr j.succ))) ⊓
          ∼(Relations.formula₁ (padR q) (Term.var (Sum.inr j.succ)))))

/-- The well-formedness condition on structures over `L q`:
* `lt` is a strict linear order on the time points (and relates time points only);
* `now` marks at most one element, and it is a time point;
* no time point is a padding element;
* each `goal i` marks at most one element, and it is neither a time point nor a padding
  element;
* each `edb R m` relates a time point to `m` elements that are neither time points nor
  padding elements. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  (fo% ∀ x y, (ltR q)(x, y) → (timeR q)(x) ∧ (timeR q)(y)) ⊓
  (fo% ∀ x, ¬ (ltR q)(x, x)) ⊓
  (fo% ∀ x y z, (ltR q)(x, y) ∧ (ltR q)(y, z) → (ltR q)(x, z)) ⊓
  (fo% ∀ x y, (timeR q)(x) ∧ (timeR q)(y) → x ≐ y ∨ (ltR q)(x, y) ∨ (ltR q)(y, x)) ⊓
  (fo% ∀ x, (nowR q)(x) → (timeR q)(x)) ⊓
  (fo% ∀ x y, (nowR q)(x) ∧ (nowR q)(y) → x ≐ y) ⊓
  (fo% ∀ x, ¬ ((timeR q)(x) ∧ (padR q)(x))) ⊓
  (fo% ⋀ i : Fin (goalArity q.1), ∀ x y, (goalR q i)(x) ∧ (goalR q i)(y) → x ≐ y) ⊓
  (fo% ⋀ i : Fin (goalArity q.1), ∀ x, (goalR q i)(x) → ¬ (timeR q)(x) ∧ ¬ (padR q)(x)) ⊓
  Formula.iInf (fun p : {p : ℕ × ℕ // p ∈ edbSyms q.1} => edbClause q p.1.1 p.1.2 p.2)

/-- The structures satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The meaning of `wfSentence q`. -/
def WF (q : Param) (A : Type) [(L q).Structure A] : Prop :=
  (∀ x y : A, Lt q x y → IsTime q x ∧ IsTime q y) ∧
  (∀ x : A, ¬ Lt q x x) ∧
  (∀ x y z : A, Lt q x y ∧ Lt q y z → Lt q x z) ∧
  (∀ x y : A, IsTime q x ∧ IsTime q y → x = y ∨ Lt q x y ∨ Lt q y x) ∧
  (∀ x : A, IsNow q x → IsTime q x) ∧
  (∀ x y : A, IsNow q x ∧ IsNow q y → x = y) ∧
  (∀ x : A, ¬ (IsTime q x ∧ IsPad q x)) ∧
  (∀ i, ∀ x y : A, IsGoal q i x ∧ IsGoal q i y → x = y) ∧
  (∀ i, ∀ x : A, IsGoal q i x → ¬ IsTime q x ∧ ¬ IsPad q x) ∧
  (∀ R m h (es : Fin (m + 1) → A), RelMap (edbR q R m h) es →
    IsTime q (es 0) ∧ ∀ j : Fin m, ¬ IsTime q (es j.succ) ∧ ¬ IsPad q (es j.succ))

theorem cons3_two {A : Type} (a b c : A) (f : Fin 0 → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → A) 2 = c := rfl

theorem realize_wfSentence (q : Param) (A : Type) [(L q).Structure A] :
    A ⊨ wfSentence q ↔ WF q A := by
  simp only [wfSentence, edbClause, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Formula.realize_not, Formula.realize_iInf, Formula.realize_rel, Formula.realize_sup,
    Term.realize_var, Sum.elim_inr, WF, IsTime, Lt, IsNow, IsPad, IsGoal,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_succ, Fin.cons_one,
    cons3_two, Subtype.forall, Prod.forall, and_assoc]

/-! ## The encoded structures -/

section EncodedStructure

variable (q : Param) (I : Instance)

/-- The structure of the encoding of `I`, on `Univ I`. -/
instance encStr : (L q).Structure (Univ I) := Encoding.str (encoding q) I

theorem enc_isTime (x : Univ I) : IsTime q x ↔ ∃ i, x = Sum.inl i := by
  change encRel q I Rel.time ![x] = true ↔ _
  rcases x with i | j <;> simp [encRel]

theorem enc_lt (x y : Univ I) :
    Lt q x y ↔ ∃ i j, x = Sum.inl i ∧ y = Sum.inl j ∧ i < j := by
  change encRel q I Rel.lt ![x, y] = true ↔ _
  rcases x with i | j <;> rcases y with i' | j' <;> simp [encRel]

theorem enc_isNow (x : Univ I) :
    IsNow q x ↔ ∃ i : Fin I.slices.length, x = Sum.inl i ∧ I.start + (i : ℤ) = I.time := by
  change encRel q I Rel.now ![x] = true ↔ _
  rcases x with i | j <;> simp [encRel]

theorem enc_isPad (x : Univ I) : IsPad q x ↔ ∃ j, x = Sum.inr (Sum.inr j) := by
  change encRel q I Rel.pad ![x] = true ↔ _
  rcases x with i | j | j <;> simp [encRel]

theorem enc_isGoal (i : Fin (goalArity q.1)) (x : Univ I) :
    IsGoal q i x ↔ ∃ j, x = Sum.inr (Sum.inl j) ∧ I.tuple[(i : ℕ)]? = some ((objs I).get j) := by
  change encRel q I (Rel.goal i) ![x] = true ↔ _
  rcases x with i | j | j <;> simp [encRel]

theorem enc_isBad : IsBad q (Univ I) ↔ good q I = false := by
  change (!good q I) = true ↔ _
  simp

theorem enc_edb (R m : ℕ) (h : (R, m) ∈ edbSyms q.1) (a : Univ I)
    (es : Fin m → Univ I) :
    RelMap (edbR q R m h) (Matrix.vecCons a es) ↔ ∃ i, a = Sum.inl i ∧
      (∀ k, isObj (es k) = true) ∧
      (⟨R, List.ofFn fun k => objVal (es k)⟩ : GroundAtom) ∈ I.slices.get i := by
  change encRel q I (Rel.edb R m h) (Matrix.vecCons a es) = true ↔ _
  rcases a with i | j
  · have e : encRel q I (Rel.edb R m h) (Matrix.vecCons (Sum.inl i) es) =
        (I.slices.get i).any fun a =>
          decide (a.rel = R) && decide (a.args.length = m) &&
          (List.finRange a.args.length).all fun k =>
            if hk : (k : ℕ) + 1 < m + 1 then
              isObj (Matrix.vecCons (Sum.inl i) es ⟨k + 1, hk⟩) &&
                decide (objVal (Matrix.vecCons (Sum.inl i) es ⟨k + 1, hk⟩) = a.args.get k)
            else false := rfl
    rw [e]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_finRange]
    constructor
    · rintro ⟨g, hg, ⟨hR, hm⟩, hk⟩
      have hval : ∀ k : Fin m, isObj (es k) = true ∧
          objVal (es k) = g.args.get (Fin.cast hm.symm k) := by
        intro k
        have := hk (Fin.cast hm.symm k)
        rw [dite_eq_left_of_eq_true (by simp)] at this
        simpa [Matrix.cons_val_succ'] using this
      refine ⟨i, rfl, fun k => (hval k).1, ?_⟩
      have : g = ⟨R, List.ofFn fun k => objVal (es k)⟩ := by
        cases g with
        | mk gr ga =>
          simp only at hR hm
          subst hR
          congr 1
          apply List.ext_get (by simp [hm])
          intro n h1 h2
          have := (hval ⟨n, by simpa using h2⟩).2
          simp only [List.get_eq_getElem, Fin.val_cast] at this
          simp only [List.get_eq_getElem, List.getElem_ofFn]
          exact this.symm
      exact this ▸ hg
    · rintro ⟨i', hi', hobj, hmem⟩
      cases hi'
      refine ⟨_, hmem, ⟨rfl, by simp⟩, fun k => ?_⟩
      have hk : (k : ℕ) < m := by simpa using k.2
      rw [dite_eq_left_of_eq_true (by simp; omega)]
      simp [Matrix.cons_val_succ', hobj ⟨k, hk⟩]
  · simp [encRel]

theorem objs_nodup : (objs I).Nodup := List.nodup_dedup _

theorem objVal_inj {u v : Univ I} (hu : isObj u = true) (hv : isObj v = true)
    (h : objVal u = objVal v) : u = v := by
  rcases u with i | j | j <;> simp [isObj] at hu
  rcases v with i' | j' | j' <;> simp [isObj] at hv
  simp only [objVal] at h
  rw [(objs_nodup I).get_inj_iff.mp h]

theorem exists_obj {x : ℕ} (hx : x ∈ objs I) : ∃ u : Univ I, isObj u = true ∧ objVal u = x := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
  exact ⟨Sum.inr (Sum.inl j), rfl, rfl⟩

theorem mem_objs_of_inDomain {x : ℕ} (hx : I.InDomain x) : x ∈ objs I := by
  obtain ⟨s, hs, a, ha, hxa⟩ := hx
  unfold objs
  rw [List.mem_dedup]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, List.mem_flatten.mpr ⟨s, hs, ha⟩, hxa⟩)

theorem mem_objs_of_tuple {x : ℕ} (hx : x ∈ I.tuple) : x ∈ objs I := by
  unfold objs
  rw [List.mem_dedup]
  exact List.mem_append_right _ hx

theorem wf_encoding : WF q (Univ I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨i, j, rfl, rfl, -⟩ := (enc_lt q I x y).mp h
    exact ⟨(enc_isTime q I _).mpr ⟨i, rfl⟩, (enc_isTime q I _).mpr ⟨j, rfl⟩⟩
  · intro x h
    obtain ⟨i, j, rfl, h1, h2⟩ := (enc_lt q I x x).mp h
    cases h1
    exact lt_irrefl _ h2
  · rintro x y z ⟨h1, h2⟩
    obtain ⟨i, j, rfl, rfl, h⟩ := (enc_lt q I _ _).mp h1
    obtain ⟨j', k, h3, rfl, h'⟩ := (enc_lt q I _ _).mp h2
    cases h3
    exact (enc_lt q I _ _).mpr ⟨i, k, rfl, rfl, h.trans h'⟩
  · rintro x y ⟨hx, hy⟩
    obtain ⟨i, rfl⟩ := (enc_isTime q I x).mp hx
    obtain ⟨j, rfl⟩ := (enc_isTime q I y).mp hy
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl ((enc_lt q I _ _).mpr ⟨i, j, rfl, rfl, h⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((enc_lt q I _ _).mpr ⟨j, i, rfl, rfl, h⟩))
  · intro x h
    obtain ⟨i, rfl, -⟩ := (enc_isNow q I x).mp h
    exact (enc_isTime q I _).mpr ⟨i, rfl⟩
  · rintro x y ⟨hx, hy⟩
    obtain ⟨i, rfl, hi⟩ := (enc_isNow q I x).mp hx
    obtain ⟨j, rfl, hj⟩ := (enc_isNow q I y).mp hy
    have : (i : ℕ) = j := by omega
    rw [Fin.ext this]
  · rintro x ⟨hx, hp⟩
    obtain ⟨i, rfl⟩ := (enc_isTime q I x).mp hx
    obtain ⟨j, hj⟩ := (enc_isPad q I _).mp hp
    cases hj
  · rintro i x y ⟨hx, hy⟩
    obtain ⟨j, rfl, hj⟩ := (enc_isGoal q I i x).mp hx
    obtain ⟨j', rfl, hj'⟩ := (enc_isGoal q I i y).mp hy
    rw [hj] at hj'
    rw [(objs_nodup I).get_inj_iff.mp (Option.some_injective _ hj')]
  · intro i x hx
    obtain ⟨j, rfl, -⟩ := (enc_isGoal q I i x).mp hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i', h'⟩ := (enc_isTime q I _).mp h
      cases h'
    · obtain ⟨i', h'⟩ := (enc_isPad q I _).mp h
      cases h'
  · intro R m h es hes
    rw [← Matrix.cons_head_tail es] at hes
    obtain ⟨i, hi, hobj, -⟩ := (enc_edb q I R m h _ _).mp hes
    refine ⟨(enc_isTime q I _).mpr ⟨i, hi⟩, fun j => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · obtain ⟨i', h''⟩ := (enc_isTime q I _).mp h'
      have := hobj j
      change isObj (es j.succ) = true at this
      rw [h''] at this
      simp [isObj] at this
    · obtain ⟨i', h''⟩ := (enc_isPad q I _).mp h'
      have := hobj j
      change isObj (es j.succ) = true at this
      rw [h''] at this
      simp [isObj] at this

theorem rank_enc (i : Fin I.slices.length) : rank q (Sum.inl i : Univ I) = i := by
  unfold rank
  let f : {j : Fin I.slices.length // j < i} → {b : Univ I // IsTime q b ∧ Lt q b (Sum.inl i)} :=
    fun j => ⟨Sum.inl j.1, (enc_isTime q I _).mpr ⟨j.1, rfl⟩,
      (enc_lt q I _ _).mpr ⟨j.1, i, rfl, rfl, j.2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun j j' h => ?_, fun ⟨b, hb⟩ => ?_⟩
    · simp only [f, Subtype.mk.injEq, Sum.inl.injEq] at h
      exact Subtype.ext h
    · obtain ⟨j, i', rfl, h1, h2⟩ := (enc_lt q I _ _).mp hb.2
      cases h1
      exact ⟨⟨j, h2⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun j : Fin I.slices.length => j < i) = Finset.Iio i := by
    ext j; simp
  rw [this, Fin.card_Iio]

theorem lift_objs : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ objs I) →
    ∃ ys : List (Univ I), (∀ y ∈ ys, isObj y = true) ∧ ys.map objVal = xs
  | [], _ => ⟨[], by simp, rfl⟩
  | x :: xs, h => by
    obtain ⟨u, hu, hv⟩ := exists_obj I (h x List.mem_cons_self)
    obtain ⟨ys, hys, hm⟩ := lift_objs xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨u :: ys, ?_, by rw [List.map_cons, hv, hm]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hu
    · exact hys y hy

theorem fact_inDomain {t : ℤ} {R : ℕ} {args : List ℕ} (h : I.Fact t R args) :
    ∀ d ∈ args, I.InDomain d := by
  obtain ⟨i, -, s, hs, hmem⟩ := h
  exact fun d hd => ⟨s, List.mem_of_getElem? hs, _, hmem, hd⟩

theorem good_iff : good q I = true ↔
    (∀ s ∈ I.slices, ∀ a ∈ s, (a.rel, a.args.length) ∈ edbSyms q.1) ∧
      I.tuple.length = goalArity q.1 := by
  simp [good]

theorem absFact_enc (hg : good q I = true) (t : ℤ) (R : ℕ) (ys : List (Univ I)) :
    AbsFact q (Univ I) t R ys ↔
      (∀ y ∈ ys, isObj y = true) ∧ I.Fact (t + I.start) R (ys.map objVal) := by
  constructor
  · rintro ⟨a, ha, hr, m, h, es, rfl, hrel⟩
    obtain ⟨i, rfl⟩ := (enc_isTime q I a).mp ha
    obtain ⟨i', hi', hobj, hmem⟩ := (enc_edb q I R m h _ es).mp hrel
    cases hi'
    rw [rank_enc] at hr
    refine ⟨fun y hy => ?_, i, by omega, I.slices.get i, by simp, ?_⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
      exact hobj k
    · rw [List.map_ofFn]
      exact hmem
  · rintro ⟨hobj, i, hi, s, hs, hmem⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    have hsch := (good_iff q I).mp hg |>.1 _ (List.getElem_mem hlt) _ hmem
    simp only [List.length_map] at hsch
    refine ⟨Sum.inl ⟨i, hlt⟩, (enc_isTime q I _).mpr ⟨_, rfl⟩, by rw [rank_enc]; simp; omega,
      ys.length, hsch, ys.get, List.ofFn_get ys, ?_⟩
    refine (enc_edb q I R _ hsch _ _).mpr ⟨_, rfl, fun k => hobj _ (List.get_mem _ _), ?_⟩
    have : (List.ofFn fun k => objVal (ys.get k)) = ys.map objVal := by
      rw [show (fun k => objVal (ys.get k)) = objVal ∘ ys.get from rfl, ← List.map_ofFn,
        List.ofFn_get]
    rw [this]
    exact hmem

theorem absDom_enc (hg : good q I = true) (u : Univ I) :
    (absTDB q (Univ I)).dom u ↔ isObj u = true ∧ I.InDomain (objVal u) := by
  constructor
  · rintro ⟨t, R, ys, hf, hu⟩
    obtain ⟨hobj, hfact⟩ := (absFact_enc q I hg t R ys).mp hf
    exact ⟨hobj u hu, fact_inDomain I hfact _ (List.mem_map_of_mem hu)⟩
  · rintro ⟨hobj, hd⟩
    obtain ⟨s, hs, a, ha, hx⟩ := hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    obtain ⟨ys, hys, hm⟩ := lift_objs I a.args (fun x hx =>
      mem_objs_of_inDomain I ⟨_, List.getElem_mem hi, a, ha, hx⟩)
    refine ⟨i, a.rel, ys, (absFact_enc q I hg _ _ ys).mpr ⟨hys, i, add_comm _ _, _,
      List.getElem?_eq_getElem hi, by rw [hm]; exact ha⟩, ?_⟩
    rw [← hm] at hx
    obtain ⟨y, hy, hyu⟩ := List.mem_map.mp hx
    rwa [objVal_inj I (hys y hy) hobj hyu] at hy

theorem forall₂_obj {P : ℕ → Prop} :
    ∀ {xs : List ℕ} {ys : List (Univ I)},
      List.Forall₂ (fun x u => P x ∧ isObj u = true ∧ objVal u = x) xs ys →
      xs = ys.map objVal ∧ ∀ y ∈ ys, isObj y = true
  | [], [], _ => ⟨rfl, by simp⟩
  | _ :: _, _ :: _, .cons h t => by
    obtain ⟨h1, h2⟩ := forall₂_obj t
    refine ⟨by rw [List.map_cons, h.2.2, ← h1], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.2.1
    · exact h2 y hy

/-- The correspondence between a well-typed input and its encoding. -/
def encCorr (hg : good q I = true) : Corr (tdbOf I) (absTDB q (Univ I)) I.start where
  rel x u := I.InDomain x ∧ isObj u = true ∧ objVal u = x
  dom_left _ _ h := h.1
  dom_right x u h := (absDom_enc q I hg u).mpr ⟨h.2.1, h.2.2 ▸ h.1⟩
  func _ _ _ h h' := objVal_inj I h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm)
  inj _ _ _ h h' := h.2.2.symm.trans h'.2.2
  total x hx := by
    obtain ⟨u, hu, hv⟩ := exists_obj I (mem_objs_of_inDomain I hx)
    exact ⟨u, hx, hu, hv⟩
  surj u hu := by
    obtain ⟨ho, hd⟩ := (absDom_enc q I hg u).mp hu
    exact ⟨objVal u, hd, ho, rfl⟩
  fact t R xs ys h := by
    obtain ⟨rfl, hobj⟩ := forall₂_obj I h
    change I.Fact t R _ ↔ AbsFact q (Univ I) (t - I.start) R ys
    rw [absFact_enc q I hg, sub_add_cancel]
    exact ⟨fun hf => ⟨hobj, hf⟩, fun hf => hf.2⟩

/-- The universe of an encoding is never empty (it has `Problem.size I ≥ 1` padding
elements). -/
instance (I : Instance) : Nonempty (Univ I) :=
  ⟨Sum.inr (Sum.inr ⟨0, by unfold Problem.size Problem.intBits; omega⟩)⟩

theorem obj_cases {u : Univ I} (h : isObj u = true) : ∃ j, u = Sum.inr (Sum.inl j) := by
  rcases u with i | j | j <;> simp [isObj] at h
  exact ⟨j, rfl⟩

theorem isYes_iff_absYes : IsYes q I ↔ AbsYes q (Univ I) := by
  by_cases hg : good q I = true
  · obtain ⟨hsch, hlen⟩ := (good_iff q I).mp hg
    have hbad : ¬ IsBad q (Univ I) := by rw [enc_isBad]; simp [hg]
    let C := encCorr q I hg
    have htup : ∀ k : Fin (goalArity q.1), (k : ℕ) < I.tuple.length := fun k => by have := k.2; omega
    constructor
    · rintro ⟨hlt, -, ⟨hl, hr⟩, -, hdom, hcert⟩
      unfold Instance.last at hlt hr
      have hn : 2 ≤ I.slices.length := by omega
      refine ⟨hbad, ⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩,
        (enc_isTime q I _).mpr ⟨_, rfl⟩, (enc_isTime q I _).mpr ⟨_, rfl⟩, by simp⟩, ?_⟩
      have hi : (I.time - I.start).toNat < I.slices.length := by omega
      refine ⟨Sum.inl ⟨_, hi⟩, (enc_isTime q I _).mpr ⟨_, rfl⟩,
        (enc_isNow q I _).mpr ⟨_, rfl, by simp; omega⟩, ?_⟩
      have hex : ∀ k : Fin (goalArity q.1), ∃ u : Univ I,
          isObj u = true ∧ objVal u = I.tuple[(k : ℕ)]'(htup k) :=
        fun k => exists_obj I (mem_objs_of_tuple I (List.getElem_mem _))
      choose tup htu using hex
      refine ⟨tup, fun k => ?_, fun k => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := obj_cases I (htu k).1
        refine (enc_isGoal q I k _).mpr ⟨j, hj, ?_⟩
        have := (htu k).2
        rw [hj] at this
        simp only [objVal] at this
        rw [List.getElem?_eq_getElem (htup k), this]
      · exact (absDom_enc q I hg _).mpr ⟨(htu k).1, (htu k).2 ▸ hdom _ (List.getElem_mem _)⟩
      · have hf : List.Forall₂ C.rel I.tuple (List.ofFn tup) := by
          refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i h1 h2 => ?_⟩
          simp only [List.get_eq_getElem, List.getElem_ofFn]
          refine ⟨hdom _ (List.getElem_mem _), (htu _).1, (htu _).2⟩
        have := (C.certain_iff q.1 I.time I.tuple (List.ofFn tup) hf).mp hcert
        rw [rank_enc]
        convert this using 2
        simp only
        omega
    · rintro ⟨-, ⟨a, b, ha, hb, hab⟩, n0, hn0, hnow, tup, hgoal, hdom, hcert⟩
      obtain ⟨i, rfl⟩ := (enc_isTime q I a).mp ha
      obtain ⟨j, rfl⟩ := (enc_isTime q I b).mp hb
      obtain ⟨i0, rfl, hi0⟩ := (enc_isNow q I n0).mp hnow
      have hij : (i : ℕ) ≠ j := fun h => hab (by rw [Fin.ext h])
      have hval : ∀ k : Fin (goalArity q.1), isObj (tup k) = true ∧
          objVal (tup k) = I.tuple[(k : ℕ)]'(htup k) := by
        intro k
        obtain ⟨j, hj, hk⟩ := (enc_isGoal q I k _).mp (hgoal k)
        rw [List.getElem?_eq_getElem (htup k), Option.some_inj] at hk
        rw [hj, hk]
        exact ⟨rfl, rfl⟩
      have hdom' : ∀ d ∈ I.tuple, I.InDomain d := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
        have := ((absDom_enc q I hg _).mp (hdom ⟨k, hlen ▸ hk⟩)).2
        rwa [(hval ⟨k, hlen ▸ hk⟩).2] at this
      refine ⟨by unfold Instance.last; omega, fun s hs a ha => (mem_edbSyms _ _ _).mp
        (hsch s hs a ha), ⟨by omega, by unfold Instance.last; omega⟩,
        (hasArity_goal_iff q.1 q.2 _).mpr hlen, hdom', ?_⟩
      have hf : List.Forall₂ C.rel I.tuple (List.ofFn tup) := by
        refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i h1 h2 => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        refine ⟨hdom' _ (List.getElem_mem _), (hval _).1, (hval _).2⟩
      refine (C.certain_iff q.1 I.time I.tuple (List.ofFn tup) hf).mpr ?_
      rw [rank_enc] at hcert
      convert hcert using 2
      omega
  · constructor
    · rintro ⟨-, hs, -, ha, -⟩
      exact absurd ((good_iff q I).mpr ⟨fun s h a ha' => (mem_edbSyms _ _ _).mpr (hs s h a ha'),
        (hasArity_goal_iff q.1 q.2 _).mp ha⟩) hg
    · rintro ⟨hb, -⟩
      exact absurd ((enc_isBad q I).mpr (by simpa using hg)) hb

end EncodedStructure

theorem faithful (q : Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  refine (isYes_iff_absYes q I).trans ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  exact (realize_wfSentence q (Univ I)).mpr (wf_encoding q I)

/-! ## The decoding -/

section Decoding

theorem mem_allTuples (N m : ℕ) (f : Fin m → Fin N) :
    f ∈ (List.finRange (N ^ m)).map finFunctionFinEquiv.symm :=
  List.mem_map.mpr ⟨finFunctionFinEquiv f, List.mem_finRange _, by simp⟩

variable (q : Param) (S : FinPresentation (L q))

/-- `time` in a presented structure. -/
def dTime (a : Fin S.card) : Bool := S.relBool (timeR q) ![a]
/-- `lt` in a presented structure. -/
def dLt (a b : Fin S.card) : Bool := S.relBool (ltR q) ![a, b]
/-- `now` in a presented structure. -/
def dNow (a : Fin S.card) : Bool := S.relBool (nowR q) ![a]
/-- `goal i` in a presented structure. -/
def dGoal (i : Fin (goalArity q.1)) (a : Fin S.card) : Bool := S.relBool (goalR q i) ![a]
/-- `bad` in a presented structure. -/
def dBad : Bool := S.relBool (badR q) ![]

/-- The number of time points of a presented structure. -/
def dCount : ℕ := (Finset.univ.filter fun b : Fin S.card => dTime q S b = true).card

/-- The rank of an element: the number of time points before it. -/
def dRank (a : Fin S.card) : ℕ :=
  (Finset.univ.filter fun b : Fin S.card => dTime q S b = true ∧ dLt q S b a = true).card

/-- The atoms given by `edb` at the element `a`, an element `e` standing for the object
`e.val`. The tuples `Fin m → Fin N` of elements are listed as the numbers below `N ^ m`,
each read through `finFunctionFinEquiv` as its `m` digits in base `N`. -/
def atomsAt (a : Fin S.card) : List GroundAtom :=
  (edbSyms q.1).attach.flatMap fun p =>
    ((List.finRange (S.card ^ p.1.2)).map finFunctionFinEquiv.symm).filterMap fun es =>
      if S.relBool (edbR q p.1.1 p.1.2 p.2) (Matrix.vecCons a es) then
        some ⟨p.1.1, List.ofFn fun k => (es k : ℕ)⟩
      else none

/-- The slices of the decoded database: slice `i` holds the atoms at the time points of
rank `i`. -/
def dSlices : List (List GroundAtom) :=
  (List.range (dCount q S)).map fun i =>
    (List.finRange S.card).flatMap fun a =>
      if dTime q S a = true ∧ dRank q S a = i then atomsAt q S a else []

/-- The decoded time `ℓ`: the rank of the time point marked by `now`, and `-1` (outside the
timeline) if there is none. -/
def dTimeVal : ℤ :=
  match (List.finRange S.card).find? (fun a => dTime q S a && dNow q S a) with
  | some a => dRank q S a
  | none => -1

/-- The decoded tuple: its `i`-th object is the element marked by `goal i`, and the object
`S.card` (which occurs in no atom) if there is none. -/
def dTuple : List ℕ :=
  List.ofFn fun i : Fin (goalArity q.1) =>
    match (List.finRange S.card).find? (dGoal q S i) with
    | some a => a.val
    | none => S.card

/-- The input read from a presented structure: the database `dSlices` starting at time
`0`, with `dTuple` and `dTimeVal`. -/
def dInst : Instance := ⟨0, dSlices q S, dTuple q S, dTimeVal q S⟩

/-- The decoded input: the empty database when `bad` holds, and `dInst` otherwise. -/
def decodeInst : Instance := if dBad q S = true then ⟨0, [], [], 0⟩ else dInst q S

/-- The conditions under which a presented structure is decoded: `lt` is irreflexive, and
`now` and each `goal i` mark at most one element. -/
def DecCond : Prop :=
  (∀ a : Fin S.card, dLt q S a a = false) ∧
  (∀ a b : Fin S.card, dNow q S a = true → dNow q S b = true → a = b) ∧
  (∀ (i : Fin (goalArity q.1)) (a b : Fin S.card),
    dGoal q S i a = true → dGoal q S i b = true → a = b)

/-- `DecCond` is decided by enumerating the elements. -/
instance : Decidable (DecCond q S) := by unfold DecCond; infer_instance

/-- The decoder. -/
def decode : Option Instance := if DecCond q S then some (decodeInst q S) else none

end Decoding

theorem inDomain_iff (I : Instance) (x : ℕ) :
    I.InDomain x ↔ ∃ t R xs, I.Fact t R xs ∧ x ∈ xs := by
  constructor
  · rintro ⟨s, hs, a, ha, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ⟨I.start + i, a.rel, a.args, ⟨i, rfl, _, List.getElem?_eq_getElem hi, ha⟩, hx⟩
  · rintro ⟨t, R, xs, hf, hx⟩
    exact fact_inDomain I hf x hx

theorem find?_eq_some_iff_of_unique {α : Type} (l : List α) (p : α → Bool)
    (hu : ∀ a b, p a = true → p b = true → a = b) (a : α) (ha : a ∈ l) :
    l.find? p = some a ↔ p a = true := by
  refine ⟨fun h => List.find?_some h, fun h => ?_⟩
  cases hf : l.find? p with
  | none => exact absurd h (by simpa using List.find?_eq_none.mp hf a ha)
  | some b => rw [hu b a (List.find?_some hf) h]

section DecodingProofs

variable (q : Param) (S : FinPresentation (L q))

theorem rank_eq (a : Fin S.card) : rank q a = dRank q S a := by
  unfold rank dRank
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rfl

theorem rank_lt (hc : DecCond q S) (a : Fin S.card) (ha : dTime q S a = true) :
    dRank q S a < dCount q S := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨a, ?_, ?_⟩)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.1
  · simpa using ha
  · simp [hc.1 a]

theorem mem_atomsAt (a : Fin S.card) (R : ℕ) (xs : List ℕ) :
    (⟨R, xs⟩ : GroundAtom) ∈ atomsAt q S a ↔ ∃ (m : ℕ) (h : (R, m) ∈ edbSyms q.1)
      (es : Fin m → Fin S.card), RelMap (edbR q R m h) (Matrix.vecCons a es) ∧
        xs = List.ofFn fun k => (es k : ℕ) := by
  simp only [atomsAt, List.mem_flatMap, List.mem_attach, true_and, List.mem_filterMap,
    Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨R', m, h, es, -, hes⟩
    split at hes
    · next hr =>
      simp only [Option.some.injEq, GroundAtom.mk.injEq] at hes
      obtain ⟨rfl, rfl⟩ := hes
      exact ⟨m, h, es, hr, rfl⟩
    · exact absurd hes (by simp)
  · rintro ⟨m, h, es, hr, rfl⟩
    refine ⟨R, m, h, es, mem_allTuples _ _ _, ?_⟩
    have hr' : S.relBool (edbR q R m h) (Matrix.vecCons a es) = true := hr
    simp [hr']

theorem dSlices_getElem? (i : ℕ) (s : List GroundAtom) :
    (dSlices q S)[i]? = some s ↔ i < dCount q S ∧ s = (List.finRange S.card).flatMap fun a =>
      if dTime q S a = true ∧ dRank q S a = i then atomsAt q S a else [] := by
  simp only [dSlices, List.getElem?_map]
  by_cases hi : i < dCount q S
  · rw [List.getElem?_range hi]
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => ⟨hi, h.symm⟩, fun h => h.2.symm⟩
  · rw [List.getElem?_eq_none (by simpa using hi)]
    simp [hi]

theorem dFact_iff (hc : DecCond q S) (t : ℤ) (R : ℕ) (xs : List ℕ) :
    (dInst q S).Fact t R xs ↔
      ∃ ys : List (Fin S.card), xs = ys.map Fin.val ∧ AbsFact q (Fin S.card) t R ys := by
  constructor
  · rintro ⟨i, hi, s, hs, hmem⟩
    obtain ⟨-, rfl⟩ := (dSlices_getElem? q S i s).mp hs
    obtain ⟨a, -, hm⟩ := List.mem_flatMap.mp hmem
    split at hm
    · next hat =>
      obtain ⟨m, h, es, hr, rfl⟩ := (mem_atomsAt q S a R xs).mp hm
      refine ⟨List.ofFn es, by rw [List.map_ofFn]; rfl, a, hat.1, ?_, m, h, es, rfl, hr⟩
      rw [rank_eq, hat.2]
      simpa [dInst] using hi
    · simp at hm
  · rintro ⟨ys, rfl, a, ha, hr, m, h, es, rfl, hrel⟩
    rw [rank_eq] at hr
    refine ⟨dRank q S a, by simpa [dInst] using hr, _,
      (dSlices_getElem? q S _ _).mpr ⟨rank_lt q S hc a ha, rfl⟩, ?_⟩
    refine List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩
    simp only [show dTime q S a = true from ha, and_self, ↓reduceIte]
    refine (mem_atomsAt q S a R _).mpr ⟨m, h, es, hrel, ?_⟩
    rw [List.map_ofFn]
    rfl

theorem dInDomain_iff (hc : DecCond q S) (x : ℕ) :
    (dInst q S).InDomain x ↔ ∃ a : Fin S.card, x = a.val ∧ (absTDB q (Fin S.card)).dom a := by
  rw [inDomain_iff]
  constructor
  · rintro ⟨t, R, xs, hf, hx⟩
    obtain ⟨ys, rfl, hf'⟩ := (dFact_iff q S hc t R xs).mp hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact ⟨a, rfl, t, R, ys, hf', ha⟩
  · rintro ⟨a, rfl, t, R, ys, hf, ha⟩
    exact ⟨t, R, ys.map Fin.val, (dFact_iff q S hc t R _).mpr ⟨ys, rfl, hf⟩,
      List.mem_map_of_mem ha⟩

/-- The correspondence between a decoded input and the presented structure. -/
def decCorr (hc : DecCond q S) : Corr (tdbOf (dInst q S)) (absTDB q (Fin S.card)) 0 where
  rel x a := x = a.val ∧ (absTDB q (Fin S.card)).dom a
  dom_left x a h := (dInDomain_iff q S hc x).mpr ⟨a, h⟩
  dom_right _ _ h := h.2
  func _ _ _ h h' := Fin.ext (h.1.symm.trans h'.1)
  inj _ _ _ h h' := h.1.trans h'.1.symm
  total x hx := (dInDomain_iff q S hc x).mp hx
  surj a ha := ⟨a.val, rfl, ha⟩
  fact t R xs ys h := by
    have := forall₂_graph Fin.val _
      (List.Forall₂.flip (R := fun a x => x = a.val ∧ (absTDB q (Fin S.card)).dom a) h)
    subst this
    change (dInst q S).Fact t R _ ↔ AbsFact q (Fin S.card) (t - 0) R ys
    rw [dFact_iff q S hc, sub_zero]
    refine ⟨fun ⟨ys', hys, hf⟩ => ?_, fun hf => ⟨ys, rfl, hf⟩⟩
    rwa [List.map_injective_iff.mpr Fin.val_injective hys]

theorem dSchema (s : List GroundAtom) (hs : s ∈ dSlices q S) (g : GroundAtom) (hg : g ∈ s) :
    q.1.IsEDB g.rel ∧ q.1.HasArity g.rel g.args.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨-, hseq⟩ := (dSlices_getElem? q S i _).mp (List.getElem?_eq_getElem hi)
  rw [hseq] at hg
  obtain ⟨a, -, hm⟩ := List.mem_flatMap.mp hg
  split at hm
  · obtain ⟨m, h, es, -, hx⟩ := (mem_atomsAt q S a g.rel g.args).mp hm
    rw [hx, List.length_ofFn]
    exact (mem_edbSyms _ _ _).mp h
  · simp at hm

theorem dTimeVal_eq (hc : DecCond q S) (a : Fin S.card) (ha : IsTime q a) (hn : IsNow q a) :
    dTimeVal q S = dRank q S a := by
  have : (List.finRange S.card).find? (fun a => dTime q S a && dNow q S a) = some a := by
    refine (find?_eq_some_iff_of_unique _ _ ?_ a (List.mem_finRange a)).mpr ?_
    · intro b c hb hc'
      simp only [Bool.and_eq_true] at hb hc'
      exact hc.2.1 b c hb.2 hc'.2
    · simp only [Bool.and_eq_true]
      exact ⟨ha, hn⟩
  unfold dTimeVal
  rw [this]

theorem dTuple_eq (hc : DecCond q S) (tup : Fin (goalArity q.1) → Fin S.card)
    (hg : ∀ i, IsGoal q i (tup i)) : dTuple q S = List.ofFn fun i => (tup i).val := by
  unfold dTuple
  congr 1
  funext i
  rw [(find?_eq_some_iff_of_unique _ _ (hc.2.2 i) (tup i) (List.mem_finRange _)).mpr (hg i)]

theorem dInst_sound (hc : DecCond q S) (hb : dBad q S = false) :
    IsYes q (dInst q S) ↔ AbsYes q (Fin S.card) := by
  let C := decCorr q S hc
  have hbad : ¬ IsBad q (Fin S.card) := by
    change ¬ dBad q S = true
    simp [hb]
  have hlen : (dSlices q S).length = dCount q S := by simp [dSlices]
  have htwo : (∃ a b : Fin S.card, IsTime q a ∧ IsTime q b ∧ a ≠ b) ↔ 1 < dCount q S := by
    unfold dCount
    rw [Finset.one_lt_card]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, b, ha, hb, hab⟩ => ⟨a, ha, b, hb, hab⟩,
      fun ⟨a, ha, b, hb, hab⟩ => ⟨a, b, ha, hb, hab⟩⟩
  have htlen : (dTuple q S).length = goalArity q.1 := by simp [dTuple]
  have hforall : ∀ tup : Fin (goalArity q.1) → Fin S.card,
      (∀ i, (absTDB q (Fin S.card)).dom (tup i)) →
      List.Forall₂ C.rel (List.ofFn fun i => (tup i).val) (List.ofFn tup) := by
    intro tup hd
    have : (List.ofFn fun i => (tup i).val) = (List.ofFn tup).map Fin.val := by
      rw [List.map_ofFn]; rfl
    rw [this]
    refine List.Forall₂.flip (R := C.rel) (forall₂_graph_of Fin.val _ ?_)
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hd i
  constructor
  · rintro ⟨hlt, -, ⟨hl, hr⟩, -, hdom, hcert⟩
    change (0 : ℤ) < 0 + ((dSlices q S).length : ℤ) - 1 at hlt
    change (0 : ℤ) ≤ dTimeVal q S at hl
    rw [hlen] at hlt
    obtain ⟨a, ha⟩ : ∃ a, (List.finRange S.card).find?
        (fun a => dTime q S a && dNow q S a) = some a := by
      cases h : (List.finRange S.card).find? (fun a => dTime q S a && dNow q S a) with
      | none =>
        unfold dTimeVal at hl
        rw [h] at hl
        simp at hl
      | some a => exact ⟨a, rfl⟩
    have hat := List.find?_some ha
    simp only [Bool.and_eq_true] at hat
    have : Nonempty (Fin S.card) := ⟨a⟩
    have hgex : ∀ i, ∃ g, (List.finRange S.card).find? (dGoal q S i) = some g := by
      intro i
      cases h : (List.finRange S.card).find? (dGoal q S i) with
      | some g => exact ⟨g, rfl⟩
      | none =>
        exfalso
        have hmem : S.card ∈ dTuple q S := by
          unfold dTuple
          refine List.mem_ofFn.mpr ⟨i, ?_⟩
          simp only [h]
        obtain ⟨b, hb, -⟩ := (dInDomain_iff q S hc _).mp (hdom _ hmem)
        exact absurd b.2 (by omega)
    choose tup htup using hgex
    have hg : ∀ i, IsGoal q i (tup i) := fun i => by
      have := List.find?_some (htup i)
      exact this
    have heq := dTuple_eq q S hc tup hg
    have hd : ∀ i, (absTDB q (Fin S.card)).dom (tup i) := by
      intro i
      have hm : (tup i).val ∈ dTuple q S := by
        rw [heq]
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      obtain ⟨b, hb, hdb⟩ := (dInDomain_iff q S hc _).mp (hdom _ hm)
      rwa [Fin.ext hb]
    refine ⟨hbad, htwo.mpr (by omega), a, hat.1, hat.2, tup, hg, hd, ?_⟩
    have := (C.certain_iff q.1 (dTimeVal q S) (dTuple q S) (List.ofFn tup)
      (heq ▸ hforall tup hd)).mp hcert
    rwa [sub_zero, dTimeVal_eq q S hc a hat.1 hat.2, ← rank_eq] at this
  · rintro ⟨-, htw, a, ha, hn, tup, hg, hd, hcert⟩
    have h2 := htwo.mp htw
    have hT := dTimeVal_eq q S hc a ha hn
    have hrk := rank_lt q S hc a ha
    have heq := dTuple_eq q S hc tup hg
    have : Nonempty (Fin S.card) := ⟨a⟩
    have hdom : ∀ d ∈ dTuple q S, (dInst q S).InDomain d := by
      intro d hd'
      rw [heq] at hd'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd'
      exact (dInDomain_iff q S hc _).mpr ⟨tup i, rfl, hd i⟩
    refine ⟨?_, dSchema q S, ⟨?_, ?_⟩, ?_, hdom, ?_⟩
    · change (0 : ℤ) < 0 + ((dSlices q S).length : ℤ) - 1
      rw [hlen]
      omega
    · change (0 : ℤ) ≤ dTimeVal q S
      rw [hT]
      omega
    · change dTimeVal q S ≤ 0 + ((dSlices q S).length : ℤ) - 1
      rw [hT, hlen]
      omega
    · change q.1.HasArity q.1.goal (dTuple q S).length
      rw [htlen]
      exact hasArity_goalArity q.1 q.2
    · refine (C.certain_iff q.1 (dTimeVal q S) (dTuple q S) (List.ofFn tup)
        (heq ▸ hforall tup hd)).mpr ?_
      rwa [sub_zero, hT, ← rank_eq]

end DecodingProofs

theorem decode_sound (q : Param) (S : FinPresentation (L q)) (I : Instance)
    (h : I ∈ decode q S) : IsYes q I ↔ problem q (Fin S.card) := by
  unfold decode at h
  split at h
  · next hc =>
    simp only [Option.mem_def, Option.some.injEq] at h
    subst h
    unfold decodeInst
    by_cases hb : dBad q S = true
    · simp only [hb, ↓reduceIte]
      constructor
      · rintro ⟨h, -⟩
        simp [Instance.last] at h
      · rintro ⟨h, -⟩
        exact absurd hb h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact dInst_sound q S hc (by simpa using hb)
  · simp at h

theorem decode_total (q : Param) (S : FinPresentation (L q)) (_ : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (decode q S).isSome := by
  have hwf := (realize_wfSentence q _).mp hW
  have hc : DecCond q S := by
    refine ⟨fun a => ?_, fun a b ha hb => hwf.2.2.2.2.2.1 a b ⟨ha, hb⟩,
      fun i a b ha hb => hwf.2.2.2.2.2.2.2.1 i a b ⟨ha, hb⟩⟩
    have : ¬ dLt q S a a = true := hwf.2.1 a
    simpa using this
  unfold decode
  simp [hc]

/-- The decoding of well-formed structures over `L q` into inputs of the answering
problem (`decode`). -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound q
  total := decode_total q

end Spec

/-- Theorem 4, first claim, for datalog^○◇ queries, in data complexity: for every fixed
query `(π, G)`, answering it is in PSPACE, and for some fixed query it is PSPACE-hard. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.PSPACE) ∧
  (∃ q, DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q))
