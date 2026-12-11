import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.DetLogSpace

/-!
# Lemma 14 of Artale, Gnatenko, Ryzhikov, Zakharyaschev, stated with DescriptiveComplexity

For a fixed connected, vertically unbounded datalog^○_lm query `q = (π, G)`, the answering
problem (`Problem.IsYes q`) on finite structures.

* `Spec.L q`: unary symbols `time`, `obj`, `now`, `ans`, `bad`, a binary symbol `before`, and,
  for every EDB relation `R` of `π` of arity `m`, a symbol `fact R m _` of arity `m + 1`.
* `Spec.encoding q`: an instance `(D, ℓ, d)` with `D = ⟨D_l, …, D_r⟩` is encoded on the universe
  `Fin (r - l + 1) ⊕ (objects of D) ⊕ Fin (size)`: one time point per slice, ordered by `before`;
  one element per object; `size` padding elements, marked by no unary symbol. `fact R m _`
  holds of `(i, d₁, …, dₘ)` when `R(d₁, …, dₘ) ∈ D_{l+i}`; `now` marks the time point `ℓ - l`
  (no element if `ℓ ∉ tem(D)`); `ans` marks the object `d` (no element if `d ∉ Δ_D`); `bad`
  marks every element when some atom of `D` is not over the EDB schema of `π`.
* `Spec.problem q`: no `bad` element, at least two time points, and for the `now` element `ℓ`
  and the `ans` element `d`, `d` occurs in the database read off the structure (time point of
  index `k` = slice `k`) and `⟨d, k_ℓ⟩` is a certain answer to `(π, G)` over it.
* `Spec.wfSentence q`: the sorts `time` and `obj` are disjoint, `before` is a strict linear
  order on the time points, at most one element is marked `now` (a time point) and at most one
  `ans` (an object), and `fact` atoms are typed (a time point, then objects).
* `Spec.decoding q`: reads a presented well-formed structure back into an instance with
  `l = 0`.
-/

namespace Spec

open Problem

/-! ## Transport of the semantics along an injective renaming of objects and a time shift -/

section Transport

variable {α β : Type} {F : ℤ → ℕ → List α → Prop} {F' : ℤ → ℕ → List β → Prop}
  {f : α → β} {s : ℤ}

/-- Membership in `Δ_D` along an injective renaming `f` of objects and a time shift `s`. -/
theorem inDom_transport (hf : Function.Injective f)
    (h1 : ∀ t R (ds : List α), F' t R (ds.map f) ↔ F (t + s) R ds)
    (h2 : ∀ t R ds', F' t R ds' → ∃ ds : List α, ds' = ds.map f) (a : α) :
    InDom F' (f a) ↔ InDom F a := by
  constructor
  · rintro ⟨t, R, ds', hF, hm⟩
    obtain ⟨ds, rfl⟩ := h2 t R ds' hF
    exact ⟨t + s, R, ds, (h1 t R ds).1 hF, (List.mem_map_of_injective hf).1 hm⟩
  · rintro ⟨t, R, ds, hF, hm⟩
    exact ⟨t - s, R, ds.map f, (h1 _ R ds).2 (by simpa using hF), List.mem_map_of_mem hm⟩

/-- Certain answers along an injective renaming `f` of objects and a time shift `s`. -/
theorem certainAnswer_transport (π : Program) (G : ℕ) (hf : Function.Injective f)
    (h1 : ∀ t R (ds : List α), F' t R (ds.map f) ↔ F (t + s) R ds)
    (h2 : ∀ t R ds', F' t R ds' → ∃ ds : List α, ds' = ds.map f) (t : ℤ) (a : α) :
    CertainAnswer π F' G t (f a) ↔ CertainAnswer π F G (t + s) a := by
  have hdom := inDom_transport hf h1 h2
  have hrange : ∀ b, InDom F' b → ∃ x, f x = b := by
    rintro b ⟨t, R, ds', hF, hm⟩
    obtain ⟨ds, rfl⟩ := h2 t R ds' hF
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hm
    exact ⟨x, hx⟩
  have hmapinj : Function.Injective (List.map f) := List.map_injective_iff.2 hf
  constructor
  · intro hCA E hE
    let E' : ℤ → ℕ → List β → Prop := fun t R ds' => ∃ ds, ds' = ds.map f ∧ E (t + s) R ds
    have hE' : IsModel π F' E' := by
      refine ⟨?_, ?_⟩
      · rintro t R ds' ⟨ds, rfl, hds⟩
        refine ⟨(hE.1 _ _ _ hds).1, fun d' hd' => ?_⟩
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
        exact (hdom d).2 ((hE.1 _ _ _ hds).2 d hd)
      · intro r hr t ν' hdom' hbody'
        classical
        let ν : ℕ → α := fun v => if h : ∃ x, f x = ν' v then h.choose else a
        have hν : ∀ v, (v ∈ r.headArgs ∨ r.BodyVar v) → f (ν v) = ν' v := by
          intro v hv
          have h : ∃ x, f x = ν' v := hrange _ (hdom' v hv)
          simp only [ν, h, ↓reduceDIte]
          exact h.choose_spec
        have hmap : ∀ l : List ℕ, (∀ v ∈ l, v ∈ r.headArgs ∨ r.BodyVar v) →
            l.map ν' = (l.map ν).map f := by
          intro l hl
          rw [List.map_map]
          exact List.map_congr_left fun v hv => (hν v (hl v hv)).symm
        have hrule := hE.2 r hr (t + s) ν
          (fun v hv => (hdom _).1 (by rw [hν v hv]; exact hdom' v hv))
          (by
            intro at' hat
            have hargs : ∀ v ∈ at'.args, v ∈ r.headArgs ∨ r.BodyVar v :=
              fun v hv => Or.inr ⟨at', hat, hv⟩
            rcases hbody' at' hat with ⟨hidb, ds, hds, hEds⟩ | ⟨hnidb, hF⟩
            · left
              refine ⟨hidb, ?_⟩
              rw [hmap _ hargs] at hds
              rw [hmapinj hds]
              have : t + at'.offset + s = t + s + at'.offset := by ring
              rwa [this] at hEds
            · right
              refine ⟨hnidb, ?_⟩
              rw [hmap _ hargs, h1] at hF
              have : t + at'.offset + s = t + s + at'.offset := by ring
              rwa [this] at hF)
        exact ⟨r.headArgs.map ν, hmap _ (fun v hv => Or.inl hv), hrule⟩
    obtain ⟨ds, hds, hE⟩ := hCA E' hE'
    have : ds = [a] := hmapinj (by simpa using hds.symm)
    rwa [this] at hE
  · intro hCA E' hE'
    let E : ℤ → ℕ → List α → Prop := fun t R ds =>
      E' (t - s) R (ds.map f) ∧ ∀ d ∈ ds, InDom F d
    have hE : IsModel π F E := by
      refine ⟨?_, ?_⟩
      · rintro t R ds ⟨h, hd⟩
        exact ⟨(hE'.1 _ _ _ h).1, hd⟩
      · intro r hr t ν hdomν hbody
        have hrule := hE'.2 r hr (t - s) (f ∘ ν)
          (fun v hv => (hdom _).2 (hdomν v hv))
          (by
            intro at' hat
            rcases hbody at' hat with ⟨hidb, hEat, -⟩ | ⟨hnidb, hF⟩
            · left
              refine ⟨hidb, ?_⟩
              have : t - s + at'.offset = t + at'.offset - s := by ring
              rw [this, ← List.map_map]
              exact hEat
            · right
              refine ⟨hnidb, ?_⟩
              rw [← List.map_map, h1]
              have : t - s + at'.offset + s = t + at'.offset := by ring
              rwa [this])
        refine ⟨by rw [List.map_map]; exact hrule, fun d hd => ?_⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hd
        exact hdomν v (Or.inl hv)
    have := (hCA E hE).1
    simpa using this

end Transport

/-! ## The EDB relations of the program, and computable checks on them -/

/-- `R` is an EDB relation of the program of `q`, used there with arity `m`. -/
def EDBArity (q : Param) (R m : ℕ) : Prop := q.1.prog.IsEDB R ∧ q.1.prog.HasArity R m

/-- Boolean test: `R` occurs in a rule head of `π`. -/
def isIDBb (π : Program) (R : ℕ) : Bool := π.any fun r => r.headRel == R

/-- Boolean test: `R` occurs in a rule body of `π` with `m` arguments. -/
def hasArityb (π : Program) (R m : ℕ) : Bool :=
  π.any fun r => r.body.any fun a => a.rel == R && a.args.length == m

/-- Boolean test: `R` is an EDB relation of `π` used with arity `m`. -/
def edbArityb (π : Program) (R m : ℕ) : Bool := hasArityb π R m && !isIDBb π R

theorem isIDBb_iff (π : Program) (R : ℕ) : isIDBb π R = true ↔ π.IsIDB R := by
  simp [isIDBb, Program.IsIDB]

theorem hasArityb_iff (π : Program) (R m : ℕ) : hasArityb π R m = true ↔ π.HasArity R m := by
  simp [hasArityb, Program.HasArity]

theorem edbArityb_iff (q : Param) (R m : ℕ) : edbArityb q.1.prog R m = true ↔ EDBArity q R m := by
  simp only [edbArityb, Bool.and_eq_true, hasArityb_iff, Bool.not_eq_eq_eq_not, Bool.not_true,
    EDBArity, Program.IsEDB]
  rw [← Bool.not_eq_true, isIDBb_iff]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨r, hr, a, ha, hR, hm⟩ := h
    exact ⟨⟨⟨r, hr, a, ha, hR⟩, hn⟩, ⟨r, hr, a, ha, hR, hm⟩⟩
  · rintro ⟨⟨-, hn⟩, h⟩
    exact ⟨h, hn⟩

/-- The pairs `(R, m)` such that `R` is an EDB relation of `π` used with arity `m`. -/
def edbSyms (π : Program) : List (ℕ × ℕ) :=
  ((π.flatMap fun r => r.body.map fun a => (a.rel, a.args.length)).filter
    fun p => edbArityb π p.1 p.2).dedup

theorem mem_edbSyms (q : Param) (R m : ℕ) : (R, m) ∈ edbSyms q.1.prog ↔ EDBArity q R m := by
  rw [← edbArityb_iff]
  simp only [edbSyms, List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_map,
    Prod.mk.injEq, and_iff_right_iff_imp]
  intro h
  obtain ⟨r, hr, a, ha, hR, hm⟩ := (hasArityb_iff _ _ _).1 (Bool.and_eq_true _ _ ▸ h).1
  exact ⟨r, hr, a, ha, hR, hm⟩

/-! ## The vocabulary -/

/-- The relation symbols, for the query `q`:
* `time x`: `x` is a time point of the timeline `tem(D)`;
* `obj x`: `x` is an object of the database;
* `before x y`: `x` and `y` are time points, `x` earlier than `y` (a strict linear order);
* `now x`: `x` is the time point of the timestamp `ℓ` of the instance;
* `ans x`: `x` is the object `d` of the instance;
* `bad x`: the instance contains an atom whose relation is not an EDB relation of the program
  of `q`, or not with its arity there (a flag, set on every element);
* `fact R m h (x, y₁, …, yₘ)`: the atom `R(y₁, …, yₘ)` is in the slice at time point `x`, for each
  EDB relation `R` of the program of `q`, of arity `m`. -/
inductive Rel (q : Param) : ℕ → Type
  | time : Rel q 1
  | obj : Rel q 1
  | before : Rel q 2
  | now : Rel q 1
  | ans : Rel q 1
  | bad : Rel q 1
  | fact (R m : ℕ) (h : EDBArity q R m) : Rel q (m + 1)

/-- The relational vocabulary of instances of the answering problem for `q`. -/
def L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstanceAs (IsEmpty Empty))

open FirstOrder Language Structure

/-- The symbol `time`. -/
abbrev timeSym (q : Param) : (L q).Relations 1 := Rel.time
/-- The symbol `obj`. -/
abbrev objSym (q : Param) : (L q).Relations 1 := Rel.obj
/-- The symbol `before`. -/
abbrev beforeSym (q : Param) : (L q).Relations 2 := Rel.before
/-- The symbol `now`. -/
abbrev nowSym (q : Param) : (L q).Relations 1 := Rel.now
/-- The symbol `ans`. -/
abbrev ansSym (q : Param) : (L q).Relations 1 := Rel.ans
/-- The symbol `bad`. -/
abbrev badSym (q : Param) : (L q).Relations 1 := Rel.bad
/-- The symbol `fact R m h`. -/
abbrev factSym (q : Param) (R m : ℕ) (h : EDBArity q R m) : (L q).Relations (m + 1) :=
  Rel.fact R m h

/-! ## The semantics on structures -/

section Semantics

variable (q : Param) {A : Type} [(L q).Structure A]

/-- `x` is a time point. -/
def IsTime (x : A) : Prop := RelMap (timeSym q) ![x]
/-- `x` is an object. -/
def IsObj (x : A) : Prop := RelMap (objSym q) ![x]
/-- `x` is a time point earlier than `y`. -/
def IsBefore (x y : A) : Prop := RelMap (beforeSym q) ![x, y]
/-- `x` is the time point of the timestamp. -/
def IsNow (x : A) : Prop := RelMap (nowSym q) ![x]
/-- `x` is the object of the answer. -/
def IsAns (x : A) : Prop := RelMap (ansSym q) ![x]
/-- `x` carries the flag of an atom outside the EDB schema of the program. -/
def IsBad (x : A) : Prop := RelMap (badSym q) ![x]

/-- The index of a time point: the number of time points before it. -/
noncomputable def timeIdx (x : A) : ℕ := Nat.card {u : A // IsTime q u ∧ IsBefore q u x}

variable (A) in
/-- The temporal database of a structure, with objects its elements: `R(ds) ∈ D_t` when, for
a time point `x` of index `t`, the arguments `ds` are objects and `fact R m h (x, ds)` holds. -/
def Facts : ℤ → ℕ → List A → Prop := fun t R ds =>
  ∃ x : A, IsTime q x ∧ (timeIdx q x : ℤ) = t ∧ (∀ d ∈ ds, IsObj q d) ∧
    ∃ m, ∃ h : EDBArity q R m, ∃ xs : Fin m → A, ds = List.ofFn xs ∧
      RelMap (factSym q R m h) (Fin.cons x xs : Fin (m + 1) → A)

variable (A) in
/-- Yes-instances: no element is flagged `bad`, there are at least two time points, and for a
time point `ℓ` marked `now` and an object `d` marked `ans`, `d` occurs in the database of the
structure and `⟨d, timeIdx ℓ⟩` is a certain answer to `(π, G)` over it. -/
def Holds : Prop :=
  (∀ x : A, ¬ IsBad q x) ∧ (∃ x y : A, IsTime q x ∧ IsTime q y ∧ x ≠ y) ∧
  ∃ ℓ d : A, IsNow q ℓ ∧ IsTime q ℓ ∧ IsAns q d ∧ IsObj q d ∧ InDom (Facts q A) d ∧
    CertainAnswer q.1.prog (Facts q A) q.1.goal (timeIdx q ℓ) d

end Semantics

section Iso

variable {q : Param} {A B : Type} [(L q).Structure A] [(L q).Structure B] (e : A ≃[L q] B)

include e in
theorem rel1_iso (R : (L q).Relations 1) (x : A) : RelMap R ![e x] ↔ RelMap R ![x] := by
  have : (![e x] : Fin 1 → B) = e ∘ ![x] := by funext i; fin_cases i; rfl
  rw [this, e.map_rel]

include e in
theorem rel2_iso (R : (L q).Relations 2) (x y : A) :
    RelMap R ![e x, e y] ↔ RelMap R ![x, y] := by
  have : (![e x, e y] : Fin 2 → B) = e ∘ ![x, y] := by funext i; fin_cases i <;> rfl
  rw [this, e.map_rel]

theorem timeIdx_iso (x : A) : timeIdx q (e x) = timeIdx q x := by
  unfold timeIdx
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun u => ?_)).symm
  simp only [IsTime, IsBefore]
  change _ ↔ RelMap _ ![e u] ∧ RelMap _ ![e u, e x]
  rw [rel1_iso e, rel2_iso e]

theorem facts_iso (t : ℤ) (R : ℕ) (ds : List A) :
    Facts q B t R (ds.map e) ↔ Facts q A t R ds := by
  constructor
  · rintro ⟨x', hx', hidx, hobj, m, h, xs', hds, hrel⟩
    refine ⟨e.symm x', ?_, ?_, ?_, m, h, e.symm ∘ xs', ?_, ?_⟩
    · rw [IsTime, ← rel1_iso e, e.apply_symm_apply]; exact hx'
    · rw [← timeIdx_iso e, e.apply_symm_apply]; exact hidx
    · intro d hd
      have := hobj (e d) (List.mem_map_of_mem hd)
      rwa [IsObj, rel1_iso e] at this
    · have := congrArg (List.map e.symm) hds
      simpa [List.map_ofFn, Function.comp_def, e.symm_apply_apply] using this
    · rw [← e.map_rel, Fin.comp_cons]; simpa [Function.comp_def] using hrel
  · rintro ⟨x, hx, hidx, hobj, m, h, xs, rfl, hrel⟩
    refine ⟨e x, ?_, ?_, ?_, m, h, e ∘ xs, ?_, ?_⟩
    · rwa [IsTime, rel1_iso e]
    · rwa [timeIdx_iso e]
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      rw [IsObj, rel1_iso e]; exact hobj d hd
    · simp [List.map_ofFn]
    · rw [← Fin.comp_cons, e.map_rel]; exact hrel

theorem holds_of_iso (e : A ≃[L q] B) (h : Holds q A) : Holds q B := by
  obtain ⟨hbad, ⟨x, y, hx, hy, hxy⟩, ℓ, d, hn, hℓ, ha, hd, hdom, hca⟩ := h
  have h1 : ∀ t R (ds : List A), Facts q B t R (ds.map e) ↔ Facts q A (t + 0) R ds := by
    intro t R ds; rw [add_zero]; exact facts_iso e t R ds
  have h2 : ∀ t R (ds' : List B), Facts q B t R ds' → ∃ ds : List A, ds' = ds.map e :=
    fun t R ds' _ => ⟨ds'.map e.symm, by simp [Function.comp_def, e.apply_symm_apply]⟩
  refine ⟨fun z hz => hbad (e.symm z) ?_, ⟨e x, e y, ?_, ?_, ?_⟩, e ℓ, e d, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [IsBad, ← rel1_iso e, e.apply_symm_apply]; exact hz
  · rwa [IsTime, rel1_iso e]
  · rwa [IsTime, rel1_iso e]
  · exact fun h => hxy (e.injective h)
  · rwa [IsNow, rel1_iso e]
  · rwa [IsTime, rel1_iso e]
  · rwa [IsAns, rel1_iso e]
  · rwa [IsObj, rel1_iso e]
  · exact (inDom_transport e.injective h1 h2 d).2 hdom
  · rw [certainAnswer_transport _ _ e.injective h1 h2, timeIdx_iso e, add_zero]
    exact hca

end Iso

/-- The answering problem for `q` on finite structures (see `Holds`). -/
def problem (q : Param) : DescriptiveComplexity.DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => ⟨holds_of_iso e, holds_of_iso e.symm⟩

/-! ## The encoding -/

/-- The objects of an instance, with repetitions: the arguments of all its atoms. -/
def objList (I : Instance) : List ℕ := I.slices.flatMap fun s => s.flatMap fun x => x.2

/-- The objects of an instance. -/
def objSet (I : Instance) : Finset ℕ := (objList I).toFinset

/-- The objects of an instance, as a type. -/
abbrev Obj (I : Instance) : Type := {d : ℕ // d ∈ objSet I}

/-- The universe of the encoding of an instance: one time point per slice, one element per
object, and `size I` padding elements. -/
abbrev Univ (I : Instance) : Type := Fin I.slices.length ⊕ (Obj I ⊕ Fin (size I))

/-- The element of the universe representing an object. -/
def objElem {I : Instance} (d : Obj I) : Univ I := .inr (.inl d)

/-- The object represented by an element of the universe (`none` on the other elements). -/
def objOf {I : Instance} : Univ I → Option ℕ
  | .inr (.inl d) => some d.1
  | _ => none

/-- The object represented by an element of the universe (`0` on the other elements). -/
def objVal {I : Instance} (u : Univ I) : ℕ := (objOf u).getD 0

/-- Some atom of the instance uses a relation that is not an EDB relation of the program of `q`
with its arity there. -/
def badb (q : Param) (I : Instance) : Bool :=
  !(I.slices.all fun s => s.all fun x => edbArityb q.1.prog x.1 x.2.length)

/-- The encoded `fact R m _` relation: the first element is a time point `i`, the others are
objects `d₁, …, dₘ`, and `R(d₁, …, dₘ)` is in the slice `D_{l+i}`. -/
def factb (I : Instance) (R m : ℕ) (v : Fin (m + 1) → Univ I) : Bool :=
  match v 0 with
  | .inl i => (List.finRange m).all (fun j => (objOf (v j.succ)).isSome) &&
      decide ((R, List.ofFn fun j => objVal (v j.succ)) ∈ I.slices.get i)
  | _ => false

/-- The encoder: the relations of the encoded structure of an instance. -/
def relBool (q : Param) (I : Instance) : ∀ {n}, Rel q n → (Fin n → Univ I) → Bool
  | _, .time, v => (v 0).isLeft
  | _, .obj, v => match v 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .before, v => match v 0, v 1 with
    | .inl i, .inl j => decide (i < j)
    | _, _ => false
  | _, .now, v => match v 0 with
    | .inl i => decide (I.time = I.lo + (i : ℕ))
    | _ => false
  | _, .ans, v => match v 0 with
    | .inr (.inl d) => decide (d.1 = I.obj)
    | _ => false
  | _, .bad, _ => badb q I
  | _, .fact R m _, v => factb I R m v

theorem length_le_sum_numLen (l : List ℕ) : l.length ≤ (l.map fun d => 1 + numLen d).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem length_flatMap_args_le (s : List (ℕ × List ℕ)) :
    (s.flatMap fun x => x.2).length ≤
      (s.map fun x => 1 + numLen x.1 + (x.2.map fun d => 1 + numLen d).sum).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := length_le_sum_numLen a.2
    omega

theorem length_objList_le (I : Instance) : (objList I).length ≤ size I := by
  have : (objList I).length ≤ (I.slices.map (fun s => (s.map (fun x =>
      1 + numLen x.1 + (x.2.map (fun d => 1 + numLen d)).sum)).sum)).sum := by
    unfold objList
    induction I.slices with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have := length_flatMap_args_le a
      omega
  unfold size
  omega

theorem card_univ (I : Instance) :
    Nat.card (Univ I) = I.slices.length + (objSet I).card + size I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, add_assoc]

/-- The encoding of instances: time points, objects and padding; see `relBool`. -/
def encoding (q : Param) : DescriptiveComplexity.Encoding (L q) Instance where
  size := size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool q I R
  card_le := DescriptiveComplexity.Encoding.linear_bound (c := 3) fun I => by
    rw [card_univ]
    have h1 : (objSet I).card ≤ size I :=
      (List.toFinset_card_le _).trans (length_objList_le I)
    have h2 : I.slices.length ≤ size I := by unfold size; omega
    omega
  le_card := DescriptiveComplexity.Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]; omega

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ## The predicates on encoded structures -/

section Enc

variable (q : Param) (I : Instance)

/-- The encoded structure, on `Univ I`. -/
@[reducible] def strUniv : (L q).Structure (Univ I) := (encoding q).str I

attribute [local instance] strUniv

theorem enc_isTime (x : Univ I) : IsTime q x ↔ ∃ i, x = Sum.inl i := by
  change relBool q I Rel.time ![x] = true ↔ _
  rcases x with i | d | p <;> simp [relBool]

theorem enc_isObj (x : Univ I) : IsObj q x ↔ ∃ d, x = objElem d := by
  change relBool q I Rel.obj ![x] = true ↔ _
  rcases x with i | d | p <;> simp [relBool, objElem]

theorem enc_isBefore (u : Univ I) (i : Fin I.slices.length) :
    IsBefore q u (Sum.inl i : Univ I) ↔ ∃ j, u = Sum.inl j ∧ j < i := by
  change relBool q I Rel.before ![u, Sum.inl i] = true ↔ _
  rcases u with j | d | p <;> simp [relBool]

theorem enc_isNow (x : Univ I) :
    IsNow q x ↔ ∃ i : Fin I.slices.length, x = Sum.inl i ∧ I.time = I.lo + (i : ℕ) := by
  change relBool q I Rel.now ![x] = true ↔ _
  rcases x with i | d | p <;> simp [relBool]

theorem enc_isAns (x : Univ I) :
    IsAns q x ↔ ∃ d, x = objElem d ∧ d.1 = I.obj := by
  change relBool q I Rel.ans ![x] = true ↔ _
  rcases x with i | d | p <;> simp [relBool, objElem]

theorem enc_isBad (x : Univ I) : IsBad q x ↔ badb q I = true := Iff.rfl

theorem enc_timeIdx (i : Fin I.slices.length) :
    timeIdx q (Sum.inl i : Univ I) = i := by
  unfold timeIdx
  have e : {u : Univ I // IsTime q u ∧ IsBefore q u (Sum.inl i)} ≃
      {j : Fin I.slices.length // j < i} :=
    { toFun := fun u => ⟨(((enc_isBefore q I u.1 i).1 u.2.2).choose),
        ((enc_isBefore q I u.1 i).1 u.2.2).choose_spec.2⟩
      invFun := fun j => ⟨Sum.inl j.1, (enc_isTime q I _).2 ⟨_, rfl⟩,
        (enc_isBefore q I _ i).2 ⟨_, rfl, j.2⟩⟩
      left_inv := fun u => by
        apply Subtype.ext
        exact ((enc_isBefore q I u.1 i).1 u.2.2).choose_spec.1.symm
      right_inv := fun j => by
        apply Subtype.ext
        have := ((enc_isBefore q I (Sum.inl j.1) i).1
          ((enc_isBefore q I _ i).2 ⟨_, rfl, j.2⟩)).choose_spec.1
        exact (Sum.inl_injective this).symm }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Fin.card_Iio i]
  congr 1
  ext j
  simp

theorem badb_eq_false_iff : badb q I = false ↔
    ∀ s ∈ I.slices, ∀ x ∈ s, EDBArity q x.1 x.2.length := by
  simp [badb, edbArityb_iff]

theorem objVal_objElem (d : Obj I) : objVal (objElem d) = d.1 := rfl

theorem ofFn_objVal {m : ℕ} (xs : Fin m → Univ I) (ds : List (Obj I))
    (h : ds.map objElem = List.ofFn xs) :
    List.ofFn (fun j => objVal (xs j)) = ds.map Subtype.val := by
  have : List.ofFn (fun j => objVal (xs j)) = (List.ofFn xs).map objVal := by
    rw [List.map_ofFn]; rfl
  rw [this, ← h, List.map_map]
  rfl

theorem enc_fact (R m : ℕ) (h : EDBArity q R m) (i : Fin I.slices.length)
    (xs : Fin m → Univ I) :
    RelMap (factSym q R m h) (Fin.cons (Sum.inl i) xs : Fin (m + 1) → Univ I) ↔
      (∀ j, (objOf (xs j)).isSome) ∧
        (R, List.ofFn fun j => objVal (xs j)) ∈ I.slices.get i := by
  change factb I R m (Fin.cons (Sum.inl i) xs : Fin (m + 1) → Univ I) = true ↔ _
  simp [factb]

theorem enc_facts (hb : badb q I = false) (t : ℤ) (R : ℕ) (ds : List (Obj I)) :
    Facts q (Univ I) t R (ds.map objElem) ↔ I.facts (t + I.lo) R (ds.map Subtype.val) := by
  constructor
  · rintro ⟨x, hx, hidx, -, m, h, xs, hds, hrel⟩
    obtain ⟨i, rfl⟩ := (enc_isTime q I x).1 hx
    rw [enc_timeIdx] at hidx
    have hmem := ((enc_fact q I R m h i xs).1 hrel).2
    rw [ofFn_objVal I xs ds hds] at hmem
    refine ⟨i, I.slices.get i, by simp, by omega, hmem⟩
  · rintro ⟨k, s, hs, ht, hmem⟩
    obtain ⟨hk, rfl⟩ : ∃ hk : k < I.slices.length, s = I.slices[k] := by
      rw [List.getElem?_eq_some_iff] at hs
      obtain ⟨hk, rfl⟩ := hs
      exact ⟨hk, rfl⟩
    let i : Fin I.slices.length := ⟨k, hk⟩
    have hR : EDBArity q R (ds.map objElem).length := by
      have := (badb_eq_false_iff q I).1 hb _ (List.getElem_mem hk) _ hmem
      simpa using this
    refine ⟨Sum.inl i, (enc_isTime q I _).2 ⟨_, rfl⟩, ?_, ?_, _, hR, (ds.map objElem).get,
      (List.ofFn_get _).symm, ?_⟩
    · rw [enc_timeIdx]; simp [i]; omega
    · intro d hd
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hd
      exact (enc_isObj q I _).2 ⟨d, rfl⟩
    · rw [enc_fact]
      refine ⟨fun j => ?_, ?_⟩
      · simp [objElem, objOf]
      · rw [ofFn_objVal I _ ds (List.ofFn_get _).symm]
        exact hmem

end Enc

/-! ## Well-formedness -/

open DescriptiveComplexity

section WF

variable (q : Param)

/-- Well-formedness, as a property of structures: time points and objects are disjoint;
`before` is a strict linear order on the time points; at most one element is marked `now`,
and it is a time point; at most one element is marked `ans`, and it is an object; the first
argument of every `fact` atom is a time point and the others are objects. -/
def WF (A : Type) [(L q).Structure A] : Prop :=
  (∀ x : A, ¬ (IsTime q x ∧ IsObj q x)) ∧
  (∀ x y : A, IsBefore q x y → IsTime q x ∧ IsTime q y) ∧
  (∀ x : A, ¬ IsBefore q x x) ∧
  (∀ x y z : A, IsBefore q x y → IsBefore q y z → IsBefore q x z) ∧
  (∀ x y : A, IsTime q x → IsTime q y → x = y ∨ IsBefore q x y ∨ IsBefore q y x) ∧
  (∀ x : A, IsNow q x → IsTime q x) ∧
  (∀ x y : A, IsNow q x → IsNow q y → x = y) ∧
  (∀ x : A, IsAns q x → IsObj q x) ∧
  (∀ x y : A, IsAns q x → IsAns q y → x = y) ∧
  (∀ R m (h : EDBArity q R m) (v : Fin (m + 1) → A), RelMap (factSym q R m h) v →
    IsTime q (v 0) ∧ ∀ j : Fin m, IsObj q (v j.succ))

/-- Time points and objects are disjoint. -/
noncomputable def wfDisjoint : (L q).Sentence :=
  fo% ∀ x, ¬ ((timeSym q)(x) ∧ (objSym q)(x))

/-- `before` relates time points. -/
noncomputable def wfBeforeTyped : (L q).Sentence :=
  fo% ∀ x y, (beforeSym q)(x, y) → (timeSym q)(x) ∧ (timeSym q)(y)

/-- `before` is irreflexive. -/
noncomputable def wfIrrefl : (L q).Sentence :=
  fo% ∀ x, ¬ (beforeSym q)(x, x)

/-- `before` is transitive. -/
noncomputable def wfTrans : (L q).Sentence :=
  fo% ∀ x y z, (beforeSym q)(x, y) ∧ (beforeSym q)(y, z) → (beforeSym q)(x, z)

/-- `before` is total on time points. -/
noncomputable def wfTotal : (L q).Sentence :=
  fo% ∀ x y, (timeSym q)(x) ∧ (timeSym q)(y) →
    x ≐ y ∨ (beforeSym q)(x, y) ∨ (beforeSym q)(y, x)

/-- The `now` element is a time point. -/
noncomputable def wfNowTyped : (L q).Sentence :=
  fo% ∀ x, (nowSym q)(x) → (timeSym q)(x)

/-- At most one element is marked `now`. -/
noncomputable def wfNowUnique : (L q).Sentence :=
  fo% ∀ x y, (nowSym q)(x) ∧ (nowSym q)(y) → x ≐ y

/-- The `ans` element is an object. -/
noncomputable def wfAnsTyped : (L q).Sentence :=
  fo% ∀ x, (ansSym q)(x) → (objSym q)(x)

/-- At most one element is marked `ans`. -/
noncomputable def wfAnsUnique : (L q).Sentence :=
  fo% ∀ x y, (ansSym q)(x) ∧ (ansSym q)(y) → x ≐ y

/-- The atoms of `fact R m h` have a time point first and objects next. -/
noncomputable def wfFactTyped (R m : ℕ) (h : EDBArity q R m) : (L q).Sentence :=
  Formula.iAlls (Fin (m + 1))
    (((factSym q R m h).formula fun i => Term.var (Sum.inr i)).imp
      ((timeSym q).formula₁ (Term.var (Sum.inr 0)) ⊓
        Formula.iInf fun j : Fin m => (objSym q).formula₁ (Term.var (Sum.inr j.succ))))

/-- The typing of the `fact` atoms, for all EDB relations of the program. -/
noncomputable def wfFacts : (L q).Sentence :=
  ((edbSyms q.1.prog).attach.map fun p =>
    wfFactTyped q p.1.1 p.1.2 ((mem_edbSyms q _ _).1 p.2)).foldr (· ⊓ ·) ⊤

/-- The well-formedness sentence (see `WF`). -/
noncomputable def wfSentence : (L q).Sentence :=
  wfDisjoint q ⊓ (wfBeforeTyped q ⊓ (wfIrrefl q ⊓ (wfTrans q ⊓ (wfTotal q ⊓
    (wfNowTyped q ⊓ (wfNowUnique q ⊓ (wfAnsTyped q ⊓ (wfAnsUnique q ⊓ wfFacts q))))))))

/-- Well-formed structures. -/
noncomputable def wellFormed : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

variable {A : Type} [(L q).Structure A]

theorem realize_foldr_inf (l : List (L q).Sentence) :
    A ⊨ l.foldr (· ⊓ ·) ⊤ ↔ ∀ φ ∈ l, A ⊨ φ := by
  induction l with
  | nil => simp [Sentence.Realize, Formula.Realize]
  | cons φ l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih]
    exact Formula.realize_inf

theorem realize_wfFactTyped (R m : ℕ) (h : EDBArity q R m) :
    A ⊨ wfFactTyped q R m h ↔ ∀ v : Fin (m + 1) → A, RelMap (factSym q R m h) v →
      IsTime q (v 0) ∧ ∀ j : Fin m, IsObj q (v j.succ) := by
  simp only [wfFactTyped, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel, Formula.realize_rel₁, Formula.realize_iInf,
    Term.realize_var, Sum.elim_inr, IsTime, IsObj]

theorem realize_wfFacts : A ⊨ wfFacts q ↔ ∀ R m (h : EDBArity q R m) (v : Fin (m + 1) → A),
    RelMap (factSym q R m h) v → IsTime q (v 0) ∧ ∀ j : Fin m, IsObj q (v j.succ) := by
  rw [wfFacts, realize_foldr_inf]
  constructor
  · intro H R m h
    have hm : (R, m) ∈ edbSyms q.1.prog := (mem_edbSyms q R m).2 h
    have := H _ (List.mem_map.2 ⟨⟨(R, m), hm⟩, List.mem_attach _ _, rfl⟩)
    exact (realize_wfFactTyped q R m h).1 this
  · intro H φ hφ
    obtain ⟨⟨⟨R, m⟩, hm⟩, -, rfl⟩ := List.mem_map.1 hφ
    exact (realize_wfFactTyped q R m _).2 (H R m _)

theorem realize_wfSentence : A ⊨ wfSentence q ↔ WF q A := by
  have hF : Formula.Realize (wfFacts q) (default : Empty → A) ↔ _ := realize_wfFacts q
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, hF]
  simp only [wfDisjoint, wfBeforeTyped, wfIrrefl, wfTrans, wfTotal, wfNowTyped, wfNowUnique,
    wfAnsTyped, wfAnsUnique, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  simp only [WF, IsTime, IsObj, IsBefore, IsNow, IsAns]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))))))))
  · exact ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
  · exact ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩
  · exact ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
  · exact ⟨fun h x y z h1 h2 => h ![x, y, z] ⟨h1, h2⟩, fun h i hi => h (i 0) (i 1) (i 2) hi.1 hi.2⟩
  · exact ⟨fun h x y h1 h2 => h ![x, y] ⟨h1, h2⟩, fun h i hi => h (i 0) (i 1) hi.1 hi.2⟩
  · exact ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
  · exact ⟨fun h x y h1 h2 => h ![x, y] ⟨h1, h2⟩, fun h i hi => h (i 0) (i 1) hi.1 hi.2⟩
  · exact ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
  · exact ⟨fun h x y h1 h2 => h ![x, y] ⟨h1, h2⟩, fun h i hi => h (i 0) (i 1) hi.1 hi.2⟩

end WF

/-! ## Encoded instances are well-formed, and the encoding is faithful -/

section Faithful

variable (q : Param) (I : Instance)

attribute [local instance] strUniv

theorem enc_isBefore' (u v : Univ I) :
    IsBefore q u v ↔ ∃ i j, u = Sum.inl i ∧ v = Sum.inl j ∧ i < j := by
  change relBool q I Rel.before ![u, v] = true ↔ _
  rcases u with i | d | p <;> rcases v with j | e | r <;> simp [relBool]

theorem enc_fact_typed (R m : ℕ) (h : EDBArity q R m) (v : Fin (m + 1) → Univ I)
    (hv : RelMap (factSym q R m h) v) :
    (∃ i, v 0 = Sum.inl i) ∧ ∀ j : Fin m, ∃ d, v j.succ = objElem d := by
  change factb I R m v = true at hv
  unfold factb at hv
  split at hv
  · rename_i i hi
    refine ⟨⟨i, hi⟩, fun j => ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hv
    have := hv.1 j
    revert this
    rcases v j.succ with k | d | p <;> simp [objOf, objElem]
  · exact absurd hv (by simp)

theorem wf_enc : WF q (Univ I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hx'⟩
    obtain ⟨i, rfl⟩ := (enc_isTime q I x).1 hx
    obtain ⟨d, hd⟩ := (enc_isObj q I _).1 hx'
    cases hd
  · intro x y h
    obtain ⟨i, j, rfl, rfl, -⟩ := (enc_isBefore' q I x y).1 h
    exact ⟨(enc_isTime q I _).2 ⟨_, rfl⟩, (enc_isTime q I _).2 ⟨_, rfl⟩⟩
  · intro x h
    obtain ⟨i, j, rfl, hj, hij⟩ := (enc_isBefore' q I x x).1 h
    cases hj
    exact lt_irrefl _ hij
  · intro x y z h1 h2
    obtain ⟨i, j, rfl, rfl, hij⟩ := (enc_isBefore' q I _ _).1 h1
    obtain ⟨j', k, hj, rfl, hjk⟩ := (enc_isBefore' q I _ _).1 h2
    cases hj
    exact (enc_isBefore' q I _ _).2 ⟨i, k, rfl, rfl, hij.trans hjk⟩
  · intro x y hx hy
    obtain ⟨i, rfl⟩ := (enc_isTime q I x).1 hx
    obtain ⟨j, rfl⟩ := (enc_isTime q I y).1 hy
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl ((enc_isBefore' q I _ _).2 ⟨i, j, rfl, rfl, h⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((enc_isBefore' q I _ _).2 ⟨j, i, rfl, rfl, h⟩))
  · intro x hx
    obtain ⟨i, rfl, -⟩ := (enc_isNow q I x).1 hx
    exact (enc_isTime q I _).2 ⟨_, rfl⟩
  · intro x y hx hy
    obtain ⟨i, rfl, hi⟩ := (enc_isNow q I x).1 hx
    obtain ⟨j, rfl, hj⟩ := (enc_isNow q I y).1 hy
    have : (i : ℕ) = j := by omega
    rw [Fin.ext this]
  · intro x hx
    obtain ⟨d, rfl, -⟩ := (enc_isAns q I x).1 hx
    exact (enc_isObj q I _).2 ⟨_, rfl⟩
  · intro x y hx hy
    obtain ⟨d, rfl, hd⟩ := (enc_isAns q I x).1 hx
    obtain ⟨e, rfl, he⟩ := (enc_isAns q I y).1 hy
    rw [Subtype.ext (hd.trans he.symm)]
  · intro R m h v hv
    obtain ⟨⟨i, hi⟩, hj⟩ := enc_fact_typed q I R m h v hv
    refine ⟨(enc_isTime q I _).2 ⟨i, hi⟩, fun j => ?_⟩
    obtain ⟨d, hd⟩ := hj j
    exact (enc_isObj q I _).2 ⟨d, hd⟩

theorem mem_objSet_iff (d : ℕ) : d ∈ objSet I ↔ InDom I.facts d := by
  simp only [objSet, objList, List.mem_toFinset, List.mem_flatMap, InDom, Instance.facts]
  constructor
  · rintro ⟨s, hs, x, hx, hd⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    exact ⟨_, x.1, x.2, ⟨k, _, List.getElem?_eq_getElem hk, rfl, hx⟩, hd⟩
  · rintro ⟨t, R, ds, ⟨k, s, hs, -, hx⟩, hd⟩
    exact ⟨s, List.mem_of_getElem? hs, (R, ds), hx, hd⟩

/-- The database of an instance, over its objects as a type. -/
def objFacts : ℤ → ℕ → List (Obj I) → Prop := fun t R ds => I.facts t R (ds.map Subtype.val)

theorem objFacts_h1 (t : ℤ) (R : ℕ) (ds : List (Obj I)) :
    I.facts t R (ds.map Subtype.val) ↔ objFacts I (t + 0) R ds := by
  rw [add_zero]; rfl

theorem objFacts_h2 (t : ℤ) (R : ℕ) (ds' : List ℕ) (h : I.facts t R ds') :
    ∃ ds : List (Obj I), ds' = ds.map Subtype.val := by
  have H : ∀ d ∈ ds', d ∈ objSet I := fun d hd => (mem_objSet_iff I d).2 ⟨t, R, ds', h, hd⟩
  exact ⟨ds'.attach.map fun d => ⟨d.1, H d.1 d.2⟩, by simp⟩

theorem encFacts_h2 (t : ℤ) (R : ℕ) (ds' : List (Univ I)) (h : Facts q (Univ I) t R ds') :
    ∃ ds : List (Obj I), ds' = ds.map objElem := by
  obtain ⟨-, -, -, hobj, -⟩ := h
  have H : ∀ d ∈ ds', ∃ e, d = objElem e := fun d hd => (enc_isObj q I d).1 (hobj d hd)
  refine ⟨ds'.attach.map fun d => (H d.1 d.2).choose, ?_⟩
  simp only [List.map_map]
  conv_lhs => rw [← List.attach_map_subtype_val ds']
  exact List.map_congr_left fun d _ => (H d.1 d.2).choose_spec

theorem objElem_injective : Function.Injective (objElem (I := I)) := by
  intro a b h
  simpa [objElem] using h

theorem enc_inDom (hb : badb q I = false) (d : Obj I) :
    InDom (Facts q (Univ I)) (objElem d) ↔ InDom I.facts d.1 := by
  rw [inDom_transport (F := objFacts I) (objElem_injective I) (enc_facts q I hb)
    (encFacts_h2 q I),
    ← inDom_transport Subtype.val_injective (objFacts_h1 I) (objFacts_h2 I)]

theorem enc_certainAnswer (hb : badb q I = false) (t : ℤ) (d : Obj I) :
    CertainAnswer q.1.prog (Facts q (Univ I)) q.1.goal t (objElem d) ↔
      CertainAnswer q.1.prog I.facts q.1.goal (t + I.lo) d.1 := by
  rw [certainAnswer_transport (F := objFacts I) _ _ (objElem_injective I) (enc_facts q I hb)
    (encFacts_h2 q I),
    ← add_zero (t + I.lo),
    ← certainAnswer_transport _ _ Subtype.val_injective (objFacts_h1 I) (objFacts_h2 I),
    add_zero]

theorem size_pos : 0 < size I := by
  unfold size intLen; omega

theorem holds_enc_iff : Holds q (Univ I) ↔ IsYes q I := by
  have hne : Nonempty (Univ I) := ⟨Sum.inr (Sum.inr ⟨0, size_pos I⟩)⟩
  have hbad : (∀ x : Univ I, ¬ IsBad q x) ↔ badb q I = false := by
    simp only [enc_isBad, Bool.not_eq_true]
    exact ⟨fun h => h (Classical.arbitrary _), fun h _ => h⟩
  have htwo : (∃ x y : Univ I, IsTime q x ∧ IsTime q y ∧ x ≠ y) ↔ 1 < I.slices.length := by
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      obtain ⟨i, rfl⟩ := (enc_isTime q I x).1 hx
      obtain ⟨j, rfl⟩ := (enc_isTime q I y).1 hy
      have : i ≠ j := fun h => hxy (h ▸ rfl)
      have : (i : ℕ) ≠ j := fun h => this (Fin.ext h)
      omega
    · intro h
      refine ⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, h⟩, (enc_isTime q I _).2 ⟨_, rfl⟩,
        (enc_isTime q I _).2 ⟨_, rfl⟩, ?_⟩
      simp
  unfold Holds IsYes
  rw [hbad, htwo, badb_eq_false_iff]
  simp only [EDBArity]
  constructor
  · rintro ⟨hb, h2, ℓ, d, hn, -, ha, -, hdom, hca⟩
    have hb' : badb q I = false := (badb_eq_false_iff q I).2 hb
    obtain ⟨i, rfl, hi⟩ := (enc_isNow q I ℓ).1 hn
    obtain ⟨d, rfl, hd⟩ := (enc_isAns q I d).1 ha
    rw [enc_inDom q I hb', hd] at hdom
    rw [enc_timeIdx, enc_certainAnswer q I hb', hd] at hca
    refine ⟨h2, hb, by omega, by omega, hdom, ?_⟩
    rw [hi]; convert hca using 1; ring
  · rintro ⟨h2, hb, hlo, hhi, hdom, hca⟩
    have hb' : badb q I = false := (badb_eq_false_iff q I).2 hb
    let i : Fin I.slices.length := ⟨(I.time - I.lo).toNat, by omega⟩
    let d : Obj I := ⟨I.obj, (mem_objSet_iff I _).2 hdom⟩
    refine ⟨hb, h2, Sum.inl i, objElem d, (enc_isNow q I _).2 ⟨i, rfl, by simp [i]; omega⟩,
      (enc_isTime q I _).2 ⟨i, rfl⟩, (enc_isAns q I _).2 ⟨d, rfl, rfl⟩,
      (enc_isObj q I _).2 ⟨d, rfl⟩, (enc_inDom q I hb' d).2 hdom, ?_⟩
    rw [enc_timeIdx, enc_certainAnswer q I hb']
    convert hca using 1
    simp [i]; omega

end Faithful

theorem faithful (q : Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  let _ := strUniv q I
  change IsYes q I ↔ (Univ I ⊨ wfSentence q) ∧ Holds q (Univ I)
  rw [realize_wfSentence, holds_enc_iff]
  exact ⟨fun h => ⟨wf_enc q I, h⟩, And.right⟩

/-! ## The decoding -/

section Decoding

theorem mem_tuples (c m : ℕ) (xs : Fin m → Fin c) :
    xs ∈ (List.finRange (c ^ m)).map finFunctionFinEquiv.symm := by
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨finFunctionFinEquiv xs, Equiv.symm_apply_apply _ _⟩

variable (q : Param) (S : FinPresentation (L q))

/-- The presented `time` relation. -/
def tB (x : Fin S.card) : Bool := S.relBool (timeSym q) ![x]
/-- The presented `obj` relation. -/
def oB (x : Fin S.card) : Bool := S.relBool (objSym q) ![x]
/-- The presented `before` relation. -/
def bB (x y : Fin S.card) : Bool := S.relBool (beforeSym q) ![x, y]
/-- The presented `now` relation. -/
def nB (x : Fin S.card) : Bool := S.relBool (nowSym q) ![x]
/-- The presented `ans` relation. -/
def aB (x : Fin S.card) : Bool := S.relBool (ansSym q) ![x]
/-- The presented `bad` relation. -/
def badB (x : Fin S.card) : Bool := S.relBool (badSym q) ![x]

/-- The index of a time point: the number of time points before it. -/
def idxB (x : Fin S.card) : ℕ := (Finset.univ.filter fun u => tB q S u && bB q S u x).card

/-- The number of time points. -/
def numT : ℕ := (Finset.univ.filter fun u => tB q S u).card

/-- The atoms at a time point `x`: `R(d₁, …, dₘ)` for every EDB relation `R` of arity `m` and
all objects `d₁, …, dₘ` (numbered by their position in `Fin S.card`) with
`fact R m _ (x, d₁, …, dₘ)`. The `m`-tuples of elements are enumerated as the numbers below
`S.card ^ m`, each read as its `m` digits in base `S.card` (`finFunctionFinEquiv`). -/
def atomsAt (x : Fin S.card) : List (ℕ × List ℕ) :=
  (edbSyms q.1.prog).attach.flatMap fun p =>
    ((List.finRange (S.card ^ p.1.2)).map finFunctionFinEquiv.symm).filterMap fun xs =>
      if (List.finRange p.1.2).all (fun j => oB q S (xs j)) &&
          S.relBool (factSym q p.1.1 p.1.2 ((mem_edbSyms q _ _).1 p.2))
            (Fin.cons x xs : Fin (p.1.2 + 1) → Fin S.card) then
        some (p.1.1, List.ofFn fun j => (xs j : ℕ))
      else none

/-- The slice of index `k`: the atoms at the time points of index `k`. -/
def sliceB (k : ℕ) : List (ℕ × List ℕ) :=
  (List.finRange S.card).flatMap fun x =>
    if tB q S x && idxB q S x == k then atomsAt q S x else []

/-- The element marked `now` (and `time`), if any. -/
def nowB : Option (Fin S.card) := (List.finRange S.card).find? fun x => nB q S x && tB q S x

/-- The element marked `ans` (and `obj`), if any. -/
def ansB : Option (Fin S.card) := (List.finRange S.card).find? fun x => aB q S x && oB q S x

/-- The checks of the decoder: `before` is irreflexive, and at most one element is marked
`now` (among time points) and `ans` (among objects). -/
def wfb : Bool :=
  (List.finRange S.card).all (fun x => !bB q S x x) &&
  (List.finRange S.card).all (fun x => (List.finRange S.card).all fun y =>
    !(nB q S x && tB q S x && nB q S y && tB q S y) || x == y) &&
  (List.finRange S.card).all (fun x => (List.finRange S.card).all fun y =>
    !(aB q S x && oB q S x && aB q S y && oB q S y) || x == y)

/-- The decoded instance: `lo = 0`, the slices `sliceB 0, …, sliceB (numT - 1)`, the index of
the `now` element (`-1` if there is none) and the number of the `ans` element (`S.card`, which
is not an object, if there is none). -/
def decInst : Instance :=
  ⟨0, (List.range (numT q S)).map (sliceB q S),
    (match nowB q S with
      | some x => (idxB q S x : ℤ)
      | none => -1),
    (match ansB q S with
      | some x => (x : ℕ)
      | none => S.card)⟩

/-- The decoder: `none` when the checks `wfb` fail; a fixed no-instance when an element is
flagged `bad`; otherwise the instance `decInst`. -/
def decode : Option Instance :=
  if wfb q S then
    if (List.finRange S.card).any (badB q S) then some ⟨0, [], 0, 0⟩
    else some (decInst q S)
  else none

end Decoding

section DecodingProofs

variable (q : Param) (S : FinPresentation (L q))

theorem dec_timeIdx (x : Fin S.card) : timeIdx q x = idxB q S x := by
  classical
  unfold timeIdx idxB
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext u
  simp [IsTime, IsBefore, tB, bB]

theorem idxB_lt {x : Fin S.card} (hirr : bB q S x x = false) (hx : tB q S x = true) :
    idxB q S x < numT q S := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨x, by simp [hx], by simp [hirr]⟩
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hu ⊢
  exact hu.1

theorem mem_atomsAt (x : Fin S.card) (R : ℕ) (ds' : List ℕ) :
    (R, ds') ∈ atomsAt q S x ↔ ∃ m, ∃ h : EDBArity q R m, ∃ xs : Fin m → Fin S.card,
      (∀ j, oB q S (xs j) = true) ∧
      S.relBool (factSym q R m h) (Fin.cons x xs : Fin (m + 1) → Fin S.card) = true ∧
      ds' = List.ofFn fun j => (xs j : ℕ) := by
  simp [atomsAt]
  constructor
  · rintro ⟨a, b, h, k, ⟨ho, hr⟩, rfl, rfl⟩
    exact ⟨b, (mem_edbSyms q _ _).1 h, _, ho, hr, rfl⟩
  · rintro ⟨m, h, xs, ho, hr, rfl⟩
    have he : finFunctionFinEquiv.symm (finFunctionFinEquiv xs) = xs :=
      Equiv.symm_apply_apply _ _
    refine ⟨R, m, (mem_edbSyms q _ _).2 h, finFunctionFinEquiv xs, ?_, rfl, ?_⟩
    · rw [he]; exact ⟨ho, hr⟩
    · exact congrArg (fun ys : Fin m → Fin S.card => List.ofFn fun j => ((ys j : Fin S.card) : ℕ))
        he

theorem decInst_facts (hirr : ∀ x, bB q S x x = false) (t : ℤ) (R : ℕ) (ds' : List ℕ) :
    (decInst q S).facts t R ds' ↔
      ∃ x, tB q S x = true ∧ (idxB q S x : ℤ) = t ∧ (R, ds') ∈ atomsAt q S x := by
  simp only [Instance.facts, decInst, List.getElem?_map]
  constructor
  · rintro ⟨k, s, hs, ht, hmem⟩
    by_cases hk : k < numT q S
    · rw [List.getElem?_eq_getElem (by simpa using hk)] at hs
      simp only [List.getElem_range, Option.map_some, Option.some.injEq] at hs
      subst hs
      simp only [sliceB, List.mem_flatMap, List.mem_finRange, true_and] at hmem
      obtain ⟨x, hx⟩ := hmem
      by_cases hc : (tB q S x && idxB q S x == k) = true
      · simp only [hc, ↓reduceIte] at hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨x, hc.1, by omega, hx⟩
      · simp [hc] at hx
    · rw [List.getElem?_eq_none (by simpa using hk)] at hs
      simp at hs
  · rintro ⟨x, hx, ht, hmem⟩
    have hk := idxB_lt q S (hirr x) hx
    refine ⟨idxB q S x, sliceB q S (idxB q S x), by simp [hk], by omega, ?_⟩
    simp only [sliceB, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨x, by simp [hx, hmem]⟩

theorem decInst_h1 (hirr : ∀ x, bB q S x x = false) (t : ℤ) (R : ℕ) (ds : List (Fin S.card)) :
    (decInst q S).facts t R (ds.map Fin.val) ↔ Facts q (Fin S.card) (t + 0) R ds := by
  rw [decInst_facts q S hirr, add_zero]
  constructor
  · rintro ⟨x, hx, ht, hmem⟩
    obtain ⟨m, h, xs, ho, hr, hds⟩ := (mem_atomsAt q S x R _).1 hmem
    have hds' : ds = List.ofFn xs := by
      apply List.map_injective_iff.2 Fin.val_injective
      rw [hds, List.map_ofFn]; rfl
    refine ⟨x, hx, by rw [dec_timeIdx]; exact ht, ?_, m, h, xs, hds', hr⟩
    intro d hd
    rw [hds', List.mem_ofFn] at hd
    obtain ⟨j, rfl⟩ := hd
    exact ho j
  · rintro ⟨x, hx, ht, hobj, m, h, xs, rfl, hr⟩
    refine ⟨x, hx, by rw [← dec_timeIdx]; exact ht, (mem_atomsAt q S x R _).2
      ⟨m, h, xs, fun j => hobj _ ((List.mem_ofFn).2 ⟨j, rfl⟩), hr, ?_⟩⟩
    rw [List.map_ofFn]; rfl

theorem decInst_h2 (hirr : ∀ x, bB q S x x = false) (t : ℤ) (R : ℕ) (ds' : List ℕ)
    (h : (decInst q S).facts t R ds') : ∃ ds : List (Fin S.card), ds' = ds.map Fin.val := by
  obtain ⟨x, -, -, hmem⟩ := (decInst_facts q S hirr t R ds').1 h
  obtain ⟨m, -, xs, -, -, rfl⟩ := (mem_atomsAt q S x R _).1 hmem
  exact ⟨List.ofFn xs, by rw [List.map_ofFn]; rfl⟩

theorem wfb_spec (h : wfb q S = true) :
    (∀ x, bB q S x x = false) ∧
    (∀ x y, nB q S x = true → tB q S x = true → nB q S y = true → tB q S y = true → x = y) ∧
    (∀ x y, aB q S x = true → oB q S x = true → aB q S y = true → oB q S y = true → x = y) := by
  simp only [wfb, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun x y a b c d => ?_, fun x y a b c d => ?_⟩
  · rcases h2 x y with h | h
    · simp_all
    · exact h
  · rcases h3 x y with h | h
    · simp_all
    · exact h

theorem wfb_of_WF (h : WF q (Fin S.card)) : wfb q S = true := by
  obtain ⟨-, -, hirr, -, -, -, hnow, -, hans, -⟩ := h
  simp only [wfb, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨⟨fun x => ?_, fun x y => ?_⟩, fun x y => ?_⟩
  · have := hirr x
    simpa [IsBefore, bB] using this
  · by_cases hx : nB q S x = true <;> by_cases hy : nB q S y = true <;> simp_all
    right; exact hnow x y hx hy
  · by_cases hx : aB q S x = true <;> by_cases hy : aB q S y = true <;> simp_all
    right; exact hans x y hx hy

theorem decInst_atoms_good (s : List (ℕ × List ℕ)) (hs : s ∈ (decInst q S).slices)
    (a : ℕ × List ℕ) (ha : a ∈ s) : q.1.prog.IsEDB a.1 ∧ q.1.prog.HasArity a.1 a.2.length := by
  simp only [decInst, List.mem_map, List.mem_range] at hs
  obtain ⟨k, -, rfl⟩ := hs
  simp only [sliceB, List.mem_flatMap, List.mem_finRange, true_and] at ha
  obtain ⟨x, hx⟩ := ha
  by_cases hc : (tB q S x && idxB q S x == k) = true
  · simp only [hc, ↓reduceIte] at hx
    obtain ⟨R, ds'⟩ := a
    obtain ⟨m, h, xs, -, -, rfl⟩ := (mem_atomsAt q S x R ds').1 hx
    simp only [List.length_ofFn]
    exact h
  · simp [hc] at hx

theorem decode_sound (I : Instance) (hI : I ∈ decode q S) :
    IsYes q I ↔ Holds q (Fin S.card) := by
  rw [Option.mem_def] at hI
  unfold decode at hI
  split_ifs at hI with hw hbad
  · cases hI
    refine ⟨fun h => absurd h.1 (by simp), fun h => ?_⟩
    obtain ⟨x, -, hx⟩ := List.any_eq_true.1 hbad
    exact absurd hx (h.1 x)
  · cases hI
    obtain ⟨hirr, hnow, hans⟩ := wfb_spec q S hw
    have hnb : ∀ x : Fin S.card, ¬ IsBad q x := fun x hx =>
      hbad (List.any_eq_true.2 ⟨x, List.mem_finRange x, hx⟩)
    have hlen : (decInst q S).slices.length = numT q S := by simp [decInst]
    have htwo : (∃ x y : Fin S.card, IsTime q x ∧ IsTime q y ∧ x ≠ y) ↔ 1 < numT q S := by
      rw [numT, Finset.one_lt_card_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, y, hx, hy, hxy⟩ => ⟨x, y, hx, hy, hxy⟩,
        fun ⟨x, y, hx, hy, hxy⟩ => ⟨x, y, hx, hy, hxy⟩⟩
    have h1 := decInst_h1 q S hirr
    have h2 := decInst_h2 q S hirr
    have key : ((decInst q S).lo ≤ (decInst q S).time ∧
        (decInst q S).time < (decInst q S).lo + numT q S ∧
        InDom (decInst q S).facts (decInst q S).obj ∧
        CertainAnswer q.1.prog (decInst q S).facts q.1.goal (decInst q S).time
          (decInst q S).obj) ↔
        ∃ ℓ d : Fin S.card, IsNow q ℓ ∧ IsTime q ℓ ∧ IsAns q d ∧ IsObj q d ∧
          InDom (Facts q (Fin S.card)) d ∧
          CertainAnswer q.1.prog (Facts q (Fin S.card)) q.1.goal (timeIdx q ℓ) d := by
      cases hn : nowB q S with
      | none =>
        have : ∀ ℓ : Fin S.card, IsNow q ℓ → IsTime q ℓ → False := by
          intro ℓ h1 h2
          have := List.find?_eq_none.1 hn ℓ (List.mem_finRange ℓ)
          simp_all [IsNow, IsTime, nB, tB]
        simp only [decInst, hn]
        constructor
        · rintro ⟨h, -⟩; omega
        · rintro ⟨ℓ, d, hℓ, hℓ', -⟩; exact absurd (this ℓ hℓ hℓ') id
      | some ℓ0 =>
        have hℓ0 := List.find?_some hn
        simp only [Bool.and_eq_true] at hℓ0
        have hℓ : ∀ ℓ : Fin S.card, IsNow q ℓ → IsTime q ℓ → ℓ = ℓ0 :=
          fun ℓ h1 h2 => hnow ℓ ℓ0 h1 h2 hℓ0.1 hℓ0.2
        have hidx := idxB_lt q S (hirr ℓ0) hℓ0.2
        cases ha : ansB q S with
        | none =>
          have : ∀ d : Fin S.card, IsAns q d → IsObj q d → False := by
            intro d h1 h2
            have := List.find?_eq_none.1 ha d (List.mem_finRange d)
            simp_all [IsAns, IsObj, aB, oB]
          simp only [decInst, hn, ha]
          constructor
          · rintro ⟨-, -, ⟨t, R, ds', hf, hm⟩, -⟩
            obtain ⟨ds, rfl⟩ := h2 t R ds' hf
            obtain ⟨d, -, hd⟩ := List.mem_map.1 hm
            exact absurd hd (Nat.ne_of_lt d.2)
          · rintro ⟨ℓ, d, -, -, hd, hd', -⟩; exact absurd (this d hd hd') id
        | some d0 =>
          have hd0 := List.find?_some ha
          simp only [Bool.and_eq_true] at hd0
          have hd : ∀ d : Fin S.card, IsAns q d → IsObj q d → d = d0 :=
            fun d h1 h2 => hans d d0 h1 h2 hd0.1 hd0.2
          have htime : (decInst q S).time = idxB q S ℓ0 := by simp [decInst, hn]
          have hobj : (decInst q S).obj = d0 := by simp [decInst, ha]
          have hlo : (decInst q S).lo = 0 := rfl
          rw [htime, hobj, hlo, inDom_transport Fin.val_injective h1 h2,
            certainAnswer_transport _ _ Fin.val_injective h1 h2, add_zero]
          constructor
          · rintro ⟨-, -, hdom, hca⟩
            refine ⟨ℓ0, d0, hℓ0.1, hℓ0.2, hd0.1, hd0.2, hdom, ?_⟩
            rwa [dec_timeIdx]
          · rintro ⟨ℓ, d, hn1, hn2, ha1, ha2, hdom, hca⟩
            obtain rfl := hℓ ℓ hn1 hn2
            obtain rfl := hd d ha1 ha2
            refine ⟨by omega, by omega, hdom, ?_⟩
            rwa [dec_timeIdx] at hca
    constructor
    · rintro ⟨htw, -, hlo, hhi, hdom, hca⟩
      rw [hlen] at htw hhi
      exact ⟨hnb, htwo.2 htw, key.1 ⟨hlo, hhi, hdom, hca⟩⟩
    · rintro ⟨-, htw, h⟩
      obtain ⟨hlo, hhi, hdom, hca⟩ := key.2 h
      refine ⟨by rw [hlen]; exact htwo.1 htw, decInst_atoms_good q S, hlo, by rw [hlen]; exact hhi,
        hdom, hca⟩

theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode q S).isSome := by
  have hwf : WF q (Fin S.card) := (realize_wfSentence q).1 hW
  unfold decode
  simp only [wfb_of_WF q S hwf, ↓reduceIte]
  split_ifs <;> rfl

end DecodingProofs

/-- The decoding of well-formed structures into instances (see `decode`). -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound q
  total := fun S hpos hW => decode_total q S hpos hW

end Spec

/-- Lemma 14 of the paper, for every value of the fixed part: the answering problem of a
connected, vertically unbounded datalog^○_lm query `(π, G)`, on well-formed structures, is
LOGSPACE-hard. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.LOGSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
