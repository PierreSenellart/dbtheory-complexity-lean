import Proof.HardSem
import DescriptiveComplexity.Syntax

/-!
# The reduction from deterministic space-bounded machine acceptance

An ordered first-order interpretation building, from a machine, the temporal
database with two time points whose first slice holds the rigid facts of the
machine.
-/

namespace Hard

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-- The source vocabulary: machines with a linear order. -/
abbrev SL : Language := Language.turing.sum Language.order

/-- The tags of the interpretation: objects, and the two time points. -/
inductive Tg
  | obj
  | t0
  | t1
  deriving DecidableEq

instance : Fintype Tg := ⟨{.obj, .t0, .t1}, fun x => by cases x <;> simp⟩
instance : Nonempty Tg := ⟨.obj⟩

abbrev posnS : SL.Relations 1 := Sum.inl tmPosn
abbrev trS : SL.Relations 1 := Sum.inl tmTr
abbrev startS : SL.Relations 1 := Sum.inl tmStart
abbrev accS : SL.Relations 1 := Sum.inl tmAcc
abbrev blankS : SL.Relations 1 := Sum.inl tmBlank
abbrev rightS : SL.Relations 1 := Sum.inl tmRight
abbrev leS : SL.Relations 2 := Sum.inl tmLe
abbrev srcS : SL.Relations 2 := Sum.inl tmSrc
abbrev readS : SL.Relations 2 := Sum.inl tmRead
abbrev dstS : SL.Relations 2 := Sum.inl tmDst
abbrev writeS : SL.Relations 2 := Sum.inl tmWrite
abbrev inpS : SL.Relations 2 := Sum.inl tmInp
abbrev ordS : SL.Relations 2 := Sum.inr leSymb

section Builders

variable {α : Type}

def ordF (x y : α) : SL.Formula α := fo%[x, y] ordS(x, y)
noncomputable def minF (x : α) : SL.Formula α := fo%[x] ∀ y, ordF⟨x, y⟩
noncomputable def initF (p a : α) : SL.Formula α :=
  fo%[p, a] inpS(p, a) ∨ ((∀ b, ¬ inpS(p, b)) ∧ blankS(a))
def startF (q : α) : SL.Formula α := fo%[q] startS(q)
def accF (q : α) : SL.Formula α := fo%[q] accS(q)
noncomputable def minPosF (p : α) : SL.Formula α :=
  fo%[p] posnS(p) ∧ ∀ r, posnS(r) → leS(p, r)
noncomputable def succPosF (p p' : α) : SL.Formula α :=
  fo%[p, p'] posnS(p) ∧ posnS(p') ∧ leS(p, p') ∧ ¬ p ≐ p' ∧
    ∀ r, posnS(r) → leS(p, r) → leS(r, p') → r ≐ p ∨ r ≐ p'
noncomputable def stepFactF (q a q' b p p' : α) : SL.Formula α :=
  fo%[q, a, q', b, p, p'] ∃ τ, trS(τ) ∧ srcS(τ, q) ∧ readS(τ, a) ∧ dstS(τ, q') ∧
    writeS(τ, b) ∧ ((rightS(τ) ∧ succPosF⟨p, p'⟩) ∨ (¬ rightS(τ) ∧ succPosF⟨p', p⟩))
def neqF (x y : α) : SL.Formula α := fo%[x, y] ¬ x ≐ y
noncomputable def goodF : SL.Formula α :=
  SpaceTM.wfF leS inpS posnS blankS ⊓ SpaceTM.detF trS startS srcS readS dstS writeS

end Builders

/-- The rigid fact of each EDB symbol; variable `0` is the time point and
variable `k + 1` the `k`-th argument. -/
noncomputable def edbF : ℕ → SL.Formula ℕ
  | 0 => initF 1 2
  | 1 => startF 1
  | 2 => minPosF 1
  | 3 => stepFactF 1 2 3 4 5 6
  | 4 => accF 1
  | 5 => neqF 1 2
  | 6 => ⊤
  | _ => ⊥

/-- Reading variable `k` as the coordinate `k mod (m + 1)`. -/
def modVar (m : ℕ) (k : ℕ) : Fin (m + 1) × Fin 1 := (⟨k % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, 0)

/-- The interpretation. -/
noncomputable def interp : FOInterpretation SL (L qp) Tg 1 where
  relFormula {n} R tags :=
    match n, R with
    | _, .time => if tags 0 = .obj then ⊥ else minF (0, 0)
    | _, .lt => if tags 0 = .t0 ∧ tags 1 = .t1 then minF (0, 0) ⊓ minF (1, 0) else ⊥
    | _, .now => if tags 0 = .t0 then minF (0, 0) else ⊥
    | _, .pad => ⊥
    | _, .bad => ∼ goodF
    | _, .goal _ => ⊥
    | _, .edb R m _ =>
      if tags 0 = .t0 ∧ ∀ i : Fin m, tags i.succ = .obj then
        minF (0, 0) ⊓ (edbF R).relabel (modVar m)
      else ⊥

section Realize

variable {A : Type} [Language.turing.Structure A] [LinearOrder A] {α : Type} {v : α → A}

@[simp] theorem realize_ordF (x y : α) : (ordF x y).Realize v ↔ v x ≤ v y := by
  simp only [ordF, Formula.realize_rel₂, Term.realize_var]; exact Iff.rfl

@[simp] theorem realize_minF (x : α) : (minF x).Realize v ↔ ∀ y, v x ≤ y := by
  simp only [minF, Formula.realize_iAlls, realize_ordF]
  constructor
  · intro h y; simpa using h (fun _ => y)
  · intro h i; simpa using h (i 0)

theorem tTr (a : A) : (RelMap trS ![a] : Prop) ↔ (tmData A).Tr a := Iff.rfl
theorem tStart (a : A) : (RelMap startS ![a] : Prop) ↔ (tmData A).Start a := Iff.rfl
theorem tAcc (a : A) : (RelMap accS ![a] : Prop) ↔ (tmData A).Acc a := Iff.rfl
theorem tPosn (a : A) : (RelMap posnS ![a] : Prop) ↔ (tmData A).Posn a := Iff.rfl
theorem tBlank (a : A) : (RelMap blankS ![a] : Prop) ↔ (tmData A).Blank a := Iff.rfl
theorem tRight (a : A) : (RelMap rightS ![a] : Prop) ↔ (tmData A).Right a := Iff.rfl
theorem tLe (a b : A) : (RelMap leS ![a, b] : Prop) ↔ (tmData A).Le a b := Iff.rfl
theorem tSrc (a b : A) : (RelMap srcS ![a, b] : Prop) ↔ (tmData A).Src a b := Iff.rfl
theorem tRead (a b : A) : (RelMap readS ![a, b] : Prop) ↔ (tmData A).Read a b := Iff.rfl
theorem tDst (a b : A) : (RelMap dstS ![a, b] : Prop) ↔ (tmData A).Dst a b := Iff.rfl
theorem tWrite (a b : A) : (RelMap writeS ![a, b] : Prop) ↔ (tmData A).Write a b := Iff.rfl
theorem tInp (a b : A) : (RelMap inpS ![a, b] : Prop) ↔ (tmData A).Inp a b := Iff.rfl

@[simp] theorem realize_initF (p a : α) :
    (initF p a).Realize v ↔ (tmData A).InitTape (v p) (v a) := by
  simp only [initF, Formula.realize_sup, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_rel₂, Formula.realize_rel₁, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, TMData.InitTape]
  simp only [tInp, tBlank]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun b => by simpa using h1 (fun _ => b), h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun i => h1 (i 0), h2⟩

@[simp] theorem realize_startF (q : α) : (startF q).Realize v ↔ (tmData A).Start (v q) := by
  simp only [startF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl

@[simp] theorem realize_accF (q : α) : (accF q).Realize v ↔ (tmData A).Acc (v q) := by
  simp only [accF, Formula.realize_rel₁, Term.realize_var]; exact Iff.rfl

@[simp] theorem realize_neqF (x y : α) : (neqF x y).Realize v ↔ v x ≠ v y := by
  simp [neqF]

@[simp] theorem realize_minPosF (p : α) :
    (minPosF p).Realize v ↔ MinPos (tmData A).Le (tmData A).Posn (v p) := by
  simp only [minPosF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel₂, Formula.realize_rel₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    MinPos, tPosn, tLe]
  refine and_congr Iff.rfl ⟨fun h q hq => h (fun _ => q) hq, fun h i hi => h (i 0) hi⟩

@[simp] theorem realize_succPosF (p p' : α) :
    (succPosF p p').Realize v ↔ SuccPos (tmData A).Le (tmData A).Posn (v p) (v p') := by
  simp only [succPosF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel₂, Formula.realize_rel₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    SuccPos, tPosn, tLe, Formula.realize_not, Formula.realize_equal, Formula.realize_sup]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h r hr h1 h2 => h (fun _ => r) hr h1 h2, fun h i hi h1 h2 => h (i 0) hi h1 h2⟩)))

@[simp] theorem realize_stepFactF (q a q' b p p' : α) :
    (stepFactF q a q' b p p').Realize v ↔
      StepFact (tmData A) (v q) (v a) (v q') (v b) (v p) (v p') := by
  simp only [stepFactF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_rel₂, Formula.realize_rel₁, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, realize_succPosF, StepFact, tTr, tSrc, tRead, tDst, tWrite,
    tRight]
  constructor
  · rintro ⟨i, h⟩; exact ⟨i 0, h⟩
  · rintro ⟨τ, h⟩; exact ⟨fun _ => τ, h⟩

theorem realize_goodF :
    (goodF (α := α)).Realize v ↔ (tmData A).WellFormed ∧ (tmData A).Deterministic := by
  simp only [goodF, Formula.realize_inf, SpaceTM.realize_wfF, SpaceTM.realize_detF]
  exact Iff.rfl

end Realize

section Map

variable {A : Type} [Language.turing.Structure A] [LinearOrder A]

/-- The object standing for an element. -/
def objE (x : A) : interp.Map A := (.obj, fun _ => x)

theorem isTime_iff (x : interp.Map A) : IsTime qp x ↔ x.1 ≠ .obj ∧ ∀ y, x.2 0 ≤ y := by
  unfold IsTime
  rw [FOInterpretation.relMap_map]
  simp only [timeR, interp]
  split_ifs with h
  · have h' : x.1 = Tg.obj := h
    simp [h']
  · have h' : x.1 ≠ Tg.obj := h
    simp [h']

theorem lt_iff (x y : interp.Map A) :
    Lt qp x y ↔ x.1 = .t0 ∧ y.1 = .t1 ∧ (∀ z, x.2 0 ≤ z) ∧ ∀ z, y.2 0 ≤ z := by
  unfold Lt
  rw [FOInterpretation.relMap_map]
  simp only [ltR, interp]
  split_ifs with h
  · have h' : x.1 = Tg.t0 ∧ y.1 = Tg.t1 := h
    simp [h']
  · have h' : ¬ (x.1 = Tg.t0 ∧ y.1 = Tg.t1) := h
    simp only [Formula.realize_bot, false_iff]
    tauto

theorem isNow_iff (x : interp.Map A) : IsNow qp x ↔ x.1 = .t0 ∧ ∀ y, x.2 0 ≤ y := by
  unfold IsNow
  rw [FOInterpretation.relMap_map]
  simp only [nowR, interp]
  split_ifs with h
  · have h' : x.1 = Tg.t0 := h
    simp [h']
  · have h' : x.1 ≠ Tg.t0 := h
    simp [h']

theorem not_isPad (x : interp.Map A) : ¬ IsPad qp x := by
  unfold IsPad
  rw [FOInterpretation.relMap_map]
  simp [padR, interp]

theorem isBad_iff : IsBad qp (interp.Map A) ↔
    ¬ ((tmData A).WellFormed ∧ (tmData A).Deterministic) := by
  unfold IsBad
  rw [FOInterpretation.relMap_map]
  simp only [badR, interp, Formula.realize_not, realize_goodF]

theorem edb_iff (R m : ℕ) (h : (R, m) ∈ edbSyms qp.1) (a : interp.Map A)
    (es : Fin m → interp.Map A) :
    RelMap (edbR qp R m h) (Matrix.vecCons a es) ↔
      a.1 = .t0 ∧ (∀ i, (es i).1 = .obj) ∧ (∀ y, a.2 0 ≤ y) ∧
        (edbF R).Realize (fun k => (Matrix.vecCons a es (modVar m k).1).2 0) := by
  rw [FOInterpretation.relMap_map]
  simp only [edbR, interp]
  split_ifs with hc
  · have hc' : a.1 = Tg.t0 ∧ ∀ i : Fin m, (es i).1 = Tg.obj := hc
    simp only [Formula.realize_inf, realize_minF, Formula.realize_relabel, hc', true_and]
    simp only [Function.comp_def, modVar, Matrix.cons_val_zero]
    tauto
  · have hc' : ¬ (a.1 = Tg.t0 ∧ ∀ i : Fin m, (es i).1 = Tg.obj) := hc
    simp only [Formula.realize_bot, false_iff]
    tauto

theorem objE_injective : Function.Injective (objE (A := A)) := by
  intro x y h
  have := congrArg (fun u : interp.Map A => u.2 0) h
  simpa [objE] using this

theorem eq_objE {u : interp.Map A} (h : u.1 = .obj) : u = objE (u.2 0) := by
  obtain ⟨t, f⟩ := u
  simp only at h
  subst h
  refine Prod.ext rfl ?_
  funext i
  simp only [objE]
  rw [Subsingleton.elim i 0]

theorem edbF_iff (R m : ℕ) (h : (R, m) ∈ edbSyms qp.1) (a : interp.Map A)
    (es : Fin m → interp.Map A) :
    (edbF R).Realize (fun k => (Matrix.vecCons a es (modVar m k).1).2 0) ↔
      Sem (tmData A) R (List.ofFn fun i => (es i).2 0) := by
  rw [edbSyms_eq] at h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp [edbF, Sem, modVar, List.ofFn_succ]

theorem rank_t0 {a : interp.Map A} (ha : a.1 = .t0) : rank qp a = 0 := by
  unfold rank
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨b, _, hb⟩ => ?_⟩
  rw [lt_iff] at hb
  rw [ha] at hb
  exact absurd hb.2.1 (by decide)

theorem sem_mem {R : ℕ} {xs : List A} (h : Sem (tmData A) R xs) :
    (R, xs.length) ∈ edbSyms qp.1 := by
  rw [edbSyms_eq]
  unfold Sem at h
  split at h <;> simp_all

theorem ofFn_objE {m : ℕ} {es : Fin m → interp.Map A} (h : ∀ i, (es i).1 = .obj) :
    List.ofFn es = (List.ofFn fun i => (es i).2 0).map objE := by
  rw [List.map_ofFn]
  congr 1
  funext i
  exact eq_objE (h i)

theorem absFact_iff [Finite A] [Nonempty A] (t : ℤ) (R : ℕ) (ds : List (interp.Map A)) :
    AbsFact qp (interp.Map A) t R ds ↔
      t = 0 ∧ ∃ xs : List A, ds = xs.map objE ∧ Sem (tmData A) R xs := by
  constructor
  · rintro ⟨a, -, hr, m, h, es, hes, hrel⟩
    rw [edb_iff] at hrel
    obtain ⟨ha, hobj, -, hF⟩ := hrel
    rw [rank_t0 ha] at hr
    refine ⟨by omega, _, ?_, (edbF_iff R m h a es).mp hF⟩
    rw [← hes, ofFn_objE hobj]
  · rintro ⟨rfl, xs, rfl, hs⟩
    obtain ⟨m0, hm0⟩ := Finite.exists_min (id : A → A)
    let a : interp.Map A := (.t0, fun _ => m0)
    refine ⟨a, (isTime_iff a).mpr ⟨fun h => Tg.noConfusion h, hm0⟩, by rw [rank_t0 rfl]; rfl, xs.length,
      sem_mem hs, fun i => objE (xs.get i), ?_, ?_⟩
    · conv_rhs => rw [← List.ofFn_get xs]
      rw [List.map_ofFn]
      rfl
    · rw [edb_iff]
      refine ⟨rfl, fun i => rfl, hm0, (edbF_iff R _ (sem_mem hs) a _).mpr ?_⟩
      have : (List.ofFn fun i => ((fun i => objE (xs.get i)) i).2 0) = xs := by
        simp only [objE]
        exact List.ofFn_get xs
      rw [this]
      exact hs

omit [Language.turing.Structure A] [LinearOrder A] in
theorem forall₂_objE : ∀ {us : List (interp.Map A)} {xs : List A},
    List.Forall₂ (fun u x => u = objE x) us xs → us = xs.map objE
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h t => by rw [h, forall₂_objE t, List.map_cons]

end Map

section Map2

variable {A : Type} [Language.turing.Structure A] [LinearOrder A]

/-- The correspondence between the objects of the image and the elements of the
machine. -/
def corr [Finite A] [Nonempty A] : Corr (absTDB qp (interp.Map A)) (tdb (tmData A)) 0 where
  rel u x := u = objE x
  dom_left u x h := by
    subst h
    exact ⟨0, 6, [objE x], (absFact_iff _ _ _).mpr ⟨rfl, [x], rfl, trivial⟩, by simp⟩
  dom_right _ _ _ := trivial
  func _ _ _ h h' := objE_injective (h.symm.trans h')
  inj _ _ _ h h' := h.trans h'.symm
  total u hu := by
    obtain ⟨t, R, ds, hf, hu⟩ := hu
    obtain ⟨-, xs, rfl, -⟩ := (absFact_iff _ _ _).mp hf
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu
    exact ⟨x, rfl⟩
  surj x _ := ⟨objE x, rfl⟩
  fact t R us xs h := by
    rw [forall₂_objE h]
    change AbsFact qp _ t R _ ↔ _
    rw [absFact_iff]
    simp only [tdb, sub_zero]
    refine and_congr Iff.rfl ⟨fun ⟨ys, hys, hs⟩ => ?_, fun hs => ⟨xs, rfl, hs⟩⟩
    rwa [List.map_injective_iff.mpr objE_injective hys]

/-- The first time point. -/
def t0E (m0 : A) : interp.Map A := (.t0, fun _ => m0)

theorem fin_goal_elim (i : Fin (goalArity qp.1)) : False := by
  have h := i.isLt
  have h2 := goalArity_qp
  omega

theorem time_eq [Finite A] {a b : interp.Map A} (ha : IsTime qp a) (hb : IsTime qp b)
    (h : a.1 = b.1) : a = b := by
  rw [isTime_iff] at ha hb
  refine Prod.ext h (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact le_antisymm (ha.2 _) (hb.2 _)

theorem wf_image [Finite A] : WF qp (interp.Map A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rw [lt_iff] at h
    rw [isTime_iff, isTime_iff, h.1, h.2.1]
    exact ⟨⟨fun e => Tg.noConfusion e, h.2.2.1⟩, ⟨fun e => Tg.noConfusion e, h.2.2.2⟩⟩
  · intro x h
    rw [lt_iff] at h
    rw [h.1] at h
    exact Tg.noConfusion h.2.1
  · rintro x y z ⟨h1, h2⟩
    rw [lt_iff] at h1 h2
    rw [h1.2.1] at h2
    exact absurd h2.1 (fun e => Tg.noConfusion e)
  · rintro x y ⟨hx, hy⟩
    have hx' := (isTime_iff x).mp hx
    have hy' := (isTime_iff y).mp hy
    rcases hx1 : x.1 with _ | _ | _ <;> rcases hy1 : y.1 with _ | _ | _
    all_goals first
      | exact absurd hx1 hx'.1
      | exact absurd hy1 hy'.1
      | exact Or.inl (time_eq hx hy (hx1.trans hy1.symm))
      | exact Or.inr (Or.inl ((lt_iff x y).mpr ⟨hx1, hy1, hx'.2, hy'.2⟩))
      | exact Or.inr (Or.inr ((lt_iff y x).mpr ⟨hy1, hx1, hy'.2, hx'.2⟩))
  · intro x h
    rw [isNow_iff] at h
    rw [isTime_iff, h.1]
    exact ⟨fun e => Tg.noConfusion e, h.2⟩
  · rintro x y ⟨hx, hy⟩
    rw [isNow_iff] at hx hy
    refine Prod.ext (hx.1.trans hy.1.symm) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact le_antisymm (hx.2 _) (hy.2 _)
  · rintro x ⟨-, h⟩
    exact not_isPad x h
  · intro i
    exact (fin_goal_elim i).elim
  · intro i
    exact (fin_goal_elim i).elim
  · intro R m h es hes
    rw [← Matrix.cons_head_tail es, edb_iff] at hes
    obtain ⟨h0, hobj, hmin, -⟩ := hes
    refine ⟨(isTime_iff _).mpr ⟨?_, hmin⟩, fun j => ⟨fun ht => ((isTime_iff _).mp ht).1 (hobj j),
      not_isPad _⟩⟩
    change (Matrix.vecHead es).1 ≠ Tg.obj
    rw [h0]
    exact fun e => Tg.noConfusion e

theorem ofFn_goal (tup : Fin (goalArity qp.1) → interp.Map A) : List.ofFn tup = [] :=
  List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, goalArity_qp])

theorem absYes_iff [Finite A] [Nonempty A]
    (hg : (tmData A).WellFormed ∧ (tmData A).Deterministic) :
    AbsYes qp (interp.Map A) ↔ (tmData A).AcceptsSpace := by
  have hc : GCertain qp.1 (absTDB qp (interp.Map A)) 0 [] ↔ (tmData A).AcceptsSpace := by
    have : Nonempty (interp.Map A) := ⟨objE (Classical.arbitrary A)⟩
    rw [Corr.certain_iff corr qp.1 0 [] [] List.Forall₂.nil]
    exact certain_iff hg.1 hg.2
  obtain ⟨m0, hm0⟩ := Finite.exists_min (id : A → A)
  constructor
  · rintro ⟨-, -, a, -, ha, tup, -, -, hcert⟩
    rw [ofFn_goal, rank_t0 ((isNow_iff a).mp ha).1] at hcert
    exact hc.mp hcert
  · intro hacc
    refine ⟨(isBad_iff).not.mpr (not_not.mpr hg), ⟨(.t0, fun _ => m0), (.t1, fun _ => m0),
      (isTime_iff _).mpr ⟨fun e => Tg.noConfusion e, hm0⟩,
      (isTime_iff _).mpr ⟨fun e => Tg.noConfusion e, hm0⟩,
      fun e => Tg.noConfusion (congrArg Prod.fst e)⟩, (.t0, fun _ => m0),
      (isTime_iff _).mpr ⟨fun e => Tg.noConfusion e, hm0⟩, (isNow_iff _).mpr ⟨rfl, hm0⟩,
      fun i => (fin_goal_elim i).elim,
      fun i => (fin_goal_elim i).elim,
      fun i => (fin_goal_elim i).elim, ?_⟩
    have hr : rank qp (t0E m0) = 0 := rank_t0 rfl
    rw [ofFn_goal]
    change GCertain qp.1 (absTDB qp (interp.Map A)) (rank qp (t0E m0) : ℤ) []
    rw [hr]
    exact hc.mpr hacc

end Map2

/-- **The reduction.** -/
noncomputable def reduction : DTMAcceptSpace ≤ᶠᵒ[≤] (wellFormed qp ⊓ problem qp) where
  Tag := Tg
  dim := 1
  toInterpretation := interp
  correct A _ _ _ _ := by
    rw [DecisionProblem.min_holds]
    change _ ↔ (interp.Map A) ⊨ wfSentence qp ∧ AbsYes qp (interp.Map A)
    rw [realize_wfSentence]
    by_cases hg : (tmData A).WellFormed ∧ (tmData A).Deterministic
    · rw [absYes_iff hg]
      exact ⟨fun h => ⟨wf_image, h.2.2⟩, fun h => ⟨hg.1, hg.2, h.2⟩⟩
    · refine ⟨fun h => absurd ⟨h.1, h.2.1⟩ hg, fun h => absurd ?_ h.2.1⟩
      exact isBad_iff.mpr hg

/-- **Answering the hard query is PSPACE-hard.** -/
theorem hard : PSPACE.Hard (wellFormed qp ⊓ problem qp) :=
  PSPACE.hard_of_orderedReduction reduction dtmAcceptSpace_PSPACE_hard

end Hard
