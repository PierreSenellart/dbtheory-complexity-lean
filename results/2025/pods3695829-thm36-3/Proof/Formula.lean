import Proof.Cert
import DescriptiveComplexity.SecondOrder

/-!
# The existential second-order sentence

One existential block guesses the certificate relations of `Proof.Cert`; a first-order kernel
states the conditions `Cert`.
-/

namespace WM

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

variable (q : Param)

/-- Indices of the relation variables: `Nd i`, `Rt i`, `Lt i j`, `Mt p`. -/
abbrev BI := Fin q.program.length ⊕ Fin q.program.length ⊕
  (Fin q.program.length × Fin q.program.length) ⊕ Pos q

/-- Arities of the relation variables. -/
def bArity : BI q → ℕ
  | .inl _ => NV q
  | .inr (.inl _) => NV q
  | .inr (.inr (.inl _)) => NV q + NV q
  | .inr (.inr (.inr _)) => NV q + 1

/-- The block. -/
def blk : SOBlock where
  ι := BI q
  arity := bArity q

/-- The kernel language. -/
abbrev L' := (L q).sum (blk q).lang

variable {q} {A : Type} [(L q).Structure A]

/-- Concatenation of tuples. -/
def join {X : Type} {n m : ℕ} (a : Fin n → X) (b : Fin m → X) : Fin (n + m) → X :=
  fun j => if h : j.val < n then a ⟨j, h⟩ else b ⟨j - n, by omega⟩

theorem comp_join {X Y : Type} (f : X → Y) {n m : ℕ} (a : Fin n → X) (b : Fin m → X) :
    (fun j => f (join a b j)) = join (f ∘ a) (f ∘ b) := by
  funext j; unfold join; split_ifs <;> rfl

theorem join_castAdd {X : Type} {n m : ℕ} (a : Fin n → X) (b : Fin m → X) :
    (fun k : Fin n => join a b (Fin.castAdd m k)) = a := by
  funext k; simp [join]

theorem join_natAdd {X : Type} {n m : ℕ} (a : Fin n → X) (b : Fin m → X) :
    (fun k : Fin m => join a b (Fin.natAdd n k)) = b := by
  funext k; simp [join]

theorem join_split {X : Type} {n m : ℕ} (w : Fin (n + m) → X) :
    join (fun k => w (Fin.castAdd m k)) (fun k => w (Fin.natAdd n k)) = w := by
  funext j
  unfold join
  split_ifs with h
  · rfl
  · exact congrArg w (Fin.ext (by simp; omega))

/-! ### Reading the relations off an assignment -/

/-- `Nd` of an assignment. -/
def NdOf (ρ : (blk q).Assignment A) (n : Node q A) : Prop := ρ (.inl n.1) n.2
/-- `Rt` of an assignment. -/
def RtOf (ρ : (blk q).Assignment A) (n : Node q A) : Prop := ρ (.inr (.inl n.1)) n.2
/-- `Lt` of an assignment. -/
def LtOf (ρ : (blk q).Assignment A) (n m : Node q A) : Prop :=
  ρ (.inr (.inr (.inl (n.1, m.1)))) (join n.2 m.2)
/-- `Mt` of an assignment. -/
def MtOf (ρ : (blk q).Assignment A) (p : Pos q) (a : Fin (NV q) → A) (u : A) : Prop :=
  ρ (.inr (.inr (.inr p))) (join a fun _ => u)

/-- The assignment of given relations. -/
def asg (Nd Rt : Node q A → Prop) (Lt : Node q A → Node q A → Prop)
    (Mt : Pos q → (Fin (NV q) → A) → A → Prop) : (blk q).Assignment A
  | .inl i => fun a => Nd (i, a)
  | .inr (.inl i) => fun a => Rt (i, a)
  | .inr (.inr (.inl (i, j))) => fun w =>
      Lt (i, fun k => w (Fin.castAdd _ k)) (j, fun k => w (Fin.natAdd _ k))
  | .inr (.inr (.inr p)) => fun w => Mt p (fun k => w (Fin.castAdd _ k)) (w (Fin.natAdd _ 0))

theorem ndOf_asg (Nd Rt Lt Mt) : NdOf (q := q) (A := A) (asg Nd Rt Lt Mt) = Nd := rfl
theorem rtOf_asg (Nd Rt Lt Mt) : RtOf (q := q) (A := A) (asg Nd Rt Lt Mt) = Rt := rfl
theorem ltOf_asg (Nd Rt Lt Mt) : LtOf (q := q) (A := A) (asg Nd Rt Lt Mt) = Lt := by
  funext n m
  simp only [LtOf, asg, join_castAdd, join_natAdd]
theorem mtOf_asg (Nd Rt Lt Mt) : MtOf (q := q) (A := A) (asg Nd Rt Lt Mt) = Mt := by
  funext p a u
  simp only [MtOf, asg, join_castAdd]
  simp [join]

/-! ### Realization -/

/-- The structure expanded by an assignment. -/
@[reducible] def instL (ρ : (blk q).Assignment A) : (L' q).Structure A :=
  @Language.sumStructure (L q) (blk q).lang A _ ((blk q).structure ρ)

/-- Realization in the expanded structure. -/
def RZ {α : Type} (ρ : (blk q).Assignment A) (φ : (L' q).Formula α) (v : α → A) : Prop :=
  @Formula.Realize (L' q) A (instL ρ) α φ v

section Comb

variable {α : Type} (ρ : (blk q).Assignment A) (v : α → A)

@[simp] theorem rz_top : RZ ρ (⊤ : (L' q).Formula α) v ↔ True := by
  letI := instL ρ; exact Formula.realize_top
@[simp] theorem rz_bot : RZ ρ (⊥ : (L' q).Formula α) v ↔ False := by
  letI := instL ρ; exact Formula.realize_bot
@[simp] theorem rz_inf (φ ψ : (L' q).Formula α) : RZ ρ (φ ⊓ ψ) v ↔ RZ ρ φ v ∧ RZ ρ ψ v := by
  letI := instL ρ; exact Formula.realize_inf
@[simp] theorem rz_sup (φ ψ : (L' q).Formula α) : RZ ρ (φ ⊔ ψ) v ↔ RZ ρ φ v ∨ RZ ρ ψ v := by
  letI := instL ρ; exact Formula.realize_sup
@[simp] theorem rz_imp (φ ψ : (L' q).Formula α) : RZ ρ (φ.imp ψ) v ↔ (RZ ρ φ v → RZ ρ ψ v) := by
  letI := instL ρ; exact Formula.realize_imp
@[simp] theorem rz_not (φ : (L' q).Formula α) : RZ ρ φ.not v ↔ ¬ RZ ρ φ v := by
  letI := instL ρ; exact Formula.realize_not
@[simp] theorem rz_iInf {β : Type} [Finite β] (f : β → (L' q).Formula α) :
    RZ ρ (Formula.iInf f) v ↔ ∀ b, RZ ρ (f b) v := by
  letI := instL ρ; exact Formula.realize_iInf
@[simp] theorem rz_iSup {β : Type} [Finite β] (f : β → (L' q).Formula α) :
    RZ ρ (Formula.iSup f) v ↔ ∃ b, RZ ρ (f b) v := by
  letI := instL ρ; exact Formula.realize_iSup
@[simp] theorem rz_iAlls {β : Type} [Finite β] (φ : (L' q).Formula (α ⊕ β)) :
    RZ ρ (φ.iAlls β) v ↔ ∀ w : β → A, RZ ρ φ (Sum.elim v w) := by
  letI := instL ρ; exact Formula.realize_iAlls
@[simp] theorem rz_iExs {β : Type} [Finite β] (φ : (L' q).Formula (α ⊕ β)) :
    RZ ρ (φ.iExs β) v ↔ ∃ w : β → A, RZ ρ φ (Sum.elim v w) := by
  letI := instL ρ; exact Formula.realize_iExs
@[simp] theorem rz_ite (c : Prop) [Decidable c] (φ ψ : (L' q).Formula α) :
    RZ ρ (if c then φ else ψ) v ↔ (if c then RZ ρ φ v else RZ ρ ψ v) := by
  split_ifs <;> rfl
@[simp] theorem rz_equal (t t' : (L' q).Term α) :
    RZ ρ (t.equal t') v ↔ @Term.realize (L' q) A (instL ρ) α v t =
      @Term.realize (L' q) A (instL ρ) α v t' := by
  letI := instL ρ; exact Formula.realize_equal

end Comb

/-! ### Atomic formulas -/

section Atoms

variable {α : Type}

/-- The term of the variable `v` of a rule, the slots being the variables `ta`. -/
def tv (ta : Fin (NV q) → α) (v : ℕ) : (L' q).Term α := Term.var (ta (clampV q v))

@[simp] theorem realize_tv (ρ : (blk q).Assignment A) (v : α → A) (ta : Fin (NV q) → α)
    (x : ℕ) : @Term.realize (L' q) A (instL ρ) α v (tv ta x) = ext q (v ∘ ta) x := rfl

/-- `Nd i (a)`. -/
def ndF (i : Fin q.program.length) (ta : Fin (NV q) → α) : (L' q).Formula α :=
  Relations.formula (L := L' q) (Sum.inr (⟨.inl i, show bArity q (.inl i) = NV q from rfl⟩ : {x : BI q // bArity q x = NV q}))
    fun k => Term.var (ta k)

/-- `Rt i (a)`. -/
def rtF (i : Fin q.program.length) (ta : Fin (NV q) → α) : (L' q).Formula α :=
  Relations.formula (L := L' q)
    (Sum.inr (⟨.inr (.inl i), show bArity q (.inr (.inl i)) = NV q from rfl⟩ :
      {x : BI q // bArity q x = NV q}))
    fun k => Term.var (ta k)

/-- `Lt i j (a, b)`. -/
def ltF (i j : Fin q.program.length) (ta tb : Fin (NV q) → α) : (L' q).Formula α :=
  Relations.formula (L := L' q)
    (Sum.inr (⟨.inr (.inr (.inl (i, j))), show bArity q (.inr (.inr (.inl (i, j)))) = NV q + NV q from rfl⟩ :
      {x : BI q // bArity q x = NV q + NV q}))
    fun k => Term.var (join ta tb k)

/-- `Mt p (a, u)`. -/
def mtF (p : Pos q) (ta : Fin (NV q) → α) (tu : α) : (L' q).Formula α :=
  Relations.formula (L := L' q)
    (Sum.inr (⟨.inr (.inr (.inr p)), show bArity q (.inr (.inr (.inr p))) = NV q + 1 from rfl⟩ :
      {x : BI q // bArity q x = NV q + 1}))
    fun k => Term.var (join ta (fun _ => tu) k)

variable (ρ : (blk q).Assignment A) (v : α → A)

@[simp] theorem rz_ndF (i : Fin q.program.length) (ta : Fin (NV q) → α) :
    RZ ρ (ndF i ta) v ↔ NdOf ρ (i, v ∘ ta) := by
  exact Iff.rfl

@[simp] theorem rz_rtF (i : Fin q.program.length) (ta : Fin (NV q) → α) :
    RZ ρ (rtF i ta) v ↔ RtOf ρ (i, v ∘ ta) := by
  exact Iff.rfl

@[simp] theorem rz_ltF (i j : Fin q.program.length) (ta tb : Fin (NV q) → α) :
    RZ ρ (ltF i j ta tb) v ↔ LtOf ρ (i, v ∘ ta) (j, v ∘ tb) := by
  show ρ (.inr (.inr (.inl (i, j)))) (fun k : Fin (NV q + NV q) => v (join ta tb k)) ↔ _
  rw [comp_join]
  rfl

@[simp] theorem rz_mtF (p : Pos q) (ta : Fin (NV q) → α) (tu : α) :
    RZ ρ (mtF p ta tu) v ↔ MtOf ρ p (v ∘ ta) (v tu) := by
  show ρ (.inr (.inr (.inr p))) (fun k : Fin (NV q + 1) => v (join ta (fun _ => tu) k)) ↔ _
  rw [comp_join]
  rfl

end Atoms


/-! ### Facts -/

section Facts

variable {α : Type}

theorem exists_ofFn_iff {n p p0 : ℕ} {l : List A} (Q : (Fin n → A) → Prop) :
    (∃ x, Q x ∧ (⟨p, l⟩ : GFact A) = ⟨p0, List.ofFn x⟩) ↔
      ∃ h : p = p0 ∧ l.length = n, Q (fun j => l.get (Fin.cast h.2.symm j)) := by
  constructor
  · rintro ⟨x, hQ, he⟩
    simp only [GFact.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨⟨rfl, List.length_ofFn⟩, ?_⟩
    convert hQ using 1
    funext j
    simp
  · rintro ⟨⟨rfl, hl⟩, hQ⟩
    refine ⟨_, hQ, ?_⟩
    simp only [GFact.mk.injEq, true_and]
    apply List.ext_get (by simp [hl])
    intro k h1 h2
    simp

theorem dbOf_mk_iff {p : ℕ} {l : List A} : DBOf q A ⟨p, l⟩ ↔
    ∃ h : p ∈ edbF q ∧ l.length = q.ar p,
      RelMap (factR q p h.1) (fun j => l.get (Fin.cast h.2.symm j)) := by
  constructor
  · rintro ⟨p', hp', x, hx, he⟩
    have : p = p' := congrArg GFact.pred he
    subst this
    obtain ⟨h, hQ⟩ := (exists_ofFn_iff (fun x => RelMap (factR q p hp') x)).mp ⟨x, hx, he⟩
    exact ⟨⟨hp', h.2⟩, hQ⟩
  · rintro ⟨h, hR⟩
    obtain ⟨x, hx, he⟩ := (exists_ofFn_iff (p := p) (p0 := p) (l := l)
      (fun x => RelMap (factR q p h.1) x)).mpr ⟨⟨rfl, h.2⟩, hR⟩
    exact ⟨p, h.1, x, hx, he⟩

theorem multOf_mk_iff {p : ℕ} {l : List A} {u : A} : MultOf q A ⟨p, l⟩ u ↔
    ∃ h : p ∈ edbF q ∧ l.length = q.ar p,
      RelMap (multR q p h.1) (Fin.cons u fun j => l.get (Fin.cast h.2.symm j)) := by
  constructor
  · rintro ⟨p', hp', x, hx, he⟩
    have : p = p' := congrArg GFact.pred he
    subst this
    obtain ⟨h, hQ⟩ := (exists_ofFn_iff (fun x => RelMap (multR q p hp') (Fin.cons u x))).mp
      ⟨x, hx, he⟩
    exact ⟨⟨hp', h.2⟩, hQ⟩
  · rintro ⟨h, hR⟩
    obtain ⟨x, hx, he⟩ := (exists_ofFn_iff (p := p) (p0 := p) (l := l)
      (fun x => RelMap (multR q p h.1) (Fin.cons u x))).mpr ⟨⟨rfl, h.2⟩, hR⟩
    exact ⟨p, h.1, x, hx, he⟩

/-- The terms of the arguments of an atom. -/
def atomTs (t : Atom) (ta : Fin (NV q) → α) : List ((L' q).Term α) := t.args.map (tv ta)

theorem map_atomTs (ρ : (blk q).Assignment A) (v : α → A) (t : Atom) (ta : Fin (NV q) → α) :
    (atomTs t ta).map (@Term.realize (L' q) A (instL ρ) α v) = t.args.map (ext q (v ∘ ta)) := by
  simp only [atomTs, List.map_map]
  rfl

/-- Equality of two facts given by predicates and argument terms. -/
noncomputable def eqLF (p : ℕ) (ts : List ((L' q).Term α)) (p' : ℕ) (ts' : List ((L' q).Term α)) :
    (L' q).Formula α :=
  if h : p = p' ∧ ts.length = ts'.length then
    Formula.iInf fun k : Fin ts.length => (ts.get k).equal (ts'.get (Fin.cast h.2 k))
  else ⊥

theorem rz_eqLF (ρ : (blk q).Assignment A) (v : α → A) (p : ℕ) (ts : List ((L' q).Term α))
    (p' : ℕ) (ts' : List ((L' q).Term α)) :
    RZ ρ (eqLF p ts p' ts') v ↔
      (⟨p, ts.map (@Term.realize (L' q) A (instL ρ) α v)⟩ : GFact A) =
        ⟨p', ts'.map (@Term.realize (L' q) A (instL ρ) α v)⟩ := by
  unfold eqLF
  split_ifs with h
  · rw [rz_iInf]
    simp only [rz_equal, GFact.mk.injEq, h.1, true_and]
    constructor
    · intro hk
      apply List.ext_get (by simp [h.2])
      intro k h1 h2
      simpa using hk ⟨k, by simpa using h1⟩
    · intro he k
      have h3 := List.getElem_of_eq he (i := k) (by simp)
      simpa using h3
  · simp only [rz_bot, false_iff]
    intro he
    simp only [GFact.mk.injEq] at he
    exact h ⟨he.1, by simpa using congrArg List.length he.2⟩

/-- Equality of two instantiated atoms. -/
noncomputable def eqAA (t : Atom) (ta : Fin (NV q) → α) (t' : Atom) (tb : Fin (NV q) → α) :
    (L' q).Formula α :=
  eqLF t.pred (atomTs t ta) t'.pred (atomTs t' tb)

@[simp] theorem rz_eqAA (ρ : (blk q).Assignment A) (v : α → A) (t : Atom) (ta : Fin (NV q) → α)
    (t' : Atom) (tb : Fin (NV q) → α) :
    RZ ρ (eqAA t ta t' tb) v ↔ ginst (ext q (v ∘ ta)) t = ginst (ext q (v ∘ tb)) t' := by
  rw [eqAA, rz_eqLF, map_atomTs, map_atomTs]; rfl

/-- Equality of an instantiated atom and a fact `p(x̄)`. -/
noncomputable def eqAX {n : ℕ} (t : Atom) (ta : Fin (NV q) → α) (p : ℕ) (tx : Fin n → α) :
    (L' q).Formula α :=
  eqLF t.pred (atomTs t ta) p (List.ofFn fun j => Term.var (tx j))

@[simp] theorem rz_eqAX (ρ : (blk q).Assignment A) (v : α → A) {n : ℕ} (t : Atom)
    (ta : Fin (NV q) → α) (p : ℕ) (tx : Fin n → α) :
    RZ ρ (eqAX t ta p tx) v ↔ ginst (ext q (v ∘ ta)) t = ⟨p, List.ofFn (v ∘ tx)⟩ := by
  rw [eqAX, rz_eqLF, map_atomTs, List.map_ofFn]; rfl

theorem rz_relL (ρ : (blk q).Assignment A) (v : α → A) {n : ℕ} (r : (L q).Relations n)
    (ts : Fin n → (L' q).Term α) :
    RZ ρ (Relations.formula (L := L' q) (Sum.inl r) ts) v ↔
      RelMap r fun j => @Term.realize (L' q) A (instL ρ) α v (ts j) := by
  unfold RZ
  let _ := instL ρ
  exact Formula.realize_rel (L := L' q) (M := A) (R := (Sum.inl r : (L' q).Relations n))
    (ts := ts) (v := v)

/-- `fact_p` of an instantiated atom. -/
def dbF (t : Atom) (ta : Fin (NV q) → α) : (L' q).Formula α :=
  if h : t.pred ∈ edbF q ∧ t.args.length = q.ar t.pred then
    Relations.formula (L := L' q) (Sum.inl (factR q t.pred h.1))
      fun j => tv ta (t.args.get (Fin.cast h.2.symm j))
  else ⊥

@[simp] theorem rz_dbF (ρ : (blk q).Assignment A) (v : α → A) (t : Atom) (ta : Fin (NV q) → α) :
    RZ ρ (dbF t ta) v ↔ DBOf q A (ginst (ext q (v ∘ ta)) t) := by
  rw [ginst, dbOf_mk_iff, dbF]
  split_ifs with h
  · rw [rz_relL]
    simp only [realize_tv, List.length_map, h.2, h.1, true_and]
    constructor
    · intro hR; convert hR using 2; simp
    · intro hR; convert hR using 2; simp
  · simp only [rz_bot, false_iff]
    rintro ⟨h', -⟩
    exact h ⟨h'.1, by simpa using h'.2⟩

/-- `mult_p` of a counter and an instantiated atom. -/
def multF (t : Atom) (ta : Fin (NV q) → α) (tu : α) : (L' q).Formula α :=
  if h : t.pred ∈ edbF q ∧ t.args.length = q.ar t.pred then
    Relations.formula (L := L' q) (Sum.inl (multR q t.pred h.1))
      (Fin.cons (Term.var tu) fun j => tv ta (t.args.get (Fin.cast h.2.symm j)))
  else ⊥

theorem realize_cons (ρ : (blk q).Assignment A) (v : α → A) {n : ℕ} (t0 : (L' q).Term α)
    (ts : Fin n → (L' q).Term α) :
    (fun j => @Term.realize (L' q) A (instL ρ) α v
      ((Fin.cons t0 ts : Fin (n + 1) → (L' q).Term α) j)) =
      (Fin.cons (@Term.realize (L' q) A (instL ρ) α v t0)
        fun j => @Term.realize (L' q) A (instL ρ) α v (ts j) : Fin (n + 1) → A) := by
  funext j
  refine Fin.cases ?_ ?_ j <;> intros <;> rfl

@[simp] theorem rz_multF (ρ : (blk q).Assignment A) (v : α → A) (t : Atom)
    (ta : Fin (NV q) → α) (tu : α) :
    RZ ρ (multF t ta tu) v ↔ MultOf q A (ginst (ext q (v ∘ ta)) t) (v tu) := by
  rw [ginst, multOf_mk_iff, multF]
  split_ifs with h
  · rw [rz_relL, realize_cons]
    have h2 : (t.args.map (ext q (v ∘ ta))).length = q.ar t.pred := by simpa using h.2
    have key : (Fin.cons (v tu) fun j => (t.args.map (ext q (v ∘ ta))).get
        (Fin.cast h2.symm j) : Fin (q.ar t.pred + 1) → A) =
        Fin.cons (v tu) fun j => ext q (v ∘ ta) (t.args.get (Fin.cast h.2.symm j)) := by
      congr 1; funext j; simp
    constructor
    · intro hR; exact ⟨⟨h.1, h2⟩, (by rw [key]; exact hR)⟩
    · rintro ⟨_, hR⟩; rw [key] at hR; exact hR
  · simp only [rz_bot, false_iff]
    rintro ⟨h', -⟩
    exact h ⟨h'.1, by simpa using h'.2⟩

/-- `mult_p (u, x̄)`. -/
def multRelF (pp : ℕ) (hp : pp ∈ edbF q) (tu : α) (tx : Fin (q.ar pp) → α) : (L' q).Formula α :=
  Relations.formula (L := L' q) (Sum.inl (multR q pp hp))
    (Fin.cons (Term.var tu) fun j => Term.var (tx j))

@[simp] theorem rz_multRelF (ρ : (blk q).Assignment A) (v : α → A) (pp : ℕ) (hp : pp ∈ edbF q)
    (tu : α) (tx : Fin (q.ar pp) → α) :
    RZ ρ (multRelF pp hp tu tx) v ↔ RelMap (multR q pp hp) (Fin.cons (v tu) (v ∘ tx)) := by
  rw [multRelF, rz_relL, realize_cons]; rfl

/-- The answer tuple is the tuple of an instantiated atom with the answer predicate. -/
def tupF (t : Atom) (ta : Fin (NV q) → α) : (L' q).Formula α :=
  if h : t.pred = q.answer ∧ t.args.length = q.ar q.answer then
    Relations.formula (L := L' q) (Sum.inl (tupleR q))
      fun j => tv ta (t.args.get (Fin.cast h.2.symm j))
  else ⊥

@[simp] theorem rz_tupF (ρ : (blk q).Assignment A) (v : α → A) (t : Atom) (ta : Fin (NV q) → α) :
    RZ ρ (tupF t ta) v ↔ ∃ x : Fin (q.ar q.answer) → A, RelMap (tupleR q) x ∧
      ginst (ext q (v ∘ ta)) t = ⟨q.answer, List.ofFn x⟩ := by
  rw [ginst, exists_ofFn_iff, tupF]
  split_ifs with h
  · rw [rz_relL]
    simp only [realize_tv, List.length_map, h.2, h.1, true_and]
    constructor
    · intro hR; convert hR using 2; simp
    · intro hR; convert hR using 2; simp
  · simp only [rz_bot, false_iff]
    rintro ⟨h', -⟩
    exact h ⟨h'.1, by simpa using h'.2⟩

end Facts

end WM
