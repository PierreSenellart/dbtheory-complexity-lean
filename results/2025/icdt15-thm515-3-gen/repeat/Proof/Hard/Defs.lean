import Spec
import Proof.Basic

/-!
# The instance produced by the hardness reduction

Given the data of a `∀∃` quantified CNF (clauses, two blocks of variables, positive and
negative occurrences) over a finite set listed by `as`, we build an instance of
`⪯^edit-dist`-generalization-verification:

* the query `q_max`, with one reflexive binary atom per relation symbol;
* one positive example: the full gadget and an `R`-path of length `d + 1`;
* negative examples: the main check `N` with an `R`-path of length `d`, and one forcing
  example per class, each with an `R`-path of length `d`;
* the candidate: the `R`-path of length `d + 1`.
-/

namespace Hard

open Problem

/-! ### Names -/

/-- The number whose binary digits are `1` followed by `ds`. -/
def nm (ds : List Bool) : ℕ := ds.foldl (fun v b => Spec.bump b v) 1

/-- Unary code `0^j 1`. -/
def un (j : ℕ) : List Bool := List.replicate j false ++ [true]

theorem nm_append (ds : List Bool) (b : Bool) : nm (ds ++ [b]) = Spec.bump b (nm ds) := by
  simp [nm, List.foldl_append]

theorem one_le_nm (ds : List Bool) : 1 ≤ nm ds := by
  induction ds using List.reverseRecOn with
  | nil => simp [nm]
  | append_singleton ds b ih => rw [nm_append]; unfold Spec.bump; omega

theorem binDigits_nm (ds : List Bool) : Spec.binDigits (nm ds) = ds := by
  induction ds using List.reverseRecOn with
  | nil => simp [nm, Spec.binDigits_eq]
  | append_singleton ds b ih => rw [nm_append, Spec.binDigits_bump b (one_le_nm ds), ih]

theorem nm_inj {ds ds' : List Bool} (h : nm ds = nm ds') : ds = ds' := by
  rw [← binDigits_nm ds, ← binDigits_nm ds', h]

theorem nm_injective : Function.Injective nm := fun _ _ h => nm_inj h

theorem un_append_inj {i j : ℕ} {l l' : List Bool} (h : un i ++ l = un j ++ l') :
    i = j ∧ l = l' := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa [un] using h
    | succ j => simp [un, List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [un, List.replicate_succ] at h
    | succ j =>
      simp only [un, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih (j := j) (by simpa [un] using h)
      exact ⟨by omega, this.2⟩

theorem un_inj {i j : ℕ} (h : un i = un j) : i = j := by
  have := un_append_inj (l := []) (l' := []) (by simpa using h)
  exact this.1

theorem true_mem_un (j : ℕ) : true ∈ un j := by simp [un]

theorem true_mem_un_append (j : ℕ) (l : List Bool) : true ∈ un j ++ l := by
  simp [un]

theorem true_not_mem_replicate (i : ℕ) : true ∉ List.replicate i false := by
  simp [List.mem_replicate]

/-- Path nodes. -/
def pi (i : ℕ) : ℕ := nm (List.replicate i false)

theorem pi_inj {i j : ℕ} (h : pi i = pi j) : i = j := by
  have := nm_inj h
  have := congrArg List.length this
  simpa using this

theorem pi_ne_nm_un (i j : ℕ) (l : List Bool) : pi i ≠ nm (un j ++ l) := by
  intro h
  have := nm_inj h
  have h1 := true_mem_un_append j l
  rw [← this] at h1
  exact true_not_mem_replicate i h1

/-! ### The source data -/

/-- The data of a `∀∃` quantified CNF over a type `A` of elements, listed by `as`, with an
injective rank. -/
structure QData (A : Type) where
  as : List A
  rk : A → ℕ
  cl : A → Prop
  b0 : A → Prop
  b1 : A → Prop
  pos : A → A → Prop
  neg : A → A → Prop

variable {A : Type}

namespace QData

variable (D : QData A)

/-- Truth value of an element under the two block assignments. -/
def val (ν0 ν1 : A → Prop) (x : A) : Prop := (D.b0 x ∧ ν0 x) ∨ (D.b1 x ∧ ν1 x)

/-- The conjunctive matrix. -/
def cnf (ν0 ν1 : A → Prop) : Prop :=
  ∀ c, D.cl c → ∃ x, (D.pos c x ∧ D.val ν0 ν1 x) ∨ (D.neg c x ∧ ¬ D.val ν0 ν1 x)

/-- `∀ ν0 ∃ ν1, cnf`. -/
def Sat : Prop := ∀ ν0 : A → Prop, ∃ ν1 : A → Prop, D.cnf ν0 ν1

end QData

/-! ### Classes and symbols -/

/-- The classes of forced atoms: one per clause (`K`), one per pair clause–variable of block
`0` or `1` (`E false`, `E true`), and one per variable of block `0` (`X`). -/
inductive Cls (A : Type) where
  | K (c : A)
  | E (b : Bool) (c x : A)
  | X (x : A)
  deriving DecidableEq

/-- Occurrences: a positive occurrence of `x` made true by block `b`, or a negative one. -/
inductive Occ (A : Type) where
  | p (x : A) (b : Bool)
  | n (x : A)
  deriving DecidableEq

def sR : ℕ := nm (un 0)
def pK : ℕ := nm (un 0)
def nOne : ℕ := nm (un 0)
def nZero : ℕ := nm (un 1)
def nA : ℕ := nm (un 2)
def mM : ℕ := nm (un 0)

open Classical in
/-- The values allowed for the variable `x` of block `b` when the clause picks `o`. -/
noncomputable def allowed (o : Occ A) (b : Bool) (x : A) : List ℕ :=
  (if o = Occ.n x then [] else [nOne]) ++ (if o = Occ.p x b then [] else [nZero])

/-- An `R`-path with `m` edges. -/
def pathF (m : ℕ) : List Atom := (List.range m).map fun i => (sR, [pi i, pi (i + 1)])

namespace QData

open Classical

noncomputable section

variable (D : QData A)

def cls : List (Cls A) :=
  (D.as.flatMap fun c => if D.cl c then [Cls.K c] else []) ++
  (D.as.flatMap fun c => D.as.flatMap fun x =>
    if D.cl c ∧ D.b0 x then [Cls.E false c x] else []) ++
  (D.as.flatMap fun c => D.as.flatMap fun x =>
    if D.cl c ∧ D.b1 x then [Cls.E true c x] else []) ++
  (D.as.flatMap fun x => if D.b0 x then [Cls.X x] else [])

/-- The budget. -/
noncomputable def d : ℕ := D.cls.length

/-- Relation symbols. -/
def sT (x : A) : ℕ := nm (un 1 ++ un (D.rk x))
def sF (x : A) : ℕ := nm (un 2 ++ un (D.rk x))
def sK (c : A) : ℕ := nm (un 3 ++ un (D.rk c))
def sE (b : Bool) (c x : A) : ℕ := nm (un (if b then 5 else 4) ++ un (D.rk c) ++ un (D.rk x))

def symsOf : Cls A → List ℕ
  | .K c => [D.sK c]
  | .E b c x => [D.sE b c x]
  | .X x => [D.sT x, D.sF x]

/-- Names in the positive example. -/
def pZ (x : A) : ℕ := nm (un 1 ++ un (D.rk x))
def pW (y : A) : ℕ := nm (un 2 ++ un (D.rk y))
def pU (c : A) : ℕ := nm (un 3 ++ un (D.rk c))

/-- Names in the main negative example. -/
def occNm (c : A) : Occ A → ℕ
  | .p x b => nm (un (if b then 4 else 3) ++ un (D.rk c) ++ un (D.rk x))
  | .n x => nm (un 5 ++ un (D.rk c) ++ un (D.rk x))

/-- The occurrences of a clause. -/
def occs (c : A) : List (Occ A) :=
  D.as.flatMap fun x =>
    (if D.pos c x ∧ D.b0 x then [Occ.p x false] else []) ++
    (if D.pos c x ∧ D.b1 x then [Occ.p x true] else []) ++
    (if D.neg c x then [Occ.n x] else [])

/-- Facts of the full gadget, per class. -/
def pf : Cls A → List Atom
  | .K c => [(D.sK c, [D.pU c, pK])]
  | .E false c x => [(D.sE false c x, [D.pU c, D.pZ x])]
  | .E true c y => [(D.sE true c y, [D.pU c, D.pW y])]
  | .X x => [(D.sT x, [D.pZ x, pK]), (D.sF x, [D.pZ x, pK])]

/-- Facts of the main negative example, per class. -/
def nf : Cls A → List Atom
  | .X x => [(D.sT x, [nOne, nA]), (D.sF x, [nZero, nA])]
  | .K c => (D.occs c).map fun o => (D.sK c, [D.occNm c o, nA])
  | .E b c x => (D.occs c).flatMap fun o =>
      (allowed o b x).map fun v => (D.sE b c x, [D.occNm c o, v])

/-- Facts of the forcing example of class `κ`. -/
def mf (κ : Cls A) : List Atom :=
  D.cls.flatMap fun κ' => if κ' = κ then [] else (D.symsOf κ').map fun s => (s, [mM, mM])

/-- The query `q_max`. -/
def qmax : CQ := ⟨[], (sR :: D.cls.flatMap D.symsOf).map fun s => (s, [1, 1])⟩

def posEx : DataExample := ⟨D.cls.flatMap D.pf ++ pathF (D.d + 1), []⟩
def mainNeg : DataExample := ⟨D.cls.flatMap D.nf ++ pathF D.d, []⟩
def forceNeg (κ : Cls A) : DataExample := ⟨D.mf κ ++ pathF D.d, []⟩
def cand : CQ := ⟨[], pathF (D.d + 1)⟩

/-- The instance. -/
noncomputable def inst : Instance where
  query := D.qmax
  pos := [D.posEx]
  neg := D.mainNeg :: D.cls.map D.forceNeg
  candidate := D.cand

end

end QData

end Hard
