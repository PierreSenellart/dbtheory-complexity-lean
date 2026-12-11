import Proof.Tree

/-!
# The abstract machine of the membership proof

A depth-first, non-deterministic construction of a non-recursive proof tree, with a counter
per fact: a stack of frames (a rule, an assignment of its variables, the index of the next
child to build).
-/

open Problem Spec

set_option linter.unusedSectionVars false

namespace Mem

/-- The distinct variables of a rule. -/
def vs (σ : Rule) : List ℕ := (σ.atoms.flatMap RAtom.vars).dedup

def nV (σ : Rule) : ℕ := (vs σ).length

abbrev Prog (q : Param) : Type := {σ : Rule // σ ∈ q.program}

theorem mem_vs {σ : Rule} {a : RAtom} (ha : a ∈ σ.atoms) {v : ℕ} (hv : v ∈ a.vars) : v ∈ vs σ := by
  unfold vs
  rw [List.mem_dedup, List.mem_flatMap]
  exact ⟨a, ha, hv⟩

def vidx (σ : Rule) (v : ℕ) (h : v ∈ vs σ) : Fin (nV σ) :=
  ⟨(vs σ).idxOf v, List.idxOf_lt_length_of_mem h⟩

/-- The assignment `h` read off a tuple of values of the variables of `σ`. -/
def hOf {α : Type} [Inhabited α] (σ : Rule) (y : Fin (nV σ) → α) : ℕ → α :=
  fun v => if h : v ∈ vs σ then y (vidx σ v h) else default

/-- The tuple of values of the variables of `σ` under `h`. -/
def yOf {α : Type} (σ : Rule) (h : ℕ → α) : Fin (nV σ) → α := fun i => h ((vs σ).get i)

theorem vs_get_vidx (σ : Rule) (v : ℕ) (h : v ∈ vs σ) : (vs σ).get (vidx σ v h) = v := by
  simp only [vidx, List.get_eq_getElem]
  exact List.getElem_idxOf _

theorem hOf_yOf {α : Type} [Inhabited α] (σ : Rule) (h : ℕ → α) {v : ℕ} (hv : v ∈ vs σ) :
    hOf σ (yOf σ h) v = h v := by
  simp [hOf, yOf, hv, vs_get_vidx]

theorem ginst_hOf_yOf {α : Type} [Inhabited α] (σ : Rule) (h : ℕ → α) {a : RAtom}
    (ha : a ∈ σ.atoms) : ginst (hOf σ (yOf σ h)) a = ginst h a := by
  unfold ginst
  congr 1
  exact List.map_congr_left fun v hv => hOf_yOf σ h (mem_vs ha hv)

/-- A uniform length for the tuples of values of the variables of the rules. -/
def NN (q : Param) : ℕ := q.program.sup nV

theorem nV_le (q : Param) (σ : Prog q) : nV σ.1 ≤ NN q := Finset.le_sup σ.2

/-- The assignment read off a uniform tuple. -/
def hOfN {q : Param} {α : Type} [Inhabited α] (σ : Prog q) (y : Fin (NN q) → α) : ℕ → α :=
  fun v => if h : v ∈ vs σ.1 then y ⟨vidx σ.1 v h, lt_of_lt_of_le (vidx σ.1 v h).2 (nV_le q σ)⟩
    else default

/-- The uniform tuple of the values of the variables of `σ` under `h`. -/
def yOfN {q : Param} {α : Type} [Inhabited α] (σ : Prog q) (h : ℕ → α) : Fin (NN q) → α :=
  fun i => if hi : i.val < nV σ.1 then h ((vs σ.1).get ⟨i, hi⟩) else default

theorem hOfN_yOfN {q : Param} {α : Type} [Inhabited α] (σ : Prog q) (h : ℕ → α) {v : ℕ}
    (hv : v ∈ vs σ.1) : hOfN σ (yOfN σ h) v = h v := by
  simp only [hOfN, yOfN, hv, dite_true]
  rw [dif_pos (vidx σ.1 v hv).2]
  exact congrArg h (vs_get_vidx σ.1 v hv)

theorem ginst_hOfN_yOfN {q : Param} {α : Type} [Inhabited α] (σ : Prog q) (h : ℕ → α)
    {a : RAtom} (ha : a ∈ σ.1.atoms) : ginst (hOfN σ (yOfN σ h)) a = ginst h a := by
  unfold ginst
  congr 1
  exact List.map_congr_left fun v hv => hOfN_yOfN σ h (mem_vs ha hv)

variable {q : Param} {α : Type} [Inhabited α]

structure Frame (q : Param) (α : Type) where
  σ : Prog q
  y : Fin (NN q) → α
  j : ℕ

def Frame.h (F : Frame q α) : ℕ → α := hOfN F.σ F.y

def Frame.fact (F : Frame q α) : GFact α := ginst F.h F.σ.1.head

def Frame.items (F : Frame q α) : List (GFact α) := (F.σ.1.body.drop F.j).map (ginst F.h)

def Frame.next (F : Frame q α) : Frame q α := { F with j := F.j + 1 }

@[simp] theorem Frame.next_fact (F : Frame q α) : F.next.fact = F.fact := rfl
@[simp] theorem Frame.next_h (F : Frame q α) : F.next.h = F.h := rfl

/-- The pending items, each with the list of the facts of its ancestors. -/
def pendAux (anc : List (GFact α)) : List (Frame q α) → List (GFact α × List (GFact α))
  | [] => []
  | F :: rest => F.items.map (fun β => (β, anc ++ [F.fact])) ++ pendAux (anc ++ [F.fact]) rest

theorem pendAux_append (anc : List (GFact α)) (pre rest : List (Frame q α)) :
    pendAux anc (pre ++ rest) = pendAux anc pre ++ pendAux (anc ++ pre.map Frame.fact) rest := by
  induction pre generalizing anc with
  | nil => simp [pendAux]
  | cons F pre ih => simp [pendAux, ih, List.append_assoc]

abbrev State (q : Param) (α : Type) := List (Frame q α) × (GFact α → ℕ)

open Classical in
variable (q) in
/-- One step of the machine. -/
def AStep (X : Inst α) (s s' : State q α) : Prop :=
  ∃ pre F, s.1 = pre ++ [F] ∧
    ((F.j = F.σ.1.body.length ∧ s'.1 = pre ∧ s'.2 = s.2) ∨
     (∃ a, F.σ.1.body[F.j]? = some a ∧
       ((IsIdb q a.pred ∧ X.InBase q (ginst F.h a) ∧ ginst F.h a ∉ s.1.map Frame.fact ∧
          ∃ F' : Frame q α, F'.j = 0 ∧ F'.fact = ginst F.h a ∧ s'.1 = pre ++ [F.next, F'] ∧
            s'.2 = s.2) ∨
        (¬ IsIdb q a.pred ∧ X.InBase q (ginst F.h a) ∧ X.db (ginst F.h a) ∧
          X.inBag (ginst F.h a) ∧ 0 < s.2 (ginst F.h a) ∧ s'.1 = pre ++ [F.next] ∧
          s'.2 = Function.update s.2 (ginst F.h a) (s.2 (ginst F.h a) - 1)))))

open Classical in
variable (q) in
def Init (X : Inst α) (s : State q α) : Prop :=
  ∃ F t, s.1 = [F] ∧ F.j = 0 ∧ X.ans t ∧ F.fact = ⟨q.answer, t⟩ ∧ X.InBase q F.fact ∧
    s.2 = fun γ => if X.inBag γ then X.mult γ else 0

def Accept (s : State q α) : Prop := s.1 = [] ∧ ∀ γ, s.2 γ = 0

variable (q) in
def OKp (X : Inst α) (p : GFact α × List (GFact α)) (T : GTree α) : Prop :=
  X.IsPT q T ∧ T.label = p.1 ∧ GNonRec T ∧ (∀ b ∈ p.2, ¬ GOccurs b T) ∧
    ∀ l ∈ T.leaves, X.inBag l

open Classical in
variable (q) in
def Good (X : Inst α) (s : State q α) : Prop :=
  (∀ F ∈ s.1, F.j ≤ F.σ.1.body.length) ∧
  ∃ ts : List (GTree α), List.Forall₂ (OKp q X) (pendAux [] s.1) ts ∧
    ∀ γ, (ts.map fun T => T.leaves.count γ).sum = s.2 γ

end Mem
