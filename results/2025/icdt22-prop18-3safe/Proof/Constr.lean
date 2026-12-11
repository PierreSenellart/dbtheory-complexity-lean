import Proof.RA
import Proof.Lists

/-!
# The RA expression produced by the reduction

Given an `∃SO[new]` kernel `φ`, and an instance `A` (finite, linearly ordered), we build an
RA instance whose expression is `L₀ × (trans φ × G)` where `L₀` is an infinite-capable
external predicate and `G` checks that the database names every element of `A` by a unary
relation `N_a`, consistently with the relations of `A`.

Database names: `0` is the domain `U`, `1` is `Old`, `2 + j` is the relation of the `j`-th
symbol of `φ`, and `c₀ + rank a` (with `c₀ = 2 + #symbols`) is `N_a`.
-/

namespace Proof

open Problem FirstOrder FirstOrder.Language DescriptiveComplexity

section Tables

variable {L : FirstOrder.Language.{0, 0}} {A : Type} [L.Structure A] [LinearOrder A] [Fintype A]

/-- A product of names `N_{ā j}` for `j ∈ js`, closed by `()`. -/
def blockE (c : ℕ) {k : ℕ} (js : List (Fin k)) (ā : Fin k → A) : Expr :=
  js.foldr (fun j acc => .prod (.db (c + rank (ā j))) acc) (.const [])

open Classical in
/-- The tuples of `A` satisfying `ψ`, in lexicographic order. -/
noncomputable def tuplesF {k : ℕ} (ψ : (L.sum Language.order).Formula (Fin k)) : List (Fin k → A) :=
  (tuplesL A k).filter fun ā => decide (ψ.Realize ā)

theorem mem_tuplesF {k : ℕ} (ψ : (L.sum Language.order).Formula (Fin k)) (ā : Fin k → A) :
    ā ∈ tuplesF ψ ↔ ψ.Realize ā := by
  classical
  simp [tuplesF, mem_tuplesL]

/-- The table `⋃_{ā ⊨ ψ} ∏_{j ∈ js} N_{ā j}`, followed by `term`. -/
noncomputable def tblE (c : ℕ) {k : ℕ} (ψ : (L.sum Language.order).Formula (Fin k)) (js : List (Fin k))
    (term : Expr) : Expr :=
  (tuplesF (A := A) ψ).foldr (fun ā acc => .union (blockE c js ā) acc) term

/-- The product `∏_a N_a`. -/
def pcE (A : Type) [LinearOrder A] [Fintype A] (c : ℕ) : Expr :=
  (sortedA A).foldr (fun a acc => .prod (.db (c + rank a)) acc) (.const [])

end Tables

/-- `X ⊄ Y` as an arity-0 expression. -/
def pIncl (X Y : Expr) : Expr := .proj [] (.diff X Y)

section Formulas

variable {L : FirstOrder.Language.{0, 0}}

/-- `x₀ ≠ x₁`. -/
def neF : (L.sum Language.order).Formula (Fin 2) := ∼(Term.equal (Term.var 0) (Term.var 1))

/-- The atom `r(x₀, …, x_{l-1})`. -/
def relF {l : ℕ} (r : L.Relations l) : (L.sum Language.order).Formula (Fin l) :=
  Relations.formula (Sum.inl r) fun i => Term.var i

variable {A : Type} [L.Structure A] [LinearOrder A]

@[simp] theorem realize_neF (x : Fin 2 → A) : (neF (L := L)).Realize x ↔ x 0 ≠ x 1 := by
  simp [neF]

@[simp] theorem realize_relF {l : ℕ} (r : L.Relations l) (x : Fin l → A) :
    (relF r).Realize x ↔ Structure.RelMap r x := by
  simp only [relF, Formula.Realize, Relations.formula, BoundedFormula.realize_rel, Term.realize_var]
  rfl

end Formulas

section Main

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (B : SOBlock)

/-- The vocabulary of the kernel. -/
abbrev Lst (L : FirstOrder.Language.{0, 0}) (B : SOBlock) : FirstOrder.Language.{0, 0} :=
  soLang (newLang L) [B]

instance instRelLst : (Lst L B).IsRelational := by
  show ((newLang L).sum B.lang).IsRelational; infer_instance

variable {B} (φ : (Lst L B).Sentence)

/-- The relation symbols of the kernel. -/
def syms : List (Σ l, (Lst L B).Relations l) := symsOf φ

/-- First name of the `N_a`. -/
def c0 : ℕ := 2 + (syms φ).length

/-- The index of a symbol in `syms φ`. -/
noncomputable def symIdx (s : Σ l, (Lst L B).Relations l) : ℕ := by
  classical exact (syms φ).idxOf s

theorem symIdx_lt {s : Σ l, (Lst L B).Relations l} (h : s ∈ syms φ) : symIdx φ s < (syms φ).length := by
  classical
  unfold symIdx
  convert List.idxOf_lt_length_iff.mpr h

theorem getElem_symIdx {s : Σ l, (Lst L B).Relations l} (h : s ∈ syms φ) :
    (syms φ)[symIdx φ s]'(symIdx_lt φ h) = s := by
  classical
  have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)
  unfold symIdx
  convert this

/-- Database names of the symbols of the kernel. -/
noncomputable def nm : ∀ {l : ℕ}, (Lst L B).Relations l → ℕ := fun {l} R =>
  match R with
  | Sum.inl (Sum.inr _) => 1
  | R => 2 + symIdx φ (⟨l, R⟩ : Σ l, (Lst L B).Relations l)

variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A]

/-- The tables needed for the `j`-th symbol. -/
noncomputable def lpieces (j : ℕ) : (Σ l, (Lst L B).Relations l) → List Expr
  | ⟨l, Sum.inl (Sum.inl r)⟩ =>
    [pIncl (tblE (A := A) (c0 φ) (relF r) (List.finRange l) (emp l)) (.db (2 + j)),
      pIncl (.db (2 + j)) (tblE (A := A) (c0 φ) (relF r) (List.finRange l) (emp l))]
  | _ => []

/-- `⋃_a N_a`. -/
noncomputable def T1 : Expr := tblE (A := A) (c0 φ) (⊤ : (L.sum Language.order).Formula (Fin 1)) [0] (emp 1)
/-- `⋃_a N_a × N_a`. -/
noncomputable def TEq : Expr :=
  tblE (A := A) (c0 φ) (⊤ : (L.sum Language.order).Formula (Fin 1)) [0, 0] (emp 2)
/-- `⋃_{a ≠ b} N_a × N_b`. -/
noncomputable def TNe : Expr := tblE (A := A) (c0 φ) (neF (L := L)) [0, 1] (emp 2)

/-- The violations that do not depend on the symbols. -/
noncomputable def fixedPieces : List Expr :=
  [pIncl (T1 φ A) (.db 1), pIncl (.db 1) (T1 φ A), pIncl (T1 φ A) (.db 0),
    .proj [] (.diff (TEq φ A) (.select 1 2 (TEq φ A))), .proj [] (.select 1 2 (TNe φ A))]

/-- All violations. -/
noncomputable def pieces : List Expr :=
  ((List.finRange (syms φ).length).flatMap fun j : Fin (syms φ).length => lpieces φ A j (syms φ)[j]) ++ fixedPieces φ A

/-- The union of the violations. -/
noncomputable def Vexp : Expr := (pieces φ A).foldr .union (emp 0)

/-- The check: every `N_a` is nonempty and nothing is violated. -/
noncomputable def Gexp : Expr := .diff (.proj [] (pcE A (c0 φ))) (Vexp φ A)

/-- The main expression. -/
noncomputable def mainE : Expr := .prod (.ext 0) (.prod (trans (nm φ) φ) (Gexp φ A))

/-- The database schema. -/
def schemaA : List ℕ := [1, 1] ++ (syms φ).map Sigma.fst ++ List.replicate (Fintype.card A) 1

/-- The instance produced by the reduction. -/
noncomputable def instA : Instance := ⟨schemaA φ A, [(1, ∅)], mainE φ A⟩

end Main

/-! ## Evaluation of the pieces -/

section EvalPieces

variable {L : FirstOrder.Language.{0, 0}} {A : Type} [L.Structure A] [LinearOrder A] [Fintype A]
variable (lam D : ℕ → Set Tuple)

/-- The `N_a` are unary. -/
def UnaryN (c : ℕ) (A : Type) [LinearOrder A] [Fintype A] (D : ℕ → Set Tuple) : Prop :=
  ∀ a : A, ∀ t ∈ D (c + rank a), t.length = 1

theorem forall₂_exists_of_mem {α β : Type} {R : α → β → Prop} {l : List α} {t : List β}
    (h : List.Forall₂ R l t) {a : α} (ha : a ∈ l) : ∃ b, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hab⟩
    · exact ih ha

theorem mem_eval_foldr_prod {ι : Type} (f : ι → ℕ) (hD : ∀ i, ∀ t ∈ D (f i), t.length = 1) :
    ∀ (l : List ι) (t : Tuple),
      t ∈ eval lam D (l.foldr (fun i acc => .prod (.db (f i)) acc) (.const [])) ↔
        List.Forall₂ (fun i v => [v] ∈ D (f i)) l t
  | [], t => by simp [eq_comm]
  | i :: l, t => by
    simp only [List.foldr_cons, mem_eval_prod, eval_db, mem_eval_foldr_prod f hD l]
    constructor
    · rintro ⟨t₁, h₁, t₂, h₂, rfl⟩
      obtain ⟨v, rfl⟩ : ∃ v, t₁ = [v] := by
        have := hD i t₁ h₁
        match t₁, this with
        | [v], _ => exact ⟨v, rfl⟩
      exact List.Forall₂.cons h₁ h₂
    · intro h
      cases h with
      | cons h₁ h₂ => exact ⟨_, h₁, _, h₂, rfl⟩

theorem mem_eval_blockE (c : ℕ) (hD : UnaryN c A D) {k : ℕ} (js : List (Fin k)) (ā : Fin k → A)
    (t : Tuple) :
    t ∈ eval lam D (blockE c js ā) ↔ List.Forall₂ (fun j v => [v] ∈ D (c + rank (ā j))) js t :=
  mem_eval_foldr_prod lam D (fun j => c + rank (ā j)) (fun j => hD (ā j)) js t

theorem mem_eval_tblE (c : ℕ) (hD : UnaryN c A D) {k : ℕ}
    (ψ : (L.sum Language.order).Formula (Fin k)) (js : List (Fin k)) (term : Expr) (t : Tuple) :
    t ∈ eval lam D (tblE (A := A) c ψ js term) ↔
      (∃ ā : Fin k → A, ψ.Realize ā ∧ List.Forall₂ (fun j v => [v] ∈ D (c + rank (ā j))) js t) ∨
        t ∈ eval lam D term := by
  unfold tblE
  have : ∀ l : List (Fin k → A), t ∈ eval lam D (l.foldr (fun ā acc => .union (blockE c js ā) acc) term) ↔
      (∃ ā ∈ l, List.Forall₂ (fun j v => [v] ∈ D (c + rank (ā j))) js t) ∨ t ∈ eval lam D term := by
    intro l
    induction l with
    | nil => simp
    | cons ā l ih =>
      simp only [List.foldr_cons, mem_eval_union, ih, mem_eval_blockE lam D c hD, List.mem_cons]
      constructor
      · rintro (h | ⟨b, hb, h⟩ | h)
        · exact Or.inl ⟨ā, Or.inl rfl, h⟩
        · exact Or.inl ⟨b, Or.inr hb, h⟩
        · exact Or.inr h
      · rintro (⟨b, rfl | hb, h⟩ | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨b, hb, h⟩)
        · exact Or.inr (Or.inr h)
  rw [this]
  simp only [mem_tuplesF]

theorem mem_eval_tblE_emp (c : ℕ) (hD : UnaryN c A D) {k : ℕ}
    (ψ : (L.sum Language.order).Formula (Fin k)) (js : List (Fin k)) (r : ℕ) (t : Tuple) :
    t ∈ eval lam D (tblE (A := A) c ψ js (emp r)) ↔
      ∃ ā : Fin k → A, ψ.Realize ā ∧ List.Forall₂ (fun j v => [v] ∈ D (c + rank (ā j))) js t := by
  rw [mem_eval_tblE lam D c hD, eval_emp]
  simp

theorem nil_mem_eval_proj_nil (e : Expr) :
    [] ∈ eval lam D (.proj [] e) ↔ (eval lam D e).Nonempty := by
  simp [Set.Nonempty]

theorem nil_mem_pIncl (X Y : Expr) :
    [] ∈ eval lam D (pIncl X Y) ↔ ∃ t ∈ eval lam D X, t ∉ eval lam D Y := by
  simp [pIncl]

theorem mem_eval_proj_nil (e : Expr) (t : Tuple) : t ∈ eval lam D (.proj [] e) → t = [] := by
  simp only [mem_eval_proj, List.map_nil]
  rintro ⟨_, _, rfl⟩; rfl

theorem nil_mem_pcE (c : ℕ) (hD : UnaryN c A D) :
    [] ∈ eval lam D (.proj [] (pcE A c)) ↔ ∀ a : A, ∃ v, [v] ∈ D (c + rank a) := by
  rw [nil_mem_eval_proj_nil]
  unfold pcE
  constructor
  · rintro ⟨t, ht⟩ a
    rw [mem_eval_foldr_prod lam D (fun a => c + rank a) (fun a => hD a)] at ht
    exact forall₂_exists_of_mem ht (mem_sortedA a)
  · intro h
    choose v hv using h
    refine ⟨(sortedA A).map v, ?_⟩
    rw [mem_eval_foldr_prod lam D (fun a => c + rank a) (fun a => hD a)]
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun a _ => hv a

theorem mem_eval_foldr_union (ps : List Expr) (term : Expr) (t : Tuple) :
    t ∈ eval lam D (ps.foldr .union term) ↔ (∃ p ∈ ps, t ∈ eval lam D p) ∨ t ∈ eval lam D term := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, mem_eval_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩ | h)
      · exact Or.inl ⟨p, Or.inl rfl, h⟩
      · exact Or.inl ⟨q, Or.inr hq, h⟩
      · exact Or.inr h
    · rintro (⟨q, rfl | hq, h⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨q, hq, h⟩)
      · exact Or.inr (Or.inr h)

end EvalPieces

end Proof
