import Proof.StrIso
import Proof.Hard.Math3
import DescriptiveComplexity.Problems.Qbf

/-!
# Combinators for the string program of the hardness reduction
-/

set_option linter.unusedSimpArgs false

namespace Hard

open FirstOrder Language Structure DescriptiveComplexity StrProg StrProg.Prog

/-- The input language. -/
abbrev L0 : FirstOrder.Language.{0, 0} := Language.qbf 2

abbrev L0o : FirstOrder.Language.{0, 0} := L0.sum Language.order

abbrev F (n : ℕ) := L0o.Formula (Fin n)

abbrev clS : L0o.Relations 1 := Sum.inl (qbfIsClause (k := 2))
abbrev blS (b : Fin 2) : L0o.Relations 1 := Sum.inl (qbfBlock b)
abbrev posS : L0o.Relations 2 := Sum.inl (qbfPosIn (k := 2))
abbrev negS : L0o.Relations 2 := Sum.inl (qbfNegIn (k := 2))

variable {A : Type} [L0.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- Rank of an element. -/
noncomputable def rk (a : A) : ℕ := ((sorted A).filter (· < a)).length

/-! ### Atomic formulas -/

def fCl {n : ℕ} (i : Fin n) : F n :=
  Relations.formula₁ clS (Term.var i)
def fB {n : ℕ} (b : Fin 2) (i : Fin n) : F n :=
  Relations.formula₁ (blS b) (Term.var i)
def fPos {n : ℕ} (i j : Fin n) : F n :=
  Relations.formula₂ posS (Term.var i) (Term.var j)
def fNeg {n : ℕ} (i j : Fin n) : F n :=
  Relations.formula₂ negS (Term.var i) (Term.var j)
def fLt {n : ℕ} (i j : Fin n) : F n := ltF' i j
def fEq {n : ℕ} (i j : Fin n) : F n := Term.equal (Term.var i) (Term.var j)

section Realize

variable {n : ℕ} {v : Fin n → A}

@[simp] theorem realize_fCl (i : Fin n) : (fCl i).Realize v ↔ RelMap (qbfIsClause (k := 2)) ![v i] := by
  simp only [fCl, Formula.realize_rel₁, Term.realize_var]; exact DescriptiveComplexity.relMap_sumInl _ _
@[simp] theorem realize_fB (b : Fin 2) (i : Fin n) : (fB b i).Realize v ↔ RelMap (qbfBlock b) ![v i] := by
  simp only [fB, Formula.realize_rel₁, Term.realize_var]; exact DescriptiveComplexity.relMap_sumInl _ _
@[simp] theorem realize_fPos (i j : Fin n) :
    (fPos i j).Realize v ↔ RelMap (qbfPosIn (k := 2)) ![v i, v j] := by
  simp only [fPos, Formula.realize_rel₂, Term.realize_var]; exact DescriptiveComplexity.relMap_sumInl _ _
@[simp] theorem realize_fNeg (i j : Fin n) :
    (fNeg i j).Realize v ↔ RelMap (qbfNegIn (k := 2)) ![v i, v j] := by
  simp only [fNeg, Formula.realize_rel₂, Term.realize_var]; exact DescriptiveComplexity.relMap_sumInl _ _
@[simp] theorem realize_fLt (i j : Fin n) : (fLt (n := n) i j).Realize v ↔ v i < v j := realize_ltF'
@[simp] theorem realize_fEq (i j : Fin n) : (fEq (n := n) i j).Realize v ↔ v i = v j := by
  simp [fEq]

end Realize

/-- The data read from a structure. -/
noncomputable def qdata (A : Type) [L0.Structure A] [LinearOrder A] [Fintype A] [Nonempty A] :
    QData A where
  as := sorted A
  rk := rk
  cl c := RelMap (qbfIsClause (k := 2)) ![c]
  b0 x := RelMap (qbfBlock (0 : Fin 2)) ![x]
  b1 x := RelMap (qbfBlock (1 : Fin 2)) ![x]
  pos c x := RelMap (qbfPosIn (k := 2)) ![c, x]
  neg c x := RelMap (qbfNegIn (k := 2)) ![c, x]

theorem sorted_nodup : (sorted A).Nodup :=
  List.nodup_iff_pairwise_ne.mpr (sorted_pairwise.imp ne_of_lt)

theorem rk_eq_card (a : A) : rk a = ((sorted A).filter (· < a)).toFinset.card := by
  rw [List.toFinset_card_of_nodup (sorted_nodup.filter _)]; rfl

theorem rk_lt_iff {a b : A} : rk a < rk b ↔ a < b := by
  have hsub : ∀ {a b : A}, a ≤ b →
      ((sorted A).filter (· < a)).toFinset ⊆ ((sorted A).filter (· < b)).toFinset := by
    intro a b hab x hx
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩
  constructor
  · intro h
    by_contra hba
    push Not at hba
    rw [rk_eq_card, rk_eq_card] at h
    exact absurd (Finset.card_le_card (hsub hba)) (not_le.mpr h)
  · intro hab
    rw [rk_eq_card, rk_eq_card]
    apply Finset.card_lt_card
    refine ⟨hsub hab.le, fun h => ?_⟩
    have : a ∈ ((sorted A).filter (· < b)).toFinset := by
      simp [List.mem_filter, mem_sorted, hab]
    have := h this
    simp at this

theorem rk_injective : Function.Injective (rk (A := A)) := by
  intro a b h
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd h (ne_of_lt (rk_lt_iff.mpr hab))
  · rfl
  · exact absurd h (ne_of_gt (rk_lt_iff.mpr hab))

theorem qdata_good : (qdata A).Good where
  nodup := sorted_nodup
  mem := fun a => mem_sorted a
  rk_inj := by intro a b h; exact rk_injective h

/-! ### Token programs -/

abbrev P (n : ℕ) := Prog L0 n

/-- Emit a list of tokens. -/
def emits {n : ℕ} : List Spec.Tok → P n
  | [] => .nil
  | t :: ts => .seq (.emit t) (emits ts)

/-- Sequence of programs. -/
def seqs {n : ℕ} : List (P n) → P n
  | [] => .nil
  | p :: ps => .seq p (seqs ps)

theorem eval_emits {n : ℕ} (ts : List Spec.Tok) (v : Fin n → A) :
    eval (sorted A) (emits ts) v = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [emits, eval, ih]

theorem eval_seqs {n : ℕ} (ps : List (P n)) (v : Fin n → A) :
    eval (sorted A) (seqs ps) v = ps.flatMap fun p => eval (sorted A) p v := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [seqs, eval, ih]

theorem eval_seq {n : ℕ} (p q : P n) (v : Fin n → A) :
    eval (sorted A) (.seq p q) v = eval (sorted A) p v ++ eval (sorted A) q v := rfl

theorem eval_emit {n : ℕ} (t : Spec.Tok) (v : Fin n → A) :
    eval (sorted A) (.emit (L := L0) t) v = [t] := rfl

open Classical in
theorem eval_cond {n : ℕ} (φ : F n) (p : P n) (v : Fin n → A) :
    eval (sorted A) (.cond φ p) v = if φ.Realize v then eval (sorted A) p v else [] := rfl

open Classical in
theorem eval_loop {n : ℕ} (φ : F (n + 1)) (p : P (n + 1)) (v : Fin n → A) :
    eval (sorted A) (.loop φ p) v = (sorted A).flatMap fun a =>
      if φ.Realize (Fin.snoc v a) then eval (sorted A) p (Fin.snoc v a) else [] := rfl

/-! ### Digit programs -/

/-- A digit program: emits `bit k c b` tokens. -/
abbrev DP (n : ℕ) := Spec.Kind → Spec.Ctx → P n

/-- `dp` emits the digits `f v`. -/
def DSem {n : ℕ} (dp : DP n) (f : (Fin n → A) → List Bool) : Prop :=
  ∀ k c v, eval (sorted A) (dp k c) v = (f v).map (Spec.Tok.bit k c)

/-- Constant digits. -/
def dConst {n : ℕ} (ds : List Bool) : DP n := fun k c => emits (ds.map (Spec.Tok.bit k c))

theorem dConst_sem {n : ℕ} (ds : List Bool) : DSem (A := A) (dConst (n := n) ds) fun _ => ds := by
  intro k c v; exact eval_emits _ v

/-- The unary code of the rank of a variable. -/
def dVar {n : ℕ} (i : Fin n) : DP n := fun k c =>
  .seq (.loop (fLt (Fin.last n) (Fin.castSucc i)) (.emit (Spec.Tok.bit k c false)))
    (.emit (Spec.Tok.bit k c true))

theorem flatMap_ite_const {α β : Type} (l : List α) (p : α → Prop) [DecidablePred p] (b : β) :
    (l.flatMap fun a => if p a then [b] else []) = List.replicate (l.filter p).length b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [List.flatMap_cons, h, ih, List.filter_cons, List.replicate_succ]

theorem dVar_sem {n : ℕ} (i : Fin n) : DSem (A := A) (dVar i) fun v => un (rk (v i)) := by
  intro k c v
  simp only [dVar, eval_seq, eval_loop, eval_emit, realize_fLt, Fin.snoc_last, Fin.snoc_castSucc]
  classical
  rw [flatMap_ite_const]
  simp [un, rk, List.map_replicate]

/-- Concatenation of digit programs. -/
def dCat {n : ℕ} (d1 d2 : DP n) : DP n := fun k c => .seq (d1 k c) (d2 k c)

theorem dCat_sem {n : ℕ} {d1 d2 : DP n} {f1 f2 : (Fin n → A) → List Bool}
    (h1 : DSem d1 f1) (h2 : DSem d2 f2) : DSem (dCat d1 d2) fun v => f1 v ++ f2 v := by
  intro k c v; simp [dCat, eval_seq, h1 k c v, h2 k c v]

/-- A number: its leading digit `1`, then the digits. -/
def num {n : ℕ} (k : Spec.Kind) (c : Spec.Ctx) (d : DP n) : P n :=
  .seq (.emit (Spec.Tok.lead k c true)) (d k c)

theorem numToks_nm (k : Spec.Kind) (c : Spec.Ctx) (ds : List Bool) :
    Spec.numToks k c (nm ds) = Spec.Tok.lead k c true :: ds.map (Spec.Tok.bit k c) := by
  have : nm ds ≠ 0 := by have := one_le_nm ds; omega
  simp [Spec.numToks, this, binDigits_nm]

theorem eval_num {n : ℕ} {k : Spec.Kind} {c : Spec.Ctx} {d : DP n} {f : (Fin n → A) → List Bool}
    (h : DSem d f) (v : Fin n → A) :
    eval (sorted A) (num k c d) v = Spec.numToks k c (nm (f v)) := by
  simp [num, eval_seq, eval_emit, h k c v, numToks_nm]

/-- A binary atom. -/
def atom2 {n : ℕ} (k : Spec.Kind) (s a b : DP n) : P n :=
  seqs [num k .sym s, num k .arg a, num k .arg b]

theorem eval_atom2 {n : ℕ} {k : Spec.Kind} {s a b : DP n} {fs fa fb : (Fin n → A) → List Bool}
    (hs : DSem s fs) (ha : DSem a fa) (hb : DSem b fb) (v : Fin n → A) :
    eval (sorted A) (atom2 k s a b) v = Spec.atomToks k (nm (fs v), [nm (fa v), nm (fb v)]) := by
  simp [atom2, eval_seqs, eval_num hs, eval_num ha, eval_num hb, Spec.atomToks]

end Hard
