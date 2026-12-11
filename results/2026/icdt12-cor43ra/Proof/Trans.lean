import Spec

/-!
# Query templates and the translation of first-order kernels into the relational algebra

A *template* is a relational algebra expression with holes. The kernel of an `∃SO[new]`
definition is translated into a template (`MAProof.tr`): a formula with `n` free (bound)
variables becomes a query of arity `n` over the database, whose relation `0` is the
universe of the certificate and whose relation `1 + i` is the `i`-th relation variable.
The atoms of the base vocabulary and the predicate `old` are holes, filled later by
constant tables.
-/

set_option linter.unusedSimpArgs false

namespace MAProof

open FirstOrder Language Structure Problem DescriptiveComplexity

/-- Templates: relational algebra expressions with holes; `cst` is the constant node
carrying the distinguished constant `yes`, and `selC i` is `σ_{i = yes}`. -/
inductive Tm (H : Type) where
  | rel (R : ℕ)
  | cst
  | selEq (i j : ℕ) (t : Tm H)
  | selC (i : ℕ) (t : Tm H)
  | proj (is : List ℕ) (t : Tm H)
  | prod (t₁ t₂ : Tm H)
  | union (t₁ t₂ : Tm H)
  | diff (t₁ t₂ : Tm H)
  | hole (h : H)

namespace Tm

variable {H : Type}

/-- The query obtained by filling the holes of a template. -/
def toRA (yes : ℕ) (hq : H → RAExpr) : Tm H → RAExpr
  | rel R => .rel R
  | cst => .const yes
  | selEq i j t => .selEq i j (toRA yes hq t)
  | selC i t => .selConst i yes (toRA yes hq t)
  | proj is t => .proj is (toRA yes hq t)
  | prod t₁ t₂ => .prod (toRA yes hq t₁) (toRA yes hq t₂)
  | union t₁ t₂ => .union (toRA yes hq t₁) (toRA yes hq t₂)
  | diff t₁ t₂ => .diff (toRA yes hq t₁) (toRA yes hq t₂)
  | hole h => hq h

/-- A cascade of selections `σ_{i=j}`. -/
def selEqs (l : List (ℕ × ℕ)) (t : Tm H) : Tm H := l.foldr (fun p t => selEq p.1 p.2 t) t

/-- The `n`-th power of the universe (relation `0`). -/
def un : ℕ → Tm H
  | 0 => proj [] cst
  | n + 1 => prod (un n) (rel 0)

end Tm

/-! ### List lemmas -/

theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (h : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem getD_append_ofFn_left {n : ℕ} (f : Fin n → ℕ) (b : List ℕ) (i : ℕ) (h : i < n) :
    (List.ofFn f ++ b).getD i 0 = f ⟨i, h⟩ := by
  rw [List.getD_append _ _ _ _ (by simpa using h), getD_ofFn f i h]

theorem getD_append_ofFn_right {n : ℕ} (f : Fin n → ℕ) (b : List ℕ) (j : ℕ) :
    (List.ofFn f ++ b).getD (n + j) 0 = b.getD j 0 := by
  have := List.getD_append_right (List.ofFn f) b 0 (n + j) (by simp)
  rw [this]
  simp

theorem map_range_getD_ofFn {m : ℕ} (f : Fin m → ℕ) (n : ℕ) (h : n ≤ m) (b : List ℕ) :
    (List.range n).map (fun i => (List.ofFn f ++ b).getD i 0) =
      List.ofFn (fun i : Fin n => f (Fin.castLE h i)) := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [getD_append_ofFn_left f b j (by omega)]
  rfl

theorem ofFn_inj_comp {M : Type} {e : M → ℕ} (he : Function.Injective e) {n : ℕ}
    {v w : Fin n → M} (h : List.ofFn (fun i => e (v i)) = List.ofFn (fun i => e (w i))) :
    v = w := by
  funext i
  exact he (congrFun (List.ofFn_injective h) i)

theorem ofFn_eq_of_getD {n : ℕ} (f : Fin n → ℕ) (b : List ℕ) (hb : b.length = n)
    (h : ∀ j : Fin n, b.getD j 0 = f j) : b = List.ofFn f := by
  refine List.ext_getElem (by simp [hb]) fun j h₁ h₂ => ?_
  have := h ⟨j, by omega⟩
  rw [List.getD_eq_getElem _ _ h₁] at this
  simp [this]

/-! ### Membership in the answers of the operators -/

section EvalOps

variable (D : Database)

theorem mem_eval_const (c : ℕ) (s : List ℕ) : s ∈ RAExpr.eval D (.const c) ↔ s = [c] := by
  simp [RAExpr.eval]

theorem mem_eval_selEq (i j : ℕ) (q : RAExpr) (s : List ℕ) :
    s ∈ RAExpr.eval D (.selEq i j q) ↔ s ∈ RAExpr.eval D q ∧ s.getD i 0 = s.getD j 0 := by
  simp [RAExpr.eval]

theorem mem_eval_selConst (i c : ℕ) (q : RAExpr) (s : List ℕ) :
    s ∈ RAExpr.eval D (.selConst i c q) ↔ s ∈ RAExpr.eval D q ∧ s.getD i 0 = c := by
  simp [RAExpr.eval]

theorem mem_eval_proj (is : List ℕ) (q : RAExpr) (s : List ℕ) :
    s ∈ RAExpr.eval D (.proj is q) ↔ ∃ a ∈ RAExpr.eval D q, is.map (fun i => a.getD i 0) = s := by
  simp [RAExpr.eval]

theorem mem_eval_prod (q₁ q₂ : RAExpr) (s : List ℕ) :
    s ∈ RAExpr.eval D (.prod q₁ q₂) ↔
      ∃ a b, a ∈ RAExpr.eval D q₁ ∧ b ∈ RAExpr.eval D q₂ ∧ a ++ b = s := by
  simp only [RAExpr.eval, Finset.mem_image, Finset.mem_product, Prod.exists]
  tauto

theorem mem_eval_union (q₁ q₂ : RAExpr) (s : List ℕ) :
    s ∈ RAExpr.eval D (.union q₁ q₂) ↔ s ∈ RAExpr.eval D q₁ ∨ s ∈ RAExpr.eval D q₂ := by
  simp [RAExpr.eval]

theorem mem_eval_diff (q₁ q₂ : RAExpr) (s : List ℕ) :
    s ∈ RAExpr.eval D (.diff q₁ q₂) ↔ s ∈ RAExpr.eval D q₁ ∧ s ∉ RAExpr.eval D q₂ := by
  simp [RAExpr.eval]

end EvalOps

/-! ### Evaluation of the template combinators -/

section EvalComb

variable {H : Type} (yes : ℕ) (hq : H → RAExpr) (D : Database)

theorem mem_selEqs (l : List (ℕ × ℕ)) (t : Tm H) (s : List ℕ) :
    s ∈ RAExpr.eval D ((Tm.selEqs l t).toRA yes hq) ↔
      s ∈ RAExpr.eval D (t.toRA yes hq) ∧ ∀ p ∈ l, s.getD p.1 0 = s.getD p.2 0 := by
  induction l with
  | nil => simp [Tm.selEqs]
  | cons p l ih =>
    have : Tm.selEqs (p :: l) t = Tm.selEq p.1 p.2 (Tm.selEqs l t) := rfl
    rw [this]
    simp only [Tm.toRA, mem_eval_const, mem_eval_selEq, mem_eval_selConst, mem_eval_proj, mem_eval_prod, mem_eval_union, mem_eval_diff, Finset.mem_filter, ih, List.mem_cons, forall_eq_or_imp]
    tauto

variable {M : Type} (e : M → ℕ)

theorem mem_un (h0 : ∀ t, t ∈ RAExpr.eval D (.rel 0) ↔ ∃ x, t = [e x]) :
    ∀ (n : ℕ) (t : List ℕ), t ∈ RAExpr.eval D ((Tm.un n : Tm H).toRA yes hq) ↔
      ∃ v : Fin n → M, t = List.ofFn (fun i => e (v i)) := by
  intro n
  induction n with
  | zero =>
    intro t
    simp [Tm.un, Tm.toRA, RAExpr.eval]
  | succ n ih =>
    intro t
    simp only [Tm.un, Tm.toRA, mem_eval_prod]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨v, rfl⟩ := (ih a).mp ha
      obtain ⟨x, rfl⟩ := (h0 b).mp hb
      refine ⟨Fin.snoc v x, ?_⟩
      rw [List.ofFn_succ']
      simp
    · rintro ⟨w, rfl⟩
      refine ⟨List.ofFn (fun i : Fin n => e (w i.castSucc)), [e (w (Fin.last n))],
        (ih _).mpr ⟨_, rfl⟩, (h0 _).mpr ⟨_, rfl⟩, ?_⟩
      rw [List.ofFn_succ' (fun i => e (w i))]
      simp

end EvalComb

/-! ### The translation -/

variable {L : FirstOrder.Language.{0, 0}} (B : SOBlock)

/-- The vocabulary of the kernel. -/
abbrev Lk (L : FirstOrder.Language.{0, 0}) (B : SOBlock) : Language := (newLang L).sum B.lang

/-- Hole data: an atom of the base vocabulary or the predicate `old`, with its arity. -/
abbrev HD (L : FirstOrder.Language.{0, 0}) : Type := Σ k, (L.Relations k ⊕ Language.oldMark.Relations k)

/-- The index of a variable term. -/
def tIdx {n : ℕ} : (Lk L B).Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inr i) => i
  | _ => 0

/-- The translation of a formula with `n` bound variables into a template of arity `n`. -/
def tr (enc : B.ι → ℕ) : ∀ {n : ℕ}, (Lk L B).BoundedFormula Empty n → Tm (HD L)
  | n, .falsum => .diff (Tm.un n) (Tm.un n)
  | n, .equal t₁ t₂ => .selEq (tIdx B t₁) (tIdx B t₂) (Tm.un n)
  | n, .rel (l := k) R ts =>
    match R with
    | Sum.inr X => .proj (List.range n)
        (Tm.selEqs (List.ofFn fun j : Fin k => (tIdx B (ts j), n + j))
          (.prod (Tm.un n) (.rel (1 + enc X.1))))
    | Sum.inl r => .proj (List.range n) (.selC n
        (Tm.selEqs (List.ofFn fun j : Fin k => (tIdx B (ts j), n + (j + 1)))
          (.prod (Tm.un n) (.hole ⟨k, r⟩))))
  | n, .imp φ ψ => .union (.diff (Tm.un n) (tr enc φ)) (tr enc ψ)
  | n, .all φ => .diff (Tm.un n) (.proj (List.range n) (.diff (Tm.un (n + 1)) (tr enc φ)))

/-- The largest arity of an atom of a formula. -/
def maxAr : ∀ {n : ℕ}, (Lk L B).BoundedFormula Empty n → ℕ
  | _, .rel (l := k) _ _ => k
  | _, .imp φ ψ => max (maxAr φ) (maxAr ψ)
  | _, .all φ => maxAr φ
  | _, _ => 0

/-- The table of the old elements: the second column of the rows of the `old` hole whose
first column is `yes`. -/
def oldT : Tm (HD L) := .proj [1] (.selC 0 (.hole ⟨1, Sum.inr .old⟩))

/-- The whole template: the translation of the kernel, conjoined with the check that the
universe of the database contains the old elements. -/
def final (enc : B.ι → ℕ) (φ : (Lk L B).Sentence) : Tm (HD L) :=
  .prod (tr B enc φ) (.diff (Tm.un 0) (.proj [] (.diff oldT (.rel 0))))

theorem term_eq [L.IsRelational] {n : ℕ} (τ : (Lk L B).Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n, τ = .var (Sum.inr i) := by
  cases τ with
  | var a =>
    cases a with
    | inl a => exact a.elim
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact isEmptyElim f

theorem tIdx_var {n : ℕ} (i : Fin n) : tIdx B (.var (Sum.inr i) : (Lk L B).Term (Empty ⊕ Fin n)) = i :=
  rfl

/-! ### Correctness of the translation -/

section Correct

variable [L.IsRelational] (enc : B.ι → ℕ) (yes : ℕ) (hq : HD L → RAExpr) (D : Database)
  (dim : ℕ) {M : Type} [(Lk L B).Structure M] (e : M → ℕ)

/-- The hypotheses of the correctness of the translation: the database and the holes
represent the structure `M` through the injection `e`. -/
structure Repr : Prop where
  inj : Function.Injective e
  h0 : ∀ t, t ∈ RAExpr.eval D (.rel 0) ↔ ∃ x, t = [e x]
  hXl : ∀ {k} (X : B.lang.Relations k) (w : List ℕ), w ∈ RAExpr.eval D (.rel (1 + enc X.1)) →
    w.length = k
  hXm : ∀ {k} (X : B.lang.Relations k) (x : Fin k → M),
    RelMap (L := Lk L B) (Sum.inr X) x ↔
      List.ofFn (fun i => e (x i)) ∈ RAExpr.eval D (.rel (1 + enc X.1))
  hHl : ∀ {k} (r : L.Relations k ⊕ Language.oldMark.Relations k), k ≤ dim →
    ∀ w ∈ RAExpr.eval D (hq ⟨k, r⟩), w.length = k + 1
  hHm : ∀ {k} (r : L.Relations k ⊕ Language.oldMark.Relations k), k ≤ dim → ∀ x : Fin k → M,
    RelMap (L := Lk L B) (Sum.inl r) x ↔
      (yes :: List.ofFn (fun i => e (x i))) ∈ RAExpr.eval D (hq ⟨k, r⟩)

variable {B enc yes hq D dim e}

theorem realize_term (τ : (Lk L B).Term (Empty ⊕ Fin n)) (v : Fin n → M) :
    ∃ i : Fin n, tIdx B τ = i ∧ τ.realize (Sum.elim (default : Empty → M) v) = v i := by
  obtain ⟨i, rfl⟩ := term_eq B τ
  exact ⟨i, rfl, rfl⟩

theorem mem_tr (hR : Repr B enc yes hq D dim e) :
    ∀ {n : ℕ} (φ : (Lk L B).BoundedFormula Empty n), maxAr B φ ≤ dim → ∀ t : List ℕ,
      t ∈ RAExpr.eval D ((tr B enc φ).toRA yes hq) ↔
        ∃ v : Fin n → M, t = List.ofFn (fun i => e (v i)) ∧
          φ.Realize (default : Empty → M) v := by
  have hun := mem_un yes hq D e hR.h0
  intro n φ
  induction φ with
  | falsum =>
    intro _ t
    simp [tr, Tm.toRA, mem_eval_const, mem_eval_selEq, mem_eval_selConst, mem_eval_proj, mem_eval_prod, mem_eval_union, mem_eval_diff, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro _ t
    simp only [tr, Tm.toRA, mem_eval_const, mem_eval_selEq, mem_eval_selConst, mem_eval_proj, mem_eval_prod, mem_eval_union, mem_eval_diff, Finset.mem_filter, hun, BoundedFormula.Realize]
    constructor
    · rintro ⟨⟨v, rfl⟩, h⟩
      refine ⟨v, rfl, ?_⟩
      obtain ⟨i, hi, hi'⟩ := realize_term t₁ v
      obtain ⟨j, hj, hj'⟩ := realize_term t₂ v
      rw [hi', hj']
      rw [hi, hj, getD_ofFn _ _ i.2, getD_ofFn _ _ j.2] at h
      exact hR.inj h
    · rintro ⟨v, rfl, h⟩
      refine ⟨⟨v, rfl⟩, ?_⟩
      obtain ⟨i, hi, hi'⟩ := realize_term t₁ v
      obtain ⟨j, hj, hj'⟩ := realize_term t₂ v
      rw [hi', hj'] at h
      rw [hi, hj, getD_ofFn _ _ i.2, getD_ofFn _ _ j.2]
      simp [h]
  | @rel n k R ts =>
    intro hmax t
    simp only [maxAr] at hmax
    -- the indices of the arguments
    have hidx : ∀ v : Fin n → M, ∀ j : Fin k, ∃ i : Fin n, tIdx B (ts j) = i ∧
        (ts j).realize (Sum.elim (default : Empty → M) v) = v i := fun v j => realize_term _ v
    choose g hg using fun j => term_eq B (ts j)
    have htIdx : ∀ j, tIdx B (ts j) = g j := fun j => by rw [hg j]; rfl
    have hreal : ∀ v : Fin n → M, (fun j => (ts j).realize (Sum.elim (default : Empty → M) v)) =
        fun j => v (g j) := fun v => by funext j; rw [hg j]; rfl
    rcases R with r | X
    · -- an atom of the base vocabulary or `old`: a hole
      simp only [tr, Tm.toRA, mem_eval_const, mem_eval_selEq, mem_eval_selConst, mem_eval_proj, mem_eval_prod, mem_eval_union, mem_eval_diff, Finset.mem_image, Finset.mem_filter, mem_selEqs,
        Finset.mem_product, Prod.exists, hun, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff]
      simp only [BoundedFormula.Realize, hreal]
      constructor
      · rintro ⟨s, ⟨⟨⟨a, b, ⟨v, rfl⟩, hb, rfl⟩, hc⟩, hy⟩, rfl⟩
        have hlen := hR.hHl r hmax b hb
        obtain ⟨c, rest, rfl⟩ : ∃ c rest, b = c :: rest := by
          cases b with
          | nil => simp at hlen
          | cons c rest => exact ⟨c, rest, rfl⟩
        have hc0 : c = yes := by
          have := getD_append_ofFn_right (fun i => e (v i)) (c :: rest) 0
          simp only [Nat.add_zero] at this
          rw [← hy, this]
          rfl
        subst hc0
        have hrest : rest = List.ofFn (fun j => e (v (g j))) := by
          refine ofFn_eq_of_getD _ _ (by simpa using hlen) fun j => ?_
          have h1 := hc j
          simp only [htIdx] at h1
          rw [getD_append_ofFn_left _ _ _ (g j).2, getD_append_ofFn_right] at h1
          simpa using h1.symm
        subst hrest
        refine ⟨v, ?_, (hR.hHm r hmax _).mpr hb⟩
        rw [map_range_getD_ofFn _ n le_rfl]
        rfl
      · rintro ⟨v, rfl, hv⟩
        refine ⟨List.ofFn (fun i => e (v i)) ++ (yes :: List.ofFn (fun j => e (v (g j)))),
          ⟨⟨⟨_, _, ⟨v, rfl⟩, (hR.hHm r hmax _).mp hv, rfl⟩, ?_⟩, ?_⟩, ?_⟩
        · intro j
          simp only [htIdx]
          rw [getD_append_ofFn_left _ _ _ (g j).2, getD_append_ofFn_right]
          simp
        · have := getD_append_ofFn_right (fun i => e (v i)) (yes :: List.ofFn (fun j => e (v (g j)))) 0
          simp only [Nat.add_zero] at this
          rw [this]
          rfl
        · rw [map_range_getD_ofFn _ n le_rfl]
          rfl
    · -- a relation variable
      simp only [tr, Tm.toRA, mem_eval_const, mem_eval_selEq, mem_eval_selConst, mem_eval_proj, mem_eval_prod, mem_eval_union, mem_eval_diff, Finset.mem_image, mem_selEqs,
        Finset.mem_product, Prod.exists, hun, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff]
      simp only [BoundedFormula.Realize, hreal]
      constructor
      · rintro ⟨s, ⟨⟨a, b, ⟨v, rfl⟩, hb, rfl⟩, hc⟩, rfl⟩
        have hlen := hR.hXl X b hb
        have hb' : b = List.ofFn (fun j => e (v (g j))) := by
          refine ofFn_eq_of_getD _ _ hlen fun j => ?_
          have h1 := hc j
          simp only [htIdx] at h1
          rw [getD_append_ofFn_left _ _ _ (g j).2, getD_append_ofFn_right] at h1
          exact h1.symm
        subst hb'
        refine ⟨v, ?_, (hR.hXm X _).mpr hb⟩
        rw [map_range_getD_ofFn _ n le_rfl]
        rfl
      · rintro ⟨v, rfl, hv⟩
        refine ⟨List.ofFn (fun i => e (v i)) ++ List.ofFn (fun j => e (v (g j))),
          ⟨⟨_, _, ⟨v, rfl⟩, (hR.hXm X _).mp hv, rfl⟩, ?_⟩, ?_⟩
        · intro j
          simp only [htIdx]
          rw [getD_append_ofFn_left _ _ _ (g j).2, getD_append_ofFn_right]
          simp
        · rw [map_range_getD_ofFn _ n le_rfl]
          rfl
  | imp φ ψ ihφ ihψ =>
    intro hmax t
    simp only [maxAr, max_le_iff] at hmax
    simp only [tr, Tm.toRA, mem_eval_const, mem_eval_selEq, mem_eval_selConst, mem_eval_proj, mem_eval_prod, mem_eval_union, mem_eval_diff, Finset.mem_union, Finset.mem_sdiff, hun,
      ihφ hmax.1, ihψ hmax.2, BoundedFormula.realize_imp]
    constructor
    · rintro (⟨⟨v, rfl⟩, hn⟩ | ⟨v, rfl, hv⟩)
      · exact ⟨v, rfl, fun h => absurd ⟨v, rfl, h⟩ hn⟩
      · exact ⟨v, rfl, fun _ => hv⟩
    · rintro ⟨v, rfl, hv⟩
      by_cases h : φ.Realize default v
      · exact Or.inr ⟨v, rfl, hv h⟩
      · refine Or.inl ⟨⟨v, rfl⟩, ?_⟩
        rintro ⟨w, hw, hw'⟩
        rw [ofFn_inj_comp hR.inj hw] at h
        exact h hw'
  | @all n φ ih =>
    intro hmax t
    simp only [maxAr] at hmax
    simp only [tr, Tm.toRA, mem_eval_const, mem_eval_selEq, mem_eval_selConst, mem_eval_proj, mem_eval_prod, mem_eval_union, mem_eval_diff, Finset.mem_sdiff, Finset.mem_image, hun,
      ih hmax, BoundedFormula.realize_all]
    constructor
    · rintro ⟨⟨v, rfl⟩, hn⟩
      refine ⟨v, rfl, fun x => ?_⟩
      by_contra hx
      apply hn
      refine ⟨List.ofFn (fun i => e (Fin.snoc (α := fun _ => M) v x i)), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
      · rintro ⟨w, hw, hw'⟩
        rw [← ofFn_inj_comp hR.inj hw] at hw'
        exact hx hw'
      · have := map_range_getD_ofFn (fun i => e (Fin.snoc (α := fun _ => M) v x i)) n (Nat.le_succ n) []
        simp only [List.append_nil] at this
        rw [this]
        congr 1
        funext i
        have : (Fin.castLE (Nat.le_succ n) i : Fin (n + 1)) = i.castSucc := rfl
        rw [this, Fin.snoc_castSucc]
    · rintro ⟨v, rfl, hv⟩
      refine ⟨⟨v, rfl⟩, ?_⟩
      rintro ⟨s, ⟨⟨w, rfl⟩, hn⟩, hs⟩
      have := map_range_getD_ofFn (fun i => e (w i)) n (Nat.le_succ n) []
      simp only [List.append_nil] at this
      rw [this] at hs
      have hwv : (fun i : Fin n => w (Fin.castLE (Nat.le_succ n) i)) = v :=
        ofFn_inj_comp hR.inj hs
      apply hn
      refine ⟨w, rfl, ?_⟩
      have hw : w = Fin.snoc v (w (Fin.last n)) := by
        rw [← hwv]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · rw [Fin.snoc_castSucc]
          rfl
      rw [hw]
      exact hv _

end Correct

end MAProof
