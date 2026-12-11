import Spec

/-!
# Relational algebra toolkit: powers of the domain and the translation of first-order logic

The relation with name `0` plays the role of the active domain `U`. We translate first-order
formulas of a relational language into RA expressions (Codd's theorem), relative to `U`.
-/

namespace Proof

open Problem FirstOrder FirstOrder.Language

/-- `U^n`, as a right-growing product `((() × U) × U) …`. -/
def Upow : ℕ → Expr
  | 0 => .const []
  | n + 1 => .prod (Upow n) (.db 0)

/-- An empty expression of arity `k`. -/
def emp (k : ℕ) : Expr := .diff (Upow k) (Upow k)

/-- The positions `1, …, n`. -/
def posList (n : ℕ) : List ℕ := (List.range n).map (· + 1)

/-- A sequence of selections. -/
def selAll (ps : List (ℕ × ℕ)) (e : Expr) : Expr := ps.foldr (fun p acc => .select p.1 p.2 acc) e

section Eval

variable (lam D : ℕ → Set Tuple)

@[simp] theorem eval_db (R : ℕ) : eval lam D (.db R) = D R := rfl
@[simp] theorem eval_const (α : Tuple) : eval lam D (.const α) = {α} := rfl
@[simp] theorem mem_eval_union (e₁ e₂ : Expr) (t : Tuple) :
    t ∈ eval lam D (.union e₁ e₂) ↔ t ∈ eval lam D e₁ ∨ t ∈ eval lam D e₂ := Iff.rfl
@[simp] theorem mem_eval_diff (e₁ e₂ : Expr) (t : Tuple) :
    t ∈ eval lam D (.diff e₁ e₂) ↔ t ∈ eval lam D e₁ ∧ t ∉ eval lam D e₂ := Iff.rfl
@[simp] theorem mem_eval_prod (e₁ e₂ : Expr) (t : Tuple) :
    t ∈ eval lam D (.prod e₁ e₂) ↔ ∃ t₁ ∈ eval lam D e₁, ∃ t₂ ∈ eval lam D e₂, t = t₁ ++ t₂ :=
  Iff.rfl
@[simp] theorem mem_eval_select (i j : ℕ) (e : Expr) (t : Tuple) :
    t ∈ eval lam D (.select i j e) ↔ t ∈ eval lam D e ∧ t[i - 1]? = t[j - 1]? := Iff.rfl
@[simp] theorem mem_eval_proj (s : List ℕ) (e : Expr) (t : Tuple) :
    t ∈ eval lam D (.proj s e) ↔ ∃ u ∈ eval lam D e, t = s.map (fun k => u.getD (k - 1) 0) :=
  Iff.rfl

theorem mem_eval_selAll (ps : List (ℕ × ℕ)) (e : Expr) (t : Tuple) :
    t ∈ eval lam D (selAll ps e) ↔ t ∈ eval lam D e ∧ ∀ p ∈ ps, t[p.1 - 1]? = t[p.2 - 1]? := by
  induction ps with
  | nil => simp [selAll]
  | cons p ps ih =>
    simp only [selAll, List.foldr_cons] at ih ⊢
    rw [mem_eval_select, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem eval_emp (k : ℕ) : eval lam D (emp k) = ∅ := by
  ext t; simp [emp]

end Eval

theorem posList_map_ofFn_append {n : ℕ} (v : Fin n → ℕ) (w : List ℕ) :
    (posList n).map (fun k => (List.ofFn v ++ w).getD (k - 1) 0) = List.ofFn v := by
  apply List.ext_getElem
  · simp [posList]
  · intro i h1 h2
    simp only [posList, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
      Nat.add_sub_cancel, List.getElem_ofFn]
    simp only [List.length_ofFn] at h2
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp

/-! ## The domain and its powers -/

section Domain

variable (D : ℕ → Set Tuple)

/-- The domain: values `v` with `[v] ∈ D 0`. -/
abbrev Dom : Type := {v : ℕ // [v] ∈ D 0}

variable {D}

/-- The list of values of an assignment. -/
def vals {n : ℕ} (xs : Fin n → Dom D) : Tuple := List.ofFn fun i => (xs i).1

theorem vals_injective {n : ℕ} : Function.Injective (vals (D := D) (n := n)) := by
  intro xs ys h
  funext i
  have := congrArg (fun l : List ℕ => l[(i : ℕ)]?) h
  simp only [vals, List.getElem?_ofFn] at this
  simp only [i.2, ↓reduceDIte, Option.some.injEq] at this
  exact Subtype.ext (by simpa using this)

@[simp] theorem length_vals {n : ℕ} (xs : Fin n → Dom D) : (vals xs).length = n := by simp [vals]

theorem vals_snoc {n : ℕ} (xs : Fin n → Dom D) (a : Dom D) :
    vals (Fin.snoc xs a : Fin (n + 1) → Dom D) = vals xs ++ [a.1] := by
  simp only [vals, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

theorem posList_map_vals_append {n : ℕ} (xs : Fin n → Dom D) (w : List ℕ) :
    (posList n).map (fun k => (vals xs ++ w).getD (k - 1) 0) = vals xs :=
  posList_map_ofFn_append _ _

theorem getElem?_vals {n : ℕ} (xs : Fin n → Dom D) (i : Fin n) : (vals xs)[(i : ℕ)]? = some (xs i).1 := by
  simp [vals]

variable (lam : ℕ → Set Tuple)

theorem mem_eval_Upow (h0 : ∀ t ∈ D 0, ∃ v, t = [v]) (n : ℕ) (t : Tuple) :
    t ∈ eval lam D (Upow n) ↔ ∃ xs : Fin n → Dom D, t = vals xs := by
  induction n generalizing t with
  | zero =>
    simp only [Upow, eval_const, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨Fin.elim0, by simp [h, vals]⟩, fun ⟨xs, h⟩ => by simp [h, vals]⟩
  | succ n ih =>
    simp only [Upow, mem_eval_prod, eval_db, ih]
    constructor
    · rintro ⟨t₁, ⟨xs, rfl⟩, t₂, h₂, rfl⟩
      obtain ⟨v, rfl⟩ := h0 t₂ h₂
      exact ⟨Fin.snoc xs ⟨v, h₂⟩, by rw [vals_snoc]⟩
    · rintro ⟨xs, rfl⟩
      refine ⟨vals (fun i => xs i.castSucc), ⟨_, rfl⟩, [(xs (Fin.last n)).1], (xs (Fin.last n)).2, ?_⟩
      simp only [vals, List.ofFn_succ', List.concat_eq_append]

end Domain

/-! ## Codd's translation -/

section Codd

variable {L' : FirstOrder.Language.{0, 0}} [L'.IsRelational] (nm : ∀ {l : ℕ}, L'.Relations l → ℕ)

/-- The index of a variable term. -/
def termIdx {n : ℕ} : L'.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i
  | .func _ _ => 0

theorem term_cases {n : ℕ} (t : L'.Term (Empty ⊕ Fin n)) : ∃ i : Fin n, t = .var (Sum.inr i) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact isEmptyElim f

theorem termIdx_var {n : ℕ} (i : Fin n) : termIdx (L' := L') (.var (Sum.inr i)) = i := rfl

theorem termIdx_lt {n : ℕ} (t : L'.Term (Empty ⊕ Fin n)) : termIdx t < n := by
  obtain ⟨i, rfl⟩ := term_cases t
  exact i.2

/-- The translation of a formula with `n` free (bound) variables into an `n`-ary RA expression. -/
def trans : {n : ℕ} → L'.BoundedFormula Empty n → Expr
  | n, .falsum => emp n
  | n, .equal t₁ t₂ => .select (termIdx t₁ + 1) (termIdx t₂ + 1) (Upow n)
  | n, .rel (l := l) R ts =>
    .proj (posList n) (selAll ((List.finRange l).map fun p : Fin l => (n + (p : ℕ) + 1, termIdx (ts p) + 1))
      (.prod (Upow n) (.db (nm R))))
  | n, .imp f g => .union (.diff (Upow n) (trans f)) (trans g)
  | n, .all f => .diff (Upow n) (.proj (posList n) (.diff (Upow (n + 1)) (trans f)))

/-- The relation symbols occurring in a formula. -/
def symsOf : {n : ℕ} → L'.BoundedFormula Empty n → List (Σ l, L'.Relations l)
  | _, .falsum => []
  | _, .equal _ _ => []
  | _, .rel (l := l) R _ => [⟨l, R⟩]
  | _, .imp f g => symsOf f ++ symsOf g
  | _, .all f => symsOf f

variable {D : ℕ → Set Tuple} (lam : ℕ → Set Tuple) [L'.Structure (Dom D)]

theorem realize_term {n : ℕ} (t : L'.Term (Empty ⊕ Fin n)) (xs : Fin n → Dom D) :
    t.realize (Sum.elim (Empty.elim : Empty → Dom D) xs) = xs ⟨termIdx t, termIdx_lt t⟩ := by
  obtain ⟨i, rfl⟩ := term_cases t
  rfl

theorem getElem?_vals_term {n : ℕ} (t : L'.Term (Empty ⊕ Fin n)) (xs : Fin n → Dom D) :
    (vals xs)[termIdx t]? = some (xs ⟨termIdx t, termIdx_lt t⟩).1 :=
  getElem?_vals xs ⟨termIdx t, termIdx_lt t⟩

/-- **Codd's translation is correct**, relative to the domain `D 0`. -/
theorem mem_eval_trans (h0 : ∀ t ∈ D 0, ∃ v, t = [v]) :
    ∀ {n : ℕ} (f : L'.BoundedFormula Empty n),
    (∀ l (R : L'.Relations l), ⟨l, R⟩ ∈ symsOf f →
      (∀ t ∈ D (nm R), t.length = l) ∧
      ∀ xs : Fin l → Dom D, vals xs ∈ D (nm R) ↔ Structure.RelMap R xs) →
    ∀ t : Tuple, t ∈ eval lam D (trans nm f) ↔
      ∃ xs : Fin n → Dom D, t = vals xs ∧ f.Realize Empty.elim xs
  | n, .falsum, _, t => by
    simp [trans, eval_emp, BoundedFormula.Realize]
  | n, .equal t₁ t₂, _, t => by
    simp only [trans, mem_eval_select, mem_eval_Upow lam h0, Nat.add_sub_cancel]
    constructor
    · rintro ⟨⟨xs, rfl⟩, h⟩
      refine ⟨xs, rfl, ?_⟩
      rw [getElem?_vals_term, getElem?_vals_term, Option.some.injEq] at h
      simp only [BoundedFormula.Realize, realize_term]
      exact Subtype.ext h
    · rintro ⟨xs, rfl, h⟩
      refine ⟨⟨xs, rfl⟩, ?_⟩
      simp only [BoundedFormula.Realize, realize_term] at h
      rw [getElem?_vals_term, getElem?_vals_term, h]
  | n, .rel (l := l) R ts, hR, t => by
    obtain ⟨hlen, hrel⟩ := hR l R (by simp [symsOf])
    simp only [trans, mem_eval_proj, mem_eval_selAll, mem_eval_prod, mem_eval_Upow lam h0, eval_db,
      List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨u, ⟨⟨_, ⟨xs, rfl⟩, w, hw, rfl⟩, hsel⟩, rfl⟩
      have hwl := hlen w hw
      have hwv : w = vals (fun p : Fin l => xs ⟨termIdx (ts p), termIdx_lt _⟩) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < l
        · have := hsel ⟨i, hi⟩
          simp only [Nat.add_sub_cancel] at this
          rw [show n + i = (vals xs).length + i by simp,
            List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp; exact termIdx_lt _), getElem?_vals_term] at this
          rw [this]
          exact (getElem?_vals (fun p : Fin l => xs ⟨termIdx (ts p), termIdx_lt _⟩) ⟨i, hi⟩).symm
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      refine ⟨xs, ?_, ?_⟩
      · exact posList_map_vals_append _ _
      · simp only [BoundedFormula.Realize, realize_term]
        exact (hrel _).mp (hwv ▸ hw)
    · rintro ⟨xs, rfl, hx⟩
      simp only [BoundedFormula.Realize, realize_term] at hx
      refine ⟨vals xs ++ vals (fun p : Fin l => xs ⟨termIdx (ts p), termIdx_lt _⟩),
        ⟨⟨_, ⟨xs, rfl⟩, _, (hrel _).mpr hx, rfl⟩, fun p => ?_⟩, ?_⟩
      · simp only [Nat.add_sub_cancel]
        rw [show n + (p : ℕ) = (vals xs).length + p by simp,
          List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp; exact termIdx_lt _), getElem?_vals_term]
        exact getElem?_vals _ p
      · exact (posList_map_vals_append _ _).symm
  | n, .imp f g, hR, t => by
    have hf := mem_eval_trans h0 f (fun l R h => hR l R (by simp [symsOf, h]))
    have hg := mem_eval_trans h0 g (fun l R h => hR l R (by simp [symsOf, h]))
    simp only [trans, mem_eval_union, mem_eval_diff, mem_eval_Upow lam h0, hf, hg]
    constructor
    · rintro (⟨⟨xs, rfl⟩, hn⟩ | ⟨xs, rfl, hx⟩)
      · refine ⟨xs, rfl, fun hx => (hn ⟨xs, rfl, hx⟩).elim⟩
      · exact ⟨xs, rfl, fun _ => hx⟩
    · rintro ⟨xs, rfl, hx⟩
      by_cases hfx : f.Realize Empty.elim xs
      · exact Or.inr ⟨xs, rfl, hx hfx⟩
      · refine Or.inl ⟨⟨xs, rfl⟩, ?_⟩
        rintro ⟨ys, hys, hy⟩
        rw [vals_injective hys] at hfx
        exact hfx hy
  | n, .all f, hR, t => by
    have hf := mem_eval_trans h0 f (fun l R h => hR l R (by simp [symsOf, h]))
    simp only [trans, mem_eval_diff, mem_eval_proj, mem_eval_Upow lam h0, hf]
    constructor
    · rintro ⟨⟨xs, rfl⟩, hn⟩
      refine ⟨xs, rfl, ?_⟩
      simp only [BoundedFormula.realize_all]
      intro a
      by_contra ha
      apply hn
      refine ⟨vals (Fin.snoc xs a : Fin (n + 1) → Dom D), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
      · rintro ⟨ys, hys, hy⟩
        rw [vals_injective hys] at ha
        exact ha hy
      · rw [vals_snoc]; exact (posList_map_vals_append _ _).symm
    · rintro ⟨xs, rfl, hx⟩
      refine ⟨⟨xs, rfl⟩, ?_⟩
      rintro ⟨u, ⟨⟨ys, rfl⟩, hn⟩, hu⟩
      apply hn
      refine ⟨ys, rfl, ?_⟩
      have hys : ys = Fin.snoc (fun i => ys i.castSucc) (ys (Fin.last n)) :=
        (Fin.snoc_init_self ys).symm
      have hxs : xs = fun i => ys i.castSucc := by
        apply vals_injective
        rw [hu, hys, vals_snoc, posList_map_vals_append]
        congr 1
        funext i
        simp
      rw [hys]
      simp only [BoundedFormula.realize_all] at hx
      rw [hxs] at hx
      exact hx _

end Codd

end Proof
