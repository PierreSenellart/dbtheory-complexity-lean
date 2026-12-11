import Problem

/-!
# Translating first-order formulas into relational algebra

The classical translation of a first-order formula into an RA expression under active-domain
semantics, the domain being the unary database relation `R₀`. Atoms are translated into
expressions given as parameters: database predicates, or *holes* filled later.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Proof

open Problem FirstOrder Language Structure

/-- RA expressions with holes. -/
inductive HExpr (H : Type) : Type
  | db (r : ℕ)
  | ext (l : ℕ)
  | const (a : List ℕ)
  | union (e₁ e₂ : HExpr H)
  | diff (e₁ e₂ : HExpr H)
  | prod (e₁ e₂ : HExpr H)
  | select (i j : ℕ) (e : HExpr H)
  | proj (s : List ℕ) (e : HExpr H)
  | hole (h : H)

/-- Filling the holes. -/
def HExpr.fill {H : Type} (f : H → Expr) : HExpr H → Expr
  | .db r => .db r
  | .ext l => .ext l
  | .const a => .const a
  | .union e₁ e₂ => .union (e₁.fill f) (e₂.fill f)
  | .diff e₁ e₂ => .diff (e₁.fill f) (e₂.fill f)
  | .prod e₁ e₂ => .prod (e₁.fill f) (e₂.fill f)
  | .select i j e => .select i j (e.fill f)
  | .proj s e => .proj s (e.fill f)
  | .hole h => f h

section Trans

variable {L' : FirstOrder.Language.{0, 0}} {H : Type} (kind : ∀ {k : ℕ}, L'.Relations k → H ⊕ ℕ)

/-- `R₀ⁿ`, the `n`-th power of the active domain. -/
def Un : ℕ → HExpr H
  | 0 => .const []
  | n + 1 => .prod (Un n) (.db 0)

/-- The position of a variable term. -/
def tpos {n : ℕ} : L'.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inr i) => i.1 + 1
  | _ => 0

/-- The expression of an atom. -/
def atomH {k : ℕ} (R : L'.Relations k) : HExpr H :=
  match kind R with
  | .inl h => .hole h
  | .inr r => .db r

/-- A sequence of selections. -/
def sels (E : HExpr H) : List (ℕ × ℕ) → HExpr H
  | [] => E
  | p :: l => .select p.1 p.2 (sels E l)

/-- **The translation** of a bounded formula with `n` bound variables into an expression of
arity `n`. -/
def trans : {n : ℕ} → L'.BoundedFormula Empty n → HExpr H
  | n, .falsum => .diff (Un n) (Un n)
  | n, .equal t₁ t₂ => .select (tpos t₁) (tpos t₂) (Un n)
  | n, .rel (l := k) R ts => .proj (List.range' (k + 1) n)
      (sels (.prod (atomH kind R) (Un n))
        ((List.finRange k).map fun j => (j.1 + 1, k + tpos (ts j))))
  | n, .imp f₁ f₂ => .diff (Un n) (.diff (trans f₁) (trans f₂))
  | n, .all f => .diff (Un n) (.proj (List.range' 1 n) (.diff (Un (n + 1)) (trans f)))

end Trans

/-! ## Semantics -/

section Sem

variable {H : Type} (f : H → Expr) (lam : ℕ → Set (List ℕ)) (D : List (List (List ℕ)))
  {M : Type} (e : M → ℕ)

theorem sem_Un (hrange : ∀ v, [v] ∈ D.getD 0 [] ↔ v ∈ Set.range e)
    (hD0 : ∀ t ∈ D.getD 0 [], t.length = 1) :
    ∀ (n : ℕ) (l : List ℕ), l ∈ ((Un n : HExpr H).fill f).sem lam D ↔
      ∃ xs : Fin n → M, l = List.ofFn (e ∘ xs) := by
  intro n
  induction n with
  | zero =>
    intro l
    simp only [Un, HExpr.fill, Expr.sem, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, rfl⟩
    · rintro ⟨xs, rfl⟩; rfl
  | succ n ih =>
    intro l
    simp only [Un, HExpr.fill, Expr.sem, Set.mem_setOf_eq]
    constructor
    · rintro ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      obtain ⟨ys, rfl⟩ := (ih t₁).mp ht₁
      have hl := hD0 t₂ ht₂
      obtain ⟨v, rfl⟩ : ∃ v, t₂ = [v] := by
        match t₂, hl with
        | [v], _ => exact ⟨v, rfl⟩
      obtain ⟨a, rfl⟩ := (hrange v).mp ht₂
      refine ⟨Fin.snoc ys a, ?_⟩
      rw [List.ofFn_succ']
      simp [Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last]
    · rintro ⟨xs, rfl⟩
      refine ⟨List.ofFn (e ∘ Fin.init xs), (ih _).mpr ⟨_, rfl⟩, [e (xs (Fin.last n))],
        (hrange _).mpr ⟨_, rfl⟩, ?_⟩
      rw [List.ofFn_succ']
      simp [Function.comp_def, Fin.init]

theorem length_of_mem_Un (hrange : ∀ v, [v] ∈ D.getD 0 [] ↔ v ∈ Set.range e)
    (hD0 : ∀ t ∈ D.getD 0 [], t.length = 1) {n : ℕ} {l : List ℕ}
    (h : l ∈ ((Un n : HExpr H).fill f).sem lam D) : l.length = n := by
  obtain ⟨xs, rfl⟩ := (sem_Un f lam D e hrange hD0 n l).mp h
  simp

theorem sem_sels (E : HExpr H) :
    ∀ (ps : List (ℕ × ℕ)) (u : List ℕ), u ∈ ((sels E ps).fill f).sem lam D ↔
      u ∈ (E.fill f).sem lam D ∧ ∀ p ∈ ps, u.getD (p.1 - 1) 0 = u.getD (p.2 - 1) 0 := by
  intro ps
  induction ps with
  | nil => intro u; simp [sels]
  | cons p ps ih =>
    intro u
    simp only [sels, HExpr.fill, Expr.sem, Set.mem_setOf_eq, ih, List.mem_cons, forall_eq_or_imp]
    tauto

theorem map_range'_getD (c w : List ℕ) {k n : ℕ} (hc : c.length = k) (hw : w.length = n) :
    (List.range' (k + 1) n).map (fun p => (c ++ w).getD (p - 1) 0) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range', List.getD_eq_getElem?_getD]
    have : k + 1 + 1 * i - 1 = c.length + i := by omega
    rw [this, List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem h₂]

theorem map_range'_one (w : List ℕ) {n : ℕ} (hw : w.length = n + 1) :
    (List.range' 1 n).map (fun p => w.getD (p - 1) 0) = w.take n := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range', List.getD_eq_getElem?_getD,
      List.getElem_take]
    have : 1 + 1 * i - 1 = i := by omega
    rw [this, List.getElem?_eq_getElem (by simp at h₁; omega)]
    rfl

theorem getD_ofFn {n : ℕ} (g : Fin n → ℕ) (i : Fin n) : (List.ofFn g).getD i.1 0 = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.2]

theorem take_ofFn_succ {n : ℕ} (g : Fin (n + 1) → ℕ) :
    (List.ofFn g).take n = List.ofFn (fun i => g i.castSucc) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.take_append_of_le_length (by simp)]
  simp

theorem ofFn_comp_inj (he : Function.Injective e) {n : ℕ} (xs ys : Fin n → M) :
    List.ofFn (e ∘ xs) = List.ofFn (e ∘ ys) ↔ xs = ys := by
  rw [List.ofFn_inj]
  exact ⟨fun h => he.comp_left h, fun h => h ▸ rfl⟩

variable {L' : FirstOrder.Language.{0, 0}} [L'.Structure M] (kind : ∀ {k : ℕ}, L'.Relations k → H ⊕ ℕ)

omit [L'.Structure M] in
theorem tpos_var {n : ℕ} (t : L'.Term (Empty ⊕ Fin n)) (hfun : ∀ k, IsEmpty (L'.Functions k)) :
    ∃ i : Fin n, t = .var (.inr i) := by
  cases t with
  | var x =>
    cases x with
    | inl a => exact a.elim
    | inr i => exact ⟨i, rfl⟩
  | func g ts => exact ((hfun _).false g).elim

/-- **Correctness of the translation.** -/
theorem sem_trans (hfun : ∀ k, IsEmpty (L'.Functions k)) (he : Function.Injective e)
    (hrange : ∀ v, [v] ∈ D.getD 0 [] ↔ v ∈ Set.range e)
    (hD0 : ∀ t ∈ D.getD 0 [], t.length = 1)
    (hlen : ∀ (k : ℕ) (R : L'.Relations k) (c : List ℕ),
      c ∈ ((atomH kind R).fill f).sem lam D → c.length = k)
    (hrel : ∀ (k : ℕ) (R : L'.Relations k) (xs : Fin k → M),
      List.ofFn (e ∘ xs) ∈ ((atomH kind R).fill f).sem lam D ↔ RelMap R xs)
    (v : Empty → M) :
    ∀ {n : ℕ} (ψ : L'.BoundedFormula Empty n) (l : List ℕ),
      l ∈ ((trans kind ψ).fill f).sem lam D ↔
        ∃ xs : Fin n → M, l = List.ofFn (e ∘ xs) ∧ ψ.Realize v xs := by
  have : IsEmpty (L'.Functions 0) := hfun 0
  have hU := sem_Un f lam D e hrange hD0
  intro n ψ
  induction ψ with
  | falsum =>
    intro l
    simp only [trans, HExpr.fill, Expr.sem, Set.mem_diff, and_not_self, false_iff, not_exists,
      BoundedFormula.Realize, and_false, not_false_eq_true, implies_true]
  | equal t₁ t₂ =>
    intro l
    obtain ⟨i₁, rfl⟩ := tpos_var t₁ hfun
    obtain ⟨i₂, rfl⟩ := tpos_var t₂ hfun
    simp only [trans, HExpr.fill, Expr.sem, Set.mem_setOf_eq, hU, tpos, Nat.add_sub_cancel,
      BoundedFormula.Realize, Term.realize, Sum.elim_inr]
    constructor
    · rintro ⟨⟨xs, rfl⟩, h⟩
      rw [getD_ofFn, getD_ofFn] at h
      exact ⟨xs, rfl, he h⟩
    · rintro ⟨xs, rfl, h⟩
      refine ⟨⟨xs, rfl⟩, ?_⟩
      rw [getD_ofFn, getD_ofFn]
      simp [h]
  | rel R ts =>
    rename_i n' k
    intro l
    have hidx : ∀ j, ∃ i : Fin n', ts j = .var (.inr i) := fun j => tpos_var (ts j) hfun
    choose idx hidx using hidx
    have htp : ∀ j, tpos (ts j) = (idx j).1 + 1 := fun j => by rw [hidx j]; rfl
    have hreal : ∀ (xs : Fin n' → M) j, (ts j).realize (Sum.elim v xs) = xs (idx j) :=
      fun xs j => by rw [hidx j]; rfl
    simp only [trans, HExpr.fill, Expr.sem, Set.mem_setOf_eq, sem_sels, List.mem_map,
      List.mem_finRange, true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff,
      BoundedFormula.realize_rel, hreal]
    constructor
    · rintro ⟨u, ⟨⟨c, hc, w, hw, rfl⟩, hsel⟩, rfl⟩
      have hcl := hlen _ R c hc
      obtain ⟨xs, rfl⟩ := (hU n' w).mp hw
      rw [map_range'_getD c _ hcl (by simp)]
      refine ⟨xs, rfl, ?_⟩
      have hceq : c = List.ofFn (e ∘ fun j => xs (idx j)) := by
        apply List.ext_getElem
        · simp [hcl]
        · intro j h₁ h₂
          have := hsel ⟨j, by omega⟩
          simp only [htp] at this
          rw [Nat.add_sub_cancel, show k + ((idx ⟨j, by omega⟩).1 + 1) - 1 =
            c.length + (idx ⟨j, by omega⟩).1 by omega] at this
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left h₁, List.getElem?_append_right (by omega),
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem h₁] at this
          simp only [Option.getD_some] at this
          rw [this]
          simp
      change RelMap R (fun i => (ts i).realize (Sum.elim v xs))
      simp only [hreal]
      rw [← hrel, ← hceq]
      exact hc
    · rintro ⟨xs, rfl, hR⟩
      change RelMap R (fun i => (ts i).realize (Sum.elim v xs)) at hR
      simp only [hreal] at hR
      refine ⟨List.ofFn (e ∘ fun j => xs (idx j)) ++ List.ofFn (e ∘ xs),
        ⟨⟨_, (hrel _ R _).mpr hR, _, (hU n' _).mpr ⟨xs, rfl⟩, rfl⟩, fun j => ?_⟩,
        (map_range'_getD _ _ (by simp) (by simp)).symm⟩
      rw [htp, Nat.add_sub_cancel, show k + ((idx j).1 + 1) - 1 = k + (idx j).1 by omega,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
      simp
  | imp f₁ f₂ ih₁ ih₂ =>
    intro l
    simp only [trans, HExpr.fill, Expr.sem, Set.mem_diff, ih₁, ih₂, hU,
      BoundedFormula.realize_imp]
    constructor
    · rintro ⟨⟨xs, rfl⟩, h⟩
      refine ⟨xs, rfl, fun h₁ => ?_⟩
      by_contra h₂
      exact h ⟨⟨xs, rfl, h₁⟩, fun ⟨ys, hys, h₂'⟩ => h₂ (by
        rw [List.ofFn_inj] at hys
        have := he.comp_left hys
        rw [this]; exact h₂')⟩
    · rintro ⟨xs, rfl, h⟩
      refine ⟨⟨xs, rfl⟩, fun ⟨⟨ys, hys, h₁⟩, h₂⟩ => h₂ ⟨xs, rfl, h ?_⟩⟩
      rw [List.ofFn_inj] at hys
      have := he.comp_left hys
      rw [this]; exact h₁
  | all f ih =>
    rename_i n'
    intro l
    simp only [trans, HExpr.fill, Expr.sem, Set.mem_diff, Set.mem_setOf_eq, hU,
      BoundedFormula.realize_all]
    constructor
    · rintro ⟨⟨xs, rfl⟩, h⟩
      refine ⟨xs, rfl, fun a => ?_⟩
      by_contra ha
      refine h ⟨List.ofFn (e ∘ Fin.snoc xs a), ⟨⟨_, rfl⟩, fun hin => ?_⟩, ?_⟩
      · obtain ⟨ys, hys, hr⟩ := (ih _).mp hin
        rw [ofFn_comp_inj e he] at hys
        exact ha (hys ▸ hr)
      · rw [map_range'_one _ (by simp), take_ofFn_succ]
        simp [Function.comp_def]
    · rintro ⟨xs, rfl, h⟩
      refine ⟨⟨xs, rfl⟩, ?_⟩
      rintro ⟨u, ⟨⟨ys, rfl⟩, hu⟩, heq⟩
      rw [map_range'_one _ (by simp), take_ofFn_succ] at heq
      have hx : xs = Fin.init ys := by
        have := (ofFn_comp_inj e he xs (Fin.init ys)).mp (by rw [heq]; rfl)
        exact this
      subst hx
      apply hu
      refine (ih _).mpr ⟨ys, rfl, ?_⟩
      have := h (ys (Fin.last n'))
      rwa [Fin.snoc_init_self] at this

end Sem

/-! ## Arity -/

section Arity

variable {H : Type} (f : H → Expr) (x : Instance)

theorem arity_Un (h0 : x.dbSchema[0]? = some 1) :
    ∀ n, ((Un n : HExpr H).fill f).arity x = some n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [Un, HExpr.fill, Expr.arity, ih, h0]

theorem arity_sels (E : HExpr H) (m : ℕ) (hE : (E.fill f).arity x = some m) :
    ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ m) →
      ((sels E ps).fill f).arity x = some m := by
  intro ps
  induction ps with
  | nil => intro _; exact hE
  | cons p ps ih =>
    intro h
    simp only [sels, HExpr.fill, Expr.arity]
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [if_pos (h p List.mem_cons_self)]

variable {L' : FirstOrder.Language.{0, 0}} (kind : ∀ {k : ℕ}, L'.Relations k → H ⊕ ℕ)

theorem arity_trans (hfun : ∀ k, IsEmpty (L'.Functions k)) (h0 : x.dbSchema[0]? = some 1)
    (hat : ∀ (k : ℕ) (R : L'.Relations k), ((atomH kind R).fill f).arity x = some k) :
    ∀ {n : ℕ} (ψ : L'.BoundedFormula Empty n), ((trans kind ψ).fill f).arity x = some n := by
  have hU := arity_Un f x h0
  intro n ψ
  induction ψ with
  | falsum => simp [trans, HExpr.fill, Expr.arity, hU]
  | equal t₁ t₂ =>
    rename_i n'
    obtain ⟨i₁, rfl⟩ := tpos_var t₁ hfun
    obtain ⟨i₂, rfl⟩ := tpos_var t₂ hfun
    simp only [trans, HExpr.fill, Expr.arity, hU, tpos, Option.bind_eq_bind, Option.bind_some]
    rw [if_pos ⟨by omega, by omega, by omega, by omega⟩]
  | rel R ts =>
    rename_i n' k
    simp only [trans, HExpr.fill, Expr.arity]
    rw [arity_sels f x _ (k + n') (by simp [HExpr.fill, Expr.arity, hat, hU])]
    · simp only [Option.bind_eq_bind, Option.bind_some, List.length_range']
      rw [if_pos]
      intro p hp
      simp only [List.mem_range'] at hp
      omega
    · intro p hp
      simp only [List.mem_map, List.mem_finRange, true_and] at hp
      obtain ⟨j, rfl⟩ := hp
      obtain ⟨i, hi⟩ := tpos_var (ts j) hfun
      simp only [hi, tpos]
      omega
  | imp f₁ f₂ ih₁ ih₂ => simp [trans, HExpr.fill, Expr.arity, hU, ih₁, ih₂]
  | all f ih =>
    rename_i n'
    simp only [trans, HExpr.fill, Expr.arity, hU, ih, Option.bind_eq_bind, Option.bind_some,
      if_true, List.length_range']
    rw [if_pos]
    · simp
    · intro p hp
      simp only [List.mem_range'] at hp
      omega

end Arity

end Proof
