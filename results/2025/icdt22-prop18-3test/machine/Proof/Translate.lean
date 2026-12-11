import Problem
import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Binary

/-!
# From first-order formulas over one binary relation to RA expressions

`tr n φ` is an RA expression of arity `n`, over the database schema with a binary relation
`R₀` and a unary relation `R₁` (the domain), and without external predicates. Under active
domain semantics (the domain being the values of `R₁`), its output is the set of `n`-tuples
satisfying `φ`. Hence `tr n φ` is nonempty on some database iff `φ` is finitely satisfiable.
-/

namespace Proof

open Problem Cslib.Logic.FO RawFormula

/-! ## The translation -/

/-- `U^n`, where `U = π₁(R₁)` is the domain. -/
def Dom : ℕ → Expr
  | 0 => .const []
  | n + 1 => .prod (.proj [1] (.db 1)) (Dom n)

/-- An empty expression of arity `n`. -/
def emptyE (n : ℕ) : Expr := .diff (Dom n) (Dom n)

/-- `{t ∈ U^n | (t_x, t_y) ∈ R₀}` (`0`-based variables `x`, `y`). -/
def relE (n x y : ℕ) : Expr :=
  .proj ((List.range n).map (· + 1))
    (.select (x + 1) (n + 1) (.select (y + 1) (n + 2) (.prod (Dom n) (.db 0))))

/-- The selections identifying the `i`-th components of both factors of a product of two
expressions of arity `n`, except for `i = x` (replaced by the trivial selection `σ_{1=1}`). -/
def selPairs (n x : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun i => if i = x then (1, 1) else (i + 1, n + i + 1)

/-- A chain of selections. -/
def selChain (L : List (ℕ × ℕ)) (e : Expr) : Expr :=
  L.foldr (fun p e => .select p.1 p.2 e) e

/-- `{t ∈ U^n | ∃ u ∈ e, u and t agree outside x}`. -/
def exE (n x : ℕ) (e : Expr) : Expr :=
  .proj ((List.range n).map (· + n + 1)) (selChain (selPairs n x) (.prod e (Dom n)))

/-- The translation of a formula with variables `< n`. -/
def tr (n : ℕ) : RawFormula → Expr
  | .falsum => emptyE n
  | .equal x y => .select (x + 1) (y + 1) (Dom n)
  | .rel r as => if r = 0 ∧ as.length = 2 then relE n (as.getD 0 0) (as.getD 1 0) else emptyE n
  | .imp φ ψ => .union (.diff (Dom n) (tr n φ)) (tr n ψ)
  | .all x φ => .diff (Dom n) (exE n x (.diff (Dom n) (tr n φ)))

/-! ## Semantics -/

section Sem

variable (lam : ℕ → Set (List ℕ)) (D : List (List (List ℕ)))

/-- The domain: first components of the tuples of `R₁`. -/
def U : Set ℕ := {a | ∃ p ∈ D.getD 1 [], p.getD 0 0 = a}

theorem mem_dom (n : ℕ) (t : List ℕ) :
    t ∈ (Dom n).sem lam D ↔ t.length = n ∧ ∀ a ∈ t, a ∈ U D := by
  induction n generalizing t with
  | zero =>
    simp only [Dom, Expr.sem, Set.mem_singleton_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    simp only [Dom, Expr.sem, Set.mem_ofPred_eq, ih]
    constructor
    · rintro ⟨t₁, ⟨u, hu, rfl⟩, t₂, ⟨h2, h2'⟩, rfl⟩
      refine ⟨by simp [h2], ?_⟩
      intro a ha
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨u, hu, by simp⟩
      · exact h2' a ha
    · rintro ⟨hl, hU⟩
      match t, hl with
      | a :: t', hl =>
        obtain ⟨u, hu, rfl⟩ := hU a (by simp)
        refine ⟨[u.getD 0 0], ⟨u, hu, by simp⟩, t', ⟨by simpa using hl, fun b hb => hU b
          (by simp [hb])⟩, rfl⟩

theorem mem_selChain (L : List (ℕ × ℕ)) (e : Expr) (t : List ℕ) :
    t ∈ (selChain L e).sem lam D ↔
      t ∈ e.sem lam D ∧ ∀ p ∈ L, t.getD (p.1 - 1) 0 = t.getD (p.2 - 1) 0 := by
  induction L with
  | nil => simp [selChain]
  | cons p L ih =>
    simp only [selChain, List.foldr_cons] at ih ⊢
    simp only [Expr.sem, Set.mem_ofPred_eq, ih, List.mem_cons, forall_eq_or_imp]
    tauto

theorem getD_append_left' {t₁ t₂ : List ℕ} {i : ℕ} (h : i < t₁.length) :
    (t₁ ++ t₂).getD i 0 = t₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {t₁ t₂ : List ℕ} {i : ℕ} :
    (t₁ ++ t₂).getD (t₁.length + i) 0 = t₂.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_append_len {t₁ t₂ : List ℕ} :
    (t₁ ++ t₂).getD t₁.length 0 = t₂.getD 0 0 := by
  simpa using getD_append_right' (t₁ := t₁) (t₂ := t₂) (i := 0)

theorem map_range_getD (t : List ℕ) (n k : ℕ) (h : t.length = n) :
    (List.range n).map (fun i => t.getD (i + k - k) 0) = t := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem map_proj_append (t' p : List ℕ) (n k : ℕ) (h : t'.length = n) (hk : p.length = k) :
    (List.range n).map (fun i => (p ++ t').getD (i + k + 1 - 1) 0) = t' := by
  subst h hk
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_eq_getElem h2]

theorem map_proj_left (t' p : List ℕ) (n : ℕ) (h : t'.length = n) :
    (List.range n).map (fun i => (t' ++ p).getD (i + 1 - 1) 0) = t' := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]

theorem mem_relE (n x y : ℕ) (hx : x < n) (hy : y < n) (t : List ℕ) :
    t ∈ (relE n x y).sem lam D ↔
      t ∈ (Dom n).sem lam D ∧ ∃ p ∈ D.getD 0 [],
        t.getD x 0 = p.getD 0 0 ∧ t.getD y 0 = p.getD 1 0 := by
  simp only [relE, Expr.sem, Set.mem_ofPred_eq, List.map_map, Function.comp_def]
  constructor
  · rintro ⟨u, ⟨⟨⟨t', ht', p, hp, rfl⟩, h2⟩, h1⟩, rfl⟩
    have hl := ((mem_dom lam D n t').1 ht').1
    rw [map_proj_left _ _ _ hl]
    refine ⟨ht', p, hp, ?_, ?_⟩
    · have := h1
      simp only [Nat.add_sub_cancel] at this
      rw [getD_append_left' (by omega), ← hl, getD_append_len] at this
      exact this
    · have := h2
      simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega] at this
      rw [getD_append_left' (by omega), ← hl, getD_append_right' (i := 1)] at this
      exact this
  · rintro ⟨ht, p, hp, h1, h2⟩
    have hl := ((mem_dom lam D n t).1 ht).1
    refine ⟨t ++ p, ⟨⟨⟨t, ht, p, hp, rfl⟩, ?_⟩, ?_⟩, (map_proj_left _ _ _ hl).symm⟩
    · simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
      rw [getD_append_left' (by omega), ← hl, getD_append_right' (i := 1)]
      exact h2
    · simp only [Nat.add_sub_cancel]
      rw [getD_append_left' (by omega), ← hl, getD_append_len]
      exact h1

theorem relE_sub_dom (n x y : ℕ) (t : List ℕ) (h : t ∈ (relE n x y).sem lam D) :
    t ∈ (Dom n).sem lam D := by
  simp only [relE, Expr.sem, Set.mem_ofPred_eq, List.map_map, Function.comp_def] at h
  obtain ⟨u, ⟨⟨⟨t', ht', p, hp, rfl⟩, -⟩, -⟩, rfl⟩ := h
  rw [map_proj_left _ _ _ ((mem_dom lam D n t').1 ht').1]
  exact ht'

theorem selPairs_cond (n x : ℕ) (u t' : List ℕ) (hu : u.length = n) :
    (∀ p ∈ selPairs n x, (u ++ t').getD (p.1 - 1) 0 = (u ++ t').getD (p.2 - 1) 0) ↔
      ∀ i < n, i ≠ x → u.getD i 0 = t'.getD i 0 := by
  simp only [selPairs, List.forall_mem_map, List.mem_range]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  by_cases hix : i = x
  · simp [hix]
  · simp only [hix, ite_false, ne_eq, not_false_eq_true, forall_const, Nat.add_sub_cancel]
    rw [getD_append_left' (by omega), show n + i = u.length + i by omega, getD_append_right']

theorem mem_exE (n x : ℕ) (e : Expr) (he : ∀ u ∈ e.sem lam D, u.length = n) (t : List ℕ) :
    t ∈ (exE n x e).sem lam D ↔
      t ∈ (Dom n).sem lam D ∧ ∃ u ∈ e.sem lam D, ∀ i < n, i ≠ x → u.getD i 0 = t.getD i 0 := by
  simp only [exE, Expr.sem, Set.mem_ofPred_eq, List.map_map, Function.comp_def, mem_selChain]
  constructor
  · rintro ⟨v, ⟨⟨u, hu, t', ht', rfl⟩, hsel⟩, rfl⟩
    have hl := ((mem_dom lam D n t').1 ht').1
    rw [map_proj_append _ _ _ _ hl (he u hu)]
    exact ⟨ht', u, hu, (selPairs_cond n x u t' (he u hu)).1 hsel⟩
  · rintro ⟨ht, u, hu, hsel⟩
    have hl := ((mem_dom lam D n t).1 ht).1
    exact ⟨u ++ t, ⟨⟨u, hu, t, ht, rfl⟩, (selPairs_cond n x u t (he u hu)).2 hsel⟩,
      (map_proj_append _ _ _ _ hl (he u hu)).symm⟩

theorem tr_sub_dom (n : ℕ) : ∀ (φ : RawFormula) (t : List ℕ),
    t ∈ (tr n φ).sem lam D → t ∈ (Dom n).sem lam D
  | .falsum, t, h => h.1
  | .equal x y, t, h => h.1
  | .rel r as, t, h => by
    simp only [tr] at h
    split_ifs at h
    · exact relE_sub_dom lam D _ _ _ t h
    · exact h.1
  | .imp φ ψ, t, h => by
    rcases h with h | h
    · exact h.1
    · exact tr_sub_dom n ψ t h
  | .all x φ, t, h => h.1

/-! ## Models -/

variable {M : Type*} (f : M → ℕ)

/-- The binary relation of the structure defined by `D` (relation symbols are ignored, only
`R₀` occurs in the formulas considered). -/
def IR : ℕ → List M → Prop :=
  fun _ as => ∃ p ∈ D.getD 0 [], as.map f = [p.getD 0 0, p.getD 1 0]

/-- The tuple of the values of the first `n` variables. -/
def tup (n : ℕ) (w : ℕ → M) : List ℕ := (List.range n).map fun i => f (w i)

theorem length_tup (n : ℕ) (w : ℕ → M) : (tup f n w).length = n := by simp [tup]

theorem getD_tup {n i : ℕ} (w : ℕ → M) (h : i < n) : (tup f n w).getD i 0 = f (w i) := by
  simp [tup, List.getD_eq_getElem?_getD, List.getElem?_range h]

variable {f}

theorem tup_mem_dom (hU : ∀ a, a ∈ U D ↔ ∃ m, f m = a) (n : ℕ) (w : ℕ → M) :
    tup f n w ∈ (Dom n).sem lam D := by
  rw [mem_dom]
  refine ⟨length_tup f n w, fun a ha => ?_⟩
  simp only [tup, List.mem_map] at ha
  obtain ⟨i, -, rfl⟩ := ha
  exact (hU _).2 ⟨_, rfl⟩

theorem eq_tup_update (hU : ∀ a, a ∈ U D ↔ ∃ m, f m = a) {n x : ℕ} (hx : x < n) (w : ℕ → M)
    (u : List ℕ) (hu : u ∈ (Dom n).sem lam D)
    (h : ∀ i < n, i ≠ x → u.getD i 0 = f (w i)) : ∃ m, u = tup f n (Function.update w x m) := by
  obtain ⟨hl, hUu⟩ := (mem_dom lam D n u).1 hu
  obtain ⟨m, hm⟩ := (hU _).1 (hUu (u.getD x 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _))
  refine ⟨m, List.ext_getElem (by simp [hl, length_tup]) fun i h1 h2 => ?_⟩
  have e1 : u[i] = u.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  have e2 : (tup f n (Function.update w x m))[i] = (tup f n (Function.update w x m)).getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  rw [e1, e2, getD_tup f _ (by omega)]
  by_cases hix : i = x
  · subst hix; simp [hm]
  · rw [Function.update_of_ne hix]; exact h i (by omega) hix

theorem sem_tr (hf : Function.Injective f) (hU : ∀ a, a ∈ U D ↔ ∃ m, f m = a) (n : ℕ) :
    ∀ φ : RawFormula, φ.varBound ≤ n → (∀ a ∈ φ.atoms, a = (0, 2)) → ∀ w : ℕ → M,
      (tup f n w ∈ (tr n φ).sem lam D ↔ φ.Realize (IR D f) w)
  | .falsum, _, _, w => by simp [tr, emptyE, Expr.sem]
  | .equal x y, hb, _, w => by
    simp only [varBound] at hb
    simp only [tr, Expr.sem, Set.mem_ofPred_eq, Nat.add_sub_cancel, realize_equal,
      tup_mem_dom lam D hU, true_and]
    rw [getD_tup f w (by omega), getD_tup f w (by omega), hf.eq_iff]
  | .rel r as, hb, ha, w => by
    have h0 := ha (r, as.length) (by simp [atoms])
    simp only [Prod.mk.injEq] at h0
    obtain ⟨rfl, hl⟩ := h0
    match as, hl with
    | [x, y], _ =>
      simp only [varBound, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hb
      simp only [tr, List.length_cons, List.length_nil, and_self, ite_true, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [mem_relE lam D n x y (by omega) (by omega), getD_tup f w (by omega),
        getD_tup f w (by omega)]
      simp [IR, tup_mem_dom lam D hU]
  | .imp φ ψ, hb, ha, w => by
    simp only [varBound] at hb
    simp only [atoms, List.mem_append] at ha
    have ih1 := sem_tr hf hU n φ (by omega) (fun a h => ha a (Or.inl h)) w
    have ih2 := sem_tr hf hU n ψ (by omega) (fun a h => ha a (Or.inr h)) w
    simp only [tr, Expr.sem, Set.mem_union, Set.mem_sdiff, ih1, ih2, realize_imp,
      tup_mem_dom lam D hU, true_and]
    tauto
  | .all x φ, hb, ha, w => by
    simp only [varBound] at hb
    simp only [atoms] at ha
    have ih := fun w => sem_tr hf hU n φ (by omega) ha w
    have he : ∀ u ∈ Expr.sem lam D (.diff (Dom n) (tr n φ)), u.length = n :=
      fun u hu => ((mem_dom lam D n u).1 hu.1).1
    simp only [tr, Expr.sem, Set.mem_sdiff, mem_exE lam D n x _ he, tup_mem_dom lam D hU,
      true_and, realize_all, not_exists, not_and]
    constructor
    · intro h m
      rw [← ih]
      by_contra hm
      refine h _ ⟨tup_mem_dom lam D hU n _, hm⟩ fun i hi hix => ?_
      rw [getD_tup f _ hi, getD_tup f _ hi, Function.update_of_ne hix]
    · intro h u hu hagree
      obtain ⟨m, rfl⟩ := eq_tup_update lam D hU (x := x) (by omega) w u hu.1
        (fun i hi hix => by rw [hagree i hi hix, getD_tup f _ hi])
      exact hu.2 ((ih _).2 (h m))

theorem u_finite : (U D).Finite := by
  refine (List.finite_toSet ((D.getD 1 []).map fun p => p.getD 0 0)).subset ?_
  rintro a ⟨p, hp, rfl⟩
  exact List.mem_map.2 ⟨p, hp, rfl⟩

/-- A tuple in the output of the translation gives a finite model. -/
theorem finSat_of_mem {n : ℕ} (hn : 1 ≤ n) {φ : RawFormula} (hb : φ.varBound ≤ n)
    (ha : ∀ a ∈ φ.atoms, a = (0, 2)) {t : List ℕ} (ht : t ∈ (tr n φ).sem lam D) : FinSat φ := by
  obtain ⟨hl, htU⟩ := (mem_dom lam D n t).1 (tr_sub_dom lam D n φ t ht)
  have hU : ∀ a, a ∈ U D ↔ ∃ m : U D, (m : ℕ) = a := fun a =>
    ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩
  have m0 : U D := ⟨t[0]'(by omega), htU _ (List.getElem_mem _)⟩
  let w : ℕ → U D := fun i => if h : i < t.length then ⟨t[i], htU _ (List.getElem_mem _)⟩ else m0
  have htw : tup Subtype.val n w = t := by
    refine List.ext_getElem (by simp [length_tup, hl]) fun i h1 h2 => ?_
    simp [tup, w, h2]
  have := (sem_tr lam D Subtype.val_injective hU n φ hb ha w).1 (htw ▸ ht)
  exact ⟨U D, (u_finite D).to_subtype, ⟨m0⟩, IR D Subtype.val, w, this⟩

open Classical in
/-- A finite model gives a database on which the translation is nonempty. -/
theorem exists_db_of_finSat (n : ℕ) {φ : RawFormula} (hb : φ.varBound ≤ n)
    (ha : ∀ a ∈ φ.atoms, a = (0, 2)) (h : FinSat φ) :
    ∃ D : List (List (List ℕ)), D.length = 2 ∧ (∀ p ∈ D.getD 0 [], p.length = 2) ∧
      (∀ p ∈ D.getD 1 [], p.length = 1) ∧
      ∃ t, t.length = n ∧ ∀ lam', t ∈ (tr n φ).sem lam' D := by
  obtain ⟨M, hfin, hne, I, v, hφ⟩ := h
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  have : Fintype M := Fintype.ofFinite M
  let f : M → ℕ := fun m => (e m : ℕ)
  have hf : Function.Injective f := fun a b h => e.injective (Fin.ext h)
  let L : List M := (Finset.univ : Finset M).toList
  let D0 : List (List ℕ) :=
    L.flatMap fun a => (L.filter fun b => decide (I 0 [a, b])).map fun b => [f a, f b]
  let D1 : List (List ℕ) := L.map fun m => [f m]
  have hD0 : ∀ p, p ∈ D0 ↔ ∃ a b, I 0 [a, b] ∧ [f a, f b] = p := by
    intro p; simp [D0, L]
  have hD1 : ∀ p, p ∈ D1 ↔ ∃ m, [f m] = p := by
    intro p; simp [D1, L]
  refine ⟨[D0, D1], rfl, ?_, ?_, tup f n v, length_tup f n v, ?_⟩
  · intro p hp
    obtain ⟨a, b, -, rfl⟩ := (hD0 p).1 hp
    rfl
  · intro p hp
    obtain ⟨m, rfl⟩ := (hD1 p).1 hp
    rfl
  have hU : ∀ a, a ∈ U [D0, D1] ↔ ∃ m, f m = a := by
    intro a
    simp only [U, List.getD_cons_succ, List.getD_cons_zero]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨m, rfl⟩ := (hD1 p).1 hp
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨[f m], (hD1 _).2 ⟨m, rfl⟩, rfl⟩
  intro lam'
  rw [sem_tr lam' [D0, D1] hf hU n φ hb ha v]
  refine (realize_congr_rel φ v fun r as hr => ?_).2 hφ
  obtain ⟨rfl, hl⟩ := Prod.mk.inj (ha _ hr)
  match as, hl with
  | [a', b'], _ =>
    simp only [IR, List.getD_cons_zero, List.map_cons, List.map_nil]
    constructor
    · rintro ⟨p, hp, hp'⟩
      obtain ⟨a, b, hab, rfl⟩ := (hD0 p).1 hp
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true] at hp'
      rw [hf hp'.1, hf hp'.2]; exact hab
    · intro hab
      exact ⟨[f a', f b'], (hD0 _).2 ⟨a', b', hab, rfl⟩, by simp⟩

/-! ## Arity -/

section Arity

variable (x : Instance)

theorem arity_prod' {e₁ e₂ : Expr} {k₁ k₂ : ℕ} (h₁ : e₁.arity x = some k₁)
    (h₂ : e₂.arity x = some k₂) : (Expr.prod e₁ e₂).arity x = some (k₁ + k₂) := by
  simp [Expr.arity, h₁, h₂]

theorem arity_diff' {e₁ e₂ : Expr} {k : ℕ} (h₁ : e₁.arity x = some k)
    (h₂ : e₂.arity x = some k) : (Expr.diff e₁ e₂).arity x = some k := by
  simp [Expr.arity, h₁, h₂]

theorem arity_union' {e₁ e₂ : Expr} {k : ℕ} (h₁ : e₁.arity x = some k)
    (h₂ : e₂.arity x = some k) : (Expr.union e₁ e₂).arity x = some k := by
  simp [Expr.arity, h₁, h₂]

theorem arity_select' {e : Expr} {k i j : ℕ} (h : e.arity x = some k)
    (hij : 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k) : (Expr.select i j e).arity x = some k := by
  simp [Expr.arity, h, hij]

theorem arity_proj' {e : Expr} {k : ℕ} {s : List ℕ} (h : e.arity x = some k)
    (hs : ∀ p ∈ s, 1 ≤ p ∧ p ≤ k) : (Expr.proj s e).arity x = some s.length := by
  simp only [Expr.arity, h, Option.bind_eq_bind, Option.bind_some]
  split_ifs
  rfl

variable (h0 : x.dbSchema[0]? = some 2) (h1 : x.dbSchema[1]? = some 1)

include h1 in
theorem arity_dom : ∀ n, (Dom n).arity x = some n
  | 0 => rfl
  | n + 1 => by
    rw [Dom, Nat.add_comm n 1]
    refine arity_prod' x ?_ (arity_dom n)
    exact arity_proj' x (k := 1) (by simp [Expr.arity, h1]) (by simp)

theorem arity_selChain (L : List (ℕ × ℕ)) (e : Expr) (k : ℕ) (he : e.arity x = some k)
    (hL : ∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ k ∧ 1 ≤ p.2 ∧ p.2 ≤ k) : (selChain L e).arity x = some k := by
  induction L with
  | nil => exact he
  | cons p L ih =>
    simp only [selChain, List.foldr_cons] at ih ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at hL
    exact arity_select' x (ih hL.2) hL.1

include h0 h1 in
theorem arity_tr (n : ℕ) (hn : 1 ≤ n) :
    ∀ φ : RawFormula, φ.varBound ≤ n → (tr n φ).arity x = some n
  | .falsum, _ => arity_diff' x (arity_dom x h1 n) (arity_dom x h1 n)
  | .equal a b, hb => by
    simp only [varBound] at hb
    exact arity_select' x (arity_dom x h1 n) (by omega)
  | .rel r as, hb => by
    simp only [tr]
    split_ifs with h
    · obtain ⟨-, hl⟩ := h
      match as, hl with
      | [a, b], _ =>
        simp only [varBound, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hb
        simp only [relE, List.getD_cons_zero, List.getD_cons_succ]
        have hp := arity_prod' x (arity_dom x h1 n) (k₂ := 2) (e₂ := .db 0) h0
        have := arity_proj' x (s := (List.range n).map (· + 1))
          (arity_select' x (arity_select' x hp (i := b + 1) (j := n + 2) (by omega))
            (i := a + 1) (j := n + 1) (by omega)) (by
              simp only [List.mem_map, List.mem_range]
              rintro p ⟨i, hi, rfl⟩
              omega)
        simpa using this
    · exact arity_diff' x (arity_dom x h1 n) (arity_dom x h1 n)
  | .imp φ ψ, hb => by
    simp only [varBound] at hb
    exact arity_union' x (arity_diff' x (arity_dom x h1 n) (arity_tr n hn φ (by omega)))
      (arity_tr n hn ψ (by omega))
  | .all a φ, hb => by
    simp only [varBound] at hb
    have hd : (Expr.diff (Dom n) (tr n φ)).arity x = some n :=
      arity_diff' x (arity_dom x h1 n) (arity_tr n hn φ (by omega))
    have hs : (selChain (selPairs n a) (.prod (.diff (Dom n) (tr n φ)) (Dom n))).arity x =
        some (n + n) := by
      refine arity_selChain x _ _ _ (arity_prod' x hd (arity_dom x h1 n)) ?_
      simp only [selPairs, List.mem_map, List.mem_range]
      rintro p ⟨i, hi, rfl⟩
      split_ifs <;> simp <;> omega
    have he : (exE n a (.diff (Dom n) (tr n φ))).arity x = some n := by
      have := arity_proj' x (s := (List.range n).map (· + n + 1)) hs (by
        simp only [List.mem_map, List.mem_range]
        rintro p ⟨i, hi, rfl⟩
        omega)
      simpa [exE] using this
    exact arity_diff' x (arity_dom x h1 n) he

end Arity

end Sem

end Proof
