import Proof.Translate

/-!
# Semantics of the translation
-/

namespace Proof

open Problem Problem.RAExpr
open Cslib.Logic.FO

/-! ### List helpers -/

theorem getD_append_lt {a b : List ℕ} {i : ℕ} (h : i < a.length) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_add {a b : List ℕ} (i : ℕ) :
    (a ++ b).getD (a.length + i) 0 = b.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem range_map_getD_append {a b : List ℕ} {V : ℕ} (h : a.length = V) :
    (List.range V).map (fun i => (a ++ b).getD i 0) = a := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_append_lt h2, List.getD_eq_getElem _ _ h2]

/-! ### Evaluation lemmas -/

theorem mem_eval_rel {J : Database} {R : ℕ} {t : List ℕ} :
    t ∈ eval J (RAExpr.rel R) ↔ (R, t) ∈ J := by
  simp [eval]

theorem mem_eval_proj {J : Database} {is : List ℕ} {q : RAExpr} {t : List ℕ} :
    t ∈ eval J (RAExpr.proj is q) ↔ ∃ u ∈ eval J q, is.map (fun i => u.getD i 0) = t := by
  simp [eval]

theorem mem_eval_prod {J : Database} {q₁ q₂ : RAExpr} {t : List ℕ} :
    t ∈ eval J (RAExpr.prod q₁ q₂) ↔ ∃ a ∈ eval J q₁, ∃ b ∈ eval J q₂, a ++ b = t := by
  simp only [eval, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

theorem mem_eval_sels {J : Database} {q : RAExpr} {t : List ℕ} :
    ∀ L : List (ℕ × ℕ), t ∈ eval J (sels L q) ↔
      t ∈ eval J q ∧ ∀ p ∈ L, t.getD p.1 0 = t.getD p.2 0
  | [] => by simp [sels]
  | p :: L => by
    have ih := mem_eval_sels (J := J) (q := q) (t := t) L
    simp only [sels, List.foldr_cons] at ih ⊢
    simp only [eval, Finset.mem_filter, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-- `t ∈ D^V`. -/
def InDom (J : Database) (V : ℕ) (t : List ℕ) : Prop :=
  t.length = V ∧ ∀ c ∈ t, (0, [c]) ∈ J

theorem mem_eval_dom {A : List (ℕ × ℕ)} {J : Database} (hJ : IsDatabase (schemaOf A) J) :
    ∀ (V : ℕ) (t : List ℕ), t ∈ eval J (dom V) ↔ InDom J V t
  | 0, t => by
    simp only [dom_zero, eval, Finset.image_singleton, List.map_nil, Finset.mem_singleton,
      InDom]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | V + 1, t => by
    rw [dom_succ, mem_eval_prod]
    constructor
    · rintro ⟨s, hs, u, hu, rfl⟩
      rw [mem_eval_rel] at hs
      have hl : s.length = 1 := (hJ _ hs).2
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
      obtain ⟨hu1, hu2⟩ := (mem_eval_dom hJ V u).1 hu
      refine ⟨by simp [hu1], ?_⟩
      simp only [List.singleton_append, List.mem_cons, forall_eq_or_imp]
      exact ⟨hs, hu2⟩
    · rintro ⟨hl, hc⟩
      match t, hl, hc with
      | c :: u, hl, hc =>
        refine ⟨[c], mem_eval_rel.2 (hc c (by simp)), u, (mem_eval_dom hJ V u).2
          ⟨by simpa using hl, fun d hd => hc d (by simp [hd])⟩, rfl⟩

/-! ### Structures from databases -/

section Struct

variable {M : Type} (e : M → ℕ)

/-- The interpretation read off a database. -/
def interpOf (A : List (ℕ × ℕ)) (J : Database) : ℕ → List M → Prop :=
  fun r as => (symOf A r as.length, as.map e) ∈ J

/-- The tuple of an assignment. -/
def tup (V : ℕ) (v : ℕ → M) : List ℕ := (List.range V).map fun x => e (v x)

variable {e}

theorem length_tup (V : ℕ) (v : ℕ → M) : (tup e V v).length = V := by simp [tup]

theorem getD_tup {V : ℕ} {v : ℕ → M} {x : ℕ} (hx : x < V) : (tup e V v).getD x 0 = e (v x) := by
  rw [List.getD_eq_getElem _ _ (by simpa [tup] using hx)]
  simp [tup]

variable {J : Database} (hrange : ∀ c, (0, [c]) ∈ J ↔ ∃ m, e m = c)
include hrange

theorem inDom_tup (V : ℕ) (v : ℕ → M) : InDom J V (tup e V v) := by
  refine ⟨length_tup V v, fun c hc => ?_⟩
  simp only [tup, List.mem_map, List.mem_range] at hc
  obtain ⟨x, -, rfl⟩ := hc
  exact (hrange _).2 ⟨_, rfl⟩

theorem exists_tup_of_inDom [Nonempty M] {V : ℕ} {t : List ℕ} (h : InDom J V t) :
    ∃ v : ℕ → M, t = tup e V v := by
  classical
  refine ⟨fun x => if hx : ∃ m, e m = t.getD x 0 then hx.choose else Classical.arbitrary M, ?_⟩
  apply List.ext_getElem (by simp [tup, h.1])
  intro i h1 h2
  have hi : i < V := h.1 ▸ h1
  have hmem : ∃ m, e m = t.getD i 0 := by
    rw [List.getD_eq_getElem _ _ h1]
    exact (hrange _).1 (h.2 _ (List.getElem_mem h1))
  simp only [tup, List.getElem_map, List.getElem_range, hmem, dite_true]
  rw [hmem.choose_spec, List.getD_eq_getElem _ _ h1]

end Struct

theorem mem_relPairs {V : ℕ} {args : List ℕ} {p : ℕ × ℕ} :
    p ∈ relPairs V args ↔ ∃ i < args.length, p = (args[i]?.getD 0, V + i) := by
  simp [relPairs, eq_comm]

theorem mem_exPairs {V x : ℕ} {p : ℕ × ℕ} :
    p ∈ exPairs V x ↔ ∃ j < V, p = if j = x then (j, j) else (j, V + j) := by
  simp [exPairs, eq_comm]

theorem mem_eval_relQ {A : List (ℕ × ℕ)} {J : Database} (hJ : IsDatabase (schemaOf A) J)
    {V r : ℕ} {args : List ℕ} (hargs : ∀ x ∈ args, x < V) {t : List ℕ} :
    t ∈ eval J (relQ A V r args) ↔ InDom J V t ∧ ∃ b, (symOf A r args.length, b) ∈ J ∧
      ∀ i (hi : i < args.length), t.getD args[i] 0 = b.getD i 0 := by
  simp only [relQ, mem_eval_proj, mem_eval_sels, mem_eval_prod, mem_eval_dom hJ, mem_eval_rel]
  constructor
  · rintro ⟨_, ⟨⟨a, ha, b, hb, rfl⟩, hc⟩, rfl⟩
    rw [range_map_getD_append ha.1]
    refine ⟨ha, b, hb, fun i hi => ?_⟩
    have := hc _ (mem_relPairs.2 ⟨i, hi, rfl⟩)
    simp only [List.getElem?_eq_getElem hi, Option.getD_some] at this
    rw [getD_append_lt (by rw [ha.1]; exact hargs _ (List.getElem_mem hi)), ← ha.1,
      getD_append_add] at this
    exact this
  · rintro ⟨ht, b, hb, hc⟩
    refine ⟨t ++ b, ⟨⟨t, ht, b, hb, rfl⟩, ?_⟩, range_map_getD_append ht.1⟩
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_relPairs.1 hp
    simp only [List.getElem?_eq_getElem hi, Option.getD_some]
    rw [getD_append_lt (by rw [ht.1]; exact hargs _ (List.getElem_mem hi)), ← ht.1,
      getD_append_add]
    exact hc i hi

theorem mem_eval_exQ {A : List (ℕ × ℕ)} {J : Database} (hJ : IsDatabase (schemaOf A) J)
    {V x : ℕ} {N : RAExpr} {t : List ℕ} :
    t ∈ eval J (exQ V x N) ↔ InDom J V t ∧ ∃ b ∈ eval J N,
      ∀ j < V, j ≠ x → t.getD j 0 = b.getD j 0 := by
  simp only [exQ, mem_eval_proj, mem_eval_sels, mem_eval_prod, mem_eval_dom hJ]
  constructor
  · rintro ⟨_, ⟨⟨a, ha, b, hb, rfl⟩, hc⟩, rfl⟩
    rw [range_map_getD_append ha.1]
    refine ⟨ha, b, hb, fun j hj hjx => ?_⟩
    have := hc _ (mem_exPairs.2 ⟨j, hj, rfl⟩)
    simp only [hjx, ite_false] at this
    rw [getD_append_lt (by rw [ha.1]; exact hj), ← ha.1, getD_append_add] at this
    exact this
  · rintro ⟨ht, b, hb, hc⟩
    refine ⟨t ++ b, ⟨⟨t, ht, b, hb, rfl⟩, ?_⟩, range_map_getD_append ht.1⟩
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_exPairs.1 hp
    by_cases hjx : j = x
    · simp [hjx]
    · simp only [hjx, ite_false]
      rw [getD_append_lt (by rw [ht.1]; exact hj), ← ht.1, getD_append_add]
      exact hc j hj hjx

theorem lt_of_mem_args {r : ℕ} {args : List ℕ} {V : ℕ}
    (h : (RawFormula.rel r args).varBound ≤ V) : ∀ x ∈ args, x < V :=
  fun _ hx => lt_of_lt_of_le (RawFormula.lt_varBound_of_mem hx) h

section Main

variable {M : Type} [Nonempty M] {e : M → ℕ} (hinj : Function.Injective e)
  {A : List (ℕ × ℕ)} {J : Database} (hJ : IsDatabase (schemaOf A) J)
  (hrange : ∀ c, (0, [c]) ∈ J ↔ ∃ m, e m = c)
include hinj hJ hrange

/-- The main invariant of the translation. -/
theorem T_spec : ∀ (ψ : RawFormula) {V : ℕ}, ψ.varBound ≤ V →
    (∀ t ∈ eval J (T A V ψ), InDom J V t) ∧
      ∀ v : ℕ → M, tup e V v ∈ eval J (T A V ψ) ↔ ψ.Realize (interpOf e A J) v
  | .falsum, V, _ => by simp [T, eval]
  | .equal x y, V, hV => by
    simp only [RawFormula.varBound] at hV
    simp only [T, eval, Finset.mem_filter, mem_eval_dom hJ, RawFormula.realize_equal]
    refine ⟨fun t ht => ht.1, fun v => ?_⟩
    rw [getD_tup (by omega), getD_tup (by omega), hinj.eq_iff]
    exact and_iff_right (inDom_tup hrange V v)
  | .rel r args, V, hV => by
    have hargs := lt_of_mem_args hV
    simp only [T, mem_eval_relQ hJ hargs, RawFormula.realize_rel, interpOf, List.length_map,
      List.map_map]
    refine ⟨fun t ht => ht.1, fun v => ?_⟩
    rw [and_iff_right (inDom_tup hrange V v)]
    constructor
    · rintro ⟨b, hb, hc⟩
      have hR := (hJ _ hb)
      have hmem : (r, args.length) ∈ A := sym_lt_iff.1 hR.1
      have hbl : b.length = args.length := by rw [hR.2]; exact schemaOf_getD_sym hmem
      have : args.map (e ∘ v) = b := by
        apply List.ext_getElem (by simp [hbl])
        intro i h1 h2
        simp only [List.length_map] at h1
        have := hc i h1
        rw [getD_tup (hargs _ (List.getElem_mem h1)), List.getD_eq_getElem _ _ h2] at this
        simp [this]
      rw [this]; exact hb
    · intro h
      refine ⟨_, h, fun i hi => ?_⟩
      rw [getD_tup (hargs _ (List.getElem_mem hi)), List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
  | .imp φ ψ, V, hV => by
    simp only [RawFormula.varBound, max_le_iff] at hV
    obtain ⟨h1, h2⟩ := T_spec φ hV.1
    obtain ⟨h3, h4⟩ := T_spec ψ hV.2
    simp only [T, eval, Finset.mem_union, Finset.mem_sdiff, mem_eval_dom hJ,
      RawFormula.realize_imp]
    refine ⟨fun t ht => ht.elim (fun h => h.1) (h3 t), fun v => ?_⟩
    rw [h2, h4, and_iff_right (inDom_tup hrange V v)]
    tauto
  | .all x φ, V, hV => by
    simp only [RawFormula.varBound, max_le_iff] at hV
    obtain ⟨h1, h2⟩ := T_spec φ hV.2
    simp only [T]
    simp only [eval, Finset.mem_sdiff, mem_eval_dom hJ]
    refine ⟨fun t ht => ht.1, fun v => ?_⟩
    rw [and_iff_right (inDom_tup hrange V v), mem_eval_exQ hJ,
      and_iff_right (inDom_tup hrange V v), RawFormula.realize_all]
    simp only [eval, Finset.mem_sdiff, mem_eval_dom hJ]
    constructor
    · intro h m
      by_contra hm
      apply h
      refine ⟨tup e V (Function.update v x m), ⟨inDom_tup hrange V _, ?_⟩, fun j hj hjx => ?_⟩
      · rwa [h2]
      · rw [getD_tup hj, getD_tup hj, Function.update_of_ne hjx]
    · rintro h ⟨b, ⟨hbD, hbT⟩, hc⟩
      obtain ⟨w, rfl⟩ := exists_tup_of_inDom hrange hbD
      apply hbT
      rw [h2]
      have := h (w x)
      refine (RawFormula.realize_congr_var φ fun y hy => ?_).1 this
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx]
        have := hc y (by omega) hyx
        rw [getD_tup (by omega), getD_tup (by omega)] at this
        exact hinj this

end Main

end Proof
