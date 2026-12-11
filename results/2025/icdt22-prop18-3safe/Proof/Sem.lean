import Proof.Constr

/-!
# Semantics of the check `G`
-/

namespace Proof

open Problem FirstOrder FirstOrder.Language DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {B : SOBlock} (φ : (Lst L B).Sentence)
variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A]

/-! ## The schema -/

theorem length_schemaA : (schemaA φ A).length = c0 φ + Fintype.card A := by
  simp [schemaA, c0]; omega

theorem schemaA_zero : (schemaA φ A)[0]? = some 1 := by simp [schemaA]

theorem schemaA_one : (schemaA φ A)[1]? = some 1 := by simp [schemaA]

theorem schemaA_sym (j : ℕ) (hj : j < (syms φ).length) :
    (schemaA φ A)[2 + j]? = some ((syms φ)[j]).1 := by
  simp only [schemaA, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.add_sub_cancel_left]
  rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

theorem schemaA_N (a : A) : (schemaA φ A)[c0 φ + rank a]? = some 1 := by
  simp only [schemaA, c0]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  rw [show 2 + (syms φ).length + rank a - (0 + 1 + 1 + (syms φ).length) = rank a by omega]
  simp [rank_lt_card a]

variable {A}

theorem db_len {S : List ℕ} {D : ℕ → Set Tuple} (h : IsDatabase S D) {R k : ℕ} (hR : S[R]? = some k) :
    ∀ t ∈ D R, t.length = k := by
  have hlt : R < S.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hR; simp at hR
  intro t ht
  rw [(h R hlt).2 t ht]
  rw [List.getElem?_eq_getElem hlt] at hR
  exact Option.some.inj hR

theorem db_fin {S : List ℕ} {D : ℕ → Set Tuple} (h : IsDatabase S D) {R k : ℕ} (hR : S[R]? = some k) :
    (D R).Finite := by
  have hlt : R < S.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hR; simp at hR
  exact (h R hlt).1

theorem unaryN_of_db {D : ℕ → Set Tuple} (h : IsDatabase (schemaA φ A) D) : UnaryN (c0 φ) A D :=
  fun a => db_len h (schemaA_N φ A a)

/-! ## The constraints -/

/-- `v` names `a`. -/
def NameRel (D : ℕ → Set Tuple) (a : A) (v : ℕ) : Prop := [v] ∈ D (c0 φ + rank a)

/-- The relation `D k` is the table of the symbol, if it is a symbol of the base vocabulary. -/
def RelOK (D : ℕ → Set Tuple) (k : ℕ) : (Σ l, (Lst L B).Relations l) → Prop
  | ⟨l, Sum.inl (Sum.inl r)⟩ => ∀ t, t ∈ D k ↔
      ∃ ā : Fin l → A, Structure.RelMap r ā ∧
        List.Forall₂ (fun i v => NameRel φ D (ā i) v) (List.finRange l) t
  | _ => True

variable (A) in
/-- The constraints checked by `G`. -/
structure Cons (D : ℕ → Set Tuple) : Prop where
  ne : ∀ a : A, ∃ v, NameRel φ D a v
  single : ∀ (a : A) v w, NameRel φ D a v → NameRel φ D a w → v = w
  disj : ∀ (a b : A) v, NameRel φ D a v → NameRel φ D b v → a = b
  inU : ∀ (a : A) v, NameRel φ D a v → [v] ∈ D 0
  inOld : ∀ (a : A) v, NameRel φ D a v → [v] ∈ D 1
  oldN : ∀ t ∈ D 1, ∃ (a : A) (v : ℕ), t = [v] ∧ NameRel φ D a v
  rel : ∀ (j : ℕ) (hj : j < (syms φ).length), RelOK φ (A := A) D (2 + j) (syms φ)[j]

section G

variable (lam D : ℕ → Set Tuple)

theorem forall₂_singleton_left {α β : Type} {R : α → β → Prop} {x : α} {t : List β} :
    List.Forall₂ R [x] t ↔ ∃ v, t = [v] ∧ R x v := by
  constructor
  · intro h
    cases h with
    | cons h1 h2 => cases h2; exact ⟨_, rfl, h1⟩
  · rintro ⟨v, rfl, h⟩; exact List.Forall₂.cons h List.Forall₂.nil

theorem forall₂_pair_left {α β : Type} {R : α → β → Prop} {x y : α} {t : List β} :
    List.Forall₂ R [x, y] t ↔ ∃ v w, t = [v, w] ∧ R x v ∧ R y w := by
  constructor
  · intro h
    cases h with
    | cons h1 h2 =>
      cases h2 with
      | cons h3 h4 => cases h4; exact ⟨_, _, rfl, h1, h3⟩
  · rintro ⟨v, w, rfl, h, h'⟩; exact List.Forall₂.cons h (List.Forall₂.cons h' List.Forall₂.nil)

variable {lam D}

theorem mem_T1 (hU : UnaryN (c0 φ) A D) (t : Tuple) :
    t ∈ eval lam D (T1 φ A) ↔ ∃ (a : A) (v : ℕ), t = [v] ∧ NameRel φ D a v := by
  rw [T1, mem_eval_tblE_emp lam D _ hU]
  simp only [Formula.realize_top, true_and, forall₂_singleton_left]
  constructor
  · rintro ⟨ā, v, rfl, h⟩; exact ⟨ā 0, v, rfl, h⟩
  · rintro ⟨a, v, rfl, h⟩; exact ⟨fun _ => a, v, rfl, h⟩

theorem mem_TEq (hU : UnaryN (c0 φ) A D) (t : Tuple) :
    t ∈ eval lam D (TEq φ A) ↔ ∃ (a : A) (v w : ℕ), t = [v, w] ∧ NameRel φ D a v ∧ NameRel φ D a w := by
  rw [TEq, mem_eval_tblE_emp lam D _ hU]
  simp only [Formula.realize_top, true_and, forall₂_pair_left]
  constructor
  · rintro ⟨ā, v, w, rfl, h, h'⟩; exact ⟨ā 0, v, w, rfl, h, h'⟩
  · rintro ⟨a, v, w, rfl, h, h'⟩; exact ⟨fun _ => a, v, w, rfl, h, h'⟩

theorem mem_TNe (hU : UnaryN (c0 φ) A D) (t : Tuple) :
    t ∈ eval lam D (TNe φ A) ↔
      ∃ (a b : A) (v w : ℕ), a ≠ b ∧ t = [v, w] ∧ NameRel φ D a v ∧ NameRel φ D b w := by
  rw [TNe, mem_eval_tblE_emp lam D _ hU]
  simp only [realize_neF, forall₂_pair_left]
  constructor
  · rintro ⟨ā, hne, v, w, rfl, h, h'⟩; exact ⟨ā 0, ā 1, v, w, hne, rfl, h, h'⟩
  · rintro ⟨a, b, v, w, hne, rfl, h, h'⟩
    exact ⟨![a, b], hne, v, w, rfl, h, h'⟩

theorem lpieces_ok (hU : UnaryN (c0 φ) A D) (j : ℕ) (s : Σ l, (Lst L B).Relations l) :
    (∀ p ∈ lpieces φ A j s, [] ∉ eval lam D p) ↔ RelOK φ (A := A) D (2 + j) s := by
  rcases s with ⟨l, R⟩
  rcases R with (r | o) | i
  · simp only [lpieces, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, nil_mem_pIncl, RelOK, eval_db]
    have hX : ∀ t, t ∈ eval lam D (tblE (A := A) (c0 φ) (relF r) (List.finRange l) (emp l)) ↔
        ∃ ā : Fin l → A, Structure.RelMap r ā ∧
          List.Forall₂ (fun i v => NameRel φ D (ā i) v) (List.finRange l) t := by
      intro t
      rw [mem_eval_tblE_emp lam D _ hU]
      simp only [realize_relF]
      rfl
    simp only [hX]
    constructor
    · rintro ⟨h1, h2⟩ t
      exact ⟨fun ht => by_contra fun hc => h2 ⟨t, ht, hc⟩,
        fun hx => by_contra fun hc => h1 ⟨t, hx, hc⟩⟩
    · intro h
      exact ⟨fun ⟨t, hx, hc⟩ => hc ((h t).mpr hx), fun ⟨t, ht, hc⟩ => hc ((h t).mp ht)⟩
  · simp [lpieces, RelOK]
  · simp [lpieces, RelOK]

theorem gexp_iff (hD : IsDatabase (schemaA φ A) D) :
    [] ∈ eval lam D (Gexp φ A) ↔ Cons φ A D := by
  have hU := unaryN_of_db φ hD
  have h1 : ∀ t ∈ D 1, t.length = 1 := db_len hD (schemaA_one φ A)
  rw [Gexp, mem_eval_diff, nil_mem_pcE lam D _ hU, Vexp, mem_eval_foldr_union, eval_emp]
  simp only [Set.mem_empty_iff_false, or_false, not_exists, not_and]
  simp only [pieces, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  have hfix : (∀ p ∈ fixedPieces φ A, [] ∉ eval lam D p) ↔
      (∀ (a : A) v, NameRel φ D a v → [v] ∈ D 1) ∧ (∀ t ∈ D 1, ∃ (a : A) (v : ℕ), t = [v] ∧ NameRel φ D a v) ∧
      (∀ (a : A) v, NameRel φ D a v → [v] ∈ D 0) ∧
      (∀ (a : A) v w, NameRel φ D a v → NameRel φ D a w → v = w) ∧
      (∀ (a b : A) v, NameRel φ D a v → NameRel φ D b v → a = b) := by
    simp only [fixedPieces, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      nil_mem_pIncl, nil_mem_eval_proj_nil, mem_T1 φ hU, mem_TEq φ hU, mem_TNe φ hU, eval_db,
      Set.Nonempty, mem_eval_diff, mem_eval_select]
    constructor
    · rintro ⟨p1, p2, p3, p4, p5⟩
      refine ⟨fun a v h => ?_, fun t ht => ?_, fun a v h => ?_, fun a v w hv hw => ?_,
        fun a b v ha hb => ?_⟩
      · by_contra hc; exact p1 ⟨[v], ⟨a, v, rfl, h⟩, hc⟩
      · by_contra hc
        exact p2 ⟨t, ht, fun ⟨a, v, h, h'⟩ => hc ⟨a, v, h, h'⟩⟩
      · by_contra hc; exact p3 ⟨[v], ⟨a, v, rfl, h⟩, hc⟩
      · by_contra hc
        exact p4 ⟨[v, w], ⟨a, v, w, rfl, hv, hw⟩, fun ⟨_, h⟩ => hc (by simpa using h)⟩
      · by_contra hc
        exact p5 ⟨[v, v], ⟨a, b, v, v, hc, rfl, ha, hb⟩, by simp⟩
    · rintro ⟨q1, q2, q3, q4, q5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨t, ⟨a, v, rfl, h⟩, hn⟩; exact hn (q1 a v h)
      · rintro ⟨t, ht, hn⟩; exact hn (q2 t ht)
      · rintro ⟨t, ⟨a, v, rfl, h⟩, hn⟩; exact hn (q3 a v h)
      · rintro ⟨t, ⟨a, v, w, rfl, hv, hw⟩, hn⟩
        exact hn ⟨⟨a, v, w, rfl, hv, hw⟩, by simp [q4 a v w hv hw]⟩
      · rintro ⟨t, ⟨a, b, v, w, hne, rfl, ha, hb⟩, hsel⟩
        simp only [Nat.sub_self, List.getElem?_cons_zero, Nat.add_one_sub_one,
          List.getElem?_cons_succ, Option.some.injEq] at hsel
        subst hsel
        exact hne (q5 a b v ha hb)
  have hsym : (∀ p, (∃ j : Fin (syms φ).length, p ∈ lpieces φ A j (syms φ)[j]) → [] ∉ eval lam D p) ↔
      ∀ (j : ℕ) (hj : j < (syms φ).length), RelOK φ (A := A) D (2 + j) (syms φ)[j] := by
    constructor
    · intro h j hj
      exact (lpieces_ok φ hU j _).mp fun p hp => h p ⟨⟨j, hj⟩, hp⟩
    · rintro h p ⟨j, hp⟩
      exact (lpieces_ok φ hU j _).mpr (h j j.2) p hp
  constructor
  · rintro ⟨hne, hv⟩
    have hv' : ∀ p, (∃ j : Fin (syms φ).length, p ∈ lpieces φ A j (syms φ)[j]) ∨
        p ∈ fixedPieces φ A → [] ∉ eval lam D p := fun p hp h => hv p hp h
    obtain ⟨q1, q2, q3, q4, q5⟩ := hfix.mp fun p hp => hv' p (Or.inr hp)
    exact ⟨hne, q4, q5, q3, q1, q2, hsym.mp fun p hp => hv' p (Or.inl hp)⟩
  · intro hc
    refine ⟨hc.ne, fun p hp h => ?_⟩
    rcases hp with hp | hp
    · exact hsym.mpr hc.rel p hp h
    · exact (hfix.mpr ⟨hc.inOld, hc.oldN, hc.inU, hc.single, hc.disj⟩) p hp h

end G

end Proof
