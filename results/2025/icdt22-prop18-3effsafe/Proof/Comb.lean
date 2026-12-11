import Proof.Tmpl

/-!
# Paths of the literal comb
-/

open Problem Spec

namespace Proof

/-- `1ⁱ`. -/
def rep (i : ℕ) : List ℕ := List.replicate i 1

/-- The relative paths of the nodes of a tuple: the union node, the constant,
its list, its four numbers. -/
def trole : Fin 7 → List ℕ
  | 0 => []
  | 1 => [0]
  | 2 => [0, 0]
  | 3 => [0, 0, 0]
  | 4 => [0, 0, 1]
  | 5 => [0, 0, 2]
  | 6 => [0, 0, 3]

/-- The relative paths of the nodes of the base: the constant, its list, its
four numbers. -/
def brole : Fin 6 → List ℕ
  | 0 => []
  | 1 => [0]
  | 2 => [0, 0]
  | 3 => [0, 1]
  | 4 => [0, 2]
  | 5 => [0, 3]

/-- Empty or starting with `0`. -/
def Z (r : List ℕ) : Prop := r = [] ∨ r.head? = some 0

theorem Z_trole (ρ : Fin 7) : Z (trole ρ) := by fin_cases ρ <;> simp [Z, trole]
theorem Z_brole (β : Fin 6) : Z (brole β) := by fin_cases β <;> simp [Z, brole]

@[simp] theorem rep_zero : rep 0 = [] := rfl
@[simp] theorem rep_succ (i : ℕ) : rep (i + 1) = 1 :: rep i := rfl

/-- Empty or not starting with `1`. -/
def W (r : List ℕ) : Prop := ∀ b r', r = b :: r' → b ≠ 1

theorem W_of_Z {r : List ℕ} (h : Z r) : W r := by
  rintro b r' rfl
  rcases h with h | h
  · simp at h
  · simp at h; omega

theorem rep_append_eq : ∀ (i i' : ℕ) (r r' : List ℕ), W r → W r' →
    (rep i ++ r = rep i' ++ r' ↔ i = i' ∧ r = r')
  | 0, 0, r, r', _, _ => by simp
  | i + 1, 0, r, r', _, hr' => by
    cases r' with
    | nil => simp
    | cons b r'' =>
      have := hr' b r'' rfl
      simp only [rep_succ, List.cons_append, rep_zero, List.nil_append, List.cons.injEq]
      constructor
      · rintro ⟨rfl, -⟩; exact absurd rfl this
      · rintro ⟨h, -⟩; omega
  | 0, i' + 1, r, r', hr, _ => by
    cases r with
    | nil => simp
    | cons b r'' =>
      have := hr b r'' rfl
      simp only [rep_succ, List.cons_append, rep_zero, List.nil_append, List.cons.injEq]
      constructor
      · rintro ⟨rfl, -⟩; exact absurd rfl this
      · rintro ⟨h, -⟩; omega
  | i + 1, i' + 1, r, r', hr, hr' => by
    simp only [rep_succ, List.cons_append, List.cons.injEq, true_and]
    rw [rep_append_eq i i' r r' hr hr']
    simp

theorem lexLt_rep : ∀ (i i' : ℕ) (r r' : List ℕ), Z r → Z r' →
    (lexLt (rep i ++ r) (rep i' ++ r') ↔ i < i' ∨ (i = i' ∧ lexLt r r'))
  | 0, 0, r, r', _, _ => by simp
  | i + 1, 0, r, r', _, hr' => by
    cases r' with
    | nil => simp
    | cons b r'' =>
      rcases hr' with h | h
      · simp at h
      · simp at h; subst h; simp
  | 0, i' + 1, r, r', hr, _ => by
    cases r with
    | nil => simp
    | cons b r'' =>
      rcases hr with h | h
      · simp at h
      · simp at h; subst h; simp
  | i + 1, i' + 1, r, r', hr, hr' => by
    simp only [rep_succ, List.cons_append, lexLt_cons_cons, lt_irrefl, false_or, true_and]
    rw [lexLt_rep i i' r r' hr hr']
    simp

theorem rep_par (i i' k : ℕ) (r r' : List ℕ) (hr : Z r) (hr' : Z r') :
    rep i' ++ r' = rep i ++ r ++ [k] ↔
      (r = [] ∧ k = 1 ∧ i' = i + 1 ∧ r' = []) ∨ (i' = i ∧ r' = r ++ [k]) := by
  rcases hr with rfl | hr
  · simp only [List.append_nil, true_and, List.nil_append]
    by_cases hk : k = 1
    · subst hk
      rw [show rep i ++ [1] = rep (i + 1) ++ [] by simp [rep, List.replicate_succ']]
      rw [rep_append_eq i' (i + 1) r' [] (W_of_Z hr') (by simp [W])]
      constructor
      · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
      · rintro (⟨-, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, rfl⟩
        · exfalso; rcases hr' with h | h <;> simp at h
    · rw [rep_append_eq i' i r' [k] (W_of_Z hr') (by intro b r h; simp at h; omega)]
      simp [hk]
  · cases r with
    | nil => simp at hr
    | cons b r'' =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      rw [List.append_assoc, rep_append_eq i' i r' (0 :: r'' ++ [k]) (W_of_Z hr')
        (by intro b r h; simp at h; omega)]
      simp

/-! ### The comb tree -/

/-- The tree of a constant tuple. -/
def cT (t : List ℕ) : RTree := .node .cnst 0 [numsT .numl t]

theorem exprT_litE_cons (t : List ℕ) (l : List (List ℕ)) :
    exprT (litE (t :: l)) = .node .union 0 [cT t, exprT (litE l)] := rfl

theorem exprT_litE_nil : exprT (litE []) = cT base := rfl

/-- Label of a base role. -/
def blab : Fin 6 → Lbl
  | 0 => .cnst
  | 1 => .numl
  | _ => .num

/-- Value of a base role. -/
def bval (β : Fin 6) (t : List ℕ) : ℕ := if 2 ≤ (β : ℕ) then t.getD (β - 2) 0 else 0

/-- Label of a tuple role. -/
def tlab : Fin 7 → Lbl
  | 0 => .union
  | 1 => .cnst
  | 2 => .numl
  | _ => .num

/-- Value of a tuple role. -/
def tval (ρ : Fin 7) (t : List ℕ) : ℕ := if 3 ≤ (ρ : ℕ) then t.getD (ρ - 3) 0 else 0

theorem valid_cT (t : List ℕ) (ht : t.length = 4) (q : List ℕ) :
    Valid (cT t) q ↔ ∃ β : Fin 6, q = brole β := by
  match t, ht with
  | [a, b, c, d], _ =>
  constructor
  · intro h
    match q, h with
    | [], _ => exact ⟨0, rfl⟩
    | [0], _ => exact ⟨1, rfl⟩
    | [0, 0], _ => exact ⟨2, rfl⟩
    | [0, 1], _ => exact ⟨3, rfl⟩
    | [0, 2], _ => exact ⟨4, rfl⟩
    | [0, 3], _ => exact ⟨5, rfl⟩
    | k :: q, h =>
      simp only [cT, numsT, Valid, List.length_cons, List.length_nil] at h
      obtain ⟨hk, h⟩ := h
      have : k = 0 := by omega
      subst this
      match q, h with
      | [], _ => exact ⟨1, rfl⟩
      | k' :: q', h =>
        simp only [List.getD_cons_zero, List.map_cons, List.map_nil, Valid, List.length_cons,
          List.length_nil] at h
        obtain ⟨hk', h⟩ := h
        match q', h with
        | [], _ =>
          interval_cases k'
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
        | k'' :: q'', h =>
          exfalso
          interval_cases k' <;> simp [numT, Valid] at h
  · rintro ⟨β, rfl⟩
    fin_cases β <;> simp [brole, cT, numsT, numT, Valid]

theorem sub_cT (t : List ℕ) (ht : t.length = 4) (β : Fin 6) :
    (sub (cT t) (brole β)).lab = blab β ∧ (sub (cT t) (brole β)).val = bval β t := by
  match t, ht with
  | [a, b, c, d], _ =>
  fin_cases β <;> simp [brole, cT, numsT, numT, sub, blab, bval, RTree.lab, RTree.val, dflt]

theorem trole_succ (β : Fin 6) : trole β.succ = 0 :: brole β := by
  fin_cases β <;> rfl

theorem valid_comb : ∀ (l : List (List ℕ)), (∀ t ∈ l, t.length = 4) → ∀ q,
    Valid (exprT (litE l)) q ↔
      (∃ i < l.length, ∃ ρ : Fin 7, q = rep i ++ trole ρ) ∨ ∃ β : Fin 6, q = rep l.length ++ brole β
  | [], _, q => by
    rw [exprT_litE_nil, valid_cT base rfl]
    simp
  | t :: l, hl, q => by
    have ht : t.length = 4 := hl t (by simp)
    have ih := valid_comb l (fun u hu => hl u (by simp [hu]))
    rw [exprT_litE_cons]
    constructor
    · intro h
      match q, h with
      | [], _ => exact Or.inl ⟨0, by simp, 0, rfl⟩
      | 0 :: q, h =>
        simp only [Valid, List.length_cons, List.length_nil, List.getD_cons_zero] at h
        obtain ⟨β, rfl⟩ := (valid_cT t ht q).mp h.2
        exact Or.inl ⟨0, by simp, β.succ, by simp [trole_succ]⟩
      | 1 :: q, h =>
        simp only [Valid, List.length_cons, List.length_nil, List.getD_cons_succ,
          List.getD_cons_zero] at h
        rcases (ih q).mp h.2 with ⟨i, hi, ρ, rfl⟩ | ⟨β, rfl⟩
        · exact Or.inl ⟨i + 1, by simp; omega, ρ, by simp⟩
        · exact Or.inr ⟨β, by simp⟩
      | (k + 2) :: q, h =>
        simp only [Valid, List.length_cons, List.length_nil] at h
        omega
    · rintro (⟨i, hi, ρ, rfl⟩ | ⟨β, rfl⟩)
      · cases i with
        | zero =>
          simp only [rep_zero, List.nil_append]
          rcases Fin.eq_zero_or_eq_succ ρ with rfl | ⟨β, rfl⟩
          · trivial
          · rw [trole_succ]
            exact ⟨by simp, (valid_cT t ht _).mpr ⟨β, rfl⟩⟩
        | succ i =>
          simp only [rep_succ, List.cons_append]
          exact ⟨by simp, (ih _).mpr (Or.inl ⟨i, by simp at hi; omega, ρ, rfl⟩)⟩
      · simp only [List.length_cons, rep_succ, List.cons_append]
        exact ⟨by simp, (ih _).mpr (Or.inr ⟨β, rfl⟩)⟩

theorem sub_rep : ∀ (l : List (List ℕ)) (i : ℕ), i ≤ l.length → ∀ q,
    sub (exprT (litE l)) (rep i ++ q) = sub (exprT (litE (l.drop i))) q
  | _, 0, _, q => by simp
  | [], i + 1, h, _ => by simp at h
  | t :: l, i + 1, h, q => by
    rw [exprT_litE_cons, rep_succ, List.cons_append, sub]
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons]
    exact sub_rep l i (by simp at h; omega) q

theorem sub_comb_t (l : List (List ℕ)) (hl : ∀ t ∈ l, t.length = 4) (i : ℕ) (hi : i < l.length)
    (ρ : Fin 7) : (sub (exprT (litE l)) (rep i ++ trole ρ)).lab = tlab ρ ∧
      (sub (exprT (litE l)) (rep i ++ trole ρ)).val = tval ρ l[i] := by
  rw [sub_rep l i hi.le, List.drop_eq_getElem_cons hi, exprT_litE_cons]
  rcases Fin.eq_zero_or_eq_succ ρ with rfl | ⟨β, rfl⟩
  · simp [trole, sub, tlab, tval, RTree.lab, RTree.val]
  · rw [trole_succ, sub]
    simp only [List.getD_cons_zero]
    have := sub_cT l[i] (hl _ (List.getElem_mem hi)) β
    refine ⟨?_, ?_⟩
    · rw [this.1]; fin_cases β <;> rfl
    · rw [this.2]; fin_cases β <;> simp [bval, tval]

theorem sub_comb_b (l : List (List ℕ)) (β : Fin 6) :
    (sub (exprT (litE l)) (rep l.length ++ brole β)).lab = blab β ∧
      (sub (exprT (litE l)) (rep l.length ++ brole β)).val = 0 := by
  rw [sub_rep l l.length le_rfl, List.drop_length, exprT_litE_nil]
  have := sub_cT base rfl β
  refine ⟨this.1, ?_⟩
  rw [this.2]
  fin_cases β <;> simp [bval, base]

end Proof
