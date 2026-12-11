import Proof.IsoPaths

/-!
# The interpreted structure is the encoding of the instance
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.Pcp

namespace Proof

open HTree

section Iso

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The node (path) or bit position of a tagged tuple. -/
noncomputable def φ' (t : Tg) (x : Fin 3 → A) : List ℕ ⊕ ℕ :=
  match t with
  | .tm p => .inl p.1
  | .cb h k ρ => .inl (holeOf h ++ (rep (idx (k, x)) ++ trole ρ))
  | .bs h β => .inl (holeOf h ++ (rep (items A).length ++ brole β))
  | .bt j => .inr j
  | .be => .inr (5 + rank (x 0))

theorem φ'_bs (h : Bool) (β : Fin 6) (x : Fin 3 → A) :
    φ' (.bs h β) x = .inl (holeOf h ++ (rep (items A).length ++ brole β)) := rfl

/-- The domain, semantically. -/
def Dom (t : Tg) (x : Fin 3 → A) : Prop :=
  match t with
  | .tm _ => x = fun _ => amin A
  | .cb _ k _ => ValidItem (k, x)
  | .bs _ _ => x = fun _ => amin A
  | .bt _ => x = fun _ => amin A
  | .be => x 1 = amin A ∧ x 2 = amin A

theorem allMin_iff (x : Fin 3 → A) :
    (minF 0 ⊓ (minF 1 ⊓ minF 2) : Ls.Formula (Fin 3)).Realize x ↔ x = fun _ => amin A := by
  simp only [Formula.realize_inf, realize_minF]
  constructor
  · rintro ⟨h0, h1, h2⟩; funext j; fin_cases j <;> assumption
  · rintro rfl; simp

theorem dom_iff (t : Tg) (x : Fin 3 → A) : (domFm t).Realize x ↔ Dom t x := by
  cases t with
  | tm p => exact allMin_iff x
  | cb h k ρ => simp only [domFm, Dom, realize_validF]; rfl
  | bs h β => exact allMin_iff x
  | bt j => exact allMin_iff x
  | be => simp [domFm, Dom]

/-! ### The number of bit positions -/

theorem tval_lt (k : Fin 5) (x : Fin 3 → A) (ρ : Fin 7) :
    tval ρ (tupleOf (k, x)) < 2 ^ (5 + Fintype.card A) := by
  have hv : ∀ a : A, vl a < 2 ^ (5 + Fintype.card A) := fun a =>
    Nat.pow_lt_pow_right (by norm_num) (by have := rank_lt_card a; omega)
  have h32 : (32 : ℕ) ≤ 2 ^ (5 + Fintype.card A) := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  fin_cases ρ <;> simp [tval, tupleOf] <;> (try split_ifs) <;> (try omega) <;>
    first | exact hv _ | (have := k.2; omega) | (positivity)

theorem B_eq : B (xA A) = 5 + Fintype.card A := by
  apply le_antisymm
  · obtain ⟨p, hp, e⟩ := mb_attained (instT (xA A))
    rw [B, ← e, Nat.size_le]
    rcases (valid_T A p).mp hp with hn | ⟨h, i, hi, ρ, rfl⟩ | ⟨h, β, rfl⟩
    · have := (sub_T_tm A ⟨p, hn⟩).2
      rw [this]
      calc tmVal ⟨p, hn⟩ < 32 := tmVal_lt _
        _ = 2 ^ 5 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    · have hv := valid_getElem i hi
      have hidx := idx_getElem i hi
      rw [← hidx, (sub_T_cb A h (items A)[i].1 (items A)[i].2 hv ρ).2]
      exact tval_lt _ _ ρ
    · rw [(sub_T_bs A h β).2]; positivity
  · obtain ⟨a, ha⟩ := rank_surj (A := A) (Fintype.card A - 1)
      (by have := Fintype.card_pos (α := A); omega)
    have hv : ValidItem ((4 : Fin 5), ![a, amin A, amin A]) := by simp [validItem_iff]
    have hp : Valid (instT (xA A)) (holeOf false ++ (rep (idx ((4 : Fin 5), ![a, amin A, amin A]))
        ++ trole 4)) :=
      (valid_T A _).mpr (Or.inr (Or.inl ⟨false, _, idx_lt hv, 4, rfl⟩))
    have := size_le_mb _ _ hp
    rw [(sub_T_cb A false 4 _ hv 4).2] at this
    simp only [tval, tupleOf] at this
    simp only [B]
    convert this using 1
    simp [vl, ha, Nat.size_pow]
    have := Fintype.card_pos (α := A)
    omega

theorem trole_inj {ρ ρ' : Fin 7} (h : trole ρ = trole ρ') : ρ = ρ' := by
  fin_cases ρ <;> fin_cases ρ' <;> simp_all [trole]

theorem brole_inj {β β' : Fin 6} (h : brole β = brole β') : β = β' := by
  fin_cases β <;> fin_cases β' <;> simp_all [brole]

theorem trole_eq_nil {ρ : Fin 7} : trole ρ = [] ↔ ρ = 0 := by
  fin_cases ρ <;> simp [trole]

theorem brole_eq_nil {β : Fin 6} : brole β = [] ↔ β = 0 := by
  fin_cases β <;> simp [brole]

/-! ### Bijectivity -/

theorem φ'_range (t : Tg) (x : Fin 3 → A) (hd : Dom t x) :
    (∀ p, φ' t x = .inl p → Valid (instT (xA A)) p) ∧
      (∀ b, φ' t x = .inr b → b < B (xA A)) := by
  rw [B_eq]
  cases t with
  | tm p =>
    refine ⟨fun q hq => ?_, fun b hb => by simp [φ'] at hb⟩
    simp only [φ', Sum.inl.injEq] at hq; subst hq
    exact (valid_T A _).mpr (Or.inl p.2)
  | cb h k ρ =>
    refine ⟨fun q hq => ?_, fun b hb => by simp [φ'] at hb⟩
    simp only [φ', Sum.inl.injEq] at hq; subst hq
    exact (valid_T A _).mpr (Or.inr (Or.inl ⟨h, _, idx_lt (a := (k, x)) hd, ρ, rfl⟩))
  | bs h β =>
    refine ⟨fun q hq => ?_, fun b hb => by simp [φ'] at hb⟩
    simp only [φ', Sum.inl.injEq] at hq; subst hq
    exact (valid_T A _).mpr (Or.inr (Or.inr ⟨h, β, rfl⟩))
  | bt j =>
    refine ⟨fun q hq => by simp [φ'] at hq, fun b hb => ?_⟩
    simp only [φ', Sum.inr.injEq] at hb; subst hb; omega
  | be =>
    refine ⟨fun q hq => by simp [φ'] at hq, fun b hb => ?_⟩
    simp only [φ', Sum.inr.injEq] at hb; subst hb
    have := rank_lt_card (x 0); omega

theorem φ'_inj (t : Tg) (x : Fin 3 → A) (t' : Tg) (x' : Fin 3 → A) (hd : Dom t x)
    (hd' : Dom t' x') (e : φ' t x = φ' t' x') : t = t' ∧ x = x' := by
  cases t with
  | tm p =>
    cases t' with
    | tm p' =>
      simp only [φ', Sum.inl.injEq] at e
      exact ⟨congrArg Tg.tm (Subtype.ext e), hd.trans hd'.symm⟩
    | cb h k ρ =>
      simp only [φ', Sum.inl.injEq] at e
      exact absurd (e ▸ List.prefix_append _ _) (node_not_hole_prefix p.2 h)
    | bs h β =>
      simp only [φ', Sum.inl.injEq] at e
      exact absurd (e ▸ List.prefix_append _ _) (node_not_hole_prefix p.2 h)
    | bt _ => simp [φ'] at e
    | be => simp [φ'] at e
  | cb h k ρ =>
    cases t' with
    | tm p' =>
      simp only [φ', Sum.inl.injEq] at e
      exact absurd (e.symm ▸ List.prefix_append _ _) (node_not_hole_prefix p'.2 h)
    | cb h' k' ρ' =>
      simp only [φ', Sum.inl.injEq] at e
      have hh := holes_eq_of_prefix e
      subst hh
      rw [List.append_cancel_left_eq, rep_append_eq _ _ _ _ (W_of_Z (Z_trole ρ))
        (W_of_Z (Z_trole ρ'))] at e
      have := idx_inj (a := (k, x)) (b := (k', x')) hd hd' e.1
      simp only [Prod.mk.injEq] at this
      rw [trole_inj e.2, this.1]
      exact ⟨rfl, this.2⟩
    | bs h' β =>
      simp only [φ', Sum.inl.injEq] at e
      have hh := holes_eq_of_prefix e
      subst hh
      rw [List.append_cancel_left_eq, rep_append_eq _ _ _ _ (W_of_Z (Z_trole ρ))
        (W_of_Z (Z_brole β))] at e
      have := idx_lt (a := (k, x)) hd
      omega
    | bt _ => simp [φ'] at e
    | be => simp [φ'] at e
  | bs h β =>
    cases t' with
    | tm p' =>
      simp only [φ', Sum.inl.injEq] at e
      exact absurd (e.symm ▸ List.prefix_append _ _) (node_not_hole_prefix p'.2 h)
    | cb h' k' ρ' =>
      simp only [φ', Sum.inl.injEq] at e
      have hh := holes_eq_of_prefix e
      subst hh
      rw [List.append_cancel_left_eq, rep_append_eq _ _ _ _ (W_of_Z (Z_brole β))
        (W_of_Z (Z_trole ρ'))] at e
      have := idx_lt (a := (k', x')) hd'
      omega
    | bs h' β' =>
      simp only [φ', Sum.inl.injEq] at e
      have hh := holes_eq_of_prefix e
      subst hh
      rw [List.append_cancel_left_eq, rep_append_eq _ _ _ _ (W_of_Z (Z_brole β))
        (W_of_Z (Z_brole β'))] at e
      rw [brole_inj e.2]
      exact ⟨rfl, hd.trans hd'.symm⟩
    | bt _ => simp [φ'] at e
    | be => simp [φ'] at e
  | bt j =>
    cases t' with
    | bt j' =>
      simp only [φ', Sum.inr.injEq] at e
      exact ⟨congrArg Tg.bt (Fin.ext e), hd.trans hd'.symm⟩
    | be => simp only [φ', Sum.inr.injEq] at e; omega
    | _ => simp [φ'] at e
  | be =>
    cases t' with
    | bt j' => simp only [φ', Sum.inr.injEq] at e; omega
    | be =>
      simp only [φ', Sum.inr.injEq, add_right_inj] at e
      have h0 := rank_inj e
      refine ⟨rfl, ?_⟩
      funext j; fin_cases j
      · exact h0
      · exact hd.1.trans hd'.1.symm
      · exact hd.2.trans hd'.2.symm
    | _ => simp [φ'] at e

theorem φ'_surj_node (p : List ℕ) (hp : Valid (instT (xA A)) p) :
    ∃ (t : Tg) (x : Fin 3 → A), Dom t x ∧ φ' t x = .inl p := by
  rcases (valid_T A p).mp hp with hn | ⟨h, i, hi, ρ, rfl⟩ | ⟨h, β, rfl⟩
  · exact ⟨.tm ⟨p, hn⟩, fun _ => amin A, rfl, rfl⟩
  · refine ⟨.cb h (items A)[i].1 ρ, (items A)[i].2, valid_getElem i hi, ?_⟩
    simp only [φ']
    rw [show ((items A)[i].1, (items A)[i].2) = (items A)[i] from rfl, idx_getElem i hi]
  · exact ⟨.bs h β, fun _ => amin A, rfl, rfl⟩

theorem φ'_surj_bit (b : ℕ) (hb : b < B (xA A)) :
    ∃ (t : Tg) (x : Fin 3 → A), Dom t x ∧ φ' t x = .inr b := by
  rw [B_eq] at hb
  by_cases h5 : b < 5
  · exact ⟨.bt ⟨b, h5⟩, fun _ => amin A, rfl, rfl⟩
  · obtain ⟨a, ha⟩ := rank_surj (A := A) (b - 5) (by omega)
    refine ⟨.be, ![a, amin A, amin A], ⟨rfl, rfl⟩, ?_⟩
    simp only [φ', Matrix.cons_val_zero, ha, Sum.inr.injEq]
    omega

/-! ### Relations -/

theorem lab_ok {α : Type} (l : Lbl) (t : Tg) (x : Fin 3 → A) (hd : Dom t x) (v : α → A) :
    (labF l t : Ls.Formula α).Realize v ↔
      ∃ p, φ' t x = .inl p ∧ (sub (instT (xA A)) p).lab = l := by
  cases t with
  | tm p => simp [labF, φ', (sub_T_tm A p).1]
  | cb h k ρ => simp [labF, φ', (sub_T_cb A h k x hd ρ).1]
  | bs h β => simp [labF, φ', (sub_T_bs A h β).1]
  | bt j => simp [labF, φ']
  | be => simp [labF, φ']

theorem pos_ok {α : Type} (t : Tg) (x : Fin 3 → A) (v : α → A) :
    (posF t : Ls.Formula α).Realize v ↔ ∃ b, φ' t x = .inr b := by
  cases t <;> simp [posF, φ']

theorem tm_hole_lt (p : TPath) (h : Bool) (q : List ℕ) :
    lexLt p.1 (holeOf h ++ q) ↔ lexLt p.1 (holeOf h) :=
  (lexLt_append_of_not_prefix _ _ q (node_not_hole_prefix p.2 h)).1

theorem hole_tm_lt (p : TPath) (h : Bool) (q : List ℕ) :
    lexLt (holeOf h ++ q) p.1 ↔ lexLt (holeOf h) p.1 :=
  (lexLt_append_of_not_prefix _ _ q (node_not_hole_prefix p.2 h)).2

theorem holes_lt {h h' : Bool} (hne : h ≠ h') (q q' : List ℕ) :
    lexLt (holeOf h ++ q) (holeOf h' ++ q') ↔ lexLt (holeOf h) (holeOf h') :=
  lexLt_two_holes (holes_not_prefix hne) (holes_not_prefix (Ne.symm hne)) q q'

theorem idx_eq_iff {a b : Item A} (ha : ValidItem a) (hb : ValidItem b) : idx a = idx b ↔ a = b :=
  ⟨idx_inj ha hb, fun e => e ▸ rfl⟩

theorem lt_ok {α : Type} (t t' : Tg) (c c' : Fin 3 → α) (v : α → A) (hd : Dom t (v ∘ c))
    (hd' : Dom t' (v ∘ c')) :
    (ltF c c' t t').Realize v ↔ ordφ (φ' t (v ∘ c)) (φ' t' (v ∘ c')) := by
  cases t with
  | tm p =>
    cases t' with
    | tm p' => simp [ltF, φ', ordφ]
    | cb h k ρ => simp [ltF, φ', ordφ, tm_hole_lt]
    | bs h β => simp [ltF, φ', ordφ, tm_hole_lt]
    | bt _ => simp [ltF, φ', ordφ]
    | be => simp [ltF, φ', ordφ]
  | cb h k ρ =>
    cases t' with
    | tm p' => simp [ltF, φ', ordφ, hole_tm_lt]
    | cb h' k' ρ' =>
      simp only [ltF, φ', ordφ]
      by_cases hh : h = h'
      · subst hh
        rw [if_pos rfl, lexLt_append_left, lexLt_rep _ _ _ _ (Z_trole ρ) (Z_trole ρ'),
          idx_lt_iff (a := (k, v ∘ c)) (b := (k', v ∘ c')) hd hd',
          idx_eq_iff (a := (k, v ∘ c)) (b := (k', v ∘ c')) hd hd']
        simp only [Formula.realize_sup, Formula.realize_inf, realize_itemLtF, realize_itemEqF,
          realize_tf]
      · rw [if_neg hh, holes_lt hh, realize_tf]
    | bs h' β =>
      simp only [ltF, φ', ordφ]
      by_cases hh : h = h'
      · subst hh
        rw [if_pos rfl, lexLt_append_left, lexLt_rep _ _ _ _ (Z_trole ρ) (Z_brole β)]
        have := idx_lt (a := (k, v ∘ c)) hd
        simp only [Formula.realize_top, true_iff]
        exact Or.inl this
      · rw [if_neg hh, holes_lt hh, realize_tf]
    | bt _ => simp [ltF, φ', ordφ]
    | be => simp [ltF, φ', ordφ]
  | bs h β =>
    cases t' with
    | tm p' => simp [ltF, φ', ordφ, hole_tm_lt]
    | cb h' k' ρ' =>
      simp only [ltF, φ', ordφ]
      by_cases hh : h = h'
      · subst hh
        rw [if_pos rfl, lexLt_append_left, lexLt_rep _ _ _ _ (Z_brole β) (Z_trole ρ')]
        have := idx_lt (a := (k', v ∘ c')) hd'
        simp only [Formula.realize_bot, false_iff, not_or, not_and]
        omega
      · rw [if_neg hh, holes_lt hh, realize_tf]
    | bs h' β' =>
      simp only [ltF, φ', ordφ]
      by_cases hh : h = h'
      · subst hh
        rw [if_pos rfl, lexLt_append_left, lexLt_append_left, realize_tf]
      · rw [if_neg hh, holes_lt hh, realize_tf]
    | bt _ => simp [ltF, φ', ordφ]
    | be => simp [ltF, φ', ordφ]
  | bt j =>
    cases t' with
    | bt j' => simp only [ltF, φ', ordφ, realize_tf]; exact Fin.lt_def
    | be => simp [ltF, φ', ordφ]; omega
    | _ => simp [ltF, φ', ordφ]
  | be =>
    cases t' with
    | bt j' => simp [ltF, φ', ordφ]; omega
    | be =>
      simp only [ltF, φ', ordφ, realize_oltF, Function.comp_apply, Nat.add_lt_add_iff_left]
      exact rank_lt_iff.symm
    | _ => simp [ltF, φ', ordφ]

theorem testBit_vl (a : A) (b : ℕ) : (vl a).testBit b = true ↔ b = 5 + rank a := by
  simp [vl, Nat.testBit_two_pow, eq_comm]

theorem tval_bit (k : Fin 5) (x : Fin 3 → A) (ρ : Fin 7) (b : ℕ) :
    (tval ρ (tupleOf (k, x))).testBit b = true ↔
      ((ρ : ℕ) = 3 ∧ (k.val + 1).testBit b = true) ∨ ((ρ : ℕ) = 4 ∧ b = 5 + rank (x 0)) ∨
      ((ρ : ℕ) = 5 ∧ ((k : ℕ) = 1 ∨ (k : ℕ) = 2 ∨ (k : ℕ) = 3) ∧ b = 5 + rank (x 1)) ∨
      ((ρ : ℕ) = 6 ∧ ((k : ℕ) = 1 ∨ (k : ℕ) = 2) ∧ b = 5 + rank (x 2)) := by
  fin_cases ρ <;> simp [tval, tupleOf, testBit_vl] <;> split_ifs <;> simp_all [testBit_vl]

theorem small_testBit {n b : ℕ} (hn : n < 32) (hb : 5 ≤ b) : n.testBit b = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn (by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb))

theorem bit_ok {α : Type} (t t' : Tg) (c c' : Fin 3 → α) (v : α → A) (hd : Dom t (v ∘ c)) :
    (bitF c c' t t').Realize v ↔ ∃ p b, φ' t (v ∘ c) = .inl p ∧ φ' t' (v ∘ c') = .inr b ∧
      (sub (instT (xA A)) p).val.testBit b = true := by
  cases t with
  | tm p =>
    cases t' with
    | bt j => simp [bitF, φ', (sub_T_tm A p).2]
    | be =>
      simp only [bitF, φ', Formula.realize_bot, false_iff, not_exists, not_and, Sum.inl.injEq,
        Sum.inr.injEq]
      rintro q b rfl rfl
      rw [(sub_T_tm A p).2, small_testBit (tmVal_lt p) (by omega)]
      simp
    | tm _ => simp [bitF, φ']
    | cb _ _ _ => simp [bitF, φ']
    | bs _ _ => simp [bitF, φ']
  | cb h k ρ =>
    cases t' with
    | bt j =>
      simp only [bitF, φ', realize_tf, Sum.inl.injEq, Sum.inr.injEq, exists_and_left,
        exists_eq_left', exists_eq_left]
      rw [(sub_T_cb A h k _ hd ρ).2, tval_bit]
      have := j.2
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
        · exact h
        all_goals omega
    | be =>
      simp only [bitF, φ', Sum.inl.injEq, Sum.inr.injEq, exists_and_left, exists_eq_left',
        exists_eq_left]
      rw [(sub_T_cb A h k _ hd ρ).2, tval_bit]
      have hb0 : (k.val + 1).testBit (5 + rank ((v ∘ c') 0)) = false :=
        small_testBit (by have := k.2; omega) (by omega)
      rw [hb0]
      have e : ∀ i, (5 + rank ((v ∘ c') 0) = 5 + rank ((v ∘ c) i)) ↔ v (c i) = v (c' 0) :=
        fun i => ⟨fun h => (rank_inj (by simpa using h)).symm, fun h => by simp [h]⟩
      rw [e 0, e 1, e 2]
      fin_cases ρ <;> simp <;> split_ifs <;> simp_all
    | tm _ => simp [bitF, φ']
    | cb _ _ _ => simp [bitF, φ']
    | bs _ _ => simp [bitF, φ']
  | bs h β =>
    simp only [bitF, φ'_bs, Sum.inl.injEq, Formula.realize_bot, false_iff, not_exists, not_and]
    rintro q b rfl -
    rw [(sub_T_bs A h β).2]; simp
  | bt j => simp [bitF, φ']
  | be => simp [bitF, φ']

theorem hh_eq {h h' : Bool} {q q' : List ℕ} {k0 : ℕ} :
    holeOf h' ++ q' = holeOf h ++ q ++ [k0] ↔ h = h' ∧ q' = q ++ [k0] := by
  constructor
  · intro e
    rw [List.append_assoc] at e
    have hh := holes_eq_of_prefix e
    subst hh
    exact ⟨rfl, List.append_cancel_left e⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem holeOf_ne_nil (h : Bool) : holeOf h ≠ [] := by cases h <;> simp [holeOf, h1, h2]

theorem tm_cmb (p : TPath) (h : Bool) (q : List ℕ) :
    (∃ k0, holeOf h ++ q = p.1 ++ [k0]) ↔ q = [] ∧ p.1 = (holeOf h).dropLast := by
  constructor
  · rintro ⟨k0, e⟩
    by_cases hq : q = []
    · subst hq
      simp only [List.append_nil] at e
      exact ⟨rfl, by rw [e]; simp⟩
    · exact absurd (prefix_of_append_eq hq e) (node_not_hole_prefix p.2 h)
  · rintro ⟨rfl, e⟩
    refine ⟨(holeOf h).getLast (holeOf_ne_nil h), ?_⟩
    rw [e, List.append_nil, List.dropLast_append_getLast]

theorem cmb_tm (p : TPath) (h : Bool) (q : List ℕ) (k0 : ℕ) : p.1 ≠ holeOf h ++ q ++ [k0] := by
  intro e
  apply node_not_hole_prefix p.2 h
  rw [e, List.append_assoc]
  exact List.prefix_append _ _

theorem rep_trole_nil (i : ℕ) (ρ : Fin 7) : rep i ++ trole ρ = [] ↔ i = 0 ∧ ρ = 0 := by
  rw [List.append_eq_nil_iff, trole_eq_nil]
  cases i <;> simp

theorem par_ok {α : Type} (t t' : Tg) (c c' : Fin 3 → α) (v : α → A) (hd : Dom t (v ∘ c))
    (hd' : Dom t' (v ∘ c')) :
    (parF c c' t t').Realize v ↔ ∃ p k, φ' t (v ∘ c) = .inl p ∧ φ' t' (v ∘ c') = .inl (p ++ [k]) := by
  have hpos := items_pos (A := A)
  cases t with
  | tm p =>
    cases t' with
    | tm p' => simp [parF, φ']
    | cb h k' ρ' =>
      simp only [parF, φ', Sum.inl.injEq, exists_and_left, exists_eq_left']
      rw [tm_cmb p h (rep (idx (k', v ∘ c')) ++ trole ρ'), rep_trole_nil]
      split_ifs with hc
      · rw [realize_isMinF]; simp only [hc, and_true, true_and]
        exact (idx_zero_iff (a := (k', v ∘ c')) hd').symm
      · simp only [Formula.realize_bot, false_iff]
        tauto
    | bs h β =>
      simp only [parF, φ', Sum.inl.injEq, exists_and_left, exists_eq_left', Formula.realize_bot,
        false_iff, not_exists]
      intro k0 e
      have := (tm_cmb p h (rep (items A).length ++ brole β)).mp ⟨k0, e⟩
      rw [List.append_eq_nil_iff] at this
      cases hL : (items A).length with
      | zero => omega
      | succ n => rw [hL] at this; simp at this
    | bt _ => simp [parF, φ']
    | be => simp [parF, φ']
  | cb h k ρ =>
    cases t' with
    | tm p' =>
      simp only [parF, φ', Sum.inl.injEq, exists_and_left, exists_eq_left', Formula.realize_bot,
        false_iff, not_exists]
      intro k0 e
      exact cmb_tm p' h _ k0 e
    | cb h' k' ρ' =>
      simp only [parF, φ', Sum.inl.injEq, exists_and_left, exists_eq_left', hh_eq]
      by_cases hh : h = h'
      · subst hh
        simp only [ite_true, true_and]
        simp only [rep_par _ _ _ _ _ (Z_trole ρ) (Z_trole ρ'), trole_eq_nil]
        split_ifs with h0 h1
        · rw [realize_succF, ← idx_succ_iff (a := (k, v ∘ c)) (b := (k', v ∘ c')) hd hd']
          obtain ⟨rfl, rfl⟩ := h0
          constructor
          · intro e; exact ⟨1, Or.inl ⟨rfl, rfl, e, rfl⟩⟩
          · rintro ⟨k0, ⟨-, -, e, -⟩ | ⟨-, e⟩⟩
            · exact e
            · simp [trole] at e
        · rw [realize_itemEqF, ← idx_eq_iff (a := (k, v ∘ c)) (b := (k', v ∘ c')) hd hd']
          obtain ⟨k0, e0⟩ := h1
          constructor
          · intro e; exact ⟨k0, Or.inr ⟨e.symm, e0⟩⟩
          · rintro ⟨k1, ⟨e1, -, -, e2⟩ | ⟨e, -⟩⟩
            · exact absurd ⟨e1, e2⟩ h0
            · exact e.symm
        · simp only [Formula.realize_bot, false_iff, not_exists]
          rintro k1 (⟨e1, -, -, e2⟩ | ⟨-, e⟩)
          · exact h0 ⟨e1, e2⟩
          · exact h1 ⟨k1, e⟩
      · simp [hh]
    | bs h' β =>
      simp only [parF, φ', Sum.inl.injEq, exists_and_left, exists_eq_left', hh_eq]
      have hi := idx_lt (a := (k, v ∘ c)) hd
      simp only [rep_par _ _ _ _ _ (Z_trole ρ) (Z_brole β), trole_eq_nil, brole_eq_nil]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl⟩ := hc
        rw [realize_isMaxF, ← idx_last_iff (a := (k, v ∘ c)) hd]
        constructor
        · intro e; exact ⟨rfl, 1, Or.inl ⟨rfl, rfl, e.symm, rfl⟩⟩
        · rintro ⟨-, k0, ⟨-, -, e, -⟩ | ⟨e, -⟩⟩
          · exact e.symm
          · omega
      · simp only [Formula.realize_bot, false_iff]
        rintro ⟨e, k0, ⟨e1, -, e2, e3⟩ | ⟨e2, -⟩⟩
        · exact hc ⟨e, e1, e3⟩
        · omega
    | bt _ => simp [parF, φ']
    | be => simp [parF, φ']
  | bs h β =>
    cases t' with
    | tm p' =>
      simp only [parF, φ'_bs, φ', Sum.inl.injEq, exists_and_left, exists_eq_left',
        Formula.realize_bot, false_iff, not_exists]
      intro k0 e
      exact cmb_tm p' h _ k0 e
    | cb h' k' ρ' =>
      simp only [parF, φ'_bs, φ', Sum.inl.injEq, exists_and_left, exists_eq_left', hh_eq,
        Formula.realize_bot, false_iff, not_exists]
      have hi := idx_lt (a := (k', v ∘ c')) hd'
      rintro ⟨-, k0, e⟩
      rw [rep_par _ _ _ _ _ (Z_brole β) (Z_trole ρ')] at e
      omega
    | bs h' β' =>
      simp only [parF, φ'_bs, Sum.inl.injEq, exists_and_left, exists_eq_left', hh_eq, realize_tf]
      simp only [rep_par _ _ _ _ _ (Z_brole β) (Z_brole β'), brole_eq_nil]
      constructor
      · rintro ⟨hh, k0, e⟩; exact ⟨hh, k0, Or.inr ⟨trivial, e⟩⟩
      · rintro ⟨hh, k0, ⟨-, -, e, -⟩ | ⟨-, e⟩⟩
        · omega
        · exact ⟨hh, k0, e⟩
    | bt _ => simp [parF, φ'_bs, φ']
    | be => simp [parF, φ'_bs, φ']
  | bt _ => simp [parF, φ']
  | be => simp [parF, φ']

/-! ### The isomorphism -/

theorem iso_A : Nonempty (interp.MapRel A ≃[Spec.L] encoding.Univ (xA A)) := by
  have hD : ∀ m : interp.MapRel A, Dom m.1.1 m.1.2 := fun m => (dom_iff _ _).mp m.2
  apply iso_of_paths (xA A) (interp.MapRel A) (fun m => φ' m.1.1 m.1.2)
  · intro m m' e
    obtain ⟨h1, h2⟩ := φ'_inj _ _ _ _ (hD m) (hD m') e
    exact Subtype.ext (Prod.ext h1 h2)
  · intro m; exact φ'_range _ _ (hD m)
  · intro p hp
    obtain ⟨t, x, hd, e⟩ := φ'_surj_node p hp
    exact ⟨⟨(t, x), (dom_iff t x).mpr hd⟩, e⟩
  · intro b hb
    obtain ⟨t, x, hd, e⟩ := φ'_surj_bit b hb
    exact ⟨⟨(t, x), (dom_iff t x).mpr hd⟩, e⟩
  · intro l m
    exact lab_ok l m.1.1 m.1.2 (hD m) _
  · intro m
    exact pos_ok m.1.1 m.1.2 _
  · intro m m'
    exact lt_ok (A := A) m.1.1 m'.1.1 (fun j => ((0 : Fin 2), j)) (fun j => ((1 : Fin 2), j)) _
      (hD m) (hD m')
  · intro m m'
    exact bit_ok (A := A) m.1.1 m'.1.1 (fun j => ((0 : Fin 2), j)) (fun j => ((1 : Fin 2), j)) _
      (hD m)
  · intro m m'
    exact par_ok (A := A) m.1.1 m'.1.1 (fun j => ((0 : Fin 2), j)) (fun j => ((1 : Fin 2), j)) _
      (hD m) (hD m')

end Iso

end Proof
