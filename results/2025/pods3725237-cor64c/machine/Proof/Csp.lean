import Proof.Construction

/-!
# Homomorphisms of `D2` into the canonical databases of `D1` are Boolean CSP solutions
-/

namespace Proof
open Problem Cslib.Logic.PL

variable {n1 : ℕ} {χ : Tri → ℕ}

theorem mem_D1 {a : Tri} : a ∈ D1 n1 ↔ ∃ j < 24 + 7 * n1, atom1 j = a := by
  simp [D1]

/-- Edge relation of the canonical database of `D1` for the choice `χ`. -/
def E (n1 : ℕ) (χ : Tri → ℕ) (x c y : ℕ) : Prop := ∃ a ∈ D1 n1, a.1 = x ∧ a.2.2 = y ∧ χ a = c

def Valid (n1 : ℕ) (χ : Tri → ℕ) : Prop := ∀ a ∈ D1 n1, χ a ∈ a.2.1

theorem E_iff (hχ : Valid n1 χ) {x c y : ℕ} :
    E n1 χ x c y ↔ own c < 24 + 7 * n1 ∧ (atom1 (own c)).1 = x ∧ (atom1 (own c)).2.2 = y ∧
      χ (atom1 (own c)) = c := by
  constructor
  · rintro ⟨a, ha, rfl, rfl, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_D1.1 ha
    have := ((atom1_spec hj).2.1 _ (hχ _ ha)).2.2
    rw [this]
    exact ⟨hj, rfl, rfl, rfl⟩
  · rintro ⟨hj, h1, h2, h3⟩
    exact ⟨atom1 (own c), mem_D1.2 ⟨_, hj, rfl⟩, h1, h2, h3⟩

theorem E_zero (hχ : Valid n1 χ) {x y : ℕ} : ¬ E n1 χ x 0 y := by
  rintro ⟨a, ha, _, _, h⟩
  obtain ⟨j, hj, rfl⟩ := mem_D1.1 ha
  have := ((atom1_spec hj).2.1 _ (hχ _ ha)).1
  omega

theorem χ_single (hχ : Valid n1 χ) {j : ℕ} (hj : j < 24 + 7 * n1) {c : ℕ}
    (h : (atom1 j).2.1 = [c]) : χ (atom1 j) = c := by
  have := hχ _ (mem_D1.2 ⟨j, hj, rfl⟩)
  rw [h, List.mem_singleton] at this
  exact this

theorem E_table (hχ : Valid n1 χ) {t r x y : ℕ} (ht : t < 8) (hr : r < 3) :
    E n1 χ x (1 + 3 * t + r) y ↔ x = 6 + 2 * t ∧ y = vnode (tbit t r) := by
  rw [E_iff hχ]
  have hown : own (1 + 3 * t + r) = 3 * t + r := by unfold own; split_ifs <;> omega
  have h3 : (3 * t + r) / 3 = t := by omega
  have h3' : (3 * t + r) % 3 = r := by omega
  have hj : 3 * t + r < 24 + 7 * n1 := by omega
  have hc := χ_single hχ hj (c := 1 + (3 * t + r)) (by rw [atom1_lt (by omega)]; rfl)
  rw [hown, atom1_lt (by omega)]
  rw [atom1_lt (by omega)] at hc
  simp only [tableTri, h3, h3'] at hc ⊢
  constructor
  · rintro ⟨_, h1, h2, _⟩
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hj, rfl, rfl, by rw [hc]; omega⟩

theorem atom1_reader (i r : ℕ) (hr : r < 7) : atom1 (24 + 7 * i + r) = readerTri (7 * i + r) := by
  rw [atom1_ge (by omega)]
  congr 1
  omega

theorem own_reader (i o : ℕ) (ho : o < 8) : own (25 + 8 * i + o) = 24 + 7 * i + (o - 1) := by
  unfold own
  split_ifs <;> omega

theorem readerTri_eq (i r : ℕ) (hr : r < 7) :
    readerTri (7 * i + r) =
      if r = 0 then (22 + 6 * i, [25 + 8 * i, 26 + 8 * i], 4)
      else if r = 1 then (22 + 6 * i, [27 + 8 * i], 0)
      else if r = 2 then (22 + 6 * i, [28 + 8 * i], 2)
      else if r = 3 then (24 + 6 * i, [29 + 8 * i], 4)
      else if r = 4 then (24 + 6 * i, [30 + 8 * i], 2)
      else if r = 5 then (26 + 6 * i, [31 + 8 * i], 4)
      else (26 + 6 * i, [32 + 8 * i], 0) := by
  have h1 : (7 * i + r) % 7 = r := by omega
  have h2 : (7 * i + r) / 7 = i := by omega
  simp only [readerTri, h1, h2]

/-- The universal choice for the `i`-th universal variable. -/
def sig (χ : Tri → ℕ) (i : ℕ) : Bool := decide (χ (atom1 (24 + 7 * i)) = 25 + 8 * i)

theorem E_reader (hχ : Valid n1 χ) {i o x y : ℕ} (hi : i < n1) (ho : o < 8) :
    E n1 χ x (25 + 8 * i + o) y ↔
      (if o = 0 then sig χ i = true ∧ x = 22 + 6 * i ∧ y = 4
      else if o = 1 then sig χ i = false ∧ x = 22 + 6 * i ∧ y = 4
      else if o = 2 then x = 22 + 6 * i ∧ y = 0
      else if o = 3 then x = 22 + 6 * i ∧ y = 2
      else if o = 4 then x = 24 + 6 * i ∧ y = 4
      else if o = 5 then x = 24 + 6 * i ∧ y = 2
      else if o = 6 then x = 26 + 6 * i ∧ y = 4
      else x = 26 + 6 * i ∧ y = 0) := by
  rw [E_iff hχ, own_reader i o ho, atom1_reader i _ (by omega), readerTri_eq i _ (by omega)]
  have hj : 24 + 7 * i + (o - 1) < 24 + 7 * n1 := by omega
  have hv := hχ _ (mem_D1.2 ⟨_, hj, rfl⟩)
  rw [atom1_reader i _ (by omega), readerTri_eq i _ (by omega)] at hv
  have hs : sig χ i = decide (χ (readerTri (7 * i)) = 25 + 8 * i) := by
    unfold sig
    rw [show 24 + 7 * i = 24 + 7 * i + 0 by rfl, atom1_reader i 0 (by omega)]
    rfl
  have hr0 := readerTri_eq i 0 (by omega)
  simp only [Nat.add_zero, if_pos rfl] at hr0
  interval_cases o <;> simp only [hs, hr0] at hv ⊢ <;> simp at hv ⊢ <;> omega

/-! ## Constraints -/

def AOK (n1 : ℕ) (χ : Tri → ℕ) (h : ℕ → ℕ) (d : Tri) : Prop :=
  ∃ l ∈ d.2.1, E n1 χ (h d.1) l (h d.2.2)

theorem vnode_inj {a b : Bool} (h : vnode a = vnode b) : a = b := by
  cases a <;> cases b <;> simp_all [vnode]

theorem con_sat_iff (hχ : Valid n1 χ) (c : Con) (h : ℕ → ℕ) :
    (∀ d ∈ conTris c, AOK n1 χ h d) ↔ ∃ t < 8, h (tvar c.2.1 c.2.2.1 c.2.2.2) = 6 + 2 * t ∧
      h c.2.1 = vnode (tbit t 0) ∧ h c.2.2.1 = vnode (tbit t 1) ∧ h c.2.2.2 = vnode (tbit t 2) ∧
      tbit t 2 = c.1.eval (tbit t 0) (tbit t 1) := by
  simp only [conTris, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    AOK]
  constructor
  · rintro ⟨⟨l1, hl1, he1⟩, ⟨l2, hl2, he2⟩, ⟨l3, hl3, he3⟩⟩
    rcases hl1 with rfl | hl1
    · exact (E_zero hχ he1).elim
    rcases hl2 with rfl | hl2
    · exact (E_zero hχ he2).elim
    rcases hl3 with rfl | hl3
    · exact (E_zero hχ he3).elim
    obtain ⟨t, ht, rfl, hop⟩ := mem_opLetters hl1
    simp only [role1, role2, List.mem_map, List.mem_range] at hl2 hl3
    obtain ⟨t2, ht2, rfl⟩ := hl2
    obtain ⟨t3, ht3, rfl⟩ := hl3
    rw [show 1 + 3 * t = 1 + 3 * t + 0 by rfl, E_table hχ ht (by omega)] at he1
    rw [show 2 + 3 * t2 = 1 + 3 * t2 + 1 by omega, E_table hχ ht2 (by omega)] at he2
    rw [show 3 + 3 * t3 = 1 + 3 * t3 + 2 by omega, E_table hχ ht3 (by omega)] at he3
    have e2 : t2 = t := by omega
    have e3 : t3 = t := by omega
    rw [e2] at he2
    rw [e3] at he3
    exact ⟨t, ht, he1.1, he1.2, he2.2, he3.2, hop⟩
  · rintro ⟨t, ht, hw, hx, hy, hz, hop⟩
    refine ⟨⟨1 + 3 * t, ?_, ?_⟩, ⟨2 + 3 * t, ?_, ?_⟩, ⟨3 + 3 * t, ?_, ?_⟩⟩
    · simp only [List.mem_cons, opLetters, List.mem_map, List.mem_filter, List.mem_range,
        beq_iff_eq]
      exact .inr ⟨t, ⟨ht, hop⟩, rfl⟩
    · rw [show 1 + 3 * t = 1 + 3 * t + 0 by rfl, E_table hχ ht (by omega)]
      exact ⟨hw, hx⟩
    · simp only [List.mem_cons, role1, List.mem_map, List.mem_range]
      exact .inr ⟨t, ht, rfl⟩
    · rw [show 2 + 3 * t = 1 + 3 * t + 1 by omega, E_table hχ ht (by omega)]
      exact ⟨hw, hy⟩
    · simp only [List.mem_cons, role2, List.mem_map, List.mem_range]
      exact .inr ⟨t, ht, rfl⟩
    · rw [show 3 + 3 * t = 1 + 3 * t + 2 by omega, E_table hχ ht (by omega)]
      exact ⟨hw, hz⟩

theorem reader_sat (hχ : Valid n1 χ) {i : ℕ} (hi : i < n1) (h : ℕ → ℕ)
    (hr : ∀ d ∈ readerTris2 i, AOK n1 χ h d) : h (bv i) = vnode (sig χ i) := by
  simp only [readerTris2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AOK] at hr
  obtain ⟨⟨l1, hl1, he1⟩, ⟨l2, hl2, he2⟩, ⟨l3, hl3, he3⟩, ⟨l4, hl4, he4⟩⟩ := hr
  rcases hl1 with rfl | rfl | rfl
  · exact (E_zero hχ he1).elim
  all_goals rcases hl2 with rfl | rfl | rfl
  all_goals try exact (E_zero hχ he2).elim
  all_goals rcases hl3 with rfl | rfl | rfl
  all_goals try exact (E_zero hχ he3).elim
  all_goals rcases hl4 with rfl | rfl | rfl
  all_goals try exact (E_zero hχ he4).elim
  all_goals
    first
    | rw [show 25 + 8 * i = 25 + 8 * i + 0 by rfl, E_reader hχ hi (by omega)] at he1
    | rw [show 29 + 8 * i = 25 + 8 * i + 4 by omega, E_reader hχ hi (by omega)] at he1
  all_goals
    first
    | rw [show 27 + 8 * i = 25 + 8 * i + 2 by omega, E_reader hχ hi (by omega)] at he2
    | rw [show 30 + 8 * i = 25 + 8 * i + 5 by omega, E_reader hχ hi (by omega)] at he2
  all_goals
    first
    | rw [show 26 + 8 * i = 25 + 8 * i + 1 by omega, E_reader hχ hi (by omega)] at he3
    | rw [show 31 + 8 * i = 25 + 8 * i + 6 by omega, E_reader hχ hi (by omega)] at he3
  all_goals
    first
    | rw [show 28 + 8 * i = 25 + 8 * i + 3 by omega, E_reader hχ hi (by omega)] at he4
    | rw [show 32 + 8 * i = 25 + 8 * i + 7 by omega, E_reader hχ hi (by omega)] at he4
  all_goals simp only [if_pos, if_neg, OfNat.ofNat_ne_zero, ne_eq, OfNat.ofNat_ne_one,
    not_false_eq_true, reduceIte, Nat.reduceEqDiff] at he1 he2 he3 he4
  all_goals cases hs : sig χ i <;>
    simp only [hs, vnode, Bool.false_eq_true, ite_true, ite_false, true_and, false_and,
      reduceCtorEq] at he1 he2 he3 he4 ⊢ <;> omega

/-! ## From homomorphisms to Boolean assignments and back -/

def code (a b c : Bool) : ℕ := a.toNat + 2 * b.toNat + 4 * c.toNat

theorem code_spec (a b c : Bool) : code a b c < 8 ∧ tbit (code a b c) 0 = a ∧
    tbit (code a b c) 1 = b ∧ tbit (code a b c) 2 = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem decide_vnode (b : Bool) : decide (vnode b = 0) = b := by
  cases b <;> simp [vnode]

/-- The homomorphism built from a Boolean assignment, by decoding variable names. -/
def hdec (β : ℕ → Bool) (v : ℕ) : ℕ :=
  if (Nat.unpair (v / 2)).1 = 3 then
    6 + 2 * code (β (Nat.unpair (Nat.unpair (v / 2)).2).1)
      (β (Nat.unpair (Nat.unpair (Nat.unpair (v / 2)).2).2).1)
      (β (Nat.unpair (Nat.unpair (Nat.unpair (v / 2)).2).2).2)
  else if (Nat.unpair (v / 2)).1 = 4 then
    (if β (bv (Nat.unpair (Nat.unpair (v / 2)).2).1) then
      22 + 6 * (Nat.unpair (Nat.unpair (v / 2)).2).1
    else 24 + 6 * (Nat.unpair (Nat.unpair (v / 2)).2).1)
  else if (Nat.unpair (v / 2)).1 = 6 then
    (if β (bv (Nat.unpair (Nat.unpair (v / 2)).2).1) then
      26 + 6 * (Nat.unpair (Nat.unpair (v / 2)).2).1
    else 22 + 6 * (Nat.unpair (Nat.unpair (v / 2)).2).1)
  else if (Nat.unpair (v / 2)).1 = 5 ∨ (Nat.unpair (v / 2)).1 = 7 then 4
  else vnode (β v)

theorem vid_div (tag a b : ℕ) : vid tag a b / 2 = Nat.pair tag (Nat.pair a b) := by
  unfold vid; omega

theorem hdec_tvar (β : ℕ → Bool) (x y z : ℕ) :
    hdec β (tvar x y z) = 6 + 2 * code (β x) (β y) (β z) := by
  simp [hdec, tvar, vid_div]

theorem hdec_val (β : ℕ → Bool) {v : ℕ} (hv : IsVal v) : hdec β v = vnode (β v) := by
  obtain ⟨tag, ht, a, b, rfl⟩ := hv
  simp only [hdec, vid_div, Nat.unpair_pair]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem hdec_r1 (β : ℕ → Bool) (i : ℕ) :
    hdec β (vid 4 i 0) = if β (bv i) then 22 + 6 * i else 24 + 6 * i := by
  simp [hdec, vid_div]

theorem hdec_r3 (β : ℕ → Bool) (i : ℕ) :
    hdec β (vid 6 i 0) = if β (bv i) then 26 + 6 * i else 22 + 6 * i := by
  simp [hdec, vid_div]

theorem hdec_w (β : ℕ → Bool) (i : ℕ) : hdec β (vid 5 i 0) = 4 ∧ hdec β (vid 7 i 0) = 4 := by
  simp [hdec, vid_div]

theorem holdsFor_iff_aok (d2 : List Tri) :
    HoldsFor (D1 n1) d2 χ ↔ ∃ h : ℕ → ℕ, ∀ d ∈ d2, AOK n1 χ h d := by
  unfold HoldsFor AOK E
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun d hd => ?_⟩
    obtain ⟨a, ha, h1, h2, h3⟩ := hh d hd
    exact ⟨χ a, h3, a, ha, h1, h2, rfl⟩
  · rintro ⟨h, hh⟩
    refine ⟨h, fun d hd => ?_⟩
    obtain ⟨l, hl, a, ha, h1, h2, rfl⟩ := hh d hd
    exact ⟨a, ha, h1, h2, hl⟩

theorem holdsFor_iff_csp (hχ : Valid n1 χ) (L : List ℕ) (toks : List (QBF.Kind × ℕ)) :
    HoldsFor (D1 n1) (D2 n1 L toks) χ ↔ ∃ β : ℕ → Bool,
      (∀ c ∈ allCons L toks, β c.2.2.2 = c.1.eval (β c.2.1) (β c.2.2.1)) ∧
      ∀ i < n1, β (bv i) = sig χ i := by
  rw [holdsFor_iff_aok]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun v => decide (h v = 0), fun c hc => ?_, fun i hi => ?_⟩
    · have := (con_sat_iff hχ c h).1 fun d hd => hh d
        (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hd⟩))
      obtain ⟨t, _, _, hx, hy, hz, hop⟩ := this
      simp only [hx, hy, hz, decide_vnode]
      exact hop
    · have := reader_sat hχ hi h fun d hd => hh d
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hd⟩))
      simp only [this, decide_vnode]
  · rintro ⟨β, hβ, hσ⟩
    refine ⟨hdec β, fun d hd => ?_⟩
    simp only [D2, List.mem_append, List.mem_flatMap, List.mem_range] at hd
    rcases hd with ⟨c, hc, hd⟩ | ⟨i, hi, hd⟩
    · have hv := allCons_isVal hc
      obtain ⟨ht, h0, h1, h2⟩ := code_spec (β c.2.1) (β c.2.2.1) (β c.2.2.2)
      refine (con_sat_iff hχ c (hdec β)).2 ⟨_, ht, hdec_tvar _ _ _ _, ?_, ?_, ?_, ?_⟩ d hd
      · rw [hdec_val β hv.1, h0]
      · rw [hdec_val β hv.2.1, h1]
      · rw [hdec_val β hv.2.2, h2]
      · rw [h0, h1, h2]
        exact hβ c hc
    · have hs := hσ i hi
      have hb : hdec β (bv i) = vnode (sig χ i) := by rw [hdec_val β (isVal_bv i), hs]
      obtain ⟨hw5, hw7⟩ := hdec_w β i
      simp only [readerTris2, List.mem_cons, List.not_mem_nil, or_false] at hd
      unfold AOK
      rcases hd with rfl | rfl | rfl | rfl <;>
        simp only [hdec_r1, hdec_r3, hw5, hw7, hb, hs] <;>
        cases hsg : sig χ i <;> simp only [List.mem_cons, ite_true, ite_false, vnode,
          Bool.false_eq_true, exists_eq_or_imp, E_zero hχ, false_or, exists_eq_left,
          List.not_mem_nil, or_false, exists_eq_or_imp]
      · rw [show 29 + 8 * i = 25 + 8 * i + 4 by omega, E_reader hχ hi (by omega)]
        simp
      · rw [show 25 + 8 * i = 25 + 8 * i + 0 by rfl, E_reader hχ hi (by omega)]
        simp [hsg]
      · rw [show 30 + 8 * i = 25 + 8 * i + 5 by omega, E_reader hχ hi (by omega)]
        simp
      · rw [show 27 + 8 * i = 25 + 8 * i + 2 by omega, E_reader hχ hi (by omega)]
        simp
      · rw [show 26 + 8 * i = 25 + 8 * i + 1 by omega, E_reader hχ hi (by omega)]
        simp [hsg]
      · rw [show 31 + 8 * i = 25 + 8 * i + 6 by omega, E_reader hχ hi (by omega)]
        simp
      · rw [show 28 + 8 * i = 25 + 8 * i + 3 by omega, E_reader hχ hi (by omega)]
        simp
      · rw [show 32 + 8 * i = 25 + 8 * i + 7 by omega, E_reader hχ hi (by omega)]
        simp

end Proof
