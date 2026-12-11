import Proof.Lang

/-!
# The shape of encoded words

Facts about the list of digits `Enc.ds`, the carries, and the letters of `Enc.fmt cs` by
index.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

variable {A : Type} [Language.wtile.Structure A] [Finite A]

/-! ### Lists of uniform blocks -/

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk a (by simp), ih (fun b hb => hk b (by simp [hb])), Nat.succ_mul]
    omega

theorem getElem_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ a ∈ l, (f a).length = k) :
    ∀ (i j : ℕ) (hi : i < l.length) (hj : j < k),
      ∃ h : i * k + j < (l.flatMap f).length,
        (l.flatMap f)[i * k + j] = (f l[i])[j]'(by rw [hk _ (List.getElem_mem hi)]; exact hj) := by
  induction l with
  | nil => intro i j hi; simp at hi
  | cons a l ih =>
    intro i j hi hj
    have hka := hk a (by simp)
    have hl := length_flatMap_const l f k (fun b hb => hk b (by simp [hb]))
    rcases i with _ | i
    · refine ⟨by simp [hl, hka]; omega, ?_⟩
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    · obtain ⟨h1, h2⟩ := ih (fun b hb => hk b (by simp [hb])) i j (by simpa using hi) hj
      refine ⟨by simp [hl, hka]; simp at hi; nlinarith, ?_⟩
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hka]; nlinarith)]
      have e : (i + 1) * k + j - (f a).length = i * k + j := by rw [hka, Nat.succ_mul]; omega
      simp only [e]
      exact h2

/-! ### Digits -/

section Lin

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

theorem isLinOrd_rev : IsLinOrd (fun a b : A => WTLe b a) :=
  ⟨fun a => hlin.1 a, fun _ _ _ h1 h2 => hlin.2.1 _ _ _ h2 h1,
    fun _ _ h1 h2 => hlin.2.2.1 _ _ h2 h1, fun a b => hlin.2.2.2 b a⟩

theorem ds_spec : (ds (A := A)).Nodup ∧ (∀ x, x ∈ ds (A := A) ↔ WTDig x) ∧
    (ds (A := A)).Pairwise (fun a b => WTLe b a) := by
  have h := Wd.exists_sorted (isLinOrd_rev hlin) (fun x : A => WTDig x)
  unfold ds
  rw [dif_pos h]
  exact h.choose_spec

theorem ds_nodup : (ds (A := A)).Nodup := (ds_spec hlin).1

theorem mem_ds (x : A) : x ∈ ds (A := A) ↔ WTDig x := (ds_spec hlin).2.1 x

theorem ds_dig (o : ℕ) (ho : o < (ds (A := A)).length) : WTDig (ds (A := A))[o] :=
  (mem_ds hlin _).mp (List.getElem_mem ho)

theorem ds_le_iff {i j : ℕ} (hi : i < (ds (A := A)).length) (hj : j < (ds (A := A)).length) :
    WTLe (ds (A := A))[j] (ds (A := A))[i] ↔ i ≤ j :=
  Wd.sorted_le_iff (isLinOrd_rev hlin) (ds_nodup hlin) (ds_spec hlin).2.2 hi hj

theorem ds_inj {i j : ℕ} (hi : i < (ds (A := A)).length) (hj : j < (ds (A := A)).length)
    (h : (ds (A := A))[i] = (ds (A := A))[j]) : i = j :=
  (List.Nodup.getElem_inj_iff (ds_nodup hlin)).mp h

theorem ds_lt_iff {i j : ℕ} (hi : i < (ds (A := A)).length) (hj : j < (ds (A := A)).length) :
    Wd.Lt (ds (A := A))[j] (ds (A := A))[i] ↔ i < j := by
  unfold Wd.Lt
  rw [ds_le_iff hlin hi hj]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · exact h
    · exact absurd rfl h2
  · intro h
    exact ⟨by omega, fun he => by have := ds_inj hlin hj hi he; omega⟩

theorem exists_ds {x : A} (hx : WTDig x) : ∃ o, ∃ ho : o < (ds (A := A)).length,
    (ds (A := A))[o] = x := by
  obtain ⟨o, ho, he⟩ := List.mem_iff_getElem.mp ((mem_ds hlin x).mpr hx)
  exact ⟨o, ho, he⟩

theorem dmax_iff (d : A) : DMax d ↔ ∃ h : 0 < (ds (A := A)).length, d = (ds (A := A))[0] := by
  constructor
  · rintro ⟨hd, hmax⟩
    obtain ⟨o, ho, rfl⟩ := exists_ds hlin hd
    refine ⟨by omega, ?_⟩
    have := (ds_le_iff hlin (i := 0) (j := o) (by omega) ho).mp
    have h2 := hmax _ (ds_dig hlin 0 (by omega))
    have h3 := (ds_le_iff hlin (i := o) (j := 0) ho (by omega)).mp h2
    have : o = 0 := by omega
    subst this
    rfl
  · rintro ⟨h, rfl⟩
    refine ⟨ds_dig hlin 0 h, fun e he => ?_⟩
    obtain ⟨o, ho, rfl⟩ := exists_ds hlin he
    exact (ds_le_iff hlin h ho).mpr (Nat.zero_le _)

theorem dmin_iff (d : A) : DMin d ↔ ∃ h : 0 < (ds (A := A)).length,
    d = (ds (A := A))[(ds (A := A)).length - 1] := by
  constructor
  · rintro ⟨hd, hmin⟩
    obtain ⟨o, ho, rfl⟩ := exists_ds hlin hd
    refine ⟨by omega, ?_⟩
    have h2 := hmin _ (ds_dig hlin ((ds (A := A)).length - 1) (by omega))
    have h3 := (ds_le_iff hlin (i := (ds (A := A)).length - 1) (j := o) (by omega) ho).mp h2
    have : o = (ds (A := A)).length - 1 := by omega
    subst this
    rfl
  · rintro ⟨h, rfl⟩
    refine ⟨ds_dig hlin _ (by omega), fun e he => ?_⟩
    obtain ⟨o, ho, rfl⟩ := exists_ds hlin he
    exact (ds_le_iff hlin ho (by omega)).mpr (by omega)

theorem dpred_iff (o : ℕ) (ho : o < (ds (A := A)).length) (d' : A) :
    DPred (ds (A := A))[o] d' ↔ ∃ h : o + 1 < (ds (A := A)).length, d' = (ds (A := A))[o + 1] := by
  constructor
  · rintro ⟨hd', hlt, hmax⟩
    obtain ⟨o', ho', rfl⟩ := exists_ds hlin hd'
    have h1 := (ds_lt_iff hlin ho ho').mp hlt
    refine ⟨by omega, ?_⟩
    have h2 := hmax _ (ds_dig hlin (o + 1) (by omega)) ((ds_lt_iff hlin ho (by omega)).mpr (by omega))
    have h3 := (ds_le_iff hlin (i := o') (j := o + 1) ho' (by omega)).mp h2
    have : o' = o + 1 := by omega
    subst this
    rfl
  · rintro ⟨h, rfl⟩
    refine ⟨ds_dig hlin _ h, (ds_lt_iff hlin ho h).mpr (by omega), fun e he hlt => ?_⟩
    obtain ⟨o', ho', rfl⟩ := exists_ds hlin he
    have := (ds_lt_iff hlin ho ho').mp hlt
    exact (ds_le_iff hlin h ho').mpr (by omega)

theorem noDig_iff : NoDig (A := A) ↔ (ds (A := A)).length = 0 := by
  constructor
  · intro h
    by_contra hc
    exact h _ (ds_dig hlin 0 (by omega))
  · intro h e he
    obtain ⟨o, ho, -⟩ := exists_ds hlin he
    omega

/-! ### Carries -/

theorem carry_zero (s : A → Prop) (h : 0 < (ds (A := A)).length) : Wd.carry s (ds (A := A))[0] := by
  intro e he hlt
  obtain ⟨o, ho, rfl⟩ := exists_ds hlin he
  have := (ds_lt_iff hlin ho h).mp hlt
  omega

theorem carry_succ (s : A → Prop) (o : ℕ) (h : o + 1 < (ds (A := A)).length) :
    Wd.carry s (ds (A := A))[o + 1] ↔ Wd.carry s (ds (A := A))[o] ∧ s (ds (A := A))[o] := by
  constructor
  · intro hc
    refine ⟨fun e he hlt => hc e he ?_, hc _ (ds_dig hlin o (by omega))
      ((ds_lt_iff hlin (by omega) h).mpr (by omega))⟩
    obtain ⟨o', ho', rfl⟩ := exists_ds hlin he
    have := (ds_lt_iff hlin ho' (by omega)).mp hlt
    exact (ds_lt_iff hlin ho' h).mpr (by omega)
  · rintro ⟨hc, hs⟩ e he hlt
    obtain ⟨o', ho', rfl⟩ := exists_ds hlin he
    have := (ds_lt_iff hlin ho' h).mp hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ this) with h' | rfl
    · exact hc _ he ((ds_lt_iff hlin ho' (by omega)).mpr h')
    · exact hs

/-- All digits are in `s`. -/
def AllOnes (s : A → Prop) : Prop := ∀ d, WTDig d → s d

theorem allOnes_iff (s : A → Prop) (h : 0 < (ds (A := A)).length) :
    AllOnes s ↔ Wd.carry s (ds (A := A))[(ds (A := A)).length - 1] ∧
      s (ds (A := A))[(ds (A := A)).length - 1] := by
  constructor
  · intro ha
    exact ⟨fun e he _ => ha e he, ha _ (ds_dig hlin _ (by omega))⟩
  · rintro ⟨hc, hs⟩ e he
    obtain ⟨o, ho, rfl⟩ := exists_ds hlin he
    by_cases hlast : o = (ds (A := A)).length - 1
    · subst hlast
      exact hs
    · exact hc _ he ((ds_lt_iff hlin (i := o) (j := (ds (A := A)).length - 1) ho
        (by omega)).mpr (by omega))

theorem allOnes_of_noDig (s : A → Prop) (h : (ds (A := A)).length = 0) : AllOnes s := by
  intro e he
  exact absurd ((noDig_iff hlin).mpr h) (fun hn => hn e he)

end Lin

/-! ### The letters of an encoded word -/

open Classical in
theorem cellL_length (c : Cell A) : (cellL c).length = (ds (A := A)).length + 1 := by
  simp [cellL]

theorem fmt_length (cs : List (Cell A)) :
    (fmt cs).length = cs.length * ((ds (A := A)).length + 1) + 2 := by
  simp only [fmt, List.length_cons, List.length_append, List.length_singleton]
  rw [length_flatMap_const cs cellL _ (fun c _ => cellL_length c)]
  simp

theorem fmt_zero (cs : List (Cell A)) : (fmt cs)[0]'(by rw [fmt_length]; omega) = .dollar := by
  simp [fmt]

theorem fmt_last (cs : List (Cell A)) :
    (fmt cs)[cs.length * ((ds (A := A)).length + 1) + 1]'(by rw [fmt_length]; omega) = .fin := by
  simp only [fmt, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [length_flatMap_const cs cellL _ (fun c _ => cellL_length c)])]
  simp [length_flatMap_const cs cellL _ (fun c _ => cellL_length c)]

theorem fmt_cell (cs : List (Cell A)) (i j : ℕ) (hi : i < cs.length)
    (hj : j < (ds (A := A)).length + 1) :
    ∃ h : 1 + i * ((ds (A := A)).length + 1) + j < (fmt cs).length,
      (fmt cs)[1 + i * ((ds (A := A)).length + 1) + j] =
        (cellL cs[i])[j]'(by rw [cellL_length]; exact hj) := by
  obtain ⟨h1, h2⟩ := getElem_flatMap_const cs cellL _ (fun c _ => cellL_length c) i j hi hj
  refine ⟨by rw [fmt_length]; nlinarith, ?_⟩
  have e : 1 + i * ((ds (A := A)).length + 1) + j = (i * ((ds (A := A)).length + 1) + j) + 1 := by
    omega
  simp only [fmt, e, List.getElem_cons_succ]
  rw [List.getElem_append_left h1, h2]

theorem fmt_tile (cs : List (Cell A)) (i : ℕ) (hi : i < cs.length) :
    ∃ h : 1 + i * ((ds (A := A)).length + 1) < (fmt cs).length,
      (fmt cs)[1 + i * ((ds (A := A)).length + 1)] = .tile cs[i].t cs[i].r := by
  obtain ⟨h, e⟩ := fmt_cell cs i 0 hi (by omega)
  exact ⟨h, by simpa [cellL] using e⟩

open Classical in
theorem fmt_bit (cs : List (Cell A)) (i o : ℕ) (hi : i < cs.length) (ho : o < (ds (A := A)).length) :
    ∃ h : 1 + i * ((ds (A := A)).length + 1) + (o + 1) < (fmt cs).length,
      (fmt cs)[1 + i * ((ds (A := A)).length + 1) + (o + 1)] =
        .bit (ds (A := A))[o] (decide (cs[i].s (ds (A := A))[o]))
          (decide (Wd.carry cs[i].s (ds (A := A))[o])) := by
  obtain ⟨h, e⟩ := fmt_cell cs i (o + 1) hi (by omega)
  exact ⟨h, by simpa [cellL] using e⟩

/-- Every index of an encoded word is the dollar, the end, or a slot of a cell. -/
theorem idx_cases (M cl p : ℕ) (hcl : 0 < cl) (hp : p < M * cl + 2) :
    p = 0 ∨ p = M * cl + 1 ∨ ∃ i j, i < M ∧ j < cl ∧ p = 1 + i * cl + j := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · exact Or.inl rfl
  by_cases hl : p = M * cl + 1
  · exact Or.inr (Or.inl hl)
  refine Or.inr (Or.inr ⟨(p - 1) / cl, (p - 1) % cl, ?_, Nat.mod_lt _ hcl, ?_⟩)
  · have : p - 1 < M * cl := by omega
    exact (Nat.div_lt_iff_lt_mul hcl).mpr this
  · have := Nat.div_add_mod (p - 1) cl
    rw [Nat.mul_comm] at this
    omega

/-- The decomposition into cell and slot is unique. -/
theorem idx_inj {cl i j i' j' : ℕ} (hj : j < cl) (hj' : j' < cl)
    (h : i * cl + j = i' * cl + j') : i = i' ∧ j = j' := by
  have e1 : (i * cl + j) / cl = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have e2 : (i' * cl + j') / cl = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj', Nat.zero_add]
  have hi : i = i' := by rw [← e1, ← e2, h]
  subst hi
  exact ⟨rfl, by omega⟩

theorem mul_lt_mul_of_lt {i i' cl : ℕ} (h : i < i') : i * cl + cl ≤ i' * cl := by
  have := Nat.mul_le_mul_right cl (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

end Enc
