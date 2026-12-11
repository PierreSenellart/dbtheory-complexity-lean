import Proof.Fmt

/-!
# Parsing words without local errors of the first kind

A word starting with `$`, ending with `§`, whose consecutive letters are all allowed by
`Enc.Next`, is the encoding `Enc.fmt cs` of a list of cells, whose row-start flags are
those of the binary counter; conversely the encoding of such a list has no forbidden pair.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

variable {A : Type} [Language.wtile.Structure A] [Finite A]

/-- The flags of a list of cells are those of the counter. -/
def Flags (cs : List (Cell A)) : Prop :=
  ∃ h : 0 < cs.length, cs[0].r = true ∧
    (∀ i (hi : i + 1 < cs.length), (cs[i + 1].r = true ↔ AllOnes cs[i].s)) ∧
    AllOnes (cs[cs.length - 1]'(by omega)).s

/-- The consecutive letters of `u` are allowed. -/
def Chain (u : List (Ltr A)) : Prop := ∀ p (h : p + 1 < u.length), Next u[p] u[p + 1]

section Lin

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

open Classical in
theorem decide_carry_succ (s : A → Prop) (o : ℕ) (h : o + 1 < (ds (A := A)).length) :
    decide (Wd.carry s (ds (A := A))[o + 1]) =
      (decide (Wd.carry s (ds (A := A))[o]) && decide (s (ds (A := A))[o])) := by
  rw [← Bool.decide_and]
  exact decide_eq_decide.mpr (carry_succ hlin s o h)

open Classical in
theorem decide_allOnes (s : A → Prop) (h : 0 < (ds (A := A)).length) :
    decide (AllOnes s) = (decide (Wd.carry s (ds (A := A))[(ds (A := A)).length - 1]) &&
      decide (s (ds (A := A))[(ds (A := A)).length - 1])) := by
  rw [← Bool.decide_and]
  exact decide_eq_decide.mpr (allOnes_iff hlin s h)

/-- **The encoding of a list of cells with counter flags has no forbidden pair.** -/
theorem chain_fmt (cs : List (Cell A)) (hf : Flags cs) : Chain (fmt cs) := by
  classical
  obtain ⟨hne, hr0, hrs, hlast⟩ := hf
  intro p hp
  rw [fmt_length] at hp
  rcases idx_cases cs.length ((ds (A := A)).length + 1) p (by omega) (by omega) with rfl | rfl | ⟨i, j, hi, hj, rfl⟩
  · obtain ⟨h1, e1⟩ := fmt_tile cs 0 hne
    simp only [Nat.zero_mul, Nat.add_zero] at h1 e1
    rw [fmt_zero]
    simp only [Nat.zero_add]
    rw [e1, hr0]
    simp [Next]
  · omega
  · -- a slot of a cell
    rcases j with _ | o
    · -- the tile letter
      obtain ⟨h1, e1⟩ := fmt_tile cs i hi
      simp only [Nat.add_zero]
      rw [e1]
      by_cases hn0 : (ds (A := A)).length = 0
      · have hnd : NoDig (A := A) := (noDig_iff hlin).mpr hn0
        by_cases hlasti : i + 1 = cs.length
        · have e : 1 + i * ((ds (A := A)).length + 1) + 1 = cs.length * ((ds (A := A)).length + 1) + 1 := by
            rw [← hlasti, Nat.succ_mul, hn0]; omega
          simp only [e]
          rw [fmt_last]
          exact hnd
        · obtain ⟨h2, e2⟩ := fmt_tile cs (i + 1) (by omega)
          have e : 1 + i * ((ds (A := A)).length + 1) + 1 = 1 + (i + 1) * ((ds (A := A)).length + 1) := by
            rw [Nat.succ_mul, hn0]; omega
          simp only [e]
          rw [e2]
          exact ⟨hnd, (hrs i (by omega)).mpr (allOnes_of_noDig hlin _ hn0)⟩
      · obtain ⟨h2, e2⟩ := fmt_bit cs i 0 hi (by omega)
        simp only [Nat.zero_add] at e2
        rw [e2]
        exact ⟨(dmax_iff hlin _).mpr ⟨by omega, rfl⟩,
          decide_eq_true (carry_zero hlin _ (by omega))⟩
    · -- a bit letter
      have ho : o < (ds (A := A)).length := by omega
      obtain ⟨h1, e1⟩ := fmt_bit cs i o hi ho
      rw [e1]
      by_cases hon : o + 1 < (ds (A := A)).length
      · obtain ⟨h2, e2⟩ := fmt_bit cs i (o + 1) hi hon
        have e : 1 + i * ((ds (A := A)).length + 1) + (o + 1) + 1 = 1 + i * ((ds (A := A)).length + 1) + (o + 1 + 1) := by omega
        simp only [e]
        rw [e2]
        exact ⟨(dpred_iff hlin o ho _).mpr ⟨hon, rfl⟩, decide_carry_succ hlin _ o hon⟩
      · have hon' : o = (ds (A := A)).length - 1 := by omega
        have hmin : DMin (ds (A := A))[o] := (dmin_iff hlin _).mpr ⟨by omega, by simp [hon']⟩
        by_cases hlasti : i + 1 = cs.length
        · have e : 1 + i * ((ds (A := A)).length + 1) + (o + 1) + 1 = cs.length * ((ds (A := A)).length + 1) + 1 := by
            rw [← hlasti, Nat.succ_mul]; omega
          simp only [e]
          rw [fmt_last]
          refine ⟨hmin, ?_⟩
          have hl := hlast
          simp only [← hlasti, Nat.add_sub_cancel] at hl
          rw [← Bool.decide_and]
          exact decide_eq_true ((allOnes_iff hlin _ (by omega)).mp hl |> fun h => by
            simpa [hon'] using h)
        · obtain ⟨h2, e2⟩ := fmt_tile cs (i + 1) (by omega)
          have e : 1 + i * ((ds (A := A)).length + 1) + (o + 1) + 1 = 1 + (i + 1) * ((ds (A := A)).length + 1) := by
            rw [Nat.succ_mul]; omega
          simp only [e]
          rw [e2]
          refine ⟨hmin, ?_⟩
          have h3 := hrs i (by omega)
          have h4 := decide_allOnes hlin cs[i].s (by omega)
          simp only [← hon'] at h4
          rw [← h4]
          exact Bool.eq_iff_iff.mpr (by simpa using h3)


/-- **The flags of a word without forbidden pairs.** -/
theorem flags_of_chain (cs : List (Cell A)) (hc : Chain (fmt cs)) : Flags cs := by
  classical
  have hlen := fmt_length cs
  have hne : 0 < cs.length := by
    by_contra h0
    have h0' : cs.length = 0 := by omega
    have := hc 0 (by omega)
    have e1 : (fmt cs)[1]'(by omega) = .fin := by
      have := fmt_last cs
      simp only [h0', Nat.zero_mul, Nat.zero_add] at this
      exact this
    rw [fmt_zero] at this
    simp only [Nat.zero_add] at this
    rw [e1] at this
    exact this
  -- the letter at the last slot of cell `i`, and what may follow it
  have hnext : ∀ i (hi : i < cs.length) (x : Ltr A),
      (∃ h : 1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length + 1 < (fmt cs).length,
        (fmt cs)[1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length + 1] = x) →
      (x = .fin ∨ ∃ t r, x = .tile t r ∧ r = true) → AllOnes cs[i].s := by
    intro i hi x ⟨hx, ex⟩ hxk
    have := hc (1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length) hx
    rw [ex] at this
    by_cases hn0 : (ds (A := A)).length = 0
    · exact allOnes_of_noDig hlin _ hn0
    · obtain ⟨_, e1⟩ := fmt_bit cs i ((ds (A := A)).length - 1) hi (by omega)
      have e : 1 + i * ((ds (A := A)).length + 1) + ((ds (A := A)).length - 1 + 1) =
          1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length := by omega
      simp only [e] at e1
      rw [e1] at this
      rw [allOnes_iff hlin _ (by omega)]
      rcases hxk with rfl | ⟨t, r, rfl, rfl⟩
      · obtain ⟨-, h2⟩ := this
        simpa using h2
      · obtain ⟨-, h2⟩ := this
        simpa using h2.symm
  refine ⟨hne, ?_, fun i hi => ?_, ?_⟩
  · have := hc 0 (by omega)
    rw [fmt_zero] at this
    obtain ⟨_, e1⟩ := fmt_tile cs 0 hne
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at e1 this
    rw [e1] at this
    exact this
  · obtain ⟨h2, e2⟩ := fmt_tile cs (i + 1) hi
    have e : 1 + (i + 1) * ((ds (A := A)).length + 1) =
        1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length + 1 := by
      rw [Nat.succ_mul]; omega
    constructor
    · intro hr
      exact hnext i (by omega) _ ⟨by omega, by simp only [← e]; exact e2⟩
        (Or.inr ⟨_, _, rfl, hr⟩)
    · intro hall
      have := hc (1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length) (by omega)
      have e' : 1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length + 1 =
          1 + (i + 1) * ((ds (A := A)).length + 1) := by omega
      simp only [e'] at this
      rw [e2] at this
      by_cases hn0 : (ds (A := A)).length = 0
      · obtain ⟨_, e1⟩ := fmt_tile cs i (by omega)
        have e'' : 1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length =
            1 + i * ((ds (A := A)).length + 1) := by omega
        simp only [e''] at this
        rw [e1] at this
        exact this.2
      · obtain ⟨_, e1⟩ := fmt_bit cs i ((ds (A := A)).length - 1) (by omega) (by omega)
        have e'' : 1 + i * ((ds (A := A)).length + 1) + ((ds (A := A)).length - 1 + 1) =
            1 + i * ((ds (A := A)).length + 1) + (ds (A := A)).length := by omega
        simp only [e''] at e1
        rw [e1] at this
        rw [this.2]
        rw [allOnes_iff hlin _ (by omega)] at hall
        simp [hall.1, hall.2]
  · have e := fmt_last cs
    have e' : 1 + (cs.length - 1) * ((ds (A := A)).length + 1) + (ds (A := A)).length + 1 =
        cs.length * ((ds (A := A)).length + 1) + 1 := by
      obtain ⟨k, hk⟩ : ∃ k, cs.length = k + 1 := ⟨cs.length - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, Nat.succ_mul]
      omega
    refine hnext (cs.length - 1) (by omega) _ ⟨by rw [e']; omega, ?_⟩ (Or.inl rfl)
    simp only [e']
    exact e

/-- **Parsing**: a word between `$` and `§` without forbidden pairs is an encoding. -/
theorem parse (u : List (Ltr A)) (hu0 : 0 < u.length) (h0 : u[0] = .dollar)
    (hl : u[u.length - 1] = .fin) (hc : Chain u) :
    ∃ cs : List (Cell A), (∀ i (hi : i < cs.length), Wd.IsPos cs[i].s) ∧ u = fmt cs := by
  classical
  -- the kind of each letter
  let Kind : ∀ p, p < u.length → Prop := fun p hp => ∃ i j, p = 1 + i * ((ds (A := A)).length + 1) + j ∧
    j < (ds (A := A)).length + 1 ∧ (j = 0 → ∃ t r, u[p] = .tile t r) ∧
    (∀ o (ho : o < (ds (A := A)).length), j = o + 1 → ∃ b c, u[p] = .bit (ds (A := A))[o] b c)
  have hnotfin : ∀ p (hp : p + 1 < u.length), u[p] ≠ .fin := by
    intro p hp he
    have := hc p hp
    rw [he] at this
    rcases h : u[p + 1] <;> simp [h, Next] at this
  have hlen3 : 2 < u.length := by
    by_contra hc'
    have h2 : u.length = 1 ∨ u.length = 2 := by omega
    rcases h2 with h2 | h2
    · have : u[0] = u[u.length - 1] := by simp [h2]
      rw [h0, hl] at this
      cases this
    · have := hc 0 (by omega)
      rw [h0] at this
      have e : u[0 + 1] = u[u.length - 1] := by simp [h2]
      rw [e, hl] at this
      exact this
  have kind : ∀ p (hp1 : 1 ≤ p) (hp : p + 1 < u.length), Kind p (by omega) := by
    intro p hp1
    induction p, hp1 using Nat.le_induction with
    | base =>
      intro hp
      have := hc 0 (by omega)
      rw [h0] at this
      refine ⟨0, 0, by simp, by omega, fun _ => ?_, fun o ho h => by omega⟩
      simp only [Nat.zero_add] at this
      rcases h : u[1] with _ | _ | ⟨t, r⟩ | ⟨d, b, c⟩ <;> simp [h, Next] at this
      exact ⟨t, r, rfl⟩
    | succ p hp1 ih =>
      intro hp
      obtain ⟨i, j, rfl, hj, htile, hbit⟩ := ih (by omega)
      have hn := hc _ (by omega : 1 + i * ((ds (A := A)).length + 1) + j + 1 < u.length)
      have hnf := hnotfin (1 + i * ((ds (A := A)).length + 1) + j + 1) hp
      rcases j with _ | o
      · obtain ⟨t, r, ht⟩ := htile rfl
        rw [ht] at hn
        rcases h : u[1 + i * ((ds (A := A)).length + 1) + 0 + 1] with _ | _ | ⟨t', r'⟩ | ⟨d, b, c⟩
        · rw [h] at hn; exact hn.elim
        · exact absurd h hnf
        · rw [h] at hn
          have hn0 := (noDig_iff hlin).mp hn.1
          refine ⟨i + 1, 0, by have := Nat.add_one_mul i ((ds (A := A)).length + 1); omega, by omega, fun _ => ⟨t', r', ?_⟩,
            fun o ho _ => by omega⟩
          convert h using 2 <;> (have := Nat.add_one_mul i ((ds (A := A)).length + 1); omega)
        · rw [h] at hn
          obtain ⟨hpos, rfl⟩ := (dmax_iff hlin d).mp hn.1
          refine ⟨i, 1, by omega, by omega, fun h => by omega, fun o ho ho1 => ?_⟩
          have : o = 0 := by omega
          subst this
          exact ⟨b, c, by rw [← h]⟩
      · obtain ⟨b, c, hbc⟩ := hbit o (by omega) rfl
        rw [hbc] at hn
        rcases h : u[1 + i * ((ds (A := A)).length + 1) + (o + 1) + 1] with _ | _ | ⟨t', r'⟩ | ⟨d, b', c'⟩
        · rw [h] at hn; exact hn.elim
        · exact absurd h hnf
        · rw [h] at hn
          obtain ⟨hpos, he⟩ := (dmin_iff hlin _).mp hn.1
          have ho : o = (ds (A := A)).length - 1 := ds_inj hlin (by omega) (by omega) he
          refine ⟨i + 1, 0, by have := Nat.add_one_mul i ((ds (A := A)).length + 1); omega, by omega, fun _ => ⟨t', r', ?_⟩,
            fun o ho _ => by omega⟩
          convert h using 2 <;> (have := Nat.add_one_mul i ((ds (A := A)).length + 1); omega)
        · rw [h] at hn
          obtain ⟨hpos, rfl⟩ := (dpred_iff hlin o (by omega) d).mp hn.1
          refine ⟨i, o + 2, by omega, by omega, fun h => by omega, fun o' ho' ho1 => ?_⟩
          have : o' = o + 1 := by omega
          subst this
          exact ⟨b', c', by rw [← h]⟩
  -- the length
  obtain ⟨M, hM⟩ : ∃ M, u.length = M * ((ds (A := A)).length + 1) + 2 := by
    obtain ⟨i, j, hij, hj, htile, hbit⟩ := kind (u.length - 2) (by omega) (by omega)
    have hn := hc (u.length - 2) (by omega)
    have e : u.length - 2 + 1 = u.length - 1 := by omega
    simp only [e, hl] at hn
    have hjl : j = (ds (A := A)).length := by
      rcases j with _ | o
      · obtain ⟨t, r, ht⟩ := htile rfl
        rw [ht] at hn
        exact ((noDig_iff hlin).mp hn).symm
      · obtain ⟨b, c, hbc⟩ := hbit o (by omega) rfl
        rw [hbc] at hn
        obtain ⟨hpos, he⟩ := (dmin_iff hlin _).mp hn.1
        have := ds_inj hlin (by omega) (by omega) he
        omega
    refine ⟨i + 1, ?_⟩
    rw [Nat.succ_mul]
    omega
  -- the letters of the cells
  have hk : ∀ i j (hi : i < M) (hj : j < (ds (A := A)).length + 1),
      Kind (1 + i * ((ds (A := A)).length + 1) + j) (by
        have := Nat.mul_le_mul_right ((ds (A := A)).length + 1) (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this; omega) := by
    intro i j hi hj
    have := Nat.mul_le_mul_right ((ds (A := A)).length + 1) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    exact kind _ (by omega) (by omega)
  have hidx : ∀ i j (hi : i < M) (hj : j < (ds (A := A)).length + 1),
      1 + i * ((ds (A := A)).length + 1) + j < u.length := by
    intro i j hi hj
    have := Nat.mul_le_mul_right ((ds (A := A)).length + 1) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega
  have htile : ∀ i (hi : i < M), ∃ t r, u[1 + i * ((ds (A := A)).length + 1)]'(by
      have := hidx i 0 hi (by omega); simpa using this) = .tile t r := by
    intro i hi
    obtain ⟨i', j', he, hj', ht, -⟩ := hk i 0 hi (by omega)
    obtain ⟨rfl, rfl⟩ := idx_inj (by omega) hj' (by omega : i * _ + 0 = i' * _ + j')
    simpa using ht rfl
  have hbit : ∀ i o (hi : i < M) (ho : o < (ds (A := A)).length),
      ∃ b c, u[1 + i * ((ds (A := A)).length + 1) + (o + 1)]'(hidx i (o + 1) hi (by omega)) =
        .bit (ds (A := A))[o] b c := by
    intro i o hi ho
    obtain ⟨i', j', he, hj', -, hb⟩ := hk i (o + 1) hi (by omega)
    obtain ⟨rfl, rfl⟩ := idx_inj (by omega) hj' (by omega : i * _ + (o + 1) = i' * _ + j')
    exact hb o ho rfl
  choose T R hTR using htile
  choose B C hBC using hbit
  let S : ℕ → A → Prop := fun i d => ∃ o, ∃ ho : o < (ds (A := A)).length,
    (ds (A := A))[o] = d ∧ ∃ hi : i < M, B i o hi ho = true
  have hS : ∀ i o (hi : i < M) (ho : o < (ds (A := A)).length),
      (S i (ds (A := A))[o] ↔ B i o hi ho = true) := by
    intro i o hi ho
    constructor
    · rintro ⟨o', ho', he, _, hb⟩
      obtain rfl := ds_inj hlin ho' ho he
      exact hb
    · intro hb
      exact ⟨o, ho, rfl, hi, hb⟩
  -- the carries
  have hC : ∀ i o (hi : i < M) (ho : o < (ds (A := A)).length),
      C i o hi ho = decide (Wd.carry (S i) (ds (A := A))[o]) := by
    intro i o hi
    induction o with
    | zero =>
      intro ho
      have hn := hc (1 + i * ((ds (A := A)).length + 1)) (hidx i 1 hi (by omega))
      rw [hTR i hi] at hn
      have e : 1 + i * ((ds (A := A)).length + 1) + 1 = 1 + i * ((ds (A := A)).length + 1) + (0 + 1) :=
        by omega
      simp only [e] at hn
      rw [hBC i 0 hi ho] at hn
      rw [hn.2]
      exact (decide_eq_true (carry_zero hlin _ ho)).symm
    | succ o ih =>
      intro ho
      have hn := hc (1 + i * ((ds (A := A)).length + 1) + (o + 1)) (hidx i (o + 2) hi (by omega))
      rw [hBC i o hi (by omega)] at hn
      have e : 1 + i * ((ds (A := A)).length + 1) + (o + 1) + 1 =
          1 + i * ((ds (A := A)).length + 1) + (o + 1 + 1) := by omega
      simp only [e] at hn
      rw [hBC i (o + 1) hi ho] at hn
      rw [hn.2, ih (by omega), decide_carry_succ hlin _ o ho]
      congr 1
      have := hS i o hi (by omega)
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq]
      exact this.symm
  let cs : List (Cell A) := List.ofFn fun i : Fin M => ⟨T i i.2, R i i.2, S i⟩
  have hcs : ∀ i (hi : i < cs.length), cs[i] = ⟨T i (by simpa [cs] using hi),
      R i (by simpa [cs] using hi), S i⟩ := by
    intro i hi
    simp [cs]
  refine ⟨cs, fun i hi => ?_, ?_⟩
  · rw [hcs i hi]
    rintro d ⟨o, ho, rfl, -⟩
    exact ds_dig hlin o ho
  · have hcl : cs.length = M := by simp [cs]
    apply List.ext_getElem
    · rw [fmt_length, hcl, hM]
    · intro p hp1 hp2
      rw [hM] at hp1
      rcases idx_cases M ((ds (A := A)).length + 1) p (by omega) hp1 with rfl | rfl | ⟨i, j, hi, hj, rfl⟩
      · rw [h0, fmt_zero]
      · have := fmt_last cs
        simp only [hcl] at this
        rw [this]
        have e : M * ((ds (A := A)).length + 1) + 1 = u.length - 1 := by omega
        simp only [e]
        exact hl
      · rcases j with _ | o
        · obtain ⟨_, e⟩ := fmt_tile cs i (by omega)
          simp only [Nat.add_zero]
          rw [e, hTR i hi, hcs i (by omega)]
        · obtain ⟨_, e⟩ := fmt_bit cs i o (by omega) (by omega)
          rw [e, hBC i o hi (by omega), hcs i (by omega)]
          simp only [Ltr.bit.injEq, true_and]
          refine ⟨?_, hC i o hi (by omega)⟩
          have := hS i o hi (by omega)
          refine Bool.eq_iff_iff.mpr ?_
          simp only [decide_eq_true_eq]
          exact this.symm

end Lin

end Enc
