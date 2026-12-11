import Proof.HardDer

/-!
# Soundness of the gate rules on `D⋆`

A fact `T(n)` (resp. `F(n)`) derivable from a subset of `D⋆` names an element `g` of the
circuit with `GateVal true g` (resp. `GateVal false g`).
-/

set_option linter.deprecated false

namespace WhyMin.Hard
open Problem DescriptiveComplexity FirstOrder Language Structure

variable {A : Type} [Language.circuit.Structure A] [LinearOrder A] {e : A → ℕ}

theorem low_inD : Low {f | InD e f} := by
  rintro f (⟨i, hi, a, b, rfl, -⟩ | ⟨i, hi, a, b, rfl, -⟩ | ⟨a, b, rfl, -⟩ | ⟨a, rfl, -⟩ |
    ⟨a, rfl, -⟩) <;> simp <;> omega

theorem low_mono {S T : Set Fact} (h : S ⊆ T) (hT : Low T) : Low S := fun f hf => hT f (h hf)

theorem inD_pos {i n m : ℕ} (hi : i < 8) (h : InD e ⟨posP i, [n, m]⟩) :
    ∃ a b, n = e a ∧ m = e b ∧ sem i a b := by
  rcases h with ⟨j, hj, a, b, heq, hs⟩ | ⟨j, hj, a, b, heq, hs⟩ | ⟨a, b, heq, -⟩ | ⟨a, heq, -⟩ |
    ⟨a, heq, -⟩ <;> simp at heq
  · obtain ⟨rfl, rfl, rfl⟩ := heq; exact ⟨a, b, rfl, rfl, hs⟩
  · omega
  · omega

theorem inD_neg {i n m : ℕ} (hi : i < 8) (h : InD e ⟨negP i, [n, m]⟩) :
    ∃ a b, n = e a ∧ m = e b ∧ ¬sem i a b := by
  rcases h with ⟨j, hj, a, b, heq, hs⟩ | ⟨j, hj, a, b, heq, hs⟩ | ⟨a, b, heq, -⟩ | ⟨a, heq, -⟩ |
    ⟨a, heq, -⟩ <;> simp at heq
  · omega
  · obtain ⟨rfl, rfl, rfl⟩ := heq; exact ⟨a, b, rfl, rfl, hs⟩
  · omega

theorem inD_nx {n m : ℕ} (h : InD e ⟨nxP, [n, m]⟩) :
    ∃ a b, n = e a ∧ m = e b ∧ a < b ∧ ∀ c, ¬(a < c ∧ c < b) := by
  rcases h with ⟨j, hj, a, b, heq, hs⟩ | ⟨j, hj, a, b, heq, hs⟩ | ⟨a, b, heq, hs⟩ | ⟨a, heq, -⟩ |
    ⟨a, heq, -⟩ <;> simp at heq
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ := heq; exact ⟨a, b, rfl, rfl, hs⟩

theorem inD_fst {n : ℕ} (h : InD e ⟨fstP, [n]⟩) : ∃ a, n = e a ∧ ∀ c, a ≤ c := by
  rcases h with ⟨j, hj, a, b, heq, hs⟩ | ⟨j, hj, a, b, heq, hs⟩ | ⟨a, b, heq, hs⟩ | ⟨a, heq, hs⟩ |
    ⟨a, heq, -⟩ <;> simp at heq
  exact ⟨a, heq, hs⟩

theorem inD_lst {n : ℕ} (h : InD e ⟨lstP, [n]⟩) : ∃ a, n = e a ∧ ∀ c, c ≤ a := by
  rcases h with ⟨j, hj, a, b, heq, hs⟩ | ⟨j, hj, a, b, heq, hs⟩ | ⟨a, b, heq, hs⟩ | ⟨a, heq, -⟩ |
    ⟨a, heq, hs⟩ <;> simp at heq
  exact ⟨a, heq, hs⟩

/-- The facts `T(n)` are sound. -/
def TS (e : A → ℕ) (f : Fact) : Prop := ∀ n, f = ⟨tP, [n]⟩ → ∃ x, n = e x ∧ GateVal true x
/-- The facts `F(n)` are sound. -/
def FS (e : A → ℕ) (f : Fact) : Prop := ∀ n, f = ⟨fP, [n]⟩ → ∃ x, n = e x ∧ GateVal false x

variable {S : Set Fact}

theorem posOf (hS : S ⊆ {f | InD e f}) {i n m : ℕ} (hi : i < 8)
    (h : Der prog S ⟨posP i, [n, m]⟩) : ∃ a b, n = e a ∧ m = e b ∧ sem i a b :=
  inD_pos hi (hS (der_low (low_mono hS low_inD) h (by simp; omega)))

section Gates
variable (hS : S ⊆ {f | InD e f}) (he : Function.Injective e) {g : ℕ → ℕ}
include hS he

omit he in
theorem sound_gr1 (hb : ∀ b ∈ gr1.body, Der prog S (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal true x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  exact ⟨a, h0, .constTrue hk⟩

omit he in
theorem sound_gr2 (hb : ∀ b ∈ gr2.body, Der prog S (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal false x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  exact ⟨a, h0, .constFalse hk⟩

theorem sound_gr3 (hb : ∀ b ∈ gr3.body, Der prog S (b.inst g))
    (ih : ∀ b ∈ gr3.body, TS e (b.inst g) ∧ FS e (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal true x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  obtain ⟨x1, l, h1, h1', hl⟩ := posOf hS (by norm_num) (hb _ m1)
  obtain ⟨x2, r, h2, h2', hr⟩ := posOf hS (by norm_num) (hb _ m2)
  obtain ⟨l', hl', vl⟩ := (ih _ m3).1 _ rfl
  obtain ⟨r', hr', vr⟩ := (ih _ m4).1 _ rfl
  obtain rfl := he (h1.symm.trans h0)
  obtain rfl := he (h2.symm.trans h0)
  obtain rfl := he (hl'.symm.trans h1')
  obtain rfl := he (hr'.symm.trans h2')
  exact ⟨_, h0, .andTrue hk hl hr vl vr⟩

theorem sound_gr4 (hb : ∀ b ∈ gr4.body, Der prog S (b.inst g))
    (ih : ∀ b ∈ gr4.body, TS e (b.inst g) ∧ FS e (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal false x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  obtain ⟨x1, l, h1, h1', hl⟩ := posOf hS (by norm_num) (hb _ m1)
  obtain ⟨l', hl', vl⟩ := (ih _ m2).2 _ rfl
  obtain rfl := he (h1.symm.trans h0)
  obtain rfl := he (hl'.symm.trans h1')
  exact ⟨_, h0, .andFalseLeft hk hl vl⟩

theorem sound_gr5 (hb : ∀ b ∈ gr5.body, Der prog S (b.inst g))
    (ih : ∀ b ∈ gr5.body, TS e (b.inst g) ∧ FS e (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal false x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  obtain ⟨x1, l, h1, h1', hl⟩ := posOf hS (by norm_num) (hb _ m1)
  obtain ⟨l', hl', vl⟩ := (ih _ m2).2 _ rfl
  obtain rfl := he (h1.symm.trans h0)
  obtain rfl := he (hl'.symm.trans h1')
  exact ⟨_, h0, .andFalseRight hk hl vl⟩

theorem sound_gr6 (hb : ∀ b ∈ gr6.body, Der prog S (b.inst g))
    (ih : ∀ b ∈ gr6.body, TS e (b.inst g) ∧ FS e (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal true x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  obtain ⟨x1, l, h1, h1', hl⟩ := posOf hS (by norm_num) (hb _ m1)
  obtain ⟨l', hl', vl⟩ := (ih _ m2).1 _ rfl
  obtain rfl := he (h1.symm.trans h0)
  obtain rfl := he (hl'.symm.trans h1')
  exact ⟨_, h0, .orTrueLeft hk hl vl⟩

theorem sound_gr7 (hb : ∀ b ∈ gr7.body, Der prog S (b.inst g))
    (ih : ∀ b ∈ gr7.body, TS e (b.inst g) ∧ FS e (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal true x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  obtain ⟨x1, l, h1, h1', hl⟩ := posOf hS (by norm_num) (hb _ m1)
  obtain ⟨l', hl', vl⟩ := (ih _ m2).1 _ rfl
  obtain rfl := he (h1.symm.trans h0)
  obtain rfl := he (hl'.symm.trans h1')
  exact ⟨_, h0, .orTrueRight hk hl vl⟩

theorem sound_gr8 (hb : ∀ b ∈ gr8.body, Der prog S (b.inst g))
    (ih : ∀ b ∈ gr8.body, TS e (b.inst g) ∧ FS e (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal false x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  obtain ⟨x1, l, h1, h1', hl⟩ := posOf hS (by norm_num) (hb _ m1)
  obtain ⟨x2, r, h2, h2', hr⟩ := posOf hS (by norm_num) (hb _ m2)
  obtain ⟨l', hl', vl⟩ := (ih _ m3).2 _ rfl
  obtain ⟨r', hr', vr⟩ := (ih _ m4).2 _ rfl
  obtain rfl := he (h1.symm.trans h0)
  obtain rfl := he (h2.symm.trans h0)
  obtain rfl := he (hl'.symm.trans h1')
  obtain rfl := he (hr'.symm.trans h2')
  exact ⟨_, h0, .orFalse hk hl hr vl vr⟩

theorem sound_gr9 (hb : ∀ b ∈ gr9.body, Der prog S (b.inst g))
    (ih : ∀ b ∈ gr9.body, TS e (b.inst g) ∧ FS e (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal true x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  obtain ⟨x1, l, h1, h1', hl⟩ := posOf hS (by norm_num) (hb _ m1)
  obtain ⟨l', hl', vl⟩ := (ih _ m2).2 _ rfl
  obtain rfl := he (h1.symm.trans h0)
  obtain rfl := he (hl'.symm.trans h1')
  exact ⟨_, h0, .notTrue hk hl vl⟩

theorem sound_gr10 (hb : ∀ b ∈ gr10.body, Der prog S (b.inst g))
    (ih : ∀ b ∈ gr10.body, TS e (b.inst g) ∧ FS e (b.inst g)) :
    ∃ x, g 0 = e x ∧ GateVal false x := by
  obtain ⟨a, a', h0, h0', hk⟩ := posOf hS (by norm_num) (hb _ m0)
  obtain ⟨x1, l, h1, h1', hl⟩ := posOf hS (by norm_num) (hb _ m1)
  obtain ⟨l', hl', vl⟩ := (ih _ m2).1 _ rfl
  obtain rfl := he (h1.symm.trans h0)
  obtain rfl := he (hl'.symm.trans h1')
  exact ⟨_, h0, .notFalse hk hl vl⟩

/-- Soundness of the two rails. -/
theorem gate_sound {f : Fact} (h : Der prog S f) : TS e f ∧ FS e f := by
  have hlow := low_mono hS low_inD
  induction h with
  | base hf =>
    have := hlow _ hf
    exact ⟨fun n hn => by subst hn; simp at this, fun n hn => by subst hn; simp at this⟩
  | @rule r g hr hb ih =>
    have hr' := mem_prog.mp hr
    constructor
    · intro n heq
      rule_cases hr' heq
      all_goals subst heq
      · exact sound_gr1 hS hb
      · exact sound_gr3 hS he hb ih
      · exact sound_gr6 hS he hb ih
      · exact sound_gr7 hS he hb ih
      · exact sound_gr9 hS he hb ih
    · intro n heq
      rule_cases hr' heq
      all_goals subst heq
      · exact sound_gr2 hS hb
      · exact sound_gr4 hS he hb ih
      · exact sound_gr5 hS he hb ih
      · exact sound_gr8 hS he hb ih
      · exact sound_gr10 hS he hb ih

end Gates

end WhyMin.Hard
