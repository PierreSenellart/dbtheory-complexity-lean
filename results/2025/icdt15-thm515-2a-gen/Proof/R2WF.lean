import Proof.R2Defs

/-!
# Reduction 2: the output is well formed
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.php.Structure A] [LinearOrder A]

theorem isBot_unique {a b : A} (ha : IsBot a) (hb : IsBot b) : a = b :=
  le_antisymm (ha b) (hb a)

/-- Valid elements with the same tag are determined by their significant
coordinates. -/
theorem valid2_ext {x y : O2 A} (hx : Valid2 x) (hy : Valid2 y) (ht : x.1 = y.1)
    (hw : ∀ j : Fin 3, (j : ℕ) < x.1.sig → x.2 j = y.2 j) : x = y := by
  obtain ⟨t, w⟩ := x
  obtain ⟨t', w'⟩ := y
  simp only at ht hw
  subst ht
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : (j : ℕ) < t.sig
  · exact hw j hj
  · exact isBot_unique (hx.1 j (by change t.sig ≤ (j : ℕ); omega))
      (hy.1 j (by change t.sig ≤ (j : ℕ); omega))

local notation "M2" => interp2.Map A

theorem rm2_isPos' (x : M2) : RelMap cgIsPos ![x] ↔ OPos (x : O2 A) := rm2_isPos x
theorem rm2_lt' (x y : M2) : RelMap cgLt ![x, y] ↔ OLt (x : O2 A) y := rm2_lt x y
theorem rm2_bit' (x y : M2) : RelMap cgBit ![x, y] ↔ OBit (x : O2 A) y := rm2_bit x y
theorem rm2_query' (x : M2) : RelMap cgQuery ![x] ↔ OQry (x : O2 A) := rm2_query x
theorem rm2_posEx' (x : M2) : RelMap cgPosEx ![x] ↔ OPosEx (x : O2 A) := rm2_posEx x
theorem rm2_negEx' (x : M2) : RelMap cgNegEx ![x] ↔ ONegEx (x : O2 A) := rm2_negEx x
theorem rm2_sym' (x y : M2) : RelMap cgSym ![x, y] ↔ OSym (x : O2 A) y := rm2_sym x y
theorem rm2_factOf' (x y : M2) : RelMap cgFactOf ![x, y] ↔ OFactOf (x : O2 A) y := rm2_factOf x y
theorem rm2_arg' (f p y : M2) : RelMap cgArg ![f, p, y] ↔ OArg (f : O2 A) p y := rm2_arg f p y
theorem rm2_tup' (x y z : M2) : RelMap cgTup ![x, y, z] ↔ False :=
  iff_false_intro (rm2_tup x y z)

namespace T2

theorem ltTag_iff (a b : T2) : a.ltTag b = true ↔
    (a = p0 ∧ b = p1) ∨ (a = p0 ∧ b = pe) ∨ (a = p1 ∧ b = pe) := by
  cases a <;> cases b <;> simp [ltTag]

theorem isPos_iff (a : T2) : a.isPos = true ↔ a = p0 ∨ a = p1 ∨ a = pe := by
  cases a <;> simp [isPos]

theorem isFact_of_exOf {a u : T2} (h : a.exOf = some u) : a.isFact = true := by
  cases a <;> simp_all [exOf, isFact]

theorem argSpec_pos {a b : T2} {r : T2 × Option (Fin 3)} (h : argSpec a b = some r) :
    b = p0 ∨ b = p1 := by
  cases a <;> cases b <;> simp_all [argSpec]

theorem argSpec_val {a b t : T2} {oj : Option (Fin 3)} (h : argSpec a b = some (t, oj)) :
    (t = v0 ∧ oj = none) ∨ (t = v1 ∧ oj = none) ∨ (t = ne ∧ ∃ j, oj = some j) := by
  cases a <;> cases b <;> simp_all [argSpec] <;> (try obtain ⟨rfl, rfl⟩ := h) <;> simp

theorem argSpec_init {a : T2} {r : T2 × Option (Fin 3)} (h : argSpec a p1 = some r) :
    ∃ r', argSpec a p0 = some r' := by
  cases a <;> simp_all [argSpec]

end T2

variable [Finite A] [Nonempty A]

theorem exists_bot : ∃ m : A, IsBot m := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

/-- The canonical element with a tag and a significant first coordinate. -/
def mk1 (m : A) (t : T2) (a : A) : O2 A := (t, ![a, m, m])

theorem valid2_const {m : A} (hm : IsBot m) {t : T2} (ht : t.sig = 0) (he : ExtraV t ![m, m, m]) :
    Valid2 (t, ![m, m, m]) := by
  refine ⟨fun j _ => ?_, he⟩
  fin_cases j <;> exact hm

theorem valid2_mk1 {m : A} (hm : IsBot m) {t : T2} (ht : t.sig = 1) (a : A) (he : ExtraV t ![a, m, m]) :
    Valid2 (mk1 m t a) := by
  refine ⟨fun j hj => ?_, he⟩
  fin_cases j
  · simp [mk1, ht] at hj
  · exact hm
  · exact hm

theorem wf2core :
    (∀ x y : O2 A, OLt x y → OPos x ∧ OPos y) ∧
    (∀ x : O2 A, ¬ OLt x x) ∧
    (∀ x y z : O2 A, OLt x y ∧ OLt y z → OLt x z) ∧
    (∀ x y : O2 A, OPos x ∧ OPos y → x = y ∨ OLt x y ∨ OLt y x) ∧
    (∀ x p : O2 A, OBit x p → OPos p) ∧
    (∀ f s t : O2 A, OSym f s ∧ OSym f t → s = t) ∧
    (∀ f e : O2 A, OFactOf f e → ∃ s, OSym f s) ∧
    (∀ f p x : O2 A, OArg f p x → OPos p) ∧
    (∀ f p x y : O2 A, OArg f p x ∧ OArg f p y → x = y) ∧
    (∀ f p x q : O2 A, OArg f p x ∧ OLt q p → ∃ y, OArg f q y) ∧
    (∀ _e p _x : O2 A, False → OPos p) ∧
    (∀ _e _p x y : O2 A, False ∧ False → x = y) ∧
    (∀ _e p _x q : O2 A, False ∧ OLt q p → ∃ _y : O2 A, False) ∧
    (∃ e : O2 A, OQry e ∧ ∀ d, OQry d → d = e) ∧
    (∀ e : O2 A, ¬ (OQry e ∧ OPosEx e) ∧ ¬ (OQry e ∧ ONegEx e) ∧ ¬ (OPosEx e ∧ ONegEx e)) := by
  obtain ⟨m, hm⟩ := exists_bot (A := A)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, w⟩ ⟨t', w'⟩ ⟨hx, hy, h⟩
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩ <;> rcases h with h | ⟨h1, h2, -⟩
    · rcases (T2.ltTag_iff _ _).mp h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp_all [T2.isPos]
    · simp_all [T2.isPos]
    · rcases (T2.ltTag_iff _ _).mp h with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp_all [T2.isPos]
    · simp_all [T2.isPos]
  · rintro ⟨t, w⟩ ⟨-, -, h | ⟨-, -, h⟩⟩
    · rcases (T2.ltTag_iff _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    · exact lt_irrefl _ h
  · rintro ⟨t, w⟩ ⟨t', w'⟩ ⟨t'', w''⟩ ⟨⟨hx, hy, h⟩, ⟨-, hz, h'⟩⟩
    refine ⟨hx, hz, ?_⟩
    simp only [T2.ltTag_iff] at h h' ⊢
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl, h⟩ <;>
      rcases h' with (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩) | ⟨h1, rfl, h'⟩ <;>
      first
        | exact absurd h1 (by decide)
        | (simp; done)
        | exact Or.inr ⟨rfl, rfl, lt_trans h h'⟩
  · rintro ⟨t, w⟩ ⟨t', w'⟩ ⟨⟨hx, hpx⟩, ⟨hy, hpy⟩⟩
    rw [T2.isPos_iff] at hpx hpy
    rcases hpx with rfl | rfl | rfl <;> rcases hpy with rfl | rfl | rfl
    · exact Or.inl (valid2_ext hx hy rfl (fun j hj => by simp [T2.sig] at hj))
    · exact Or.inr (Or.inl ⟨hx, hy, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨hx, hy, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨hy, hx, Or.inl rfl⟩)
    · exact Or.inl (valid2_ext hx hy rfl (fun j hj => by simp [T2.sig] at hj))
    · exact Or.inr (Or.inl ⟨hx, hy, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨hy, hx, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨hy, hx, Or.inl rfl⟩)
    · rcases lt_trichotomy (w 0) (w' 0) with h | h | h
      · exact Or.inr (Or.inl ⟨hx, hy, Or.inr ⟨rfl, rfl, h⟩⟩)
      · refine Or.inl (valid2_ext hx hy rfl fun j hj => ?_)
        have : j = 0 := by ext; simp [T2.sig] at hj; omega
        subst this; exact h
      · exact Or.inr (Or.inr ⟨hy, hx, Or.inr ⟨rfl, rfl, h⟩⟩)
  · rintro ⟨t, w⟩ ⟨t', w'⟩ ⟨-, hp, h⟩
    refine ⟨hp, ?_⟩
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ <;> simp only at h <;> rw [h] <;> rfl
  · rintro ⟨t, w⟩ s s' ⟨⟨-, hs, -, hs1, hs0⟩, ⟨-, hs', -, hs1', hs0'⟩⟩
    refine valid2_ext hs hs' (hs1.trans hs1'.symm) fun j hj => ?_
    rw [hs1] at hj
    have : j = 0 := by ext; simp [T2.sig] at hj; omega
    subst this
    exact hs0.trans hs0'.symm
  · rintro ⟨t, w⟩ e ⟨hf, -, hex, -⟩
    exact ⟨mk1 m .ne (w t.symCoord), hf, valid2_mk1 hm rfl _ trivial,
      T2.isFact_of_exOf hex, rfl, rfl⟩
  · rintro ⟨t, w⟩ ⟨t', w'⟩ y ⟨-, hp, -, r, oj, hs, -, -⟩
    refine ⟨hp, ?_⟩
    rcases T2.argSpec_pos hs with h | h <;> simp only at h <;> rw [h] <;> rfl
  · rintro ⟨t, w⟩ p y y' ⟨⟨-, -, hy, r, oj, hs, hr, hj⟩, ⟨-, -, hy', r', oj', hs', hr', hj'⟩⟩
    rw [hs] at hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
    refine valid2_ext hy hy' (hr.trans hr'.symm) fun j hjs => ?_
    rcases T2.argSpec_val hs with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, j', rfl⟩
    · rw [hr, h1] at hjs; simp [T2.sig] at hjs
    · rw [hr, h1] at hjs; simp [T2.sig] at hjs
    · rw [hr, h1] at hjs
      have : j = 0 := by ext; simp [T2.sig] at hjs; omega
      subst this
      exact (hj j' rfl).trans (hj' j' rfl).symm
  · rintro ⟨t, w⟩ ⟨tp, wp⟩ y ⟨tq, wq⟩ ⟨⟨hf, -, -, r, oj, hs, -, -⟩, ⟨hq, -, hlt⟩⟩
    simp only at hs hlt
    have hq0 : tq = .p0 ∧ tp = .p1 := by
      rcases T2.argSpec_pos hs with rfl | rfl
      · rcases hlt with h | ⟨-, h, -⟩
        · rcases (T2.ltTag_iff _ _).mp h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
        · cases h
      · rcases hlt with h | ⟨-, h, -⟩
        · rcases (T2.ltTag_iff _ _).mp h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
          · exact ⟨h, rfl⟩
          · cases h
          · cases h
        · cases h
    obtain ⟨rfl, rfl⟩ := hq0
    obtain ⟨⟨t', oj'⟩, hs'⟩ := T2.argSpec_init hs
    rcases T2.argSpec_val hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, j, rfl⟩
    · exact ⟨(.v0, ![m, m, m]), hf, hq, valid2_const hm rfl trivial, _, _, hs', rfl,
        fun j hj => by cases hj⟩
    · exact ⟨(.v1, ![m, m, m]), hf, hq, valid2_const hm rfl trivial, _, _, hs', rfl,
        fun j hj => by cases hj⟩
    · exact ⟨mk1 m .ne (w j), hf, hq, valid2_mk1 hm rfl _ trivial, _, _, hs', rfl,
        fun j' hj => by cases hj; rfl⟩
  · intro _ _ _ h; exact h.elim
  · intro _ _ _ _ h; exact h.1.elim
  · intro _ _ _ _ h; exact h.1.elim
  · refine ⟨(.q, ![m, m, m]), ⟨valid2_const hm rfl trivial, rfl⟩, fun d ⟨hd, hdq⟩ => ?_⟩
    exact valid2_ext hd (valid2_const hm rfl trivial) hdq (fun j hj => by rw [hdq] at hj; simp [T2.sig] at hj)
  · rintro ⟨t, w⟩
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ <;> simp only at h1 h2 <;> rw [h1] at h2 <;>
      cases h2

theorem wf2 : WFProp (interp2.Map A) := by
  unfold WFProp
  simp only [rm2_isPos', rm2_lt', rm2_bit', rm2_query', rm2_posEx', rm2_negEx', rm2_sym',
    rm2_factOf', rm2_arg', rm2_tup']
  exact wf2core

end Gen
