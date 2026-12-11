import Spec

/-!
# A non-halting machine for which `(π_M, G)` is first-order rewritable

`M1` has one state `s₀` and the total transition function

    Θ(s₀, α, 0) = (s₀, +1, 0),    Θ(s₀, α, +) = (s₀, −1, 0)    (α ∈ {0, +}).

Its computation from `(s₀, 0, 0)` is `(s₀, m, 0)` at step `m`, so it never halts and its counters
stay non-negative (`m1_param`).

The left rule (23) for `(s₀, α, +)` reads `S₀(X) ← ♢*NE₁^{−1}(Y) ∧ ♢^α U₁(X, Y)` and does not look
at the second counter. So along any two-step `U₁`-chain `X → Y → Z` (at times `≥ ℓ`), either
`NE₁^{+1}(Y)` or `NE₁^{−1}(Y)` is derived, and `S₀(X)` follows by (23).  Consequently `S₀` never
needs more than one application of (24), and `G` is defined by a fixed first-order formula over
the temporal database (`entails_G_iff`).
-/

open Problem

namespace Counterexample

/-- The machine. -/
def M1 : TwoCounterMachine where
  n := 0
  Θ := fun _ _ β => match β with
    | .zero => some (0, .inc, .stay)
    | .pos => some (0, .dec, .stay)

theorem run_M1 (m : ℕ) : M1.run m = some ⟨0, m, 0⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [TwoCounterMachine.run, ih, Option.bind_some, TwoCounterMachine.step,
      TwoCounterMachine.sgn]
    simp [M1, Delta.toInt]
    rfl

/-- `M1` satisfies the paper's standing assumption and does not halt. -/
theorem m1_param : M1.CountersNonneg ∧ ¬ M1.Halts := by
  refine ⟨fun m c h => ?_, fun ⟨m, c, h, hs⟩ => ?_⟩
  · rw [run_M1] at h
    cases h
    simp
  · rw [run_M1] at h
    cases h
    simp [TwoCounterMachine.step, M1, TwoCounterMachine.sgn] at hs

/-- The fixed part. -/
def q1 : Param := ⟨M1, m1_param⟩

/-! ## The first-order characterization -/

variable (D : Instance)

/-- `R(x, y) ∈ D_ℓ`. -/
def Fa (ℓ : ℤ) (R : EDB) (x y : ℕ) : Prop := D.HasFact ℓ ⟨R, x, y⟩

/-- The bodies of rules (17, right) and (18). -/
def RVc (x : ℕ) (ℓ : ℤ) : Prop :=
  ∃ R y z ℓ', ℓ < ℓ' ∧ Fa D ℓ R x y ∧ Fa D ℓ' R x z

/-- The bodies of rules (19)–(22). -/
def NEc (c : Counter) : Delta → ℕ → ℤ → Prop
  | .dec, y, ℓ => ∃ x z,
      (Fa D ℓ (.U c) y z ∧ Fa D ℓ (.U c) x y) ∨
      (Fa D ℓ (.U c) y z ∧ ∃ ℓ₁, ℓ < ℓ₁ ∧ ∃ ℓ₂, ℓ₁ < ℓ₂ ∧ Fa D ℓ₂ (.U c) x y) ∨
      (Fa D ℓ (.U c) x y ∧ ∃ ℓ₁, ℓ < ℓ₁ ∧ Fa D ℓ₁ (.U c) y z)
  | .inc, y, ℓ => ∃ x z,
      (Fa D ℓ (.U c) y z ∧ Fa D ℓ (.U c) x y) ∨
      (Fa D ℓ (.U c) y z ∧ ∃ ℓ₁, ℓ < ℓ₁ ∧ Fa D ℓ₁ (.U c) x y) ∨
      (Fa D ℓ (.U c) x y ∧ ∃ ℓ₁, ℓ < ℓ₁ ∧ ∃ ℓ₂, ℓ₁ < ℓ₂ ∧ Fa D ℓ₂ (.U c) y z)
  | .stay, y, ℓ => ∃ x z,
      (Fa D ℓ (.U c) y z ∧ ∃ ℓ₁, ℓ < ℓ₁ ∧ Fa D ℓ₁ (.U c) x y) ∨
      (Fa D ℓ (.U c) x y ∧ ∃ ℓ₁, ℓ < ℓ₁ ∧ Fa D ℓ₁ (.U c) y z)

/-- A violation detected at `x` from time `ℓ` on (rules (17, left) and (23) for `M1`). -/
def Base (x : ℕ) (ℓ : ℤ) : Prop :=
  (∃ ℓ', ℓ ≤ ℓ' ∧ RVc D x ℓ') ∨
  ∃ y t ℓ', ℓ ≤ t ∧ ℓ ≤ ℓ' ∧
    ((Fa D t (.U .one) x y ∧ (NEc D .one .inc y ℓ' ∨ NEc D .one .dec y ℓ')) ∨
     (Fa D t (.U .two) x y ∧ NEc D .two .stay y ℓ'))

/-- A transition edge usable by (24) at time `ℓ`. -/
def Edge (ℓ : ℤ) (x y : ℕ) : Prop :=
  Fa D ℓ .T x y ∧ (∃ t, ℓ ≤ t ∧ Fa D t (.U .one) x y) ∧ (∃ t, ℓ ≤ t ∧ Fa D t (.U .two) x y)

/-- `S₀(x)` at `ℓ`: a violation at `x` or at a transition successor of `x`. -/
def Sc (x : ℕ) (ℓ : ℤ) : Prop := Base D x ℓ ∨ ∃ y, Edge D ℓ x y ∧ Base D y ℓ

/-- `G(x)` at `ℓ`. -/
def Gc (x : ℕ) (ℓ : ℤ) : Prop :=
  Sc D x ℓ ∧ ∃ y, Fa D ℓ (.U .one) x y ∧ Fa D ℓ (.U .two) x y

/-- The least model. -/
def Istar : IDB 0 → ℤ → ℕ → Prop
  | .S _, ℓ, x => D.InDomain x ∧ Sc D x ℓ
  | .RV, ℓ, x => D.InDomain x ∧ RVc D x ℓ
  | .NE c ε, ℓ, y => D.InDomain y ∧ NEc D c ε y ℓ
  | .G, ℓ, x => D.InDomain x ∧ Gc D x ℓ


variable {D}

theorem M1_Θz (i : Fin (M1.n + 1)) (α : Sign) : M1.Θ i α .zero = some (0, .inc, .stay) := rfl
theorem M1_Θp (i : Fin (M1.n + 1)) (α : Sign) : M1.Θ i α .pos = some (0, .dec, .stay) := rfl
theorem finRange_M1 : List.finRange M1.n = [] := rfl

/-- Two `U₁`-steps `x → y → z` from time `ℓ` on give a violation at `x`. -/
theorem base_of_two {x y z : ℕ} {ℓ t₁ t₂ : ℤ} (h1 : ℓ ≤ t₁) (h2 : ℓ ≤ t₂)
    (f1 : Fa D t₁ (.U .one) x y) (f2 : Fa D t₂ (.U .one) y z) : Base D x ℓ := by
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · exact Or.inr ⟨y, t₁, t₁, h1, h1, Or.inl ⟨f1, Or.inr ⟨x, z, Or.inr (Or.inr ⟨f1, t₂, h, f2⟩)⟩⟩⟩
  · exact Or.inr ⟨y, t₁, t₁, h1, h1, Or.inl ⟨f1, Or.inr ⟨x, z, Or.inl ⟨f2, f1⟩⟩⟩⟩
  · exact Or.inr ⟨y, t₁, t₂, h1, h2, Or.inl ⟨f1, Or.inl ⟨x, z, Or.inr (Or.inl ⟨f2, t₁, h, f1⟩)⟩⟩⟩

theorem sc_one {x y : ℕ} {ℓ ℓ' t : ℤ} (hl : ℓ ≤ ℓ') (ht : ℓ ≤ t) (hf : Fa D t (.U .one) x y)
    (hne : NEc D .one .inc y ℓ' ∨ NEc D .one .dec y ℓ') : Sc D x ℓ :=
  Or.inl (Or.inr ⟨y, t, ℓ', ht, hl, Or.inl ⟨hf, hne⟩⟩)

theorem sc_two {x y : ℕ} {ℓ ℓ' t : ℤ} (hl : ℓ ≤ ℓ') (ht : ℓ ≤ t) (hf : Fa D t (.U .two) x y)
    (hne : NEc D .two .stay y ℓ') : Sc D x ℓ :=
  Or.inl (Or.inr ⟨y, t, ℓ', ht, hl, Or.inr ⟨hf, hne⟩⟩)

theorem sc_step {x y : ℕ} {ℓ t₁ t₂ : ℤ} (hT : Fa D ℓ .T x y) (h1 : ℓ ≤ t₁)
    (f1 : Fa D t₁ (.U .one) x y) (h2 : ℓ ≤ t₂) (f2 : Fa D t₂ (.U .two) x y) (hy : Sc D y ℓ) :
    Sc D x ℓ := by
  rcases hy with hy | ⟨z, ⟨-, ⟨t₃, h3, f3⟩, -⟩, -⟩
  · exact Or.inr ⟨y, ⟨hT, ⟨t₁, h1, f1⟩, ⟨t₂, h2, f2⟩⟩, hy⟩
  · exact Or.inl (base_of_two h1 h3 f1 f3)

theorem istar_model : IsModel (piM M1) D (Istar D) := by
  refine ⟨fun P ℓ d h => by cases P <;> exact h.1, ?_⟩
  intro r hr ν hν ℓ hb
  simp [piM, rules17Left, rulesRV, rulesNE, rules23, rules24, rule25, violationPairs,
    allSigns, allDeltas, diaStarAnd, diaIf, List.finRange_succ, U, M1_Θz, M1_Θp, finRange_M1]
    at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Body.Holds, Istar] at hb ⊢
  all_goals refine ⟨hν _, ?_⟩
  -- (17, left)
  · exact Or.inl (Or.inl ⟨ℓ, le_rfl, hb.2⟩)
  · obtain ⟨ℓ', h, -, h'⟩ := hb
    exact Or.inl (Or.inl ⟨ℓ', h.le, h'⟩)
  -- (17, right), (18)
  all_goals try (obtain ⟨h1, ℓ', h2, h3⟩ := hb; exact ⟨_, _, _, ℓ', h2, h1, h3⟩)
  -- (19)–(22)
  all_goals try exact ⟨_, _, Or.inl hb⟩
  all_goals try exact ⟨_, _, Or.inr (Or.inl hb)⟩
  all_goals try exact ⟨_, _, Or.inr (Or.inr hb)⟩
  all_goals try exact ⟨_, _, Or.inr hb⟩
  -- (23)
  all_goals try exact sc_one le_rfl le_rfl hb.2 (Or.inl hb.1.2)
  all_goals try exact sc_one le_rfl le_rfl hb.2 (Or.inr hb.1.2)
  all_goals try exact sc_two le_rfl le_rfl hb.2 hb.1.2
  all_goals try (obtain ⟨⟨ℓ', h, -, hne⟩, hf⟩ := hb; exact sc_one h.le le_rfl hf (Or.inl hne))
  all_goals try (obtain ⟨⟨ℓ', h, -, hne⟩, hf⟩ := hb; exact sc_one h.le le_rfl hf (Or.inr hne))
  all_goals try (obtain ⟨⟨ℓ', h, -, hne⟩, hf⟩ := hb; exact sc_two h.le le_rfl hf hne)
  all_goals try (obtain ⟨⟨-, hne⟩, t, ht, hf⟩ := hb; exact sc_one le_rfl ht.le hf (Or.inl hne))
  all_goals try (obtain ⟨⟨-, hne⟩, t, ht, hf⟩ := hb; exact sc_one le_rfl ht.le hf (Or.inr hne))
  all_goals try (obtain ⟨⟨-, hne⟩, t, ht, hf⟩ := hb; exact sc_two le_rfl ht.le hf hne)
  all_goals try (obtain ⟨⟨ℓ', h, -, hne⟩, t, ht, hf⟩ := hb
                 exact sc_one h.le ht.le hf (Or.inl hne))
  all_goals try (obtain ⟨⟨ℓ', h, -, hne⟩, t, ht, hf⟩ := hb
                 exact sc_one h.le ht.le hf (Or.inr hne))
  all_goals try (obtain ⟨⟨ℓ', h, -, hne⟩, t, ht, hf⟩ := hb; exact sc_two h.le ht.le hf hne)
  -- (24)
  all_goals try (obtain ⟨hT, f1, f2, -, hy⟩ := hb; exact sc_step hT le_rfl f1 le_rfl f2 hy)
  all_goals try (obtain ⟨hT, f1, ⟨t₂, h2, f2⟩, -, hy⟩ := hb
                 exact sc_step hT le_rfl f1 h2.le f2 hy)
  all_goals try (obtain ⟨hT, ⟨t₁, h1, f1⟩, f2, -, hy⟩ := hb
                 exact sc_step hT h1.le f1 le_rfl f2 hy)
  all_goals try (obtain ⟨hT, ⟨t₁, h1, f1⟩, ⟨t₂, h2, f2⟩, -, hy⟩ := hb
                 exact sc_step hT h1.le f1 h2.le f2 hy)
  -- (25)
  obtain ⟨⟨-, hs⟩, f1, f2⟩ := hb
  exact ⟨hs, _, f1, f2⟩



/-! ### Every model contains these atoms -/

/-- The assignment `X ↦ x`, `Y ↦ y`, `Z ↦ z`. -/
def asg (x y z : ℕ) : Var → ℕ
  | .X => x
  | .Y => y
  | .Z => z

theorem dom_fact {ℓ : ℤ} {R : EDB} {x y : ℕ} (h : Fa D ℓ R x y) :
    D.InDomain x ∧ D.InDomain y := by
  obtain ⟨i, -, s, hs, hf⟩ := h
  exact ⟨⟨s, List.mem_of_getElem? hs, _, hf, Or.inl rfl⟩,
    ⟨s, List.mem_of_getElem? hs, _, hf, Or.inr rfl⟩⟩

theorem dom_asg {x y z : ℕ} (hx : D.InDomain x) (hy : D.InDomain y) (hz : D.InDomain z) :
    ∀ v, D.InDomain (asg x y z v)
  | .X => hx
  | .Y => hy
  | .Z => hz

section Model

variable {I : IDB M1.n → ℤ → ℕ → Prop} (hI : IsModel (piM M1) D I)
include hI

/-- Firing a rule of `π_{M1}` with the assignment `asg x y z`. -/
theorem fire {r : Rule M1.n} (hr : r ∈ piM M1) {x y z : ℕ} (hx : D.InDomain x)
    (hy : D.InDomain y) (hz : D.InDomain z) {ℓ : ℤ} (hb : r.body.Holds D I (asg x y z) ℓ) :
    I r.head ℓ (asg x y z r.headVar) :=
  hI.2 r hr _ (dom_asg hx hy hz) ℓ hb

theorem model_rv {x : ℕ} {ℓ : ℤ} (h : RVc D x ℓ) : I .RV ℓ x := by
  obtain ⟨R, y, z, ℓ', hl, f1, f2⟩ := h
  have hx := (dom_fact f1).1
  have hy := (dom_fact f1).2
  have hz := (dom_fact f2).2
  rcases R with _ | ⟨_ | _⟩
  · exact fire hI (r := ⟨.RV, .X, .and (.edb .T .X .Y) (.op .dia (.edb .T .X .Z))⟩)
      (by simp [piM, rulesRV]) hx hy hz ⟨f1, ℓ', hl, f2⟩
  · exact fire hI (r := ⟨.RV, .X, .and (.edb (.U .one) .X .Y) (.op .dia (.edb (.U .one) .X .Z))⟩)
      (by simp [piM, rulesRV, U]) hx hy hz ⟨f1, ℓ', hl, f2⟩
  · exact fire hI (r := ⟨.RV, .X, .and (.edb (.U .two) .X .Y) (.op .dia (.edb (.U .two) .X .Z))⟩)
      (by simp [piM, rulesRV, U]) hx hy hz ⟨f1, ℓ', hl, f2⟩

theorem model_ne {c : Counter} {ε : Delta} {y : ℕ} {ℓ : ℤ} (h : NEc D c ε y ℓ) :
    I (.NE c ε) ℓ y := by
  have hmem : ∀ r ∈ rulesNE M1.n c, r ∈ piM M1 := fun r hr => by
    cases c <;> simp [piM, hr]
  cases ε with
  | dec =>
    obtain ⟨x, z, ⟨f1, f2⟩ | ⟨f1, ℓ₁, h₁, ℓ₂, h₂, f2⟩ | ⟨f1, ℓ₁, h₁, f2⟩⟩ := h
    · exact fire hI (hmem _ (by simp [rulesNE])) (dom_fact f2).1 (dom_fact f1).1 (dom_fact f1).2
        (z := z) (r := ⟨.NE c .dec, .Y, .and (.edb (U c) .Y .Z) (.edb (U c) .X .Y)⟩) ⟨f1, f2⟩
    · exact fire hI (hmem _ (by simp [rulesNE])) (dom_fact f2).1 (dom_fact f1).1 (dom_fact f1).2
        (z := z) (r := ⟨.NE c .dec, .Y, .and (.edb (U c) .Y .Z)
          (.op .dia (.op .dia (.edb (U c) .X .Y)))⟩) ⟨f1, ℓ₁, h₁, ℓ₂, h₂, f2⟩
    · exact fire hI (hmem _ (by simp [rulesNE])) (dom_fact f1).1 (dom_fact f1).2 (dom_fact f2).2
        (z := z) (r := ⟨.NE c .dec, .Y, .and (.edb (U c) .X .Y) (.op .dia (.edb (U c) .Y .Z))⟩)
        ⟨f1, ℓ₁, h₁, f2⟩
  | inc =>
    obtain ⟨x, z, ⟨f1, f2⟩ | ⟨f1, ℓ₁, h₁, f2⟩ | ⟨f1, ℓ₁, h₁, ℓ₂, h₂, f2⟩⟩ := h
    · exact fire hI (hmem _ (by simp [rulesNE])) (dom_fact f2).1 (dom_fact f1).1 (dom_fact f1).2
        (z := z) (r := ⟨.NE c .inc, .Y, .and (.edb (U c) .Y .Z) (.edb (U c) .X .Y)⟩) ⟨f1, f2⟩
    · exact fire hI (hmem _ (by simp [rulesNE])) (dom_fact f2).1 (dom_fact f1).1 (dom_fact f1).2
        (z := z) (r := ⟨.NE c .inc, .Y, .and (.edb (U c) .Y .Z) (.op .dia (.edb (U c) .X .Y))⟩)
        ⟨f1, ℓ₁, h₁, f2⟩
    · exact fire hI (hmem _ (by simp [rulesNE])) (dom_fact f1).1 (dom_fact f1).2 (dom_fact f2).2
        (z := z) (r := ⟨.NE c .inc, .Y, .and (.edb (U c) .X .Y)
          (.op .dia (.op .dia (.edb (U c) .Y .Z)))⟩) ⟨f1, ℓ₁, h₁, ℓ₂, h₂, f2⟩
  | stay =>
    obtain ⟨x, z, ⟨f1, ℓ₁, h₁, f2⟩ | ⟨f1, ℓ₁, h₁, f2⟩⟩ := h
    · exact fire hI (hmem _ (by simp [rulesNE])) (dom_fact f2).1 (dom_fact f1).1 (dom_fact f1).2
        (z := z) (r := ⟨.NE c .stay, .Y, .and (.edb (U c) .Y .Z) (.op .dia (.edb (U c) .X .Y))⟩)
        ⟨f1, ℓ₁, h₁, f2⟩
    · exact fire hI (hmem _ (by simp [rulesNE])) (dom_fact f1).1 (dom_fact f1).2 (dom_fact f2).2
        (z := z) (r := ⟨.NE c .stay, .Y, .and (.edb (U c) .X .Y) (.op .dia (.edb (U c) .Y .Z))⟩)
        ⟨f1, ℓ₁, h₁, f2⟩

/-- Rules (23) (both `♢*` variants) fire. -/
theorem model_23 {c : Counter} {e : Delta} {x y : ℕ} {ℓ ℓ' t : ℤ}
    (hmem : ∀ α : Sign, ∀ b ∈ diaStarAnd (.idb (.NE c e) .Y) (diaIf α (.edb (U c) .X .Y)),
      (⟨.S 0, .X, b⟩ : Rule M1.n) ∈ piM M1)
    (hl : ℓ ≤ ℓ') (hne : I (.NE c e) ℓ' y) (ht : ℓ ≤ t) (hf : Fa D t (.U c) x y) :
    I (.S 0) ℓ x := by
  have hx := (dom_fact hf).1
  have hy := (dom_fact hf).2
  rcases hl.eq_or_lt with rfl | hl <;> rcases ht.eq_or_lt with rfl | ht
  · exact fire hI (hmem .zero (.and (.idb (.NE c e) .Y) (.edb (U c) .X .Y))
      (by simp [diaStarAnd, diaIf])) hx hy hy (z := y) ⟨hne, hf⟩
  · exact fire hI (hmem .pos (.and (.idb (.NE c e) .Y) (.op .dia (.edb (U c) .X .Y)))
      (by simp [diaStarAnd, diaIf])) hx hy hy (z := y) ⟨hne, t, ht, hf⟩
  · exact fire hI (hmem .zero (.and (.op .dia (.idb (.NE c e) .Y)) (.edb (U c) .X .Y))
      (by simp [diaStarAnd, diaIf])) hx hy hy (z := y) ⟨⟨ℓ', hl, hne⟩, hf⟩
  · exact fire hI (hmem .pos (.and (.op .dia (.idb (.NE c e) .Y)) (.op .dia (.edb (U c) .X .Y)))
      (by simp [diaStarAnd, diaIf])) hx hy hy (z := y) ⟨⟨ℓ', hl, hne⟩, t, ht, hf⟩

theorem model_base {x : ℕ} {ℓ : ℤ} (h : Base D x ℓ) : I (.S 0) ℓ x := by
  rcases h with ⟨ℓ', hl, hrv⟩ | ⟨y, t, ℓ', ht, hl, ⟨hf, hne | hne⟩ | ⟨hf, hne⟩⟩
  · have hrv' := model_rv hI hrv
    obtain ⟨R, y, z, -, -, f1, -⟩ := hrv
    have hx := (dom_fact f1).1
    rcases hl.eq_or_lt with rfl | hl
    · exact fire hI (r := ⟨.S 0, .X, .idb .RV .X⟩) (by decide) hx hx hx (y := x) (z := x) hrv'
    · exact fire hI (r := ⟨.S 0, .X, .op .dia (.idb .RV .X)⟩) (by decide) hx hx hx (y := x)
        (z := x) ⟨ℓ', hl, hrv'⟩
  · refine model_23 hI (fun α b hb => ?_) hl (model_ne hI hne) ht hf
    cases α <;> simp only [diaStarAnd, diaIf, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      rcases hb with rfl | rfl <;> decide
  · refine model_23 hI (fun α b hb => ?_) hl (model_ne hI hne) ht hf
    cases α <;> simp only [diaStarAnd, diaIf, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      rcases hb with rfl | rfl <;> decide
  · refine model_23 hI (fun α b hb => ?_) hl (model_ne hI hne) ht hf
    cases α <;> simp only [diaStarAnd, diaIf, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      rcases hb with rfl | rfl <;> decide

theorem model_sc {x : ℕ} {ℓ : ℤ} (h : Sc D x ℓ) : I (.S 0) ℓ x := by
  rcases h with h | ⟨y, ⟨hT, ⟨t₁, h1, f1⟩, ⟨t₂, h2, f2⟩⟩, hy⟩
  · exact model_base hI h
  have hS := model_base hI hy
  have hx := (dom_fact hT).1
  have hyd := (dom_fact hT).2
  rcases h1.eq_or_lt with rfl | h1 <;> rcases h2.eq_or_lt with rfl | h2
  · exact fire hI (r := ⟨.S 0, .X, .and (.edb .T .X .Y) (.and (.edb (U .one) .X .Y)
      (.and (.edb (U .two) .X .Y) (.idb (.S 0) .Y)))⟩) (by decide) hx hyd hyd (z := y)
      ⟨hT, f1, f2, hS⟩
  · exact fire hI (r := ⟨.S 0, .X, .and (.edb .T .X .Y) (.and (.edb (U .one) .X .Y)
      (.and (.op .dia (.edb (U .two) .X .Y)) (.idb (.S 0) .Y)))⟩) (by decide) hx hyd hyd (z := y)
      ⟨hT, f1, ⟨t₂, h2, f2⟩, hS⟩
  · exact fire hI (r := ⟨.S 0, .X, .and (.edb .T .X .Y) (.and (.op .dia (.edb (U .one) .X .Y))
      (.and (.edb (U .two) .X .Y) (.idb (.S 0) .Y)))⟩) (by decide) hx hyd hyd (z := y)
      ⟨hT, ⟨t₁, h1, f1⟩, f2, hS⟩
  · exact fire hI (r := ⟨.S 0, .X, .and (.edb .T .X .Y) (.and (.op .dia (.edb (U .one) .X .Y))
      (.and (.op .dia (.edb (U .two) .X .Y)) (.idb (.S 0) .Y)))⟩) (by decide) hx hyd hyd
      (z := y) ⟨hT, ⟨t₁, h1, f1⟩, ⟨t₂, h2, f2⟩, hS⟩

theorem model_G {x : ℕ} {ℓ : ℤ} (h : Gc D x ℓ) : I .G ℓ x := by
  obtain ⟨hs, y, f1, f2⟩ := h
  exact fire hI (r := rule25 M1.n) (by decide) (dom_fact f1).1 (dom_fact f1).2 (dom_fact f1).2
    (z := y) ⟨model_sc hI hs, f1, f2⟩

end Model

/-- **The query `(π_{M1}, G)` is first-order rewritable**: `D, π_{M1}, ℓ ⊨ G(d)` iff a fixed
first-order condition `Gc` (with at most one transition step) holds in `D`. -/
theorem entails_G_iff (D : Instance) (ℓ : ℤ) (d : ℕ) :
    Entails (piM M1) D ℓ .G d ↔ Gc D d ℓ :=
  ⟨fun h => (h (Istar D) istar_model).2, fun h _ hI => model_G hI h⟩


/-! ## The paper's reduction (proof of Lemma 6 (ii)) fails for `M1`

Graph `G` with nodes `v₀ = v_s, v₁, v₂, v₃ = v_t` and edges `v₀ → v₁ → v₂`: `v_t` is not
reachable from `v_s`.  The computation of `M1` is `(s₀, k, 0)`, so `a_k = k` and `b_k = 0`.
Following the paper, object `(v_i, k)` (`0 ≤ k ≤ 3`) is the number `4k + i`, and `D_G` contains

* `U₁((v_t, k), (v_t, k))` at times `0` and `1`, for every `k`;
* for every edge `(v_i, v_j)` and `0 ≤ k ≤ 2`: `T((v_i,k),(v_j,k+1))` at `0`,
  `U₁((v_i,k),(v_j,k+1))` at `a_k = k`, and `U₂((v_i,k),(v_j,k+1))` at `b_k = 0`.

The paper claims that `D_G, π_M, 0 ⊨ G((v_s, 0))` iff `v_t` is reachable from `v_s`. -/

/-- The edges of the graph. -/
def gEdge (i j : ℕ) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

theorem not_reach : ¬ Relation.ReflTransGen gEdge 0 3 := by
  have : ∀ j, Relation.ReflTransGen gEdge 0 j → j ≤ 2 := by
    intro j h
    induction h with
    | refl => omega
    | tail _ he _ => rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  intro h
  have := this 3 h
  omega

/-- `D_G`, with the queried object `(v_s, 0) = 0` and the queried timestamp `0`. -/
def DG : Instance where
  start := 0
  slices :=
    [ [⟨.U .one, 3, 3⟩, ⟨.U .one, 7, 7⟩, ⟨.U .one, 11, 11⟩, ⟨.U .one, 15, 15⟩,
       ⟨.T, 0, 5⟩, ⟨.T, 1, 6⟩, ⟨.T, 4, 9⟩, ⟨.T, 5, 10⟩, ⟨.T, 8, 13⟩, ⟨.T, 9, 14⟩,
       ⟨.U .two, 0, 5⟩, ⟨.U .two, 1, 6⟩, ⟨.U .two, 4, 9⟩, ⟨.U .two, 5, 10⟩, ⟨.U .two, 8, 13⟩,
       ⟨.U .two, 9, 14⟩,
       ⟨.U .one, 0, 5⟩, ⟨.U .one, 1, 6⟩],
      [⟨.U .one, 3, 3⟩, ⟨.U .one, 7, 7⟩, ⟨.U .one, 11, 11⟩, ⟨.U .one, 15, 15⟩,
       ⟨.U .one, 4, 9⟩, ⟨.U .one, 5, 10⟩],
      [⟨.U .one, 8, 13⟩, ⟨.U .one, 9, 14⟩] ]
  obj := 0
  time := 0

/-- Yet `D_G, π_{M1}, 0 ⊨ G((v_s, 0))`: the instance is a yes-instance. The derivation is
`NE₁^{−1}((v₁,1))` at `0` (by `U₁((v₀,0),(v₁,1))` at `0` and `U₁((v₁,1),(v₂,2))` at `1`),
then `S₀((v₀,0))` by (23) for `(s₀, 0, +)`, then `G((v₀,0))` by (25). -/
theorem DG_yes : IsYes q1 DG := by
  have f0 : Fa DG 0 (.U .one) 0 5 := ⟨0, rfl, _, rfl, by decide⟩
  have f1 : Fa DG 1 (.U .one) 5 10 := ⟨1, rfl, _, rfl, by decide⟩
  have f2 : Fa DG 0 (.U .two) 0 5 := ⟨0, rfl, _, rfl, by decide⟩
  refine ⟨by decide, ⟨le_rfl, by decide⟩, (dom_fact f0).1, ?_⟩
  refine (entails_G_iff DG 0 0).mpr ⟨Or.inl (Or.inr ⟨5, 0, 0, le_rfl, le_rfl,
    Or.inl ⟨f0, Or.inr ⟨0, 10, Or.inr (Or.inr ⟨f0, 1, by norm_num, f1⟩)⟩⟩⟩), 5, f0, f2⟩

/-- The paper's reduction maps a no-instance of reachability to a yes-instance. -/
theorem paper_reduction_fails : ¬ Relation.ReflTransGen gEdge 0 3 ∧ IsYes q1 DG :=
  ⟨not_reach, DG_yes⟩

end Counterexample

#print axioms Counterexample.entails_G_iff
#print axioms Counterexample.paper_reduction_fails
