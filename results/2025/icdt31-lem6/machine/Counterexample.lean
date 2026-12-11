import Problem

/-!
# A non-halting machine for which `(π_M, G)` is a bounded (first-order) query

`M₀` has one state `s₀` and `Θ(s₀, α, 0) = (s₀, +1, 0)` for both `α`, while `Θ(s₀, α, +)` is
undefined. Started in `(s₀, 0, 0)` it runs forever through `(s₀, m, 0)`, so it does not halt and
its counters stay non-negative: it is a legal `Problem.Param`.

Because `Θ(s₀, α, +)` is undefined, rules (23, left) contain `S₀(X) ← ♢*NE₁^ε(Y) ∧ ♢^α U₁(X, Y)`
for every `ε` and both `α`. Hence two consecutive steps of rule (24) can always be replaced by a
single rule (23): the middle object has an incoming and an outgoing `U₁` at non-negative relative
times, so it violates some `NE₁^ε`. We prove that the fifth stage `Unf 5` of the naive bottom-up
evaluation is already a fixpoint, so that for every database `D`, timestamp `ℓ`, IDB `P` and
object `d`, `D, π_{M₀}, ℓ ⊨ P(d)` iff `Unf 5 P ℓ d` (`entails_iff_unf`).
`Unf 5` is a fixed unfolding of the finitely many rules of `π_{M₀}` five levels deep. It does
not depend on `D`, so it is a fixed first-order formula over `D` with `<` on timestamps.
-/

namespace Counterexample

open Problem Problem.TwoCounterMachine

/-! ## The machine -/

/-- `M₀`: one state; `Θ(s₀, α, 0) = (s₀, +1, 0)`, `Θ(s₀, α, +)` undefined. -/
abbrev M0 : TwoCounterMachine where
  n := 0
  Θ := fun _ _ β => match β with
    | .zero => some (0, .inc, .stay)
    | .pos => none

lemma run_M0 (m : ℕ) : M0.run m = some ⟨0, m, 0⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [run, ih, Option.bind_some, step]
    simp only [M0, sgn, Delta.toInt, ite_true]
    push_cast
    rfl

lemma M0_nonneg : M0.CountersNonneg := by
  intro m c h
  rw [run_M0] at h
  cases h
  exact ⟨by positivity, le_rfl⟩

lemma M0_not_halts : ¬ M0.Halts := by
  rintro ⟨m, c, h, hs⟩
  rw [run_M0] at h
  cases h
  simp [step, M0, sgn] at hs

/-- `M₀` as a value of the fixed part of the problem. -/
def q0 : Param := ⟨M0, M0_nonneg, M0_not_halts⟩

/-! ## Bottom-up evaluation, generically -/

section Generic

variable {n : ℕ} (prog : List (Rule n)) (D : Instance)

/-- One round of rule application. -/
def Step (J : IDB n → ℤ → ℕ → Prop) : IDB n → ℤ → ℕ → Prop :=
  fun P ℓ d => ∃ r ∈ prog, r.head = P ∧ ∃ ν : Var → ℕ, (∀ v, D.InDomain (ν v)) ∧
    ν r.headVar = d ∧ r.body.Holds D J ν ℓ

/-- The `k`-th stage of the bottom-up evaluation. -/
def Unf : ℕ → IDB n → ℤ → ℕ → Prop
  | 0 => fun _ _ _ => False
  | k + 1 => Step prog D (Unf k)

variable {prog D}

lemma Body.holds_mono {J J' : IDB n → ℤ → ℕ → Prop} (h : ∀ P ℓ d, J P ℓ d → J' P ℓ d)
    (ν : Var → ℕ) : ∀ (b : Body n) (ℓ : ℤ), b.Holds D J ν ℓ → b.Holds D J' ν ℓ
  | .edb _ _ _, _, hb => hb
  | .idb P x, ℓ, hb => h P ℓ _ hb
  | .and φ ψ, ℓ, hb => ⟨holds_mono h ν φ ℓ hb.1, holds_mono h ν ψ ℓ hb.2⟩
  | .op .next φ, ℓ, hb => holds_mono h ν φ _ hb
  | .op .prev φ, ℓ, hb => holds_mono h ν φ _ hb
  | .op .dia φ, ℓ, hb => let ⟨ℓ', h1, h2⟩ := hb; ⟨ℓ', h1, holds_mono h ν φ _ h2⟩
  | .op .diaPast φ, ℓ, hb => let ⟨ℓ', h1, h2⟩ := hb; ⟨ℓ', h1, holds_mono h ν φ _ h2⟩

lemma step_mono {J J' : IDB n → ℤ → ℕ → Prop} (h : ∀ P ℓ d, J P ℓ d → J' P ℓ d) :
    ∀ P ℓ d, Step prog D J P ℓ d → Step prog D J' P ℓ d := by
  rintro P ℓ d ⟨r, hr, hh, ν, hν, hd, hb⟩
  exact ⟨r, hr, hh, ν, hν, hd, Body.holds_mono h ν _ _ hb⟩

lemma unf_succ_mono : ∀ k P ℓ d, Unf prog D k P ℓ d → Unf prog D (k + 1) P ℓ d
  | 0, _, _, _, h => h.elim
  | k + 1, _, _, _, h => step_mono (unf_succ_mono k) _ _ _ h

lemma unf_mono {k k' : ℕ} (hk : k ≤ k') {P ℓ d} (h : Unf prog D k P ℓ d) :
    Unf prog D k' P ℓ d := by
  induction hk with
  | refl => exact h
  | step _ ih => exact unf_succ_mono _ _ _ _ ih

/-- Every model contains every stage. -/
lemma unf_le_model {I : IDB n → ℤ → ℕ → Prop} (hI : IsModel prog D I) :
    ∀ k P ℓ d, Unf prog D k P ℓ d → I P ℓ d
  | 0, _, _, _, h => h.elim
  | k + 1, _, _, _, ⟨r, hr, rfl, ν, hν, rfl, hb⟩ =>
    hI.2 r hr ν hν _ (Body.holds_mono (unf_le_model hI k) ν _ _ hb)

/-- A stage that is closed under one more round is a model. -/
lemma unf_isModel {N : ℕ} (hfix : ∀ P ℓ d, Unf prog D (N + 1) P ℓ d → Unf prog D N P ℓ d) :
    IsModel prog D (Unf prog D N) := by
  refine ⟨fun P ℓ d h => ?_, fun r hr ν hν ℓ hb => hfix _ _ _ ⟨r, hr, rfl, ν, hν, rfl, hb⟩⟩
  cases N with
  | zero => exact h.elim
  | succ N => obtain ⟨r, -, -, ν, hν, rfl, -⟩ := h; exact hν _

/-- At a fixpoint stage, entailment is membership in that stage. -/
lemma entails_iff_of_fix {N : ℕ}
    (hfix : ∀ P ℓ d, Unf prog D (N + 1) P ℓ d → Unf prog D N P ℓ d) (ℓ : ℤ) (P : IDB n)
    (d : ℕ) : Entails prog D ℓ P d ↔ Unf prog D N P ℓ d :=
  ⟨fun h => h _ (unf_isModel hfix), fun h _ hI => unf_le_model hI N P ℓ d h⟩

end Generic

/-! ## The rules of `π_{M₀}`, classified -/

/-- The IDB symbols occurring in a body. -/
def _root_.Problem.Body.idbs {n : ℕ} : Body n → List (IDB n)
  | .edb _ _ _ => []
  | .idb P _ => [P]
  | .and φ ψ => φ.idbs ++ ψ.idbs
  | .op _ φ => φ.idbs

/-- Bodies agree on interpretations that agree on the IDBs occurring in them. -/
lemma Body.holds_congr {n : ℕ} {D : Instance} {J J' : IDB n → ℤ → ℕ → Prop} (ν : Var → ℕ) :
    ∀ (b : Body n), (∀ P ∈ b.idbs, ∀ ℓ d, J P ℓ d ↔ J' P ℓ d) →
      ∀ ℓ, b.Holds D J ν ℓ ↔ b.Holds D J' ν ℓ
  | .edb _ _ _, _, _ => Iff.rfl
  | .idb P x, h, ℓ => h P (by simp [Body.idbs]) ℓ _
  | .and φ ψ, h, ℓ => and_congr
      (holds_congr ν φ (fun P hP => h P (by simp [Body.idbs, hP])) ℓ)
      (holds_congr ν ψ (fun P hP => h P (by simp [Body.idbs, hP])) ℓ)
  | .op .next φ, h, ℓ => holds_congr ν φ h _
  | .op .prev φ, h, ℓ => holds_congr ν φ h _
  | .op .dia φ, h, ℓ => exists_congr fun _ => and_congr Iff.rfl (holds_congr ν φ h _)
  | .op .diaPast φ, h, ℓ => exists_congr fun _ => and_congr Iff.rfl (holds_congr ν φ h _)

/-- `RV` and the `NE` symbols, defined by bodies without IDB atoms. -/
def IsBase : IDB 0 → Bool
  | .RV => true
  | .NE _ _ => true
  | _ => false

open Body Var in
/-- The body of rule (24) for `Θ(s₀, α, 0) = (s₀, +1, 0)`. -/
def body24 (α : Sign) : Body 0 :=
  .and (edb .T X Y) (.and (diaIf α (edb (U .one) X Y))
    (.and (diaIf .zero (edb (U .two) X Y)) (idb (.S 0) Y)))

/-- The four kinds of rules of `π_{M₀}`. -/
def Kind (r : Rule 0) : Bool :=
  (IsBase r.head && r.body.idbs.isEmpty) ||
  (r.head == .S 0 && r.body.idbs.all IsBase) ||
  (r.head == .S 0 && r.headVar == .X && (r.body == body24 .zero || r.body == body24 .pos)) ||
  (r == rule25 0)

lemma kind_all : ∀ r ∈ piM M0, Kind r = true := by decide

/-! ## Facts and the domain -/

lemma inDomain_of_hasFact {D : Instance} {ℓ : ℤ} {R : EDB} {a b : ℕ}
    (h : D.HasFact ℓ ⟨R, a, b⟩) : D.InDomain a ∧ D.InDomain b := by
  obtain ⟨i, -, s, hs, hf⟩ := h
  have hs' : s ∈ D.slices := List.mem_of_getElem? hs
  exact ⟨⟨s, hs', _, hf, Or.inl rfl⟩, ⟨s, hs', _, hf, Or.inr rfl⟩⟩

/-- The assignment `X ↦ x, Y ↦ y, Z ↦ z`. -/
def asg (x y z : ℕ) : Var → ℕ
  | .X => x
  | .Y => y
  | .Z => z

lemma asg_dom {D : Instance} {x y z : ℕ} (hx : D.InDomain x) (hy : D.InDomain y)
    (hz : D.InDomain z) : ∀ v, D.InDomain (asg x y z v) := by
  intro v; cases v <;> assumption

/-! ## The collapse of two steps of rule (24) -/

section Collapse

variable {D : Instance}

local notation "U1" => EDB.U Counter.one

/-- `NE₁^ε(y)` is derived at `min τ₀ τ₁` for some `ε`, from `U₁(x, y)` at `τ₀` and `U₁(y, z)` at
`τ₁`. -/
lemma ne_of_two {x y z : ℕ} {τ₀ τ₁ : ℤ} (h₀ : D.HasFact τ₀ ⟨U1, x, y⟩)
    (h₁ : D.HasFact τ₁ ⟨U1, y, z⟩) :
    ∃ ε, Unf (piM M0) D 1 (.NE .one ε) (min τ₀ τ₁) y := by
  have hx := (inDomain_of_hasFact h₀).1
  have hy := (inDomain_of_hasFact h₀).2
  have hz := (inDomain_of_hasFact h₁).2
  rcases lt_trichotomy τ₀ τ₁ with hlt | heq | hgt
  · -- `NE₁^{-1}(Y) ← U₁(X, Y) ∧ ♢U₁(Y, Z)`
    refine ⟨.dec, ⟨.NE .one .dec, .Y, .and (.edb U1 .X .Y) (.op .dia (.edb U1 .Y .Z))⟩,
      by decide, rfl, asg x y z, asg_dom hx hy hz, rfl, ?_⟩
    rw [min_eq_left hlt.le]
    exact ⟨h₀, τ₁, hlt, h₁⟩
  · -- `NE₁^{-1}(Y) ← U₁(Y, Z) ∧ U₁(X, Y)`
    subst heq
    refine ⟨.dec, ⟨.NE .one .dec, .Y, .and (.edb U1 .Y .Z) (.edb U1 .X .Y)⟩,
      by decide, rfl, asg x y z, asg_dom hx hy hz, rfl, ?_⟩
    rw [min_self]
    exact ⟨h₁, h₀⟩
  · -- `NE₁^0(Y) ← U₁(Y, Z) ∧ ♢U₁(X, Y)`
    refine ⟨.stay, ⟨.NE .one .stay, .Y, .and (.edb U1 .Y .Z) (.op .dia (.edb U1 .X .Y))⟩,
      by decide, rfl, asg x y z, asg_dom hx hy hz, rfl, ?_⟩
    rw [min_eq_right hgt.le]
    exact ⟨h₁, τ₀, hgt, h₀⟩

lemma mem_rule23 (α : Sign) (ε : Delta) :
    (⟨.S 0, .X, .and (.idb (.NE .one ε) .Y) (diaIf α (.edb U1 .X .Y))⟩ : Rule 0) ∈ piM M0 ∧
    (⟨.S 0, .X, .and (.op .dia (.idb (.NE .one ε) .Y)) (diaIf α (.edb U1 .X .Y))⟩ : Rule 0) ∈
      piM M0 := by
  cases α <;> cases ε <;> decide

/-- **Collapse.** If `U₁(x, y)` holds at `τ₀ ≥ ℓ` and `U₁(y, z)` at `τ₁ ≥ ℓ`, then `S₀(x)` is
derived at `ℓ` by a rule (23), at stage 2. -/
lemma collapse {x y z : ℕ} {ℓ τ₀ τ₁ : ℤ} (h₀ : D.HasFact τ₀ ⟨U1, x, y⟩)
    (h₁ : D.HasFact τ₁ ⟨U1, y, z⟩) (hτ₀ : ℓ ≤ τ₀) (hτ₁ : ℓ ≤ τ₁) :
    Unf (piM M0) D 2 (.S 0) ℓ x := by
  obtain ⟨ε, hne⟩ := ne_of_two h₀ h₁
  have hx := (inDomain_of_hasFact h₀).1
  have hy := (inDomain_of_hasFact h₀).2
  set α : Sign := if τ₀ = ℓ then .zero else .pos with hα
  have hU : (diaIf α (.edb U1 .X .Y) : Body 0).Holds D (Unf (piM M0) D 1) (asg x y x) ℓ := by
    by_cases h : τ₀ = ℓ
    · simp only [hα, h, ite_true, diaIf]; subst h; exact h₀
    · simp only [hα, h, ite_false, diaIf]; exact ⟨τ₀, lt_of_le_of_ne hτ₀ (Ne.symm h), h₀⟩
  rcases eq_or_lt_of_le (le_min hτ₀ hτ₁) with hm | hm
  · refine ⟨_, (mem_rule23 α ε).1, rfl, asg x y x, asg_dom hx hy hx, rfl, ?_, hU⟩
    rw [hm]; exact hne
  · exact ⟨_, (mem_rule23 α ε).2, rfl, asg x y x, asg_dom hx hy hx, rfl, ⟨_, hm, hne⟩, hU⟩

end Collapse

/-! ## The fixpoint -/

section Fixpoint

variable {D : Instance}

/-- `RV` and `NE` are the same at every positive stage. -/
lemma unf_base {P : IDB 0} (hP : IsBase P = true) {k : ℕ} (hk : 1 ≤ k) (ℓ : ℤ) (d : ℕ) :
    Unf (piM M0) D k P ℓ d ↔ Unf (piM M0) D 1 P ℓ d := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  constructor <;> rintro ⟨r, hr, rfl, ν, hν, hd, hb⟩ <;> refine ⟨r, hr, rfl, ν, hν, hd, ?_⟩ <;>
  · have hK := kind_all r hr
    have hemp : r.body.idbs = [] := by
      revert hK
      simp only [Kind, hP, Bool.true_and, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
      rintro (((h | ⟨h, -⟩) | ⟨⟨h, -⟩, -⟩) | h)
      · simpa using h
      · rw [h] at hP; simp [IsBase] at hP
      · rw [h] at hP; simp [IsBase] at hP
      · rw [h] at hP; simp [IsBase, rule25] at hP
    exact (Body.holds_congr ν r.body (by simp [hemp]) ℓ).1 hb

/-- Bodies without `S` or `G` atoms hold equally at all positive stages. -/
lemma holds_of_allBase {b : Body 0} (hb : b.idbs.all IsBase = true) {k k' : ℕ} (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (ν : Var → ℕ) (ℓ : ℤ) :
    b.Holds D (Unf (piM M0) D k) ν ℓ ↔ b.Holds D (Unf (piM M0) D k') ν ℓ := by
  refine Body.holds_congr ν b (fun P hP ℓ d => ?_) ℓ
  have hPb : IsBase P = true := List.all_eq_true.1 hb P hP
  exact (unf_base hPb hk ℓ d).trans (unf_base hPb hk' ℓ d).symm

/-- The shape of a derivation of `S₀(x)` at stage `k + 1`. -/
lemma unf_S_cases {k : ℕ} {ℓ : ℤ} {x : ℕ} (h : Unf (piM M0) D (k + 1) (.S 0) ℓ x) :
    (∃ r ∈ piM M0, r.head = .S 0 ∧ r.body.idbs.all IsBase = true ∧ ∃ ν : Var → ℕ,
        (∀ v, D.InDomain (ν v)) ∧ ν r.headVar = x ∧ r.body.Holds D (Unf (piM M0) D k) ν ℓ) ∨
    (∃ α y, D.HasFact ℓ ⟨.T, x, y⟩ ∧
      (diaIf α (.edb (EDB.U .one) .X .Y) : Body 0).Holds D (Unf (piM M0) D k) (asg x y x) ℓ ∧
      D.HasFact ℓ ⟨EDB.U .two, x, y⟩ ∧ Unf (piM M0) D k (.S 0) ℓ y) := by
  obtain ⟨r, hr, hh, ν, hν, hd, hb⟩ := h
  have hK := kind_all r hr
  simp only [Kind, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hK
  rcases hK with (((⟨h1, -⟩ | ⟨-, h2⟩) | ⟨⟨-, hX⟩, h3⟩) | h4)
  · rw [hh] at h1; simp [IsBase] at h1
  · exact Or.inl ⟨r, hr, hh, h2, ν, hν, hd, hb⟩
  · right
    rw [hX] at hd
    subst hd
    have key : ∀ α, r.body = body24 α → ∃ α y, D.HasFact ℓ ⟨.T, ν .X, y⟩ ∧
        (diaIf α (.edb (EDB.U .one) .X .Y) : Body 0).Holds D (Unf (piM M0) D k)
          (asg (ν .X) y (ν .X)) ℓ ∧
        D.HasFact ℓ ⟨EDB.U .two, ν .X, y⟩ ∧ Unf (piM M0) D k (.S 0) ℓ y := by
      intro α hα
      rw [hα] at hb
      obtain ⟨hT, hU1, hU2, hS⟩ := hb
      refine ⟨α, ν .Y, hT, ?_, hU2, hS⟩
      cases α
      · exact hU1
      · obtain ⟨ℓ', h1, h2⟩ := hU1; exact ⟨ℓ', h1, h2⟩
    rcases h3 with h3 | h3
    · exact key _ h3
    · exact key _ h3
  · subst h4; simp [rule25] at hh

/-- From `♢^α U₁(x, y)` at `ℓ`, a time `τ ≥ ℓ` of `U₁(x, y)`. -/
lemma time_of_diaIf {J : IDB 0 → ℤ → ℕ → Prop} {α : Sign} {x y : ℕ} {ℓ : ℤ}
    (h : (diaIf α (.edb (EDB.U .one) .X .Y) : Body 0).Holds D J (asg x y x) ℓ) :
    ∃ τ, ℓ ≤ τ ∧ D.HasFact τ ⟨EDB.U .one, x, y⟩ := by
  cases α
  · exact ⟨ℓ, le_rfl, h⟩
  · obtain ⟨τ, h1, h2⟩ := h; exact ⟨τ, h1.le, h2⟩

/-- Re-deriving `S₀(x)` by rule (24) from `S₀(y)` at a given stage. -/
lemma unf_S_of_link {k : ℕ} {α : Sign} {x y : ℕ} {ℓ : ℤ} (hT : D.HasFact ℓ ⟨.T, x, y⟩)
    (hU1 : (diaIf α (.edb (EDB.U .one) .X .Y) : Body 0).Holds D (Unf (piM M0) D k)
      (asg x y x) ℓ)
    (hU2 : D.HasFact ℓ ⟨EDB.U .two, x, y⟩) (hS : Unf (piM M0) D k (.S 0) ℓ y) :
    Unf (piM M0) D (k + 1) (.S 0) ℓ x := by
  have hx := (inDomain_of_hasFact hT).1
  have hy := (inDomain_of_hasFact hT).2
  have hmem : (⟨.S 0, .X, body24 α⟩ : Rule 0) ∈ piM M0 := by cases α <;> decide
  refine ⟨_, hmem, rfl, asg x y x, asg_dom hx hy hx, rfl, hT, ?_, hU2, hS⟩
  cases α
  · exact hU1
  · obtain ⟨ℓ', h1, h2⟩ := hU1; exact ⟨ℓ', h1, h2⟩

/-- **The `S₀` part stabilizes from stage 3 on.** -/
lemma unf_S_succ {k : ℕ} (hk : 3 ≤ k) {ℓ : ℤ} {x : ℕ}
    (h : Unf (piM M0) D (k + 1) (.S 0) ℓ x) : Unf (piM M0) D k (.S 0) ℓ x := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases unf_S_cases h with ⟨r, hr, hh, hall, ν, hν, hd, hb⟩ | ⟨α, y, hT, hU1, hU2, hSy⟩
  · exact ⟨r, hr, hh, ν, hν, hd,
      (holds_of_allBase hall (k := k + 1) (k' := k) (by omega) (by omega) ν ℓ).1 hb⟩
  · rcases unf_S_cases hSy with ⟨r, hr, hh, hall, ν, hν, hd, hb⟩ | ⟨α', z, hT', hU1', -, -⟩
    · -- `S₀(y)` comes from a rule (17) or (23): it is at stage 2 ≤ k
      have hy2 : Unf (piM M0) D 2 (.S 0) ℓ y :=
        ⟨r, hr, hh, ν, hν, hd,
          (holds_of_allBase hall (k := k) (k' := 1) (by omega) le_rfl ν ℓ).1 hb⟩
      have hU1k : (diaIf α (.edb (EDB.U .one) .X .Y) : Body 0).Holds D (Unf (piM M0) D k)
          (asg x y x) ℓ := by
        cases α
        · exact hU1
        · obtain ⟨ℓ', h1, h2⟩ := hU1; exact ⟨ℓ', h1, h2⟩
      exact unf_S_of_link hT hU1k hU2 (unf_mono (by omega) hy2)
    · -- two steps of rule (24): collapse
      obtain ⟨τ₀, hτ₀, h₀⟩ := time_of_diaIf hU1
      obtain ⟨τ₁, hτ₁, h₁⟩ := time_of_diaIf hU1'
      exact unf_mono (by omega) (collapse h₀ h₁ hτ₀ hτ₁)

/-- **Stage 5 is a fixpoint.** -/
lemma unf_fix (P : IDB 0) (ℓ : ℤ) (d : ℕ) :
    Unf (piM M0) D 6 P ℓ d → Unf (piM M0) D 5 P ℓ d := by
  -- it suffices that stage 5 is contained in stage 4, since stage 6 is a round over stage 5
  have h54 : ∀ P ℓ d, Unf (piM M0) D 5 P ℓ d → Unf (piM M0) D 4 P ℓ d := by
    intro P ℓ d h
    cases P with
    | S i =>
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      exact unf_S_succ (k := 4) (by omega) h
    | RV => exact (unf_base rfl (by omega) ℓ d).2 ((unf_base rfl (by omega) ℓ d).1 h)
    | NE c ε => exact (unf_base rfl (by omega) ℓ d).2 ((unf_base rfl (by omega) ℓ d).1 h)
    | G =>
      obtain ⟨r, hr, hh, ν, hν, hd, hb⟩ := h
      have hK := kind_all r hr
      simp only [Kind, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hK
      rcases hK with (((⟨h1, -⟩ | ⟨h2, -⟩) | ⟨⟨h3, -⟩, -⟩) | h4)
      · rw [hh] at h1; simp [IsBase] at h1
      · rw [hh] at h2; cases h2
      · rw [hh] at h3; cases h3
      · subst h4
        obtain ⟨hS, hU⟩ := hb
        exact ⟨rule25 0, hr, hh, ν, hν, hd, unf_S_succ (k := 3) le_rfl hS, hU⟩
  exact fun h => step_mono h54 P ℓ d h

/-- **Entailment for `π_{M₀}` is the fifth stage of bottom-up evaluation**, for every database. -/
theorem entails_iff_unf (D : Instance) (ℓ : ℤ) (P : IDB 0) (d : ℕ) :
    Entails (piM M0) D ℓ P d ↔ Unf (piM M0) D 5 P ℓ d :=
  entails_iff_of_fix (fun P ℓ d => unf_fix P ℓ d) ℓ P d

/-- The yes-instances for `M₀`, in terms of the fifth stage. -/
theorem isYes_q0_iff (D : Instance) :
    IsYes q0 D ↔ 2 ≤ D.slices.length ∧ D.InTem D.time ∧ D.InDomain D.obj ∧
      Unf (piM M0) D 5 .G D.time D.obj := by
  unfold IsYes
  rw [show q0.1 = M0 from rfl, entails_iff_unf]

end Fixpoint

/-! ## The paper's reduction fails for `M₀`

The graph has vertices `s = v₀, v₁, v₂, t = v₃` and arcs `v₀ → v₁ → v₂`, so `t` is not reachable
from `s`. For `M₀`, `a_k = k` and `b_k = 0`. Below is the database `D_G` of the paper's proof of
Lemma 6 (ii), with levels `0, …, 3` and object `(v, k)` numbered `4k + v`. Its slices are at
times `0, 1, 2`. In `D_G`, `G((s, 0))` is entailed at time `0`. -/

/-- The edge facts `T` at `0`, `U₁` at `a_k = k`, `U₂` at `b_k = 0`, for the arcs `(u, w)` and
the levels `k < 3`, and the loops `U₁((t,k),(t,k))` at `0` and `1`. -/
def DG : Instance where
  start := 0
  slices :=
    [ -- time 0
      (List.range 3).flatMap (fun k => [⟨.T, 4*k, 4*(k+1)+1⟩, ⟨.T, 4*k+1, 4*(k+1)+2⟩,
        ⟨.U .two, 4*k, 4*(k+1)+1⟩, ⟨.U .two, 4*k+1, 4*(k+1)+2⟩]) ++
      [⟨.U .one, 0, 5⟩, ⟨.U .one, 1, 6⟩] ++
      (List.range 4).map (fun k => ⟨.U .one, 4*k+3, 4*k+3⟩),
      -- time 1
      [⟨.U .one, 4, 9⟩, ⟨.U .one, 5, 10⟩] ++
      (List.range 4).map (fun k => ⟨.U .one, 4*k+3, 4*k+3⟩),
      -- time 2
      [⟨.U .one, 8, 13⟩, ⟨.U .one, 9, 14⟩] ]
  obj := 0
  time := 0

/-- **`D_G` is a yes-instance**, although `t` is not reachable from `s`. -/
theorem isYes_DG : IsYes q0 DG := by
  have h05 : DG.HasFact 0 ⟨.U .one, 0, 5⟩ := ⟨0, rfl, _, rfl, by decide⟩
  have h510 : DG.HasFact 1 ⟨.U .one, 5, 10⟩ := ⟨1, rfl, _, rfl, by decide⟩
  have h05' : DG.HasFact 0 ⟨.U .two, 0, 5⟩ := ⟨0, rfl, _, rfl, by decide⟩
  have hS : Unf (piM M0) DG 2 (.S 0) 0 0 := collapse h05 h510 le_rfl (by norm_num)
  have hx := (inDomain_of_hasFact h05).1
  have hy := (inDomain_of_hasFact h05).2
  have hG : Unf (piM M0) DG 3 .G 0 0 :=
    ⟨rule25 0, by decide, rfl, asg 0 5 0, asg_dom hx hy hx, rfl, hS, h05, h05'⟩
  exact ⟨by decide, ⟨le_rfl, by decide⟩, hx,
    fun I hI => unf_le_model hI 3 _ _ _ hG⟩

end Counterexample

#print axioms Counterexample.isYes_q0_iff
#print axioms Counterexample.isYes_DG
