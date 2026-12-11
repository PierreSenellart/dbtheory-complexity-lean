import Proof.Auto

/-!
# Runs of the automata of the reduction, over an ordered transition system
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A]

/-- `x` is the least element. -/
def IsMinA (x : A) : Prop := ∀ y, x ≤ y

/-- `x` is the greatest element. -/
def IsMaxA (x : A) : Prop := ∀ y, y ≤ x

/-- `y` is the successor of `x`. -/
def SuccA (x y : A) : Prop := x < y ∧ ∀ z, x < z → y ≤ z

open Classical in
/-- The conditions read by a transition, on the coordinates `s` of the state and `a` of the
letter. -/
noncomputable def cd (s a : A) : Cd where
  aMin := decide (IsMinA a)
  aMax := decide (IsMaxA a)
  sMax := decide (IsMaxA s)
  succ := decide (SuccA s a)
  eq := decide (a = s)
  pos := decide (RelMap tsPosIn ![s, a])
  neg := decide (RelMap tsNegIn ![s, a])
  sv := decide (RelMap tsStateVar ![a])
  nxt := decide (RelMap tsNext ![a, s])

/-- The coordinate selected for the target. -/
def selC : Sel → A → A → A
  | .same, s, _ => s
  | .letter, _, a => a

/-- One step. -/
noncomputable def stepL (s : St × A) (a : LTag × A) : Option (St × A) :=
  (δ s.1 a.1 (cd s.2 a.2)).map fun p => (p.1, selC p.2 s.2 a.2)

/-- A run. -/
noncomputable def runL : St × A → List (LTag × A) → Option (St × A)
  | s, [] => some s
  | s, a :: w => (stepL s a).bind fun s' => runL s' w

/-- Acceptance by the automaton of family `f` on the coordinate `x`. -/
def AccL (f : Fam) (x : A) (w : List (LTag × A)) : Prop :=
  ∃ s, runL (f.init, x) w = some s ∧ s.1.final = true

/-- Letters of the alphabet `Γ`: neither marker. -/
def IsSymT (ℓ : LTag) : Prop := ℓ ≠ .start ∧ ℓ ≠ .stop

@[simp] theorem runL_nil (s : St × A) : runL s [] = some s := rfl

theorem runL_cons (s : St × A) (a : LTag × A) (w : List (LTag × A)) :
    runL s (a :: w) = (stepL s a).bind fun s' => runL s' w := rfl

theorem runL_append (s : St × A) (u v : List (LTag × A)) :
    runL s (u ++ v) = (runL s u).bind fun s' => runL s' v := by
  induction u generalizing s with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, runL_cons, ih]
      cases stepL s a <;> simp

theorem runL_concat (s : St × A) (u : List (LTag × A)) (a : LTag × A) :
    runL s (u ++ [a]) = (runL s u).bind fun s' => stepL s' a := by
  rw [runL_append]
  cases runL s u with
  | none => rfl
  | some t => simp [runL_cons]

theorem stepL_some {s t : St × A} {a : LTag × A} (h : stepL s a = some t) :
    ∃ sel, δ s.1 a.1 (cd s.2 a.2) = some (t.1, sel) ∧ t.2 = selC sel s.2 a.2 := by
  unfold stepL at h
  cases hδ : δ s.1 a.1 (cd s.2 a.2) with
  | none => rw [hδ] at h; simp at h
  | some p =>
      rw [hδ] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨p.2, rfl, rfl⟩

theorem stepL_eq {s : St × A} {a : LTag × A} {σ' : St} {sel : Sel}
    (h : δ s.1 a.1 (cd s.2 a.2) = some (σ', sel)) :
    stepL s a = some (σ', selC sel s.2 a.2) := by
  unfold stepL; rw [h]; rfl

theorem stepL_none {s : St × A} {a : LTag × A} (h : δ s.1 a.1 (cd s.2 a.2) = none) :
    stepL s a = none := by
  unfold stepL; rw [h]; rfl

/-! ### The shape of accepted words -/

theorem run_mid : ∀ (w : List (LTag × A)) (σ : St) (y : A) (s : St × A),
    σ ≠ σ.fam.init → σ.final = false → runL (σ, y) w = some s → s.1.final = true →
      ∃ u b, w = u ++ [b] ∧ b.1 = .stop ∧ ∀ c ∈ u, IsSymT c.1
  | [], σ, y, s, _, hf, hr, hs => by
      simp only [runL_nil, Option.some.injEq] at hr
      subst hr; simp_all
  | a :: w, σ, y, s, hi, hf, hr, hs => by
      rw [runL_cons] at hr
      cases h : stepL (σ, y) a with
      | none => rw [h] at hr; simp at hr
      | some t =>
          rw [h] at hr
          simp only [Option.bind_some] at hr
          obtain ⟨sel, hδ, -⟩ := stepL_some h
          obtain ⟨-, hti, htf, -, hst⟩ := δ_some hδ
          have hns : a.1 ≠ .start := fun h' => hi (hst.1 h')
          by_cases hstop : a.1 = .stop
          · cases w with
            | nil => exact ⟨[], a, rfl, hstop, by simp⟩
            | cons d w' =>
                exfalso
                rw [runL_cons] at hr
                cases h2 : stepL t d with
                | none => rw [h2] at hr; simp at hr
                | some t2 =>
                    obtain ⟨sel2, hδ2, -⟩ := stepL_some h2
                    have := (δ_some hδ2).2.2.2.1
                    rw [htf.2 hstop] at this
                    exact absurd this (by simp)
          · have htf' : t.1.final = false := by
              cases hh : t.1.final
              · rfl
              · exact absurd (htf.1 hh) hstop
            obtain ⟨u, b, rfl, hb, hu⟩ := run_mid w t.1 t.2 s hti htf' hr hs
            refine ⟨a :: u, b, rfl, hb, ?_⟩
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact ⟨hns, hstop⟩
            · exact hu c hc

/-- Every word accepted by an automaton of the construction has the shape
`start · u · stop` with `u` over `Γ`. -/
theorem acc_shape {f : Fam} {x : A} {w : List (LTag × A)} (h : AccL f x w) :
    ∃ a u b, w = a :: (u ++ [b]) ∧ a.1 = .start ∧ b.1 = .stop ∧ ∀ c ∈ u, IsSymT c.1 := by
  obtain ⟨s, hr, hs⟩ := h
  cases w with
  | nil =>
      simp only [runL_nil, Option.some.injEq] at hr
      subst hr; simp [init_final] at hs
  | cons a w =>
      rw [runL_cons] at hr
      cases h : stepL (f.init, x) a with
      | none => rw [h] at hr; simp at hr
      | some t =>
          rw [h] at hr
          simp only [Option.bind_some] at hr
          obtain ⟨sel, hδ, -⟩ := stepL_some h
          have ha := δ_init_letter hδ
          obtain ⟨-, hti, htf, -, -⟩ := δ_some hδ
          have htf' : t.1.final = false := by
            cases hh : t.1.final
            · rfl
            · rw [ha] at htf; exact absurd (htf.1 hh) (by simp)
          obtain ⟨u, b, rfl, hb, hu⟩ := run_mid w t.1 t.2 s hti htf' hr hs
          exact ⟨a, u, b, rfl, ha, hb, hu⟩

/-- A run never ends in an initial state, except the empty run. -/
theorem run_to_init {s t : St × A} {u : List (LTag × A)} (h : runL s u = some t)
    (ht : t.1 = t.1.fam.init) : u = [] := by
  induction u using List.reverseRecOn generalizing t with
  | nil => rfl
  | append_singleton u a _ =>
      exfalso
      rw [runL_concat] at h
      cases h2 : runL s u with
      | none => rw [h2] at h; simp at h
      | some t' =>
          rw [h2] at h
          simp only [Option.bind_some] at h
          obtain ⟨sel, hδ, -⟩ := stepL_some h
          exact (δ_some hδ).2.1 ht

/-! ### The query automaton -/

theorem run_q1 (x : A) : ∀ u : List (LTag × A), (∀ c ∈ u, IsSymT c.1) →
    runL (.q1, x) u = some (.q1, x)
  | [], _ => rfl
  | a :: u, h => by
      obtain ⟨ℓ, y⟩ := a
      have ha := h _ List.mem_cons_self
      cases ℓ with
      | start => exact absurd rfl ha.1
      | stop => exact absurd rfl ha.2
      | sym k b =>
          rw [runL_cons, stepL_eq (σ' := .q1) (sel := .same) rfl]
          exact run_q1 x u fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem accQ_iff (x : A) (w : List (LTag × A)) :
    AccL .Q x w ↔
      ∃ a u b, w = a :: (u ++ [b]) ∧ a.1 = .start ∧ b.1 = .stop ∧ ∀ c ∈ u, IsSymT c.1 := by
  refine ⟨acc_shape, ?_⟩
  rintro ⟨⟨ℓa, ya⟩, u, ⟨ℓb, yb⟩, rfl, ha, hb, hu⟩
  simp only at ha hb
  subst ha hb
  refine ⟨(.q2, x), ?_, rfl⟩
  rw [runL_cons, stepL_eq (σ' := .q1) (sel := .same) rfl]
  simp only [Option.bind_some, selC]
  rw [runL_append, run_q1 x u hu]
  simp only [Option.bind_some, runL_cons, runL_nil]
  rw [stepL_eq (σ' := .q2) (sel := .same) rfl]
  rfl

end Thm1
