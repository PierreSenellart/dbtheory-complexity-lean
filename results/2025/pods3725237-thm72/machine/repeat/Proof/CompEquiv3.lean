import Proof.CompEquiv2

/-!
# The computed chains against the specified ones: chains and lists of chains
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- Related steps. -/
def StepRel (n : ℕ) (st : Pred k Q × Pred k Q) (st' : List ℕ × List ℕ) : Prop :=
  CE (k := k) (Q := Q) n st.1 st'.1 ∧ CE (k := k) (Q := Q) n st.2 st'.2

/-- A computed chain related to a chain over letters (with an empty first loop). -/
def ChainRel (n : ℕ) (steps : List (Pred k Q × Pred k Q)) (ch : Chain) : Prop :=
  CE (k := k) (Q := Q) n pFalse ch.init ∧ List.Forall₂ (StepRel (k := k) (Q := Q) n) steps ch.steps

theorem lang_congr {S₀ S₀' : List ℕ} {steps steps' : List (List ℕ × List ℕ)}
    (h0 : ∀ a, a ∈ S₀ ↔ a ∈ S₀')
    (h : List.Forall₂ (fun st st' => (∀ a, a ∈ st.1 ↔ a ∈ st'.1) ∧ (∀ a, a ∈ st.2 ↔ a ∈ st'.2))
      steps steps') (u : List ℕ) : Lang S₀ steps u ↔ Lang S₀' steps' u := by
  induction h generalizing S₀ S₀' u with
  | nil =>
    simp only [Lang]
    exact forall_congr' fun a => imp_congr_right fun _ => h0 a
  | @cons st st' rest rest' hst _ ih =>
    obtain ⟨C, S⟩ := st
    obtain ⟨C', S'⟩ := st'
    simp only [Lang]
    constructor
    · rintro ⟨u₁, a, u₂, rfl, h1, h2, h3⟩
      exact ⟨u₁, a, u₂, rfl, fun b hb => (h0 b).mp (h1 b hb), (hst.1 a).mp h2,
        (ih hst.2 u₂).mp h3⟩
    · rintro ⟨u₁, a, u₂, rfl, h1, h2, h3⟩
      exact ⟨u₁, a, u₂, rfl, fun b hb => (h0 b).mpr (h1 b hb), (hst.1 a).mpr h2,
        (ih hst.2 u₂).mpr h3⟩

theorem ChainRel.lang {steps : List (Pred k Q × Pred k Q)} {ch : Chain}
    (h : ChainRel n steps ch) (u : List ℕ) :
    Lang (schain n pFalse steps).init (schain n pFalse steps).steps u ↔ Lang ch.init ch.steps u := by
  refine lang_congr h.1 ?_ u
  simp only [schain]
  rw [List.forall₂_map_left_iff]
  exact h.2.imp fun _ _ hr => ⟨hr.1, hr.2⟩

theorem ChainRel.len {steps : List (Pred k Q × Pred k Q)} {ch : Chain} (h : ChainRel n steps ch) :
    ch.len = steps.length := h.2.length_eq.symm

theorem CE.lt {P : Pred k Q} {l : List ℕ} (h : CE n P l) : ∀ a ∈ l, a < n₀ k Q n := by
  intro a ha
  obtain ⟨s, hs, -, rfl⟩ := mem_cls.mp ((h a).mpr ha)
  exact code_lt hs

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, by simp [ha], hr⟩

theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih a ha
      exact ⟨b, by simp [hb], hr⟩

theorem ChainRel.letters {steps : List (Pred k Q × Pred k Q)} {ch : Chain} (h : ChainRel n steps ch) :
    ch.Letters (· < n₀ k Q n) := by
  refine ⟨h.1.lt, fun st hst => ?_⟩
  obtain ⟨a, -, hr⟩ := forall₂_exists_left h.2 st hst
  exact ⟨hr.1.lt, hr.2.lt⟩

/-! ## Lists -/

theorem forall₂_map_map {α γ δ : Type*} {R : γ → δ → Prop} (l : List α) {f : α → γ} {g : α → δ}
    (h : ∀ a ∈ l, R (f a) (g a)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem forall₂_flatMap {α γ δ : Type*} {R : γ → δ → Prop} (l : List α) {f : α → List γ}
    {g : α → List δ} (h : ∀ a ∈ l, List.Forall₂ R (f a) (g a)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem forall₂_replicate {α β : Type*} {R : α → β → Prop} {a : α} {b : β} (h : R a b) (m : ℕ) :
    List.Forall₂ R (List.replicate m a) (List.replicate m b) := by
  induction m with
  | zero => exact .nil
  | succ m ih => exact .cons h ih

theorem forall₂_single {α β : Type*} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    List.Forall₂ R [a] [b] := .cons h .nil

theorem forall₂_fixed {ps : List (Pred k Q)} {cs : List (List ℕ)}
    (h : List.Forall₂ (CE n) ps cs) : List.Forall₂ (StepRel n) (fixedS ps) (fixedC cs) := by
  unfold fixedS fixedC
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ hr => ⟨hr, ce_false⟩

theorem chainRel_fixed {ps : List (Pred k Q)} {cs : List (List ℕ)}
    (h : List.Forall₂ (CE n) ps cs) : ChainRel n (fixedS ps) ⟨[], fixedC cs⟩ :=
  ⟨ce_false, forall₂_fixed h⟩

/-- Chain together class equivalences for lists built by appending. -/
macro "rel_tac" : tactic => `(tactic| (
  repeat' (first
    | exact List.rel_append ?_ ?_
    | refine List.rel_append ?_ ?_
    | refine forall₂_replicate ?_ _
    | refine forall₂_single ?_
    | exact ce_bits | exact ce_cont | exact ce_bit _ | exact ce_start | exact ce_delim
    | exact ce_nonContent | exact ce_nonBit | exact ce_bitOrStart | exact ce_hdr
    | exact ce_inner | exact ce_content _ | exact ce_false | exact ce_pX | exact ce_pY)))

section Specs

variable (M : MultiTapeTM k Bool Q) (x : List Bool) (N : ℕ)

theorem rel_kSteps : ChainRel x.length (kSteps M N) (kChainC M x N) := by
  refine ⟨ce_false, ?_⟩
  unfold kSteps kChainC
  simp only
  refine List.rel_append (List.rel_append ?_ (forall₂_fixed (forall₂_replicate (ce_bit false) _))) ?_
  · exact .cons ⟨ce_start, ce_pX⟩ (.cons ⟨ce_content _, ce_false⟩ .nil)
  · refine .cons ⟨ce_bit true, ce_pX⟩ (.cons ⟨?_, ce_pY⟩ (.cons ⟨ce_acc, ce_false⟩ .nil))
    exact ce_hdrExact (h0 M) (by simp [h0])

end Specs

end PartB
