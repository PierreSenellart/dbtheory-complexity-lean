import Spec

/-!
# Max-flow facts for `Spec.Net`

Weak duality for cuts, augmentation along residual paths (organized by reachability
layers rather than explicit paths), Ford–Fulkerson on integral flows, and the consequence
needed for NP membership: every maximum flow can be replaced by an integral maximum flow
whose active vertices are among the original ones, together with a cut certifying its
maximality.
-/

namespace MFProof

open Spec Classical

set_option linter.unusedSectionVars false

variable {A : Type} [Fintype A]

/-- The structural conditions a well-formed network satisfies. -/
structure Good (N : Net A) (s t : A) : Prop where
  tail_ex : ∀ e, N.edge e → ∃ u, N.tail e u
  head_ex : ∀ e, N.edge e → ∃ u, N.head e u
  tail_uniq : ∀ e u u', N.tail e u → N.tail e u' → u = u'
  head_uniq : ∀ e u u', N.head e u → N.head e u' → u = u'
  tail_edge : ∀ e u, N.tail e u → N.edge e ∧ N.node u
  head_edge : ∀ e u, N.head e u → N.edge e ∧ N.node u
  src_iff : ∀ x, N.src x ↔ x = s
  snk_iff : ∀ x, N.snk x ↔ x = t
  s_node : N.node s
  t_node : N.node t
  st : s ≠ t

namespace Net

variable (N : Net A)

theorem inflow_eq (F : A → ℝ) (v : A) :
    N.inflow F v = ∑ e, if N.edge e ∧ N.head e v then F e else 0 :=
  finsum_setOf_eq_sum _ _

theorem outflow_eq (F : A → ℝ) (v : A) :
    N.outflow F v = ∑ e, if N.edge e ∧ N.tail e v then F e else 0 :=
  finsum_setOf_eq_sum _ _

theorem inflow_add (F G : A → ℝ) (v : A) :
    N.inflow (F + G) v = N.inflow F v + N.inflow G v := by
  rw [inflow_eq, inflow_eq, inflow_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem outflow_add (F G : A → ℝ) (v : A) :
    N.outflow (F + G) v = N.outflow F v + N.outflow G v := by
  rw [outflow_eq, outflow_eq, outflow_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem inflow_nonneg {F : A → ℝ} (hF : ∀ e, N.edge e → 0 ≤ F e) (v : A) :
    0 ≤ N.inflow F v := by
  rw [inflow_eq]
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs with h
  · exact hF e h.1
  · exact le_rfl

theorem outflow_nonneg {F : A → ℝ} (hF : ∀ e, N.edge e → 0 ≤ F e) (v : A) :
    0 ≤ N.outflow F v := by
  rw [outflow_eq]
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs with h
  · exact hF e h.1
  · exact le_rfl

/-- Positive inflow comes from a positive edge. -/
theorem exists_of_inflow_pos {F : A → ℝ} {v : A} (h : 0 < N.inflow F v) :
    ∃ e, N.edge e ∧ N.head e v ∧ F e ≠ 0 := by
  rw [inflow_eq] at h
  by_contra hcon
  push Not at hcon
  have : (∑ e, if N.edge e ∧ N.head e v then F e else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by
      split_ifs with h'
      · exact hcon e h'.1 h'.2
      · rfl
  linarith

theorem exists_of_outflow_pos {F : A → ℝ} {v : A} (h : 0 < N.outflow F v) :
    ∃ e, N.edge e ∧ N.tail e v ∧ F e ≠ 0 := by
  rw [outflow_eq] at h
  by_contra hcon
  push Not at hcon
  have : (∑ e, if N.edge e ∧ N.tail e v then F e else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by
      split_ifs with h'
      · exact hcon e h'.1 h'.2
      · rfl
  linarith

theorem le_inflow {F : A → ℝ} (hF : ∀ e, N.edge e → 0 ≤ F e) {v e : A} (he : N.edge e)
    (hh : N.head e v) : F e ≤ N.inflow F v := by
  rw [inflow_eq]
  have := Finset.single_le_sum (f := fun e => if N.edge e ∧ N.head e v then F e else 0)
    (fun e' _ => by
      show 0 ≤ (if N.edge e' ∧ N.head e' v then F e' else 0)
      split_ifs with h
      · exact hF e' h.1
      · exact le_rfl) (Finset.mem_univ e)
  simpa [he, hh] using this

theorem le_outflow {F : A → ℝ} (hF : ∀ e, N.edge e → 0 ≤ F e) {v e : A} (he : N.edge e)
    (hh : N.tail e v) : F e ≤ N.outflow F v := by
  rw [outflow_eq]
  have := Finset.single_le_sum (f := fun e => if N.edge e ∧ N.tail e v then F e else 0)
    (fun e' _ => by
      show 0 ≤ (if N.edge e' ∧ N.tail e' v then F e' else 0)
      split_ifs with h
      · exact hF e' h.1
      · exact le_rfl) (Finset.mem_univ e)
  simpa [he, hh] using this

/-- A flow concentrated on one edge. -/
noncomputable def unit (e : A) (c : ℝ) : A → ℝ := fun e' => if e' = e then c else 0

theorem inflow_unit {e : A} (he : N.edge e) (c : ℝ) (x : A) :
    N.inflow (unit e c) x = if N.head e x then c else 0 := by
  rw [inflow_eq, Finset.sum_eq_single e]
  · simp [unit, he]
  · intro b _ hb
    simp [unit, hb]
  · simp

theorem outflow_unit {e : A} (he : N.edge e) (c : ℝ) (x : A) :
    N.outflow (unit e c) x = if N.tail e x then c else 0 := by
  rw [outflow_eq, Finset.sum_eq_single e]
  · simp [unit, he]
  · intro b _ hb
    simp [unit, hb]
  · simp

end Net

variable {N : Net A} {s t : A}

namespace Good

variable (hG : Good N s t)
include hG

theorem value_eq (F : A → ℝ) : N.value F = N.outflow F s - N.inflow F s := by
  have : {x | N.src x} = {s} := by
    ext x
    simp [hG.src_iff]
  unfold Net.value
  rw [this, finsum_mem_singleton]

/-- The edges leaving a vertex set. -/
def TailIn (N : Net A) (C : A → Prop) (e : A) : Prop := ∃ v, C v ∧ N.tail e v

/-- The edges entering a vertex set. -/
def HeadIn (N : Net A) (C : A → Prop) (e : A) : Prop := ∃ v, C v ∧ N.head e v

theorem sum_tail (C : A → Prop) (F : A → ℝ) :
    (∑ v, if C v ∧ N.node v then N.outflow F v else 0) =
      ∑ e, if N.edge e ∧ TailIn N C e then F e else 0 := by
  simp_rw [Net.outflow_eq]
  have : ∀ v, (if C v ∧ N.node v then
      (∑ e, if N.edge e ∧ N.tail e v then F e else 0) else 0) =
      ∑ e, if (C v ∧ N.node v) ∧ (N.edge e ∧ N.tail e v) then F e else 0 := by
    intro v
    split_ifs with h
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp [h]
    · simp [h]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : N.edge e
  · obtain ⟨u, hu⟩ := hG.tail_ex e he
    rw [Finset.sum_eq_single u]
    · by_cases hCu : C u
      · have hT : TailIn N C e := ⟨u, hCu, hu⟩
        simp [hCu, he, hu, (hG.tail_edge e u hu).2, hT]
      · have : ¬ TailIn N C e := by
          rintro ⟨w, hw, hwt⟩
          exact hCu (hG.tail_uniq e w u hwt hu ▸ hw)
        simp [hCu, this]
    · intro b _ hb
      have : ¬ N.tail e b := fun h => hb (hG.tail_uniq e b u h hu)
      simp [this]
    · simp
  · simp [he]

theorem sum_head (C : A → Prop) (F : A → ℝ) :
    (∑ v, if C v ∧ N.node v then N.inflow F v else 0) =
      ∑ e, if N.edge e ∧ HeadIn N C e then F e else 0 := by
  simp_rw [Net.inflow_eq]
  have : ∀ v, (if C v ∧ N.node v then
      (∑ e, if N.edge e ∧ N.head e v then F e else 0) else 0) =
      ∑ e, if (C v ∧ N.node v) ∧ (N.edge e ∧ N.head e v) then F e else 0 := by
    intro v
    split_ifs with h
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp [h]
    · simp [h]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : N.edge e
  · obtain ⟨u, hu⟩ := hG.head_ex e he
    rw [Finset.sum_eq_single u]
    · by_cases hCu : C u
      · have hT : HeadIn N C e := ⟨u, hCu, hu⟩
        simp [hCu, he, hu, (hG.head_edge e u hu).2, hT]
      · have : ¬ HeadIn N C e := by
          rintro ⟨w, hw, hwt⟩
          exact hCu (hG.head_uniq e w u hwt hu ▸ hw)
        simp [hCu, this]
    · intro b _ hb
      have : ¬ N.head e b := fun h => hb (hG.head_uniq e b u h hu)
      simp [this]
    · simp
  · simp [he]

/-- **The value of a conserved flow across a cut.** -/
theorem cut_value (C : A → Prop) (hs : C s) (ht : ¬ C t) (F : A → ℝ)
    (hcons : ∀ v, N.node v → ¬ N.src v → ¬ N.snk v → N.inflow F v = N.outflow F v) :
    N.value F = (∑ e, if N.edge e ∧ TailIn N C e ∧ ¬ HeadIn N C e then F e else 0) -
      ∑ e, if N.edge e ∧ ¬ TailIn N C e ∧ HeadIn N C e then F e else 0 := by
  have h1 : (∑ v, if C v ∧ N.node v then N.outflow F v - N.inflow F v else 0) =
      N.outflow F s - N.inflow F s := by
    rw [Finset.sum_eq_single s]
    · simp [hs, hG.s_node]
    · intro v _ hv
      split_ifs with h
      · have hnt : v ≠ t := fun h' => ht (h' ▸ h.1)
        rw [hcons v h.2 (fun h' => hv ((hG.src_iff v).mp h'))
          (fun h' => hnt ((hG.snk_iff v).mp h')), sub_self]
      · rfl
    · simp
  have h2 : (∑ v, if C v ∧ N.node v then N.outflow F v - N.inflow F v else 0) =
      (∑ v, if C v ∧ N.node v then N.outflow F v else 0) -
        ∑ v, if C v ∧ N.node v then N.inflow F v else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hG.value_eq, ← h1, h2, hG.sum_tail, hG.sum_head, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : N.edge e <;> by_cases h1 : TailIn N C e <;> by_cases h2 : HeadIn N C e <;>
    simp [he, h1, h2]

/-- **Weak duality.** -/
theorem value_le_cut (C : A → Prop) (hs : C s) (ht : ¬ C t) {F : A → ℝ} (hF : N.IsFlow F)
    (hfin : ∀ e, N.edge e → TailIn N C e → ¬ HeadIn N C e → ¬ N.inf e) :
    N.value F ≤ ∑ e, if N.edge e ∧ TailIn N C e ∧ ¬ HeadIn N C e then (N.cap e : ℝ) else 0 := by
  rw [hG.cut_value C hs ht F hF.2.2]
  have h1 : (∑ e, if N.edge e ∧ TailIn N C e ∧ ¬ HeadIn N C e then F e else 0) ≤
      ∑ e, if N.edge e ∧ TailIn N C e ∧ ¬ HeadIn N C e then (N.cap e : ℝ) else 0 :=
    Finset.sum_le_sum fun e _ => by
      split_ifs with h
      · exact hF.2.1 e h.1 (hfin e h.1 h.2.1 h.2.2)
      · exact le_rfl
  have h2 : 0 ≤ ∑ e, if N.edge e ∧ ¬ TailIn N C e ∧ HeadIn N C e then F e else 0 :=
    Finset.sum_nonneg fun e _ => by
      split_ifs with h
      · exact hF.1 e h.1
      · exact le_rfl
  linarith

/-- **Equality in weak duality** under complementary slackness. -/
theorem value_eq_cut (C : A → Prop) (hs : C s) (ht : ¬ C t) {F : A → ℝ}
    (hcons : ∀ v, N.node v → ¬ N.src v → ¬ N.snk v → N.inflow F v = N.outflow F v)
    (hsat : ∀ e, N.edge e → TailIn N C e → ¬ HeadIn N C e → F e = N.cap e)
    (hzero : ∀ e, N.edge e → ¬ TailIn N C e → HeadIn N C e → F e = 0) :
    N.value F = ∑ e, if N.edge e ∧ TailIn N C e ∧ ¬ HeadIn N C e then (N.cap e : ℝ) else 0 := by
  rw [hG.cut_value C hs ht F hcons]
  have h1 : (∑ e, if N.edge e ∧ TailIn N C e ∧ ¬ HeadIn N C e then F e else 0) =
      ∑ e, if N.edge e ∧ TailIn N C e ∧ ¬ HeadIn N C e then (N.cap e : ℝ) else 0 :=
    Finset.sum_congr rfl fun e _ => by
      split_ifs with h
      · exact hsat e h.1 h.2.1 h.2.2
      · rfl
  have h2 : (∑ e, if N.edge e ∧ ¬ TailIn N C e ∧ HeadIn N C e then F e else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by
      split_ifs with h
      · exact hzero e h.1 h.2.1 h.2.2
      · rfl
  rw [h1, h2, sub_zero]

/-- A cut with complementary slackness certifies a maximum flow. -/
theorem isMaxFlow_of_cut (C : A → Prop) (hs : C s) (ht : ¬ C t) {F : A → ℝ} (hF : N.IsFlow F)
    (hfin : ∀ e, N.edge e → TailIn N C e → ¬ HeadIn N C e → ¬ N.inf e)
    (hsat : ∀ e, N.edge e → TailIn N C e → ¬ HeadIn N C e → F e = N.cap e)
    (hzero : ∀ e, N.edge e → ¬ TailIn N C e → HeadIn N C e → F e = 0) :
    N.IsMaxFlow F := by
  refine ⟨hF, fun G hGf => ?_⟩
  rw [hG.value_eq_cut C hs ht hF.2.2 hsat hzero]
  exact hG.value_le_cut C hs ht hGf hfin

end Good

/-! ### Residual reachability and augmentation -/

/-- One residual step for an integral flow: forward along an edge with room for one more
unit, or backward along an edge carrying at least one unit. -/
def Res (N : Net A) (F : A → ℝ) (u v : A) : Prop :=
  ∃ e, N.edge e ∧ ((N.tail e u ∧ N.head e v ∧ (N.inf e ∨ F e + 1 ≤ N.cap e)) ∨
    (N.tail e v ∧ N.head e u ∧ 1 ≤ F e))

/-- Residual reachability within `n` steps. -/
def Reach (N : Net A) (F : A → ℝ) (s : A) : ℕ → A → Prop
  | 0, v => v = s
  | n + 1, v => Reach N F s n v ∨ ∃ u, Reach N F s n u ∧ Res N F u v

theorem Reach.mono {F : A → ℝ} {n : ℕ} {v : A} (h : Reach N F s n v) :
    Reach N F s (n + 1) v := Or.inl h

/-- Augmenting pseudo-flows along the reachability layers. -/
theorem exists_aug (hG : Good N s t) {F : A → ℝ} :
    ∀ (n : ℕ) (v : A), Reach N F s n v →
      ∃ δ : A → ℝ, (∀ e, δ e ≠ 0 → N.edge e) ∧
        (∀ e, δ e ≠ 0 → δ e = 1 ∧ (N.inf e ∨ F e + 1 ≤ N.cap e) ∨ δ e = -1 ∧ 1 ≤ F e) ∧
        (∀ e, δ e ≠ 0 → ∀ x, N.tail e x ∨ N.head e x → Reach N F s n x) ∧
        (∀ x, N.inflow δ x - N.outflow δ x = (if x = v then 1 else 0) - (if x = s then 1 else 0)) ∧
        (∀ x, N.inflow δ x ≤ 1) ∧ (∀ x, N.outflow δ x ≤ 1) ∧ N.outflow δ v ≤ 0 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv : v = s := hv
    subst hv
    refine ⟨0, fun e h => absurd rfl h, fun e h => absurd rfl h, fun e h => absurd rfl h,
      fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
    · have h1 : N.inflow (0 : A → ℝ) x = 0 := by
        rw [Net.inflow_eq]; simp
      have h2 : N.outflow (0 : A → ℝ) x = 0 := by
        rw [Net.outflow_eq]; simp
      rw [h1, h2]; simp
    · rw [Net.inflow_eq]; simp
    · rw [Net.outflow_eq]; simp
    · rw [Net.outflow_eq]; simp
  | succ n ih =>
    intro v hv
    by_cases hvn : Reach N F s n v
    · obtain ⟨δ, h1, h2, h3, h4, h5, h6, h7⟩ := ih v hvn
      exact ⟨δ, h1, h2, fun e he x hx => (h3 e he x hx).mono, h4, h5, h6, h7⟩
    rcases hv with hv | ⟨u, hu, e, he, hres⟩
    · exact absurd hv hvn
    obtain ⟨δ, h1, h2, h3, h4, h5, h6, h7⟩ := ih u hu
    have huv : u ≠ v := fun h => hvn (h ▸ hu)
    -- no edge of the support of `δ` touches `v`
    have hvfree : ∀ e', δ e' ≠ 0 → ¬ N.tail e' v ∧ ¬ N.head e' v := fun e' he' =>
      ⟨fun h => hvn (h3 e' he' v (Or.inl h)), fun h => hvn (h3 e' he' v (Or.inr h))⟩
    have hδe : δ e = 0 := by
      by_contra hne
      rcases hres with ⟨-, hh, -⟩ | ⟨ht', -, -⟩
      · exact (hvfree e hne).2 hh
      · exact (hvfree e hne).1 ht'
    have hinv : N.inflow δ v = 0 := by
      rw [Net.inflow_eq]
      refine Finset.sum_eq_zero fun e' _ => ?_
      split_ifs with h
      · by_contra hne
        exact (hvfree e' hne).2 h.2
      · rfl
    have houtv : N.outflow δ v = 0 := by
      rw [Net.outflow_eq]
      refine Finset.sum_eq_zero fun e' _ => ?_
      split_ifs with h
      · by_contra hne
        exact (hvfree e' hne).1 h.2
      · rfl
    -- the sign and the endpoints of the new edge
    obtain ⟨c, a, b, htl, hhd, hfeas, hab⟩ : ∃ (c : ℝ) (a b : A),
        (∀ x, N.tail e x ↔ x = a) ∧ (∀ x, N.head e x ↔ x = b) ∧
        (c = 1 ∧ (N.inf e ∨ F e + 1 ≤ N.cap e) ∨ c = -1 ∧ 1 ≤ F e) ∧
        (c = 1 ∧ a = u ∧ b = v ∨ c = -1 ∧ a = v ∧ b = u) := by
      rcases hres with ⟨htu, hhv, hr⟩ | ⟨htv, hhu, hr⟩
      · exact ⟨1, u, v, fun x => ⟨fun h => hG.tail_uniq e x u h htu, fun h => h ▸ htu⟩,
          fun x => ⟨fun h => hG.head_uniq e x v h hhv, fun h => h ▸ hhv⟩, Or.inl ⟨rfl, hr⟩,
          Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨-1, v, u, fun x => ⟨fun h => hG.tail_uniq e x v h htv, fun h => h ▸ htv⟩,
          fun x => ⟨fun h => hG.head_uniq e x u h hhu, fun h => h ▸ hhu⟩, Or.inr ⟨rfl, hr⟩,
          Or.inr ⟨rfl, rfl, rfl⟩⟩
    have hin1 : ∀ x, N.inflow (Net.unit e c) x = if x = b then c else 0 := fun x => by
      rw [Net.inflow_unit N he]; simp only [hhd]
    have hout1 : ∀ x, N.outflow (Net.unit e c) x = if x = a then c else 0 := fun x => by
      rw [Net.outflow_unit N he]; simp only [htl]
    refine ⟨δ + Net.unit e c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e' he'
      by_cases h : e' = e
      · exact h ▸ he
      · exact h1 e' (by simpa [Net.unit, h] using he')
    · intro e' he'
      by_cases h : e' = e
      · subst h
        simpa [Net.unit, hδe] using hfeas
      · have : (δ + Net.unit e c) e' = δ e' := by simp [Net.unit, h]
        rw [this] at he' ⊢
        exact h2 e' he'
    · intro e' he' x hx
      have hstep : Reach N F s (n + 1) v := Or.inr ⟨u, hu, e, he, hres⟩
      by_cases h : e' = e
      · subst h
        have hxuv : x = u ∨ x = v := by
          rcases hx with hx | hx
          · rw [htl] at hx
            rcases hab with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
            · exact Or.inl hx
            · exact Or.inr hx
          · rw [hhd] at hx
            rcases hab with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
            · exact Or.inr hx
            · exact Or.inl hx
        rcases hxuv with rfl | rfl
        · exact hu.mono
        · exact hstep
      · have : (δ + Net.unit e c) e' = δ e' := by simp [Net.unit, h]
        rw [this] at he'
        exact (h3 e' he' x hx).mono
    · intro x
      rw [Net.inflow_add, Net.outflow_add, hin1, hout1]
      have := h4 x
      rcases hab with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;> rw [ha, hb] <;>
        by_cases hxu : x = u <;> by_cases hxv : x = v <;>
        simp only [hxu, hxv, huv, Ne.symm huv, if_true, if_false, ↓reduceIte] at this ⊢ <;>
        first | (exact absurd (hxu.symm.trans hxv) huv) | linarith
    · intro x
      rw [Net.inflow_add, hin1]
      rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · split_ifs with hx
        · subst hx; rw [hinv]; norm_num
        · simpa using h5 x
      · split_ifs with hx
        · linarith [h5 x]
        · simpa using h5 x
    · intro x
      rw [Net.outflow_add, hout1]
      rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · split_ifs with hx
        · subst hx; linarith
        · simpa using h6 x
      · split_ifs with hx
        · linarith [h6 x]
        · simpa using h6 x
    · rw [Net.outflow_add, hout1, houtv]
      rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [if_neg (Ne.symm huv)]; norm_num
      · norm_num

/-- Natural-number-valued flows. -/
def Integral (F : A → ℝ) : Prop := ∀ e, ∃ k : ℕ, F e = k

theorem zero_isFlow (N : Net A) : N.IsFlow 0 := by
  refine ⟨fun e _ => le_rfl, fun e _ _ => by simp, fun v _ _ _ => ?_⟩
  rw [Net.inflow_eq, Net.outflow_eq]
  simp

/-- **Augmentation** along a residual path to the sink. -/
theorem augment (hG : Good N s t) {F : A → ℝ} (hF : N.IsFlow F) (hint : Integral F) {n : ℕ}
    (hn : Reach N F s n t) :
    ∃ F', N.IsFlow F' ∧ Integral F' ∧ N.value F' = N.value F + 1 ∧
      (∀ x, N.inflow F' x ≤ N.inflow F x + 1) ∧ (∀ x, N.outflow F' x ≤ N.outflow F x + 1) := by
  obtain ⟨δ, h1, h2, -, h4, h5, h6, -⟩ := exists_aug hG n t hn
  refine ⟨F + δ, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    by_cases hδ : δ e = 0
    · simp [hδ, hF.1 e he]
    · rcases h2 e hδ with ⟨h, -⟩ | ⟨h, h'⟩ <;> simp [h] <;> linarith [hF.1 e he]
  · intro e he hinf
    by_cases hδ : δ e = 0
    · simp [hδ, hF.2.1 e he hinf]
    · rcases h2 e hδ with ⟨h, h'⟩ | ⟨h, h'⟩
      · simp only [Pi.add_apply, h]
        rcases h' with h' | h'
        · exact absurd h' hinf
        · exact h'
      · simp only [Pi.add_apply, h]
        linarith [hF.2.1 e he hinf]
  · intro v hv hs ht
    rw [Net.inflow_add N, Net.outflow_add N]
    have := h4 v
    have hvs : v ≠ s := fun h => hs ((hG.src_iff v).mpr h)
    have hvt : v ≠ t := fun h => ht ((hG.snk_iff v).mpr h)
    simp only [hvs, hvt, if_false, sub_zero] at this
    linarith [hF.2.2 v hv hs ht]
  · intro e
    obtain ⟨k, hk⟩ := hint e
    by_cases hδ : δ e = 0
    · exact ⟨k, by simp [hk, hδ]⟩
    · rcases h2 e hδ with ⟨h, -⟩ | ⟨h, h'⟩
      · exact ⟨k + 1, by simp [hk, h]⟩
      · rw [hk] at h'
        have hk1 : 1 ≤ k := by exact_mod_cast h'
        exact ⟨k - 1, by simp [hk, h, Nat.cast_sub hk1]; ring⟩
  · rw [hG.value_eq, hG.value_eq, Net.inflow_add N, Net.outflow_add N]
    have := h4 s
    simp only [hG.st, if_false, if_true] at this
    linarith
  · intro x
    rw [Net.inflow_add N]
    linarith [h5 x]
  · intro x
    rw [Net.outflow_add N]
    linarith [h6 x]

/-- The residually reachable set. -/
def RSet (N : Net A) (F : A → ℝ) (s : A) (x : A) : Prop := ∃ n, Reach N F s n x

/-- **The residually reachable set is a minimum cut** when the sink is not reachable. -/
theorem resid_cut (hG : Good N s t) {F : A → ℝ} (hF : N.IsFlow F) (hint : Integral F)
    (ht : ¬ RSet N F s t) :
    RSet N F s s ∧
      (∀ e, N.edge e → Good.TailIn N (RSet N F s) e → ¬ Good.HeadIn N (RSet N F s) e →
        ¬ N.inf e ∧ F e = N.cap e) ∧
      (∀ e, N.edge e → ¬ Good.TailIn N (RSet N F s) e → Good.HeadIn N (RSet N F s) e →
        F e = 0) := by
  refine ⟨⟨0, rfl⟩, fun e he hT hH => ?_, fun e he hT hH => ?_⟩
  · obtain ⟨u, ⟨n, hu⟩, htu⟩ := hT
    obtain ⟨w, hw⟩ := hG.head_ex e he
    have hnw : ¬ (N.inf e ∨ F e + 1 ≤ N.cap e) := fun h =>
      hH ⟨w, ⟨n + 1, Or.inr ⟨u, hu, e, he, Or.inl ⟨htu, hw, h⟩⟩⟩, hw⟩
    push Not at hnw
    obtain ⟨k, hk⟩ := hint e
    have hle := hF.2.1 e he hnw.1
    rw [hk] at hnw hle ⊢
    have h1 : N.cap e < k + 1 := by exact_mod_cast hnw.2
    have h2 : k ≤ N.cap e := by exact_mod_cast hle
    exact ⟨hnw.1, by exact_mod_cast (show k = N.cap e by omega)⟩
  · obtain ⟨w, ⟨n, hw⟩, hhw⟩ := hH
    obtain ⟨u, hu⟩ := hG.tail_ex e he
    have hnu : ¬ 1 ≤ F e := fun h =>
      hT ⟨u, ⟨n + 1, Or.inr ⟨w, hw, e, he, Or.inr ⟨hu, hhw, h⟩⟩⟩, hu⟩
    obtain ⟨k, hk⟩ := hint e
    rw [hk] at hnu ⊢
    have : k < 1 := by exact_mod_cast not_le.mp hnu
    simp [show k = 0 by omega]

/-- **Ford–Fulkerson** on integral flows, keeping every inflow and outflow below the value. -/
theorem ford_fulkerson (hG : Good N s t) (B : ℕ) (hB : ∀ G, N.IsFlow G → N.value G ≤ B) :
    ∃ G, N.IsFlow G ∧ Integral G ∧ (∀ x, N.inflow G x ≤ N.value G) ∧
      (∀ x, N.outflow G x ≤ N.value G) ∧ ¬ RSet N G s t := by
  have key : ∀ m : ℕ, ∀ G, N.IsFlow G → Integral G → (∀ x, N.inflow G x ≤ N.value G) →
      (∀ x, N.outflow G x ≤ N.value G) → (B : ℝ) ≤ N.value G + m →
      ∃ G, N.IsFlow G ∧ Integral G ∧ (∀ x, N.inflow G x ≤ N.value G) ∧
        (∀ x, N.outflow G x ≤ N.value G) ∧ ¬ RSet N G s t := by
    intro m
    induction m with
    | zero =>
      intro G hGf hGi hin hout hBm
      by_cases hr : RSet N G s t
      · obtain ⟨n, hn⟩ := hr
        obtain ⟨G', hG'f, -, hv, -, -⟩ := augment hG hGf hGi hn
        have := hB G' hG'f
        push_cast at hBm
        linarith
      · exact ⟨G, hGf, hGi, hin, hout, hr⟩
    | succ m ih =>
      intro G hGf hGi hin hout hBm
      by_cases hr : RSet N G s t
      · obtain ⟨n, hn⟩ := hr
        obtain ⟨G', hG'f, hG'i, hv, hin', hout'⟩ := augment hG hGf hGi hn
        refine ih G' hG'f hG'i (fun x => ?_) (fun x => ?_) ?_
        · linarith [hin' x, hin x]
        · linarith [hout' x, hout x]
        · push_cast at hBm
          linarith
      · exact ⟨G, hGf, hGi, hin, hout, hr⟩
  have hv0 : N.value (0 : A → ℝ) = 0 := by
    rw [hG.value_eq, Net.inflow_eq, Net.outflow_eq]; simp
  refine key B 0 (zero_isFlow N) (fun e => ⟨0, by simp⟩) (fun x => ?_) (fun x => ?_) (by simp [hv0])
  · rw [hv0, Net.inflow_eq]; simp
  · rw [hv0, Net.outflow_eq]; simp

/-- The network whose edges carrying no flow under `F` are closed. -/
noncomputable def restrict (N : Net A) (F : A → ℝ) : Net A :=
  { N with inf := fun e => N.inf e ∧ F e ≠ 0, cap := fun e => if F e = 0 then 0 else N.cap e }

theorem Good.restrict (hG : Good N s t) (F : A → ℝ) : Good (restrict N F) s t :=
  ⟨hG.tail_ex, hG.head_ex, hG.tail_uniq, hG.head_uniq, hG.tail_edge, hG.head_edge, hG.src_iff,
    hG.snk_iff, hG.s_node, hG.t_node, hG.st⟩

theorem isFlow_of_restrict {F G : A → ℝ} (h : (restrict N F).IsFlow G) : N.IsFlow G := by
  refine ⟨h.1, fun e he hinf => ?_, h.2.2⟩
  have := h.2.1 e he (fun h' => hinf h'.1)
  change G e ≤ ((if F e = 0 then 0 else N.cap e : ℕ) : ℝ) at this
  split_ifs at this with hF0
  · exact this.trans (by simp)
  · exact this

theorem restrict_isFlow {F : A → ℝ} (h : N.IsFlow F) : (restrict N F).IsFlow F := by
  refine ⟨h.1, fun e he hinf => ?_, h.2.2⟩
  change F e ≤ ((if F e = 0 then 0 else N.cap e : ℕ) : ℝ)
  split_ifs with hF0
  · simp [hF0]
  · exact h.2.1 e he (fun h' => hinf ⟨h', hF0⟩)

theorem restrict_support {F G : A → ℝ} (h : (restrict N F).IsFlow G) {e : A} (he : N.edge e)
    (hG0 : G e ≠ 0) : F e ≠ 0 := by
  intro hF0
  have h1 := h.2.1 e he (fun h' => h'.2 hF0)
  change G e ≤ ((if F e = 0 then 0 else N.cap e : ℕ) : ℝ) at h1
  rw [if_pos hF0] at h1
  exact hG0 (le_antisymm (by simpa using h1) (h.1 e he))

/-- **Every maximum flow can be made integral** without new active vertices, with every
inflow and outflow bounded by the value, and with a cut certifying maximality. -/
theorem exists_integral_maxFlow (hG : Good N s t) {F : A → ℝ} (hF : N.IsMaxFlow F) :
    ∃ G C, N.IsMaxFlow G ∧ Integral G ∧ (∀ x, N.IsActive G x → N.IsActive F x) ∧
      (∀ x, N.inflow G x ≤ N.value G) ∧ (∀ x, N.outflow G x ≤ N.value G) ∧
      N.value G ≤ (∑ e, if N.edge e ∧ ¬ N.inf e then (N.cap e : ℝ) else 0) ∧
      C s ∧ ¬ C t ∧
      (∀ e, N.edge e → Good.TailIn N C e → ¬ Good.HeadIn N C e → ¬ N.inf e ∧ G e = N.cap e) ∧
      (∀ e, N.edge e → ¬ Good.TailIn N C e → Good.HeadIn N C e → G e = 0) := by
  set N' := restrict N F
  have hG' : Good N' s t := hG.restrict F
  have hB : ∀ G, N'.IsFlow G → N'.value G ≤ (⌈N.value F⌉₊ : ℕ) := fun G hGf =>
    (hF.2 G (isFlow_of_restrict hGf)).trans (Nat.le_ceil _)
  obtain ⟨G, hGf', hGi, hin, hout, hnr⟩ := ford_fulkerson hG' _ hB
  obtain ⟨hRs, hsat, hzero⟩ := resid_cut hG' hGf' hGi hnr
  have hval' : N'.value G = ∑ e, if N'.edge e ∧ Good.TailIn N' (RSet N' G s) e ∧
      ¬ Good.HeadIn N' (RSet N' G s) e then (N'.cap e : ℝ) else 0 :=
    hG'.value_eq_cut _ hRs hnr hGf'.2.2 (fun e he h1 h2 => (hsat e he h1 h2).2) hzero
  have hFle := hG'.value_le_cut _ hRs hnr (restrict_isFlow hF.1)
    (fun e he h1 h2 => (hsat e he h1 h2).1)
  have hGf : N.IsFlow G := isFlow_of_restrict hGf'
  have hFG : N.value F ≤ N.value G := by
    have : N'.value G = N.value G := rfl
    have h2 : N'.value F = N.value F := rfl
    linarith
  have hGmax : N.IsMaxFlow G := ⟨hGf, fun H hH => (hF.2 H hH).trans hFG⟩
  have hnr2 : ¬ RSet N G s t := by
    rintro ⟨n, hn⟩
    obtain ⟨G', hG'f, -, hv, -, -⟩ := augment hG hGf hGi hn
    have := hF.2 G' hG'f
    linarith
  obtain ⟨hRs2, hsat2, hzero2⟩ := resid_cut hG hGf hGi hnr2
  refine ⟨G, RSet N G s, hGmax, hGi, fun x hx => ?_, hin, hout, ?_, hRs2, hnr2, hsat2, hzero2⟩
  · have hFnn : ∀ e, N.edge e → 0 ≤ F e := hF.1.1
    obtain ⟨e1, he1, hh1, hG1⟩ := Net.exists_of_inflow_pos N hx.1
    obtain ⟨e2, he2, ht2, hG2⟩ := Net.exists_of_outflow_pos N hx.2
    have hF1 := restrict_support hGf' he1 hG1
    have hF2 := restrict_support hGf' he2 hG2
    exact ⟨lt_of_lt_of_le (lt_of_le_of_ne (hFnn e1 he1) (Ne.symm hF1)) (Net.le_inflow N hFnn he1 hh1),
      lt_of_lt_of_le (lt_of_le_of_ne (hFnn e2 he2) (Ne.symm hF2)) (Net.le_outflow N hFnn he2 ht2)⟩
  · rw [hG.value_eq_cut _ hRs2 hnr2 hGf.2.2 (fun e he h1 h2 => (hsat2 e he h1 h2).2) hzero2]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h : N.edge e ∧ Good.TailIn N (RSet N G s) e ∧ ¬ Good.HeadIn N (RSet N G s) e
    · rw [if_pos h, if_pos ⟨h.1, (hsat2 e h.1 h.2.1 h.2.2).1⟩]
    · rw [if_neg h]
      split_ifs <;> simp

end MFProof
