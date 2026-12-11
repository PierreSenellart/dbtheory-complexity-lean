import Proof.Skip

/-! # The vertical gadget `G₀` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B] (yo : B)

/-- In-block tags of the first block. -/
def TV1 : Bool → StTag
  | false => .V .v1
  | true => .V .v1'

/-- Reading a cell of the first block. -/
def RV1 (B : Type) [LinearOrder B] [Finite B] [Nonempty B] :
    Bool × B → B → Bool × Bool → Bool × B → Prop
  | (false, sl), z, (_, m), x' => sl = m0 B ∧
      ((m = false ∧ x' = (false, m0 B)) ∨ (m = true ∧ x' = (true, z)))
  | (true, t), _, (_, m), x' => m = false ∧ x' = (true, t)

/-- In-block tags of the second block. -/
def TV2 : Bool → StTag
  | false => .V .v2
  | true => .V .v2'

/-- Reading a cell of the second block. -/
def RV2 (B : Type) [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B] :
    Bool × B → B → Bool × Bool → Bool × B → Prop
  | (false, t), z, (_, m), x' =>
      (m = false ∧ x' = (false, t)) ∨ (m = true ∧ ¬ WTVert t z ∧ x' = (true, m0 B))
  | (true, sl), _, (_, m), x' => m = false ∧ sl = m0 B ∧ x' = (true, m0 B)

theorem vstep_v0 (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .L0 yo).step (.V .v0, s1, s2) ℓ ↔ s1 = m0 B ∧ s2 = m0 B ∧
      ((ℓ = LBang ∧ t = st0 B (.V .bang)) ∨ (isStart ℓ = true ∧ t = st0 B (.V .bs1))) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_V]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [vStep, amin_iff, st0] at hev ⊢ <;> tauto
  · rintro ⟨rfl, rfl, ⟨rfl, ht⟩ | ⟨hst, ht⟩⟩ <;> simp only [st0, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · exact ⟨.bang, rfl, by simp [vStep, amin_iff, m0_le]⟩
    · exact ⟨.bs1, rfl, by simp [vStep, amin_iff, m0_le, hst]⟩

theorem vstep_bang (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∉ (semNFA .L0 yo).step (.V .bang, s1, s2) ℓ := by
  rw [step_V]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [vStep] at hev

theorem vstep_cell1 (k : Bool) (sl cur : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .L0 yo).step (TV1 k, sl, cur) (cellL b m) ↔
      ∃ x z, t = (TV1 x.1, x.2, z) ∧ Cond.WSucc z cur ∧ RV1 B (k, sl) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  cases k <;> simp only [TV1] <;> rw [step_V]
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [vStep, vertV1, amin_iff] at hev
      case v1 => exact ⟨(false, t1), t2, rfl, by tauto, by simp [RV1]; tauto⟩
      case v1' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RV1]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      cases k' <;> simp only [TV1, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht <;> simp [RV1] at hR
      · exact ⟨.v1, rfl, by simp [vStep, vertV1, amin_iff, hsucc]; tauto⟩
      · exact ⟨.v1', rfl, by simp [vStep, vertV1, amin_iff, hsucc]; tauto⟩
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [vStep, amin_iff] at hev
      case v1' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RV1]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      simp only [RV1, Prod.mk.injEq] at hR
      obtain ⟨hm, rfl, rfl⟩ := hR
      simp only [TV1, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨.v1', rfl, by simp [vStep, amin_iff, hsucc, hm]⟩

theorem vstep_bs1 (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .L0 yo).step (st0 B (.V .bs1)) (cellL b m) ↔
      ∃ x z, t = (TV1 x.1, x.2, z) ∧ (∀ w, WTLe w z) ∧ RV1 B (false, m0 B) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [st0, step_V]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [vStep, vertV1, amin_iff] at hev
    case v1 => exact ⟨(false, t1), t2, rfl, by tauto, by simp [RV1]; tauto⟩
    case v1' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RV1]; tauto⟩
  · rintro ⟨⟨k', sl'⟩, z, ht, hlast, hR⟩
    cases k' <;> simp only [TV1, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht <;> simp [RV1] at hR
    · exact ⟨.v1, rfl, by simp [vStep, vertV1, amin_iff, hlast, m0_le]; tauto⟩
    · exact ⟨.v1', rfl, by simp [vStep, vertV1, amin_iff, hlast, m0_le]; tauto⟩

theorem vstep_bs1_noncell (ℓ : Fin 8) (t : StTag × B × B) (hc : isCell ℓ = false) :
    t ∉ (semNFA .L0 yo).step (st0 B (.V .bs1)) ℓ := by
  rw [st0, step_V]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [vStep, vertV1, hc] at hev

theorem vstep_noncell1 (k : Bool) (sl cur : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) (h : t ∈ (semNFA .L0 yo).step (TV1 k, sl, cur) ℓ) : ∀ z, WTLe cur z := by
  cases k <;> simp only [TV1] at h <;> rw [step_V] at h <;> obtain ⟨s', -, hev⟩ := h
  · cases s' <;> simp [vStep, vertV1, hc] at hev
  · cases s' <;> simp [vStep, hc] at hev <;> tauto

theorem vstep_cell2 (k : Bool) (sl cur : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .L0 yo).step (TV2 k, sl, cur) (cellL b m) ↔
      ∃ x z, t = (TV2 x.1, x.2, z) ∧ Cond.WSucc z cur ∧ RV2 B (k, sl) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  cases k <;> simp only [TV2] <;> rw [step_V]
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [vStep, vertV2, amin_iff] at hev
      case v2 => exact ⟨(false, t1), t2, rfl, by tauto, by simp [RV2]; tauto⟩
      case v2' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RV2]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      cases k' <;> simp only [TV2, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht <;> simp [RV2] at hR
      · exact ⟨.v2, rfl, by simp [vStep, vertV2, amin_iff, hsucc]; tauto⟩
      · exact ⟨.v2', rfl, by simp [vStep, vertV2, amin_iff, hsucc]; tauto⟩
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [vStep, amin_iff] at hev
      case v2' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RV2]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      simp only [RV2, Prod.mk.injEq] at hR
      obtain ⟨hm, rfl, rfl, rfl⟩ := hR
      simp only [TV2, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨.v2', rfl, by simp [vStep, amin_iff, hsucc, hm]⟩

theorem vstep_bs2 (b m : Bool) (sl : B) (t : StTag × B × B) :
    t ∈ (semNFA .L0 yo).step (.V .bs2, sl, m0 B) (cellL b m) ↔
      ∃ x z, t = (TV2 x.1, x.2, z) ∧ (∀ w, WTLe w z) ∧ RV2 B (false, sl) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_V]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [vStep, vertV2, amin_iff] at hev
    case v2 => exact ⟨(false, t1), t2, rfl, by tauto, by simp [RV2]; tauto⟩
    case v2' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RV2]; tauto⟩
  · rintro ⟨⟨k', sl'⟩, z, ht, hlast, hR⟩
    cases k' <;> simp only [TV2, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht <;> simp [RV2] at hR
    · exact ⟨.v2, rfl, by simp [vStep, vertV2, amin_iff, hlast, m0_le]; tauto⟩
    · exact ⟨.v2', rfl, by simp [vStep, vertV2, amin_iff, hlast, m0_le]; tauto⟩

theorem vstep_bs2_noncell (sl : B) (ℓ : Fin 8) (t : StTag × B × B) (hc : isCell ℓ = false) :
    t ∉ (semNFA .L0 yo).step (.V .bs2, sl, m0 B) ℓ := by
  rw [step_V]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [vStep, vertV2, hc] at hev

theorem vstep_noncell2 (k : Bool) (sl cur : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) (h : t ∈ (semNFA .L0 yo).step (TV2 k, sl, cur) ℓ) :
    ∀ z, WTLe cur z := by
  cases k <;> simp only [TV2] at h <;> rw [step_V] at h <;> obtain ⟨s', -, hev⟩ := h
  · cases s' <;> simp [vStep, vertV2, hc] at hev
  · cases s' <;> simp [vStep, hc] at hev

theorem vacc (s : VT) (s1 s2 : B) :
    (.V s, s1, s2) ∈ (semNFA .L0 yo).accept ↔
      (s = .v2' ∧ s1 = m0 B ∧ ∀ z, WTLe s2 z) ∨ (s = .bang ∧ s1 = m0 B ∧ s2 = m0 B) := by
  rw [accept_iff]
  cases s <;> simp [finalCond, endS, pads3, amin_iff]

theorem vstep_sk0 (sl : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .L0 yo).step (.V .sk0, sl, m0 B) ℓ ↔
      ((isCell ℓ = true ∨ ℓ = LD) ∧ t = (.V .sk0, sl, m0 B)) ∨
        (ℓ = LH ∧ (t = (.V .sk1, sl, m0 B) ∨ t = (.V .bs2, sl, m0 B))) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_V]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [vStep, amin_iff] at hev ⊢ <;> tauto
  · rintro (⟨hℓ, ht⟩ | ⟨rfl, ht | ht⟩) <;> simp only [Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · refine ⟨.sk0, rfl, ?_⟩
      simp [vStep, amin_iff, m0_le]
      rcases hℓ with h | h <;> simp [h]
    · exact ⟨.sk1, rfl, by simp [vStep, amin_iff, m0_le]⟩
    · exact ⟨.bs2, rfl, by simp [vStep, amin_iff, m0_le]⟩

theorem vstep_sk1 (sl : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .L0 yo).step (.V .sk1, sl, m0 B) ℓ ↔
      ((isCell ℓ = true ∨ ℓ = LD) ∧ t = (.V .sk1, sl, m0 B)) ∨
        (ℓ = LD ∧ t = (.V .bs2, sl, m0 B)) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_V]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [vStep, amin_iff] at hev ⊢ <;> tauto
  · rintro (⟨hℓ, ht⟩ | ⟨rfl, ht⟩) <;> simp only [Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · refine ⟨.sk1, rfl, ?_⟩
      simp [vStep, amin_iff, m0_le]
      rcases hℓ with h | h <;> simp [h]
    · exact ⟨.bs2, rfl, by simp [vStep, amin_iff, m0_le]⟩

section End

variable (hlin : IsLinOrd (WTLe (A := B)))
include hlin

theorem vstep_end1 (sl last : B) (hlast : ∀ z, WTLe last z) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .L0 yo).step (.V .v1', sl, last) ℓ ↔
      (ℓ = LD ∧ t = (.V .sk0, sl, m0 B)) ∨
        (ℓ = LH ∧ (t = (.V .sk1, sl, m0 B) ∨ t = (.V .bs2, sl, m0 B))) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_V]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [vStep, amin_iff] at hev ⊢
    case v1' => exact absurd (by tauto) (no_wsucc_last hlin hlast)
    all_goals tauto
  · rintro (⟨rfl, ht⟩ | ⟨rfl, ht | ht⟩) <;> simp only [Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · exact ⟨.sk0, rfl, by simp [vStep, amin_iff, m0_le, hlast]⟩
    · exact ⟨.sk1, rfl, by simp [vStep, amin_iff, m0_le, hlast]⟩
    · exact ⟨.bs2, rfl, by simp [vStep, amin_iff, m0_le, hlast]⟩

theorem vstep_end2 (k : Bool) (sl last : B) (hlast : ∀ z, WTLe last z) (ℓ : Fin 8)
    (t : StTag × B × B) : t ∉ (semNFA .L0 yo).step (TV2 k, sl, last) ℓ := by
  cases k <;> simp only [TV2] <;> rw [step_V] <;> rintro ⟨s', -, hev⟩
  · cases s' <;> simp [vStep, vertV2] at hev
    all_goals exact no_wsucc_last hlin hlast (by tauto)
  · cases s' <;> simp [vStep] at hev
    exact no_wsucc_last hlin hlast (by tauto)

end End

/-! ### Chains and the language of `G₀` -/

omit yo in
theorem chainV1_true (c : B → Bool × Bool) (t : B) : ∀ (l : List B) x',
    ChainR (RV1 B) c (true, t) l x' ↔ (∀ z ∈ l, (c z).2 = false) ∧ x' = (true, t)
  | [], x' => ⟨fun h => ⟨fun z hz => absurd hz List.not_mem_nil, h.symm⟩, fun h => h.2.symm⟩
  | z :: l, x' => by
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, ⟨hm, rfl⟩, h⟩
      obtain ⟨h1, rfl⟩ := (chainV1_true c t l x').mp h
      refine ⟨fun z' hz' => ?_, rfl⟩
      rcases List.mem_cons.mp hz' with rfl | hz'
      exacts [hm, h1 z' hz']
    · rintro ⟨h1, rfl⟩
      exact ⟨_, ⟨h1 z List.mem_cons_self, rfl⟩,
        (chainV1_true c t l _).mpr ⟨fun z' h => h1 z' (List.mem_cons_of_mem _ h), rfl⟩⟩

omit yo in
theorem chainV1 (c : B → Bool × Bool) : ∀ (l : List B), l.Nodup → ∀ t,
    ChainR (RV1 B) c (false, m0 B) l (true, t) ↔
      t ∈ l ∧ (c t).2 = true ∧ ∀ z ∈ l, (c z).2 = true → z = t
  | [], _, t => by simp
  | z :: l, hnd, t => by
    have hz : z ∉ l := (List.nodup_cons.mp hnd).1
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, ⟨-, ⟨hm, rfl⟩ | ⟨hm, rfl⟩⟩, h⟩
      · obtain ⟨h1, h2, h3⟩ := (chainV1 c l (List.nodup_cons.mp hnd).2 t).mp h
        refine ⟨List.mem_cons_of_mem _ h1, h2, fun z' hz' hm' => ?_⟩
        rcases List.mem_cons.mp hz' with rfl | hz'
        · simp [hm] at hm'
        · exact h3 z' hz' hm'
      · obtain ⟨h1, h2⟩ := (chainV1_true c z l _).mp h
        simp only [Prod.mk.injEq, true_and] at h2
        subst h2
        refine ⟨List.mem_cons_self, hm, fun z' hz' hm' => ?_⟩
        rcases List.mem_cons.mp hz' with rfl | hz'
        · rfl
        · simp [h1 z' hz'] at hm'
    · rintro ⟨h1, h2, h3⟩
      cases hm : (c z).2
      · have ht : t ∈ l := by
          rcases List.mem_cons.mp h1 with rfl | h1
          · simp [hm] at h2
          · exact h1
        exact ⟨(false, m0 B), ⟨rfl, Or.inl ⟨hm, rfl⟩⟩, (chainV1 c l (List.nodup_cons.mp hnd).2
          t).mpr ⟨ht, h2, fun z' hz' => h3 z' (List.mem_cons_of_mem _ hz')⟩⟩
      · have htz : z = t := h3 z List.mem_cons_self hm
        subst htz
        refine ⟨(true, z), ⟨rfl, Or.inr ⟨hm, rfl⟩⟩, (chainV1_true c z l _).mpr ⟨fun z' hz' => ?_, rfl⟩⟩
        cases hm' : (c z').2
        · rfl
        · exact absurd (h3 z' (List.mem_cons_of_mem _ hz') hm' ▸ hz') hz

omit yo in
theorem chainV2_true (c : B → Bool × Bool) : ∀ (l : List B) x',
    ChainR (RV2 B) c (true, m0 B) l x' ↔ (∀ z ∈ l, (c z).2 = false) ∧ x' = (true, m0 B)
  | [], x' => ⟨fun h => ⟨fun z hz => absurd hz List.not_mem_nil, h.symm⟩, fun h => h.2.symm⟩
  | z :: l, x' => by
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, ⟨hm, -, rfl⟩, h⟩
      obtain ⟨h1, rfl⟩ := (chainV2_true c l x').mp h
      refine ⟨fun z' hz' => ?_, rfl⟩
      rcases List.mem_cons.mp hz' with rfl | hz'
      exacts [hm, h1 z' hz']
    · rintro ⟨h1, rfl⟩
      exact ⟨_, ⟨h1 z List.mem_cons_self, rfl, rfl⟩,
        (chainV2_true c l _).mpr ⟨fun z' h => h1 z' (List.mem_cons_of_mem _ h), rfl⟩⟩

omit yo in
theorem chainV2 (c : B → Bool × Bool) (t : B) : ∀ (l : List B), l.Nodup → ∀ s,
    ChainR (RV2 B) c (false, t) l (true, s) ↔
      s = m0 B ∧ ∃ t2 ∈ l, (c t2).2 = true ∧ (∀ z ∈ l, (c z).2 = true → z = t2) ∧ ¬ WTVert t t2
  | [], _, s => by simp
  | z :: l, hnd, s => by
    have hz : z ∉ l := (List.nodup_cons.mp hnd).1
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, ⟨hm, rfl⟩ | ⟨hm, hv, rfl⟩, h⟩
      · obtain ⟨hs, t2, h1, h2, h3, h4⟩ := (chainV2 c t l (List.nodup_cons.mp hnd).2 s).mp h
        refine ⟨hs, t2, List.mem_cons_of_mem _ h1, h2, fun z' hz' hm' => ?_, h4⟩
        rcases List.mem_cons.mp hz' with rfl | hz'
        · simp [hm] at hm'
        · exact h3 z' hz' hm'
      · obtain ⟨h1, h2⟩ := (chainV2_true c l _).mp h
        simp only [Prod.mk.injEq, true_and] at h2
        refine ⟨h2, z, List.mem_cons_self, hm, fun z' hz' hm' => ?_, hv⟩
        rcases List.mem_cons.mp hz' with rfl | hz'
        · rfl
        · simp [h1 z' hz'] at hm'
    · rintro ⟨rfl, t2, h1, h2, h3, h4⟩
      cases hm : (c z).2
      · have ht : t2 ∈ l := by
          rcases List.mem_cons.mp h1 with rfl | h1
          · simp [hm] at h2
          · exact h1
        exact ⟨(false, t), Or.inl ⟨hm, rfl⟩, (chainV2 c t l (List.nodup_cons.mp hnd).2
          _).mpr ⟨rfl, t2, ht, h2, fun z' hz' => h3 z' (List.mem_cons_of_mem _ hz'), h4⟩⟩
      · have htz : z = t2 := h3 z List.mem_cons_self hm
        subst htz
        refine ⟨(true, m0 B), Or.inr ⟨hm, h4, rfl⟩, (chainV2_true c l _).mpr ⟨fun z' hz' => ?_, rfl⟩⟩
        cases hm' : (c z').2
        · rfl
        · exact absurd (h3 z' (List.mem_cons_of_mem _ hz') hm' ▸ hz') hz

theorem reach_V {s : VT} {s1 s2 : B} {w : List (Fin 8)} {t : StTag × B × B}
    (h : Reach (semNFA .L0 yo) (.V s, s1, s2) w t) : ∃ s', t.1 = .V s' := by
  induction w generalizing s s1 s2 with
  | nil => rw [reach_nil] at h; subst h; exact ⟨s, rfl⟩
  | cons ℓ w ih =>
    rw [reach_cons] at h
    obtain ⟨⟨σ', u1, u2⟩, hs', h⟩ := h
    rw [step_V] at hs'
    obtain ⟨s'', hσ, -⟩ := hs'
    simp only at hσ
    subst hσ
    exact ih h

/-- The cells have a single tile mark, at `t`. -/
def OneMark (c : B → Bool × Bool) (t : B) : Prop := (c t).2 = true ∧ ∀ z, (c z).2 = true → z = t

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
  {y0 : B} {rest : List B} (hes : es = y0 :: rest)
include hs hlin hes

theorem lang_V (w : List (Fin 8)) :
    w ∈ (semNFA .L0 yo).acceptsFrom {st0 B (.V .v0)} ↔ w = [LBang] ∨
      ∃ S c1 v c2 t1 t2, isStart S = true ∧ w = S :: (cellWord es c1 ++ v ++ cellWord es c2) ∧
        ShapeV v ∧ OneMark c1 t1 ∧ OneMark c2 t2 ∧ ¬ WTVert t1 t2 := by
  have hlast : ∀ z, WTLe ((y0 :: rest).getLast (List.cons_ne_nil _ _)) z :=
    ((hs.last_iff hlin (p := (y0 :: rest).dropLast) (by rw [hes, List.dropLast_append_getLast]))
      _).mpr rfl
  set last := (y0 :: rest).getLast (List.cons_ne_nil _ _) with hlastdef
  rw [mem_acceptsFrom_single]
  constructor
  · rintro ⟨⟨σ, t1, t2⟩, ht, h⟩
    obtain ⟨s, rfl⟩ := reach_V yo h
    rw [vacc] at ht
    cases w with
    | nil =>
      rw [reach_nil] at h
      simp only [st0, Prod.mk.injEq] at h
      obtain ⟨h1, -, -⟩ := h
      simp at h1
      rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases h1
    | cons ℓ w1 =>
      rw [reach_cons] at h
      obtain ⟨s', hs', h⟩ := h
      rw [st0, vstep_v0] at hs'
      obtain ⟨-, -, ⟨rfl, rfl⟩ | ⟨hS, rfl⟩⟩ := hs'
      · cases w1 with
        | nil => exact Or.inl rfl
        | cons ℓ' w2 =>
          rw [reach_cons] at h
          obtain ⟨s'', hs'', -⟩ := h
          exact absurd hs'' (vstep_bang yo _ _ _ _)
      · right
        have htT : ∀ k, StTag.V s ≠ TV1 k := by
          intro k hk
          rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases k <;> simp [TV1] at hk
        obtain ⟨c1, w2, x0, ⟨k, tt⟩, rfl, h0, hc, h2⟩ :=
          parse_block hs hlin (semNFA .L0 yo) TV1 (RV1 B) (vstep_cell1 yo) (vstep_noncell1 yo)
            (st0 B (.V .bs1)) (RV1 B (false, m0 B)) (vstep_bs1 yo) (vstep_bs1_noncell yo) hes h
            (by
              rintro rfl; rw [reach_nil] at h; simp [st0] at h
              obtain ⟨rfl, -⟩ := h
              rcases ht with ⟨h', -⟩ | ⟨h', -⟩ <;> cases h')
            (Or.inl htT)
        cases k with
        | false =>
          exfalso
          cases w2 with
          | nil =>
            rw [reach_nil] at h2
            exact htT false (by simp only [Prod.mk.injEq] at h2; exact h2.1.symm)
          | cons ℓ2 w3 =>
            rw [reach_cons] at h2
            obtain ⟨s3, hs3, -⟩ := h2
            simp only [TV1] at hs3
            rw [step_V] at hs3
            obtain ⟨s4, -, hev⟩ := hs3
            cases s4 <;> simp [vStep, vertV1] at hev
            all_goals exact no_wsucc_last hlin hlast (by tauto)
        | true =>
        have hch : ChainR (RV1 B) c1 (false, m0 B) es (true, tt) := by
          rw [hes, chainR_cons]; exact ⟨x0, h0, hc⟩
        rw [chainV1 c1 es hs.nodup] at hch
        obtain ⟨-, hm1, hu1⟩ := hch
        simp only [TV1] at h2
        obtain ⟨v, w3, rfl, hv, h3⟩ := skip_sound (semNFA .L0 yo) (.V .v1', tt, last)
          (.V .sk0, tt, m0 B) (.V .sk1, tt, m0 B) (.V .bs2, tt, m0 B)
          (vstep_end1 yo hlin _ last hlast) (vstep_sk0 yo _) (vstep_sk1 yo _) h2
          (by rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
        have htT2 : (StTag.V s, t1, t2) ≠ (.V .bs2, tt, m0 B) := by
          intro hk
          rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hk
        obtain ⟨c2, w4, x0', x', rfl, h0', hc', h4⟩ :=
          parse_block hs hlin (semNFA .L0 yo) TV2 (RV2 B) (vstep_cell2 yo) (vstep_noncell2 yo) _
            (RV2 B (false, tt)) (vstep_bs2 yo · · tt) (vstep_bs2_noncell yo tt) hes h3
            (by rintro rfl; rw [reach_nil] at h3; exact htT2 h3.symm)
            (by
              rcases ht with ⟨rfl, -, h⟩ | ⟨rfl, -⟩
              · exact Or.inr h
              · exact Or.inl (by intro k; cases k <;> simp [TV2]))
        cases w4 with
        | cons ℓ4 w5 =>
          rw [reach_cons] at h4
          obtain ⟨s5, hs5, -⟩ := h4
          exact absurd hs5 (vstep_end2 yo hlin _ _ last hlast ℓ4 s5)
        | nil =>
          rw [reach_nil] at h4
          obtain ⟨k', s'⟩ := x'
          cases k' with
          | false =>
            simp only [TV2, Prod.mk.injEq] at h4
            rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at h4
          | true =>
          have hch2 : ChainR (RV2 B) c2 (false, tt) es (true, s') := by
            rw [hes, chainR_cons]; exact ⟨x0', h0', hc'⟩
          rw [chainV2 c2 tt es hs.nodup] at hch2
          obtain ⟨-, u, -, hm2, hu2, hvert⟩ := hch2
          exact ⟨ℓ, c1, v, c2, tt, u, hS, by simp, hv, ⟨hm1, fun z hz => hu1 z (hs.mem z) hz⟩,
            ⟨hm2, fun z hz => hu2 z (hs.mem z) hz⟩, hvert⟩
  · rintro (rfl | ⟨S, c1, v, c2, u1, u2, hS, rfl, hv, ⟨hm1, hu1⟩, ⟨hm2, hu2⟩, hvert⟩)
    · refine ⟨st0 B (.V .bang), (vacc yo _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩), ?_⟩
      exact reach_single.mpr ((vstep_v0 yo _ _ _ _).mpr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · refine ⟨(.V .v2', m0 B, last), (vacc yo _ _ _).mpr (Or.inl ⟨rfl, rfl, hlast⟩), ?_⟩
      rw [reach_cons]
      refine ⟨_, (vstep_v0 yo _ _ _ _).mpr ⟨rfl, rfl, Or.inr ⟨hS, rfl⟩⟩, ?_⟩
      have hch : ChainR (RV1 B) c1 (false, m0 B) es (true, u1) :=
        (chainV1 c1 es hs.nodup _).mpr ⟨hs.mem u1, hm1, fun z _ hz => hu1 z hz⟩
      rw [hes, chainR_cons] at hch
      obtain ⟨x0, h0, hc⟩ := hch
      rw [List.append_assoc, reach_append]
      refine ⟨(TV1 true, u1, last),
        (scan_block hs hlin _ TV1 (RV1 B) (vstep_cell1 yo) _ _ (vstep_bs1 yo) hes c1 _).mpr
          ⟨x0, _, h0, hc, rfl⟩, ?_⟩
      rw [reach_append]
      refine ⟨_, skip_complete (semNFA .L0 yo) (.V .v1', u1, last)
        (.V .sk0, u1, m0 B) (.V .sk1, u1, m0 B) (.V .bs2, u1, m0 B)
        (vstep_end1 yo hlin _ last hlast) (vstep_sk0 yo _) (vstep_sk1 yo _) hv, ?_⟩
      have hch2 : ChainR (RV2 B) c2 (false, u1) es (true, m0 B) :=
        (chainV2 c2 u1 es hs.nodup _).mpr ⟨rfl, u2, hs.mem u2, hm2, fun z _ hz => hu2 z hz, hvert⟩
      rw [hes, chainR_cons] at hch2
      obtain ⟨x0', h0', hc'⟩ := hch2
      exact (scan_block hs hlin _ TV2 (RV2 B) (vstep_cell2 yo) _ _ (vstep_bs2 yo · · u1) hes c2
        _).mpr ⟨x0', _, h0', hc', rfl⟩

end Proof
