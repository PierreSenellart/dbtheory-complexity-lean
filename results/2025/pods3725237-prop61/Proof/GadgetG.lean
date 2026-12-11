import Proof.Skip

/-! # The bit gadget `G_y` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B] (yo : B)

/-- In-block tags of the first block. -/
def TG1 : Option Bool → StTag
  | none => .G .g1
  | some b => .G (.g1' b)

/-- Reading a cell of the first block. -/
def RG1 (B : Type) [LinearOrder B] [Finite B] [Nonempty B] (yo : B) :
    Option Bool × B → B → Bool × Bool → Option Bool × B → Prop
  | (none, sl), z, (b, _), x' => sl = m0 B ∧
      ((x' = (none, m0 B) ∧ z ≠ yo) ∨ (x' = (some b, m0 B) ∧ z = yo))
  | (some b0, sl), _, _, x' => sl = m0 B ∧ x' = (some b0, m0 B)

/-- In-block tags of the second block. -/
def TG2 (b0 : Bool) : Bool → StTag
  | false => .G (.g2 b0)
  | true => .G .g2'

/-- Reading a cell of the second block. -/
def RG2 (B : Type) [LinearOrder B] [Finite B] [Nonempty B] (yo : B) (b0 : Bool) :
    Bool × B → B → Bool × Bool → Bool × B → Prop
  | (false, sl), z, (b, _), x' => sl = m0 B ∧
      ((x' = (false, m0 B) ∧ z ≠ yo) ∨ (x' = (true, m0 B) ∧ z = yo ∧ b = b0))
  | (true, sl), _, _, x' => sl = m0 B ∧ x' = (true, m0 B)

theorem gstep_g0 (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .Ly yo).step (.G .g0, s1, s2) ℓ ↔ s1 = m0 B ∧ s2 = m0 B ∧
      ((ℓ = LDol ∧ t = st0 B (.G .dol)) ∨ (isStart ℓ = true ∧ t = st0 B (.G .bs1))) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_G]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [gStep, amin_iff, st0] at hev ⊢ <;> tauto
  · rintro ⟨rfl, rfl, ⟨rfl, ht⟩ | ⟨hst, ht⟩⟩ <;> simp only [st0, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · exact ⟨.dol, rfl, by simp [gStep, amin_iff, m0_le]⟩
    · exact ⟨.bs1, rfl, by simp [gStep, amin_iff, m0_le, hst]⟩

theorem gstep_dol (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∉ (semNFA .Ly yo).step (.G .dol, s1, s2) ℓ := by
  rw [step_G]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [gStep] at hev

theorem gstep_cell1 (k : Option Bool) (sl cur : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .Ly yo).step (TG1 k, sl, cur) (cellL b m) ↔
      ∃ x z, t = (TG1 x.1, x.2, z) ∧ Cond.WSucc z cur ∧ RG1 B yo (k, sl) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rcases k with _ | b0 <;> simp only [TG1] <;> rw [step_G]
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [gStep, bitG1, amin_iff] at hev
      case g1 => exact ⟨(none, t1), t2, rfl, by tauto, by simp [RG1]; tauto⟩
      case g1' b' => exact ⟨(some b', t1), t2, rfl, by tauto, by simp [RG1]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      rcases k' with _ | b' <;> simp only [TG1, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht <;> simp [RG1] at hR
      · exact ⟨.g1, rfl, by simp [gStep, bitG1, amin_iff, hsucc]; tauto⟩
      · exact ⟨.g1' b', rfl, by simp [gStep, bitG1, amin_iff, hsucc]; tauto⟩
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [gStep, amin_iff] at hev
      case g1' b' => exact ⟨(some b0, t1), t2, by simp [TG1]; tauto, by tauto, by simp [RG1]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      simp only [RG1, Prod.mk.injEq] at hR
      obtain ⟨rfl, rfl, rfl⟩ := hR
      simp only [TG1, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨.g1' b0, rfl, by simp [gStep, amin_iff, hsucc]⟩

theorem gstep_bs1 (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .Ly yo).step (st0 B (.G .bs1)) (cellL b m) ↔
      ∃ x z, t = (TG1 x.1, x.2, z) ∧ (∀ w, WTLe w z) ∧ RG1 B yo (none, m0 B) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [st0, step_G]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [gStep, bitG1, amin_iff] at hev
    case g1 => exact ⟨(none, t1), t2, rfl, by tauto, by simp [RG1]; tauto⟩
    case g1' b' => exact ⟨(some b', t1), t2, rfl, by tauto, by simp [RG1]; tauto⟩
  · rintro ⟨⟨k', sl'⟩, z, ht, hlast, hR⟩
    rcases k' with _ | b' <;> simp only [TG1, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht <;> simp [RG1] at hR
    · exact ⟨.g1, rfl, by simp [gStep, bitG1, amin_iff, hlast, m0_le]; tauto⟩
    · exact ⟨.g1' b', rfl, by simp [gStep, bitG1, amin_iff, hlast, m0_le]; tauto⟩

theorem gstep_bs1_noncell (ℓ : Fin 8) (t : StTag × B × B) (hc : isCell ℓ = false) :
    t ∉ (semNFA .Ly yo).step (st0 B (.G .bs1)) ℓ := by
  rw [st0, step_G]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [gStep, bitG1, hc] at hev

theorem gstep_noncell1 (k : Option Bool) (sl cur : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) (h : t ∈ (semNFA .Ly yo).step (TG1 k, sl, cur) ℓ) : ∀ z, WTLe cur z := by
  rcases k with _ | b0 <;> simp only [TG1] at h <;> rw [step_G] at h <;> obtain ⟨s', -, hev⟩ := h
  · cases s' <;> simp [gStep, bitG1, hc] at hev
  · cases s' <;> simp [gStep, hc] at hev <;> tauto

theorem gstep_cell2 (b0 : Bool) (k : Bool) (sl cur : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .Ly yo).step (TG2 b0 k, sl, cur) (cellL b m) ↔
      ∃ x z, t = (TG2 b0 x.1, x.2, z) ∧ Cond.WSucc z cur ∧ RG2 B yo b0 (k, sl) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  cases k <;> simp only [TG2] <;> rw [step_G]
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [gStep, bitG2, amin_iff] at hev
      case g2 b' => exact ⟨(false, t1), t2, by simp [TG2]; tauto, by tauto, by simp [RG2]; tauto⟩
      case g2' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RG2]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      cases k' <;> simp only [TG2, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht <;> simp [RG2] at hR
      · exact ⟨.g2 b0, rfl, by simp [gStep, bitG2, amin_iff, hsucc]; tauto⟩
      · exact ⟨.g2', rfl, by simp [gStep, bitG2, amin_iff, hsucc]; tauto⟩
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [gStep, amin_iff] at hev
      case g2' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RG2]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      simp only [RG2, Prod.mk.injEq] at hR
      obtain ⟨rfl, rfl, rfl⟩ := hR
      simp only [TG2, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨.g2', rfl, by simp [gStep, amin_iff, hsucc]⟩

theorem gstep_bs2 (b0 b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA .Ly yo).step (st0 B (.G (.bs2 b0))) (cellL b m) ↔
      ∃ x z, t = (TG2 b0 x.1, x.2, z) ∧ (∀ w, WTLe w z) ∧ RG2 B yo b0 (false, m0 B) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [st0, step_G]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [gStep, bitG2, amin_iff] at hev
    case g2 b' => exact ⟨(false, t1), t2, by simp [TG2]; tauto, by tauto, by simp [RG2]; tauto⟩
    case g2' => exact ⟨(true, t1), t2, rfl, by tauto, by simp [RG2]; tauto⟩
  · rintro ⟨⟨k', sl'⟩, z, ht, hlast, hR⟩
    cases k' <;> simp only [TG2, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht <;> simp [RG2] at hR
    · exact ⟨.g2 b0, rfl, by simp [gStep, bitG2, amin_iff, hlast, m0_le]; tauto⟩
    · exact ⟨.g2', rfl, by simp [gStep, bitG2, amin_iff, hlast, m0_le]; tauto⟩

theorem gstep_bs2_noncell (b0 : Bool) (ℓ : Fin 8) (t : StTag × B × B) (hc : isCell ℓ = false) :
    t ∉ (semNFA .Ly yo).step (st0 B (.G (.bs2 b0))) ℓ := by
  rw [st0, step_G]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [gStep, bitG2, hc] at hev

theorem gstep_noncell2 (b0 : Bool) (k : Bool) (sl cur : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) (h : t ∈ (semNFA .Ly yo).step (TG2 b0 k, sl, cur) ℓ) :
    ∀ z, WTLe cur z := by
  cases k <;> simp only [TG2] at h <;> rw [step_G] at h <;> obtain ⟨s', -, hev⟩ := h
  · cases s' <;> simp [gStep, bitG2, hc] at hev
  · cases s' <;> simp [gStep, hc] at hev

theorem gacc (s : GT) (s1 s2 : B) :
    (.G s, s1, s2) ∈ (semNFA .Ly yo).accept ↔
      (s = .g2' ∧ s1 = m0 B ∧ ∀ z, WTLe s2 z) ∨ (s = .dol ∧ s1 = m0 B ∧ s2 = m0 B) := by
  rw [accept_iff]
  cases s <;> simp [finalCond, endS, pads3, amin_iff]

theorem gstep_sk0 (b : Bool) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .Ly yo).step (st0 B (.G (.sk0 b))) ℓ ↔
      ((isCell ℓ = true ∨ ℓ = LD) ∧ t = st0 B (.G (.sk0 b))) ∨
        (ℓ = LH ∧ (t = st0 B (.G (.sk1 b)) ∨ t = st0 B (.G (.bs2 b)))) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [st0, step_G]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [gStep, amin_iff, st0] at hev ⊢ <;> tauto
  · rintro (⟨hℓ, ht⟩ | ⟨rfl, ht | ht⟩) <;> simp only [st0, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · refine ⟨.sk0 b, rfl, ?_⟩
      simp [gStep, amin_iff, m0_le]
      rcases hℓ with h | h <;> simp [h]
    · exact ⟨.sk1 b, rfl, by simp [gStep, amin_iff, m0_le]⟩
    · exact ⟨.bs2 b, rfl, by simp [gStep, amin_iff, m0_le]⟩

theorem gstep_sk1 (b : Bool) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA .Ly yo).step (st0 B (.G (.sk1 b))) ℓ ↔
      ((isCell ℓ = true ∨ ℓ = LD) ∧ t = st0 B (.G (.sk1 b))) ∨
        (ℓ = LD ∧ t = st0 B (.G (.bs2 b))) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [st0, step_G]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [gStep, amin_iff, st0] at hev ⊢ <;> tauto
  · rintro (⟨hℓ, ht⟩ | ⟨rfl, ht⟩) <;> simp only [st0, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · refine ⟨.sk1 b, rfl, ?_⟩
      simp [gStep, amin_iff, m0_le]
      rcases hℓ with h | h <;> simp [h]
    · exact ⟨.bs2 b, rfl, by simp [gStep, amin_iff, m0_le]⟩

section End

variable (hlin : IsLinOrd (WTLe (A := B)))
include hlin

theorem gstep_end1 (b : Bool) (last : B) (hlast : ∀ z, WTLe last z) (ℓ : Fin 8)
    (t : StTag × B × B) :
    t ∈ (semNFA .Ly yo).step (.G (.g1' b), m0 B, last) ℓ ↔
      (ℓ = LD ∧ t = st0 B (.G (.sk0 b))) ∨
        (ℓ = LH ∧ (t = st0 B (.G (.sk1 b)) ∨ t = st0 B (.G (.bs2 b)))) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_G]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [gStep, amin_iff, st0] at hev ⊢
    case g1' b' => exact absurd (by tauto) (no_wsucc_last hlin hlast)
    all_goals tauto
  · rintro (⟨rfl, ht⟩ | ⟨rfl, ht | ht⟩) <;> simp only [st0, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · exact ⟨.sk0 b, rfl, by simp [gStep, amin_iff, m0_le, hlast]⟩
    · exact ⟨.sk1 b, rfl, by simp [gStep, amin_iff, m0_le, hlast]⟩
    · exact ⟨.bs2 b, rfl, by simp [gStep, amin_iff, m0_le, hlast]⟩

theorem gstep_end2 (b0 : Bool) (k : Bool) (sl last : B) (hlast : ∀ z, WTLe last z) (ℓ : Fin 8)
    (t : StTag × B × B) : t ∉ (semNFA .Ly yo).step (TG2 b0 k, sl, last) ℓ := by
  cases k <;> simp only [TG2] <;> rw [step_G] <;> rintro ⟨s', -, hev⟩
  · cases s' <;> simp [gStep, bitG2] at hev
    all_goals exact no_wsucc_last hlin hlast (by tauto)
  · cases s' <;> simp [gStep] at hev
    exact no_wsucc_last hlin hlast (by tauto)

end End

/-! ### Chains and the language of `G_y` -/

theorem chainG1_some (c : B → Bool × Bool) (b : Bool) : ∀ (l : List B) x',
    ChainR (RG1 B yo) c (some b, m0 B) l x' ↔ x' = (some b, m0 B)
  | [], x' => by simp [eq_comm]
  | z :: l, x' => by
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, ⟨-, rfl⟩, h⟩; exact (chainG1_some c b l x').mp h
    · rintro rfl; exact ⟨_, ⟨rfl, rfl⟩, (chainG1_some c b l _).mpr rfl⟩

theorem chainG1 (c : B → Bool × Bool) : ∀ (l : List B), l.Nodup → ∀ x',
    ChainR (RG1 B yo) c (none, m0 B) l x' ↔
      (yo ∉ l ∧ x' = (none, m0 B)) ∨ (yo ∈ l ∧ x' = (some (c yo).1, m0 B))
  | [], _, x' => by simp [eq_comm]
  | z :: l, hnd, x' => by
    have hz : z ∉ l := (List.nodup_cons.mp hnd).1
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, ⟨-, ⟨rfl, hne⟩ | ⟨rfl, rfl⟩⟩, h⟩
      · rw [chainG1 c l (List.nodup_cons.mp hnd).2] at h
        rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · exact Or.inl ⟨by simp [Ne.symm hne, h1], rfl⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, rfl⟩
      · rw [chainG1_some _ c] at h
        exact Or.inr ⟨List.mem_cons_self, h⟩
    · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      · simp only [List.mem_cons, not_or] at h1
        exact ⟨(none, m0 B), ⟨rfl, Or.inl ⟨rfl, Ne.symm h1.1⟩⟩,
          (chainG1 c l (List.nodup_cons.mp hnd).2 _).mpr (Or.inl ⟨h1.2, rfl⟩)⟩
      · by_cases hzy : z = yo
        · subst hzy
          exact ⟨(some (c z).1, m0 B), ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, (chainG1_some _ c _ l _).mpr rfl⟩
        · have h1' : yo ∈ l := by simpa [Ne.symm hzy] using h1
          exact ⟨(none, m0 B), ⟨rfl, Or.inl ⟨rfl, hzy⟩⟩,
            (chainG1 c l (List.nodup_cons.mp hnd).2 _).mpr (Or.inr ⟨h1', rfl⟩)⟩

theorem chainG2_true (b0 : Bool) (c : B → Bool × Bool) : ∀ (l : List B) x',
    ChainR (RG2 B yo b0) c (true, m0 B) l x' ↔ x' = (true, m0 B)
  | [], x' => by simp [eq_comm]
  | z :: l, x' => by
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, ⟨-, rfl⟩, h⟩; exact (chainG2_true b0 c l x').mp h
    · rintro rfl; exact ⟨_, ⟨rfl, rfl⟩, (chainG2_true b0 c l _).mpr rfl⟩

theorem chainG2 (b0 : Bool) (c : B → Bool × Bool) : ∀ (l : List B), l.Nodup → ∀ x',
    ChainR (RG2 B yo b0) c (false, m0 B) l x' ↔
      (yo ∉ l ∧ x' = (false, m0 B)) ∨ (yo ∈ l ∧ (c yo).1 = b0 ∧ x' = (true, m0 B))
  | [], _, x' => by simp [eq_comm]
  | z :: l, hnd, x' => by
    have hz : z ∉ l := (List.nodup_cons.mp hnd).1
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, ⟨-, ⟨rfl, hne⟩ | ⟨rfl, rfl, hb⟩⟩, h⟩
      · rw [chainG2 b0 c l (List.nodup_cons.mp hnd).2] at h
        rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
        · exact Or.inl ⟨by simp [Ne.symm hne, h1], rfl⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2, rfl⟩
      · rw [chainG2_true _ b0 c] at h
        exact Or.inr ⟨List.mem_cons_self, hb, h⟩
    · rintro (⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩)
      · simp only [List.mem_cons, not_or] at h1
        exact ⟨(false, m0 B), ⟨rfl, Or.inl ⟨rfl, Ne.symm h1.1⟩⟩,
          (chainG2 b0 c l (List.nodup_cons.mp hnd).2 _).mpr (Or.inl ⟨h1.2, rfl⟩)⟩
      · by_cases hzy : z = yo
        · subst hzy
          exact ⟨(true, m0 B), ⟨rfl, Or.inr ⟨rfl, rfl, h2⟩⟩, (chainG2_true _ b0 c l _).mpr rfl⟩
        · have h1' : yo ∈ l := by simpa [Ne.symm hzy] using h1
          exact ⟨(false, m0 B), ⟨rfl, Or.inl ⟨rfl, hzy⟩⟩,
            (chainG2 b0 c l (List.nodup_cons.mp hnd).2 _).mpr (Or.inr ⟨h1', h2, rfl⟩)⟩

theorem reach_G {s : GT} {s1 s2 : B} {w : List (Fin 8)} {t : StTag × B × B}
    (h : Reach (semNFA .Ly yo) (.G s, s1, s2) w t) : ∃ s', t.1 = .G s' := by
  induction w generalizing s s1 s2 with
  | nil => rw [reach_nil] at h; subst h; exact ⟨s, rfl⟩
  | cons ℓ w ih =>
    rw [reach_cons] at h
    obtain ⟨⟨σ', u1, u2⟩, hs', h⟩ := h
    rw [step_G] at hs'
    obtain ⟨s'', hσ, -⟩ := hs'
    simp only at hσ
    subst hσ
    exact ih h

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
  {y0 : B} {rest : List B} (hes : es = y0 :: rest)
include hs hlin hes

theorem lang_G (w : List (Fin 8)) :
    w ∈ (semNFA .Ly yo).acceptsFrom {st0 B (.G .g0)} ↔ w = [LDol] ∨
      ∃ S c1 v c2, isStart S = true ∧ w = S :: (cellWord es c1 ++ v ++ cellWord es c2) ∧
        ShapeV v ∧ (c1 yo).1 = (c2 yo).1 := by
  have hlast : ∀ z, WTLe ((y0 :: rest).getLast (List.cons_ne_nil _ _)) z :=
    ((hs.last_iff hlin (p := (y0 :: rest).dropLast) (by rw [hes, List.dropLast_append_getLast]))
      _).mpr rfl
  set last := (y0 :: rest).getLast (List.cons_ne_nil _ _) with hlastdef
  have hyo : yo ∈ es := hs.mem yo
  rw [mem_acceptsFrom_single]
  constructor
  · rintro ⟨⟨σ, t1, t2⟩, ht, h⟩
    obtain ⟨s, rfl⟩ := reach_G yo h
    rw [gacc] at ht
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
      rw [st0, gstep_g0] at hs'
      obtain ⟨-, -, ⟨rfl, rfl⟩ | ⟨hS, rfl⟩⟩ := hs'
      · cases w1 with
        | nil => exact Or.inl rfl
        | cons ℓ' w2 =>
          rw [reach_cons] at h
          obtain ⟨s'', hs'', -⟩ := h
          exact absurd hs'' (gstep_dol yo _ _ _ _)
      · right
        have htT : ∀ k, StTag.G s ≠ TG1 k := by
          intro k hk
          rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases k <;> simp [TG1] at hk
        obtain ⟨c1, w2, x0, x, rfl, h0, hc, h2⟩ :=
          parse_block hs hlin (semNFA .Ly yo) TG1 (RG1 B yo) (gstep_cell1 yo) (gstep_noncell1 yo)
            (st0 B (.G .bs1)) (RG1 B yo (none, m0 B)) (gstep_bs1 yo) (gstep_bs1_noncell yo) hes h
            (by
              rintro rfl; rw [reach_nil] at h; simp [st0] at h
              obtain ⟨rfl, -⟩ := h
              rcases ht with ⟨h', -⟩ | ⟨h', -⟩ <;> cases h')
            (Or.inl htT)
        have hch : ChainR (RG1 B yo) c1 (none, m0 B) es x := by
          rw [hes, chainR_cons]; exact ⟨x0, h0, hc⟩
        rw [chainG1 yo c1 es hs.nodup] at hch
        rcases hch with ⟨h1, -⟩ | ⟨-, rfl⟩
        · exact absurd hyo h1
        simp only [TG1] at h2
        obtain ⟨v, w3, rfl, hv, h3⟩ := skip_sound (semNFA .Ly yo) (.G (.g1' (c1 yo).1), m0 B, last)
          (st0 B (.G (.sk0 _))) (st0 B (.G (.sk1 _))) (st0 B (.G (.bs2 (c1 yo).1)))
          (gstep_end1 yo hlin _ last hlast) (gstep_sk0 yo _) (gstep_sk1 yo _) h2
          (by rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [st0])
        have htT2 : (StTag.G s, t1, t2) ≠ st0 B (.G (.bs2 (c1 yo).1)) := by
          intro hk
          rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [st0] at hk
        obtain ⟨c2, w4, x0', x', rfl, h0', hc', h4⟩ :=
          parse_block hs hlin (semNFA .Ly yo) (TG2 (c1 yo).1) (RG2 B yo (c1 yo).1)
            (gstep_cell2 yo _) (gstep_noncell2 yo _) _ (RG2 B yo (c1 yo).1 (false, m0 B))
            (gstep_bs2 yo _) (gstep_bs2_noncell yo _) hes h3
            (by rintro rfl; rw [reach_nil] at h3; exact htT2 h3.symm)
            (by
              rcases ht with ⟨rfl, -, h⟩ | ⟨rfl, -⟩
              · exact Or.inr h
              · exact Or.inl (by intro k; cases k <;> simp [TG2]))
        cases w4 with
        | cons ℓ4 w5 =>
          rw [reach_cons] at h4
          obtain ⟨s5, hs5, -⟩ := h4
          exact absurd hs5 (gstep_end2 yo hlin _ _ _ last hlast ℓ4 s5)
        | nil =>
          rw [reach_nil] at h4
          have hch2 : ChainR (RG2 B yo (c1 yo).1) c2 (false, m0 B) es x' := by
            rw [hes, chainR_cons]; exact ⟨x0', h0', hc'⟩
          rw [chainG2 yo _ c2 es hs.nodup] at hch2
          rcases hch2 with ⟨h1, -⟩ | ⟨-, hb, -⟩
          · exact absurd hyo h1
          exact ⟨ℓ, c1, v, c2, hS, by simp, hv, hb.symm⟩
  · rintro (rfl | ⟨S, c1, v, c2, hS, rfl, hv, hb⟩)
    · refine ⟨st0 B (.G .dol), (gacc yo _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩), ?_⟩
      exact reach_single.mpr ((gstep_g0 yo _ _ _ _).mpr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · refine ⟨(.G .g2', m0 B, last), (gacc yo _ _ _).mpr (Or.inl ⟨rfl, rfl, hlast⟩), ?_⟩
      rw [reach_cons]
      refine ⟨_, (gstep_g0 yo _ _ _ _).mpr ⟨rfl, rfl, Or.inr ⟨hS, rfl⟩⟩, ?_⟩
      have hch : ChainR (RG1 B yo) c1 (none, m0 B) es (some (c1 yo).1, m0 B) :=
        (chainG1 yo c1 es hs.nodup _).mpr (Or.inr ⟨hyo, rfl⟩)
      rw [hes, chainR_cons] at hch
      obtain ⟨x0, h0, hc⟩ := hch
      rw [List.append_assoc, reach_append]
      refine ⟨(TG1 (some (c1 yo).1), m0 B, last),
        (scan_block hs hlin _ TG1 (RG1 B yo) (gstep_cell1 yo) _ _ (gstep_bs1 yo) hes c1 _).mpr
          ⟨x0, _, h0, hc, rfl⟩, ?_⟩
      rw [reach_append]
      refine ⟨_, skip_complete (semNFA .Ly yo) (.G (.g1' (c1 yo).1), m0 B, last)
        (st0 B (.G (.sk0 _))) (st0 B (.G (.sk1 _))) (st0 B (.G (.bs2 (c1 yo).1)))
        (gstep_end1 yo hlin _ last hlast) (gstep_sk0 yo _) (gstep_sk1 yo _) hv, ?_⟩
      have hch2 : ChainR (RG2 B yo (c1 yo).1) c2 (false, m0 B) es (true, m0 B) :=
        (chainG2 yo _ c2 es hs.nodup _).mpr (Or.inr ⟨hyo, hb.symm, rfl⟩)
      rw [hes, chainR_cons] at hch2
      obtain ⟨x0', h0', hc'⟩ := hch2
      exact (scan_block hs hlin _ (TG2 (c1 yo).1) (RG2 B yo (c1 yo).1) (gstep_cell2 yo _) _ _
        (gstep_bs2 yo _) hes c2 _).mpr ⟨x0', _, h0', hc', rfl⟩

end Proof
