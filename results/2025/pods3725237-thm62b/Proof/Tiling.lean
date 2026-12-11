import Proof.GLang

/-!
# Columns of the wide corridor

The columns are the subsets of the digits, ordered as binary numbers (the least
element being the most significant digit). The immediate successor of a column is
its binary increment, described digit by digit: digit `j` flips exactly when every
digit after `j` is set.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

/-- A column: a set of digits. -/
def Posn (s : A → Prop) : Prop := ∀ x, s x → WTDig x

/-- The full column. -/
def Full (s : A → Prop) : Prop := ∀ x, WTDig x → s x

/-- The carry into digit `j`. -/
def CarryP (s : A → Prop) (j : A) : Prop := ∀ a, WTDig a → WLt j a → s a

/-- `t` is the binary increment of `s`. -/
def IsIncr (s t : A → Prop) : Prop := ¬Full s ∧ ∀ j, t j ↔ (WTDig j ∧ (s j ↔ ¬CarryP s j))

section Lin

variable (hl : IsLinOrd (WTLe (A := A)))
include hl

theorem wlt_or {x y : A} (h : x ≠ y) : WLt x y ∨ WLt y x := by
  rcases hl.2.2.2 x y with h1 | h1
  · left; exact ⟨h1, fun h2 => h (hl.2.2.1 _ _ h1 h2)⟩
  · right; exact ⟨h1, fun h2 => h (hl.2.2.1 _ _ h2 h1)⟩

omit hl in
theorem wlt_irrefl (x : A) : ¬WLt x x := fun h => h.2 h.1

theorem wlt_trans {x y z : A} (h1 : WLt x y) (h2 : WLt y z) : WLt x z :=
  ⟨hl.2.1 _ _ _ h1.1 h2.1, fun h => h1.2 (hl.2.1 _ _ _ h2.1 h)⟩

theorem wlt_asymm {x y : A} (h1 : WLt x y) (h2 : WLt y x) : False := h1.2 h2.1

theorem wlt_trich (x y : A) : WLt x y ∨ x = y ∨ WLt y x := by
  by_cases h : x = y
  · exact Or.inr (Or.inl h)
  · rcases wlt_or hl h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

variable [Finite A]

/-- The carry position: the greatest digit outside a non-full column. -/
theorem exists_carry {s : A → Prop} (h : ¬Full s) :
    ∃ u, WTDig u ∧ ¬s u ∧ ∀ v, WTDig v → WLt u v → s v := by
  have hne : ∃ x, WTDig x ∧ ¬s x := by
    by_contra hc; push_neg at hc; exact h hc
  obtain ⟨u, ⟨hd, hs⟩, hmax⟩ := exists_greatest hl hne
  refine ⟨u, hd, hs, fun v hv huv => ?_⟩
  by_contra hc
  exact huv.2 (hmax v ⟨hv, hc⟩)

/-- At the carry position and around it. -/
theorem incr_at {s t : A → Prop} (hi : IsIncr s t) {u : A} (hu : WTDig u) (hsu : ¬s u)
    (habove : ∀ v, WTDig v → WLt u v → s v) (j : A) :
    t j ↔ (j = u ∨ (s j ∧ WTDig j ∧ WLt j u)) := by
  rw [hi.2 j]
  rcases wlt_trich hl j u with hj | rfl | hj
  · -- below the carry: no carry
    have hc : ¬CarryP s j := fun hc => hsu (hc u hu hj)
    constructor
    · rintro ⟨hd, h⟩; exact Or.inr ⟨h.mpr hc, hd, hj⟩
    · rintro (rfl | ⟨h1, h2, -⟩)
      · exact absurd hj (wlt_irrefl _)
      · exact ⟨h2, iff_of_true h1 hc⟩
  · have hc : CarryP s j := fun a ha hja => habove a ha hja
    simp only [true_or, iff_true]
    exact ⟨hu, iff_of_false hsu (not_not.mpr hc)⟩
  · have hc : CarryP s j := fun a ha hja => habove a ha (wlt_trans hl hj hja)
    constructor
    · rintro ⟨hd, h⟩; exact absurd hc (h.mp (habove j hd hj))
    · rintro (rfl | ⟨-, -, h⟩)
      · exact absurd hj (wlt_irrefl _)
      · exact absurd (wlt_asymm hl hj h) id

/-- **The increment is the immediate successor.** -/
theorem incr_succ {s t : A → Prop} (hs : Posn s) (hi : IsIncr s t) :
    WMSetLt WTLe s t ∧ ∀ r, Posn r → WMSetLe WTLe s r → WMSetLe WTLe r t → r = s ∨ r = t := by
  obtain ⟨u, hu, hsu, habove⟩ := exists_carry hl hi.1
  have ht := incr_at hl hi hu hsu habove
  refine ⟨⟨u, fun y hy => ?_, hsu, (ht u).mpr (Or.inl rfl)⟩, ?_⟩
  · rw [ht y]
    constructor
    · intro h; exact Or.inr ⟨h, hs y h, hy⟩
    · rintro (rfl | ⟨h, -, -⟩)
      · exact absurd hy (wlt_irrefl _)
      · exact h
  · intro r hr h1 h2
    rcases h1 with h1 | ⟨x1, hag1, hs1, hr1⟩
    · left; funext z; exact propext (h1 z).symm
    rcases h2 with h2 | ⟨x2, hag2, hr2, ht2⟩
    · right; funext z; exact propext (h2 z)
    exfalso
    have hx1 : WTDig x1 := hr x1 hr1
    -- the first difference with `s` is not above the carry
    have hx1u : ¬WLt u x1 := fun h => hs1 (habove x1 hx1 h)
    have hx2d : WTDig x2 := by
      rcases (ht x2).mp ht2 with rfl | ⟨-, h, -⟩
      · exact hu
      · exact h
    rcases wlt_trich hl x1 u with h | rfl | h
    · -- below the carry: `r` holds `x1`, `t` does not
      have htx1 : ¬t x1 := by
        rw [ht x1]
        rintro (rfl | ⟨h', -⟩)
        · exact wlt_irrefl _ h
        · exact hs1 h'
      rcases wlt_trich hl x2 x1 with h' | rfl | h'
      · exact hr2 ((hag1 x2 h').mp ((ht x2).mp ht2 |>.elim
          (fun he => absurd (he ▸ wlt_trans hl h' h) (wlt_irrefl _)) (fun hh => hh.1)))
      · exact hr2 hr1
      · exact htx1 ((hag2 x1 h').mp hr1)
    · -- at the carry: `r` agrees with `t` up to the carry
      rcases wlt_trich hl x2 x1 with h' | rfl | h'
      · have h4 := hag1 x2 h'
        have h5 : t x2 ↔ s x2 := by
          rw [ht x2]
          constructor
          · rintro (rfl | ⟨hh, -⟩)
            · exact absurd h' (wlt_irrefl _)
            · exact hh
          · intro hh; exact Or.inr ⟨hh, hs x2 hh, h'⟩
        exact hr2 (h4.mp (h5.mp ht2))
      · exact hr2 hr1
      · rcases (ht x2).mp ht2 with rfl | ⟨-, -, h''⟩
        · exact wlt_irrefl _ h'
        · exact wlt_asymm hl h' h''
    · exact hx1u h

end Lin

/-! ### The corridor's positions -/

section Corridor

variable [Finite A] (hl : IsLinOrd (WTLe (A := A)))
include hl

theorem posn_iff (p : WPoint A) : (wideTileData A).Posn p ↔ ∃ s, p = Sum.inl s ∧ Posn s := by
  rcases p with s | x
  · exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨s', h1, h2⟩ => by cases h1; exact h2⟩
  · exact ⟨fun h => h.elim, fun ⟨s', h1, _⟩ => by cases h1⟩

theorem le_inl (s t : A → Prop) :
    (wideTileData A).Le (Sum.inl s) (Sum.inl t) ↔ WMSetLe WTLe s t := Iff.rfl

theorem minPos_iff (s : A → Prop) :
    MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) ↔ Posn s ∧ ∀ x, ¬s x := by
  constructor
  · rintro ⟨hs, hmin⟩
    refine ⟨hs, fun x hx => ?_⟩
    have := hmin (Sum.inl fun _ => False) (fun _ h => h.elim)
    rcases this with h | ⟨y, -, -, hf⟩
    · exact (h x).mp hx
    · exact hf
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    rintro (t | y) ht
    · exact wmSetLe_of_empty hl he t
    · exact ht.elim

theorem wmSetLe_of_sub {s t : A → Prop} (h : ∀ x, s x → t x) : WMSetLe WTLe s t := by
  by_cases hne : ∃ x, ¬(s x ↔ t x)
  · obtain ⟨y, hy, hmin⟩ := exists_least hl hne
    refine Or.inr ⟨y, fun z hz => ?_, ?_, ?_⟩
    · by_contra hc; exact hz.2 (hmin z hc)
    · intro hsy; exact hy (iff_of_true hsy (h y hsy))
    · by_contra hty; exact hy (iff_of_false (fun hsy => hty (h y hsy)) hty)
  · exact Or.inl fun x => by
      by_contra hc
      exact hne ⟨x, hc⟩

theorem maxPos_iff (s : A → Prop) :
    MaxPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) ↔ Posn s ∧ Full s := by
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, fun x hx => ?_⟩
    rcases hmax (Sum.inl WTDig) (fun _ h => h) with h | ⟨y, -, hy, hsy⟩
    · exact (h x).mp hx
    · exact absurd (hs y hsy) hy
  · rintro ⟨hs, hf⟩
    refine ⟨hs, ?_⟩
    rintro (t | y) ht
    · exact wmSetLe_of_sub hl fun x htx => hf x (ht x htx)
    · exact ht.elim

/-- The increment of a column. -/
def incrOf (s : A → Prop) : A → Prop := fun j => WTDig j ∧ (s j ↔ ¬CarryP s j)

omit [Finite A] hl in
theorem posn_incrOf (s : A → Prop) : Posn (incrOf s) := fun _ h => h.1

omit [Finite A] hl in
theorem isIncr_incrOf {s : A → Prop} (h : ¬Full s) : IsIncr s (incrOf s) := ⟨h, fun _ => Iff.rfl⟩

theorem setLin : IsLinOrd (WMSetLe (WTLe (A := A))) := isLinOrd_wmSetLe hl

theorem ne_of_wmSetLt {s t : A → Prop} (h : WMSetLt WTLe s t) : s ≠ t := by
  obtain ⟨x, -, hs, ht⟩ := h
  rintro rfl; exact hs ht

omit [Finite A] hl in
theorem le_of_wmSetLt {s t : A → Prop} (h : WMSetLt WTLe s t) : WMSetLe WTLe s t := Or.inr h

/-- **The immediate successor of a column is its increment.** -/
theorem succPos_iff (s t : A → Prop) :
    SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) (Sum.inl t) ↔
      Posn s ∧ Posn t ∧ IsIncr s t := by
  have hlin := setLin hl
  constructor
  · rintro ⟨hs, ht, hle, hne, himm⟩
    have hne' : s ≠ t := fun h => hne (congrArg Sum.inl h)
    have hfull : ¬Full s := by
      intro hf
      have := ((maxPos_iff hl s).mpr ⟨hs, hf⟩).2 (Sum.inl t) ht
      exact hne' (hlin.2.2.1 _ _ hle this)
    obtain ⟨hlt', himm'⟩ := incr_succ hl hs (isIncr_incrOf hfull)
    have hte : t = incrOf s := by
      rcases hlin.2.2.2 t (incrOf s) with h | h
      · rcases himm' t ht hle h with h' | h'
        · exact absurd h'.symm hne'
        · exact h'
      · rcases himm (Sum.inl (incrOf s)) (posn_incrOf s) (le_of_wmSetLt hlt') h with h' | h'
        · exact absurd (Sum.inl_injective h') (ne_of_wmSetLt hl hlt').symm
        · exact (Sum.inl_injective h').symm
    exact ⟨hs, ht, hte ▸ isIncr_incrOf hfull⟩
  · rintro ⟨hs, ht, hi⟩
    obtain ⟨hlt, himm⟩ := incr_succ hl hs hi
    refine ⟨hs, ht, le_of_wmSetLt hlt, fun h => ne_of_wmSetLt hl hlt (Sum.inl_injective h), ?_⟩
    rintro (r | y) hr h1 h2
    · rcases himm r hr h1 h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact hr.elim

/-! ### Chains of columns -/

/-- A row of addresses: from the empty column to the full one, by increments. -/
structure IsChain (L : List (A → Prop)) : Prop where
  ne : L ≠ []
  posn : ∀ s ∈ L, Posn s
  head : ∀ (h : 0 < L.length) x, ¬L[0] x
  last : ∀ (h : 0 < L.length), Full (L[L.length - 1])
  step : ∀ i (h : i + 1 < L.length), IsIncr L[i] L[i + 1]

variable {L : List (A → Prop)} (hL : IsChain L)
include hL

theorem chain_lt : ∀ (k i : ℕ) (h : i + k + 1 < L.length), WMSetLt WTLe L[i] L[i + k + 1] := by
  have hlin := setLin hl
  intro k
  induction k with
  | zero =>
    intro i h
    exact (incr_succ hl (hL.posn _ (List.getElem_mem _)) (hL.step i h)).1
  | succ k ih =>
    intro i h
    have h1 := ih i (by omega)
    have h2 := (incr_succ hl (hL.posn _ (List.getElem_mem _)) (hL.step (i + k + 1) h)).1
    obtain ⟨x, hag, hs, ht⟩ := h2
    -- transitivity of the strict comparison, through the linear order
    have hle := hlin.2.1 _ _ _ (le_of_wmSetLt h1) (le_of_wmSetLt ⟨x, hag, hs, ht⟩)
    rcases hle with heq | hlt
    · exfalso
      have heq' : L[i] = L[i + (k + 1) + 1] := funext fun z => propext (heq z)
      have hle1 : WMSetLe WTLe L[i + k + 1] L[i] := by
        rw [heq']; exact le_of_wmSetLt ⟨x, hag, hs, ht⟩
      exact ne_of_wmSetLt hl h1 (hlin.2.2.1 _ _ (le_of_wmSetLt h1) hle1)
    · exact hlt

theorem chain_le_iff {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    WMSetLe WTLe L[i] L[j] ↔ i ≤ j := by
  have hlin := setLin hl
  constructor
  · intro h
    by_contra hc
    have := chain_lt hl hL (i - j - 1) j (by omega)
    have e : j + (i - j - 1) + 1 = i := by omega
    simp only [e] at this
    exact ne_of_wmSetLt hl this (hlin.2.2.1 _ _ (le_of_wmSetLt this) h)
  · intro h
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact hlin.1 _
    · have := chain_lt hl hL (j - i - 1) i (by omega)
      have e : i + (j - i - 1) + 1 = j := by omega
      simp only [e] at this
      exact le_of_wmSetLt this

theorem chain_inj {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (h : L[i] = L[j]) : i = j := by
  have h1 := (chain_le_iff hl hL hi hj).mp (h ▸ (setLin hl).1 _)
  have h2 := (chain_le_iff hl hL hj hi).mp (h ▸ (setLin hl).1 _)
  omega

/-- **Every column is in a chain.** -/
theorem chain_mem (s : A → Prop) (hs : Posn s) : ∃ i, ∃ h : i < L.length, L[i] = s := by
  have hlin := setLin hl
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.ne
  suffices key : ∀ k i (hi : i + k + 1 = L.length), WMSetLe WTLe (L[i]'(by omega)) s →
      ∃ j, ∃ h : j < L.length, L[j] = s from
    key (L.length - 1) 0 (by omega) (wmSetLe_of_empty hl (hL.head hpos) s)
  intro k
  induction k with
  | zero =>
    intro i hi hle
    refine ⟨i, by omega, ?_⟩
    have hfull := hL.last hpos
    have e : L.length - 1 = i := by omega
    simp only [e] at hfull
    have hge : WMSetLe WTLe s L[i] := wmSetLe_of_sub hl fun x hx => hfull x (hs x hx)
    exact hlin.2.2.1 _ _ hle hge
  | succ k ih =>
    intro i hi hle
    by_cases heq : L[i] = s
    · exact ⟨i, by omega, heq⟩
    rcases hlin.2.2.2 L[i + 1] s with h | h
    · exact ih (i + 1) (by omega) h
    · obtain ⟨-, himm⟩ := incr_succ hl (hL.posn _ (List.getElem_mem _)) (hL.step i (by omega))
      rcases himm s hs hle h with h' | h'
      · exact absurd h'.symm heq
      · exact ⟨i + 1, by omega, h'.symm⟩

/-- **The successor of a column in a chain.** -/
theorem chain_succ {i : ℕ} (hi : i < L.length) {t : A → Prop}
    (h : SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl L[i]) (Sum.inl t)) :
    ∃ h' : i + 1 < L.length, t = L[i + 1] := by
  have hlin := setLin hl
  obtain ⟨hs, ht, hle, hne, himm⟩ := h
  obtain ⟨j, hj, rfl⟩ := chain_mem hl hL t ht
  have hij : i ≤ j := (chain_le_iff hl hL hi hj).mp hle
  have hij' : i ≠ j := fun h => hne (by subst h; rfl)
  have hj1 : i + 1 < L.length := by omega
  refine ⟨hj1, ?_⟩
  rcases himm (Sum.inl L[i + 1]) (hL.posn _ (List.getElem_mem _))
      ((chain_le_iff hl hL hi hj1).mpr (by omega)) ((chain_le_iff hl hL hj1 hj).mpr (by omega))
    with h | h
  · have := chain_inj hl hL hj1 hi (Sum.inl_injective h); omega
  · have := chain_inj hl hL hj1 hj (Sum.inl_injective h); subst this; rfl

end Corridor

/-! ### A chain of all columns -/

section Exists

variable [Finite A] (hl : IsLinOrd (WTLe (A := A)))
include hl

open Classical in
/-- **The columns, in order.** -/
theorem exists_chain : ∃ L : List (A → Prop), IsChain L := by
  have hlin := setLin hl
  have hfin : ({s | Posn s} : Set (A → Prop)).Finite := Set.toFinite _
  haveI : IsTrans (A → Prop) (WMSetLe WTLe) := ⟨hlin.2.1⟩
  haveI : Std.Antisymm (WMSetLe (WTLe (A := A))) := ⟨hlin.2.2.1⟩
  haveI : Std.Total (WMSetLe (WTLe (A := A))) := ⟨hlin.2.2.2⟩
  let L := hfin.toFinset.sort (WMSetLe WTLe)
  have hmem : ∀ s, s ∈ L ↔ Posn s := fun s => by simp [L]
  have hsort : L.Pairwise (WMSetLe WTLe) := Finset.pairwise_sort _ _
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hlt : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      WMSetLe WTLe L[i] L[j] ∧ L[i] ≠ L[j] := by
    intro i j hi hj hij
    exact ⟨List.pairwise_iff_getElem.mp hsort i j hi hj hij,
      fun h => absurd ((List.Nodup.getElem_inj_iff hnd).mp h) (by omega)⟩
  have hle_iff : ∀ i j (hi : i < L.length) (hj : j < L.length),
      WMSetLe WTLe L[i] L[j] ↔ i ≤ j := by
    intro i j hi hj
    constructor
    · intro h; by_contra hc
      obtain ⟨h1, h2⟩ := hlt j i hj hi (by omega)
      exact h2 (hlin.2.2.1 _ _ h1 h)
    · intro h
      rcases Nat.eq_or_lt_of_le h with rfl | h
      · exact hlin.1 _
      · exact (hlt i j hi hj h).1
  have hidx : ∀ s, Posn s → ∃ i, ∃ h : i < L.length, L[i] = s :=
    fun s hs => List.getElem_of_mem ((hmem s).mpr hs)
  have hne : L ≠ [] := by
    intro h
    have := (hmem fun _ => False).mpr (fun _ h => h.elim)
    rw [h] at this; simp at this
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  refine ⟨L, hne, fun s hs => (hmem s).mp hs, fun _ x hx => ?_, fun _ => ?_, fun i hi => ?_⟩
  · obtain ⟨j, hj, he⟩ := hidx (fun _ => False) (fun _ h => h.elim)
    have h1 : WMSetLe WTLe L[0] L[j] := (hle_iff 0 j hpos hj).mpr (Nat.zero_le _)
    rw [he] at h1
    have h2 := wmSetLe_of_empty hl (fun _ h => h) L[0]
    have := hlin.2.2.1 _ _ h1 h2
    rw [this] at hx; exact hx
  · obtain ⟨j, hj, he⟩ := hidx WTDig (fun _ h => h)
    have h1 : WMSetLe WTLe L[j] L[L.length - 1] := (hle_iff j _ hj (by omega)).mpr (by omega)
    rw [he] at h1
    have h2 := wmSetLe_of_sub hl (s := L[L.length - 1]) (t := WTDig)
      (fun x hx => (hmem _).mp (List.getElem_mem _) x hx)
    have := hlin.2.2.1 _ _ h1 h2
    intro x hx; rw [← this]; exact hx
  · -- consecutive columns are immediate successors, hence increments
    have hsucc : SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl L[i])
        (Sum.inl L[i + 1]) := by
      refine ⟨(hmem _).mp (List.getElem_mem _), (hmem _).mp (List.getElem_mem _),
        (hlt i (i + 1) (by omega) hi (by omega)).1,
        fun h => (hlt i (i + 1) (by omega) hi (by omega)).2 (Sum.inl_injective h), ?_⟩
      rintro (r | y) hr h1 h2
      · obtain ⟨k, hk, rfl⟩ := hidx r hr
        have := (hle_iff _ _ (by omega) hk).mp h1
        have := (hle_iff _ _ hk hi).mp h2
        rcases Nat.eq_or_lt_of_le ‹i ≤ k› with rfl | h
        · exact Or.inl rfl
        · have : k = i + 1 := by omega
          subst this; exact Or.inr rfl
      · exact hr.elim
    exact ((succPos_iff hl _ _).mp hsucc).2.2

end Exists

end Proof
