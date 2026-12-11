import Proof.Runs

/-!
# Region equivalence

Valuations are compared on the clocks below `N`, with integer constants at most `K`: two
valuations are equivalent when they have the same domain, the same integer parts (or both exceed
`K`), the same zero fractional parts, and the same order of fractional parts among the clocks at
most `K` [Alur and Dill]. Valuations may be partial.
-/

namespace Memb

open Problem Hard

/-- Floor and fractional part from a decomposition. -/
theorem floor_fract_of_eq {a r : ℚ} {n : ℤ} (h0 : 0 ≤ r) (h1 : r < 1) (h : a = n + r) :
    ⌊a⌋ = n ∧ Int.fract a = r := by
  have hf : ⌊a⌋ = n := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  refine ⟨hf, ?_⟩
  rw [Int.fract, hf, h]; ring

/-- Comparisons with an integer are determined by the floor and whether the fractional part is
zero. -/
theorem int_lt_iff (a : ℚ) (c : ℤ) : (c : ℚ) < a ↔ c < ⌊a⌋ ∨ (c = ⌊a⌋ ∧ Int.fract a ≠ 0) := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have hf : Int.fract a = a - ⌊a⌋ := rfl
  constructor
  · intro h
    by_cases hc : c < ⌊a⌋
    · exact Or.inl hc
    · right
      have hc' : ⌊a⌋ ≤ c := not_lt.mp hc
      have : (⌊a⌋ : ℚ) ≤ c := by exact_mod_cast hc'
      have hlt : c < ⌊a⌋ + 1 := by
        have : (c : ℚ) < ⌊a⌋ + 1 := by linarith
        exact_mod_cast this
      refine ⟨by omega, ?_⟩
      rw [hf]; intro h0
      have : (c : ℚ) = ⌊a⌋ := by exact_mod_cast (show c = ⌊a⌋ by omega)
      linarith
  · rintro (h | ⟨rfl, h⟩)
    · have : ((c : ℤ) : ℚ) + 1 ≤ ⌊a⌋ := by exact_mod_cast h
      linarith
    · rw [hf] at h
      have : (⌊a⌋ : ℚ) ≠ a := fun e => h (by rw [e]; ring)
      exact lt_of_le_of_ne h1 this

theorem nat_lt_iff (a : ℚ) (c : ℕ) :
    (c : ℚ) < a ↔ (c : ℤ) < ⌊a⌋ ∨ ((c : ℤ) = ⌊a⌋ ∧ Int.fract a ≠ 0) := by
  have := int_lt_iff a c
  simpa using this

theorem int_eq_iff (a : ℚ) (c : ℤ) : a = c ↔ (⌊a⌋ = c ∧ Int.fract a = 0) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩
    have := Int.floor_add_fract a
    rw [h1, h2] at this; linarith

/-- Values compared through their floors and zero fractional parts. -/
theorem cmp_congr {a b : ℚ} (hfl : ⌊a⌋ = ⌊b⌋) (hfr : Int.fract a = 0 ↔ Int.fract b = 0)
    (c : ℤ) (op : Cmp) : op.holds a c ↔ op.holds b c := by
  have hlt : ∀ u : ℚ, u < c ↔ ¬ ((c : ℚ) < u ∨ u = c) := by
    intro u; constructor
    · intro h; rintro (h' | h') <;> linarith
    · intro h; rw [not_or] at h; exact lt_of_le_of_ne (not_lt.mp h.1) h.2
  have hgt : (c : ℚ) < a ↔ (c : ℚ) < b := by
    rw [int_lt_iff, int_lt_iff, hfl]
    exact or_congr Iff.rfl (and_congr Iff.rfl (not_congr hfr))
  have heq : a = c ↔ b = c := by rw [int_eq_iff, int_eq_iff, hfl, hfr]
  cases op <;> simp only [Cmp.holds, ge_iff_le, gt_iff_lt]
  · exact heq
  · rw [hlt, hlt, hgt, heq]
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt, hlt, hgt, heq]
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hgt, eq_comm (a := (c : ℚ)), eq_comm (a := (c : ℚ)),
      heq]
  · exact hgt

/-! ### The equivalence -/

/-- Region equivalence of valuations on the clocks below `N`, with constants at most `K`. -/
def RR (N K : ℕ) (x y : Valuation) : Prop :=
  (∀ z, z < N → ((x z).isSome ↔ (y z).isSome)) ∧
  (∀ z a b, z < N → x z = some a → y z = some b →
    (((K : ℚ) < a ↔ (K : ℚ) < b) ∧
      (a ≤ K → ⌊a⌋ = ⌊b⌋ ∧ (Int.fract a = 0 ↔ Int.fract b = 0)))) ∧
  (∀ z z' a a' b b', z < N → z' < N → x z = some a → x z' = some a' → y z = some b →
    y z' = some b' → a ≤ K → a' ≤ K → (Int.fract a ≤ Int.fract a' ↔ Int.fract b ≤ Int.fract b'))

variable {N K : ℕ}

theorem RR.symm {x y : Valuation} (h : RR N K x y) : RR N K y x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun z hz => (h1 z hz).symm, fun z a b hz ha hb => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := h2 z b a hz hb ha
    refine ⟨e1.symm, fun haK => ?_⟩
    have hbK : b ≤ K := by
      by_contra hc; exact absurd (e1.mp (not_le.mp hc)) (not_lt.mpr haK)
    obtain ⟨f1, f2⟩ := e2 hbK
    exact ⟨f1.symm, f2.symm⟩
  · intro z z' a a' b b' hz hz' ha ha' hb hb' hK hK'
    have hbK : b ≤ K := by
      by_contra hc; exact absurd ((h2 z b a hz hb ha).1.mp (not_le.mp hc)) (not_lt.mpr hK)
    have hbK' : b' ≤ K := by
      by_contra hc
      exact absurd ((h2 z' b' a' hz' hb' ha').1.mp (not_le.mp hc)) (not_lt.mpr hK')
    exact (h3 z z' b b' a a' hz hz' hb hb' ha ha' hbK hbK').symm

theorem RR.le_iff {x y : Valuation} (h : RR N K x y) {z : ℕ} {a b : ℚ} (hz : z < N)
    (ha : x z = some a) (hb : y z = some b) : a ≤ K ↔ b ≤ K := by
  have := (h.2.1 z a b hz ha hb).1
  constructor
  · intro h1; by_contra h2; exact absurd (this.mpr (not_le.mp h2)) (not_lt.mpr h1)
  · intro h1; by_contra h2; exact absurd (this.mp (not_le.mp h2)) (not_lt.mpr h1)

theorem RR.trans {x y w : Valuation} (h : RR N K x y) (h' : RR N K y w) : RR N K x w := by
  refine ⟨fun z hz => (h.1 z hz).trans (h'.1 z hz), fun z a c hz ha hc => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h.1 z hz).mp (by rw [ha]; rfl))
    obtain ⟨e1, e2⟩ := h.2.1 z a b hz ha hb
    obtain ⟨f1, f2⟩ := h'.2.1 z b c hz hb hc
    refine ⟨e1.trans f1, fun haK => ?_⟩
    have hbK := (h.le_iff hz ha hb).mp haK
    obtain ⟨g1, g2⟩ := e2 haK
    obtain ⟨k1, k2⟩ := f2 hbK
    exact ⟨g1.trans k1, g2.trans k2⟩
  · intro z z' a a' c c' hz hz' ha ha' hc hc' hK hK'
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h.1 z hz).mp (by rw [ha]; rfl))
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((h.1 z' hz').mp (by rw [ha']; rfl))
    exact (h.2.2 z z' a a' b b' hz hz' ha ha' hb hb' hK hK').trans
      (h'.2.2 z z' b b' c c' hz hz' hb hb' hc hc' ((h.le_iff hz ha hb).mp hK)
        ((h.le_iff hz' ha' hb').mp hK'))

theorem RR.refl (x : Valuation) : RR N K x x :=
  ⟨fun _ _ => Iff.rfl, fun z a b _ ha hb => by
    rw [ha] at hb; cases hb; exact ⟨Iff.rfl, fun _ => ⟨rfl, Iff.rfl⟩⟩,
    fun z z' a a' b b' _ _ ha ha' hb hb' _ _ => by
      rw [ha] at hb; rw [ha'] at hb'; cases hb; cases hb'; exact Iff.rfl⟩

/-- Equivalent valuations satisfy the same atoms with integer constants at most `K`. -/
theorem RR.atom {x y : Valuation} (h : RR N K x y) {z : ℕ} (hz : z < N) {a b : ℚ}
    (ha : x z = some a) (hb : y z = some b) (c : ℕ) (hc : c ≤ K) (op : Cmp) :
    op.holds a c ↔ op.holds b c := by
  obtain ⟨e1, e2⟩ := h.2.1 z a b hz ha hb
  by_cases haK : a ≤ K
  · obtain ⟨f1, f2⟩ := e2 haK
    have := cmp_congr f1 f2 (c : ℤ) op
    simpa using this
  · replace haK := not_le.mp haK
    have hbK := e1.mp haK
    have hca : (c : ℚ) < a := lt_of_le_of_lt (by exact_mod_cast hc) haK
    have hcb : (c : ℚ) < b := lt_of_le_of_lt (by exact_mod_cast hc) hbK
    cases op <;> simp only [Cmp.holds, ge_iff_le, gt_iff_lt] <;>
      constructor <;> intro h <;> linarith

/-- Resets preserve equivalence. -/
theorem RR.reset {x y : Valuation} (h : RR N K x y) (Z : Finset ℕ) :
    RR N K (Valuation.reset Z x) (Valuation.reset Z y) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun z hz => ?_, fun z a b hz ha hb => ?_, ?_⟩
  · simp only [Valuation.reset_apply]; split_ifs
    · simp
    · exact h1 z hz
  · simp only [Valuation.reset_apply] at ha hb
    split_ifs at ha hb with hzZ
    · cases ha; cases hb; simp
    · exact h2 z a b hz ha hb
  · intro z z' a a' b b' hz hz' ha ha' hb hb' hK hK'
    simp only [Valuation.reset_apply] at ha ha' hb hb'
    split_ifs at ha hb with hzZ <;> split_ifs at ha' hb' with hzZ'
    · cases ha; cases hb; cases ha'; cases hb'; simp
    · cases ha; cases hb; simp [Int.fract_nonneg]
    · cases ha'; cases hb'
      simp only [Int.fract_zero]
      have hf1 : Int.fract a ≤ 0 ↔ Int.fract a = 0 :=
        ⟨fun h => le_antisymm h (Int.fract_nonneg a), fun h => h.le⟩
      have hf2 : Int.fract b ≤ 0 ↔ Int.fract b = 0 :=
        ⟨fun h => le_antisymm h (Int.fract_nonneg b), fun h => h.le⟩
      rw [hf1, hf2]
      exact (h2 z a b hz ha hb).2 hK |>.2
    · exact h3 z z' a a' b b' hz hz' ha ha' hb hb' hK hK'

/-! ### Time elapse -/

/-- The fractional part after a delay whose fractional part is `1 - g`. -/
def nf (g u : ℚ) : ℚ := if u < g then u + (1 - g) else u + (1 - g) - 1

theorem elapse_val (a t g : ℚ) (hg0 : 0 < g) (hg1 : g ≤ 1) (hft : Int.fract t = 1 - g) :
    ⌊a + t⌋ = ⌊a⌋ + ⌊t⌋ + (if Int.fract a < g then 0 else 1) ∧
      Int.fract (a + t) = nf g (Int.fract a) := by
  have ha := Int.floor_add_fract a
  have ht := Int.floor_add_fract t
  have hu0 := Int.fract_nonneg a
  have hu1 := Int.fract_lt_one a
  apply floor_fract_of_eq
  · unfold nf; split_ifs <;> linarith
  · unfold nf; split_ifs <;> linarith
  · unfold nf; split_ifs <;> push_cast <;> linarith

/-- **Interpolation**: a cut `g` among the values `u` is matched by a cut `g'` among the values
`v` in the same order. -/
theorem interp {ι : Type} (S : Finset ι) (u v : ι → ℚ) (M : ℕ) (hM : 0 < M)
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i < 1) (hv : ∀ i ∈ S, 0 ≤ v i ∧ v i < 1)
    (hord : ∀ i ∈ S, ∀ j ∈ S, u i ≤ u j ↔ v i ≤ v j) (hz : ∀ i ∈ S, u i = 0 ↔ v i = 0)
    (g : ℚ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    ∃ g' : ℚ, 0 < g' ∧ g' ≤ 1 ∧ (g = 1 ↔ g' = 1) ∧
      (∀ i ∈ S, (u i < g ↔ v i < g') ∧ (u i = g ↔ v i = g')) ∧
      ((∀ i ∈ S, ∃ m : ℤ, v i = m / M) → ∃ m : ℤ, g' = m / (2 * M)) := by
  classical
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  by_cases hg : g = 1
  · subst hg
    refine ⟨1, one_pos, le_rfl, Iff.rfl, fun i hi => ?_, fun _ => ⟨2 * M, ?_⟩⟩
    · have h1 := (hv i hi).2
      have h2 := (hu i hi).2
      exact ⟨⟨fun _ => h1, fun _ => h2⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · push_cast; field_simp
  have hg1' : g < 1 := lt_of_le_of_ne hg1 hg
  by_cases hE : ∃ i ∈ S, u i = g
  · obtain ⟨i₀, hi₀, hui₀⟩ := hE
    have hv0 : v i₀ ≠ 0 := fun h => by
      have := (hz i₀ hi₀).mpr h; rw [hui₀] at this; linarith
    have hvpos : 0 < v i₀ := lt_of_le_of_ne (hv i₀ hi₀).1 (Ne.symm hv0)
    refine ⟨v i₀, hvpos, (hv i₀ hi₀).2.le, ⟨fun h => absurd h hg, fun h => absurd h
      (ne_of_lt (hv i₀ hi₀).2)⟩, fun i hi => ⟨?_, ?_⟩, fun hgrid => ?_⟩
    · rw [← hui₀, ← not_le, ← not_le, hord i₀ hi₀ i hi]
    · rw [← hui₀, le_antisymm_iff, le_antisymm_iff, hord i hi i₀ hi₀, hord i₀ hi₀ i hi]
    · obtain ⟨m, hm⟩ := hgrid i₀ hi₀
      refine ⟨2 * m, ?_⟩
      rw [hm]; push_cast; field_simp
  · push Not at hE
    let L : Finset ℚ := insert 0 ((S.filter (fun i => u i < g)).image v)
    let H : Finset ℚ := insert 1 ((S.filter (fun i => g < u i)).image v)
    have hL : L.Nonempty := Finset.insert_nonempty _ _
    have hH : H.Nonempty := Finset.insert_nonempty _ _
    have hLH : ∀ l ∈ L, ∀ h ∈ H, l < h := by
      intro l hl h hh
      simp only [L, H, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hl hh
      rcases hl with rfl | ⟨i, ⟨hi, hui⟩, rfl⟩ <;> rcases hh with rfl | ⟨j, ⟨hj, huj⟩, rfl⟩
      · norm_num
      · have : v j ≠ 0 := fun h => by have := (hz j hj).mpr h; linarith
        exact lt_of_le_of_ne (hv j hj).1 (Ne.symm this)
      · exact (hv i hi).2
      · have := (hord j hj i hi).not.mp (by rw [not_le]; linarith)
        exact not_le.mp this
    set lo := L.max' hL
    set hi := H.min' hH
    have hlo : lo ∈ L := L.max'_mem hL
    have hhi : hi ∈ H := H.min'_mem hH
    have hlohi : lo < hi := hLH lo hlo hi hhi
    have hlo0 : 0 ≤ lo := L.le_max' 0 (Finset.mem_insert_self _ _)
    have hhi1 : hi ≤ 1 := H.min'_le 1 (Finset.mem_insert_self _ _)
    refine ⟨(lo + hi) / 2, by linarith, by linarith, ⟨fun h => absurd h hg, fun h => by
      linarith⟩, fun i hi' => ?_, fun hgrid => ?_⟩
    · rcases lt_trichotomy (u i) g with h | h | h
      · have : v i ≤ lo := L.le_max' _ (by
          simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
          exact Or.inr ⟨i, ⟨hi', h⟩, rfl⟩)
        exact ⟨⟨fun _ => by linarith, fun _ => h⟩, ⟨fun e => absurd e (ne_of_lt h),
          fun e => by linarith⟩⟩
      · exact absurd h (hE i hi')
      · have : hi ≤ v i := H.min'_le _ (by
          simp only [H, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
          exact Or.inr ⟨i, ⟨hi', h⟩, rfl⟩)
        exact ⟨⟨fun e => absurd e (not_lt.mpr h.le), fun e => by linarith⟩,
          ⟨fun e => absurd e (ne_of_gt h), fun e => by linarith⟩⟩
    · have hgL : ∀ l ∈ L, ∃ m : ℤ, l = m / M := by
        intro l hl
        simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hl
        rcases hl with rfl | ⟨i, ⟨hi, -⟩, rfl⟩
        · exact ⟨0, by simp⟩
        · exact hgrid i hi
      have hgH : ∀ h ∈ H, ∃ m : ℤ, h = m / M := by
        intro h hh
        simp only [H, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hh
        rcases hh with rfl | ⟨i, ⟨hi, -⟩, rfl⟩
        · exact ⟨M, by field_simp; push_cast; ring⟩
        · exact hgrid i hi
      obtain ⟨m₁, hm₁⟩ := hgL lo hlo
      obtain ⟨m₂, hm₂⟩ := hgH hi hhi
      refine ⟨m₁ + m₂, ?_⟩
      rw [hm₁, hm₂]; push_cast; field_simp

theorem nf_zero_iff {g u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    nf g u = 0 ↔ (u = 0 ∧ g = 1) ∨ u = g := by
  unfold nf
  split_ifs with h
  · constructor
    · intro e; left; constructor <;> linarith
    · rintro (⟨rfl, rfl⟩ | rfl) <;> [ring; exact absurd h (lt_irrefl _)]
  · constructor
    · intro e; right; linarith
    · rintro (⟨rfl, rfl⟩ | rfl)
      · exact absurd hg0 (by linarith)
      · ring

theorem nf_le_iff {g u u' : ℚ} (hu0 : 0 ≤ u) (hu0' : 0 ≤ u') (hu1 : u < 1) (hu1' : u' < 1) :
    nf g u ≤ nf g u' ↔ (u < g ∧ u' < g ∧ u ≤ u') ∨ (g ≤ u ∧ g ≤ u' ∧ u ≤ u') ∨
      (g ≤ u ∧ u' < g) := by
  unfold nf
  by_cases h : u < g <;> by_cases h' : u' < g
  · rw [if_pos h, if_pos h']
    constructor
    · intro e; exact Or.inl ⟨h, h', by linarith⟩
    · rintro (⟨-, -, e⟩ | ⟨e1, -, -⟩ | ⟨e1, -⟩)
      · linarith
      · exact absurd h (not_lt.mpr e1)
      · exact absurd h (not_lt.mpr e1)
  · rw [if_pos h, if_neg h']
    constructor
    · intro e; exfalso; linarith
    · rintro (⟨-, e1, -⟩ | ⟨e1, -, -⟩ | ⟨e1, -⟩)
      · exact absurd e1 h'
      · exact absurd h (not_lt.mpr e1)
      · exact absurd h (not_lt.mpr e1)
  · rw [if_neg h, if_pos h']
    constructor
    · intro _; exact Or.inr (Or.inr ⟨not_lt.mp h, h'⟩)
    · intro _; linarith
  · rw [if_neg h, if_neg h']
    constructor
    · intro e; exact Or.inr (Or.inl ⟨not_lt.mp h, not_lt.mp h', by linarith⟩)
    · rintro (⟨e1, -, -⟩ | ⟨-, -, e⟩ | ⟨-, e1⟩)
      · exact absurd e1 h
      · linarith
      · exact absurd e1 h'

def NonNeg (x : Valuation) : Prop := ∀ z a, x z = some a → 0 ≤ a

def GridV (M : ℕ) (y : Valuation) : Prop := ∀ z a, y z = some a → ∃ m : ℤ, a = m / M

theorem add_eq_some {x : Valuation} {t c : ℚ} {z : ℕ} :
    x.add t z = some c ↔ ∃ a, x z = some a ∧ c = a + t := by
  simp only [Valuation.add_apply, Option.map_eq_some_iff]
  exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩⟩

theorem isSome_add {x : Valuation} {t : ℚ} {z : ℕ} : (x.add t z).isSome = (x z).isSome := by
  simp [Valuation.add_apply]

theorem fract_grid {M : ℕ} (hM : 0 < M) (m : ℤ) : ∃ m' : ℤ, Int.fract ((m : ℚ) / M) = m' / M := by
  refine ⟨m - M * ⌊(m : ℚ) / M⌋, ?_⟩
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Int.fract]; push_cast; field_simp

/-- **Time elapse**: a delay from one valuation is matched by a delay from an equivalent one,
positive when it is positive, at most `K + 2`, and on the half grid when the second valuation is on
the grid. -/
theorem RR.elapse {x y : Valuation} (h : RR N K x y) (hx : NonNeg x) (hy : NonNeg y) (t : ℚ)
    (ht : 0 ≤ t) :
    ∃ t' : ℚ, 0 ≤ t' ∧ (0 < t → 0 < t') ∧ t' ≤ K + 2 ∧ RR N K (x.add t) (y.add t') ∧
      (GridV (N + 1) y → ∃ m : ℤ, t' = m / (2 * (N + 1 : ℕ))) := by
  classical
  have hNq : (0 : ℚ) < ((N + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos N
  by_cases hbig : (K : ℚ) + 1 < t
  · refine ⟨(K : ℚ) + 2, by positivity, fun _ => by positivity, le_rfl, ⟨fun z hz => ?_, ?_, ?_⟩,
      fun _ => ⟨2 * (N + 1) * (K + 2), ?_⟩⟩
    · rw [isSome_add, isSome_add]; exact h.1 z hz
    · intro z a b hz ha hb
      obtain ⟨a₀, ha₀, rfl⟩ := add_eq_some.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := add_eq_some.mp hb
      have := hx z a₀ ha₀
      have := hy z b₀ hb₀
      exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, fun e => by linarith⟩
    · intro z z' a a' b b' _ _ ha _ _ _ hK _
      obtain ⟨a₀, ha₀, rfl⟩ := add_eq_some.mp ha
      have := hx z a₀ ha₀
      linarith
    · push_cast; field_simp
  · replace hbig := not_lt.mp hbig
    -- the clocks at most `K`
    let S := (Finset.range N).filter (fun z => ∃ a, x z = some a ∧ a ≤ K)
    let u : ℕ → ℚ := fun z => Int.fract ((x z).getD 0)
    let v : ℕ → ℚ := fun z => Int.fract ((y z).getD 0)
    have hmemS : ∀ z, z ∈ S ↔ z < N ∧ ∃ a, x z = some a ∧ a ≤ K := by
      intro z; simp [S]
    have hyS : ∀ z ∈ S, ∃ a b, x z = some a ∧ y z = some b ∧ a ≤ K ∧ b ≤ K ∧
        u z = Int.fract a ∧ v z = Int.fract b := by
      intro z hz
      obtain ⟨hzN, a, ha, haK⟩ := (hmemS z).mp hz
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h.1 z hzN).mp (by rw [ha]; rfl))
      exact ⟨a, b, ha, hb, haK, (h.le_iff hzN ha hb).mp haK, by simp [u, ha], by simp [v, hb]⟩
    have hord : ∀ i ∈ S, ∀ j ∈ S, u i ≤ u j ↔ v i ≤ v j := by
      intro i hi j hj
      obtain ⟨a, b, ha, hb, haK, -, hu, hv⟩ := hyS i hi
      obtain ⟨a', b', ha', hb', haK', -, hu', hv'⟩ := hyS j hj
      rw [hu, hv, hu', hv']
      exact h.2.2 i j a a' b b' ((hmemS i).mp hi).1 ((hmemS j).mp hj).1 ha ha' hb hb' haK haK'
    have hz : ∀ i ∈ S, u i = 0 ↔ v i = 0 := by
      intro i hi
      obtain ⟨a, b, ha, hb, haK, -, hu, hv⟩ := hyS i hi
      rw [hu, hv]
      exact ((h.2.1 i a b ((hmemS i).mp hi).1 ha hb).2 haK).2
    have hg0 : 0 < 1 - Int.fract t := by linarith [Int.fract_lt_one t]
    have hg1 : 1 - Int.fract t ≤ 1 := by linarith [Int.fract_nonneg t]
    obtain ⟨g', hg'0, hg'1, hgg', hcls, hgrid⟩ := interp S u v (N + 1) (Nat.succ_pos N)
      (fun i _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
      (fun i _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) hord hz _ hg0 hg1
    set g := 1 - Int.fract t with hgdef
    have hft : Int.fract t = 1 - g := by rw [hgdef]; ring
    have hfl0 : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht
    set t' : ℚ := ⌊t⌋ + (1 - g') with ht'def
    have hft' : Int.fract t' = 1 - g' ∧ ⌊t'⌋ = ⌊t⌋ := by
      by_cases e : g' = 1
      · have := (floor_fract_of_eq (a := t') (n := ⌊t⌋) (r := 0) le_rfl one_pos
          (by rw [ht'def, e]; ring))
        rw [e]; exact ⟨by rw [this.2]; ring, this.1⟩
      · have hlt : g' < 1 := lt_of_le_of_ne hg'1 e
        have := floor_fract_of_eq (a := t') (n := ⌊t⌋) (r := 1 - g') (by linarith)
          (by linarith) rfl
        exact ⟨this.2, this.1⟩
    have hfloor_t := Int.floor_le t
    refine ⟨t', ?_, fun htpos => ?_, ?_, ⟨fun z hz => ?_, ?_, ?_⟩, fun hG => ?_⟩
    · have : (0 : ℚ) ≤ ⌊t⌋ := by exact_mod_cast hfl0
      rw [ht'def]; linarith
    · by_cases hfl : (1 : ℤ) ≤ ⌊t⌋
      · have : (1 : ℚ) ≤ ⌊t⌋ := by exact_mod_cast hfl
        rw [ht'def]; linarith
      · have hfl' : ⌊t⌋ = 0 := by omega
        have hfr : Int.fract t = t := by rw [Int.fract, hfl']; simp
        have hg1' : g ≠ 1 := by rw [hgdef, hfr]; intro e; linarith
        have : g' ≠ 1 := fun e => hg1' (hgg'.mpr e)
        have : g' < 1 := lt_of_le_of_ne hg'1 this
        rw [ht'def, hfl']; push_cast; linarith
    · have : (⌊t⌋ : ℚ) ≤ K + 1 := by linarith
      rw [ht'def]; linarith
    · rw [isSome_add, isSome_add]; exact h.1 z hz
    · intro z a b hzN ha hb
      obtain ⟨a₀, ha₀, rfl⟩ := add_eq_some.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := add_eq_some.mp hb
      by_cases haK : a₀ ≤ K
      · have hzS : z ∈ S := (hmemS z).mpr ⟨hzN, a₀, ha₀, haK⟩
        have hbK := (h.le_iff hzN ha₀ hb₀).mp haK
        obtain ⟨hfl, hfr⟩ := (h.2.1 z a₀ b₀ hzN ha₀ hb₀).2 haK
        have hu : u z = Int.fract a₀ := by simp [u, ha₀]
        have hv : v z = Int.fract b₀ := by simp [v, hb₀]
        obtain ⟨hc1, hc2⟩ := hcls z hzS
        rw [hu, hv] at hc1 hc2
        obtain ⟨ea1, ea2⟩ := elapse_val a₀ t g hg0 hg1 hft
        obtain ⟨eb1, eb2⟩ := elapse_val b₀ t' g' hg'0 hg'1 hft'.1
        have hfloor : ⌊a₀ + t⌋ = ⌊b₀ + t'⌋ := by
          rw [ea1, eb1, hfl, hft'.2]
          by_cases e : Int.fract a₀ < g
          · rw [if_pos e, if_pos (hc1.mp e)]
          · rw [if_neg e, if_neg (fun e' => e (hc1.mpr e'))]
        have hzero : Int.fract (a₀ + t) = 0 ↔ Int.fract (b₀ + t') = 0 := by
          rw [ea2, eb2, nf_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _) hg0 hg1,
            nf_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _) hg'0 hg'1, hfr, hgg', hc2]
        refine ⟨?_, fun _ => ⟨hfloor, hzero⟩⟩
        rw [nat_lt_iff (a₀ + t) K, nat_lt_iff (b₀ + t') K, hfloor]
        exact or_congr Iff.rfl (and_congr Iff.rfl (not_congr hzero))
      · replace haK := not_le.mp haK
        have hbK := (h.2.1 z a₀ b₀ hzN ha₀ hb₀).1.mp haK
        have : (0 : ℚ) ≤ t' := by
          have : (0 : ℚ) ≤ ⌊t⌋ := by exact_mod_cast hfl0
          rw [ht'def]; linarith
        exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, fun e => by linarith⟩
    · intro z z' a a' b b' hzN hzN' ha ha' hb hb' hK hK'
      obtain ⟨a₀, ha₀, rfl⟩ := add_eq_some.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := add_eq_some.mp hb
      obtain ⟨a₀', ha₀', rfl⟩ := add_eq_some.mp ha'
      obtain ⟨b₀', hb₀', rfl⟩ := add_eq_some.mp hb'
      have haK : a₀ ≤ K := by linarith
      have haK' : a₀' ≤ K := by linarith
      have hzS : z ∈ S := (hmemS z).mpr ⟨hzN, a₀, ha₀, haK⟩
      have hzS' : z' ∈ S := (hmemS z').mpr ⟨hzN', a₀', ha₀', haK'⟩
      have hu : u z = Int.fract a₀ := by simp [u, ha₀]
      have hv : v z = Int.fract b₀ := by simp [v, hb₀]
      have hu' : u z' = Int.fract a₀' := by simp [u, ha₀']
      have hv' : v z' = Int.fract b₀' := by simp [v, hb₀']
      have hc := (hcls z hzS).1
      have hc' := (hcls z' hzS').1
      have ho := hord z hzS z' hzS'
      rw [hu, hv] at hc
      rw [hu', hv'] at hc'
      rw [hu, hv, hu', hv'] at ho
      rw [(elapse_val a₀ t g hg0 hg1 hft).2, (elapse_val b₀ t' g' hg'0 hg'1 hft'.1).2,
        (elapse_val a₀' t g hg0 hg1 hft).2, (elapse_val b₀' t' g' hg'0 hg'1 hft'.1).2,
        nf_le_iff (Int.fract_nonneg _) (Int.fract_nonneg _) (Int.fract_lt_one _)
          (Int.fract_lt_one _),
        nf_le_iff (Int.fract_nonneg _) (Int.fract_nonneg _) (Int.fract_lt_one _)
          (Int.fract_lt_one _)]
      have e4 : g ≤ Int.fract a₀ ↔ g' ≤ Int.fract b₀ := by rw [← not_lt, ← not_lt, hc]
      have e5 : g ≤ Int.fract a₀' ↔ g' ≤ Int.fract b₀' := by rw [← not_lt, ← not_lt, hc']
      rw [e4, e5, hc, hc', ho]
    · obtain ⟨m, hm⟩ := hgrid (fun i hi => by
        obtain ⟨a, b, -, hb, -, -, -, hv⟩ := hyS i hi
        obtain ⟨m, rfl⟩ := hG i b hb
        rw [hv]; exact fract_grid (Nat.succ_pos N) m)
      refine ⟨2 * (N + 1) * (⌊t⌋ + 1) - m, ?_⟩
      rw [ht'def, hm]; push_cast; field_simp; ring

/-! ### Canonical representatives -/

/-- The fractional parts of the clocks at most `K`, and `0`. -/
def fracSet (N K : ℕ) (x : Valuation) : Finset ℚ :=
  insert 0 (((Finset.range N).filter (fun z => ∃ a, x z = some a ∧ a ≤ K)).image
    (fun z => Int.fract ((x z).getD 0)))

/-- The rank of a fractional part among those of the clocks. -/
def rank (N K : ℕ) (x : Valuation) (a : ℚ) : ℕ :=
  ((fracSet N K x).filter (· < Int.fract a)).card

/-- The canonical value of a clock. -/
def canonVal (N K : ℕ) (x : Valuation) (a : ℚ) : ℚ :=
  if (K : ℚ) < a then K + 1 else ⌊a⌋ + (rank N K x a : ℚ) / (N + 1)

/-- The canonical representative of a valuation, on the clocks below `N`. -/
def canonV (N K : ℕ) (x : Valuation) : Valuation :=
  fun z => if z < N then (x z).map (canonVal N K x) else none

theorem mem_fracSet {x : Valuation} {z : ℕ} {a : ℚ} (hz : z < N) (ha : x z = some a)
    (haK : a ≤ K) : Int.fract a ∈ fracSet N K x := by
  simp only [fracSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact Or.inr ⟨z, ⟨hz, a, ha, haK⟩, by simp [ha]⟩

theorem card_fracSet_le (x : Valuation) : (fracSet N K x).card ≤ N + 1 := by
  unfold fracSet
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine Finset.card_image_le.trans ?_
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem rank_le {x : Valuation} {z : ℕ} {a : ℚ} (hz : z < N) (ha : x z = some a)
    (haK : a ≤ K) : rank N K x a ≤ N := by
  unfold rank
  have hmem := mem_fracSet hz ha haK
  have : ((fracSet N K x).filter (· < Int.fract a)).card < (fracSet N K x).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr
      ⟨Int.fract a, hmem, by simp⟩
  have := card_fracSet_le (N := N) (K := K) x
  omega

theorem fracSet_bounds {x : Valuation} {w : ℚ} (hw : w ∈ fracSet N K x) : 0 ≤ w ∧ w < 1 := by
  simp only [fracSet, Finset.mem_insert, Finset.mem_image] at hw
  rcases hw with rfl | ⟨z, -, rfl⟩
  · norm_num
  · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem rank_zero_iff (x : Valuation) (a : ℚ) : rank N K x a = 0 ↔ Int.fract a = 0 := by
  unfold rank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    have := h (Finset.mem_insert_self 0 _)
    exact le_antisymm (not_lt.mp this) (Int.fract_nonneg a)
  · intro h w hw; rw [h]; exact not_lt.mpr (fracSet_bounds hw).1

theorem rank_le_iff {x : Valuation} {z z' : ℕ} {a a' : ℚ} (hz : z < N) (hz' : z' < N)
    (ha : x z = some a) (ha' : x z' = some a') (haK : a ≤ K) (haK' : a' ≤ K) :
    rank N K x a ≤ rank N K x a' ↔ Int.fract a ≤ Int.fract a' := by
  unfold rank
  constructor
  · intro h
    by_contra hc
    replace hc := not_le.mp hc
    have : ((fracSet N K x).filter (· < Int.fract a')).card <
        ((fracSet N K x).filter (· < Int.fract a)).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_of_subset (fun w hw => ?_) |>.mpr
        ⟨Int.fract a', ?_, by simp⟩
      · simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans hc⟩
      · simp only [Finset.mem_filter]; exact ⟨mem_fracSet hz' ha' haK', hc⟩
    omega
  · intro h
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, lt_of_lt_of_le hw.2 h⟩

theorem canonVal_low {x : Valuation} {z : ℕ} {a : ℚ} (hz : z < N) (ha : x z = some a)
    (haK : a ≤ K) : ⌊canonVal N K x a⌋ = ⌊a⌋ ∧
      Int.fract (canonVal N K x a) = (rank N K x a : ℚ) / (N + 1) := by
  have hr := rank_le (K := K) hz ha haK
  have hN : (0 : ℚ) < N + 1 := by positivity
  have hr' : (rank N K x a : ℚ) / (N + 1) < 1 := by
    rw [div_lt_one hN]; exact_mod_cast Nat.lt_succ_of_le hr
  unfold canonVal
  rw [if_neg (not_lt.mpr haK)]
  exact floor_fract_of_eq (by positivity) hr' rfl

theorem RR_canon (x : Valuation) : RR N K x (canonV N K x) := by
  have hN : (0 : ℚ) < N + 1 := by positivity
  refine ⟨fun z hz => by simp [canonV, hz], fun z a c hz ha hc => ?_, ?_⟩
  · simp only [canonV, hz, if_true, ha, Option.map_some, Option.some.injEq] at hc
    subst hc
    by_cases haK : (K : ℚ) < a
    · simp only [canonVal, if_pos haK]
      exact ⟨⟨fun _ => by linarith, fun _ => haK⟩, fun h => absurd haK (not_lt.mpr h)⟩
    · replace haK := not_lt.mp haK
      obtain ⟨h1, h2⟩ := canonVal_low hz ha haK
      refine ⟨⟨fun h => absurd h (not_lt.mpr haK), fun h => ?_⟩, fun _ => ⟨h1.symm, ?_⟩⟩
      · exfalso
        rw [nat_lt_iff, h1, h2] at h
        rw [← not_lt] at haK
        apply haK
        rw [nat_lt_iff]
        rcases h with h | ⟨h, h'⟩
        · exact Or.inl h
        · refine Or.inr ⟨h, fun e => h' ?_⟩
          rw [(rank_zero_iff x a).mpr e]; simp
      · rw [h2, div_eq_zero_iff, Nat.cast_eq_zero, rank_zero_iff]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · exact absurd h hN.ne'
  · intro z z' a a' c c' hz hz' ha ha' hc hc' haK haK'
    simp only [canonV, hz, hz', if_true, ha, ha', Option.map_some, Option.some.injEq] at hc hc'
    subst hc hc'
    rw [(canonVal_low hz ha haK).2, (canonVal_low hz' ha' haK').2,
      div_le_div_iff_of_pos_right hN, Nat.cast_le, rank_le_iff hz hz' ha ha' haK haK']

theorem canon_nonneg {x : Valuation} (hx : NonNeg x) : NonNeg (canonV N K x) := by
  intro z c hc
  simp only [canonV] at hc
  split_ifs at hc with hz
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
  unfold canonVal
  split_ifs
  · positivity
  · have := hx z a ha
    have : (0 : ℤ) ≤ ⌊a⌋ := Int.floor_nonneg.mpr this
    have : (0 : ℚ) ≤ ⌊a⌋ := by exact_mod_cast this
    positivity

/-- Canonical values are naturals over `N + 1`, at most `(K + 1) (N + 1)` of them. -/
theorem canon_grid {x : Valuation} (hx : NonNeg x) {z : ℕ} {c : ℚ}
    (hc : canonV N K x z = some c) :
    ∃ m : ℕ, c = m / (N + 1) ∧ m ≤ (K + 1) * (N + 1) := by
  have hN : (0 : ℚ) < N + 1 := by positivity
  simp only [canonV] at hc
  split_ifs at hc with hz
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
  unfold canonVal
  split_ifs with haK
  · refine ⟨(K + 1) * (N + 1), ?_, le_rfl⟩
    push_cast; field_simp
  · replace haK := not_lt.mp haK
    have h0 : (0 : ℤ) ≤ ⌊a⌋ := Int.floor_nonneg.mpr (hx z a ha)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    have hnK : n ≤ K := by
      have : (⌊a⌋ : ℚ) ≤ K := (Int.floor_le a).trans haK
      rw [hn] at this; exact_mod_cast this
    have hr := rank_le (K := K) hz ha haK
    refine ⟨n * (N + 1) + rank N K x a, ?_, ?_⟩
    · rw [hn]; push_cast; field_simp
    · have : n * (N + 1) + rank N K x a ≤ K * (N + 1) + N := by
        have := Nat.mul_le_mul_right (N + 1) hnK
        omega
      nlinarith

end Memb
