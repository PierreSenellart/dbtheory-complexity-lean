import Proof.Dist

/-! # The ultrametric, its balls and its tree (pure layer) -/

namespace ProofBall
open ProofDist Problem

theorem lcpLen_comm (x y : List Bool) : lcpLen x y = lcpLen y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      simp only [lcpLen, ih y]
      by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]

theorem lcp_min (x y z : List Bool) : min (lcpLen x y) (lcpLen y z) ≤ lcpLen x z := by
  induction x generalizing y z with
  | nil => cases y <;> simp [lcpLen]
  | cons a x ih =>
    cases y with
    | nil => simp [lcpLen]
    | cons b y =>
      cases z with
      | nil => cases y <;> simp [lcpLen] <;> split <;> simp
      | cons c z =>
        simp only [lcpLen]
        by_cases hab : a = b
        · subst hab
          by_cases hac : a = c
          · subst hac; simp only [if_true]; have := ih y z; omega
          · simp [hac]
        · simp [hab]

theorem take_lcp (x y : List Bool) : x.take (lcpLen x y) = y.take (lcpLen x y) := by
  induction x generalizing y with
  | nil => simp [lcpLen]
  | cons a x ih =>
    cases y with
    | nil => simp [lcpLen]
    | cons b y =>
      simp only [lcpLen]
      by_cases h : a = b
      · subst h; simp [ih y]
      · simp [h]

theorem le_lcp_of_take (x y : List Bool) (m : ℕ) (hx : m ≤ x.length) (hy : m ≤ y.length)
    (h : x.take m = y.take m) : m ≤ lcpLen x y := by
  induction x generalizing y m with
  | nil => simp at hx; omega
  | cons a x ih =>
    cases y with
    | nil => simp at hy; omega
    | cons b y =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [List.take_succ_cons, List.cons.injEq] at h
        simp only [lcpLen, h.1, if_true]
        have := ih y m (by simpa using hx) (by simpa using hy) h.2
        omega

theorem lcpLen_le (x y : List Bool) : lcpLen x y ≤ x.length := by
  induction x generalizing y with
  | nil => simp [lcpLen]
  | cons a x ih =>
    cases y with
    | nil => simp [lcpLen]
    | cons b y => simp only [lcpLen]; split <;> simp [ih y]

theorem le_lcp_iff (x y : List Bool) (m : ℕ) (hx : m ≤ x.length) (hy : m ≤ y.length) :
    m ≤ lcpLen x y ↔ x.take m <+: y := by
  rw [List.prefix_iff_eq_take, List.length_take, Nat.min_eq_left hx]
  constructor
  · intro h
    have := take_lcp x y
    have h1 := congrArg (List.take m) this
    rwa [List.take_take, List.take_take, Nat.min_eq_left h] at h1
  · intro h; exact le_lcp_of_take x y m hx hy h

theorem lcpLen_eq_of_ne (x y : List Bool) (hl : x.length = y.length) (h : x ≠ y) :
    lcpLen x y < x.length := by
  rcases Nat.lt_or_ge (lcpLen x y) x.length with h' | h'
  · exact h'
  · exfalso
    have := take_lcp x y
    rw [Nat.le_antisymm (lcpLen_le x y) h', List.take_length, hl, List.take_length] at this
    exact h this

theorem u_eq (a b : List Bool) :
    u a b = if a = b then 0 else ((4 : ℚ≥0) ^ lcpLen a.reverse b.reverse)⁻¹ := rfl

theorem inv_pow_le_iff (k m : ℕ) :
    ((4 : ℚ≥0) ^ k)⁻¹ ≤ ((4 : ℚ≥0) ^ m)⁻¹ ↔ m ≤ k := by
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_iff_right₀ (by norm_num)

theorem u_ultrametric : IsUltrametricOn Set.univ u := by
  have hstrong : ∀ a b c : List Bool, u a c ≤ max (u a b) (u b c) := by
    intro a b c
    by_cases hac : a = c
    · simp [u, hac]
    by_cases hab : a = b
    · subst hab; exact le_max_right _ _
    by_cases hbc : b = c
    · subst hbc; exact le_max_left _ _
    simp only [u, hac, hab, hbc, if_false]
    have := lcp_min a.reverse b.reverse c.reverse
    rcases le_total (lcpLen a.reverse b.reverse) (lcpLen b.reverse c.reverse) with h | h
    · exact le_max_of_le_left ((inv_pow_le_iff _ _).2 (by omega))
    · exact le_max_of_le_right ((inv_pow_le_iff _ _).2 (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a _ b _
    by_cases h : a = b <;> simp [u, h]
  · intro a _ b _
    by_cases h : a = b
    · subst h; rfl
    · simp [u, h, Ne.symm h, lcpLen_comm]
  · intro a _ b _ c _
    exact (hstrong a b c).trans (max_le_add_of_nonneg (by positivity) (by positivity))
  · intro a _ b _ c _; exact hstrong a b c

/-! ### Cylinders -/

open Classical in
noncomputable def cyl (S : Finset (List Bool)) (δ : List Bool) : Finset (List Bool) :=
  S.filter (fun e => δ <+: e.reverse)

theorem mem_cyl {S : Finset (List Bool)} {δ e : List Bool} :
    e ∈ cyl S δ ↔ e ∈ S ∧ δ <+: e.reverse := by
  classical
  simp [cyl]

/-- All words of `S` have length `L`. -/
def Uniform (S : Finset (List Bool)) (L : ℕ) : Prop := ∀ e ∈ S, e.length = L

theorem ball_eq_cyl {S : Finset (List Bool)} {L : ℕ} (hS : Uniform S L) {a : List Bool}
    (ha : a ∈ S) (m : ℕ) (hm : m ≤ L) :
    ball u S a ((4 : ℚ≥0) ^ m)⁻¹ = cyl S (a.reverse.take m) := by
  ext b
  simp only [ball, Finset.mem_filter, mem_cyl]
  refine and_congr_right fun hb => ?_
  have hla : a.reverse.length = L := by simp [hS a ha]
  have hlb : b.reverse.length = L := by simp [hS b hb]
  by_cases hab : a = b
  · subst hab; simp [u, List.take_prefix]
  · simp only [u, hab, if_false, inv_pow_le_iff]
    exact le_lcp_iff _ _ _ (by omega) (by omega)

theorem isBall_iff {S : Finset (List Bool)} {L : ℕ} (hS : Uniform S L) (B : Finset (List Bool)) :
    IsBall u S B ↔ ∃ a ∈ S, ∃ m ≤ L, B = cyl S (a.reverse.take m) := by
  constructor
  · rintro ⟨a, ha, r, rfl⟩
    classical
    have hex : ∃ k, ((4 : ℚ≥0) ^ k)⁻¹ ≤ r ∨ L ≤ k := ⟨L, Or.inr le_rfl⟩
    set m := Nat.find hex with hmdef
    have hmL : m ≤ L := Nat.find_min' hex (Or.inr le_rfl)
    refine ⟨a, ha, m, hmL, ?_⟩
    ext b
    simp only [ball, Finset.mem_filter, mem_cyl]
    refine and_congr_right fun hb => ?_
    have hla : a.reverse.length = L := by simp [hS a ha]
    have hlb : b.reverse.length = L := by simp [hS b hb]
    by_cases hab : a = b
    · subst hab; simp [u, List.take_prefix]
    · simp only [u, hab, if_false]
      rw [← le_lcp_iff _ _ _ (by omega) (by omega)]
      have hlt : lcpLen a.reverse b.reverse < L := by
        have := lcpLen_eq_of_ne a.reverse b.reverse (by omega)
          (fun h => hab (List.reverse_injective h))
        omega
      constructor
      · intro h
        exact Nat.find_min' hex (Or.inl h)
      · intro h
        rcases Nat.find_spec hex with h' | h'
        · exact ((inv_pow_le_iff _ _).2 h).trans h'
        · omega
  · rintro ⟨a, ha, m, hm, rfl⟩
    exact ⟨a, ha, _, (ball_eq_cyl hS ha m hm).symm⟩

theorem cyl_isBall {S : Finset (List Bool)} {L : ℕ} (hS : Uniform S L) {δ : List Bool}
    (hne : (cyl S δ).Nonempty) : IsBall u S (cyl S δ) := by
  obtain ⟨a, ha⟩ := hne
  rw [mem_cyl] at ha
  have hlen : δ.length ≤ L := by
    have := ha.2.length_le; simp [hS a ha.1] at this; exact this
  rw [isBall_iff hS]
  refine ⟨a, ha.1, δ.length, hlen, ?_⟩
  conv_lhs => rw [List.prefix_iff_eq_take.1 ha.2]

theorem cyl_mono {S : Finset (List Bool)} {δ δ' : List Bool} (h : δ <+: δ') :
    cyl S δ' ⊆ cyl S δ := by
  intro e he
  rw [mem_cyl] at he ⊢
  exact ⟨he.1, h.trans he.2⟩

theorem ball_nonempty {S : Finset (List Bool)} {B : Finset (List Bool)} (h : IsBall u S B) :
    B.Nonempty := by
  obtain ⟨a, ha, r, rfl⟩ := h
  exact ⟨a, Finset.mem_filter.2 ⟨ha, by simp [u]⟩⟩

/-- A singleton has no children. -/
theorem not_isChildBall_singleton (S : Finset (List Bool)) (x : List Bool) (B' : Finset (List Bool)) :
    ¬ IsChildBall u S {x} B' := by
  rintro ⟨-, hB', hsub, -⟩
  obtain ⟨y, hy⟩ := ball_nonempty hB'
  have hy' := hsub.1 hy
  rw [Finset.mem_singleton] at hy'
  subst hy'
  apply hsub.2
  intro z hz
  rw [Finset.mem_singleton] at hz
  subst hz; exact hy

theorem prefix_comparable {δ δ' x : List Bool} (h1 : δ <+: x) (h2 : δ' <+: x) :
    δ <+: δ' ∨ δ' <+: δ := by
  rcases le_total δ.length δ'.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le h1 h2 h)
  · exact Or.inr (List.prefix_of_prefix_length_le h2 h1 h)

/-- The children of a cylinder both of whose one-step extensions are non-empty. -/
theorem isChildBall_cyl_iff {S : Finset (List Bool)} {L : ℕ} (hS : Uniform S L) {δ : List Bool}
    (h0 : (cyl S (δ ++ [false])).Nonempty) (h1 : (cyl S (δ ++ [true])).Nonempty)
    (B' : Finset (List Bool)) :
    IsChildBall u S (cyl S δ) B' ↔ B' = cyl S (δ ++ [false]) ∨ B' = cyl S (δ ++ [true]) := by
  have hδ : (cyl S δ).Nonempty := h0.mono (cyl_mono (List.prefix_append _ _))
  have hball : IsBall u S (cyl S δ) := cyl_isBall hS hδ
  -- the two extensions are disjoint
  have hdisj : ∀ b : Bool, ∀ e ∈ cyl S (δ ++ [b]), e ∉ cyl S (δ ++ [!b]) := by
    intro b e he he'
    rw [mem_cyl] at he he'
    rcases prefix_comparable he.2 he'.2 with h | h <;>
      · have := h.eq_of_length (by simp)
        simp at this
  have hsub : ∀ b : Bool, cyl S (δ ++ [b]) ⊂ cyl S δ := by
    intro b
    refine ⟨cyl_mono (List.prefix_append _ _), fun hle => ?_⟩
    have hb' : (cyl S (δ ++ [!b])).Nonempty := by cases b <;> simpa
    obtain ⟨e, he⟩ := hb'
    have he2 := hle (cyl_mono (List.prefix_append _ _) he)
    exact hdisj (!b) e he (by simpa using he2)
  -- every ball is a cylinder of a prefix of one of its elements
  have hcylform : ∀ B'', IsBall u S B'' → ∃ δ'', B'' = cyl S δ'' := by
    intro B'' hB''
    obtain ⟨a, -, m, -, rfl⟩ := (isBall_iff hS B'').1 hB''
    exact ⟨_, rfl⟩
  have key : ∀ (b : Bool) (δ'' : List Bool), cyl S (δ ++ [b]) ⊆ cyl S δ'' →
      cyl S δ'' ⊆ cyl S δ → cyl S δ'' = cyl S (δ ++ [b]) ∨ cyl S δ'' = cyl S δ := by
    intro b δ'' hlo hhi
    have hb : (cyl S (δ ++ [b])).Nonempty := by cases b <;> assumption
    obtain ⟨x, hx⟩ := hb
    have hx' := hlo hx
    rw [mem_cyl] at hx hx'
    rcases prefix_comparable hx.2 hx'.2 with h | h
    · -- δ ++ [b] is a prefix of δ'': cyl δ'' ⊆ cyl (δ ++ [b])
      left; exact Finset.Subset.antisymm (cyl_mono h) hlo
    · -- δ'' is a prefix of δ ++ [b]
      rcases List.prefix_concat_iff.1 h with h' | h'
      · left; rw [h']
      · right
        exact Finset.Subset.antisymm hhi (cyl_mono h')
  constructor
  · rintro ⟨-, hB', hlt, hno⟩
    obtain ⟨δ', rfl⟩ := hcylform B' hB'
    obtain ⟨x, hx⟩ := ball_nonempty hB'
    have hxδ := hlt.1 hx
    rw [mem_cyl] at hx hxδ
    -- δ' extends δ strictly
    rcases prefix_comparable hxδ.2 hx.2 with h | h
    · -- δ <+: δ'
      by_cases hlen : δ'.length ≤ δ.length
      · exact absurd (cyl_mono (List.prefix_of_prefix_length_le hx.2 hxδ.2 hlen)) hlt.2
      · obtain ⟨b, hb⟩ : ∃ b : Bool, δ ++ [b] <+: δ' := by
          have hlt' : δ.length < δ'.length := by omega
          refine ⟨δ'[δ.length], ?_⟩
          obtain ⟨t, rfl⟩ := h
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self]
          cases t with
          | nil => simp at hlt'
          | cons y t => simp
        have hsub' : cyl S δ' ⊆ cyl S (δ ++ [b]) := cyl_mono hb
        have heq : cyl S δ' = cyl S (δ ++ [b]) := by
          by_contra hne
          have hlt2 : cyl S δ' ⊂ cyl S (δ ++ [b]) :=
            ⟨hsub', fun h => hne (Finset.Subset.antisymm hsub' h)⟩
          have hbne : (cyl S (δ ++ [b])).Nonempty := by cases b <;> assumption
          exact hno ⟨_, cyl_isBall hS hbne, hlt2, hsub b⟩
        cases b
        · exact Or.inl heq
        · exact Or.inr heq
    · exact absurd (cyl_mono h) hlt.2
  · intro hB'
    obtain ⟨b, rfl⟩ : ∃ b : Bool, B' = cyl S (δ ++ [b]) := by
      rcases hB' with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have hbne : (cyl S (δ ++ [b])).Nonempty := by cases b <;> assumption
    refine ⟨hball, cyl_isBall hS hbne, hsub b, ?_⟩
    rintro ⟨B'', hB'', hlo, hhi⟩
    obtain ⟨δ'', rfl⟩ := hcylform B'' hB''
    rcases key b δ'' hlo.1 hhi.1 with h | h
    · exact hlo.2 h.le
    · exact hhi.2 h.symm.le

end ProofBall
