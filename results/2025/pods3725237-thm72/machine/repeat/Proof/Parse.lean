import Proof.KLang

/-!
# Parsing: a word of `K` without `F`-errors is a well-formed encoding
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

theorem matchF_nil' {k : ℕ} {Q : Type} (f : ℕ → Ltr k Q) (p : ℕ) : MatchF f p [] ↔ True := by
  simp [MatchF]

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

/-- The content of a letter (a blank cell for other letters). -/
def contentOf : Ltr k Q → Content k
  | .content c => c
  | _ => blank0

/-- The header of a letter (some header for other letters). -/
def hdrOf (d : Hdr k Q) : Ltr k Q → Hdr k Q
  | .header h => h
  | _ => d

theorem content_contentOf {s : Ltr k Q} (h : IsContent s) : s = .content (contentOf s) := by
  cases s <;> simp_all [IsContent, contentOf]

theorem header_hdrOf {s : Ltr k Q} (d : Hdr k Q) (h : IsHeader s) : s = .header (hdrOf d s) := by
  cases s <;> simp_all [IsHeader, hdrOf]

theorem isBit_iff {s : Ltr k Q} : IsBit s ↔ ∃ b, s = .bit b := by
  cases s <;> simp [IsBit]

section Mem

variable (M : MultiTapeTM k Bool Q) (x : List Bool)

theorem fS1_mem : fS1 ∈ fSpecs M x N := by
  unfold fSpecs; iterate 8 apply List.mem_append_left
  simp
theorem fS3_mem : fS3 N ∈ fSpecs (k := k) (Q := Q) M x N := by
  unfold fSpecs; iterate 8 apply List.mem_append_left
  simp
theorem fOv_mem : fOv N ∈ fSpecs (k := k) (Q := Q) M x N := by
  unfold fSpecs; iterate 8 apply List.mem_append_left
  simp
theorem fS2_mem {i : ℕ} (hi : i < N) : fS2 i ∈ fSpecs (k := k) (Q := Q) M x N := by
  unfold fSpecs; iterate 7 apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
theorem fC1_mem {i : ℕ} (hi : i < N) : fC1 i ∈ fSpecs (k := k) (Q := Q) M x N := by
  unfold fSpecs; iterate 6 apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
theorem fC2_mem {i : ℕ} (hi : i < N) : fC2 N i ∈ fSpecs (k := k) (Q := Q) M x N := by
  unfold fSpecs; iterate 5 apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
theorem fIncB_mem {i : ℕ} (hi : i < N) : fIncB N i ∈ fSpecs (k := k) (Q := Q) M x N := by
  unfold fSpecs; iterate 4 apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
theorem fIncA_mem {i j : ℕ} (hi : i < N) (hj : j < i) : fIncA N i j ∈ fSpecs (k := k) (Q := Q) M x N := by
  unfold fSpecs; iterate 3 apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
theorem fIncC_mem {i j : ℕ} (hij : i < j) (hj : j < N) (β : Bool) :
    fIncC N i j β ∈ fSpecs (k := k) (Q := Q) M x N := by
  unfold fSpecs; iterate 2 apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩⟩
  rw [if_pos hij]; cases β <;> simp

end Mem

section Parse

variable (M : MultiTapeTM k Bool Q) (x : List Bool) (w : List (Ltr k Q))

local notation "g" => at' w

/-- The hypotheses of the parsing lemma. -/
structure ParseHyp (M : MultiTapeTM k Bool Q) (x : List Bool) (N : ℕ) (w : List (Ltr k Q)) : Prop
    where
  pos : 0 < N
  K : MatchSteps (at' w) 0 pFalse (kSteps M N) w.length
  F : ∀ st ∈ fSpecs M x N, ∀ p q, q ≤ w.length → ¬ MatchSteps (at' w) p pFalse st q

variable {M x w}

theorem ParseHyp.noFixed (H : ParseHyp M x N w) {ps : List (Pred k Q)}
    (hmem : fixedS ps ∈ fSpecs M x N) {p : ℕ} (hp : p + ps.length ≤ w.length) :
    ¬ MatchF g p ps := fun hm =>
  H.F _ hmem p (p + ps.length) hp ((matchSteps_fixedS _ _ _ _).mpr ⟨hm, rfl⟩)

theorem ParseHyp.K' (H : ParseHyp M x N w) :
    g 0 = .start ∧ ∃ j₁ j₂ j₃, 1 ≤ j₁ ∧ (∀ i, 1 ≤ i → i < j₁ → pX (g i)) ∧
        g j₁ = .content blank1 ∧ (∀ o < N - 1, g (j₁ + 1 + o) = .bit false) ∧
        g (j₁ + N) = .bit true ∧ j₁ + N + 1 ≤ j₂ ∧ (∀ i, j₁ + N + 1 ≤ i → i < j₂ → pX (g i)) ∧
        g j₂ = .header (h0 M) ∧ j₂ + 1 ≤ j₃ ∧ (∀ i, j₂ + 1 ≤ i → i < j₃ → pY (g i)) ∧
        IsAcc (g j₃) ∧ w.length = j₃ + 1 :=
  (matchK_iff M H.pos g w.length).mp H.K

theorem ParseHyp.len (H : ParseHyp M x N w) : 2 ≤ w.length := by
  obtain ⟨-, j₁, j₂, j₃, hj₁, -, -, -, -, hj₂, -, -, hj₃, -, -, hlen⟩ := H.K'
  omega

theorem ParseHyp.last (H : ParseHyp M x N w) : IsAcc (g (w.length - 1)) := by
  obtain ⟨-, j₁, j₂, j₃, -, -, -, -, -, -, -, -, -, -, hacc, hlen⟩ := H.K'
  rw [hlen, Nat.add_sub_cancel]
  exact hacc

theorem ParseHyp.lastHeader (H : ParseHyp M x N w) : IsHeader (g (w.length - 1)) := by
  obtain ⟨h, he, -⟩ := H.last
  rw [he]; trivial

theorem ParseHyp.not_start (H : ParseHyp M x N w) {i : ℕ} (h1 : 0 < i) (h2 : i < w.length) :
    g i ≠ .start := by
  obtain ⟨-, j₁, j₂, j₃, hj₁, hX₁, hb1, hz, hone, hj₂, hX₂, hh0, hj₃, hY, hacc, hlen⟩ := H.K'
  intro hs
  have notX : ¬ pX (g i) := by rw [hs]; simp [pX, IsBit]
  by_cases a1 : i < j₁
  · exact notX (hX₁ i (by omega) a1)
  by_cases a2 : i = j₁
  · rw [a2, hb1] at hs; cases hs
  by_cases a3 : i < j₁ + N
  · have := hz (i - j₁ - 1) (by omega)
    rw [show j₁ + 1 + (i - j₁ - 1) = i by omega, hs] at this; cases this
  by_cases a4 : i = j₁ + N
  · rw [a4, hone] at hs; cases hs
  by_cases a5 : i < j₂
  · exact notX (hX₂ i (by omega) a5)
  by_cases a6 : i = j₂
  · rw [a6, hh0] at hs; cases hs
  by_cases a7 : i < j₃
  · have := hY i (by omega) a7
    rw [hs] at this
    simp [pY, IsBit, IsContent, IsHeader] at this
  · have : i = j₃ := by omega
    rw [this] at hs
    obtain ⟨h, he, -⟩ := hacc
    rw [he] at hs; cases hs

/-! ### Blocks -/

/-- After a content come `N` bits, then a content or a header. -/
theorem ParseHyp.block (H : ParseHyp M x N w) {p : ℕ} (hc : IsContent (g p)) (hp : p < w.length) :
    (∀ o < N, IsBit (g (p + 1 + o))) ∧ p + N + 1 < w.length ∧
      (IsContent (g (p + N + 1)) ∨ IsHeader (g (p + N + 1))) := by
  have hlast := H.lastHeader
  have notLast : ∀ i, i < w.length → ¬ IsHeader (g i) → i + 1 < w.length := by
    intro i hi hnh
    by_contra hc'
    have : i = w.length - 1 := by omega
    exact hnh (this ▸ hlast)
  have hbits : ∀ o ≤ N, (∀ o' < o, IsBit (g (p + 1 + o'))) ∧ p + o < w.length := by
    intro o
    induction o with
    | zero => intro _; exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), by omega⟩
    | succ o ih =>
      intro ho
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hnh : ¬ IsHeader (g (p + o)) := by
        rcases o with _ | o
        · intro h; revert hc h; cases g p <;> simp [IsContent, IsHeader]
        · have := ih1 o (by omega)
          rw [show p + 1 + o = p + (o + 1) by omega] at this
          intro h; revert this h; cases g (p + (o + 1)) <;> simp [IsBit, IsHeader]
      have hlt := notLast _ ih2 hnh
      refine ⟨fun o' ho' => ?_, by omega⟩
      rcases Nat.lt_or_ge o' o with h | h
      · exact ih1 o' h
      · have ho'' : o' = o := by omega
        subst ho''
        by_contra hnb
        apply H.noFixed (ps := [IsContent] ++ List.replicate o' IsBit ++ [fun s => ¬ IsBit s])
          (fS2_mem M x (by omega))
          (p := p) (by simp; omega)
        simp only [matchF_append, matchF_singleton, matchF_replicate, List.length_append,
          List.length_singleton, List.length_replicate]
        refine ⟨⟨hc, fun i hi => ?_⟩, ?_⟩
        · have := ih1 i hi; rwa [show p + 1 + i = p + 1 + i from rfl] at this
        · rwa [show p + (1 + o') = p + 1 + o' by omega]
  obtain ⟨hb, hlt⟩ := hbits N le_rfl
  have hnh : ¬ IsHeader (g (p + N)) := by
    rcases N with _ | N
    · intro h; revert hc h; simp only [Nat.add_zero]; cases g p <;> simp [IsContent, IsHeader]
    · have := hb N (by omega)
      rw [show p + 1 + N = p + (N + 1) by omega] at this
      intro h; revert this h; cases g (p + (N + 1)) <;> simp [IsBit, IsHeader]
  have hlt' := notLast _ hlt hnh
  refine ⟨hb, hlt', ?_⟩
  have h3 : ¬ (IsBit (g (p + N + 1)) ∨ IsStart (g (p + N + 1))) := by
    intro hbs
    apply H.noFixed (ps := [IsContent] ++ List.replicate N IsBit ++
      [fun s => IsBit s ∨ IsStart s]) (fS3_mem M x) (p := p) (by simp; omega)
    simp only [matchF_append, matchF_singleton, matchF_replicate, List.length_append,
      List.length_singleton, List.length_replicate]
    exact ⟨⟨hc, hb⟩, by rwa [show p + (1 + N) = p + N + 1 by omega]⟩
  revert h3
  cases g (p + N + 1) <;> simp [IsBit, IsStart, IsContent, IsHeader]

/-- The bits of the cell after a delimiter are those of `0`. -/
theorem ParseHyp.first_block (H : ParseHyp M x N w) {d : ℕ} (hd : IsDelim (g d))
    (hdn : d + 1 < w.length) :
    IsContent (g (d + 1)) ∧ (∀ o < N, g (d + 1 + 1 + o) = .bit ((0 : ℕ).testBit o)) := by
  have hc : IsContent (g (d + 1)) := by
    by_contra hnc
    apply H.noFixed (ps := [IsDelim, fun s => ¬ IsContent s]) (fS1_mem M x) (p := d)
      (by simp; omega)
    rw [matchF_cons, matchF_singleton]
    exact ⟨hd, hnc⟩
  obtain ⟨hb, hlt, -⟩ := H.block hc hdn
  refine ⟨hc, fun o ho => ?_⟩
  obtain ⟨b, hbe⟩ := isBit_iff.mp (hb o ho)
  rw [hbe, Nat.zero_testBit]
  cases b
  · rfl
  · exfalso
    apply H.noFixed (fC1_mem M x ho) (p := d) (by simp; omega)
    simp only [matchF_append, matchF_cons, matchF_singleton, matchF_replicate, matchF_nil',
      and_true, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    refine ⟨⟨⟨hd, hc⟩, fun i hi => ?_⟩, ?_⟩
    · have := hb i (by omega)
      rwa [show d + (0 + 1 + 1) + i = d + 1 + 1 + i by omega]
    · rwa [show d + (0 + 1 + 1 + o) = d + 1 + 1 + o by omega]

/-- The next cell after cell `v` (not the last one) is numbered `v + 1`. -/
theorem ParseHyp.next_block (H : ParseHyp M x N w) {p v : ℕ} (hv : v + 1 < S N)
    (hc : IsContent (g p)) (hp : p < w.length) (hbits : ∀ o < N, g (p + 1 + o) = .bit (v.testBit o)) :
    IsContent (g (p + N + 1)) ∧ p + N + 1 < w.length ∧
      ∀ o < N, g (p + N + 1 + 1 + o) = .bit ((v + 1).testBit o) := by
  obtain ⟨-, hlt, hnext⟩ := H.block hc hp
  have hvS : v < 2 ^ N := by unfold S at hv; omega
  have hcn : IsContent (g (p + N + 1)) := by
    rcases hnext with h | h
    · exact h
    · exfalso
      have hall : ∀ i < N, v.testBit i = true := by
        intro i hi
        by_contra hf
        simp only [Bool.not_eq_true] at hf
        apply H.noFixed (fC2_mem M x hi)
          (p := p) (by simp; omega)
        simp only [matchF_append, matchF_singleton, matchF_replicate, List.length_append,
          List.length_singleton, List.length_replicate]
        refine ⟨⟨⟨⟨hc, fun o ho => ?_⟩, ?_⟩, fun o ho => ?_⟩, ?_⟩
        · rw [show p + 1 + o = p + 1 + o from rfl, hbits o (by omega)]; trivial
        · rw [show p + (1 + i) = p + 1 + i by omega, hbits i hi, hf]
        · rw [show p + (1 + i + 1) + o = p + 1 + (i + 1 + o) by omega, hbits _ (by omega)]
          trivial
        · rwa [show p + (1 + i + 1 + (N - 1 - i)) = p + N + 1 by omega]
      have := eq_two_pow_sub_one hvS hall
      unfold S at hv; omega
  obtain ⟨hb', hlt', -⟩ := H.block hcn hlt
  refine ⟨hcn, hlt, fun o ho => ?_⟩
  have hne : v ≠ 2 ^ N - 1 := by unfold S at hv; omega
  obtain ⟨i, hi, hlow, hzero⟩ := exists_lowest_zero hvS hne
  obtain ⟨b, hbe⟩ := isBit_iff.mp (hb' o ho)
  rw [hbe, testBit_succ_of_lowest_zero hlow hzero]
  -- the common prefix of the increment patterns
  have pre : MatchF g p ([IsContent] ++ List.replicate i (fun s => s = .bit true) ++
      [fun s => s = .bit false]) := by
    simp only [matchF_append, matchF_singleton, matchF_replicate, List.length_append,
      List.length_singleton, List.length_replicate]
    refine ⟨⟨hc, fun o' ho' => ?_⟩, ?_⟩
    · rw [hbits o' (by omega), hlow o' ho']
    · rw [show p + (1 + i) = p + 1 + i by omega, hbits i hi, hzero]
  have mid : ∀ m, m + i + 1 ≤ N → MatchF g (p + (1 + i + 1)) (List.replicate m IsBit) := by
    intro m hm
    rw [matchF_replicate]
    intro o' ho'
    rw [show p + (1 + i + 1) + o' = p + 1 + (i + 1 + o') by omega, hbits _ (by omega)]
    trivial
  have nextbits : ∀ m ≤ N, MatchF g (p + N + 1 + 1) (List.replicate m IsBit) := by
    intro m hm
    rw [matchF_replicate]
    intro o' ho'
    exact hb' o' (by omega)
  by_cases hoi : o < i
  · rw [if_pos hoi]
    cases b
    · rfl
    · exfalso
      apply H.noFixed (fIncA_mem M x hi hoi)
        (p := p) (by simp; omega)
      rw [matchF_append, matchF_append, matchF_append, matchF_append]
      simp only [matchF_singleton, List.length_append, List.length_singleton, List.length_replicate]
      refine ⟨⟨⟨⟨pre, mid _ (by omega)⟩, ?_⟩, ?_⟩, ?_⟩
      · rwa [show p + (1 + i + 1 + (N - 1 - i)) = p + N + 1 by omega]
      · rw [show p + (1 + i + 1 + (N - 1 - i) + 1) = p + N + 1 + 1 by omega]
        exact nextbits o (by omega)
      · rwa [show p + (1 + i + 1 + (N - 1 - i) + 1 + o) = p + N + 1 + 1 + o by omega]
  by_cases hoi' : o = i
  · subst hoi'
    rw [if_neg (by omega), if_pos rfl]
    cases b
    · exfalso
      apply H.noFixed (fIncB_mem M x hi)
        (p := p) (by simp; omega)
      rw [matchF_append, matchF_append, matchF_append, matchF_append]
      simp only [matchF_singleton, List.length_append, List.length_singleton, List.length_replicate]
      refine ⟨⟨⟨⟨pre, mid _ (by omega)⟩, ?_⟩, ?_⟩, ?_⟩
      · rwa [show p + (1 + o + 1 + (N - 1 - o)) = p + N + 1 by omega]
      · rw [show p + (1 + o + 1 + (N - 1 - o) + 1) = p + N + 1 + 1 by omega]
        exact nextbits o (by omega)
      · rwa [show p + (1 + o + 1 + (N - 1 - o) + 1 + o) = p + N + 1 + 1 + o by omega]
    · rfl
  · rw [if_neg hoi, if_neg hoi']
    have hio : i < o := by omega
    by_contra hb
    have hb2 : b = !(v.testBit o) := by cases b <;> cases h : v.testBit o <;> simp_all
    apply H.noFixed (fIncC_mem M x hio ho (v.testBit o))
      (p := p) (by simp; omega)
    rw [matchF_append, matchF_append, matchF_append, matchF_append, matchF_append, matchF_append]
    simp only [matchF_singleton, List.length_append, List.length_singleton, List.length_replicate]
    refine ⟨⟨⟨⟨⟨⟨pre, mid _ (by omega)⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [show p + (1 + i + 1 + (o - i - 1)) = p + 1 + o by omega, hbits o ho]
    · rw [matchF_replicate]
      intro o' ho'
      rw [show p + (1 + i + 1 + (o - i - 1) + 1) + o' = p + 1 + (o + 1 + o') by omega,
        hbits _ (by omega)]
      trivial
    · rwa [show p + (1 + i + 1 + (o - i - 1) + 1 + (N - 1 - o)) = p + N + 1 by omega]
    · rw [show p + (1 + i + 1 + (o - i - 1) + 1 + (N - 1 - o) + 1) = p + N + 1 + 1 by omega]
      exact nextbits o (by omega)
    · rw [show p + (1 + i + 1 + (o - i - 1) + 1 + (N - 1 - o) + 1 + o) = p + N + 1 + 1 + o by
        omega, hbe, hb2]

end Parse

end PartB
