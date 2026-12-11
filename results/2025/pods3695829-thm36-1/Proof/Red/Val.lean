import Proof.Red.Sums

/-!
# The order, the positions and the numbers of the interpreted structure
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem Multiset

open Classical

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### The lexicographic order -/

theorem lexTup_iff {X : Type} (le : X → X → Prop) :
    ∀ {n : ℕ} (x y : Fin n → X), lexTup le x y ↔
      x = y ∨ ∃ k : Fin n, (∀ j : Fin n, j < k → x j = y j) ∧ le (x k) (y k) ∧ x k ≠ y k
  | 0, x, y => by
    simp only [lexTup, true_iff]
    exact Or.inl (funext fun i => i.elim0)
  | n + 1, x, y => by
    rw [lexTup, lexTup_iff le (Fin.tail x) (Fin.tail y)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h0, h | ⟨k, hk, h1, h2⟩⟩)
      · exact Or.inr ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h1, h2⟩
      · left
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun h j
      · refine Or.inr ⟨k.succ, fun j hj => ?_, h1, h2⟩
        refine Fin.cases (fun _ => h0) (fun j' hj' => hk j' (Fin.succ_lt_succ_iff.mp hj')) j hj
    · rintro (rfl | ⟨k, hk, h1, h2⟩)
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · refine Fin.cases (fun hk h1 h2 => Or.inl ⟨h1, h2⟩) (fun k' hk h1 h2 => ?_) k hk h1 h2
        refine Or.inr ⟨hk 0 (Fin.succ_pos k'), Or.inr ⟨k', fun j hj => hk j.succ
          (Fin.succ_lt_succ_iff.mpr hj), h1, h2⟩⟩

theorem isLinOrd_le' (hwf : Spec.WF q A) : IsLinOrd (le' (q := q) (A := A)) := by
  obtain ⟨-, hle, -, hrefl, htrans, hanti, htot, -⟩ := hwf
  refine ⟨fun a => ?_, fun a b c hab hbc => ?_, fun a b hab hba => ?_, fun a b => ?_⟩
  · by_cases ha : Spec.Posn q a
    · exact Or.inl ⟨ha, ha, hrefl a ha⟩
    · exact Or.inr (Or.inr ⟨ha, ha, le_refl a⟩)
  · rcases hab with ⟨ha, hb, h1⟩ | ⟨ha, hb⟩ | ⟨ha, hb, h1⟩ <;>
      rcases hbc with ⟨hb', hc, h2⟩ | ⟨hb', hc⟩ | ⟨hb', hc, h2⟩
    all_goals first
      | exact absurd hb' hb | exact absurd hb hb'
      | exact Or.inl ⟨ha, hc, htrans a b c h1 h2⟩
      | exact Or.inr (Or.inl ⟨ha, hc⟩)
      | exact Or.inr (Or.inr ⟨ha, hc, le_trans h1 h2⟩)
  · rcases hab with ⟨ha, hb, h1⟩ | ⟨ha, hb⟩ | ⟨ha, hb, h1⟩ <;>
      rcases hba with ⟨hb', ha', h2⟩ | ⟨hb', ha'⟩ | ⟨hb', ha', h2⟩
    all_goals first
      | exact absurd hb' hb | exact absurd hb hb' | exact absurd ha' ha | exact absurd ha ha'
      | exact hanti a b h1 h2
      | exact le_antisymm h1 h2
  · by_cases ha : Spec.Posn q a <;> by_cases hb : Spec.Posn q b
    · rcases htot a b ha hb with h | h
      · exact Or.inl (Or.inl ⟨ha, hb, h⟩)
      · exact Or.inr (Or.inl ⟨hb, ha, h⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨ha, hb⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))
    · rcases le_total a b with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨ha, hb, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, h⟩))

/-- **The order of the interpreted structure is linear.** -/
theorem isLinOrd_hfOrd (hwf : Spec.WF q A) : IsLinOrd (Proof.HFOrd (A := MA q A)) := by
  have hK : IsLinOrd (lexRel (fun a b : ℕ => a ≤ b) (lexTup (le' (q := q) (A := A))
      (n := dimq q))) := by
    refine isLinOrd_lexRel ⟨fun a => le_refl a, fun a b c => le_trans, fun a b => le_antisymm,
      fun a b => le_total a b⟩ (isLinOrd_lexTup (isLinOrd_le' hwf) _)
  refine isLinOrd_of_key hK (fun x : MA q A => (x.1.idx, x.2)) ?_ ?_
  · intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Tg.idx_injective h.1) h.2
  · intro a b
    rw [hfOrd_iff]
    simp only [lexRel]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl ⟨h.le, h.ne⟩
      · exact Or.inr ⟨by rw [h1], h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (lt_of_le_of_ne h1 h2)
      · exact Or.inr ⟨Tg.idx_injective h1, h2⟩

/-! ### The number of positions -/

theorem hfW_ge : (Nat.card A) ^ (dimq q) ≤ hfW (MA q A) := by
  unfold hfW
  have hsub : Set.range (fun y : Fin (dimq q) → A => ((.posHigh, y) : MA q A)) ⊆
      {p : MA q A | Proof.HFPosn p} := by
    rintro _ ⟨y, rfl⟩
    exact (hfPosn_iff _).mpr (Or.inr rfl)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : (Set.range (fun y : Fin (dimq q) → A => ((.posHigh, y) : MA q A))).ncard =
      Nat.card (Fin (dimq q) → A) := by
    rw [Set.ncard_range_of_injective]
    intro y y' h
    exact congrArg Prod.snd h
  rw [h2, Nat.card_fun, Nat.card_fin] at h1
  exact h1

/-! ### Low positions -/

variable (A) in
/-- The low position of a position of the instance. -/
noncomputable def lowPt (p : A) : MA q A := (.posLow, fun c => if c = ix 0 then p else bot A)

theorem ix0_val : (ix (q := q) 0).val = 0 := ix_val (by simp [dimq])

theorem lowPt_inj : Function.Injective (lowPt (q := q) A) := by
  intro p p' h
  have := congrFun (congrArg Prod.snd h) (ix 0)
  simpa [lowPt] using this

theorem lowPt_iff (y : MA q A) :
    (y.1 = .posLow ∧ Canon y.2 1) ↔ y = lowPt A (y.2 (ix 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [canon_iff] at h2
    refine Prod.ext h1 (funext fun c => ?_)
    simp only [lowPt]
    split_ifs with hc
    · rw [hc]
    · apply h2
      have : c.val ≠ 0 := fun h0 => hc (Fin.ext (by rw [h0, ix0_val]))
      omega
  · intro h
    rw [h]
    refine ⟨rfl, canon_iff.mpr fun c hc => ?_⟩
    have : c ≠ ix 0 := fun h0 => by rw [h0, ix0_val] at hc; omega
    simp [lowPt, this]

theorem lowPt_canon (p : A) : Canon (q := q) (lowPt A p).2 1 := by
  refine canon_iff.mpr fun c hc => ?_
  have : c ≠ ix 0 := fun h0 => by rw [h0, ix0_val] at hc; omega
  simp [lowPt, this]

theorem lexTup_lowPt (p p' : A) :
    lexTup (le' (q := q)) (lowPt (q := q) A p').2 (lowPt (q := q) A p).2 ↔ p' = p ∨ (le' (q := q) p' p ∧ p' ≠ p) := by
  rw [lexTup_iff]
  constructor
  · rintro (h | ⟨k, -, h1, h2⟩)
    · exact Or.inl (lowPt_inj (Prod.ext rfl h))
    · by_cases hk : k = ix 0
      · subst hk; simp only [lowPt, if_true] at h1 h2; exact Or.inr ⟨h1, h2⟩
      · simp [lowPt, hk] at h2
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨ix 0, fun j hj => ?_, by simpa [lowPt] using h1, by simpa [lowPt] using h2⟩
      exfalso
      have : j.val < 0 := by rw [← ix0_val (q := q)]; exact hj
      omega

theorem rank_lowPt (hwf : Spec.WF q A) {p : A} (hp : Spec.Posn q p) :
    bitRank Proof.HFOrd Proof.HFPosn (lowPt A p : MA q A) = bitRank (Spec.Le q) (Spec.Posn q) p := by
  unfold bitRank
  have hset : {y : MA q A | Proof.HFPosn y ∧ Proof.HFOrd y (lowPt A p) ∧ y ≠ lowPt A p} =
      lowPt A '' {p' | Spec.Posn q p' ∧ Spec.Le q p' p ∧ p' ≠ p} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hy, hord, hne⟩
      rw [hfOrd_iff] at hord
      rcases hord with hlt | ⟨h1, hlex⟩
      · exfalso
        by_cases ht : y.1 = .posLow
        · simp [lowPt, ht] at hlt
        · exact absurd (Tg.idx_posLow_lt _ ht) (by simpa [lowPt] using Nat.lt_asymm hlt)
      · simp only [lowPt] at h1
        rcases (hfPosn_iff y).mp hy with ⟨-, hpos, hcan⟩ | hh
        · have hyl := (lowPt_iff y).mp ⟨h1, hcan⟩
          refine ⟨y.2 (ix 0), ⟨hpos, ?_, ?_⟩, hyl.symm⟩
          · rw [hyl] at hlex
            rcases (lexTup_lowPt _ _).mp hlex with h | ⟨h, -⟩
            · exact absurd (by rw [hyl, h]) hne
            · rcases h with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
              · exact h
              · exact absurd hp h
              · exact absurd hpos h
          · intro h; exact hne (by rw [hyl, h])
        · rw [hh] at h1; simp at h1
    · rintro ⟨p', ⟨hp', hle, hne⟩, rfl⟩
      refine ⟨(hfPosn_iff _).mpr (Or.inl ⟨rfl, by simpa [lowPt] using hp',
        lowPt_canon p'⟩), ?_, fun h => hne (lowPt_inj h)⟩
      rw [hfOrd_iff]
      exact Or.inr ⟨rfl, (lexTup_lowPt p p').mpr (Or.inr ⟨Or.inl ⟨hp', hp, hle⟩, hne⟩)⟩
  rw [hset, Set.ncard_image_of_injective _ lowPt_inj]

/-! ### The numbers of the facts -/

variable (ν : A → ℕ)

/-- The multiplicity of a fact in the bag read through `ν` (or `0`). -/
noncomputable def muJ (α : Fact) : ℕ :=
  if h : ∃ k, (α, k) ∈ (instOf (q := q) ν).bag then h.choose else 0

variable (hν : Function.Injective ν)

include hν

theorem bag_fun (hG : GuardA q A) {α : Fact} {k k' : ℕ}
    (h : (α, k) ∈ (instOf (q := q) ν).bag) (h' : (α, k') ∈ (instOf (q := q) ν).bag) : k = k' := by
  rw [mem_instOf_bag] at h h'
  obtain ⟨P, hP, e, c, hb, h1, h2⟩ := h
  obtain ⟨P', hP', e', c', hb', h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  rw [h1] at h1'
  simp only [Fact.mk.injEq] at h1'
  obtain ⟨rfl, hc⟩ := h1'
  have hcc : c = c' := ofFn_inj_of_inj ν hν hc
  subst hcc
  rw [h2, h2']
  exact binNum_congr fun b => hG.2.2.2.2 P hP e c hb |>.2.2 e' hb' b

theorem muJ_eq (hG : GuardA q A) {α : Fact} {k : ℕ} (h : (α, k) ∈ (instOf (q := q) ν).bag) :
    muJ (q := q) ν α = k := by
  have hex : ∃ k, (α, k) ∈ (instOf (q := q) ν).bag := ⟨k, h⟩
  rw [muJ, dif_pos hex]
  exact bag_fun ν hν hG hex.choose_spec h

theorem binNum_lowPt (hwf : Spec.WF q A) (B : A → Prop) (bits : MA q A → Prop)
    (hbits : ∀ b, bits b ↔ b = lowPt A (b.2 (ix 0)) ∧ Spec.Posn q (b.2 (ix 0)) ∧ B (b.2 (ix 0))) :
    binNum Proof.HFOrd Proof.HFPosn bits = binNum (Spec.Le q) (Spec.Posn q) B := by
  unfold binNum
  have hset : {b : MA q A | Proof.HFPosn b ∧ bits b} =
      lowPt A '' {p | Spec.Posn q p ∧ B p} := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨-, hb⟩
      obtain ⟨h1, h2, h3⟩ := (hbits b).mp hb
      exact ⟨_, ⟨h2, h3⟩, h1.symm⟩
    · rintro ⟨p, ⟨hp, hB⟩, rfl⟩
      have hp0 : (lowPt (q := q) A p).2 (ix 0) = p := by simp [lowPt]
      refine ⟨(hfPosn_iff _).mpr (Or.inl ⟨rfl, by rw [hp0]; exact hp, lowPt_canon p⟩), ?_⟩
      rw [hbits, hp0]
      exact ⟨rfl, hp, hB⟩
  rw [hset, finsum_mem_image lowPt_inj.injOn]
  exact finsum_mem_congr rfl fun p hp => by rw [rank_lowPt hwf hp.1]

/-- **The number of the point of a fact is its multiplicity in the bag.** -/
theorem hfVal_factPt (hG : GuardA q A) (α : Fact) (hr : Repr ν α) (he : α.pred ∈ edbL q) :
    hfVal (fPt (A := A) (q := q) ν α) = muJ (q := q) ν α := by
  obtain ⟨αp, αa⟩ := α
  obtain ⟨k₀, hk, hf⟩ : ∃ k₀ : Fin (edbL q).length, (edbL q).get k₀ = αp ∧
      (factPt ν ⟨αp, αa⟩ : Tg q × (Fin (dimq q) → A)) = (.fact k₀, tupOf ν αa) :=
    ⟨_, get_idxOf_edbL he, factPt_of_mem ν he⟩
  subst hk
  have hlen : αa.length = ((edbL q).get k₀).arity := hr.1
  have hd : αa.length ≤ dimq q := by rw [hlen]; exact (edb_arity_lt (edbL_get_isEdb k₀)).le
  set c : Fin ((edbL q).get k₀).arity → A := fun s => tupOf (q := q) ν αa (ix s) with hc
  have hcan : Canon (q := q) (tupOf ν αa) ((edbL q).get k₀).arity := by
    rw [← hlen]; exact tupOf_canon ν αa
  have hbits : ∀ b : MA q A, Proof.HFBit (fPt (q := q) ν ⟨(edbL q).get k₀, αa⟩) b ↔
      b = lowPt A (b.2 (ix 0)) ∧ Spec.Posn q (b.2 (ix 0)) ∧
        ∃ e, RelMap (L := Spec.L q) (Spec.Sym.bag _ (edbL_get_isEdb k₀)) (Fin.cons e c) ∧
          Spec.Bit q e (b.2 (ix 0)) := by
    intro b
    rw [hfBit_iff]
    have hf1 : (fPt (q := q) (A := A) ν ⟨(edbL q).get k₀, αa⟩).1 = .fact k₀ := by
      unfold fPt; rw [hf]
    have hf2 : (fPt (q := q) (A := A) ν ⟨(edbL q).get k₀, αa⟩).2 = tupOf ν αa := by
      unfold fPt; rw [hf]
    constructor
    · rintro ⟨k, h1, h2, -, h3, h4, h5⟩
      rw [hf1] at h1
      simp only [Tg.fact.injEq] at h1
      subst h1
      rw [hf2] at h5
      exact ⟨(lowPt_iff b).mp ⟨h2, h3⟩, h4, h5⟩
    · rintro ⟨h1, h2, h3⟩
      have h1' := (lowPt_iff b).mpr h1
      refine ⟨k₀, hf1, h1'.1, by rw [hf2]; exact hcan, h1'.2, h2, ?_⟩
      rw [hf2]; exact h3
  unfold hfVal
  rw [binNum_lowPt ν hν hG.1 (fun p => ∃ e, RelMap (L := Spec.L q)
    (Spec.Sym.bag _ (edbL_get_isEdb k₀)) (Fin.cons e c) ∧ Spec.Bit q e p) _ hbits]
  by_cases hex : ∃ k, ((⟨(edbL q).get k₀, αa⟩ : Fact), k) ∈ (instOf (q := q) ν).bag
  · obtain ⟨k, hk⟩ := hex
    rw [muJ_eq ν hν hG hk]
    have hk' := (mem_instOf_bag ν).mp hk
    obtain ⟨P, hP, e, c', hb, h1, h2⟩ := hk'
    simp only [Fact.mk.injEq] at h1 h2
    obtain ⟨hPeq, hargs⟩ := h1
    subst hPeq
    have hcc : c = c' := by
      funext s
      rw [hc]
      simp only
      rw [hargs, tupOf_ix ν (by simp) (by simpa using
        (edb_arity_lt (edbL_get_isEdb k₀)).le)]
      simp [νi_ν ν hν]
    subst hcc
    rw [h2]
    unfold Spec.mult
    refine binNum_congr fun p => ⟨?_, fun h => ⟨e, hb, h⟩⟩
    rintro ⟨e', he', hbit⟩
    exact (hG.2.2.2.2 _ hP e c hb).2.2 e' he' p |>.mpr hbit
  · have hmu : muJ (q := q) ν ⟨(edbL q).get k₀, αa⟩ = 0 := by rw [muJ, dif_neg hex]
    rw [hmu, binNum_congr (b' := fun _ => False) fun p => ⟨?_, False.elim⟩, binNum_bot]
    rintro ⟨e, hb, -⟩
    apply hex
    refine ⟨Spec.mult q e, (mem_instOf_bag ν).mpr ⟨_, edbL_get_isEdb k₀, e, c, hb, ?_, rfl⟩⟩
    simp only [Fact.mk.injEq, true_and]
    apply List.ext_getElem (by simp [hlen])
    intro t h1 h2
    simp only [List.getElem_ofFn, Function.comp_apply, hc]
    rw [tupOf_ix ν h1 hd, List.getD_eq_getElem _ _ h1, ν_νi ν (hr.2 _ (List.getElem_mem h1))]

/-- **The number of a point that is not the point of a fact is zero.** -/
theorem hfVal_zero (f : MA q A)
    (hf : ∀ α, Repr ν α → α.pred ∈ edbL q → fPt (A := A) (q := q) ν α ≠ f) : hfVal f = 0 := by
  unfold hfVal
  rw [binNum_congr (b' := fun _ => False) fun b => ⟨fun hb => ?_, False.elim⟩, binNum_bot]
  obtain ⟨k, h1, -, h3, -, -, -⟩ := (hfBit_iff f b).mp hb
  have := fact_eq_factPt ν hν k h3
  refine hf ⟨(edbL q).get k, List.ofFn fun s => ν (f.2 (ix s))⟩ ⟨List.length_ofFn (f := fun s : Fin ((edbL q).get k).arity => ν (f.2 (ix s))),
    fun c hc => ?_⟩
    (List.get_mem (edbL q) k) ?_
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨_, rfl⟩
  · unfold fPt
    rw [← this]
    exact Prod.ext h1.symm rfl

end Proof.Red
