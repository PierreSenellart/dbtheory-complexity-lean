import Proof.FOTuple

/-!
# Binary addition of numbers given by their digits, and the timestamp check `ℓ = l + o`
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO
  Turing.MultiTapeTM

/-! ### Carry lookahead -/

/-- A carry into the bit `j` of `x + y`. -/
def CarryP (x y j : ℕ) : Prop :=
  ∃ i < j, x.testBit i = true ∧ y.testBit i = true ∧
    ∀ k, i < k → k < j → x.testBit k = true ∨ y.testBit k = true

theorem carry_iff {W : ℕ} (x y : BitVec W) (j : ℕ) :
    BitVec.carry j x y false = true ↔ ∃ i < j, x.getLsbD i = true ∧ y.getLsbD i = true ∧
      ∀ k, i < k → k < j → x.getLsbD k = true ∨ y.getLsbD k = true := by
  induction j with
  | zero => simp [BitVec.carry, Nat.mod_one]
  | succ j ih =>
    have key : (∃ i < j + 1, x.getLsbD i = true ∧ y.getLsbD i = true ∧
        ∀ k, i < k → k < j + 1 → x.getLsbD k = true ∨ y.getLsbD k = true) ↔
        (x.getLsbD j = true ∧ y.getLsbD j = true) ∨
        ((∃ i < j, x.getLsbD i = true ∧ y.getLsbD i = true ∧
          ∀ k, i < k → k < j → x.getLsbD k = true ∨ y.getLsbD k = true) ∧
          (x.getLsbD j = true ∨ y.getLsbD j = true)) := by
      constructor
      · rintro ⟨i, hi, h1, h2, h3⟩
        rcases Nat.lt_or_ge i j with h | h
        · exact .inr ⟨⟨i, h, h1, h2, fun k hk1 hk2 => h3 k hk1 (by omega)⟩, h3 j h (by omega)⟩
        · have : i = j := by omega
          subst this; exact .inl ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨⟨i, hi, h1, h2, h3⟩, h4⟩)
        · exact ⟨j, by omega, h1, h2, fun k hk1 hk2 => by omega⟩
        · refine ⟨i, by omega, h1, h2, fun k hk1 hk2 => ?_⟩
          rcases Nat.lt_or_ge k j with h | h
          · exact h3 k hk1 h
          · have : k = j := by omega
            subst this; exact h4
    rw [key, ← ih, BitVec.carry_succ]
    cases x.getLsbD j <;> cases y.getLsbD j <;> cases BitVec.carry j x y false <;> simp

open scoped Classical in
theorem add_iff_bits (W x y z : ℕ) (hxy : x + y < 2 ^ W) (hz : z < 2 ^ W) :
    x + y = z ↔ ∀ j < W, z.testBit j = (x.testBit j ^^ (y.testBit j ^^ decide (CarryP x y j))) := by
  have hx : x < 2 ^ W := by omega
  have hy : y < 2 ^ W := by omega
  have e : x + y = z ↔ BitVec.ofNat W x + BitVec.ofNat W y = BitVec.ofNat W z := by
    constructor
    · rintro rfl; rw [BitVec.ofNat_add]
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add_of_lt (by simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; omega)] at this
      simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] using this
  rw [e, BitVec.eq_of_getLsbD_eq_iff]
  refine forall₂_congr fun j hj => ?_
  rw [BitVec.getLsbD_add hj]
  have hc : BitVec.carry j (BitVec.ofNat W x) (BitVec.ofNat W y) false = decide (CarryP x y j) := by
    rw [Bool.eq_iff_iff, carry_iff, decide_eq_true_iff, CarryP]
    simp only [BitVec.getLsbD_ofNat, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, ⟨-, h1⟩, ⟨-, h2⟩, h3⟩
      exact ⟨i, hi, h1, h2, fun k hk1 hk2 => (h3 k hk1 hk2).imp And.right And.right⟩
    · rintro ⟨i, hi, h1, h2, h3⟩
      exact ⟨i, hi, ⟨by omega, h1⟩, ⟨by omega, h2⟩, fun k hk1 hk2 =>
        (h3 k hk1 hk2).imp (fun h => ⟨by omega, h⟩) (fun h => ⟨by omega, h⟩)⟩
  rw [hc]
  simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and]
  exact eq_comm

/-! ### Addition in first-order logic -/

/-- A carry into the digit `j`. -/
def CarryM (M : Ordered.Structure tokLang) (X Y : M → Prop) (j : M) : Prop :=
  ∃ i : M, i < j ∧ X i ∧ Y i ∧ ∀ k : M, i < k → k < j → X k ∨ Y k

/-- The digits `Z` are those of the sum of the numbers of digits `X` and `Y`. -/
def AddOK (M : Ordered.Structure tokLang) (X Y Z : M → Prop) : Prop :=
  ∀ j : M, (Z j ↔ (X j ↔ ¬ (Y j ↔ ¬ CarryM M X Y j)))

theorem addOK_iff {M : Ordered.Structure tokLang} {X Y Z : M → Prop} {x y z : ℕ}
    (hX : ∀ j : M, X j ↔ x.testBit j.val = true) (hY : ∀ j : M, Y j ↔ y.testBit j.val = true)
    (hZ : ∀ j : M, Z j ↔ z.testBit j.val = true) (hxy : x + y < 2 ^ M.size)
    (hz : z < 2 ^ M.size) : AddOK M X Y Z ↔ x + y = z := by
  classical
  rw [add_iff_bits M.size x y z hxy hz]
  have hC : ∀ j : M, CarryM M X Y j ↔ CarryP x y j.val := by
    intro j
    simp only [CarryM, CarryP, hX, hY]
    constructor
    · rintro ⟨i, hi, h1, h2, h3⟩
      exact ⟨i.val, hi, h1, h2, fun k hk1 hk2 =>
        h3 ⟨k, by have := j.isLt; omega⟩ (by rw [Fin.lt_def]; exact hk1) (by rw [Fin.lt_def]; exact hk2)⟩
    · rintro ⟨i, hi, h1, h2, h3⟩
      exact ⟨⟨i, by have := j.isLt; omega⟩, hi, h1, h2, fun k hk1 hk2 => h3 k.val hk1 hk2⟩
  constructor
  · intro h j hj
    have := h ⟨j, hj⟩
    rw [hX, hY, hZ, hC] at this
    simp only at this
    cases hx : x.testBit j <;> cases hy : y.testBit j <;> cases hz' : z.testBit j <;>
      by_cases hc : CarryP x y j <;> simp_all
  · intro h j
    have := h j.val j.isLt
    rw [hX, hY, hZ, hC]
    cases hx : x.testBit j.val <;> cases hy : y.testBit j.val <;> cases hz' : z.testBit j.val <;>
      by_cases hc : CarryP x y j.val <;> simp_all

namespace FO

variable {α : Type}

theorem def_addOK {X Y Z : ∀ M : Ordered.Structure tokLang, (α → M) → M → Prop}
    (hX : Def tokLang (Option α) fun M v => X M (v ∘ some) (v none))
    (hY : Def tokLang (Option α) fun M v => Y M (v ∘ some) (v none))
    (hZ : Def tokLang (Option α) fun M v => Z M (v ∘ some) (v none)) :
    Def tokLang α fun M v => AddOK M (X M v) (Y M v) (Z M v) := by
  -- the carry into the digit `none`
  have hC : Def tokLang (Option α) fun M v => CarryM M (X M (v ∘ some)) (Y M (v ∘ some)) (v none) := by
    have inner : Def tokLang (Option (Option α)) fun M v =>
        v none < v (some none) ∧ X M (v ∘ some ∘ some) (v none) ∧
        Y M (v ∘ some ∘ some) (v none) ∧ ∀ k : M, v none < k → k < v (some none) →
          X M (v ∘ some ∘ some) k ∨ Y M (v ∘ some ∘ some) k :=
      (Def.lt _ _).and ((Def.atVar hX _ _).and ((Def.atVar hY _ _).and
        ((Def.lt (some none) none).imp ((Def.lt none (some (some none))).imp
          ((Def.atVar hX (some ∘ some ∘ some) none).or
            (Def.atVar hY (some ∘ some ∘ some) none)))).all))
    exact inner.ex.congr fun M v => Iff.rfl
  exact ((Def.atVar hZ some none).iff ((Def.atVar hX some none).iff
    ((Def.atVar hY some none).iff hC.not).not)).all.congr fun M v => Iff.rfl

end FO

/-! ### The digits of the timestamps -/

/-- The first timestamp is negative. -/
def LNeg (M : Ordered.Structure tokLang) : Prop := ∃ z : M, z.val = 0 ∧ TokAt M (.b true) z

/-- The digit `j` of the magnitude of the first timestamp. -/
def LDig (M : Ordered.Structure tokLang) (j : M) : Prop :=
  ∃ q e : M, q.val = j.val + 1 ∧ TokAt M .eL e ∧ q < e ∧ TokAt M (.b true) q

/-- The timestamp of the query is negative. -/
def ENeg (M : Ordered.Structure tokLang) : Prop :=
  ∃ s q : M, TokAt M .eT s ∧ q.val = s.val + 1 ∧ TokAt M (.b true) q

/-- The digit `j` of the magnitude of the timestamp of the query. -/
def EDig (M : Ordered.Structure tokLang) (j : M) : Prop :=
  ∃ s r q : M, TokAt M .eT s ∧ r.val = s.val + 2 ∧ r.val + j.val = q.val ∧ TokAt M (.b true) q

/-- The digit `j` of `o`. -/
def ODig (M : Ordered.Structure tokLang) (o j : M) : Prop := o.val.testBit j.val = true

/-- The timestamp of the query is `l + o`, for the index `o` of a slice. -/
def InTemAt (M : Ordered.Structure tokLang) (o : M) : Prop :=
  (∃ p : M, SliceIdx M p o) ∧
    ((¬ LNeg M ∧ ¬ ENeg M ∧ AddOK M (LDig M) (ODig M o) (EDig M)) ∨
     (LNeg M ∧ ¬ ENeg M ∧ AddOK M (LDig M) (EDig M) (ODig M o)) ∨
     (LNeg M ∧ ENeg M ∧ AddOK M (EDig M) (ODig M o) (LDig M)))

namespace FO

variable {α : Type}

theorem def_lNeg : Def tokLang α fun M _ => LNeg M :=
  ((Def.isZero none).and (def_tok _ none)).ex.congr fun M v => Iff.rfl

theorem def_lDig (a : α) : Def tokLang α fun M v => LDig M (v a) := by
  have inner : Def tokLang (α ⊕ Fin 2) fun M v =>
      (v (.inr 0)).val = (v (.inl a)).val + 1 ∧ TokAt M .eL (v (.inr 1)) ∧
      v (.inr 0) < v (.inr 1) ∧ TokAt M (.b true) (v (.inr 0)) :=
    (def_succ _ _).and ((def_tok _ _).and ((Def.lt _ _).and (def_tok _ _)))
  refine inner.exs.congr fun M v => ?_
  simp only [LDig, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, h⟩
  · rintro ⟨q, e, h⟩; exact ⟨![q, e], h⟩

theorem def_eNeg : Def tokLang α fun M _ => ENeg M := by
  have inner : Def tokLang (α ⊕ Fin 2) fun M v =>
      TokAt M .eT (v (.inr 0)) ∧ (v (.inr 1)).val = (v (.inr 0)).val + 1 ∧
      TokAt M (.b true) (v (.inr 1)) :=
    (def_tok _ _).and ((def_succ _ _).and (def_tok _ _))
  refine inner.exs.congr fun M v => ?_
  simp only [ENeg, Sum.elim_inr]
  constructor
  · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, h⟩
  · rintro ⟨q, e, h⟩; exact ⟨![q, e], h⟩

theorem def_eDig (a : α) : Def tokLang α fun M v => EDig M (v a) := by
  have inner : Def tokLang (α ⊕ Fin 3) fun M v =>
      TokAt M .eT (v (.inr 0)) ∧ (v (.inr 1)).val = (v (.inr 0)).val + 2 ∧
      (v (.inr 1)).val + (v (.inl a)).val = (v (.inr 2)).val ∧ TokAt M (.b true) (v (.inr 2)) :=
    (def_tok _ _).and ((def_addC _ _ 2).and ((Def.add _ _ _).and (def_tok _ _)))
  refine inner.exs.congr fun M v => ?_
  simp only [EDig, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, xs 2, h⟩
  · rintro ⟨s, r, q, h⟩; exact ⟨![s, r, q], h⟩

theorem def_oDig (a b : α) : Def tokLang α fun M v => ODig M (v a) (v b) := Def.bit a b

theorem def_inTemAt (a : α) : Def tokLang α fun M v => InTemAt M (v a) := by
  have hL : Def tokLang (Option α) fun M v => LDig M (v none) := def_lDig none
  have hE : Def tokLang (Option α) fun M v => EDig M (v none) := def_eDig none
  have hO : Def tokLang (Option α) fun M v => ODig M (v (some a)) (v none) := def_oDig _ _
  have c1 := def_lNeg.not.and (def_eNeg.not.and (def_addOK (X := fun M _ j => LDig M j)
      (Y := fun M v j => ODig M (v a) j) (Z := fun M _ j => EDig M j) hL hO hE))
  have c2 := def_lNeg.and (def_eNeg.not.and (def_addOK (X := fun M _ j => LDig M j)
      (Y := fun M _ j => EDig M j) (Z := fun M v j => ODig M (v a) j) hL hE hO))
  have c3 := def_lNeg.and (def_eNeg.and (def_addOK (X := fun M _ j => EDig M j)
      (Y := fun M v j => ODig M (v a) j) (Z := fun M _ j => LDig M j) hE hO hL))
  exact ((def_sliceIdx none (some a)).ex.and (c1.or (c2.or c3))).congr fun M v => Iff.rfl

end FO

/-! ### Meaning on token structures of instances -/

theorem toks_getElem_E (i : Instance) (q : ℕ) :
    (toks i)[posT i + 1 + q]? = (partE i)[q]? := by
  have := toks_getElem_C i ((partC i).length + 1 + q)
  rw [List.getElem?_append_right (by omega),
    show (partC i).length + 1 + q - (partC i).length = q + 1 by omega,
    List.getElem?_cons_succ] at this
  rw [← this]; congr 1; simp [posT]; omega

theorem partA_eq (i : Instance) :
    partA i = Tok.b (decide (i.db.start < 0)) :: i.db.start.natAbs.bits.map Tok.b := by
  simp [partA, encIntBin_apply]

theorem partE_eq (i : Instance) :
    partE i = Tok.b (decide (i.time < 0)) :: i.time.natAbs.bits.map Tok.b := by
  simp [partE, encIntBin_apply]

theorem posL_eq (i : Instance) : posL i = 1 + i.db.start.natAbs.bits.length := by
  simp [posL, partA_eq]; omega

theorem testBit_eq_getD (n j : ℕ) : n.testBit j = n.bits.getD j false := by
  rw [Nat.testBit_eq_inth]; rfl

theorem testBit_iff_lt (n j : ℕ) : n.testBit j = true ↔
    ∃ h : j < n.bits.length, n.bits[j] = true := by
  rw [testBit_eq_getD]
  constructor
  · intro h
    by_cases hj : j < n.bits.length
    · exact ⟨hj, by simpa [List.getD_eq_getElem?_getD, hj] using h⟩
    · simp [List.getD_eq_getElem?_getD, hj] at h
  · rintro ⟨hj, h⟩; simpa [List.getD_eq_getElem?_getD, hj] using h

theorem lt_two_pow_bits (n : ℕ) : n < 2 ^ n.bits.length := by
  simpa [Nat.size_eq_bits_len] using Nat.lt_size_self n

theorem lt_two_pow_sub_three : ∀ n, 6 ≤ n → n < 2 ^ (n - 3) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 3 = (n - 3) + 1 by omega, pow_succ]; omega

variable {M : Ordered.Structure tokLang} {i : Instance}

theorem lNeg_iff (hM : RepW M (toks i)) : LNeg M ↔ i.db.start < 0 := by
  have h0 : 0 < posL i := by rw [posL_eq]; omega
  have := toks_getElem_A i h0
  rw [partA_eq] at this; simp only [List.getElem?_cons_zero] at this
  simp only [LNeg, hM.2]
  constructor
  · rintro ⟨z, hz, h⟩
    rw [hz, this] at h; simpa using h
  · intro h
    exact ⟨⟨0, by have := hM.1; omega⟩, rfl, by rw [this]; simp [h]⟩

theorem lDig_iff (hM : RepW M (toks i)) (j : M) :
    LDig M j ↔ i.db.start.natAbs.testBit j.val = true := by
  rw [testBit_iff_lt]
  simp only [LDig, hM.2, toks_eL]
  constructor
  · rintro ⟨q, e, hq, he, hqe, hb⟩
    rw [Fin.lt_def, he, posL_eq] at hqe
    rw [toks_getElem_A i (by rw [posL_eq]; omega), partA_eq, hq,
      List.getElem?_cons_succ, List.getElem?_map] at hb
    have hj : j.val < i.db.start.natAbs.bits.length := by omega
    rw [List.getElem?_eq_getElem hj] at hb
    exact ⟨hj, by simpa using hb⟩
  · rintro ⟨hj, hb⟩
    have hL : posL i < M.size := by have := posS_lt_size hM; simp [posS] at this; omega
    refine ⟨⟨j.val + 1, by rw [posL_eq] at hL; omega⟩, ⟨posL i, hL⟩, rfl, rfl,
      by rw [Fin.lt_def]; have := posL_eq i; simp only; omega, ?_⟩
    show (toks i)[j.val + 1]? = some (Tok.b true)
    have hp := posL_eq i
    rw [toks_getElem_A i (by omega), partA_eq, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_eq_getElem hj, hb]; rfl

theorem toks_eT (i : Instance) (q : ℕ) : (toks i)[q]? = some Tok.eT ↔ q = posT i := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · by_cases h1 : q < posL i
      · rw [toks_getElem_A i h1] at h
        obtain ⟨y, h'⟩ := mem_partA (List.mem_of_getElem? h); cases h'
      by_cases h2 : q = posL i
      · rw [h2, toks_getElem_L] at h; cases h
      obtain ⟨q', rfl⟩ : ∃ q', q = posL i + 1 + q' := ⟨q - posL i - 1, by omega⟩
      rw [toks_getElem_B] at h
      split_ifs at h with h3 h4
      · rcases mem_partB (List.mem_of_getElem? h) with h' | h' | h' | ⟨y, h'⟩ <;> cases h'
      · cases h
      · rw [List.getElem?_append_left (by simp [posT, posS] at hlt; omega)] at h
        rcases mem_partC (List.mem_of_getElem? h) with h' | ⟨y, h'⟩ <;> cases h'
    · obtain ⟨q', rfl⟩ : ∃ q', q = posT i + 1 + q' := ⟨q - posT i - 1, by omega⟩
      rw [toks_getElem_E] at h
      obtain ⟨y, h'⟩ := mem_partE (List.mem_of_getElem? h); cases h'
  · rintro rfl; exact toks_eT_at i

theorem eNeg_iff (hM : RepW M (toks i)) : ENeg M ↔ i.time < 0 := by
  have hT := posT_lt_size hM
  have e := toks_getElem_E i 0
  rw [partE_eq] at e; simp only [List.getElem?_cons_zero, Nat.add_zero] at e
  simp only [ENeg, hM.2, toks_eT]
  constructor
  · rintro ⟨s, q, hs, hq, h⟩
    rw [hq, hs, e] at h; simpa using h
  · intro h
    have hsz := hM.1; rw [length_toks, partE_eq] at hsz; simp at hsz
    exact ⟨⟨posT i, hT⟩, ⟨posT i + 1, by omega⟩, rfl, rfl, by rw [e]; simp [h]⟩

theorem eDig_iff (hM : RepW M (toks i)) (j : M) :
    EDig M j ↔ i.time.natAbs.testBit j.val = true := by
  have hT := posT_lt_size hM
  rw [testBit_iff_lt]
  simp only [EDig, hM.2, toks_eT]
  constructor
  · rintro ⟨s, r, q, hs, hr, hq, hb⟩
    rw [← hq, hr, hs, show posT i + 2 + j.val = posT i + 1 + (j.val + 1) by omega,
      toks_getElem_E, partE_eq, List.getElem?_cons_succ, List.getElem?_map] at hb
    have hj : j.val < i.time.natAbs.bits.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
    rw [List.getElem?_eq_getElem hj] at hb
    exact ⟨hj, by simpa using hb⟩
  · rintro ⟨hj, hb⟩
    have hsz := hM.1; rw [length_toks, partE_eq] at hsz; simp at hsz
    refine ⟨⟨posT i, hT⟩, ⟨posT i + 2, by omega⟩, ⟨posT i + 2 + j.val, by omega⟩, rfl, rfl, rfl, ?_⟩
    show (toks i)[posT i + 2 + j.val]? = some (Tok.b true)
    rw [show posT i + 2 + j.val = posT i + 1 + (j.val + 1) by omega, toks_getElem_E, partE_eq,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hj, hb]; rfl

theorem size_bounds (hM : RepW M (toks i)) :
    i.db.start.natAbs < 2 ^ (M.size - 3) ∧ i.time.natAbs < 2 ^ (M.size - 3) ∧
      M.size < 2 ^ (M.size - 3) := by
  have hsz := hM.1
  rw [length_toks, partE_eq] at hsz
  simp only [posT, posS, posL_eq, List.length_cons, List.length_map] at hsz
  have h1 := lt_two_pow_bits i.db.start.natAbs
  have h2 := lt_two_pow_bits i.time.natAbs
  refine ⟨lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)),
    lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)),
    lt_two_pow_sub_three _ (by omega)⟩

theorem inTemAt_iff (hM : RepW M (toks i)) (o : M) :
    InTemAt M o ↔ o.val < i.db.slices.length ∧ i.time = i.db.start + o.val := by
  obtain ⟨b1, b2, b3⟩ := size_bounds hM
  have ho : o.val < 2 ^ (M.size - 3) := by have := o.isLt; omega
  have hp : 2 ^ (M.size - 3) * 2 ≤ 2 ^ M.size := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : ∀ j : M, LDig M j ↔ i.db.start.natAbs.testBit j.val = true := lDig_iff hM
  have hE : ∀ j : M, EDig M j ↔ i.time.natAbs.testBit j.val = true := eDig_iff hM
  have hO : ∀ j : M, ODig M o j ↔ o.val.testBit j.val = true := fun j => Iff.rfl
  have hex : (∃ p : M, SliceIdx M p o) ↔ o.val < i.db.slices.length := by
    constructor
    · rintro ⟨p, hp⟩; exact ((sliceIdx_iff hM p o).1 hp).1
    · intro h
      have := sStart_le_posS (i := i) (t := o.val) h.le
      have := posS_lt_size hM
      exact ⟨⟨sStart i o.val, by omega⟩, (sliceIdx_iff hM _ _).2 ⟨h, rfl⟩⟩
  simp only [InTemAt, hex, lNeg_iff hM, eNeg_iff hM,
    addOK_iff hL (hO) hE (by omega) (by omega),
    addOK_iff hL hE hO (by omega) (by omega),
    addOK_iff hE hO hL (by omega) (by omega)]
  refine and_congr_right fun _ => ?_
  rcases le_or_gt 0 i.db.start with h1 | h1 <;> rcases le_or_gt 0 i.time with h2 | h2
  · have e1 := Int.natAbs_of_nonneg h1
    have e2 := Int.natAbs_of_nonneg h2
    constructor
    · rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> [omega; omega; omega]
    · intro h; left; refine ⟨by omega, by omega, by omega⟩
  · have e1 := Int.natAbs_of_nonneg h1
    have e2 := Int.ofNat_natAbs_of_nonpos h2.le
    constructor
    · rintro (⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> [omega; omega; omega]
    · intro h; omega
  · have e1 := Int.ofNat_natAbs_of_nonpos h1.le
    have e2 := Int.natAbs_of_nonneg h2
    constructor
    · rintro (⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩) <;> [omega; omega; omega]
    · intro h; right; left; refine ⟨h1, by omega, by omega⟩
  · have e1 := Int.ofNat_natAbs_of_nonpos h1.le
    have e2 := Int.ofNat_natAbs_of_nonpos h2.le
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩) <;> [omega; omega; omega]
    · intro h; right; right; refine ⟨h1, h2, by omega⟩

end Proof
