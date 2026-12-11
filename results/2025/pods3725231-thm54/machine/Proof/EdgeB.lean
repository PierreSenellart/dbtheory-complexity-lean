import Proof.Abstract
import Proof.Tokens

/-!
# The Boolean edge test of the abstract graph

`edgeB` computes `NEdge` with natural-number arithmetic, from the number of clocks, the scale
`D`, the bound `K`, the slot names and the transitions of the instance.
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard

/-! ### Comparisons -/

def cmpN (op : Cmp) (x y : ℕ) : Bool :=
  encCmp_elim op (fun _ => decide (x = y)) (fun _ => decide (x < y)) (fun _ => decide (x ≤ y))
    (fun _ => decide (x ≥ y)) (fun _ => decide (x > y))

def cmpZ (op : Cmp) (x y : ℤ) : Bool :=
  encCmp_elim op (fun _ => decide (x = y)) (fun _ => decide (x < y)) (fun _ => decide (x ≤ y))
    (fun _ => decide (x ≥ y)) (fun _ => decide (x > y))

theorem cmpN_iff (op : Cmp) (x y : ℕ) : cmpN op x y = true ↔ op.holds (x : ℚ) (y : ℚ) := by
  cases op <;> simp [cmpN, encCmp_elim, encCmp_toSum, Cmp.holds]

theorem cmpZ_iff (op : Cmp) (x y : ℤ) : cmpZ op x y = true ↔ op.holds (x : ℚ) (y : ℚ) := by
  cases op <;> simp [cmpZ, encCmp_elim, encCmp_toSum, Cmp.holds]

/-- Comparing fractions through their cross products. -/
theorem cmp_frac (op : Cmp) {x y p q : ℚ} (hp : 0 < p) (hq : 0 < q) :
    op.holds (x / p) (y / q) ↔ op.holds (x * q) (y * p) := by
  rw [cmp_scale op (mul_pos hp hq)]
  have h1 : x / p * (p * q) = x * q := by field_simp
  have h2 : y / q * (p * q) = y * p := by field_simp
  rw [h1, h2]

/-! ### Guards -/

def cdefB (N : ℕ) (u : List ℕ) (z : ℕ) : Bool := decide (z < N) && (fld u (7 + 2 * z) != 0)

def avalB (u v : List ℕ) (z : ℕ) : ℕ := 2 * fld u (8 + 2 * z) + fld v 5

def atomB (N D : ℕ) (u v : List ℕ) (a : ℕ × Cmp × ℕ × ℕ) : Bool :=
  cdefB N u a.1 && cmpN a.2.1 (avalB u v a.1 * a.2.2.2) (a.2.2.1 * (2 * (N + 1) * D))

def guardB (N D : ℕ) (u v : List ℕ) (γ : ClockCond) : Bool :=
  (ctoks γ).all (fun t => (ctokAtoms t).all (fun a => cdefB N u a.1)) &&
    evalCT (atomB N D u v) (ctoks γ)

variable {T : Instance}

theorem absVal_add_apply (u v : List ℕ) (z : ℕ) :
    (absVal T u).add (absDelay T v) z =
      if cdefB T.numClocks u z = true then
        some ((avalB u v z : ℚ) / (2 * (T.numClocks + 1) * DD T)) else none := by
  simp only [Valuation.add_apply, absVal, cdefB, absDelay, avalB, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq]
  split_ifs with h
  · simp only [Option.map_some, Option.some.injEq]
    push_cast
    by_cases hD : (DD T : ℚ) = 0
    · simp [hD]
    · field_simp
  · rfl

theorem guardB_iff (hT : T.WellFormed) {τ : Transition} (hτ : τ ∈ T.trans) (u v : List ℕ) :
    guardB T.numClocks (DD T) u v τ.guard = true ↔
      ClockCond.Sat ((absVal T u).add (absDelay T v)) τ.guard := by
  have hD : (0 : ℚ) < DD T := by exact_mod_cast DD_pos hT
  have hgood := goodAtom hT hτ
  unfold guardB ClockCond.Sat
  rw [Bool.and_eq_true, evalCT_ctoks]
  have hsome : ∀ z, ((absVal T u).add (absDelay T v) z).isSome = cdefB T.numClocks u z := by
    intro z; rw [absVal_add_apply]; split_ifs with h <;> simp [h]
  refine and_congr ?_ ?_
  · rw [List.all_eq_true]
    constructor
    · intro h z hz
      obtain ⟨a, ha, rfl⟩ := mem_clocks_of hz
      rw [← atoms_ctoks, List.mem_flatMap] at ha
      obtain ⟨t, ht, hat⟩ := ha
      have := h t ht
      rw [List.all_eq_true] at this
      rw [hsome]; exact this a hat
    · intro h t ht
      rw [List.all_eq_true]
      intro a hat
      rw [← hsome]
      apply h
      apply atoms_clocks
      rw [← atoms_ctoks, List.mem_flatMap]
      exact ⟨t, ht, hat⟩
  · apply evalC_iff
    intro a ha
    obtain ⟨hz, hden, -⟩ := hgood a ha
    rw [absVal_add_apply]
    unfold atomB
    rw [Bool.and_eq_true]
    by_cases hc : cdefB T.numClocks u a.1 = true
    · simp only [hc, if_true, Option.some.injEq, exists_eq_left', true_and]
      rw [cmpN_iff]
      have hp : (0 : ℚ) < 2 * (T.numClocks + 1) * DD T := by positivity
      have hq : (0 : ℚ) < a.2.2.2 := by exact_mod_cast hden
      rw [cmp_frac a.2.1 hp hq]
      push_cast
      rfl
    · simp [hc]

/-! ### Predicates -/

def slotIdx (names : List ℕ) (A : ℕ) : Option ℕ :=
  (List.range names.length).find? fun s => names.getD s 0 == A

def attrB (N : ℕ) (names : List ℕ) (v : List ℕ) (a : ℕ × Cmp × ℤ × ℕ) : Bool :=
  (slotIdx names a.1).elim false fun s =>
    (fld v (7 + 2 * N + 4 * s) != 0) &&
      cmpZ a.2.1 ((if fld v (8 + 2 * N + 4 * s) = 0 then (fld v (9 + 2 * N + 4 * s) : ℤ)
        else -(fld v (9 + 2 * N + 4 * s) : ℤ)) * a.2.2.2)
        (a.2.2.1 * ((fld v (10 + 2 * N + 4 * s) : ℤ) + 1))

def predB (N : ℕ) (names : List ℕ) (v : List ℕ) (P : Pred) : Bool :=
  evalPT (fun R => decide (fld v 6 = R)) (attrB N names v) (ptoks P)

theorem predB_iff (hT : T.WellFormed) {τ : Transition} (hτ : τ ∈ T.trans) (v : List ℕ) :
    predB T.numClocks (slotNames T) v τ.pred = true ↔ Pred.Sat (absEv T v) τ.pred := by
  unfold predB
  rw [evalPT_ptoks]
  apply evalP_iff
  · intro R; simp [absEv, evOf]
  · intro a ha
    have hden := attrs_wf (hT.2.2 τ hτ).2.2.2.2.2.2 a ha
    simp only [absEv, evOf, attrB]
    rw [show (List.range (slotNames T).length).find? (fun s => (slotNames T).getD s 0 == a.1) =
      slotIdx (slotNames T) a.1 from rfl]
    cases hs : slotIdx (slotNames T) a.1 with
    | none => simp
    | some s =>
      simp only [Option.elim_some, slotOf, slotVal, Bool.and_eq_true, bne_iff_ne, ne_eq]
      by_cases hp : fld v (7 + 2 * T.numClocks + 4 * s) = 0
      · simp [hp]
      · simp only [hp, not_false_eq_true, true_and, if_false, Option.some.injEq,
          exists_eq_left']
        rw [cmpZ_iff]
        have hq : (0 : ℚ) < a.2.2.2 := by exact_mod_cast hden
        have hp' : (0 : ℚ) < (fld v (10 + 2 * T.numClocks + 4 * s) : ℚ) + 1 := by positivity
        rw [cmp_frac a.2.1 hp' hq]
        by_cases h8 : fld v (8 + 2 * T.numClocks + 4 * s) = 0 <;> simp [h8]

/-! ### Region equivalence on natural numbers -/

theorem nq_decomp {U : ℕ} (hU : 0 < U) (a : ℕ) :
    ⌊(a : ℚ) / U⌋ = ((a / U : ℕ) : ℤ) ∧ Int.fract ((a : ℚ) / U) = ((a % U : ℕ) : ℚ) / U := by
  have hUq : (0 : ℚ) < U := by exact_mod_cast hU
  apply floor_fract_of_eq (by positivity)
  · rw [div_lt_one hUq]; exact_mod_cast Nat.mod_lt a hU
  · have h := Nat.div_add_mod a U
    have : (a : ℚ) = U * ((a / U : ℕ) : ℚ) + ((a % U : ℕ) : ℚ) := by exact_mod_cast h.symm
    rw [Int.cast_natCast, this]; field_simp

theorem nq_lt {U : ℕ} (hU : 0 < U) (K a : ℕ) : (K : ℚ) < (a : ℚ) / U ↔ K * U < a := by
  have hUq : (0 : ℚ) < U := by exact_mod_cast hU
  rw [lt_div_iff₀ hUq]; exact_mod_cast Iff.rfl

theorem nq_le {U : ℕ} (hU : 0 < U) (K a : ℕ) : (a : ℚ) / U ≤ K ↔ a ≤ K * U := by
  have hUq : (0 : ℚ) < U := by exact_mod_cast hU
  rw [div_le_iff₀ hUq]; exact_mod_cast Iff.rfl

theorem beq0_iff (m n : ℕ) : ((m == 0) = (n == 0)) ↔ (m = 0 ↔ n = 0) := by
  rw [Bool.eq_iff_iff]; simp

def rrCore (N K U : ℕ) (dx dy : ℕ → Bool) (xa ya : ℕ → ℕ) : Bool :=
  (List.range N).all (fun z => (dx z == dy z) && (!(dx z && dy z) ||
    ((decide (K * U < xa z) == decide (K * U < ya z)) &&
      (!decide (xa z ≤ K * U) || ((xa z / U == ya z / U) &&
        ((xa z % U == 0) == (ya z % U == 0))))))) &&
  (List.range N).all (fun z => (List.range N).all (fun z' =>
    !(dx z && dx z' && dy z && dy z' && decide (xa z ≤ K * U) && decide (xa z' ≤ K * U)) ||
      (decide (xa z % U ≤ xa z' % U) == decide (ya z % U ≤ ya z' % U))))

theorem RR_nat_iff {N K U : ℕ} (hU : 0 < U) {x y : Valuation} {dx dy : ℕ → Bool}
    {xa ya : ℕ → ℕ}
    (hx : ∀ z < N, x z = if dx z = true then some ((xa z : ℚ) / U) else none)
    (hy : ∀ z < N, y z = if dy z = true then some ((ya z : ℚ) / U) else none) :
    RR N K x y ↔ rrCore N K U dx dy xa ya = true := by
  have hUq : (0 : ℚ) < U := by exact_mod_cast hU
  unfold rrCore RR
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, Bool.and_eq_false_iff, decide_eq_decide, decide_eq_false_iff_not,
    decide_eq_true_eq]
  have hfr : ∀ a a' : ℕ, Int.fract ((a : ℚ) / U) ≤ Int.fract ((a' : ℚ) / U) ↔ a % U ≤ a' % U := by
    intro a a'
    rw [(nq_decomp hU a).2, (nq_decomp hU a').2, div_le_div_iff_of_pos_right hUq]
    exact_mod_cast Iff.rfl
  have hf0 : ∀ a : ℕ, Int.fract ((a : ℚ) / U) = 0 ↔ a % U = 0 := by
    intro a
    rw [(nq_decomp hU a).2, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact_mod_cast h
      · exact absurd h hUq.ne'
    · intro h; left; exact_mod_cast h
  have hfl : ∀ a b : ℕ, ⌊(a : ℚ) / U⌋ = ⌊(b : ℚ) / U⌋ ↔ a / U = b / U := by
    intro a b; rw [(nq_decomp hU a).1, (nq_decomp hU b).1]; exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun z hz => ?_, fun z hz z' hz' => ?_⟩
    · have e1 := h1 z hz
      rw [hx z hz, hy z hz] at e1
      have hd : dx z = dy z := by
        cases hdx : dx z <;> cases hdy : dy z <;> simp_all
      refine ⟨hd, ?_⟩
      by_cases hb : dx z = true ∧ dy z = true
      · right
        obtain ⟨c1, c2⟩ := h2 z _ _ hz (by rw [hx z hz, if_pos hb.1])
          (by rw [hy z hz, if_pos hb.2])
        rw [nq_lt hU, nq_lt hU] at c1
        refine ⟨c1, ?_⟩
        by_cases hle : xa z ≤ K * U
        · right
          obtain ⟨d1, d2⟩ := c2 ((nq_le hU K (xa z)).mpr hle)
          rw [hfl] at d1; rw [hf0, hf0] at d2
          exact ⟨d1, (beq0_iff _ _).mpr d2⟩
        · left; exact hle
      · left
        cases hdx : dx z <;> cases hdy : dy z <;> simp_all
    · by_cases hb : dx z = true ∧ dx z' = true ∧ dy z = true ∧ dy z' = true ∧
          xa z ≤ K * U ∧ xa z' ≤ K * U
      · right
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
        have := h3 z z' _ _ _ _ hz hz' (by rw [hx z hz, if_pos b1]) (by rw [hx z' hz', if_pos b2])
          (by rw [hy z hz, if_pos b3]) (by rw [hy z' hz', if_pos b4])
          ((nq_le hU K _).mpr b5) ((nq_le hU K _).mpr b6)
        rw [hfr, hfr] at this
        exact this
      · left
        by_contra hc
        apply hb
        simp only [not_or, Bool.not_eq_false] at hc
        tauto
  · rintro ⟨h1, h2⟩
    refine ⟨fun z hz => ?_, fun z a b hz ha hb => ?_, fun z z' a a' b b' hz hz' ha ha' hb hb'
      hK hK' => ?_⟩
    · rw [hx z hz, hy z hz, (h1 z hz).1]
      split_ifs <;> simp
    · rw [hx z hz] at ha
      rw [hy z hz] at hb
      split_ifs at ha hb with hdx hdy
      cases ha; cases hb
      rcases (h1 z hz).2 with h | ⟨c1, c2⟩
      · exfalso; cases hh : dx z <;> cases hh' : dy z <;> simp_all
      · rw [nq_lt hU, nq_lt hU]
        refine ⟨c1, fun hle => ?_⟩
        rw [nq_le hU] at hle
        rcases c2 with c | ⟨d1, d2⟩
        · exact absurd hle c
        · rw [hfl, hf0, hf0]; exact ⟨d1, (beq0_iff _ _).mp d2⟩
    · rw [hx z hz] at ha
      rw [hx z' hz'] at ha'
      rw [hy z hz] at hb
      rw [hy z' hz'] at hb'
      split_ifs at ha ha' hb hb' with g1 g2 g3 g4
      cases ha; cases ha'; cases hb; cases hb'
      rw [nq_le hU] at hK hK'
      rw [hfr, hfr]
      rcases h2 z hz z' hz' with h | h
      · exfalso; simp_all
      · exact h

/-! ### The edge test -/

def memZ (Z : Finset ℕ) (z : ℕ) : Bool := (Z.sort (· ≤ ·)).any fun w => decide (w = z)

theorem memZ_iff (Z : Finset ℕ) (z : ℕ) : memZ Z z = true ↔ z ∈ Z := by
  simp [memZ]

def rrB (N K : ℕ) (Z : Finset ℕ) (u v : List ℕ) : Bool :=
  rrCore N K (2 * (N + 1)) (fun z => memZ Z z || cdefB N u z) (fun z => fld v (7 + 2 * z) != 0)
    (fun z => if memZ Z z then 0 else avalB u v z) (fun z => 2 * fld v (8 + 2 * z))

theorem rrB_iff (hT : T.WellFormed) (Z : Finset ℕ) (u v : List ℕ) :
    rrB T.numClocks (KK T) Z u v = true ↔
      RR T.numClocks (KK T) (scaleV (DD T) (Valuation.reset Z ((absVal T u).add (absDelay T v))))
        (scaleV (DD T) (absVal T v)) := by
  have hD : (0 : ℚ) < DD T := by exact_mod_cast DD_pos hT
  unfold rrB
  rw [RR_nat_iff (U := 2 * (T.numClocks + 1)) (by omega)]
  · intro z hz
    simp only [scaleV, Valuation.reset_apply]
    by_cases hZ : z ∈ Z
    · have : memZ Z z = true := (memZ_iff Z z).mpr hZ
      simp [hZ, this]
    · have : memZ Z z = false := by
        cases h : memZ Z z
        · rfl
        · exact absurd ((memZ_iff Z z).mp h) hZ
      simp only [hZ, if_false, this, Bool.false_or, Bool.false_eq_true]
      rw [absVal_add_apply]
      split_ifs with hc
      · simp only [Option.map_some, Option.some.injEq]
        push_cast; field_simp
      · rfl
  · intro z hz
    simp only [scaleV, absVal]
    by_cases hc : fld v (7 + 2 * z) = 0
    · simp [hc]
    · simp only [hz, ne_eq, hc, not_false_eq_true, and_self, if_true, Option.map_some,
        Option.some.injEq, bne_iff_ne]
      push_cast; field_simp

def dfltT : Transition := ⟨0, .top, .top, ∅, ∅, 0⟩

def stepB (N D K : ℕ) (names : List ℕ) (trans : List Transition) (u v : List ℕ) : Bool :=
  (fld u 0 == 0) && decide (fld v 3 < trans.length) && decide (fld v 4 < trans.length) &&
    ((trans.getD (fld v 3) dfltT).src == fld u 1) && ((trans.getD (fld v 4) dfltT).src == fld u 2) &&
    decide ((trans.getD (fld v 3) dfltT).labels = (trans.getD (fld v 4) dfltT).labels) &&
    decide (0 < fld v 5) &&
    predB N names v (trans.getD (fld v 3) dfltT).pred &&
    predB N names v (trans.getD (fld v 4) dfltT).pred &&
    guardB N D u v (trans.getD (fld v 3) dfltT).guard &&
    guardB N D u v (trans.getD (fld v 4) dfltT).guard &&
    (((fld v 0 == 0) &&
        decide ((trans.getD (fld v 3) dfltT).resets = (trans.getD (fld v 4) dfltT).resets) &&
        ((trans.getD (fld v 3) dfltT).dst == fld v 1) &&
        ((trans.getD (fld v 4) dfltT).dst == fld v 2) &&
        rrB N K (trans.getD (fld v 3) dfltT).resets u v) ||
      ((fld v 0 == 1) &&
        !decide ((trans.getD (fld v 3) dfltT).resets = (trans.getD (fld v 4) dfltT).resets)))

def edgeB (N D K : ℕ) (names : List ℕ) (trans : List Transition) (u v : List ℕ) : Bool :=
  stepB N D K names trans u v || ((fld u 0 == 1) && (fld v 0 == 2))

theorem getElem?_iff_getD {l : List Transition} {i : ℕ} {τ : Transition} :
    l[i]? = some τ ↔ i < l.length ∧ l.getD i dfltT = τ := by
  constructor
  · intro h
    have hi : i < l.length := by
      by_contra hc; rw [List.getElem?_eq_none (not_lt.mp hc)] at h; cases h
    refine ⟨hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, h]; rfl
  · rintro ⟨hi, rfl⟩
    rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]

theorem edgeB_iff (hT : T.WellFormed) (u v : List ℕ) :
    edgeB T.numClocks (DD T) (KK T) (slotNames T) T.trans u v = true ↔ NEdge T u v := by
  unfold edgeB NEdge
  rw [Bool.or_eq_true]
  refine or_congr ?_ (by simp)
  unfold stepB NStep
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, hi'⟩, hs⟩, hs'⟩, hl⟩, hd⟩, hp⟩, hp'⟩, hg⟩, hg'⟩, hr⟩ := h
    have hm := List.mem_of_getElem? (getElem?_iff_getD.mpr ⟨hi, rfl⟩)
    have hm' := List.mem_of_getElem? (getElem?_iff_getD.mpr ⟨hi', rfl⟩)
    refine ⟨h0, _, _, getElem?_iff_getD.mpr ⟨hi, rfl⟩, getElem?_iff_getD.mpr ⟨hi', rfl⟩, hs, hs',
      hl, hd, (predB_iff hT hm v).mp hp, (predB_iff hT hm' v).mp hp', (guardB_iff hT hm u v).mp hg,
      (guardB_iff hT hm' u v).mp hg', ?_⟩
    rcases hr with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, h3, h4, (rrB_iff hT _ u v).mp h5⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro ⟨h0, τ, τ', hτ, hτ', hs, hs', hl, hd, hp, hp', hg, hg', hr⟩
    obtain ⟨hi, rfl⟩ := getElem?_iff_getD.mp hτ
    obtain ⟨hi', rfl⟩ := getElem?_iff_getD.mp hτ'
    have hm := List.mem_of_getElem? hτ
    have hm' := List.mem_of_getElem? hτ'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, hi'⟩, hs⟩, hs'⟩, hl⟩, hd⟩, (predB_iff hT hm v).mpr hp⟩,
      (predB_iff hT hm' v).mpr hp'⟩, (guardB_iff hT hm u v).mpr hg⟩,
      (guardB_iff hT hm' u v).mpr hg'⟩, ?_⟩
    rcases hr with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, (rrB_iff hT _ u v).mpr h5⟩
    · exact Or.inr ⟨h1, h2⟩

end Memb
