import Proof.FactorsB

/-!
# The words of `K`
-/

namespace Proof

open Classical Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

instance : Inhabited (Letter k St) :=
  ⟨⟨none, ⟨fun _ => none, fun _ => false, .out, false⟩, none, none, fun _ => none, none, none, false⟩⟩

/-- Decoding letters. -/
noncomputable def decodeL (c : ℕ) : Letter k St :=
  if h : ∃ l : Letter k St, code k St l = c then h.choose else default

lemma decodeL_code (l : Letter k St) : decodeL (k := k) (St := St) (code k St l) = l := by
  have h : ∃ l' : Letter k St, code k St l' = code k St l := ⟨l, rfl⟩
  simp only [decodeL, h, dite_true]
  exact code_inj h.choose_spec

/-- The letters allowed in the prefix. -/
def PreP (q0 : St) (x : List Bool) (q : ℕ) (l : Letter k St) : Prop :=
  Sane q0 l ∧ l.init = true ∧ l.mid.trk = trkOf x q ∧ l.mid.inHead = decide (q = 1) ∧
    (q = 0 → l.left = none)

/-- The conditions describing the words of `K`. -/
structure KCond (q0 : St) (x : List Bool) (m B : ℕ) (β : ℕ → ℕ → Bool) (ls : ℕ → Letter k St) :
    Prop where
  hB : x.length + 3 ≤ B
  pbits : ∀ q < x.length + 2, ∀ r < m, β q r = q.testBit r
  plet : ∀ q < x.length + 2, PreP q0 x q (ls q)
  sane : ∀ b < B, Sane q0 (ls b)
  lbits : ∀ r < m, β (B - 1) r = true
  lacc : Sane q0 (ls (B - 1)) ∧ (ls (B - 1)).state = none ∧ (ls (B - 1)).out = some true

lemma slice_full (w : List ℕ) : slice w 0 w.length = w := by simp [slice]

variable (q0 : St) {x : List Bool} {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St}

theorem kpat_of (hm : 0 < m) (h : KCond q0 x m B β ls) :
    LinLang (kpat k St q0 m x) (encW m B β ls) := by
  set w := encW m B β ls with hw
  have hlen : w.length = B * (m + 1) + 2 := encW_length m B β ls
  obtain ⟨d, hd⟩ : ∃ d, B = x.length + 3 + d := ⟨B - (x.length + 3), by have := h.hB; omega⟩
  have e1 : B * (m + 1) = (x.length + 2) * (m + 1) + d * (m + 1) + (m + 1) := by rw [hd]; ring
  have hB1 : B - 1 = x.length + 2 + d := by omega
  have e2 : 1 + (x.length + 2) * (m + 1) + d * (m + 1) = 1 + (B - 1) * (m + 1) + 0 := by rw [hB1]; ring
  rw [← slice_full w, show w.length = (1 + (x.length + 2) * (m + 1)) + d * (m + 1) + 1 + (m + 1) by omega,
    slice_dec3 _ _ _ _ _ (by omega), kpat, linLang_split3]
  refine ⟨_, _, _, _, rfl, lin_fpat_slice (by omega) fun i hi => ?_, sub_slice fun q hq => ?_, ?_,
    lin_fpat_slice (by omega) fun i hi => ?_⟩
  · -- the prefix
    rw [Nat.zero_add]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hw, encW_first]; simp [kpre]
    have hq : (i - 1) / (m + 1) < x.length + 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hr : (i - 1) % (m + 1) ≤ m := by
      have := Nat.mod_lt (i - 1) (show m + 1 > 0 by omega); omega
    have hi' : i = 1 + (i - 1) / (m + 1) * (m + 1) + (i - 1) % (m + 1) := by
      have := Nat.div_add_mod' (i - 1) (m + 1); omega
    obtain ⟨q, r, hq2, hr2, rfl⟩ : ∃ q r, q < x.length + 2 ∧ r ≤ m ∧ i = 1 + q * (m + 1) + r :=
      ⟨_, _, hq, hr, hi'⟩
    clear hq hr hi'
    have hmod : (1 + q * (m + 1) + r - 1) % (m + 1) = r := by
      rw [show 1 + q * (m + 1) + r - 1 = r + (m + 1) * q by ring_nf; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (1 + q * (m + 1) + r - 1) / (m + 1) = q := by
      rw [show 1 + q * (m + 1) + r - 1 = r + (m + 1) * q by ring_nf; omega,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
    rw [hw, encW_block (by have := h.hB; omega) hr2]
    simp only [kpre, show 1 + q * (m + 1) + r ≠ 0 by omega, if_false, hmod, hdiv]
    split_ifs with h1
    · rw [h.pbits _ hq2 _ h1]; simp
    · simp only [preSet, code_mem_lset]; exact h.plet _ hq2
  · -- the middle
    rcases encW_interior (m := m) (B := B) (β := β) (ls := ls)
      (p := 0 + (1 + (x.length + 2) * (m + 1)) + q) (by omega) (by omega) with ⟨r, hr, y, hy⟩ | ⟨c, hc, -, hy⟩
    · rw [hy, List.mem_append, mem_allBits]; exact Or.inl ⟨r, hr, y, rfl⟩
    · rw [hy, List.mem_append, lamS, code_mem_lset]; exact Or.inr (h.sane c hc)
  · -- bit 0 of the last block
    rw [show 0 + (1 + (x.length + 2) * (m + 1)) + d * (m + 1) = 1 + (B - 1) * (m + 1) + 0 by omega,
      encW_bit _ _ _ _ (by omega) hm, h.lbits 0 hm]; simp
  · -- the end
    by_cases hi1 : i + 1 < m
    · rw [show 0 + (1 + (x.length + 2) * (m + 1)) + d * (m + 1) + 1 + i = 1 + (B - 1) * (m + 1) + (i + 1)
        by omega, encW_bit _ _ _ _ (by omega) hi1, h.lbits _ hi1]
      simp [kpost, hi1]
    by_cases hi2 : i + 1 = m
    · rw [show 0 + (1 + (x.length + 2) * (m + 1)) + d * (m + 1) + 1 + i = 1 + (B - 1) * (m + 1) + m
        by omega, encW_letter _ _ _ _ (by omega)]
      simp only [kpost, hi2, lt_irrefl, if_false, if_true, lamA]
      rw [code_mem_lset]
      exact h.lacc
    · rw [show 0 + (1 + (x.length + 2) * (m + 1)) + d * (m + 1) + 1 + i = B * (m + 1) + 1 by omega,
        encW_last]
      simp [kpost, hi1, hi2]

end Proof

namespace Proof

open Classical Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]
variable (q0 : St) {x : List Bool} {m : ℕ}

lemma mem_lamS_lamAll {c : ℕ} (h : c ∈ lamS k St q0) : c ∈ lamAll k St := by
  obtain ⟨l, -, rfl⟩ := mem_lset.mp h
  simp [lamAll, code_mem_lset]

lemma not_bit_of_lamAll {c r : ℕ} (h : c ∈ lamAll k St) : c ∉ bitAt (k := k) (St := St) r := by
  obtain ⟨l, -, rfl⟩ := mem_lset.mp h
  rw [mem_bitAt]; rintro ⟨y, hy⟩; exact code_ne_bitC _ _ _ hy

/-- The shape of the words of `K`. -/
theorem kpat_interior (hm : 0 < m) {w : List ℕ} (hw : LinLang (kpat k St q0 m x) w) :
    2 ≤ w.length ∧ w.getD 0 0 = hashC ∧ w.getD (w.length - 1) 0 = hashC ∧
    ∀ p, 1 ≤ p → p + 2 ≤ w.length → w.getD p 0 ∈ allBits (k := k) (St := St) m ++ lamS k St q0 := by
  rw [kpat, linLang_split3] at hw
  obtain ⟨u1, v, a, u3, rfl, hu1, hv, ha, hu3⟩ := hw
  obtain ⟨hu1l, hu1p⟩ := (linLang_fpat _ _ _).mp hu1
  obtain ⟨hu3l, hu3p⟩ := (linLang_fpat _ _ _).mp hu3
  simp only [List.mem_singleton] at ha
  subst ha
  set P1 := 1 + (x.length + 2) * (m + 1) with hP1
  set w := u1 ++ v ++ [bitC k St 0 true] ++ u3 with hwdef
  have hN : w.length = P1 + v.length + 1 + (m + 1) := by rw [hwdef, length_app4, hu1l, hu3l]
  have hP1m : m + 2 ≤ P1 := by
    have : 1 * (m + 1) ≤ (x.length + 2) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have pa : ∀ p < P1, w.getD p 0 ∈ kpre k St q0 m x p := fun p hp => by
    rw [hwdef, getD_app4_1 _ _ _ _ (by omega)]; exact hu1p p hp
  have pb : ∀ q < v.length, w.getD (P1 + q) 0 ∈ allBits (k := k) (St := St) m ++ lamS k St q0 :=
    fun q hq => by
      rw [hwdef, ← hu1l, getD_app4_2 _ _ _ _ hq]
      exact hv _ (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  have pc : w.getD (P1 + v.length) 0 = bitC k St 0 true := by
    rw [hwdef, ← hu1l, getD_app4_3]
  have pd : ∀ i < m + 1, w.getD (P1 + v.length + 1 + i) 0 ∈ kpost k St q0 m i := fun i hi => by
    rw [hwdef, ← hu1l, getD_app4_4]; exact hu3p i hi
  refine ⟨by omega, by simpa [kpre] using pa 0 (by omega), ?_, fun p hp1 hp2 => ?_⟩
  · have := pd m (by omega)
    rw [show P1 + v.length + 1 + m = w.length - 1 by omega] at this
    simpa [kpost] using this
  rcases Nat.lt_or_ge p P1 with h1 | h1
  · have := pa p h1
    simp only [kpre, show p ≠ 0 by omega, if_false] at this
    split_ifs at this with h2
    · rw [List.mem_singleton] at this
      rw [this, List.mem_append, mem_allBits]; exact Or.inl ⟨_, h2, _, rfl⟩
    · rw [List.mem_append]; right
      obtain ⟨l, hl, he⟩ := mem_lset.mp this
      rw [← he, lamS, code_mem_lset]; exact hl.1
  rcases Nat.lt_or_ge p (P1 + v.length) with h2 | h2
  · have := pb (p - P1) (by omega); rwa [show P1 + (p - P1) = p by omega] at this
  rcases Nat.eq_or_lt_of_le h2 with h3 | h3
  · rw [← h3, pc, List.mem_append, mem_allBits]; exact Or.inl ⟨0, hm, _, rfl⟩
  · have := pd (p - (P1 + v.length) - 1) (by omega)
    rw [show P1 + v.length + 1 + (p - (P1 + v.length) - 1) = p by omega] at this
    simp only [kpost] at this
    split_ifs at this with h4 h5
    · rw [List.mem_singleton] at this
      rw [this, List.mem_append, mem_allBits]; exact Or.inl ⟨_, h4, _, rfl⟩
    · rw [List.mem_append]; right
      obtain ⟨l, hl, he⟩ := mem_lset.mp this
      rw [← he, lamS, code_mem_lset]; exact hl.1
    · omega

theorem kpat_struct (hm : 0 < m) {w : List ℕ} (hw : LinLang (kpat k St q0 m x) w)
    (hno : ¬ ∃ g, g <:+: w ∧ ∃ P ∈ f6pats k St m, LinLang P g) :
    ∃ B β, ∃ ls : ℕ → Letter k St, w = encW m B β ls ∧ KCond q0 x m B β ls := by
  rw [kpat, linLang_split3] at hw
  obtain ⟨u1, v, a, u3, rfl, hu1, hv, ha, hu3⟩ := hw
  obtain ⟨hu1l, hu1p⟩ := (linLang_fpat _ _ _).mp hu1
  obtain ⟨hu3l, hu3p⟩ := (linLang_fpat _ _ _).mp hu3
  simp only [List.mem_singleton] at ha
  subst ha
  set P1 := 1 + (x.length + 2) * (m + 1) with hP1
  set w := u1 ++ v ++ [bitC k St 0 true] ++ u3 with hwdef
  have hN : w.length = P1 + v.length + 1 + (m + 1) := by rw [hwdef, length_app4, hu1l, hu3l]
  have hP1m : m + 2 ≤ P1 := by
    have : 1 * (m + 1) ≤ (x.length + 2) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- positions
  have pa : ∀ p < P1, w.getD p 0 ∈ kpre k St q0 m x p := fun p hp => by
    rw [hwdef, getD_app4_1 _ _ _ _ (by omega)]; exact hu1p p hp
  have pb : ∀ q < v.length, w.getD (P1 + q) 0 ∈ allBits (k := k) (St := St) m ++ lamS k St q0 :=
    fun q hq => by
      rw [hwdef, ← hu1l, getD_app4_2 _ _ _ _ hq]
      exact hv _ (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  have pc : w.getD (P1 + v.length) 0 = bitC k St 0 true := by
    rw [hwdef, ← hu1l, getD_app4_3]
  have pd : ∀ i < m + 1, w.getD (P1 + v.length + 1 + i) 0 ∈ kpost k St q0 m i := fun i hi => by
    rw [hwdef, ← hu1l, getD_app4_4]; exact hu3p i hi
  -- interior letters are bits or sane letters
  have hint : ∀ p, 1 ≤ p → p + 2 ≤ w.length →
      w.getD p 0 ∈ allBits (k := k) (St := St) m ++ lamS k St q0 := by
    intro p hp1 hp2
    rcases Nat.lt_or_ge p P1 with h1 | h1
    · have := pa p h1
      simp only [kpre, show p ≠ 0 by omega, if_false] at this
      split_ifs at this with h2
      · rw [List.mem_singleton] at this
        rw [this, List.mem_append, mem_allBits]; exact Or.inl ⟨_, h2, _, rfl⟩
      · rw [List.mem_append]; right
        obtain ⟨l, hl, he⟩ := mem_lset.mp this
        rw [← he, lamS, code_mem_lset]; exact hl.1
    rcases Nat.lt_or_ge p (P1 + v.length) with h2 | h2
    · have := pb (p - P1) (by omega); rwa [show P1 + (p - P1) = p by omega] at this
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · rw [← h3, pc, List.mem_append, mem_allBits]; exact Or.inl ⟨0, hm, _, rfl⟩
    · have := pd (p - (P1 + v.length) - 1) (by omega)
      rw [show P1 + v.length + 1 + (p - (P1 + v.length) - 1) = p by omega] at this
      simp only [kpost] at this
      split_ifs at this with h4 h5
      · rw [List.mem_singleton] at this
        rw [this, List.mem_append, mem_allBits]; exact Or.inl ⟨_, h4, _, rfl⟩
      · rw [List.mem_append]; right
        obtain ⟨l, hl, he⟩ := mem_lset.mp this
        rw [← he, lamS, code_mem_lset]; exact hl.1
      · omega
  -- factors of length two
  have pair : ∀ p, p + 2 ≤ w.length → ∀ P ∈ f6pats k St m, ∀ f : ℕ → List ℕ, P = fpat 2 f →
      w.getD p 0 ∈ f 0 → w.getD (p + 1) 0 ∈ f 1 → False := by
    intro p hp P hP f hPf h0 h1
    apply hno
    obtain ⟨g, hg, hl⟩ := (infix_fpat 2 f w).mpr ⟨p, hp, fun i hi => by
      rcases i with _ | _ | i
      · simpa using h0
      · simpa using h1
      · omega⟩
    exact ⟨g, hg, P, hP, hPf ▸ hl⟩
  -- the role of each interior position
  have hrole : ∀ p, 1 ≤ p → p + 2 ≤ w.length →
      ((p - 1) % (m + 1) < m → w.getD p 0 ∈ bitAt (k := k) (St := St) ((p - 1) % (m + 1))) ∧
      ((p - 1) % (m + 1) = m → w.getD p 0 ∈ lamS k St q0) := by
    intro p hp1 hp2
    induction p with
    | zero => omega
    | succ p ih =>
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · -- the first bit
        have := pa 1 (by omega)
        simp only [kpre, show (1 : ℕ) ≠ 0 by omega, if_false, Nat.sub_self, Nat.zero_mod,
          Nat.zero_div, hm, if_true, List.mem_singleton] at this
        refine ⟨fun _ => by rw [this, mem_bitAt]; exact ⟨_, rfl⟩, fun h => ?_⟩
        simp at h; omega
      obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
      have hi := hint (p + 1) (by omega) hp2
      have hmod : (p + 1 - 1) % (m + 1) = if (p - 1) % (m + 1) = m then 0 else (p - 1) % (m + 1) + 1 := by
        have h1 := Nat.mod_lt (p - 1) (show m + 1 > 0 by omega)
        rw [show p + 1 - 1 = (p - 1) + 1 by omega, Nat.add_mod]
        split_ifs with h
        · rw [h, Nat.one_mod_eq_one.mpr (by omega), show m + 1 = (m + 1) by rfl, Nat.mod_self]
        · rw [Nat.one_mod_eq_one.mpr (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases hr : (p - 1) % (m + 1) = m
      · -- after a letter: a bit 0
        have hl := ih2 hr
        rw [hmod, if_pos hr]
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rw [List.mem_append, mem_allBits] at hi
        rcases hi with ⟨r, hr', y, hy⟩ | hi
        · rcases Nat.eq_zero_or_pos r with rfl | hr0
          · rw [hy, mem_bitAt]; exact ⟨_, rfl⟩
          · exact (pair p (by omega) (f6a k St m) (by simp [f6pats]) _ rfl (by simpa using mem_lamS_lamAll q0 hl)
              (by
                simp only [show (1 : ℕ) ≠ 0 by omega, if_false, List.mem_append, List.mem_flatMap,
                  List.mem_range]
                exact Or.inr ⟨r, hr', by rw [if_neg (show r ≠ 0 by omega), hy, mem_bitAt]; exact ⟨_, rfl⟩⟩)).elim
        · exact (pair p (by omega) (f6a k St m) (by simp [f6pats]) _ rfl (by simpa using mem_lamS_lamAll q0 hl)
            (by
              simp only [show (1 : ℕ) ≠ 0 by omega, if_false, List.mem_append]
              exact Or.inl (mem_lamS_lamAll q0 hi))).elim
      · have hb := ih1 (by have := Nat.mod_lt (p - 1) (show m + 1 > 0 by omega); omega)
        rw [hmod, if_neg hr]
        by_cases hlast : (p - 1) % (m + 1) + 1 = m
        · -- after the last bit: a letter
          refine ⟨fun h => by omega, fun _ => ?_⟩
          rw [List.mem_append, mem_allBits] at hi
          rcases hi with ⟨r, hr', y, hy⟩ | hi
          · exact (pair p (by omega) (f6c k St m) (by simp [f6pats]) _ rfl
              (by simpa [show m - 1 = (p - 1) % (m + 1) by omega] using hb)
              (by simp only [show (1 : ℕ) ≠ 0 by omega, if_false]; rw [hy, mem_allBits];
                  exact ⟨r, hr', y, rfl⟩)).elim
          · exact hi
        · -- the next bit
          refine ⟨fun _ => ?_, fun h => by omega⟩
          rw [List.mem_append, mem_allBits] at hi
          rcases hi with ⟨r, hr', y, hy⟩ | hi
          · by_cases hrr : r = (p - 1) % (m + 1) + 1
            · rw [hy, ← hrr, mem_bitAt]; exact ⟨_, rfl⟩
            · exact (pair p (by omega) (f6b k St m ((p - 1) % (m + 1)))
                (by simp only [f6pats, List.mem_cons, List.mem_map, List.mem_range]
                    exact Or.inr (Or.inr ⟨_, by omega, rfl⟩)) _ rfl
                (by simpa using hb)
                (by
                  simp only [show (1 : ℕ) ≠ 0 by omega, if_false, List.mem_append, List.mem_flatMap,
                    List.mem_range]
                  exact Or.inr ⟨r, hr', by rw [if_neg hrr, hy, mem_bitAt]; exact ⟨_, rfl⟩⟩)).elim
          · exact (pair p (by omega) (f6b k St m ((p - 1) % (m + 1)))
                (by simp only [f6pats, List.mem_cons, List.mem_map, List.mem_range]
                    exact Or.inr (Or.inr ⟨_, by omega, rfl⟩)) _ rfl
                (by simpa using hb)
                (by
                  simp only [show (1 : ℕ) ≠ 0 by omega, if_false, List.mem_append]
                  exact Or.inl (mem_lamS_lamAll q0 hi))).elim
  -- the last letter
  have hlastL : w.getD (w.length - 2) 0 ∈ lamS k St q0 := by
    have := pd (m - 1) (by omega)
    rw [show P1 + v.length + 1 + (m - 1) = w.length - 2 by omega] at this
    simp only [kpost, show ¬ (m - 1 + 1 < m) by omega, show m - 1 + 1 = m by omega, lt_irrefl,
      if_false, if_true, lamA] at this
    obtain ⟨l, hl, he⟩ := mem_lset.mp this
    rw [← he, lamS, code_mem_lset]; exact hl.1
  have hmodN : (w.length - 2 - 1) % (m + 1) = m := by
    have h1 := hrole (w.length - 2) (by omega) (by omega)
    have h2 := Nat.mod_lt (w.length - 2 - 1) (show m + 1 > 0 by omega)
    by_contra hc
    exact not_bit_of_lamAll (mem_lamS_lamAll q0 hlastL) (h1.1 (by omega))
  set B := (w.length - 2) / (m + 1) with hBdef
  have hNB : w.length = B * (m + 1) + 2 := by
    have h3 := Nat.div_add_mod' (w.length - 2 - 1) (m + 1)
    set K' := (w.length - 2 - 1) / (m + 1)
    have h4 : w.length - 2 = (K' + 1) * (m + 1) := by rw [Nat.add_mul, one_mul]; omega
    have hB : B = K' + 1 := by rw [hBdef, h4, Nat.mul_div_cancel _ (by omega)]
    rw [hB, ← h4]; omega
  let β : ℕ → ℕ → Bool := fun b r => decide (w.getD (1 + b * (m + 1) + r) 0 = bitC k St r true)
  let ls : ℕ → Letter k St := fun b => decodeL (w.getD (1 + b * (m + 1) + m) 0)
  have heq : w = encW m B β ls := by
    apply List.ext_getElem (by rw [encW_length, hNB])
    intro p h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, encW_getD]
    split_ifs with g1 g2 g3 g4
    · subst g1; have := pa 0 (by omega); simpa [kpre] using this
    · have hp : p = 1 + (p - 1) / (m + 1) * (m + 1) + (p - 1) % (m + 1) := by
        have := Nat.div_add_mod' (p - 1) (m + 1); omega
      have hb := (hrole p (by omega) (by omega)).1 g3
      obtain ⟨y, hy⟩ := mem_bitAt.mp hb
      rw [hy]
      congr 1
      simp only [β]; rw [← hp, hy]
      cases y
      · symm; rw [decide_eq_false_iff_not]; intro h; exact absurd (bitC_inj h).2 (by simp)
      · simp
    · have hp : p = 1 + (p - 1) / (m + 1) * (m + 1) + m := by
        have := Nat.div_add_mod' (p - 1) (m + 1)
        have := Nat.mod_lt (p - 1) (show m + 1 > 0 by omega); omega
      have hl := (hrole p (by omega) (by omega)).2 (by
        have := Nat.mod_lt (p - 1) (show m + 1 > 0 by omega); omega)
      obtain ⟨l, -, he⟩ := mem_lset.mp hl
      simp only [ls]; rw [← hp, ← he, decodeL_code]
    · have := pd m (by omega)
      rw [show P1 + v.length + 1 + m = p by omega] at this
      simpa [kpost] using this
    · omega
  refine ⟨B, β, ls, heq, ?_⟩
  -- the conditions
  have hBn : x.length + 3 ≤ B := by
    have : (x.length + 3) * (m + 1) ≤ B * (m + 1) := by
      have e : (x.length + 3) * (m + 1) = 1 + (x.length + 2) * (m + 1) + m := by ring
      omega
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hpre : ∀ q < x.length + 2, ∀ r ≤ m,
      w.getD (1 + q * (m + 1) + r) 0 ∈ kpre k St q0 m x (1 + q * (m + 1) + r) := by
    intro q hq r hr
    apply pa
    have : (q + 1) * (m + 1) ≤ (x.length + 2) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    have e : (q + 1) * (m + 1) = q * (m + 1) + m + 1 := by ring
    omega
  have hmd : ∀ q r, r ≤ m → (1 + q * (m + 1) + r - 1) % (m + 1) = r ∧
      (1 + q * (m + 1) + r - 1) / (m + 1) = q := by
    intro q r hr
    rw [show 1 + q * (m + 1) + r - 1 = r + (m + 1) * q by ring_nf; omega]
    refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)], ?_⟩
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
  refine ⟨hBn, fun q hq r hr => ?_, fun q hq => ?_, fun b hb => ?_, fun r hr => ?_, ?_⟩
  · have h1 := hpre q hq r hr.le
    simp only [kpre, show 1 + q * (m + 1) + r ≠ 0 by omega, if_false, (hmd q r hr.le).1,
      (hmd q r hr.le).2, hr, if_true, List.mem_singleton] at h1
    have h2 : w.getD (1 + q * (m + 1) + r) 0 = bitC k St r (β q r) := by
      rw [heq]; exact encW_bit _ _ _ _ (by omega) hr
    rw [h1] at h2
    exact ((bitC_inj h2).2).symm
  · have h1 := hpre q hq m le_rfl
    simp only [kpre, show 1 + q * (m + 1) + m ≠ 0 by omega, if_false, (hmd q m le_rfl).1,
      (hmd q m le_rfl).2, lt_irrefl, preSet] at h1
    have h2 : w.getD (1 + q * (m + 1) + m) 0 = code k St (ls q) := by
      rw [heq]; exact encW_letter _ _ _ _ (by omega)
    rw [h2, code_mem_lset] at h1
    exact h1
  · have hp : 1 + b * (m + 1) + m + 2 ≤ w.length := by
      have : (b + 1) * (m + 1) ≤ B * (m + 1) := Nat.mul_le_mul_right _ (by omega)
      have e : (b + 1) * (m + 1) = b * (m + 1) + m + 1 := by ring
      omega
    have h1 := hint (1 + b * (m + 1) + m) (by omega) hp
    have h2 : w.getD (1 + b * (m + 1) + m) 0 = code k St (ls b) := by
      rw [heq]; exact encW_letter _ _ _ _ hb
    rw [h2, List.mem_append, mem_allBits, lamS, code_mem_lset] at h1
    rcases h1 with ⟨r, -, y, hy⟩ | h1
    · exact absurd hy (code_ne_bitC _ _ _)
    · exact h1
  · have e : 1 + (B - 1) * (m + 1) = P1 + v.length := by
      have e2 : (B - 1 + 1) * (m + 1) = (B - 1) * (m + 1) + m + 1 := by ring
      rw [show B - 1 + 1 = B by omega] at e2
      omega
    have h2 : w.getD (1 + (B - 1) * (m + 1) + r) 0 = bitC k St r (β (B - 1) r) := by
      rw [heq]; exact encW_bit _ _ _ _ (by omega) hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [Nat.add_zero, e, pc] at h2
      exact ((bitC_inj h2).2).symm
    · have h1 := pd (r - 1) (by omega)
      simp only [kpost, show r - 1 + 1 = r by omega, hr, if_true, List.mem_singleton] at h1
      rw [show P1 + v.length + 1 + (r - 1) = 1 + (B - 1) * (m + 1) + r by omega, h2] at h1
      exact ((bitC_inj h1).2)
  · have h2 : w.getD (w.length - 2) 0 = code k St (ls (B - 1)) := by
      rw [show w.length - 2 = 1 + (B - 1) * (m + 1) + m by
        have e2 : (B - 1 + 1) * (m + 1) = (B - 1) * (m + 1) + m + 1 := by ring
        rw [show B - 1 + 1 = B by omega] at e2
        omega]
      rw [heq]; exact encW_letter _ _ _ _ (by omega)
    have := pd (m - 1) (by omega)
    rw [show P1 + v.length + 1 + (m - 1) = w.length - 2 by omega, h2] at this
    simp only [kpost, show m - 1 + 1 = m by omega, lt_irrefl, if_false, if_true, lamA,
      code_mem_lset] at this
    exact this

end Proof
