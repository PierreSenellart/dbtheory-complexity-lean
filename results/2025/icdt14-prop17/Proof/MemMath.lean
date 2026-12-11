import Proof.MemSem

/-!
# The certificate is sound and complete

`RepairProof.holds_iff_exists_KS`: on a finite nonempty well-formed structure,
`Spec.Holds` holds exactly when some guess satisfies `RepairProof.KS`.
-/

open DescriptiveComplexity Spec

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace RepairProof

section Numbers

variable {A : Type} [Spec.L.Structure A]

/-- The numerator read on the positions. -/
noncomputable def Nv (r : A) : ℕ := binNum RPLe RPPosn (RPNum r)
/-- The denominator read on the positions. -/
noncomputable def Dv (r : A) : ℕ := binNum RPLe RPPosn (RPDen r)

open Classical in
/-- The numerator, zero when the denominator is. -/
noncomputable def N' (r : A) : ℕ := if HasDen r then Nv r else 0
open Classical in
/-- The denominator, one when it is zero. -/
noncomputable def D' (r : A) : ℕ := if HasDen r then Dv r else 1

variable [Finite A]

theorem hasDen_iff (r : A) : HasDen r ↔ Dv r ≠ 0 := by
  rw [Dv, Ne, binNum_eq_zero_iff]
  simp [HasDen]

theorem hasNum_iff (r : A) : HasNum r ↔ Nv r ≠ 0 := by
  rw [Nv, Ne, binNum_eq_zero_iff]
  simp [HasNum]

theorem D'_pos (r : A) : 0 < D' r := by
  classical
  unfold D'
  split_ifs with h
  · exact Nat.pos_of_ne_zero ((hasDen_iff r).mp h)
  · exact Nat.one_pos

/-- The rational carried by `r`, when it is not a negative nonzero number. -/
theorem ratVal_eq (r : A) (hnn : RPNeg r → ¬ HasNum r ∨ ¬ HasDen r) :
    ratVal r = (N' r : ℚ) / (D' r : ℚ) := by
  classical
  unfold ratVal N' D'
  change (if RPNeg r then -1 else 1) * ((Nv r : ℚ) / (Dv r : ℚ)) = _
  by_cases hd : HasDen r
  · rw [if_pos hd, if_pos hd]
    by_cases hn : RPNeg r
    · rw [if_pos hn]
      rcases hnn hn with h | h
      · rw [hasNum_iff, not_not] at h
        rw [h]; simp
      · exact absurd hd h
    · rw [if_neg hn]; ring
  · rw [if_neg hd, if_neg hd]
    rw [hasDen_iff, not_not] at hd
    rw [hd]; simp

end Numbers

section Embedded

variable {A : Type} [Spec.L.Structure A] [Finite A] [Nonempty A]

/-- The guessed order of the triples is linear, with the diagonal positions at
the bottom, in their order. -/
def OrdOK (Le : W3 A → W3 A → Prop) : Prop :=
  IsLinOrd Le ∧ (∀ p q : A, RPPosn p → RPPosn q → (Le (diag p) (diag q) ↔ RPLe p q)) ∧
    (∀ (w : W3 A) (p : A), (∀ q, RPPosn q → w ≠ diag q) → RPPosn p → Le (diag p) w)

variable {Le : W3 A → W3 A → Prop}

theorem diag_inj {p q : A} (h : diag p = diag q) : p = q := congrArg Prod.fst h

theorem binNum_diag (ho : OrdOK Le) (b : A → Prop) :
    binNum Le (AllP _) (fun w => ∃ p, RPPosn p ∧ w = diag p ∧ b p) = binNum RPLe RPPosn b :=
  binNum_embed ho.1.2.2.1 diag (fun _ _ _ _ h => diag_inj h)
    ho.2.1 (fun w hw p hp => ho.2.2 w p hw hp) b

theorem binNum_XN (ho : OrdOK Le) (r : A) : binNum Le (AllP _) (XN r) = N' r := by
  classical
  have : binNum Le (AllP _) (XN r) =
      binNum Le (AllP _) (fun w => ∃ p, RPPosn p ∧ w = diag p ∧ (RPNum r p ∧ HasDen r)) :=
    binNum_congr fun w => by simp only [XN]
  rw [this, binNum_diag ho, N']
  split_ifs with h
  · exact binNum_congr fun p => ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩
  · rw [binNum_congr (b' := fun _ => False) fun p => ⟨fun h' => h h'.2, False.elim⟩, binNum_bot]

theorem binNum_YD (ho : OrdOK Le) (r : A) : binNum Le (AllP _) (YD Le r) = D' r := by
  classical
  rw [D']
  split_ifs with h
  · have : binNum Le (AllP _) (YD Le r) =
        binNum Le (AllP _) (fun w => ∃ p, RPPosn p ∧ w = diag p ∧ RPDen r p) :=
      binNum_congr fun w => by
        simp only [YD]
        exact ⟨fun h' => h'.elim id (fun h'' => absurd h h''.2), Or.inl⟩
    rw [this, binNum_diag ho]
    rfl
  · refine binNum_min ho.1 _ (fun w => ?_) inferInstance
    simp only [YD]
    constructor
    · rintro (⟨p, hp, -, hd⟩ | ⟨hm, -⟩)
      · exact absurd ⟨p, hp, hd⟩ h
      · exact hm
    · intro hm; exact Or.inr ⟨hm, h⟩

theorem exists_minW (ho : OrdOK Le) : ∃ q, MinPos Le (AllP (W3 A)) q := by
  obtain ⟨e, he⟩ := exists_binEnum ho.1
  have hN : 0 < Nat.card (W3 A) := Nat.card_pos
  exact ⟨e ⟨0, hN⟩, (he.minPos_iff _).mpr rfl⟩

theorem minW_unique (ho : OrdOK Le) {q q' : W3 A} (hq : MinPos Le (AllP _) q)
    (hq' : MinPos Le (AllP _) q') : q = q' :=
  ho.1.2.2.1 _ _ (hq.2 q' trivial) (hq'.2 q trivial)

theorem binNum_bottom (ho : OrdOK Le) (R : W3 A → W3 A → Prop) (q : W3 A)
    (hq : MinPos Le (AllP _) q) :
    binNum Le (AllP _) (fun w => ∃ q', MinPos Le (AllP _) q' ∧ R q' w) =
      binNum Le (AllP _) (R q) :=
  binNum_congr fun w => ⟨fun ⟨q', hq', h⟩ => minW_unique ho hq' hq ▸ h, fun h => ⟨q, hq, h⟩⟩

variable {R2 C2 : A → A → W3 A → W3 A → Prop} {R3 C3 : A → A → A → W3 A → W3 A → Prop}

theorem binNum_Fin2 (ho : OrdOK Le) (hm2 : ∀ r r', MulCert Le (XN r) (YD Le r') (R2 r r') (C2 r r'))
    (r r' : A) : binNum Le (AllP _) (Fin2 Le R2 r r') = N' r * D' r' := by
  obtain ⟨q, hq⟩ := exists_minW ho
  rw [show Fin2 Le R2 r r' = fun w => ∃ q', MinPos Le (AllP _) q' ∧ R2 r r' q' w from rfl,
    binNum_bottom ho _ q hq, (hm2 r r').sound ho.1 q hq, binNum_XN ho, binNum_YD ho]

theorem binNum_Fin3 (ho : OrdOK Le) (hm2 : ∀ r r', MulCert Le (XN r) (YD Le r') (R2 r r') (C2 r r'))
    (hm3 : ∀ a b c, MulCert Le (Fin2 Le R2 a b) (YD Le c) (R3 a b c) (C3 a b c)) (a b c : A) :
    binNum Le (AllP _) (Fin3 Le R3 a b c) = N' a * D' b * D' c := by
  obtain ⟨q, hq⟩ := exists_minW ho
  rw [show Fin3 Le R3 a b c = fun w => ∃ q', MinPos Le (AllP _) q' ∧ R3 a b c q' w from rfl,
    binNum_bottom ho _ q hq, (hm3 a b c).sound ho.1 q hq, binNum_Fin2 ho hm2, binNum_YD ho]

theorem binNum_ripple3 (ho : OrdOK Le) {a b s c : W3 A → Prop} (h : RippleSum Le a b s c) :
    binNum Le (AllP _) s = binNum Le (AllP _) a + binNum Le (AllP _) b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have key := binNum_ripple ho.1 (a := a) (b := b) (s := s) (Nat.card (W3 A)) (AllP _) c
    False False ncard_allP (fun p _ => h1 p) h2 (fun p hp => iff_false_intro (h3 p hp))
    (fun p hp => iff_of_false id (h4 p hp)) (fun _ => Iff.rfl)
  simp only [if_false, mul_zero, add_zero] at key
  exact key

theorem ltW_iff (ho : OrdOK Le) (b b' : W3 A → Prop) :
    LtW Le b b' ↔ binNum Le (AllP _) b < binNum Le (AllP _) b' := by
  rw [binNum_lt_iff ho.1 _ (AllP _) ncard_allP]
  simp [LtW, AllP]

variable {g : Guess A}

theorem KS.ordOK (hK : KS g) : OrdOK g.ow := ⟨hK.1, hK.2.1, hK.2.2.1⟩

theorem LE2_iff' (ho : OrdOK g.ow)
    (hm2 : ∀ r r', MulCert g.ow (XN r) (YD g.ow r') (g.r2 r r') (g.c2 r r')) (r r' : A) :
    LE2 g r r' ↔ N' r * D' r' ≤ N' r' * D' r := by
  rw [LE2, ltW_iff ho, binNum_Fin2 ho hm2, binNum_Fin2 ho hm2, not_lt]

theorem Tri_iff' (ho : OrdOK g.ow)
    (hm2 : ∀ r r', MulCert g.ow (XN r) (YD g.ow r') (g.r2 r r') (g.c2 r r'))
    (hm3 : ∀ a b c, MulCert g.ow (Fin2 g.ow g.r2 a b) (YD g.ow c) (g.r3 a b c) (g.c3 a b c))
    (hs3 : ∀ r1 r2 r3, RippleSum g.ow (Fin3 g.ow g.r3 r2 r1 r3) (Fin3 g.ow g.r3 r3 r1 r2)
      (g.s3 r1 r2 r3) (g.cs r1 r2 r3)) (r1 r2 r3 : A) :
    Tri g r1 r2 r3 ↔ N' r1 * D' r2 * D' r3 ≤ N' r2 * D' r1 * D' r3 + N' r3 * D' r1 * D' r2 := by
  rw [Tri, ltW_iff ho, binNum_ripple3 ho (hs3 r1 r2 r3), binNum_Fin3 ho hm2 hm3,
    binNum_Fin3 ho hm2 hm3, binNum_Fin3 ho hm2 hm3, not_lt]

theorem LE2_iff (hK : KS g) (r r' : A) : LE2 g r r' ↔ N' r * D' r' ≤ N' r' * D' r :=
  LE2_iff' hK.ordOK hK.2.2.2.2.1 r r'

theorem Tri_iff (hK : KS g) (r1 r2 r3 : A) :
    Tri g r1 r2 r3 ↔ N' r1 * D' r2 * D' r3 ≤ N' r2 * D' r1 * D' r3 + N' r3 * D' r1 * D' r2 :=
  Tri_iff' hK.ordOK hK.2.2.2.2.1 hK.2.2.2.2.2.1 hK.2.2.2.2.2.2.1 r1 r2 r3

end Embedded

/-! ### Comparisons of rationals as comparisons of products -/

section Rat

theorem div_le_div_iff_nat {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a : ℚ) / b ≤ (c : ℚ) / d ↔ a * d ≤ c * b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast Iff.rfl

theorem tri_iff_nat {a b c d e f : ℕ} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f) :
    (a : ℚ) / b ≤ (c : ℚ) / d + (e : ℚ) / f ↔ a * d * f ≤ c * b * f + e * b * d := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hf' : (0 : ℚ) < f := by exact_mod_cast hf
  rw [div_add_div _ _ hd'.ne' hf'.ne', div_le_div_iff₀ hb' (mul_pos hd' hf')]
  constructor
  · intro h
    have : ((a * d * f : ℕ) : ℚ) ≤ ((c * b * f + e * b * d : ℕ) : ℚ) := by
      push_cast; nlinarith
    exact_mod_cast this
  · intro h
    have : ((a * d * f : ℕ) : ℚ) ≤ ((c * b * f + e * b * d : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this; nlinarith

end Rat

/-! ### Soundness -/

section Sound

variable {A : Type} [Spec.L.Structure A] [Finite A] [Nonempty A] {g : Guess A}

theorem N'_eq_zero_iff (r : A) : N' r = 0 ↔ ¬ HasNum r ∨ ¬ HasDen r := by
  classical
  unfold N'
  rw [hasNum_iff]
  split_ifs with h <;> simp [h]

theorem holds_of_KS (hwf : WF A) (hK : KS g) : Holds A := by
  classical
  obtain ⟨-, -, -, -, -, -, -, hnn, hthr, hsym, htri, hns, hrep1, hrep2, hsat⟩ := id hK
  have val : ∀ x y r : A, RPPoint x → RPPoint y → RPDist x y r →
      ratVal r = (N' r : ℚ) / (D' r : ℚ) := fun x y r hx hy hr =>
    ratVal_eq r (hnn x y r hx hy hr).1
  have valT : ∀ t : A, RPThr t → ratVal t = (N' t : ℚ) / (D' t : ℚ) := fun t ht =>
    ratVal_eq t (fun hneg => absurd hneg (hthr t ht).1)
  have hvalpt : ∀ c x : A, RPCell c → RPVal c x → RPPoint x := by
    intro c x hc hx
    obtain ⟨v0, hv0, -, huniq⟩ := hwf.2.1 c hc
    rw [huniq x hx]; exact hv0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the metric
    intro x y hx hy rxy ryx hxy hyx
    rw [val x y rxy hx hy hxy, val y x ryx hy hx hyx]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [div_eq_zero_iff, ← (hnn x y rxy hx hy hxy).2, ← N'_eq_zero_iff]
      have := D'_pos rxy
      constructor
      · rintro (h | h)
        · exact_mod_cast h
        · exfalso; have : (D' rxy : ℚ) ≠ 0 := by positivity
          exact this h
      · intro h; left; exact_mod_cast h
    · obtain ⟨h1, h2⟩ := hsym x y rxy ryx hx hy hxy hyx
      exact le_antisymm ((div_le_div_iff_nat (D'_pos _) (D'_pos _)).mpr ((LE2_iff hK _ _).mp h1))
        ((div_le_div_iff_nat (D'_pos _) (D'_pos _)).mpr ((LE2_iff hK _ _).mp h2))
    · intro z hz rxz ryz hxz hyz
      rw [val x z rxz hx hz hxz, val y z ryz hy hz hyz]
      exact (tri_iff_nat (D'_pos _) (D'_pos _) (D'_pos _)).mpr
        ((Tri_iff hK _ _ _).mp (htri x y z rxy rxz ryz hx hy hz hxy hxz hyz))
  · -- the threshold
    intro t ht
    rw [valT t ht]
    have hn : N' t ≠ 0 := by
      rw [Ne, N'_eq_zero_iff]
      obtain ⟨-, h1, h2⟩ := hthr t ht
      tauto
    have := D'_pos t
    positivity
  · -- the database violates the constraint
    intro hS
    obtain ⟨v, hv, hP⟩ := hns
    obtain ⟨P, hprof, hcnt⟩ := hS v hv
    obtain ⟨a, ha, hdir⟩ := hP P hprof
    have hc := hcnt a ha
    change ({x | CV a v x} : Set A).ncard = ({y | UN P a y} : Set A).ncard at hc
    rcases hdir with ⟨-, hinj⟩ | ⟨-, hinj⟩
    · have := ncard_lt_of_injNS hinj; omega
    · have := ncard_lt_of_injNS hinj; omega
  · -- a repair
    let f : A → A := fun c =>
      if h : ∃ v, g.f c v ∧ RPPoint v ∧ Within g c v then Classical.choose h else c
    have hf : ∀ c, RPCell c → g.f c (f c) ∧ RPPoint (f c) ∧ Within g c (f c) := by
      intro c hc
      have h := hrep1 c hc
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    refine ⟨f, fun c hc => ⟨(hf c hc).2.1, ?_⟩, fun v hv => ?_⟩
    · intro x r t hx hr ht
      have hW := (hf c hc).2.2 x r t hx hr ht
      rw [val x (f c) r (hvalpt c x hc hx) (hf c hc).2.1 hr, valT t ht]
      exact (div_le_div_iff_nat (D'_pos _) (D'_pos _)).mpr ((LE2_iff hK r t).mp hW)
    · obtain ⟨P, hprof, hbij⟩ := hsat v hv
      refine ⟨P, hprof, fun a ha => ?_⟩
      have h := ncard_eq_of_bij (hbij a ha)
      have hset : {c | RPCell c ∧ RPLabel c a ∧ f c = v} = ({x | CF g a v x} : Set A) := by
        ext c
        simp only [CF, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hc, hl, rfl⟩; exact ⟨hc, hl, (hf c hc).1⟩
        · rintro ⟨hc, hl, hgv⟩; exact ⟨hc, hl, hrep2 c _ _ hc (hf c hc).1 hgv⟩
      rw [hset, h]
      rfl

end Sound

/-! ### Completeness -/

section Ext

theorem isLinOrd_nat : IsLinOrd (· ≤ · : ℕ → ℕ → Prop) :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩

/-- A relation that is a linear order on the elements satisfying `Pn` extends to
a linear order of the whole type, with those elements at the bottom. -/
theorem exists_linOrd_ext {X : Type} [Finite X] (Pn : X → Prop) (L : X → X → Prop)
    (hrefl : ∀ p, Pn p → L p p)
    (htrans : ∀ p q r, Pn p → Pn q → Pn r → L p q → L q r → L p r)
    (hanti : ∀ p q, Pn p → Pn q → L p q → L q p → p = q)
    (htot : ∀ p q, Pn p → Pn q → L p q ∨ L q p) :
    ∃ O : X → X → Prop, IsLinOrd O ∧ (∀ p q, Pn p → Pn q → (O p q ↔ L p q)) ∧
      (∀ w p, ¬ Pn w → Pn p → O p w) := by
  classical
  let rank : X → ℕ := fun p => ({q | Pn q ∧ L q p ∧ q ≠ p} : Set X).ncard
  have rank_lt : ∀ p q, Pn p → Pn q → L p q → p ≠ q → rank p < rank q := by
    intro p q hp hq hpq hne
    refine Set.ncard_lt_ncard ⟨fun r ⟨hr, hrp, hrne⟩ => ⟨hr, htrans r p q hr hp hq hrp hpq,
      fun hrq => hne (hanti p q hp hq hpq (hrq ▸ hrp))⟩, fun hsub => ?_⟩ (Set.toFinite _)
    have := hsub ⟨hp, hpq, hne⟩
    exact this.2.2 rfl
  let idx : X → ℕ := fun x => (Finite.equivFin X x : ℕ)
  have idx_inj : Function.Injective idx := fun x y h =>
    (Finite.equivFin X).injective (Fin.ext h)
  let key : X → ℕ × ℕ := fun x => if Pn x then (0, rank x) else (1, idx x)
  have key_inj : Function.Injective key := by
    intro x y h
    by_cases hx : Pn x <;> by_cases hy : Pn y <;> simp only [key, hx, hy, if_true, if_false,
      Prod.mk.injEq] at h
    · by_contra hne
      rcases htot x y hx hy with hxy | hyx
      · exact absurd h.2 (rank_lt x y hx hy hxy hne).ne
      · exact absurd h.2 (rank_lt y x hy hx hyx (Ne.symm hne)).ne'
    · omega
    · omega
    · exact idx_inj h.2
  refine ⟨fun x y => lexRel (· ≤ ·) (· ≤ ·) (key x) (key y),
    isLinOrd_of_key (isLinOrd_lexRel isLinOrd_nat isLinOrd_nat) key key_inj (fun _ _ => Iff.rfl),
    fun p q hp hq => ?_, fun w p hw hp => ?_⟩
  · simp only [lexRel, key, hp, hq, if_true, ne_eq, not_true_eq_false, and_false, true_and,
      false_or]
    constructor
    · intro hle
      by_contra hnot
      have hqp := (htot p q hp hq).resolve_left hnot
      have hne : q ≠ p := fun h => hnot (h ▸ hrefl q hq)
      exact absurd hle (not_le.mpr (rank_lt q p hq hp hqp hne))
    · intro hpq
      by_cases hne : p = q
      · rw [hne]
      · exact (rank_lt p q hp hq hpq hne).le
  · simp only [lexRel, key, hp, hw, if_true, if_false]
    left; exact ⟨by omega, by omega⟩

end Ext

section Facts

variable {A : Type} [Spec.L.Structure A] [Finite A]

open Classical in
theorem ratVal_def (r : A) :
    ratVal r = (if RPNeg r then -1 else 1) * ((Nv r : ℚ) / (Dv r : ℚ)) := by
  classical
  unfold ratVal Nv Dv
  congr 1

theorem ratVal_eq_zero_iff (r : A) : ratVal r = 0 ↔ ¬ HasNum r ∨ ¬ HasDen r := by
  classical
  rw [ratVal_def, hasNum_iff, hasDen_iff, not_not, not_not, mul_eq_zero, div_eq_zero_iff]
  have : (if RPNeg r then (-1 : ℚ) else 1) ≠ 0 := by split_ifs <;> norm_num
  simp [this]

theorem nn_of_nonneg (r : A) (h : 0 ≤ ratVal r) : RPNeg r → ¬ HasNum r ∨ ¬ HasDen r := by
  classical
  intro hneg
  by_contra hcon
  push Not at hcon
  obtain ⟨hn, hd⟩ := hcon
  rw [hasNum_iff] at hn
  rw [hasDen_iff] at hd
  rw [ratVal_def, if_pos hneg] at h
  have : (0 : ℚ) < (Nv r : ℚ) / (Dv r : ℚ) := by
    apply div_pos <;> exact_mod_cast Nat.pos_of_ne_zero ‹_›
  linarith

theorem facts_of_pos (r : A) (h : 0 < ratVal r) : ¬ RPNeg r ∧ HasNum r ∧ HasDen r := by
  classical
  have hz : ratVal r ≠ 0 := h.ne'
  rw [Ne, ratVal_eq_zero_iff] at hz
  push Not at hz
  refine ⟨fun hneg => ?_, hz⟩
  rcases nn_of_nonneg r h.le hneg with h1 | h1
  · exact h1 hz.1
  · exact h1 hz.2

/-- Every number fits in as many bits as there are positions. -/
theorem binNum_lt_posn (hwf : WF A) (b : A → Prop) :
    binNum RPLe RPPosn b < 2 ^ ({p : A | RPPosn p} : Set A).ncard := by
  have hl := hwf.2.2.2.2
  obtain ⟨O, hO, hagree, -⟩ := exists_linOrd_ext (RPPosn (A := A)) RPLe
    (fun p hp => (hl p p p ⟨hp, hp, hp⟩).1)
    (fun p q r hp hq hr hpq hqr => (hl p q r ⟨hp, hq, hr⟩).2.1 ⟨hpq, hqr⟩)
    (fun p q hp hq hpq hqp => (hl p q q ⟨hp, hq, hq⟩).2.2.1 ⟨hpq, hqp⟩)
    (fun p q hp hq => (hl p q q ⟨hp, hq, hq⟩).2.2.2)
  rw [binNum_congr_le (Le' := O) (fun p q hp hq => (hagree p q hp hq).symm)]
  exact binNum_lt_two_pow hO _ RPPosn rfl b

end Facts

section Complete

variable {A : Type} [Spec.L.Structure A] [Finite A] [Nonempty A]

theorem exists_KS_of_holds (hwf : WF A) (hH : Holds A) : ∃ g : Guess A, KS g := by
  classical
  obtain ⟨hmet, hthr, hnsat, hrep⟩ := hH
  obtain ⟨t0, ht0, -⟩ := hwf.2.2.2.1
  obtain ⟨-, -, ⟨p0, hp0, -⟩⟩ := facts_of_pos t0 (hthr t0 ht0)
  -- a point, and two distinct elements
  obtain ⟨v0, hv0⟩ : ∃ v, RPPoint (A := A) v := by
    by_contra hno
    push Not at hno
    exact hnsat (fun v hv => absurd hv (hno v))
  obtain ⟨r0, hr0, -⟩ := hwf.2.2.1 v0 v0 ⟨hv0, hv0⟩
  have hr0z : ratVal r0 = 0 := ((hmet v0 v0 hv0 hv0 r0 r0 hr0 hr0).2.1).mpr rfl
  have hne : r0 ≠ t0 := fun h => by
    have := hthr t0 ht0
    rw [← h, hr0z] at this
    exact lt_irrefl _ this
  have hcard2 : 2 ≤ Nat.card A :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨r0, t0, hne⟩⟩
  -- positions and room
  set S := ({p : A | RPPosn p} : Set A).ncard with hSdef
  have hS1 : 1 ≤ S := (Set.ncard_pos (Set.toFinite _)).mpr ⟨p0, hp0⟩
  have hSle : S ≤ Nat.card A := Set.ncard_le_card _
  have hW : 3 * S + 1 ≤ Nat.card (W3 A) := by
    rw [Nat.card_prod, Nat.card_prod]
    nlinarith
  have hpow : ∀ k, k ≤ 3 * S + 1 → 2 ^ k ≤ 2 ^ Nat.card (W3 A) := fun k hk =>
    Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the order of the triples
  have hl := hwf.2.2.2.2
  obtain ⟨ow, hlin, hagree, hseg⟩ := exists_linOrd_ext (X := W3 A)
    (fun w => ∃ p, RPPosn p ∧ w = diag p)
    (fun w w' => ∃ p p', w = diag p ∧ w' = diag p' ∧ RPLe p p')
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, p, rfl, rfl, (hl p p p ⟨hp, hp, hp⟩).1⟩)
    (by
      rintro _ _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩ ⟨p1, q1, e1, e2, h1⟩ ⟨q2, r2, e3, e4, h2⟩
      obtain rfl := diag_inj e1; obtain rfl := diag_inj e2
      obtain rfl := diag_inj e3; obtain rfl := diag_inj e4
      exact ⟨p, r, rfl, rfl, (hl p q r ⟨hp, hq, hr⟩).2.1 ⟨h1, h2⟩⟩)
    (by
      rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨p1, q1, e1, e2, h1⟩ ⟨q2, p2, e3, e4, h2⟩
      obtain rfl := diag_inj e1; obtain rfl := diag_inj e2
      obtain rfl := diag_inj e3; obtain rfl := diag_inj e4
      rw [(hl p q q ⟨hp, hq, hq⟩).2.2.1 ⟨h1, h2⟩])
    (by
      rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      rcases (hl p q q ⟨hp, hq, hq⟩).2.2.2 with h | h
      · exact Or.inl ⟨p, q, rfl, rfl, h⟩
      · exact Or.inr ⟨q, p, rfl, rfl, h⟩)
  have ho : OrdOK ow := by
    refine ⟨hlin, fun p q hp hq => ?_, fun w p hw hp => hseg w _ ?_ ⟨p, hp, rfl⟩⟩
    · rw [hagree _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩]
      constructor
      · rintro ⟨p1, q1, e1, e2, h⟩
        obtain rfl := diag_inj e1; obtain rfl := diag_inj e2; exact h
      · intro h; exact ⟨p, q, rfl, rfl, h⟩
    · rintro ⟨q, hq, rfl⟩; exact hw q hq rfl
  -- bounds
  have hN' : ∀ r : A, N' r < 2 ^ S := by
    intro r
    unfold N'
    split_ifs
    · exact binNum_lt_posn hwf _
    · exact Nat.two_pow_pos _
  have hD' : ∀ r : A, D' r < 2 ^ S := by
    intro r
    unfold D'
    split_ifs
    · exact binNum_lt_posn hwf _
    · calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS1
  have hprod2 : ∀ r r' : A, N' r * D' r' < 2 ^ (2 * S) := by
    intro r r'
    calc N' r * D' r' < 2 ^ S * 2 ^ S :=
          Nat.mul_lt_mul'' (hN' r) (hD' r')
      _ = 2 ^ (2 * S) := by ring
  have hprod3 : ∀ a b c : A, N' a * D' b * D' c < 2 ^ (3 * S) := by
    intro a b c
    calc N' a * D' b * D' c < 2 ^ (2 * S) * 2 ^ S :=
          Nat.mul_lt_mul'' (hprod2 a b) (hD' c)
      _ = 2 ^ (3 * S) := by ring
  -- the products
  have hm2e : ∀ r r' : A, ∃ R C, MulCert ow (XN r) (YD ow r') R C := fun r r' =>
    MulCert.exists_of_lt hlin _ _ (by
      rw [binNum_XN ho, binNum_YD ho]
      exact lt_of_lt_of_le (hprod2 r r') (hpow _ (by omega)))
  choose R2 C2 hm2 using hm2e
  have hm3e : ∀ a b c : A, ∃ R C, MulCert ow (Fin2 ow R2 a b) (YD ow c) R C := fun a b c =>
    MulCert.exists_of_lt hlin _ _ (by
      rw [binNum_Fin2 ho hm2, binNum_YD ho]
      exact lt_of_lt_of_le (hprod3 a b c) (hpow _ (by omega)))
  choose R3 C3 hm3 using hm3e
  have hs3e : ∀ r1 r2 r3 : A, ∃ s c,
      RippleSum ow (Fin3 ow R3 r2 r1 r3) (Fin3 ow R3 r3 r1 r2) s c := by
    intro r1 r2 r3
    obtain ⟨s, c, h1, h2, h3, h4, -⟩ := exists_ripple hlin (Nat.card (W3 A)) (AllP _)
      (Fin3 ow R3 r2 r1 r3) (Fin3 ow R3 r3 r1 r2) False ncard_allP (by
        rw [binNum_Fin3 ho hm2 hm3, binNum_Fin3 ho hm2 hm3, if_neg not_false, add_zero]
        have := hprod3 r2 r1 r3
        have := hprod3 r3 r1 r2
        calc _ < 2 ^ (3 * S) + 2 ^ (3 * S) := by omega
          _ = 2 ^ (3 * S + 1) := by ring
          _ ≤ _ := hpow _ le_rfl)
    exact ⟨s, c, fun w => h1 w trivial, h2, fun w hw => (h3 w hw).mp, h4⟩
  choose S3 CS hs3 using hs3e
  -- the repair, and the bijections of its counts
  obtain ⟨f0, hf0, hsat0⟩ := hrep
  have hPe : ∀ v : A, ∃ P, RPPoint v → RPProf v P ∧ ∀ a, RPAttr a →
      ({c | RPCell c ∧ RPLabel c a ∧ f0 c = v} : Set A).ncard = ({u | RPUnit P a u} : Set A).ncard := by
    intro v
    by_cases hv : RPPoint v
    · obtain ⟨P, hP⟩ := hsat0 v hv; exact ⟨P, fun _ => hP⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose Pv hPv using hPe
  have hbe : ∀ v a : A, ∃ B : A → A → Prop, RPPoint v → RPAttr a →
      IsBijRel B (fun c => RPCell c ∧ RPLabel c a ∧ f0 c = v) (UN (Pv v) a) := by
    intro v a
    by_cases h : RPPoint v ∧ RPAttr a
    · exact (exists_bij_of_ncard_eq ((hPv v h.1).2 a h.2)).imp fun B hB _ _ => hB
    · exact ⟨fun _ _ => False, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose bij hbij using hbe
  -- the violation of the constraint by the database
  have hns : ∃ v : A, RPPoint v ∧ ∀ P, RPProf v P → ∃ a, RPAttr a ∧
      ({c | CV a v c} : Set A).ncard ≠ ({u | UN P a u} : Set A).ncard := by
    by_contra hcon
    push Not at hcon
    exact hnsat (fun v hv => by
      by_contra h2
      push Not at h2
      obtain ⟨P, hP, hcnt⟩ := hcon v hv
      obtain ⟨a, ha, hne⟩ := h2 P hP
      exact hne (hcnt a ha))
  obtain ⟨v1, hv1, hv1P⟩ := hns
  have hde : ∀ P : A, ∃ (d : Prop) (I : A → A → Prop), RPProf v1 P → ∃ a, RPAttr a ∧
      ((d ∧ IsInjNS I (CV a v1) (UN P a)) ∨ (¬ d ∧ IsInjNS I (UN P a) (CV a v1))) := by
    intro P
    by_cases hP : RPProf v1 P
    · obtain ⟨a, ha, hne⟩ := hv1P P hP
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨I, hI⟩ := exists_injNS_of_ncard_lt hlt
        exact ⟨True, I, fun _ => ⟨a, ha, Or.inl ⟨trivial, hI⟩⟩⟩
      · obtain ⟨I, hI⟩ := exists_injNS_of_ncard_lt hlt
        exact ⟨False, I, fun _ => ⟨a, ha, Or.inr ⟨not_false, hI⟩⟩⟩
    · exact ⟨True, fun _ _ => False, fun h => absurd h hP⟩
  choose dir inj hdir using hde
  -- the certificate
  let g : Guess A := ⟨ow, R2, C2, R3, C3, S3, CS, fun c v => f0 c = v, bij, dir, inj⟩
  have hNN : ∀ x y r : A, RPPoint x → RPPoint y → RPDist x y r →
      (RPNeg r → ¬ HasNum r ∨ ¬ HasDen r) := fun x y r hx hy hr => by
    obtain ⟨ryx, hyx, -⟩ := hwf.2.2.1 y x ⟨hy, hx⟩
    exact nn_of_nonneg r (hmet x y hx hy r ryx hr hyx).1
  have hval : ∀ x y r : A, RPPoint x → RPPoint y → RPDist x y r →
      ratVal r = (N' r : ℚ) / (D' r : ℚ) := fun x y r hx hy hr => ratVal_eq r (hNN x y r hx hy hr)
  have hvalT : ∀ t : A, RPThr t → ratVal t = (N' t : ℚ) / (D' t : ℚ) := fun t ht =>
    ratVal_eq t (fun hneg => absurd hneg (facts_of_pos t (hthr t ht)).1)
  have hLE2 : ∀ r r' : A, ratVal r = (N' r : ℚ) / (D' r : ℚ) →
      ratVal r' = (N' r' : ℚ) / (D' r' : ℚ) → ratVal r ≤ ratVal r' → LE2 g r r' := by
    intro r r' h1 h2 hle
    rw [h1, h2, div_le_div_iff_nat (D'_pos _) (D'_pos _)] at hle
    exact (LE2_iff' (g := g) ho hm2 r r').mpr hle
  have hvalpt : ∀ c x : A, RPCell c → RPVal c x → RPPoint x := by
    intro c x hc hx
    obtain ⟨w0, hw0, -, huniq⟩ := hwf.2.1 c hc
    rw [huniq x hx]; exact hw0
  refine ⟨g, hlin, ho.2.1, ho.2.2, ⟨p0, hp0⟩, hm2, hm3, hs3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y r hx hy hr
    refine ⟨hNN x y r hx hy hr, ?_⟩
    rw [← ratVal_eq_zero_iff]
    obtain ⟨ryx, hyx, -⟩ := hwf.2.2.1 y x ⟨hy, hx⟩
    exact (hmet x y hx hy r ryx hr hyx).2.1
  · intro t ht
    exact facts_of_pos t (hthr t ht)
  · intro x y rxy ryx hx hy hxy hyx
    have heq := (hmet x y hx hy rxy ryx hxy hyx).2.2.1
    exact ⟨hLE2 _ _ (hval x y rxy hx hy hxy) (hval y x ryx hy hx hyx) heq.le,
      hLE2 _ _ (hval y x ryx hy hx hyx) (hval x y rxy hx hy hxy) heq.ge⟩
  · intro x y z rxy rxz ryz hx hy hz hxy hxz hyz
    obtain ⟨ryx, hyx, -⟩ := hwf.2.2.1 y x ⟨hy, hx⟩
    have htr := (hmet x y hx hy rxy ryx hxy hyx).2.2.2 z hz rxz ryz hxz hyz
    rw [hval x z rxz hx hz hxz, hval x y rxy hx hy hxy, hval y z ryz hy hz hyz,
      tri_iff_nat (D'_pos _) (D'_pos _) (D'_pos _)] at htr
    exact (Tri_iff' (g := g) ho hm2 hm3 hs3 _ _ _).mpr htr
  · exact ⟨v1, hv1, fun P hP => hdir P hP⟩
  · intro c hc
    obtain ⟨hp, hw⟩ := hf0 c hc
    refine ⟨f0 c, rfl, hp, fun x r t hx hr ht => ?_⟩
    exact hLE2 r t (hval x (f0 c) r (hvalpt c x hc hx) hp hr) (hvalT t ht) (hw x r t hx hr ht)
  · intro c v v' _ h1 h2
    exact h1.symm.trans h2
  · intro v hv
    refine ⟨Pv v, (hPv v hv).1, fun a ha => hbij v a hv ha⟩

end Complete

theorem holds_iff_exists_KS {A : Type} [Spec.L.Structure A] [Finite A] [Nonempty A]
    (hwf : WF A) : Holds A ↔ ∃ g : Guess A, KS g :=
  ⟨exists_KS_of_holds hwf, fun ⟨_, hK⟩ => holds_of_KS hwf hK⟩

end RepairProof
