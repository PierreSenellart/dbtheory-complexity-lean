import Proof.Values
import Proof.Weitzman

/-!
# Correctness of the reduction
-/

open FirstOrder Language Structure DescriptiveComplexity Problem WeitzmanLemmas

namespace WRed

/-- Transport of the Weitzman diversity and of the metric axioms along a cast
of the index type. -/
theorem weitzman_cast {n m : ℕ} (h : n = m) (d : Fin n → Fin n → ℚ) (d' : Fin m → Fin m → ℚ)
    (hd : ∀ i j, d i j = d' (Fin.cast h i) (Fin.cast h j)) :
    weitzman d Finset.univ = weitzman d' Finset.univ ∧ (IsMetric d ↔ IsMetric d') := by
  subst h
  have : d = d' := funext fun i => funext fun j => by simpa using hd i j
  subst this
  exact ⟨rfl, Iff.rfl⟩

section Correct

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

local notation "Le" => Spec.WDLe (A := interp.Map A)
local notation "Pos" => Spec.WDPos (A := interp.Map A)
local notation "Pt" => Spec.WDPt (A := interp.Map A)

variable {a₀ : A} {Q : ℕ} {q : Fin Q → interp.Map A} {N : ℕ} {e : Fin N → interp.Map A}

/-- The attached position of a chain element. -/
def π (x : interp.Map A) : interp.Map A := P (πt x.1) (x.2 0)

omit [Finite A] in
theorem pt_cases' (x : interp.Map A) (hx : Pt x) : ∃ t a, x = P t a ∧ IsPt t a := by
  obtain ⟨t, a, rfl⟩ := P_cases x
  exact ⟨t, a, rfl, (pt_iff t a).mp hx⟩

omit [LinearOrder A] [Finite A] in
theorem isC_of {t : WTag} {a : A} (h : IsPt t a) (ht : t ≠ .vx) : IsC t a := by
  cases t <;> simp_all [IsC]

/-- The distances, decoded. -/
noncomputable def dd (e : Fin N → interp.Map A) (i j : Fin N) : ℚ := (Spec.numOf (e i) (e j) : ℚ)

/-- The chain values. -/
noncomputable def hv (e : Fin N → interp.Map A) (j : Fin N) : ℚ :=
  (2 : ℚ) ^ bitRank Le Pos (π (e j)) - 1

theorem readInstance_facts (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (he : BinEnum Le Pt e) :
    let I := Spec.readInstance e
    ∃ h : I.card = N, (∀ i j, I.dist i j = dd e (Fin.cast h i) (Fin.cast h j)) ∧
      I.WellFormed ∧ I.th = (Dval A : ℚ) + binNum Le Pos (ChainBit a₀) := by
  intro I
  have hcard : I.card = N := by simp [I, Problem.Instance.card, Spec.readInstance]
  have hentry : ∀ i j : Fin N, I.entry i j = (Spec.numOf (e i) (e j), Spec.denOf (e i) (e j)) := by
    intro i j
    simp [I, Problem.Instance.entry, Spec.readInstance, List.getD_eq_getElem?_getD]
  have hden : ∀ i j : Fin N, Spec.denOf (e i) (e j) = 1 := by
    intro i j
    obtain ⟨t, a, hta, ha⟩ := pt_cases' (e i) (he.posn_e i)
    obtain ⟨t', b, htb, hb⟩ := pt_cases' (e j) (he.posn_e j)
    rw [hta, htb]
    exact denOf_pt hq ha₀ ha hb
  refine ⟨hcard, fun i j => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have := hentry (Fin.cast hcard i) (Fin.cast hcard j)
    simp only [Fin.val_cast] at this
    rw [Problem.Instance.dist, this, hden, dd]
    simp
  · rw [hcard]
    have hx : Pt (P .vx a₀) := (pt_iff _ _).mpr trivial
    obtain ⟨i, -⟩ := he.posn_eq hx
    exact Fin.pos i
  · intro row hrow
    simp only [I, Spec.readInstance, List.mem_ofFn] at hrow
    obtain ⟨r, rfl⟩ := hrow
    rw [List.length_ofFn]
    exact hcard.symm
  · intro row hrow x hx
    simp only [I, Spec.readInstance, List.mem_ofFn] at hrow
    obtain ⟨r, rfl⟩ := hrow
    simp only [List.mem_ofFn] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [hden]
    exact Nat.one_pos
  · show 0 < Spec.thDenOf (interp.Map A)
    rw [thDenOf_eq hq ha₀]
    exact Nat.one_pos
  · show ((Spec.thNumOf (interp.Map A) : ℤ) : ℚ) / ((Spec.thDenOf (interp.Map A) : ℕ) : ℚ) = _
    rw [thNumOf_eq hq ha₀, thDenOf_eq hq ha₀]
    simp

/-- The indices of the vertices of the paper's reduction. -/
def Vs (e : Fin N → interp.Map A) : Finset (Fin N) := Finset.univ.filter fun i => (e i).1 = .vx

/-- The indices of the chain elements. -/
def Cs (e : Fin N → interp.Map A) : Finset (Fin N) := Finset.univ.filter fun i => (e i).1 ≠ .vx

omit [Language.markedGraph.Structure A] [LinearOrder A] [Finite A] in
theorem mem_Vs {i : Fin N} : i ∈ Vs e ↔ (e i).1 = .vx := by simp [Vs]

omit [Language.markedGraph.Structure A] [LinearOrder A] [Finite A] in
theorem mem_Cs {i : Fin N} : i ∈ Cs e ↔ (e i).1 ≠ .vx := by simp [Cs]

omit [Finite A] in
theorem isC_Cs (he : BinEnum Le Pt e) {i : Fin N} (hi : i ∈ Cs e) : IsC (e i).1 ((e i).2 0) := by
  have h := he.posn_e i
  rw [P_surj (e i), pt_iff] at h
  exact isC_of h (mem_Cs.mp hi)

omit [Language.markedGraph.Structure A] [LinearOrder A] [Finite A] in
theorem e_Vs {i : Fin N} (hi : i ∈ Vs e) : e i = P .vx ((e i).2 0) := by
  rw [← mem_Vs.mp hi]
  exact P_surj (e i)

theorem dd_vv (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (he : BinEnum Le Pt e)
    {i j : Fin N} (hi : i ∈ Vs e) (hj : j ∈ Vs e) (hij : i ≠ j) :
    (dd e i j = 1 ∧ AdjS ((e i).2 0) ((e j).2 0)) ∨
      (dd e i j = 2 ∧ ¬AdjS ((e i).2 0) ((e j).2 0)) := by
  have hab : (e i).2 0 ≠ (e j).2 0 := by
    intro h
    apply hij
    apply he.injective
    rw [e_Vs hi, e_Vs hj, h]
  rw [dd, e_Vs hi, e_Vs hj, numOf_vv hq ha₀, ite_eq_right hab]
  by_cases hadj : AdjS ((e i).2 0) ((e j).2 0)
  · left; simp [hadj]
  · right; simp [hadj]

theorem dd_vc (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (he : BinEnum Le Pt e)
    {i j : Fin N} (hi : i ∈ Vs e) (hj : j ∈ Cs e) :
    dd e i j = Dval A + 1 ∧ dd e j i = Dval A + 1 := by
  have h1 : Spec.numOf (e i) (e j) = Dval A + 1 := by
    rw [e_Vs hi, P_surj (e j)]
    exact numOf_vc hq ha₀ _ (isC_Cs he hj)
  refine ⟨?_, ?_⟩
  · rw [dd, h1]; push_cast; ring
  · rw [dd, numOf_symm, h1]; push_cast; ring

omit [Finite A] in
theorem dd_diag (i : Fin N) : dd e i i = 0 := by
  rw [dd, P_surj (e i), numOf_self]
  simp

omit [Finite A] in
theorem rank_lt (hq : BinEnum Le Pos q) (he : BinEnum Le Pt e) {i j : Fin N}
    (hi : i ∈ Cs e) (hj : j ∈ Cs e) (hij : i < j) :
    bitRank Le Pos (π (e i)) < bitRank Le Pos (π (e j)) := by
  have hci := isC_Cs he hi
  have hcj := isC_Cs he hj
  refine hq.bitRank_lt hci.pos_π hcj.pos_π ?_ ?_
  · rw [π, π, hci.le_π hcj, ← P_surj, ← P_surj]
    exact (he.le_iff i j).mpr hij.le
  · rw [π, π, Ne, hci.π_inj hcj, ← P_surj, ← P_surj]
    exact fun h => hij.ne (he.injective h)

omit [Finite A] in
theorem dd_cc (hq : BinEnum Le Pos q) (he : BinEnum Le Pt e)
    {i j : Fin N} (hi : i ∈ Cs e) (hj : j ∈ Cs e) (hij : i < j) :
    dd e i j = hv e j ∧ dd e j i = hv e j := by
  have hci := isC_Cs he hi
  have hcj := isC_Cs he hj
  have h1 : Spec.numOf (e i) (e j) = 2 ^ bitRank Le Pos (π (e j)) - 1 := by
    rw [P_surj (e i), P_surj (e j)]
    refine numOf_cc hq hci hcj ?_ ?_
    · rw [← P_surj, ← P_surj]; exact (he.le_iff i j).mpr hij.le
    · rw [← P_surj, ← P_surj]; exact fun h => hij.ne (he.injective h)
  have hc : ((2 ^ bitRank Le Pos (π (e j)) - 1 : ℕ) : ℚ) = hv e j := by
    rw [hv, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [dd, h1, hc]
  · rw [dd, numOf_symm, h1, hc]

omit [Finite A] in
theorem hv_mono (hq : BinEnum Le Pos q) (he : BinEnum Le Pt e)
    {i j : Fin N} (hi : i ∈ Cs e) (hj : j ∈ Cs e) (hij : i ≤ j) : hv e i ≤ hv e j := by
  rcases hij.lt_or_eq with h | rfl
  · have := rank_lt hq he hi hj h
    rw [hv, hv]
    have : (2 : ℚ) ^ bitRank Le Pos (π (e i)) ≤ 2 ^ bitRank Le Pos (π (e j)) :=
      pow_le_pow_right₀ (by norm_num) this.le
    linarith
  · exact le_rfl

omit [Finite A] in
theorem hv_nonneg (j : Fin N) : 0 ≤ hv e j := by
  rw [hv]
  have : (1 : ℚ) ≤ 2 ^ bitRank Le Pos (π (e j)) := one_le_pow₀ (by norm_num)
  linarith

omit [Finite A] in
theorem hv_pos (hq : BinEnum Le Pos q) (he : BinEnum Le Pt e)
    {i j : Fin N} (hi : i ∈ Cs e) (hj : j ∈ Cs e) (hij : i < j) : 0 < hv e j := by
  have h := rank_lt hq he hi hj hij
  rw [hv]
  have : (2 : ℚ) ≤ 2 ^ bitRank Le Pos (π (e j)) := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

omit [Finite A] in
theorem two_pow_le_D (hq : BinEnum Le Pos q) (_ha₀ : IsBot a₀) (he : BinEnum Le Pt e)
    {j : Fin N} (hj : j ∈ Cs e) : (2 : ℚ) ^ bitRank Le Pos (π (e j)) ≤ Dval A := by
  have hcj := isC_Cs he hj
  have htp : Pos (P .tp a₀) := (pos_iff _ _).mpr (isPt_tp a₀)
  obtain ⟨hle, hne⟩ := hcj.lt_tp a₀
  have hr := hq.bitRank_lt hcj.pos_π htp hle hne
  have hD := hq.two_pow_le_binNum htp (b := fun p => p.1 = WTag.tp) rfl
  have : 2 ^ bitRank Le Pos (π (e j)) ≤ Dval A :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hr.le) hD
  exact_mod_cast this

omit [Finite A] in
theorem one_le_D (hq : BinEnum Le Pos q) (_ha₀ : IsBot a₀) : (1 : ℚ) ≤ Dval A := by
  have htp : Pos (P .tp a₀) := (pos_iff _ _).mpr (isPt_tp a₀)
  have hD := hq.two_pow_le_binNum htp (b := fun p => p.1 = WTag.tp) rfl
  have : 1 ≤ Dval A := le_trans Nat.one_le_two_pow hD
  exact_mod_cast this

/-- The decoded distances form a metric. -/
theorem isMetric_dd (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (he : BinEnum Le Pt e) :
    IsMetric (dd e) := by
  have hD := one_le_D hq ha₀
  have hnV : ∀ i, i ∉ Vs e ↔ i ∈ Cs e := fun i => by rw [mem_Vs, mem_Cs]
  refine isMetric_of (Vs e) (Dval A + 1) (hv e) dd_diag (fun i j => by rw [dd, dd, numOf_symm])
    (fun i hi j hj hij => ?_) (fun i hi j hj => (dd_vc hq ha₀ he hi ((hnV j).mp hj)).1)
    (fun i hi j hj hij => (dd_cc hq he ((hnV i).mp hi) ((hnV j).mp hj) hij).1)
    (fun i hi j hj hij => hv_mono hq he ((hnV i).mp hi) ((hnV j).mp hj) hij)
    (fun i hi j hj hij => hv_pos hq he ((hnV i).mp hi) ((hnV j).mp hj) hij) (by linarith)
    (fun j hj => ?_)
  · rcases dd_vv hq ha₀ he hi hj hij with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · have := two_pow_le_D hq ha₀ he ((hnV j).mp hj)
    rw [hv]
    linarith

omit [Finite A] in
theorem exists_index (he : BinEnum Le Pt e) {t : WTag} {a : A} (h : IsPt t a) :
    ∃ m, e m = P t a := by
  obtain ⟨m, hm⟩ := he.posn_eq ((pt_iff t a).mpr h)
  exact ⟨m, hm.symm⟩

theorem weitzman_split (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (he : BinEnum Le Pt e) :
    weitzman (dd e) Finset.univ =
      weitzman (dd e) (Vs e) + weitzman (dd e) (Cs e) + (Dval A + 1) := by
  have hD := one_le_D hq ha₀
  have hU : Finset.univ = Vs e ∪ Cs e := (Finset.filter_union_filter_not_eq _ _).symm
  rw [hU]
  obtain ⟨iv, hiv⟩ := exists_index he (isPt_vx a₀)
  obtain ⟨ig, hig⟩ := exists_index he (isPt_gx a₀)
  refine weitzman_union (Finset.disjoint_filter_filter_not _ _ _)
    (fun i hi j hj => dd_vc hq ha₀ he hi hj) (fun i hi j hj => ?_) (fun i hi j hj => ?_)
    ⟨iv, mem_Vs.mpr (by rw [hiv]; rfl)⟩ ⟨ig, mem_Cs.mpr (by rw [hig, P_fst]; decide)⟩
  · rcases eq_or_ne i j with rfl | hij
    · rw [dd_diag]; linarith
    · rcases dd_vv hq ha₀ he hi hj hij with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · rcases lt_trichotomy i j with hij | rfl | hij
    · rw [(dd_cc hq he hi hj hij).1, hv]
      have := two_pow_le_D hq ha₀ he hj
      linarith
    · rw [dd_diag]; linarith
    · rw [(dd_cc hq he hj hi hij).2, hv]
      have := two_pow_le_D hq ha₀ he hi
      linarith

theorem chain_eq (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (he : BinEnum Le Pt e)
    {m : Fin N} (hm : e m = P .gx a₀) :
    weitzman (dd e) (Cs e) =
      ∑ i ∈ (Cs e).erase m, (2 : ℚ) ^ bitRank Le Pos (π (e i)) - (((Cs e).card : ℚ) - 1) := by
  have hmC : m ∈ Cs e := mem_Cs.mpr (by rw [hm, P_fst]; decide)
  have hCne : (Cs e).Nonempty := ⟨m, hmC⟩
  have hmin : (Cs e).min' hCne = m := by
    refine le_antisymm (Finset.min'_le _ _ hmC) (Finset.le_min' _ _ _ fun i hi => ?_)
    have hci := isC_Cs he hi
    rw [← he.le_iff, hm, P_surj (e i), (isC_of (isPt_gx a₀) (by decide)).le_iff hci]
    rcases hci with h | ⟨h, -⟩ <;> rw [h]
    · exact Or.inr ⟨rfl, ha₀ _⟩
    · exact Or.inl (by decide)
  have hm0 : hv e m = 0 := by
    rw [hv, hm, π]
    simp only [P_fst, P_snd, πt]
    rw [rank_L0 ha₀]
    norm_num
  have hch := weitzman_chain (hv e) dd_diag (Cs e) hCne
    (fun i hi j hj hij => dd_cc hq he hi hj hij)
    (fun i hi j hj hij => hv_mono hq he hi hj hij) (fun i _ => hv_nonneg i)
  rw [hmin, hm0, add_zero, ← Finset.sum_erase_add _ _ hmC, hm0, add_zero] at hch
  rw [hch]
  simp only [hv, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hmC]
  rw [Nat.cast_sub (Finset.card_pos.mpr hCne)]
  push_cast
  ring

omit [Finite A] in
theorem chainBit_eq (_hq : BinEnum Le Pos q) (_ha₀ : IsBot a₀) (he : BinEnum Le Pt e)
    {m : Fin N} (hm : e m = P .gx a₀) :
    (binNum Le Pos (ChainBit a₀) : ℚ) =
      ∑ i ∈ (Cs e).erase m, (2 : ℚ) ^ bitRank Le Pos (π (e i)) := by
  have hset : {p | Pos p ∧ ChainBit a₀ p} = (fun i => π (e i)) '' ↑((Cs e).erase m) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_erase, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hb⟩
      obtain ⟨s, c, rfl⟩ := P_cases p
      rcases hb with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> simp only [P_fst, P_snd] at hs hc <;> subst hs
      · obtain ⟨i, hi⟩ := exists_index he (isPt_gx c)
        refine ⟨i, ⟨mem_Cs.mpr (by rw [hi, P_fst]; decide), fun him => ?_⟩, by rw [hi]; rfl⟩
        rw [him, hm, P_inj] at hi
        exact hc hi.2.symm
      · obtain ⟨i, hi⟩ := exists_index he (show IsPt .mx c from hc)
        refine ⟨i, ⟨mem_Cs.mpr (by rw [hi, P_fst]; decide), fun him => ?_⟩, by rw [hi]; rfl⟩
        rw [him, hm, P_inj] at hi
        exact absurd hi.1 (by decide)
    · rintro ⟨i, ⟨hi, him⟩, rfl⟩
      have hci := isC_Cs he hi
      refine ⟨hci.pos_π, ?_⟩
      rcases hci with h | ⟨h, hmk⟩
      · left
        refine ⟨by simp [π, h, πt], fun ha => him ?_⟩
        apply he.injective
        rw [hm, P_surj (e i), h]
        exact congrArg _ ha
      · right
        exact ⟨by simp [π, h, πt], hmk⟩
  have hinj : Set.InjOn (fun i => π (e i)) ↑((Cs e).erase m) := by
    intro i hi j hj h
    have hci := isC_Cs he (Finset.mem_of_mem_erase hi)
    have hcj := isC_Cs he (Finset.mem_of_mem_erase hj)
    simp only [π] at h
    rw [hci.π_inj hcj, ← P_surj, ← P_surj] at h
    exact he.injective h
  rw [binNum, hset, finsum_mem_image hinj, finsum_mem_coe_finset]
  push_cast
  rfl

/-- **The threshold comparison**: `th ≤ δ_W(S')` iff `δ_W(V) ≥ |C| - 2`. -/
theorem th_le_iff (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (he : BinEnum Le Pt e) :
    (Dval A : ℚ) + binNum Le Pos (ChainBit a₀) ≤ weitzman (dd e) Finset.univ ↔
      ((Cs e).card : ℚ) - 2 ≤ weitzman (dd e) (Vs e) := by
  obtain ⟨m, hm⟩ := exists_index he (isPt_gx a₀)
  rw [weitzman_split hq ha₀ he, chain_eq hq ha₀ he hm, chainBit_eq hq ha₀ he hm]
  constructor <;> intro h <;> linarith

omit [Finite A] in
theorem card_filter_e (he : BinEnum Le Pt e) (R : interp.Map A → Prop) [DecidablePred R] :
    (Finset.univ.filter fun i => R (e i)).card = {x | Pt x ∧ R x}.ncard := by
  have : {x | Pt x ∧ R x} = e '' ↑(Finset.univ.filter fun i => R (e i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨hx, hR⟩
      obtain ⟨i, rfl⟩ := he.posn_eq hx
      exact ⟨i, hR, rfl⟩
    · rintro ⟨i, hR, rfl⟩
      exact ⟨he.posn_e i, hR⟩
  rw [this, Set.ncard_image_of_injective _ he.injective, Set.ncard_coe_finset]

omit [Language.markedGraph.Structure A] [LinearOrder A] [Finite A] in
theorem P_injective (t : WTag) : Function.Injective (P (A := A) t) :=
  fun _ _ h => (P_inj.mp h).2

omit [Finite A] in
theorem card_Vs (he : BinEnum Le Pt e) : (Vs e).card = Nat.card A := by
  rw [Vs, card_filter_e he (fun x => x.1 = WTag.vx), ← Set.ncard_range_of_injective (P_injective .vx)]
  congr 1
  ext x
  obtain ⟨t, a, rfl⟩ := P_cases x
  simp only [Set.mem_ofPred_eq, Set.mem_range, pt_iff, P_fst, P_inj]
  constructor
  · rintro ⟨-, rfl⟩
    exact ⟨a, rfl, rfl⟩
  · rintro ⟨b, rfl, rfl⟩
    exact ⟨trivial, rfl⟩

theorem card_Cs (he : BinEnum Le Pt e) :
    (Cs e).card = Nat.card A + {a : A | MGMarked a}.ncard := by
  rw [Cs, card_filter_e he (fun x => x.1 ≠ WTag.vx), ← Set.ncard_range_of_injective (P_injective .gx),
    ← (P_injective (A := A) .mx).injOn.ncard_image, ← Set.ncard_union_eq]
  · congr 1
    ext x
    obtain ⟨t, a, rfl⟩ := P_cases x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Set.mem_image, pt_iff, P_fst,
      P_inj]
    cases t <;> simp [IsPt]
  · rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, -, hb⟩
    exact absurd (P_inj.mp hb).1 (by decide)

omit [Finite A] in
theorem ncard_image_I (he : BinEnum Le Pt e) {I : Finset (Fin N)} (hI : I ⊆ Vs e) :
    {a : A | ∃ i ∈ I, (e i).2 0 = a}.ncard = I.card := by
  have : {a : A | ∃ i ∈ I, (e i).2 0 = a} = (fun i => (e i).2 0) '' ↑I := by
    ext a; simp
  rw [this, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro i hi j hj h
  apply he.injective
  rw [e_Vs (hI hi), e_Vs (hI hj)]
  exact congrArg _ h

theorem bound_iff (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (he : BinEnum Le Pt e) :
    ((Cs e).card : ℚ) - 2 ≤ weitzman (dd e) (Vs e) ↔ IndepOn (MGAdj (A := A)) MGMarked := by
  have hT : ∀ i ∈ Vs e, ∀ j ∈ Vs e, i ≠ j →
      (dd e i j = 1 ∧ ¬¬AdjS ((e i).2 0) ((e j).2 0)) ∨
        (dd e i j = 2 ∧ ¬AdjS ((e i).2 0) ((e j).2 0)) := by
    intro i hi j hj hij
    rcases dd_vv hq ha₀ he hi hj hij with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, not_not.mpr h2⟩
    · exact Or.inr h
  have hCV : ((Cs e).card : ℚ) = (Vs e).card + {a : A | MGMarked a}.ncard := by
    rw [card_Cs he, card_Vs he]
    push_cast
    ring
  obtain ⟨iv, hiv⟩ := exists_index he (isPt_vx a₀)
  have hivV : iv ∈ Vs e := mem_Vs.mpr (by rw [hiv, P_fst])
  constructor
  · intro h
    obtain ⟨I, hIV, hIne, hIind, hIle⟩ := exists_indep_weitzman_le
      (ind := fun i j => ¬AdjS ((e i).2 0) ((e j).2 0))
      (fun i j h => by rwa [adjS_comm]) (Vs e) ⟨iv, hivV⟩ hT
    refine ⟨fun a => ∃ i ∈ I, (e i).2 0 = a, fun x y hx hy hxy => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := fun h => hxy (h ▸ rfl)
      exact fun hadj => hIind i hi j hj hij (Or.inl hadj)
    · rw [ncard_image_I he hIV]
      have : ({a : A | MGMarked a}.ncard : ℚ) ≤ I.card := by linarith
      exact_mod_cast this
  · rintro ⟨S, hS, hk⟩
    classical
    let I := (Vs e).filter fun i => S ((e i).2 0)
    have hIV : I ⊆ Vs e := Finset.filter_subset _ _
    have hIS : {a : A | ∃ i ∈ I, (e i).2 0 = a} = {a | S a} := by
      ext a
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro ha
        obtain ⟨i, hi⟩ := exists_index he (isPt_vx a)
        refine ⟨i, Finset.mem_filter.mpr ⟨mem_Vs.mpr (by rw [hi, P_fst]), ?_⟩, ?_⟩
        · rw [hi, P_snd]; exact ha
        · rw [hi, P_snd]
    have hcard : I.card = {a | S a}.ncard := by rw [← hIS, ncard_image_I he hIV]
    have hind : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬AdjS ((e i).2 0) ((e j).2 0) := by
      intro i hi j hj hij hadj
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      have hne : (e i).2 0 ≠ (e j).2 0 := by
        intro h
        apply hij
        apply he.injective
        rw [e_Vs hi'.1, e_Vs hj'.1, h]
      rcases hadj with h | h
      · exact hS _ _ hi'.2 hj'.2 hne h
      · exact hS _ _ hj'.2 hi'.2 (Ne.symm hne) h
    rcases I.eq_empty_or_nonempty with hI0 | hIne
    · have hk0 : {a : A | MGMarked a}.ncard = 0 := by
        rw [← hcard, hI0, Finset.card_empty] at hk
        omega
      have := le_weitzman_indep (d := dd e) (Vs e) hT {iv} (Finset.singleton_subset_iff.mpr hivV)
        (Finset.singleton_nonempty _) (fun i hi j hj hij => by
          rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hij
          exact absurd rfl hij)
      rw [hCV, hk0]
      simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_zero] at this ⊢
      linarith
    · have := le_weitzman_indep (d := dd e) (Vs e) hT I hIV hIne hind
      have hk' : ({a : A | MGMarked a}.ncard : ℚ) ≤ I.card := by
        rw [hcard]; exact_mod_cast hk
      rw [hCV]
      linarith

end Correct

/-- **Correctness of the reduction**: a finite nonempty ordered marked graph
has an independent set at least as large as its marked set iff the
interpreted structure is a well-formed yes-instance of the decision variant
of `DiversityComputation[δ_W]`. -/
theorem correct (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : IndependentSet A ↔ (Spec.wellFormed ⊓ Spec.problem) (interp.Map A) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, IsBot a₀ := Finite.exists_min (id : A → A)
  obtain ⟨Q, q, hq⟩ := exists_binEnum (isLinOrd (A := A)) Spec.WDPos
  obtain ⟨N, e, he⟩ := exists_binEnum (isLinOrd (A := A)) Spec.WDPt
  rw [DecisionProblem.min_holds]
  have hwf : Spec.wellFormed (interp.Map A) := Spec.realize_wfSentence.mpr wf
  change HasLargeIndependentSet A ↔ _ ∧ Spec.Holds (interp.Map A)
  rw [Spec.holds_iff he]
  obtain ⟨hcard, hdist, hWF, hth⟩ := readInstance_facts hq ha₀ he
  obtain ⟨hw, hm⟩ := weitzman_cast hcard _ (dd e) hdist
  simp only [Problem.IsYes, hw, hm, hth, th_le_iff hq ha₀ he, bound_iff hq ha₀ he]
  unfold HasLargeIndependentSet
  exact ⟨fun h => ⟨hwf, hWF, isMetric_dd hq ha₀ he, h.2⟩, fun h => ⟨inferInstance, h.2.2.2⟩⟩

end WRed

open WRed in
/-- **Independent Set reduces to the decision variant of
`DiversityComputation[δ_W]`**, by an ordered first-order reduction. -/
noncomputable def indSet_ordered_fo_reduction_weitzman :
    IndependentSet ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := WTag
  dim := 1
  toInterpretation := interp
  correct A _ _ _ _ := correct A
