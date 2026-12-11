import Spec
import Proof.DecW
import Mathlib.Combinatorics.Colex

/-!
# Well-formed structures and their decoding

The facts stated by `Spec.wfSentence`, unpacked, and what they say about `Spec.decodeStr`.
-/

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.pgqDb.Structure A]

/-! ### The relations, as predicates -/

/-- `val a`. -/
def IsVal (a : A) : Prop := RelMap pqVal ![a]
/-- `pos a`. -/
def IsPos (a : A) : Prop := RelMap pqPos ![a]
/-- `tup a`. -/
def IsTup (a : A) : Prop := RelMap pqTup ![a]
/-- `lt a b`. -/
def Lt (a b : A) : Prop := RelMap pqLt ![a, b]
/-- `bit v p`. -/
def Bit (v p : A) : Prop := RelMap pqBit ![v, p]
/-- `rel p`. -/
def IsRel (p : A) : Prop := RelMap pqRel ![p]
/-- `inRel t p`. -/
def InRel (t p : A) : Prop := RelMap pqInRel ![t, p]
/-- `entry t p v`. -/
def Entry (t p v : A) : Prop := RelMap pqEntry ![t, p, v]
/-- `cand p v`. -/
def Cand (p v : A) : Prop := RelMap pqCand ![p, v]

variable (A) in
/-- The facts stated by the well-formedness sentence. -/
structure WfFacts : Prop where
  sort : ∀ a : A, (IsVal a ∨ IsPos a ∨ IsTup a) ∧ ¬ (IsVal a ∧ IsPos a) ∧ ¬ (IsVal a ∧ IsTup a) ∧
    ¬ (IsPos a ∧ IsTup a)
  lt_pos : ∀ a b : A, Lt a b → IsPos a ∧ IsPos b
  lt_irrefl : ∀ a : A, ¬ Lt a a
  lt_trans : ∀ a b c : A, Lt a b → Lt b c → Lt a c
  lt_total : ∀ a b : A, IsPos a → IsPos b → a = b ∨ Lt a b ∨ Lt b a
  bit_sort : ∀ v p : A, Bit v p → IsVal v ∧ IsPos p
  bit_ext : ∀ v w : A, IsVal v → IsVal w → (∀ p, Bit v p ↔ Bit w p) → v = w
  rel_pos : ∀ p : A, IsRel p → IsPos p
  rel_down : ∀ p q : A, IsRel p → Lt q p → IsRel q
  inRel_sort : ∀ t p : A, InRel t p → IsTup t ∧ IsRel p
  tup_inRel : ∀ t : A, IsTup t → ∃ p, InRel t p
  inRel_fun : ∀ t p q : A, InRel t p → InRel t q → p = q
  entry_sort : ∀ t p v : A, Entry t p v → IsTup t ∧ IsPos p ∧ IsVal v
  entry_fun : ∀ t p v w : A, Entry t p v → Entry t p w → v = w
  entry_down : ∀ t p v q : A, Entry t p v → Lt q p → ∃ w, Entry t q w
  cand_sort : ∀ p v : A, Cand p v → IsPos p ∧ IsVal v
  cand_fun : ∀ p v w : A, Cand p v → Cand p w → v = w
  cand_down : ∀ p v q : A, Cand p v → Lt q p → ∃ w, Cand q w

theorem wfFacts_of_realize (q : Problem.Param) (h : A ⊨ wfSentence q) : WfFacts A := by
  simp only [wfSentence, wfSorts, wfOrder, wfBits, wfRels, wfTuples, wfEntries, wfCand,
    Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl] at h
  obtain ⟨⟨⟨⟨⟨⟨hS, hO1, hO2, hO3, hO4⟩, hB1, hB2⟩, hR1, hR2⟩, hT1, hT2, hT3, -⟩, hE1, hE2, hE3⟩,
    hC1, hC2, hC3⟩ := h
  refine ⟨fun a => ?_, fun a b => ?_, fun a => ?_, fun a b c => ?_, fun a b => ?_, fun v p => ?_,
    fun v w => ?_, fun p => ?_, fun p q => ?_, fun t p => ?_, fun t => ?_, fun t p q => ?_,
    fun t p v => ?_, fun t p v w => ?_, fun t p v q => ?_, fun p v => ?_, fun p v w => ?_,
    fun p v q => ?_⟩
  all_goals simp only [IsVal, IsPos, IsTup, Lt, Bit, IsRel, InRel, Entry, Cand]
  · simpa using hS ![a]
  · simpa [Lt, IsPos] using hO1 ![a, b]
  · simpa [Lt] using hO2 ![a]
  · intro h1 h2; simpa [Lt] using hO3 ![a, b, c] ⟨by simpa using h1, by simpa using h2⟩
  · intro h1 h2; simpa [Lt] using hO4 ![a, b] ⟨by simpa using h1, by simpa using h2⟩
  · simpa [Bit, IsVal, IsPos] using hB1 ![v, p]
  · intro h1 h2 h3
    exact hB2 ![v, w] ⟨by simpa using h1, by simpa using h2, fun i => by simpa using h3 (i 0)⟩
  · simpa [IsRel, IsPos] using hR1 ![p]
  · intro h1 h2; simpa [IsRel] using hR2 ![p, q] ⟨by simpa using h1, by simpa using h2⟩
  · simpa [InRel, IsTup, IsRel] using hT1 ![t, p]
  · intro h1
    obtain ⟨i, hi⟩ := hT2 ![t] (by simpa using h1)
    exact ⟨i 0, by simpa using hi⟩
  · intro h1 h2; simpa using hT3 ![t, p, q] ⟨by simpa using h1, by simpa using h2⟩
  · intro h1
    have := hE1 ![t, p, v]
    simpa [Entry, IsTup, IsPos, IsVal] using this (by simpa using h1)
  · intro h1 h2
    have := hE2 ![t, p, v, w]
    simpa using this ⟨by simpa using h1, by simpa using h2⟩
  · intro h1 h2
    have := hE3 ![t, p, v, q]
    obtain ⟨i, hi⟩ := this ⟨by simpa using h1, by simpa using h2⟩
    exact ⟨i 0, by simpa using hi⟩
  · simpa [Cand, IsPos, IsVal] using hC1 ![p, v]
  · intro h1 h2; simpa using hC2 ![p, v, w] ⟨by simpa using h1, by simpa using h2⟩
  · intro h1 h2
    obtain ⟨i, hi⟩ := hC3 ![p, v, q] ⟨by simpa using h1, by simpa using h2⟩
    exact ⟨i 0, by simpa using hi⟩

/-! ### The decoding, read off the relations -/

variable (A) in
/-- The relations as Booleans, decided classically (the decoder of `Spec.decodeStr`). -/
noncomputable def rbA : ∀ {n : ℕ}, Language.pgqDb.Relations n → (Fin n → A) → Bool :=
  fun R a => @decide (RelMap R a) (Classical.propDecidable _)

theorem decodeStr_eq_rbA [Fintype A] : decodeStr A = decodeWith (rbA A) := rfl

open Classical

section Facts

variable [Fintype A]

/-- The rank of an element. -/
noncomputable def rk (a : A) : ℕ := rank (rbA A) a

/-- The number written by an element. -/
noncomputable def vl (a : A) : ℕ := value (rbA A) a

theorem rk_eq (a : A) : rk a = (Finset.univ.filter fun b => Lt b a).card := by
  unfold rk rank rbA Lt
  congr 1

theorem vl_eq (v : A) : vl v = ∑ p ∈ Finset.univ.filter (fun p => Bit v p), 2 ^ rk p := by
  unfold vl value rbA Bit rk
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp

variable (hF : WfFacts A)
include hF

theorem rk_lt_rk {p q : A} (h : Lt p q) : rk p < rk q := by
  rw [rk_eq, rk_eq]
  refine Finset.card_lt_card ⟨fun b hb => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hF.lt_trans _ _ _ hb h
  · have : p ∈ Finset.univ.filter fun b => Lt b p := hsub (by simpa using h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hF.lt_irrefl _ this

theorem rk_inj {p q : A} (hp : IsPos p) (hq : IsPos q) (h : rk p = rk q) : p = q := by
  rcases hF.lt_total p q hp hq with h' | h' | h'
  · exact h'
  · exact absurd h (rk_lt_rk hF h').ne
  · exact absurd h (rk_lt_rk hF h').ne'

omit hF in
theorem rk_eq_zero_iff (p : A) : rk p = 0 ↔ ∀ b, ¬ Lt b p := by
  rw [rk_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

theorem rk_eq_succ_iff (p : A) (j : ℕ) :
    rk p = j + 1 ↔ ∃ b, Lt b p ∧ rk b = j ∧ ∀ c, Lt c p → c = b ∨ Lt c b := by
  constructor
  · intro h
    have hne : (Finset.univ.filter fun b => Lt b p).Nonempty := by
      rw [← Finset.card_pos, ← rk_eq, h]; omega
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image _ rk hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hmax
    have hc : ∀ c, Lt c p → c = b ∨ Lt c b := by
      intro c hc
      rcases hF.lt_total c b (hF.lt_pos _ _ hc).1 (hF.lt_pos _ _ hb).1 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd (hmax c hc) (not_le.mpr (rk_lt_rk hF h'))
    refine ⟨b, hb, ?_, hc⟩
    have heq : (Finset.univ.filter fun c => Lt c p) =
        insert b (Finset.univ.filter fun c => Lt c b) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · exact hc c
      · rintro (rfl | h')
        · exact hb
        · exact hF.lt_trans _ _ _ h' hb
    have hnot : b ∉ Finset.univ.filter fun c => Lt c b := by
      simpa using hF.lt_irrefl b
    rw [rk_eq, heq, Finset.card_insert_of_notMem hnot, ← rk_eq] at h
    omega
  · rintro ⟨b, hb, hj, hc⟩
    have heq : (Finset.univ.filter fun c => Lt c p) =
        insert b (Finset.univ.filter fun c => Lt c b) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · exact hc c
      · rintro (rfl | h')
        · exact hb
        · exact hF.lt_trans _ _ _ h' hb
    have hnot : b ∉ Finset.univ.filter fun c => Lt c b := by
      simpa using hF.lt_irrefl b
    rw [rk_eq, heq, Finset.card_insert_of_notMem hnot, ← rk_eq, hj]

/-- A downward-closed set of `m` positions has exactly the ranks below `m`. -/
theorem downClosed_ranks (S : Finset A) (hpos : ∀ p ∈ S, IsPos p)
    (hdown : ∀ p ∈ S, ∀ q, Lt q p → q ∈ S) :
    (∀ p ∈ S, rk p < S.card) ∧ ∀ j < S.card, ∃ p ∈ S, rk p = j := by
  have h1 : ∀ p ∈ S, rk p < S.card := by
    intro p hp
    rw [rk_eq]
    refine Finset.card_lt_card ⟨fun b hb => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hdown p hp b hb
    · have := hsub hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hF.lt_irrefl _ this
  refine ⟨h1, fun j hj => ?_⟩
  have himg : S.image rk = Finset.range S.card := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (h1 p hp)
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      intro p hp q hq h
      exact rk_inj hF (hpos p hp) (hpos q hq) h
  have : j ∈ S.image rk := by rw [himg]; exact Finset.mem_range.mpr hj
  obtain ⟨p, hp, h⟩ := Finset.mem_image.mp this
  exact ⟨p, hp, h⟩

/-! ### Values -/

theorem testBit_vl (v : A) (j : ℕ) : (vl v).testBit j ↔ ∃ p, Bit v p ∧ rk p = j := by
  have hsum : vl v = ∑ i ∈ (Finset.univ.filter fun p => Bit v p).image rk, 2 ^ i := by
    rw [vl_eq, Finset.sum_image]
    intro p hp q hq h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    exact rk_inj hF (hF.bit_sort _ _ hp).2 (hF.bit_sort _ _ hq).2 h
  rw [hsum, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp

theorem vl_inj {v w : A} (hv : IsVal v) (hw : IsVal w) (h : vl v = vl w) : v = w := by
  refine hF.bit_ext v w hv hw fun p => ?_
  have key : ∀ v w : A, vl v = vl w → Bit v p → Bit w p := by
    intro v w h hb
    have : (vl w).testBit (rk p) := by
      rw [← h, testBit_vl hF]; exact ⟨p, hb, rfl⟩
    obtain ⟨p', hp', hr⟩ := (testBit_vl hF w _).mp this
    have := rk_inj hF (hF.bit_sort _ _ hp').2 (hF.bit_sort _ _ hb).2 hr
    rw [← this]; exact hp'
  exact ⟨key v w h, key w v h.symm⟩

theorem vl_eq_iff (v : A) (c : ℕ) :
    vl v = c ↔ (∀ p, Bit v p → c.testBit (rk p)) ∧
      ∀ j ∈ c.bitIndices, ∃ p, IsPos p ∧ rk p = j ∧ Bit v p := by
  constructor
  · rintro rfl
    refine ⟨fun p hp => (testBit_vl hF v _).mpr ⟨p, hp, rfl⟩, fun j hj => ?_⟩
    obtain ⟨p, hp, hr⟩ := (testBit_vl hF v j).mp (Nat.mem_bitIndices.mp hj)
    exact ⟨p, (hF.bit_sort _ _ hp).2, hr, hp⟩
  · rintro ⟨h1, h2⟩
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Bool.eq_iff_iff, testBit_vl hF]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact h1 p hp
    · intro hj
      obtain ⟨p, -, hr, hb⟩ := h2 j (Nat.mem_bitIndices.mpr hj)
      exact ⟨p, hb, hr⟩

/-! ### Reading a list -/

section ReadList

variable (E : A → A → Prop)

/-- The hypotheses under which a binary relation describes a list. -/
structure ListRel : Prop where
  sort : ∀ p v, E p v → IsPos p ∧ IsVal v
  func : ∀ p v w, E p v → E p w → v = w
  down : ∀ p v q, E p v → Lt q p → ∃ w, E q w

/-- The characterization of the list described by `E`, as a tuple of values. -/
def ListChar {n : ℕ} (a : Fin n → A) : Prop :=
  (∀ j : Fin n, ∃ p, IsPos p ∧ rk p = j ∧ E p (a j)) ∧ ¬ ∃ p v, rk p = n ∧ E p v

variable {E}

omit hF in
theorem listChar_unique (hE : ListRel E) {n m : ℕ} {a : Fin n → A} {b : Fin m → A}
    (ha : ListChar E a) (hb : ListChar E b) (hF : WfFacts A) :
    n = m ∧ ∀ (j : ℕ) (hj : j < n) (hj' : j < m), a ⟨j, hj⟩ = b ⟨j, hj'⟩ := by
  have hnm : n = m := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨p, -, hp, he⟩ := hb.1 ⟨n, h⟩
      exact ha.2 ⟨p, _, hp, he⟩
    · obtain ⟨p, -, hp, he⟩ := ha.1 ⟨m, h⟩
      exact hb.2 ⟨p, _, hp, he⟩
  refine ⟨hnm, fun j hj hj' => ?_⟩
  obtain ⟨p, hp, hpr, hpe⟩ := ha.1 ⟨j, hj⟩
  obtain ⟨p', hp', hpr', hpe'⟩ := hb.1 ⟨j, hj'⟩
  have : p = p' := rk_inj hF hp hp' (by simp only at hpr hpr'; rw [hpr, hpr'])
  subst this
  exact hE.func _ _ _ hpe hpe'

theorem readList_spec (hE : ListRel E) :
    ∃ (m : ℕ) (a : Fin m → A), (∀ j, IsVal (a j)) ∧ ListChar E a ∧
      readList (rbA A) (fun p v => decide (E p v)) = List.ofFn (fun j => vl (a j)) := by
  let S : Finset A := Finset.univ.filter fun p => ∃ v, E p v
  let pairs : Finset (A × A) := Finset.univ.filter fun pv => E pv.1 pv.2
  have hcard : pairs.card = S.card := by
    have : pairs.image Prod.fst = S := by
      ext p
      simp [pairs, S]
    rw [← this, Finset.card_image_of_injOn]
    rintro ⟨p, v⟩ hpv ⟨p', v'⟩ hpv' (h : p = p')
    subst h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, pairs] at hpv hpv'
    rw [hE.func _ _ _ hpv hpv']
  obtain ⟨hlt, hsurj⟩ := downClosed_ranks hF S
    (fun p hp => by
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hp).2
      exact (hE.sort _ _ hv).1)
    (fun p hp q hq => by
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨w, hw⟩ := hE.down _ _ _ hv hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw⟩)
  let m := S.card
  have hp : ∀ j : Fin m, ∃ p v, E p v ∧ rk p = j := by
    intro j
    obtain ⟨p, hp, hr⟩ := hsurj j j.2
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨p, v, hv, hr⟩
  choose P a hPa hPr using hp
  refine ⟨m, a, fun j => (hE.sort _ _ (hPa j)).2, ⟨fun j => ⟨P j, (hE.sort _ _ (hPa j)).1,
    hPr j, hPa j⟩, ?_⟩, ?_⟩
  · rintro ⟨p, v, hr, he⟩
    have := hlt p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, he⟩)
    omega
  · apply List.ext_getElem
    · simp only [readList, List.length_map, List.length_range, List.length_ofFn]
      change _ = S.card
      rw [← hcard]
      congr 1
    · intro j h1 h2
      simp only [List.getElem_ofFn]
      simp only [readList, List.getElem_map, List.getElem_range]
      have hj : j < m := by simpa using h2
      rw [Finset.sum_eq_single (P ⟨j, hj⟩, a ⟨j, hj⟩)]
      · rfl
      · rintro ⟨p, v⟩ hpv hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hpv
        exfalso
        apply hne
        have hpp : p = P ⟨j, hj⟩ := rk_inj hF (hE.sort _ _ hpv.1).1 (hE.sort _ _ (hPa _)).1
          (by rw [hPr]; exact hpv.2)
        subst hpp
        rw [hE.func _ _ _ hpv.1 (hPa _)]
      · intro hn
        exfalso
        apply hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact ⟨hPa _, hPr _⟩

theorem readList_eq_iff (hE : ListRel E) {n : ℕ} (b : Fin n → A) (hb : ∀ j, IsVal (b j)) :
    readList (rbA A) (fun p v => decide (E p v)) = List.ofFn (fun j => vl (b j)) ↔
      ListChar E b := by
  obtain ⟨m, a, ha, hac, heq⟩ := readList_spec hF hE
  rw [heq]
  constructor
  · intro h
    have hnm : m = n := by simpa using congrArg List.length h
    subst hnm
    have : a = b := by
      funext j
      refine vl_inj hF (ha j) (hb j) ?_
      have := congrArg (fun l => l[j.1]?) h
      simpa using this
    subst this
    exact hac
  · intro hbc
    obtain ⟨hnm, hab⟩ := listChar_unique hE hac hbc hF
    subst hnm
    congr 1
    funext j
    rw [hab j.1 j.2 j.2]

theorem mem_readList (hE : ListRel E) {c : ℕ}
    (h : c ∈ readList (rbA A) (fun p v => decide (E p v))) : ∃ p v, E p v ∧ vl v = c := by
  obtain ⟨m, a, ha, hac, heq⟩ := readList_spec hF hE
  rw [heq, List.mem_ofFn] at h
  obtain ⟨j, rfl⟩ := h
  obtain ⟨p, -, -, he⟩ := hac.1 j
  exact ⟨p, a j, he, rfl⟩

theorem length_readList (hE : ListRel E) (n : ℕ) :
    (readList (rbA A) (fun p v => decide (E p v))).length = n ↔
      (∀ j < n, ∃ p v, IsPos p ∧ rk p = j ∧ E p v) ∧ ¬ ∃ p v, rk p = n ∧ E p v := by
  obtain ⟨m, a, ha, hac, heq⟩ := readList_spec hF hE
  rw [heq, List.length_ofFn]
  constructor
  · rintro rfl
    exact ⟨fun j hj => by
      obtain ⟨p, hp, hr, he⟩ := hac.1 ⟨j, hj⟩
      exact ⟨p, _, hp, hr, he⟩, hac.2⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨p, v, -, hp, he⟩ := h1 m h
      exact hac.2 ⟨p, v, hp, he⟩
    · obtain ⟨p, -, hp, he⟩ := hac.1 ⟨n, h⟩
      exact h2 ⟨p, _, hp, he⟩

theorem readList_vals (hE : ListRel E) (l : List ℕ)
    (h : readList (rbA A) (fun p v => decide (E p v)) = l) :
    ∃ a : Fin l.length → A, (∀ j, IsVal (a j)) ∧ l = List.ofFn (fun j => vl (a j)) := by
  obtain ⟨m, a, ha, hac, heq⟩ := readList_spec hF hE
  rw [heq] at h
  subst h
  refine ⟨fun j => a (Fin.cast (by simp) j), fun j => ha _, ?_⟩
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp

theorem listChar_cover (hE : ListRel E) {n : ℕ} {a : Fin n → A} (ha : ListChar E a)
    {p v : A} (hpv : E p v) : ∃ j : Fin n, rk p = j ∧ a j = v := by
  let S : Finset A := Finset.univ.filter fun p => ∃ v, E p v
  obtain ⟨hlt, hsurj⟩ := downClosed_ranks hF S
    (fun p hp => by
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hp).2
      exact (hE.sort _ _ hv).1)
    (fun p hp q hq => by
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨w, hw⟩ := hE.down _ _ _ hv hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw⟩)
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hpv⟩
  have hpn : rk p < n := by
    by_contra hge
    have h1 := hlt p hpS
    obtain ⟨q, hq, hqr⟩ := hsurj n (by omega)
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hq).2
    exact ha.2 ⟨q, w, hqr, hw⟩
  obtain ⟨q, hq, hqr, hqe⟩ := ha.1 ⟨rk p, hpn⟩
  have : q = p := rk_inj hF hq (hE.sort _ _ hpv).1 hqr
  subst this
  exact ⟨⟨rk q, hpn⟩, rfl, hE.func _ _ _ hqe hpv⟩

theorem mem_readList_of (hE : ListRel E) {p v : A} (hpv : E p v) :
    vl v ∈ readList (rbA A) (fun p v => decide (E p v)) := by
  obtain ⟨m, a, ha, hac, heq⟩ := readList_spec hF hE
  obtain ⟨j, -, hj⟩ := listChar_cover hF hE hac hpv
  rw [heq, List.mem_ofFn]
  exact ⟨j, by rw [hj]⟩

end ReadList

/-! ### The database -/

omit [Fintype A] in
theorem listRel_entry (t : A) : ListRel (Entry t) :=
  ⟨fun _ _ h => ⟨(hF.entry_sort _ _ _ h).2.1, (hF.entry_sort _ _ _ h).2.2⟩,
    fun p v w => hF.entry_fun t p v w, fun p v q => hF.entry_down t p v q⟩

omit [Fintype A] in
theorem listRel_cand : ListRel (Cand (A := A)) :=
  ⟨hF.cand_sort, hF.cand_fun, hF.cand_down⟩

omit hF in
/-- The list of a tuple element. -/
theorem tupList_eq (t : A) :
    (readList (rbA A) fun p v => rbA A pqEntry ![t, p, v]) =
      readList (rbA A) (fun p v => decide (Entry t p v)) := rfl

variable (A) in
/-- The number of relations. -/
noncomputable def nrel : ℕ := (Finset.univ.filter fun p : A => IsRel p).card

omit hF in
theorem db_eq : (decodeStr A).db = (List.range (nrel A)).map (readRel (rbA A)) := by
  simp only [decodeStr_eq_rbA, decodeWith, nrel]
  congr 2

omit hF in
theorem tuple_eq : (decodeStr A).tuple = readList (rbA A) (fun p v => decide (Cand p v)) := rfl

theorem rel_rank_iff (r : ℕ) : (∃ p : A, IsRel p ∧ rk p = r) ↔ r < nrel A := by
  obtain ⟨hlt, hsurj⟩ := downClosed_ranks hF (Finset.univ.filter fun p : A => IsRel p)
    (fun p hp => hF.rel_pos p (Finset.mem_filter.mp hp).2)
    (fun p hp q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hF.rel_down p q (Finset.mem_filter.mp hp).2 hq⟩)
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hlt p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  · intro hr
    obtain ⟨p, hp, hpr⟩ := hsurj r hr
    exact ⟨p, (Finset.mem_filter.mp hp).2, hpr⟩

omit hF in
theorem mem_readRel (r : ℕ) (l : List ℕ) :
    l ∈ readRel (rbA A) r ↔ ∃ t p, InRel t p ∧ rk p = r ∧
      readList (rbA A) (fun p v => decide (Entry t p v)) = l := by
  simp only [readRel, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨t, p, ⟨h1, h2⟩, h3⟩
    refine ⟨t, p, ?_, h2, h3⟩
    simpa [rbA, InRel] using h1
  · rintro ⟨t, p, h1, h2, h3⟩
    exact ⟨t, p, ⟨by simpa [rbA, InRel] using h1, h2⟩, h3⟩

theorem mem_db_iff (r : ℕ) (l : List ℕ) :
    l ∈ (decodeStr A).db.getD r ∅ ↔ ∃ t p, InRel t p ∧ IsRel p ∧ rk p = r ∧
      readList (rbA A) (fun p v => decide (Entry t p v)) = l := by
  rw [db_eq]
  by_cases hr : r < nrel A
  · rw [List.getD_eq_getElem _ _ (by simpa using hr)]
    simp only [List.getElem_map, List.getElem_range, mem_readRel]
    constructor
    · rintro ⟨t, p, h1, h2, h3⟩
      exact ⟨t, p, h1, (hF.inRel_sort _ _ h1).2, h2, h3⟩
    · rintro ⟨t, p, h1, -, h2, h3⟩
      exact ⟨t, p, h1, h2, h3⟩
  · rw [List.getD_eq_default _ _ (by simpa using hr)]
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨t, p, -, h1, h2, -⟩
    exact hr ((rel_rank_iff hF r).mp ⟨p, h1, h2⟩)

theorem mem_adom_iff (c : ℕ) :
    c ∈ Problem.Database.adom (decodeStr A).db ↔ ∃ t p v : A, Entry t p v ∧ vl v = c := by
  constructor
  · rintro ⟨R, hR, l, hl, hc⟩
    rw [db_eq, List.mem_map] at hR
    obtain ⟨r, -, rfl⟩ := hR
    obtain ⟨t, p, -, -, rfl⟩ := (mem_readRel r l).mp hl
    obtain ⟨p', v, he, hv⟩ := mem_readList hF (listRel_entry hF t) hc
    exact ⟨t, p', v, he, hv⟩
  · rintro ⟨t, p, v, he, rfl⟩
    obtain ⟨p', hp'⟩ := hF.tup_inRel t (hF.entry_sort _ _ _ he).1
    have hr : rk p' < nrel A := (rel_rank_iff hF _).mp ⟨p', (hF.inRel_sort _ _ hp').2, rfl⟩
    refine ⟨readRel (rbA A) (rk p'), ?_, readList (rbA A) (fun p v => decide (Entry t p v)),
      (mem_readRel _ _).mpr ⟨t, p', hp', rfl, rfl⟩, mem_readList_of hF (listRel_entry hF t) he⟩
    rw [db_eq, List.mem_map]
    exact ⟨rk p', List.mem_range.mpr hr, rfl⟩

omit hF in
theorem conforms_iff (S : List ℕ) :
    Problem.Conforms S (decodeStr A).db ↔ nrel A = S.length ∧
      ∀ (r : ℕ) (hr : r < S.length) (t p : A), InRel t p → rk p = r →
        (readList (rbA A) (fun p v => decide (Entry t p v))).length = S[r] := by
  unfold Problem.Conforms
  rw [List.forall₂_iff_get]
  simp only [db_eq, List.length_map, List.length_range, List.get_eq_getElem, List.getElem_map,
    List.getElem_range]
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, fun r hr t p ht hp => ?_⟩
    exact h r (by omega) hr _ ((mem_readRel r _).mpr ⟨t, p, ht, hp, rfl⟩)
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, fun r h1 h2 l hl => ?_⟩
    obtain ⟨t, p, ht, hp, rfl⟩ := (mem_readRel r l).mp hl
    exact h r h2 t p ht hp

end Facts

end PGQ
