import Proof.Basic

/-!
# The arithmetic of the certificate

Ripple-carry additions (soundness and existence), long division by a binary
denominator along a linear order of steps, running totals along the entries, and the
analytic bound that makes a polynomial number of quotient digits enough.
-/

namespace DCProof

open DescriptiveComplexity

open Classical

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Ripple-carry additions -/

section Ripple

variable {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}

/-- `s` is the sum of `x` and `y` with carries `c`, carry-in `cin` and carry-out `cout`. -/
def RippleOK (Le : A → A → Prop) (Posn : A → Prop) (x y s c : A → Prop) (cin cout : Prop) :
    Prop :=
  (∀ p, Posn p → (s p ↔ Xor (x p) (Xor (y p) (c p)))) ∧
  (∀ p q, SuccPos Le Posn p q → (c q ↔ maj (x p) (y p) (c p))) ∧
  (∀ p, MinPos Le Posn p → (c p ↔ cin)) ∧
  (∀ p, MaxPos Le Posn p → (cout ↔ maj (x p) (y p) (c p)))

theorem ripple_sound (hlin : IsLinOrd Le) {n : ℕ} (hn : ({p : A | Posn p} : Set A).ncard = n)
    (hne : ∃ p, Posn p) {x y s c : A → Prop} {cin cout : Prop}
    (h : RippleOK Le Posn x y s c cin cout) :
    binNum Le Posn s + 2 ^ n * (if cout then 1 else 0) =
      binNum Le Posn x + binNum Le Posn y + (if cin then 1 else 0) :=
  binNum_ripple hlin n Posn c cin cout hn h.1 h.2.1 h.2.2.1 h.2.2.2
    (fun hno => False.elim (let ⟨p, hp⟩ := hne; hno p hp))

theorem ripple_complete (hlin : IsLinOrd Le) {n : ℕ}
    (hn : ({p : A | Posn p} : Set A).ncard = n) (hne : ∃ p, Posn p)
    {x y s : A → Prop} {cin cout : Prop}
    (h : binNum Le Posn s + 2 ^ n * (if cout then 1 else 0) =
      binNum Le Posn x + binNum Le Posn y + (if cin then 1 else 0)) :
    RippleOK Le Posn x y s (carryOf Le Posn x y cin) cin cout := by
  have hsucc : ∀ p q, SuccPos Le Posn p q →
      (carryOf Le Posn x y cin q ↔ maj (x p) (y p) (carryOf Le Posn x y cin p)) :=
    fun p q hpq => carryOf_succ hlin hpq
  have hmin : ∀ p, MinPos Le Posn p → (carryOf Le Posn x y cin p ↔ cin) :=
    fun p hp => carryOf_min hlin hp
  let c := carryOf Le Posn x y cin
  let s' : A → Prop := fun p => Xor (x p) (Xor (y p) (c p))
  let cout' : Prop := ∃ m, MaxPos Le Posn m ∧ maj (x m) (y m) (c m)
  have hmax' : ∀ p, MaxPos Le Posn p → (cout' ↔ maj (x p) (y p) (c p)) := by
    intro p hp
    constructor
    · rintro ⟨m, hm, hmaj⟩
      rwa [maxPos_unique hlin hm hp] at hmaj
    · intro hmaj
      exact ⟨p, hp, hmaj⟩
  have h' := ripple_sound hlin hn hne (s := s') (c := c) (cout := cout')
    ⟨fun p _ => Iff.rfl, hsucc, hmin, hmax'⟩
  obtain ⟨heq, hiff⟩ := eq_of_add_two_pow (binNum_lt_two_pow hlin n Posn hn s')
    (binNum_lt_two_pow hlin n Posn hn s) (h'.trans h.symm)
  have hbits := binNum_inj_on hlin n Posn hn s' s heq
  exact ⟨fun p hp => (hbits p hp).symm, hsucc, hmin, fun p hp => hiff.symm.trans (hmax' p hp)⟩

end Ripple

/-! ### Partial sums along an order -/

section PSum

variable {A : Type} [Finite A] {Le : A → A → Prop} {Ent : A → Prop}

theorem psum_min {S : A → Prop} {w : A → ℕ} (hlin : IsLinOrd Le)
    (hS : ∀ i, S i → Ent i) {i : A} (hi : MinPos Le Ent i) :
    (∑ᶠ j ∈ {j : A | S j ∧ Le j i}, w j) = if S i then w i else 0 := by
  have hset : {j : A | S j ∧ Le j i} = {j : A | j = i ∧ S j} := by
    ext j
    constructor
    · rintro ⟨hj, hji⟩
      exact ⟨hlin.2.2.1 j i hji (hi.2 j (hS j hj)), hj⟩
    · rintro ⟨rfl, hj⟩
      exact ⟨hj, hlin.1 j⟩
  by_cases hSi : S i
  · have hsingle : {j : A | j = i ∧ S j} = {i} := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hSi⟩⟩
    rw [hset, hsingle, finsum_mem_singleton, if_pos hSi]
  · have hempty : {j : A | j = i ∧ S j} = (∅ : Set A) := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hj⟩
      exact hSi hj
    rw [hset, hempty, finsum_mem_empty, if_neg hSi]

theorem psum_succ {S : A → Prop} {w : A → ℕ} (hlin : IsLinOrd Le)
    (hS : ∀ i, S i → Ent i) {h i : A} (hsucc : SuccPos Le Ent h i) :
    (∑ᶠ j ∈ {j : A | S j ∧ Le j i}, w j) =
      (∑ᶠ j ∈ {j : A | S j ∧ Le j h}, w j) + if S i then w i else 0 := by
  have hset : {j : A | S j ∧ Le j i} =
      {j : A | S j ∧ Le j h} ∪ {j : A | j = i ∧ S j} := by
    ext j
    constructor
    · rintro ⟨hj, hji⟩
      rcases eq_or_ne j i with rfl | hjne
      · exact Or.inr ⟨rfl, hj⟩
      · exact Or.inl ⟨hj, (succPos_lt_iff hlin hsucc (hS j hj)).mp ⟨hji, hjne⟩⟩
    · rintro (⟨hj, hjh⟩ | ⟨rfl, hj⟩)
      · exact ⟨hj, hlin.2.1 j h i hjh hsucc.2.2.1⟩
      · exact ⟨hj, hlin.1 j⟩
  have hdisj : Disjoint {j : A | S j ∧ Le j h} {j : A | j = i ∧ S j} := by
    rw [Set.disjoint_left]
    rintro j ⟨hj, hjh⟩ ⟨rfl, -⟩
    exact hsucc.2.2.2.1 (hlin.2.2.1 h j hsucc.2.2.1 hjh)
  rw [hset, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)]
  by_cases hSi : S i
  · have hsingle : {j : A | j = i ∧ S j} = {i} := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hSi⟩⟩
    rw [hsingle, finsum_mem_singleton, if_pos hSi]
  · have hempty : {j : A | j = i ∧ S j} = (∅ : Set A) := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hj⟩
      exact hSi hj
    rw [hempty, finsum_mem_empty, if_neg hSi]

theorem psum_max {S : A → Prop} {w : A → ℕ} (hS : ∀ i, S i → Ent i) {i : A}
    (hi : MaxPos Le Ent i) :
    (∑ᶠ j ∈ {j : A | S j ∧ Le j i}, w j) = ∑ᶠ j ∈ {j : A | S j}, w j := by
  have hset : {j : A | S j ∧ Le j i} = {j : A | S j} := by
    ext j
    exact ⟨fun h => h.1, fun h => ⟨h, hi.2 j (hS j h)⟩⟩
  rw [hset]

theorem psum_le {S : A → Prop} {w : A → ℕ} (i : A) :
    (∑ᶠ j ∈ {j : A | S j ∧ Le j i}, w j) ≤ ∑ᶠ j ∈ {j : A | S j}, w j := by
  have hset : {j : A | S j} = {j : A | S j ∧ Le j i} ∪ {j : A | S j ∧ ¬ Le j i} := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  have hdisj : Disjoint {j : A | S j ∧ Le j i} {j : A | S j ∧ ¬ Le j i} := by
    rw [Set.disjoint_left]
    rintro j ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1
  rw [hset, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)]
  exact Nat.le_add_right _ _

end PSum

/-! ### Long division along the steps -/

section LongDiv

variable {A St : Type} [Finite A] [Finite St] {Le : A → A → Prop} {Posn : A → Prop}
  {SLe : St → St → Prop}

/-- The remainder entering a step: the numerator at the first step, the remainder of
the step before otherwise. -/
def prevRem (SLe : St → St → Prop) (nb : A → Prop) (R : St → A → Prop) (s : St) (p : A) :
    Prop :=
  (MinPos SLe (fun _ => True) s ∧ nb p) ∨ (∃ s', SuccPos SLe (fun _ => True) s' s ∧ R s' p)

theorem prevRem_of_min (hslin : IsLinOrd SLe) {nb : A → Prop} {R : St → A → Prop} {s : St}
    (hs : MinPos SLe (fun _ => True) s) (p : A) : prevRem SLe nb R s p ↔ nb p := by
  unfold prevRem
  constructor
  · rintro (⟨-, h⟩ | ⟨s', hs', -⟩)
    · exact h
    · exact (not_succPos_of_minPos hslin hs hs').elim
  · intro h
    exact Or.inl ⟨hs, h⟩

theorem prevRem_of_succ (hslin : IsLinOrd SLe) {nb : A → Prop} {R : St → A → Prop}
    {s' s : St} (h : SuccPos SLe (fun _ => True) s' s) (p : A) :
    prevRem SLe nb R s p ↔ R s' p := by
  unfold prevRem
  constructor
  · rintro (⟨hs, -⟩ | ⟨s'', hs'', hr⟩)
    · exact (not_succPos_of_minPos hslin hs h).elim
    · rwa [succPos_left_unique' hslin hs'' h] at hr
  · intro hr
    exact Or.inr ⟨s', h, hr⟩

/-- One step of the long division, arithmetically: twice the incoming remainder is the
new remainder plus the digit times the denominator, and the new remainder is below the
denominator. -/
def StepOK (Le : A → A → Prop) (Posn : A → Prop) (SLe : St → St → Prop) (nb db : A → Prop)
    (R : St → A → Prop) (Q : St → Prop) (s : St) : Prop :=
  2 * binNum Le Posn (prevRem SLe nb R s) =
      binNum Le Posn (R s) + (if Q s then binNum Le Posn db else 0) ∧
    binNum Le Posn (R s) < binNum Le Posn db

/-- The number of steps up to `s`. -/
noncomputable def stepCount (SLe : St → St → Prop) (s : St) : ℕ :=
  ({t | SLe t s} : Set St).ncard

theorem stepCount_min (hslin : IsLinOrd SLe) {s : St} (hs : MinPos SLe (fun _ => True) s) :
    stepCount SLe s = 1 := by
  have : ({t | SLe t s} : Set St) = {s} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun h => hslin.2.2.1 _ _ h (hs.2 t trivial), fun h => h ▸ hslin.1 s⟩
  rw [stepCount, this, Set.ncard_singleton]

theorem stepCount_succ (hslin : IsLinOrd SLe) {s s' : St}
    (h : SuccPos SLe (fun _ => True) s s') : stepCount SLe s' = stepCount SLe s + 1 := by
  have : ({t | SLe t s'} : Set St) = insert s' {t | SLe t s} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
    constructor
    · intro ht
      by_cases hts : t = s'
      · exact Or.inl hts
      · exact Or.inr ((succPos_lt_iff hslin h trivial).mp ⟨ht, hts⟩)
    · rintro (rfl | ht)
      · exact hslin.1 _
      · exact ((succPos_lt_iff hslin h trivial).mpr ht).1
  have hnot : s' ∉ ({t | SLe t s} : Set St) :=
    fun hs' => ((succPos_lt_iff hslin h trivial).mpr hs').2 rfl
  rw [stepCount, stepCount, this, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]

/-- The digits up to `s`, read as a number, the last one the least significant. -/
noncomputable def digitsUpTo (SLe : St → St → Prop) (Q : St → Prop) (s : St) : ℕ :=
  binNum (fun t u => SLe u t) (fun t => SLe t s) Q

theorem binNum_empty {B : Type} {Le' : B → B → Prop} {P b : B → Prop} (h : ∀ q, ¬ P q) :
    binNum Le' P b = 0 := by
  have hset : {p | P p ∧ b p} = (∅ : Set B) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hp => h p hp.1
  rw [binNum, hset, finsum_mem_empty]

theorem binNum_posn_congr {B : Type} {Le' : B → B → Prop} {P P' b : B → Prop}
    (h : ∀ q, P q ↔ P' q) : binNum Le' P b = binNum Le' P' b := by
  have : P = P' := funext fun q => propext (h q)
  rw [this]

theorem digitsUpTo_min (hslin : IsLinOrd SLe) {Q : St → Prop} {s : St}
    (hs : MinPos SLe (fun _ => True) s) : digitsUpTo SLe Q s = if Q s then 1 else 0 := by
  unfold digitsUpTo
  rw [binNum_peel_min (Le := fun t u => SLe u t) (Posn := fun t => SLe t s) hslin.reverse
    (p₀ := s) (hslin.1 s) (fun q hq => hq)]
  rw [binNum_empty (fun q hq => hq.2 (hslin.2.2.1 _ _ hq.1 (hs.2 q trivial)))]
  simp

theorem digitsUpTo_succ (hslin : IsLinOrd SLe) {Q : St → Prop} {s s' : St}
    (h : SuccPos SLe (fun _ => True) s s') :
    digitsUpTo SLe Q s' = (if Q s' then 1 else 0) + 2 * digitsUpTo SLe Q s := by
  unfold digitsUpTo
  rw [binNum_peel_min (Le := fun t u => SLe u t) (Posn := fun t => SLe t s') hslin.reverse
    (p₀ := s') (hslin.1 s') (fun q hq => hq)]
  rw [binNum_posn_congr (P' := fun t => SLe t s) (fun q => succPos_lt_iff hslin h trivial)]

theorem longDiv_inv (hslin : IsLinOrd SLe) {nb db : A → Prop} {R : St → A → Prop}
    {Q : St → Prop} (hok : ∀ s, StepOK Le Posn SLe nb db R Q s) :
    ∀ s, binNum Le Posn nb * 2 ^ stepCount SLe s =
      binNum Le Posn db * digitsUpTo SLe Q s + binNum Le Posn (R s) := by
  intro s
  refine posn_induction (Posn := fun _ => True) hslin (P := fun s =>
    binNum Le Posn nb * 2 ^ stepCount SLe s =
      binNum Le Posn db * digitsUpTo SLe Q s + binNum Le Posn (R s)) ?_ ?_ s trivial
  · intro s hs
    obtain ⟨h1, -⟩ := hok s
    rw [stepCount_min hslin hs, digitsUpTo_min hslin hs]
    rw [binNum_congr (prevRem_of_min hslin hs)] at h1
    split_ifs at h1 ⊢ <;> linarith
  · intro s s' hss' ih
    obtain ⟨h1, -⟩ := hok s'
    rw [stepCount_succ hslin hss', digitsUpTo_succ hslin hss', pow_succ]
    rw [binNum_congr (prevRem_of_succ hslin hss')] at h1
    split_ifs at h1 ⊢ <;> nlinarith

theorem longDiv_final (hslin : IsLinOrd SLe) [Nonempty St] {nb db : A → Prop}
    {R : St → A → Prop} {Q : St → Prop} (hok : ∀ s, StepOK Le Posn SLe nb db R Q s) :
    ∃ r, binNum Le Posn nb * 2 ^ Nat.card St =
      binNum Le Posn db * binNum (fun t u => SLe u t) (fun _ => True) Q + r ∧
      r < binNum Le Posn db := by
  obtain ⟨smax, hsmax⟩ := exists_maxPos' (Posn := fun _ : St => True) hslin
    ⟨Classical.arbitrary St, trivial⟩
  have hall : ∀ t, SLe t smax := fun t => hsmax.2 t trivial
  have hcount : stepCount SLe smax = Nat.card St := by
    rw [stepCount, show ({t | SLe t smax} : Set St) = Set.univ from
      Set.eq_univ_of_forall hall, Set.ncard_univ]
  have hdig : digitsUpTo SLe Q smax = binNum (fun t u => SLe u t) (fun _ => True) Q :=
    binNum_posn_congr fun t => iff_of_true (hall t) trivial
  refine ⟨binNum Le Posn (R smax), ?_, (hok smax).2⟩
  rw [← hcount, ← hdig]
  exact longDiv_inv hslin hok smax

theorem stepCount_pos (hslin : IsLinOrd SLe) (s : St) : 1 ≤ stepCount SLe s := by
  rw [stepCount, Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero (Set.toFinite _)]
  exact Set.nonempty_iff_ne_empty.mp ⟨s, hslin.1 s⟩

theorem two_mul_mod (X d : ℕ) :
    2 * (X % d) = (2 * X) % d + (if (2 * X / d) % 2 = 1 then d else 0) := by
  rw [← Nat.mul_mod_mul_left 2 X d, show 2 * d = d * 2 by ring, Nat.mod_mul]
  have := Nat.mod_two_eq_zero_or_one (2 * X / d)
  split_ifs with h
  · rw [h]; ring
  · have h0 : (2 * X / d) % 2 = 0 := by omega
    rw [h0]; ring

theorem longDiv_exists (hlin : IsLinOrd Le) (hslin : IsLinOrd SLe) {np : ℕ}
    (hnp : ({p : A | Posn p} : Set A).ncard = np) {nb db : A → Prop}
    (hnd : binNum Le Posn nb < binNum Le Posn db) :
    ∃ (R : St → A → Prop) (Q : St → Prop), ∀ s, StepOK Le Posn SLe nb db R Q s := by
  set n := binNum Le Posn nb
  set d := binNum Le Posn db
  have hd : d < 2 ^ np := binNum_lt_two_pow hlin np Posn hnp db
  have hdpos : 0 < d := by omega
  have hR : ∀ s : St, ∃ b : A → Prop,
      binNum Le Posn b = (n * 2 ^ stepCount SLe s) % d := fun s =>
    exists_bits hlin np Posn hnp _ (lt_trans (Nat.mod_lt _ hdpos) hd)
  choose R hRv using hR
  refine ⟨R, fun s => (n * 2 ^ stepCount SLe s / d) % 2 = 1, fun s => ⟨?_, ?_⟩⟩
  · -- the incoming remainder
    obtain ⟨k, hk⟩ : ∃ k, stepCount SLe s = k + 1 :=
      ⟨stepCount SLe s - 1, by have := stepCount_pos hslin s; omega⟩
    have hprev : binNum Le Posn (prevRem SLe nb R s) = (n * 2 ^ k) % d := by
      by_cases hmin : MinPos SLe (fun _ => True) s
      · rw [binNum_congr (prevRem_of_min hslin hmin)]
        rw [stepCount_min hslin hmin] at hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, mul_one, Nat.mod_eq_of_lt hnd]
      · obtain ⟨s', hs'⟩ := exists_predPos (Posn := fun _ => True) hslin trivial hmin
        rw [binNum_congr (prevRem_of_succ hslin hs'), hRv s']
        rw [stepCount_succ hslin hs'] at hk
        have : stepCount SLe s' = k := by omega
        rw [this]
    rw [hprev, hRv s, hk, two_mul_mod, pow_succ]
    have e : 2 * (n * 2 ^ k) = n * (2 ^ k * 2) := by ring
    rw [e]
    simp only [hk, pow_succ]
    rfl
  · rw [hRv s]
    exact Nat.mod_lt _ hdpos

end LongDiv

/-! ### Running totals along the entries -/

section Chain

variable {A St : Type} [Finite A] [Finite St] {Le : A → A → Prop} {Ent : A → Prop}
  {rLe : St → St → Prop}

/-- The running total before the entry `a`: the total at the entry right before it. -/
def prevTot (Le : A → A → Prop) (Ent : A → Prop) (T : A → St → Prop) (a : A) (s : St) :
    Prop :=
  ∃ a', SuccPos Le Ent a' a ∧ T a' s

theorem prevTot_of_min (hlin : IsLinOrd Le) {T : A → St → Prop} {a : A}
    (ha : MinPos Le Ent a) (s : St) : ¬ prevTot Le Ent T a s := by
  rintro ⟨a', ha', -⟩
  exact not_succPos_of_minPos hlin ha ha'

theorem prevTot_of_succ (hlin : IsLinOrd Le) {T : A → St → Prop} {a' a : A}
    (h : SuccPos Le Ent a' a) (s : St) : prevTot Le Ent T a s ↔ T a' s := by
  constructor
  · rintro ⟨a'', ha'', hT⟩
    rwa [succPos_left_unique' hlin ha'' h] at hT
  · intro hT
    exact ⟨a', h, hT⟩

/-- One step of the running totals, arithmetically. -/
def ChainOK (rLe : St → St → Prop) (Le : A → A → Prop) (Ent : A → Prop) (Cut : A → Prop)
    (W : A → ℕ) (T : A → St → Prop) (a : A) : Prop :=
  binNum rLe (fun _ => True) (T a) =
    binNum rLe (fun _ => True) (prevTot Le Ent T a) + if Cut a then W a else 0

theorem chain_inv (hlin : IsLinOrd Le) {Cut : A → Prop} {W : A → ℕ} {T : A → St → Prop}
    (hcut : ∀ a, Cut a → Ent a) (hok : ∀ a, Ent a → ChainOK rLe Le Ent Cut W T a) :
    ∀ a, Ent a → binNum rLe (fun _ => True) (T a) = ∑ᶠ j ∈ {j | Cut j ∧ Le j a}, W j := by
  refine posn_induction hlin ?_ ?_
  · intro a ha
    rw [hok a ha.1, psum_min hlin hcut ha,
      binNum_congr (b' := fun _ => False) (fun s => iff_false_intro (prevTot_of_min hlin ha s)),
      binNum_bot, zero_add]
  · intro a' a ha'a ih
    rw [hok a ha'a.2.1, psum_succ hlin hcut ha'a, binNum_congr (prevTot_of_succ hlin ha'a), ih]

theorem card_setOf_true {B : Type} : ({p : B | True} : Set B).ncard = Nat.card B := by
  rw [Set.setOf_true, Set.ncard_univ]

theorem chain_total (hlin : IsLinOrd Le) (hrlin : IsLinOrd rLe) {Cut : A → Prop}
    {W : A → ℕ} {T : A → St → Prop}
    (hcut : ∀ a, Cut a → Ent a) (hok : ∀ a, Ent a → ChainOK rLe Le Ent Cut W T a) :
    (∑ᶠ j ∈ {j | Cut j}, W j) < 2 ^ Nat.card St := by
  by_cases hne : ∃ a, Ent a
  · obtain ⟨amax, hmax⟩ := exists_maxPos' hlin hne
    rw [← psum_max hcut hmax, ← chain_inv hlin hcut hok amax hmax.1]
    exact binNum_lt_two_pow hrlin _ _ card_setOf_true _
  · have : {j | Cut j} = (∅ : Set A) := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => hne ⟨j, hcut j hj⟩
    rw [this, finsum_mem_empty]
    exact Nat.two_pow_pos _

theorem chain_exists (hlin : IsLinOrd Le) (hrlin : IsLinOrd rLe) {Cut : A → Prop}
    {W : A → ℕ} (hcut : ∀ a, Cut a → Ent a)
    (htot : (∑ᶠ j ∈ {j | Cut j}, W j) < 2 ^ Nat.card St) :
    ∃ T : A → St → Prop, ∀ a, Ent a → ChainOK rLe Le Ent Cut W T a := by
  have hT : ∀ a : A, ∃ b : St → Prop,
      binNum rLe (fun _ => True) b = ∑ᶠ j ∈ {j | Cut j ∧ Le j a}, W j := fun a =>
    exists_bits hrlin _ (fun _ => True) card_setOf_true _ (lt_of_le_of_lt (psum_le a) htot)
  choose T hTv using hT
  refine ⟨T, fun a ha => ?_⟩
  unfold ChainOK
  by_cases hmin : MinPos Le Ent a
  · rw [hTv a, psum_min hlin hcut hmin,
      binNum_congr (b' := fun _ => False) (fun s => iff_false_intro (prevTot_of_min hlin hmin s)),
      binNum_bot, zero_add]
  · obtain ⟨a', ha'⟩ := exists_predPos hlin ha hmin
    rw [hTv a, psum_succ hlin hcut ha', binNum_congr (prevTot_of_succ hlin ha'), hTv a']

end Chain

/-! ### The analytic bounds -/

section Analytic

theorem sum_lt_one_of_digits {ι : Type} (S : Finset ι) (n d F : ι → ℕ) (M : ℕ)
    (hd : ∀ i ∈ S, 1 ≤ d i) (hF : ∀ i ∈ S, n i * 2 ^ M < (F i + 1) * d i)
    (htot : ∑ i ∈ S, (F i + 1) < 2 ^ M) : ∑ i ∈ S, (n i : ℝ) / d i < 1 := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  calc ∑ i ∈ S, (n i : ℝ) / d i ≤ ∑ i ∈ S, ((F i + 1 : ℕ) : ℝ) / 2 ^ M := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hdi : (0 : ℝ) < d i := by exact_mod_cast hd i hi
        rw [div_le_div_iff₀ hdi hM]
        exact_mod_cast (hF i hi).le
    _ = ((∑ i ∈ S, (F i + 1) : ℕ) : ℝ) / 2 ^ M := by
        rw [← Finset.sum_div]; push_cast; rfl
    _ < 1 := by
        rw [div_lt_one hM]
        exact_mod_cast htot

theorem digits_lt_of_sum_lt_one {ι : Type} (S : Finset ι) (n d F : ι → ℕ) (M : ℕ)
    (hd : ∀ i ∈ S, 1 ≤ d i) (hF : ∀ i ∈ S, F i * d i ≤ n i * 2 ^ M)
    (hsum : ∑ i ∈ S, (n i : ℝ) / d i < 1)
    (hbound : S.card * ∏ i ∈ S, d i < 2 ^ M) : ∑ i ∈ S, (F i + 1) < 2 ^ M := by
  classical
  set D := ∏ i ∈ S, d i with hDdef
  set N := ∑ i ∈ S, n i * ∏ j ∈ S.erase i, d j with hNdef
  have hDpos : 0 < D := Finset.prod_pos fun i hi => hd i hi
  have hDN : (D : ℝ) * ∑ i ∈ S, (n i : ℝ) / d i = N := by
    rw [Finset.mul_sum, hNdef]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hdi : (d i : ℝ) ≠ 0 := by have := hd i hi; positivity
    rw [hDdef, ← Finset.mul_prod_erase S d hi]
    push_cast
    field_simp
  have hN : N < D := by
    have : (N : ℝ) < D := by
      rw [← hDN]
      have hD' : (0 : ℝ) < D := by exact_mod_cast hDpos
      nlinarith
    exact_mod_cast this
  have hFD : (∑ i ∈ S, F i) * D ≤ 2 ^ M * N := by
    rw [Finset.sum_mul, hNdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hDdef, ← Finset.mul_prod_erase S d hi, ← mul_assoc]
    calc F i * d i * ∏ j ∈ S.erase i, d j ≤ n i * 2 ^ M * ∏ j ∈ S.erase i, d j :=
          Nat.mul_le_mul_right _ (hF i hi)
      _ = 2 ^ M * (n i * ∏ j ∈ S.erase i, d j) := by ring
  have hsplit : ∑ i ∈ S, (F i + 1) = (∑ i ∈ S, F i) + S.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsplit]
  have h1 : 2 ^ M * (N + 1) ≤ 2 ^ M * D := Nat.mul_le_mul_left _ hN
  have h2 : ((∑ i ∈ S, F i) + S.card) * D < 2 ^ M * D := by
    rw [add_mul]
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right h2

theorem pair_bound {k p N : ℕ} (hkp : k + p ≤ N) : k * 2 ^ (p * k) < 2 ^ (N * N) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · calc k * 2 ^ (p * k) < 2 ^ k * 2 ^ (p * k) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity)
      _ = 2 ^ (k * (p + 1)) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (N * N) := by
          apply Nat.pow_le_pow_right (by norm_num)
          exact Nat.mul_le_mul (by omega) (by omega)

end Analytic

/-! ### The arithmetic of the certificate, assembled -/

section Main

variable {A : Type} [Finite A] {Le : A → A → Prop} {Posn Ent Cut : A → Prop}

theorem cut_sum_lt_one_iff (hlin : IsLinOrd Le) (hdisj : ∀ a, Posn a → ¬ Ent a)
    (hcut : ∀ a, Cut a → Ent a) {nb db : A → A → Prop}
    (hd : ∀ a, Cut a → 1 ≤ binNum Le Posn (db a)) :
    (∑ᶠ a ∈ {a | Cut a}, (binNum Le Posn (nb a) : ℝ) / binNum Le Posn (db a) < 1) ↔
    ∃ (R : A → A × A → A → Prop) (Q : A → A × A → Prop) (T : A → A × A → Prop),
      (∀ a, Cut a → ∀ s, StepOK Le Posn (lexRel Le Le) (nb a) (db a) (R a) (Q a) s) ∧
      (∀ a, Ent a → ChainOK (fun t u => lexRel Le Le u t) Le Ent Cut
        (fun a => binNum (fun t u => lexRel Le Le u t) (fun _ => True) (Q a) + 1) T a) := by
  have hslin : IsLinOrd (lexRel Le Le) := isLinOrd_lexRel hlin hlin
  have hrlin : IsLinOrd (fun t u => lexRel Le Le u t) := hslin.reverse
  set S := (Set.toFinite {a | Cut a}).toFinset with hS
  have hmemS : ∀ a, a ∈ S ↔ Cut a := fun a => by simp [hS]
  have hfsR : ∀ f : A → ℝ, ∑ᶠ a ∈ {a | Cut a}, f a = ∑ a ∈ S, f a := fun f =>
    finsum_mem_eq_finite_toFinset_sum f _
  have hfsN : ∀ f : A → ℕ, ∑ᶠ a ∈ {a | Cut a}, f a = ∑ a ∈ S, f a := fun f =>
    finsum_mem_eq_finite_toFinset_sum f _
  set n : A → ℕ := fun a => binNum Le Posn (nb a)
  set d : A → ℕ := fun a => binNum Le Posn (db a)
  set M := Nat.card (A × A)
  constructor
  · intro hsum
    rw [hfsR] at hsum
    have hlt : ∀ a, Cut a → n a < d a := by
      intro a ha
      have hle := Finset.single_le_sum (f := fun a => (n a : ℝ) / d a)
        (fun i _ => by positivity) ((hmemS a).mpr ha)
      have hdpos : (0 : ℝ) < d a := by exact_mod_cast hd a ha
      have : (n a : ℝ) / d a < 1 := lt_of_le_of_lt hle hsum
      rw [div_lt_one hdpos] at this
      exact_mod_cast this
    have hRQ : ∀ a, ∃ (R : A × A → A → Prop) (Q : A × A → Prop),
        Cut a → ∀ s, StepOK Le Posn (lexRel Le Le) (nb a) (db a) R Q s := by
      intro a
      by_cases ha : Cut a
      · obtain ⟨R, Q, h⟩ := longDiv_exists (St := A × A) hlin hslin rfl (hlt a ha)
        exact ⟨R, Q, fun _ => h⟩
      · exact ⟨fun _ _ => False, fun _ => False, fun h => absurd h ha⟩
    choose R Q hRQ using hRQ
    have hF : ∀ a ∈ S, binNum (fun t u => lexRel Le Le u t) (fun _ => True) (Q a) * d a ≤
        n a * 2 ^ M := by
      intro a ha
      haveI : Nonempty (A × A) := ⟨(a, a)⟩
      obtain ⟨r, hr, -⟩ := longDiv_final hslin (hRQ a ((hmemS a).mp ha))
      rw [hr]
      nlinarith
    have hbound : S.card * ∏ a ∈ S, d a < 2 ^ M := by
      have hk : S.card = ({a | Cut a} : Set A).ncard :=
        (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
      have hkp : S.card + ({a | Posn a} : Set A).ncard ≤ Nat.card A := by
        rw [hk, ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
        · calc _ ≤ (Set.univ : Set A).ncard := Set.ncard_le_ncard (Set.subset_univ _)
            _ = Nat.card A := Set.ncard_univ A
        · rw [Set.disjoint_left]
          intro a ha hp
          exact hdisj a hp (hcut a ha)
      have hprod : ∏ a ∈ S, d a ≤ (2 ^ ({a | Posn a} : Set A).ncard) ^ S.card :=
        Finset.prod_le_pow_card _ _ _ fun a _ =>
          (binNum_lt_two_pow hlin _ Posn rfl (db a)).le
      rw [← pow_mul] at hprod
      calc S.card * ∏ a ∈ S, d a ≤ S.card * 2 ^ (({a | Posn a} : Set A).ncard * S.card) :=
            Nat.mul_le_mul_left _ hprod
        _ < 2 ^ (Nat.card A * Nat.card A) := pair_bound hkp
        _ = 2 ^ M := by simp only [M, Nat.card_prod]
    have htot := digits_lt_of_sum_lt_one S n d
      (fun a => binNum (fun t u => lexRel Le Le u t) (fun _ => True) (Q a)) M
      (fun a ha => hd a ((hmemS a).mp ha)) hF hsum hbound
    rw [← hfsN] at htot
    obtain ⟨T, hT⟩ := chain_exists (St := A × A) hlin hrlin hcut htot
    exact ⟨R, Q, T, hRQ, hT⟩
  · rintro ⟨R, Q, T, hR, hT⟩
    have htot := chain_total hlin hrlin hcut hT
    rw [hfsN] at htot
    rw [hfsR]
    refine sum_lt_one_of_digits S n d
      (fun a => binNum (fun t u => lexRel Le Le u t) (fun _ => True) (Q a)) M
      (fun a ha => hd a ((hmemS a).mp ha)) (fun a ha => ?_) htot
    haveI : Nonempty (A × A) := ⟨(a, a)⟩
    obtain ⟨r, hr, hrd⟩ := longDiv_final hslin (hR a ((hmemS a).mp ha))
    show n a * 2 ^ M < _
    rw [hr]
    nlinarith

end Main

end DCProof
