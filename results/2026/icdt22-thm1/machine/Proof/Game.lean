import Mathlib

/-!
# Alternating games on bit strings, strategies and binary counters

`Tr n P` is the truth of `∃ x₁ ∀ y₁ ⋯ ∃ xₙ ∀ yₙ, P [x₁, y₁, …, xₙ, yₙ]`. We characterize it by
lists of *blocks* (assignments `[x₁, y₁, …, xₙ, yₙ]`): the game is won exactly when there is a list
of blocks whose universal parts `[y₁, …, yₙ]` count in binary from `0` to `2ⁿ - 1`, in which the
existential bit of round `i` changes between consecutive blocks only when the universal bit of
round `i - 1` changes, and every block satisfies `P`. These are the conditions that the automata of
the reduction check.
-/

namespace Proof

/-- `∃ x₁ ∀ y₁ ⋯ ∃ xₙ ∀ yₙ, P [x₁, y₁, …, xₙ, yₙ]`. -/
def Tr : ℕ → (List Bool → Prop) → Prop
  | 0, P => P []
  | n + 1, P => ∃ x : Bool, ∀ y : Bool, Tr n (fun r => P (x :: y :: r))

/-- The universal bits (odd positions) of a block. -/
def univ : List Bool → List Bool
  | _ :: y :: r => y :: univ r
  | _ => []

/-- The universal bit of round `i`. -/
def bitU (b : List Bool) (i : ℕ) : Bool := b.getD (2 * i + 1) false

/-- The existential bit of round `i`. -/
def bitE (b : List Bool) (i : ℕ) : Bool := b.getD (2 * i) false

theorem length_univ : ∀ (n : ℕ) (b : List Bool), b.length = 2 * n → (univ b).length = n := by
  intro n
  induction n with
  | zero => intro b hb; cases b with
    | nil => rfl
    | cons _ _ => simp at hb
  | succ n ih =>
    intro b hb
    match b, hb with
    | x :: y :: r, hb =>
      simp only [univ, List.length_cons]
      rw [ih r (by simp at hb; omega)]

theorem getD_univ : ∀ (b : List Bool) (i : ℕ), (univ b).getD i false = bitU b i := by
  intro b
  induction b using List.twoStepInduction with
  | nil => intro i; simp [univ, bitU]
  | singleton x => intro i; simp [univ, bitU]
  | cons_cons x y r ih _ =>
    intro i
    cases i with
    | zero => simp [univ, bitU]
    | succ i =>
      have : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by ring
      simp only [univ, List.getD_cons_succ, ih, bitU, this]

/-! ## Covering families -/

theorem tr_of_cover : ∀ (n : ℕ) (P : List Bool → Prop) (L : List (List Bool)),
    (∀ b ∈ L, b.length = 2 * n) →
    (∀ u : List Bool, u.length = n → ∃ b ∈ L, univ b = u) →
    (∀ a ∈ L, ∀ b ∈ L, ∀ i < n, (univ a).take i = (univ b).take i → bitE a i = bitE b i) →
    (∀ b ∈ L, P b) → Tr n P := by
  intro n
  induction n with
  | zero =>
    intro P L hlen hcov _ hP
    obtain ⟨b, hb, -⟩ := hcov [] rfl
    have : b = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen b hb)
    subst this
    exact hP _ hb
  | succ n ih =>
    intro P L hlen hcov hcons hP
    obtain ⟨b₀, hb₀, -⟩ := hcov (List.replicate (n + 1) false) (by simp)
    have hshape : ∀ b ∈ L, ∃ x y r, b = x :: y :: r ∧ r.length = 2 * n := by
      intro b hb
      match b, hlen b hb with
      | x :: y :: r, h => exact ⟨x, y, r, rfl, by simp at h; omega⟩
    obtain ⟨x₀, y₀, r₀, rfl, -⟩ := hshape _ hb₀
    have hx : ∀ x y r, x :: y :: r ∈ L → x = x₀ := by
      intro x y r h
      have := hcons _ h _ hb₀ 0 (by omega) (by simp)
      simpa [bitE] using this
    refine ⟨x₀, fun y => ?_⟩
    let L' : List (List Bool) := L.filterMap fun b =>
      match b with
      | _ :: y' :: r => if y' = y then some r else none
      | _ => none
    have hmem : ∀ r, r ∈ L' ↔ ∃ x, x :: y :: r ∈ L := by
      intro r
      simp only [L', List.mem_filterMap]
      constructor
      · rintro ⟨b, hb, h⟩
        obtain ⟨x, y', r', rfl, -⟩ := hshape b hb
        simp only at h
        split_ifs at h with hy
        cases h
        subst hy
        exact ⟨x, hb⟩
      · rintro ⟨x, h⟩
        exact ⟨_, h, by simp⟩
    refine ih (fun r => P (x₀ :: y :: r)) L' ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨x, h⟩ := (hmem r).1 hr
      have := hlen _ h
      simp at this
      omega
    · intro u hu
      obtain ⟨b, hb, hbu⟩ := hcov (y :: u) (by simp [hu])
      obtain ⟨x, y', r, rfl, -⟩ := hshape b hb
      simp only [univ, List.cons.injEq] at hbu
      obtain ⟨rfl, rfl⟩ := hbu
      exact ⟨r, (hmem r).2 ⟨x, hb⟩, rfl⟩
    · intro a ha b hb i hi htake
      obtain ⟨xa, ha'⟩ := (hmem a).1 ha
      obtain ⟨xb, hb'⟩ := (hmem b).1 hb
      have := hcons _ ha' _ hb' (i + 1) (by omega) (by simp [univ, htake])
      simpa [bitE, Nat.mul_succ] using this
    · intro r hr
      obtain ⟨x, h⟩ := (hmem r).1 hr
      have := hx _ _ _ h
      subst this
      exact hP _ h

/-! ## Strategies -/

/-- The block played when the universal player plays `u` and the existential player follows the
strategy `s`, which maps the universal bits played so far to the next existential bit. -/
def inter (s : List Bool → Bool) : List Bool → List Bool
  | [] => []
  | y :: u => s [] :: y :: inter (fun p => s (y :: p)) u

theorem exists_strategy : ∀ (n : ℕ) (P : List Bool → Prop), Tr n P →
    ∃ s : List Bool → Bool, ∀ u : List Bool, u.length = n → P (inter s u) := by
  intro n
  induction n with
  | zero =>
    intro P h
    refine ⟨fun _ => false, fun u hu => ?_⟩
    rw [List.eq_nil_of_length_eq_zero hu]
    exact h
  | succ n ih =>
    intro P h
    obtain ⟨x, hx⟩ := h
    choose s hs using fun y => ih _ (hx y)
    refine ⟨fun p => match p with | [] => x | y :: p => s y p, fun u hu => ?_⟩
    match u, hu with
    | y :: u, hu =>
      exact hs y u (by simpa using hu)

theorem length_inter : ∀ (u : List Bool) (s : List Bool → Bool), (inter s u).length = 2 * u.length := by
  intro u
  induction u with
  | nil => intro s; rfl
  | cons y u ih => intro s; simp [inter, ih]; ring

theorem univ_inter : ∀ (u : List Bool) (s : List Bool → Bool), univ (inter s u) = u := by
  intro u
  induction u with
  | nil => intro s; rfl
  | cons y u ih => intro s; simp [inter, univ, ih]

theorem bitE_inter : ∀ (u : List Bool) (s : List Bool → Bool) (i : ℕ), i < u.length →
    bitE (inter s u) i = s (u.take i) := by
  intro u
  induction u with
  | nil => intro s i h; simp at h
  | cons y u ih =>
    intro s i h
    cases i with
    | zero => simp [inter, bitE]
    | succ i =>
      have := ih (fun p => s (y :: p)) i (by simpa using h)
      simp only [bitE, inter, Nat.mul_succ, List.getD_cons_succ, List.take_succ_cons] at this ⊢
      exact this

/-! ## Binary counters, most significant bit first -/

/-- The value of a bit string, most significant bit first. -/
def val : List Bool → ℕ
  | [] => 0
  | c :: r => c.toNat * 2 ^ r.length + val r

/-- The successor of a bit string: bit `i` flips when all later bits are `true`. -/
def succ : List Bool → List Bool
  | [] => []
  | c :: r => (c ^^ r.all id) :: succ r

theorem length_succ : ∀ a : List Bool, (succ a).length = a.length := by
  intro a
  induction a with
  | nil => rfl
  | cons c r ih => simp [succ, ih]

theorem val_lt : ∀ a : List Bool, val a < 2 ^ a.length := by
  intro a
  induction a with
  | nil => simp [val]
  | cons c r ih =>
    simp only [val, List.length_cons, pow_succ]
    cases c <;> simp <;> omega

theorem val_all : ∀ a : List Bool, a.all id = true → val a = 2 ^ a.length - 1 := by
  intro a
  induction a with
  | nil => simp [val]
  | cons c r ih =>
    intro h
    simp only [List.all_cons, id, Bool.and_eq_true] at h
    simp only [val, h.1, ih h.2, List.length_cons, pow_succ, Bool.toNat_true]
    have := Nat.one_le_two_pow (n := r.length)
    omega

theorem all_of_val : ∀ a : List Bool, val a = 2 ^ a.length - 1 → a.all id = true := by
  intro a
  induction a with
  | nil => simp
  | cons c r ih =>
    intro h
    have hr := val_lt r
    simp only [val, List.length_cons, pow_succ] at h
    cases c with
    | false => simp at h; omega
    | true =>
      simp only [Bool.toNat_true, one_mul] at h
      simp only [List.all_cons, id, Bool.true_and]
      exact ih (by omega)

theorem val_replicate_false : ∀ n : ℕ, val (List.replicate n false) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih]

theorem succ_of_all : ∀ a : List Bool, a.all id = true → succ a = List.replicate a.length false := by
  intro a
  induction a with
  | nil => intro; rfl
  | cons c r ih =>
    intro h
    simp only [List.all_cons, id, Bool.and_eq_true] at h
    simp [succ, h.1, h.2, ih h.2, List.replicate_succ]

theorem val_succ : ∀ a : List Bool, a.all id = false → val (succ a) = val a + 1 := by
  intro a
  induction a with
  | nil => simp
  | cons c r ih =>
    intro h
    by_cases hr : r.all id = true
    · have hc : c = false := by simpa [hr] using h
      subst hc
      simp only [succ, hr, Bool.false_xor, val, succ_of_all r hr, List.length_replicate,
        val_replicate_false, val_all r hr, Bool.toNat_true, Bool.toNat_false]
      have := Nat.one_le_two_pow (n := r.length)
      omega
    · have hr' : r.all id = false := by simpa using hr
      simp only [succ, hr', Bool.xor_false, val, length_succ, ih hr']
      ring

theorem val_inj : ∀ a b : List Bool, a.length = b.length → val a = val b → a = b := by
  intro a
  induction a with
  | nil => intro b h _; exact (List.eq_nil_of_length_eq_zero h.symm).symm
  | cons c r ih =>
    intro b hl hv
    cases b with
    | nil => simp at hl
    | cons d s =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hr := val_lt r
      have hs := val_lt s
      simp only [val, hl] at hv
      rw [hl] at hr
      have hcd : c = d := by
        cases c <;> cases d <;> simp at hv <;> first | rfl | omega
      subst hcd
      simp only [Nat.add_left_cancel_iff] at hv
      rw [ih s hl hv]

theorem val_eq_take : ∀ (a : List Bool) (i : ℕ), i ≤ a.length →
    val a = val (a.take i) * 2 ^ (a.length - i) + val (a.drop i) := by
  intro a
  induction a with
  | nil => intro i _; simp [val]
  | cons c r ih =>
    intro i hi
    cases i with
    | zero => simp [val]
    | succ i =>
      simp only [List.length_cons] at hi
      simp only [val, List.take_succ_cons, List.drop_succ_cons, List.length_cons,
        List.length_take, ih i (by omega)]
      have h1 : min i r.length = i := by omega
      rw [h1, Nat.add_sub_add_right]
      rw [show 2 ^ r.length = 2 ^ i * 2 ^ (r.length - i) by rw [← pow_add]; congr 1; omega]
      ring

theorem val_take_eq_div (a : List Bool) (i : ℕ) (hi : i ≤ a.length) :
    val (a.take i) = val a / 2 ^ (a.length - i) := by
  rw [val_eq_take a i hi]
  have h := val_lt (a.drop i)
  rw [List.length_drop] at h
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]

theorem getD_succ : ∀ (a : List Bool) (i : ℕ), i < a.length →
    (succ a).getD i false = (a.getD i false ^^ (a.drop (i + 1)).all id) := by
  intro a
  induction a with
  | nil => intro i h; simp at h
  | cons c r ih =>
    intro i h
    cases i with
    | zero => simp [succ]
    | succ i =>
      simp only [succ, List.getD_cons_succ, List.drop_succ_cons]
      exact ih i (by simpa using h)

theorem drop_all_mono (a : List Bool) (p q : ℕ) (hpq : p ≤ q) (h : (a.drop p).all id = true) :
    (a.drop q).all id = true := by
  have : a.drop q = (a.drop p).drop (q - p) := by rw [List.drop_drop]; congr 1; omega
  rw [this]
  simp only [List.all_eq_true] at h ⊢
  exact fun x hx => h x (List.mem_of_mem_drop hx)

theorem take_succ_eq (a : List Bool) (i : ℕ) (hi : 0 < i) (hia : i ≤ a.length)
    (h : (succ a).getD (i - 1) false = a.getD (i - 1) false) : (succ a).take i = a.take i := by
  have hcarry : (a.drop i).all id = false := by
    rw [getD_succ a (i - 1) (by omega)] at h
    have : i - 1 + 1 = i := by omega
    rw [this] at h
    cases hc : (a.drop i).all id <;> simp_all
  apply List.ext_getElem
  · simp [length_succ]
  · intro p hp _
    simp only [List.length_take, length_succ] at hp
    have hp' : p < a.length := by omega
    rw [List.getElem_take, List.getElem_take]
    have := getD_succ a p hp'
    rw [List.getD_eq_getElem _ _ (by rw [length_succ]; exact hp'),
      List.getD_eq_getElem _ _ hp'] at this
    rw [this]
    have : (a.drop (p + 1)).all id = false := by
      cases hc : (a.drop (p + 1)).all id
      · rfl
      · rw [drop_all_mono a (p + 1) i (by omega) hc] at hcarry
        exact absurd hcarry (by simp)
    rw [this, Bool.xor_false]

/-! ## The local conditions on lists of blocks -/

/-- All universal bits after round `i` are `true`. -/
def carry (b : List Bool) (i : ℕ) : Bool := ((univ b).drop (i + 1)).all id

/-- The universal bit of round `i` of `b` is that of the successor of `a`, and for `i = 0` the
successor of `a` does not overflow. -/
def incRel (i : ℕ) (a b : List Bool) : Prop :=
  bitU b i = (bitU a i ^^ carry a i) ∧ (i = 0 → ¬ (bitU a i = true ∧ carry a i = true))

/-- The existential bit of round `i` changes only if the universal bit of round `i - 1` does. -/
def exRel (i : ℕ) (a b : List Bool) : Prop :=
  bitE a i ≠ bitE b i → 0 < i ∧ bitU a (i - 1) ≠ bitU b (i - 1)

/-- The conditions checked by the counter automaton of round `i`. -/
def IncOK (i : ℕ) (L : List (List Bool)) : Prop :=
  (∀ b ∈ L.head?, bitU b i = false) ∧ (∀ b ∈ L.getLast?, bitU b i = true) ∧ L.IsChain (incRel i)

theorem ext_getD (a b : List Bool) (h : a.length = b.length)
    (h' : ∀ i < a.length, a.getD i false = b.getD i false) : a = b := by
  apply List.ext_getElem h
  intro i h1 h2
  have := h' i h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem univ_eq_replicate (n : ℕ) (b : List Bool) (hb : b.length = 2 * n) (c : Bool)
    (h : ∀ i < n, bitU b i = c) : univ b = List.replicate n c := by
  apply ext_getD
  · simp [length_univ n b hb]
  · intro i hi
    rw [length_univ n b hb] at hi
    rw [getD_univ, h i hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]

theorem all_univ_eq (n : ℕ) (hn : 0 < n) (b : List Bool) (hb : b.length = 2 * n) :
    (univ b).all id = (bitU b 0 && carry b 0) := by
  have hl := length_univ n b hb
  rw [← getD_univ, carry]
  cases h : univ b with
  | nil => rw [h] at hl; simp at hl; omega
  | cons c r => simp

theorem tr_of_checks (n : ℕ) (P : List Bool → Prop) (L : List (List Bool)) (hne : L ≠ [])
    (hlen : ∀ b ∈ L, b.length = 2 * n) (hP : ∀ b ∈ L, P b)
    (hinc : ∀ i < n, IncOK i L) (hex : ∀ i < n, L.IsChain (exRel i)) : Tr n P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil L hne
    have : b = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen b hb)
    subst this
    exact hP _ hb
  have hlenk : ∀ k (hk : k < L.length), L[k].length = 2 * n := fun k hk =>
    hlen _ (List.getElem_mem hk)
  have hUlen : ∀ k (hk : k < L.length), (univ L[k]).length = n := fun k hk =>
    length_univ n _ (hlenk k hk)
  -- consecutive blocks count
  have hstep : ∀ k (hk : k + 1 < L.length),
      univ L[k + 1] = succ (univ L[k]) ∧ (univ L[k]).all id = false := by
    intro k hk
    have hrel : ∀ i < n, incRel i L[k] L[k + 1] := fun i hi =>
      List.isChain_iff_getElem.1 (hinc i hi).2.2 k hk
    refine ⟨ext_getD _ _ (by rw [length_succ, hUlen _ hk, hUlen _ (by omega)]) fun i hi => ?_, ?_⟩
    · rw [hUlen _ hk] at hi
      rw [getD_succ _ _ (by rw [hUlen _ (by omega)]; exact hi), getD_univ, getD_univ,
        (hrel i hi).1]
      rfl
    · rw [all_univ_eq n hn _ (hlenk k (by omega))]
      have := (hrel 0 hn).2 rfl
      cases h1 : bitU L[k] 0 <;> cases h2 : carry L[k] 0 <;> simp_all
  have hval : ∀ k (hk : k < L.length), val (univ L[k]) = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : univ L[0] = List.replicate n false := by
        refine univ_eq_replicate n _ (hlenk 0 hk) false fun i hi => (hinc i hi).1 _ ?_
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk]
        rfl
      rw [this, val_replicate_false]
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := hstep k hk
      rw [h1, val_succ _ h2, ih (by omega)]
  have hLlen : L.length = 2 ^ n := by
    have hk : L.length - 1 < L.length := by
      have := List.length_pos_of_ne_nil hne; omega
    have : univ L[L.length - 1] = List.replicate n true := by
      refine univ_eq_replicate n _ (hlenk _ hk) true fun i hi => (hinc i hi).2.1 _ ?_
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk]
      rfl
    have h := hval _ hk
    rw [this, val_all _ (by simp), List.length_replicate] at h
    have := Nat.one_le_two_pow (n := n)
    omega
  -- consistency between any two blocks
  have hconsec : ∀ i < n, ∀ k (hk : k + 1 < L.length),
      (univ L[k]).take i = (univ L[k + 1]).take i → bitE L[k] i = bitE L[k + 1] i := by
    intro i hi k hk htake
    by_contra hne'
    obtain ⟨hi0, hdiff⟩ := List.isChain_iff_getElem.1 (hex i hi) k hk hne'
    apply hdiff
    rw [← getD_univ, ← getD_univ]
    have := congrArg (fun l => l.getD (i - 1) false) htake
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, show i - 1 < i by omega] using this
  have htake_div : ∀ i ≤ n, ∀ k (hk : k < L.length),
      val ((univ L[k]).take i) = k / 2 ^ (n - i) := by
    intro i hi k hk
    rw [val_take_eq_div _ _ (by rw [hUlen k hk]; exact hi), hval k hk, hUlen k hk]
  have hcons : ∀ i < n, ∀ j k (hj : j < L.length) (hk : k < L.length), j ≤ k →
      (univ L[j]).take i = (univ L[k]).take i → bitE L[j] i = bitE L[k] i := by
    intro i hi j k hj hk hjk htake
    have hdiv : j / 2 ^ (n - i) = k / 2 ^ (n - i) := by
      rw [← htake_div i hi.le j hj, ← htake_div i hi.le k hk, htake]
    have key : ∀ m (hm : j + m ≤ k), bitE L[j] i = bitE (L[j + m]'(by omega)) i := by
      intro m
      induction m with
      | zero => intro; rfl
      | succ m ih =>
        intro hm
        rw [ih (by omega)]
        have hjm1 : j + m < L.length := by omega
        have hjm2 : j + m + 1 < L.length := by omega
        have hsame : (univ L[j + m]).take i = (univ L[j + m + 1]).take i := by
          apply val_inj
          · simp [hUlen _ hjm1, hUlen _ hjm2]
          · rw [htake_div i hi.le _ (by omega), htake_div i hi.le _ (by omega)]
            have h1 := Nat.div_le_div_right (c := 2 ^ (n - i)) (show j ≤ j + m by omega)
            have h2 := Nat.div_le_div_right (c := 2 ^ (n - i)) (show j + m ≤ j + m + 1 by omega)
            have h3 := Nat.div_le_div_right (c := 2 ^ (n - i)) (show j + m + 1 ≤ k by omega)
            omega
        exact hconsec i hi (j + m) (by omega) hsame
    have := key (k - j) (by omega)
    simpa [show j + (k - j) = k by omega] using this
  refine tr_of_cover n P L hlen ?_ ?_ hP
  · intro u hu
    have hk : val u < L.length := by rw [hLlen, ← hu]; exact val_lt u
    refine ⟨L[val u], List.getElem_mem hk, val_inj _ _ (by rw [hUlen _ hk, hu]) ?_⟩
    rw [hval _ hk]
  · intro a ha b hb i hi htake
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    rcases le_total j k with hjk | hjk
    · exact hcons i hi j k hj hk hjk htake
    · exact (hcons i hi k j hk hj hjk htake.symm).symm

/-- The values of the counter. -/
def cnt (n k : ℕ) : List Bool := succ^[k] (List.replicate n false)

theorem length_cnt (n k : ℕ) : (cnt n k).length = n := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    simp only [cnt, Function.iterate_succ_apply'] at ih ⊢
    rw [length_succ, ih]

theorem cnt_succ (n k : ℕ) : cnt n (k + 1) = succ (cnt n k) := by
  simp only [cnt, Function.iterate_succ_apply']

theorem val_cnt (n k : ℕ) (hk : k < 2 ^ n) : val (cnt n k) = k := by
  induction k with
  | zero => simp [cnt, val_replicate_false]
  | succ k ih =>
    have ih := ih (by omega)
    rw [cnt_succ, val_succ, ih]
    cases h : (cnt n k).all id
    · rfl
    · have := val_all _ h
      rw [ih, length_cnt] at this
      omega

theorem checks_of_tr (n : ℕ) (P : List Bool → Prop) (h : Tr n P) :
    ∃ L : List (List Bool), L ≠ [] ∧ (∀ b ∈ L, b.length = 2 * n) ∧ (∀ b ∈ L, P b) ∧
      (∀ i < n, IncOK i L) ∧ (∀ i < n, L.IsChain (exRel i)) := by
  obtain ⟨s, hs⟩ := exists_strategy n P h
  have hpos := Nat.one_le_two_pow (n := n)
  refine ⟨(List.range (2 ^ n)).map fun k => inter s (cnt n k), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, -, rfl⟩
    rw [length_inter, length_cnt]
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, -, rfl⟩
    exact hs _ (length_cnt n k)
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      rw [List.head?_map, List.head?_range] at hb
      have : 2 ^ n ≠ 0 := by positivity
      simp only [this, if_false, Option.map_some, Option.mem_def, Option.some.injEq] at hb
      subst hb
      rw [← getD_univ, univ_inter]
      simp [cnt, hi]
    · intro b hb
      rw [List.getLast?_map, List.getLast?_range] at hb
      have : 2 ^ n ≠ 0 := by positivity
      simp only [this, if_false, Option.map_some, Option.mem_def, Option.some.injEq] at hb
      subst hb
      rw [← getD_univ, univ_inter]
      have hall := all_of_val (cnt n (2 ^ n - 1)) (by rw [val_cnt n _ (by omega), length_cnt])
      simp only [List.all_eq_true, id] at hall
      rw [List.getD_eq_getElem _ _ (by rw [length_cnt]; exact hi)]
      exact hall _ (List.getElem_mem _)
    · rw [List.isChain_iff_getElem]
      intro k hk
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range]
      rw [incRel, ← getD_univ, ← getD_univ, univ_inter, univ_inter, carry, univ_inter, cnt_succ,
        getD_succ _ _ (by rw [length_cnt]; exact hi)]
      refine ⟨rfl, fun hi0 => ?_⟩
      subst hi0
      have hall : (cnt n k).all id = false := by
        cases h : (cnt n k).all id
        · rfl
        · have := val_all _ h
          rw [val_cnt n k (by omega), length_cnt] at this
          omega
      have hl := length_cnt n k
      cases h : cnt n k with
      | nil => rw [h] at hl; simp at hl; omega
      | cons c r =>
        rw [h] at hall
        simp only [List.all_cons, id, Bool.and_eq_false_iff] at hall
        simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
        rcases hall with h' | h' <;> simp [h']
  · intro i hi
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    intro hne
    rw [bitE_inter _ _ _ (by rw [length_cnt]; exact hi),
      bitE_inter _ _ _ (by rw [length_cnt]; exact hi), cnt_succ] at hne
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp at hne
    · refine ⟨hi0, fun hU => hne ?_⟩
      rw [take_succ_eq _ _ hi0 (by rw [length_cnt]; omega)]
      rw [← getD_univ, ← getD_univ, univ_inter, univ_inter, cnt_succ] at hU
      exact hU.symm

end Proof
