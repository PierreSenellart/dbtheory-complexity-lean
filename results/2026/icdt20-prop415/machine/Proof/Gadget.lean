import Proof.Counting
import CslibFrontier.Computability.Complexity.Problems.SharpSAT
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# The bipartite graph of a CNF formula

For a formula `φ` with `n` distinct variables `V = [v₀, …, v_{n-1}]`, the graph has the
`R`-side `U = {0, …, 2n - 1}`: the vertex `2k` is the literal `vₖ`, the vertex `2k + 1` the
literal `¬vₖ`. Its `T`-side is the list `wList φ` of neighbourhoods:

* `m₃` copies of `{u}` for every `u ∈ U`;
* `m₃ K` copies of `{2k, 2k + 1}` for every variable;
* `m₃ K L` copies of the set of literals of `c`, for every clause `c`;

with `m₃ = K = 2n + 1` and `L = n + 1`. For `X ⊆ U`, the number of free `T`-vertices is
`m₃ · d X` with `d X = (2n - |X|) + K a + K L b`, where `a` counts the variables with no literal in
`X` and `b` the clauses with no literal in `X`. The number of independent sets is therefore
`∑_X (2^{m₃})^{d X}`, and its digit of weight `(2^{m₃})^n` counts the sets `X` with `d X = n`,
which are the satisfying assignments (`sharpSAT_eq_digit`).
-/

open Finset Cslib.Logic.PL Cslib.Complexity

namespace Reduction

/-- The distinct variables of `φ`. -/
def varList (φ : CNF ℕ) : List ℕ := φ.vars.eraseDupsBy fun a b => decide (a = b)

/-- The number of distinct variables. -/
def nv (φ : CNF ℕ) : ℕ := (varList φ).length

/-- The literal of the `R`-vertex `i`. -/
def lit (φ : CNF ℕ) (i : ℕ) : Literal ℕ := ((varList φ).getD (i / 2) 0, decide (i % 2 = 0))

/-- The multiplicity `m₃ = 2n + 1` (also the base `K`). -/
def mm (φ : CNF ℕ) : ℕ := 2 * nv φ + 1

/-- The factor `L = n + 1`. -/
def ll (φ : CNF ℕ) : ℕ := nv φ + 1

/-- The literals of a clause, as `R`-vertices. -/
def clauseNbrs (φ : CNF ℕ) (c : Clause ℕ) : List ℕ :=
  (List.range (2 * nv φ)).filter fun i => decide (lit φ i ∈ c)

/-- The neighbourhoods of the `T`-vertices. -/
def wList (φ : CNF ℕ) : List (List ℕ) :=
  (List.range (2 * nv φ)).flatMap (fun u => List.replicate (mm φ) [u]) ++
    (List.range (nv φ)).flatMap (fun v => List.replicate (mm φ * mm φ) [2 * v, 2 * v + 1]) ++
    φ.flatMap (fun c => List.replicate (mm φ * mm φ * ll φ) (clauseNbrs φ c))

/-- The adjacency of the graph. -/
def adjOf (φ : CNF ℕ) (i t : ℕ) : Bool := decide (i ∈ (wList φ).getD t [])

/-! ### Counting free vertices -/

theorem card_filter_range_getD (l : List (List ℕ)) (p : List ℕ → Bool) :
    ((range l.length).filter fun t => p (l.getD t []) = true).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, card_filter, sum_range_succ', List.countP_cons, ← ih, card_filter]
    simp only [List.getD_cons_succ, List.getD_cons_zero]

theorem card_freeSet (φ : CNF ℕ) (X : Finset ℕ) :
    (freeSet (adjOf φ) (wList φ).length X).card =
      (wList φ).countP (fun N => decide (∀ i ∈ X, i ∉ N)) := by
  rw [← card_filter_range_getD]
  unfold freeSet adjOf
  congr 1
  ext t
  simp

theorem countP_flatMap_replicate {α : Type*} (l : List α) (k : ℕ) (f : α → List ℕ)
    (p : List ℕ → Bool) :
    (l.flatMap fun a => List.replicate k (f a)).countP p = k * l.countP (fun a => p (f a)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.countP_replicate]
    split_ifs <;> ring

theorem countP_range (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ((range n).filter fun i => p i = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]; simp [h]
    · simp [h]

/-- The number of variables with no literal in `X`. -/
def aCount (φ : CNF ℕ) (X : Finset ℕ) : ℕ :=
  ((range (nv φ)).filter fun v => 2 * v ∉ X ∧ 2 * v + 1 ∉ X).card

/-- The number of clauses with no literal in `X`. -/
def bCount (φ : CNF ℕ) (X : Finset ℕ) : ℕ :=
  φ.countP fun c => decide (∀ i ∈ X, ¬ (i < 2 * nv φ ∧ lit φ i ∈ c))

/-- The digit index of `X`. -/
def dig (φ : CNF ℕ) (X : Finset ℕ) : ℕ :=
  (2 * nv φ - X.card) + mm φ * aCount φ X + mm φ * ll φ * bCount φ X

theorem card_freeSet_eq (φ : CNF ℕ) {X : Finset ℕ} (hX : X ⊆ range (2 * nv φ)) :
    (freeSet (adjOf φ) (wList φ).length X).card = mm φ * dig φ X := by
  rw [card_freeSet, wList, List.countP_append, List.countP_append, countP_flatMap_replicate,
    countP_flatMap_replicate, countP_flatMap_replicate]
  have h1 : (List.range (2 * nv φ)).countP
      (fun u => decide (∀ i ∈ X, i ∉ [u])) = 2 * nv φ - X.card := by
    rw [countP_range]
    have : (range (2 * nv φ)).filter (fun u => decide (∀ i ∈ X, i ∉ [u]) = true) =
        range (2 * nv φ) \ X := by
      ext u; simp only [mem_filter, mem_sdiff, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 u h rfl⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi h => h2 (h ▸ hi)⟩
    rw [this, card_sdiff_of_subset hX, card_range]
  have h2 : (List.range (nv φ)).countP
      (fun v => decide (∀ i ∈ X, i ∉ [2 * v, 2 * v + 1])) = aCount φ X := by
    rw [countP_range, aCount]
    congr 1
    ext v
    simp only [mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 _ h (Or.inl rfl), fun h => h2 _ h (Or.inr rfl)⟩
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, fun i hi h => ?_⟩
      rcases h with rfl | rfl
      exacts [h2 hi, h3 hi]
  have h3 : φ.countP (fun c => decide (∀ i ∈ X, i ∉ clauseNbrs φ c)) = bCount φ X := by
    unfold bCount clauseNbrs
    congr 1
    funext c
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [h1, h2, h3, dig]
  ring

/-! ### Digits -/

/-- **Digit extraction**: if each digit count is below the base, the digit of weight `b ^ e` of
`∑_x b ^ (d x)` is the number of `x` with `d x = e`. -/
theorem digit_sum {α : Type*} (S : Finset α) (d : α → ℕ) (b : ℕ)
    (hb : ∀ e, (S.filter fun x => d x = e).card < b) (e : ℕ) :
    (∑ x ∈ S, b ^ d x) / b ^ e % b = (S.filter fun x => d x = e).card := by
  classical
  have hb1 : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hb 0)
  -- split the sum into the parts below, at, and above `e`
  have hsplit : ∑ x ∈ S, b ^ d x =
      ∑ x ∈ S.filter (fun x => d x < e), b ^ d x +
        (S.filter fun x => d x = e).card * b ^ e +
          b ^ (e + 1) * ∑ x ∈ S.filter (fun x => e < d x), b ^ (d x - (e + 1)) := by
    rw [mul_sum]
    have h3 : ∀ x ∈ S.filter (fun x => e < d x), b ^ (e + 1) * b ^ (d x - (e + 1)) = b ^ d x :=
      fun x hx => by rw [← pow_add]; congr 1; have := (mem_filter.1 hx).2; omega
    rw [sum_congr rfl h3]
    have h2 : (S.filter fun x => d x = e).card * b ^ e =
        ∑ x ∈ S.filter (fun x => d x = e), b ^ d x := by
      rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, smul_eq_mul]
    rw [h2, ← sum_filter_add_sum_filter_not S (fun x => d x < e),
      ← sum_filter_add_sum_filter_not (S.filter fun x => ¬ d x < e) (fun x => d x = e),
      filter_filter, filter_filter, add_assoc]
    congr 2
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [mem_filter]; constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [mem_filter]; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
  -- the part below `e` is less than `b ^ e`
  have hlow : ∀ e', ∑ x ∈ S.filter (fun x => d x < e'), b ^ d x < b ^ e' := by
    intro e'
    induction e' with
    | zero => simp
    | succ e' ih =>
      have : S.filter (fun x => d x < e' + 1) =
          S.filter (fun x => d x < e') ∪ S.filter (fun x => d x = e') := by
        ext x; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, h⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      rw [this, sum_union (by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega)]
      have h6 : ∑ x ∈ S.filter (fun x => d x = e'), b ^ d x =
          (S.filter fun x => d x = e').card * b ^ e' := by
        rw [sum_congr rfl (g := fun _ => b ^ e') (fun x hx => by rw [(mem_filter.1 hx).2]),
          sum_const, smul_eq_mul]
      rw [h6, pow_succ]
      have := hb e'
      have h4 : (S.filter fun x => d x = e').card * b ^ e' ≤ (b - 1) * b ^ e' :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 : (b - 1) * b ^ e' + b ^ e' = b ^ e' * b := by
        rw [mul_comm (b ^ e') b, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hb1]
      omega
  rw [hsplit]
  set L := ∑ x ∈ S.filter (fun x => d x < e), b ^ d x
  set c := (S.filter fun x => d x = e).card
  set H := ∑ x ∈ S.filter (fun x => e < d x), b ^ (d x - (e + 1))
  have hL := hlow e
  have hbe : 0 < b ^ e := pow_pos hb1 e
  rw [pow_succ, show L + c * b ^ e + b ^ e * b * H = L + b ^ e * (c + b * H) by ring,
    Nat.add_mul_div_left _ _ hbe, Nat.div_eq_of_lt hL, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hb e)]

/-! ### Satisfying assignments -/

/-- The set of `R`-vertices of an assignment `b` of the variables (by index). -/
def xOf (φ : CNF ℕ) (b : Fin (nv φ) → Bool) : Finset ℕ :=
  univ.image fun v : Fin (nv φ) => 2 * (v : ℕ) + if b v then 0 else 1

theorem mem_xOf {φ : CNF ℕ} {b : Fin (nv φ) → Bool} {i : ℕ} :
    i ∈ xOf φ b ↔ ∃ v : Fin (nv φ), i = 2 * (v : ℕ) + if b v then 0 else 1 := by
  unfold xOf
  simp only [mem_image, mem_univ, true_and]
  constructor <;> rintro ⟨v, h⟩ <;> exact ⟨v, h.symm⟩

theorem two_mem_xOf {φ : CNF ℕ} {b : Fin (nv φ) → Bool} (v : Fin (nv φ)) :
    2 * (v : ℕ) ∈ xOf φ b ↔ b v = true := by
  rw [mem_xOf]
  constructor
  · rintro ⟨w, hw⟩
    have : v = w := Fin.ext (by split_ifs at hw <;> omega)
    subst this
    by_contra h
    simp [h] at hw
  · intro h; exact ⟨v, by simp [h]⟩

theorem two_add_one_mem_xOf {φ : CNF ℕ} {b : Fin (nv φ) → Bool} (v : Fin (nv φ)) :
    2 * (v : ℕ) + 1 ∈ xOf φ b ↔ b v = false := by
  rw [mem_xOf]
  constructor
  · rintro ⟨w, hw⟩
    have : v = w := Fin.ext (by split_ifs at hw <;> omega)
    subst this
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [h] at hw
  · intro h; exact ⟨v, by simp [h]⟩

theorem card_xOf (φ : CNF ℕ) (b : Fin (nv φ) → Bool) : (xOf φ b).card = nv φ := by
  rw [xOf, card_image_of_injective _ (fun v w h => by
    exact Fin.ext (by split_ifs at h <;> omega)), card_univ, Fintype.card_fin]

theorem xOf_subset (φ : CNF ℕ) (b : Fin (nv φ) → Bool) : xOf φ b ⊆ range (2 * nv φ) := by
  intro i hi
  obtain ⟨v, rfl⟩ := mem_xOf.1 hi
  have := v.isLt
  rw [mem_range]
  split_ifs <;> omega

theorem lit_two_mul_add (φ : CNF ℕ) (v : Fin (nv φ)) (s : Bool) :
    lit φ (2 * (v : ℕ) + if s then 0 else 1) = ((varList φ).get v, s) := by
  unfold lit
  have h1 : (2 * (v : ℕ) + if s then 0 else 1) / 2 = v := by split_ifs <;> omega
  rw [h1, List.getD_eq_getElem _ _ v.isLt]
  cases s <;> simp <;> rfl

theorem mem_vars_iff (φ : CNF ℕ) {x : ℕ} :
    x ∈ φ.vars ↔ ∃ v : Fin (nv φ), (varList φ).get v = x := by
  rw [← List.mem_eraseDupsBy_eq (l := φ.vars), ← varList, List.mem_iff_get]
  rfl

theorem aCount_eq_zero_iff {φ : CNF ℕ} {X : Finset ℕ} :
    aCount φ X = 0 ↔ ∀ v < nv φ, 2 * v ∈ X ∨ 2 * v + 1 ∈ X := by
  rw [aCount, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h v hv; by_contra h'; rw [not_or] at h'; exact h (mem_range.2 hv) h'
  · intro h v hv h'; rcases h v (mem_range.1 hv) with h1 | h1; exacts [h'.1 h1, h'.2 h1]

theorem bCount_eq_zero_iff {φ : CNF ℕ} {X : Finset ℕ} :
    bCount φ X = 0 ↔ ∀ c ∈ φ, ∃ i ∈ X, i < 2 * nv φ ∧ lit φ i ∈ c := by
  rw [bCount, List.countP_eq_zero]
  simp only [decide_eq_true_eq, not_forall, not_not, exists_prop]

theorem dig_eq_iff {φ : CNF ℕ} {X : Finset ℕ} (hX : X ⊆ range (2 * nv φ)) :
    dig φ X = nv φ ↔ X.card = nv φ ∧ aCount φ X = 0 ∧ bCount φ X = 0 := by
  have hc : X.card ≤ 2 * nv φ := by simpa using card_le_card hX
  unfold dig mm
  constructor
  · intro h
    have ha : aCount φ X = 0 := by
      by_contra ha
      have : (2 * nv φ + 1) * 1 ≤ (2 * nv φ + 1) * aCount φ X :=
        Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero ha)
      omega
    have hb : bCount φ X = 0 := by
      by_contra hb
      have h1 : 1 ≤ ll φ * bCount φ X := Nat.mul_pos (by simp [ll]) (Nat.pos_of_ne_zero hb)
      have : (2 * nv φ + 1) * 1 ≤ (2 * nv φ + 1) * (ll φ * bCount φ X) :=
        Nat.mul_le_mul_left _ h1
      rw [← mul_assoc] at this
      omega
    rw [ha, hb] at h
    simp at h
    exact ⟨by omega, ha, hb⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    omega

/-- **The satisfying assignments** are the sets with digit index `n`. -/
theorem card_dig_eq (φ : CNF ℕ) :
    ((range (2 * nv φ)).powerset.filter fun X => dig φ X = nv φ).card = SharpSAT φ := by
  classical
  have hnodup : (varList φ).Nodup := List.nodup_eraseDupsBy_eq _
  let f : (ℕ → Bool) → (Fin (nv φ) → Bool) := fun σ v => σ ((varList φ).get v)
  let P : (Fin (nv φ) → Bool) → Prop := fun b => ∃ σ, φ.eval σ = true ∧ f σ = b
  have hMC : SharpSAT φ = (univ.filter P).card := by
    unfold SharpSAT
    refine CNF.modelCount_eq_card_filter f P (fun σ τ _ _ => ⟨fun h x hx => ?_, fun h => ?_⟩)
      (fun _ => Iff.rfl)
    · obtain ⟨v, rfl⟩ := (mem_vars_iff φ).1 hx
      exact congrFun h v
    · funext v
      exact h _ ((mem_vars_iff φ).2 ⟨v, rfl⟩)
  rw [hMC]
  symm
  refine card_bij (fun b _ => xOf φ b) ?_ ?_ ?_
  · -- satisfying assignments give sets with digit index `n`
    intro b hb
    obtain ⟨σ, hσ, rfl⟩ := (mem_filter.1 hb).2
    refine mem_filter.2 ⟨mem_powerset.2 (xOf_subset φ _), (dig_eq_iff (xOf_subset φ _)).2
      ⟨card_xOf φ _, aCount_eq_zero_iff.2 fun v hv => ?_, bCount_eq_zero_iff.2 fun c hc => ?_⟩⟩
    · by_cases h : f σ ⟨v, hv⟩ = true
      · exact Or.inl ((two_mem_xOf ⟨v, hv⟩).2 h)
      · exact Or.inr ((two_add_one_mem_xOf ⟨v, hv⟩).2 (by simpa using h))
    · have hcl := (CNF.eval_eq_true_iff σ φ).1 hσ c hc
      obtain ⟨l, hl, hls⟩ := (Clause.eval_eq_true_iff σ c).1 hcl
      have hx : l.1 ∈ φ.vars := by
        unfold CNF.vars
        exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc, hl⟩, rfl⟩
      obtain ⟨v, hv⟩ := (mem_vars_iff φ).1 hx
      refine ⟨2 * (v : ℕ) + if l.2 then 0 else 1, mem_xOf.2 ⟨v, ?_⟩, ?_, ?_⟩
      · have : f σ v = l.2 := by simp only [f]; rw [hv, hls]
        rw [this]
      · have := v.isLt; split_ifs <;> omega
      · rw [lit_two_mul_add, hv]
        exact hl
  · intro b _ b' _ h
    funext v
    have h1 := two_mem_xOf (b := b) v
    have h2 := two_mem_xOf (b := b') v
    rw [h] at h1
    rw [h1] at h2
    cases hb : b v <;> cases hb' : b' v <;> simp_all
  · intro X hX
    obtain ⟨hXs, hXd⟩ := mem_filter.1 hX
    have hXs' := mem_powerset.1 hXs
    obtain ⟨hcard, ha, hbc⟩ := (dig_eq_iff hXs').1 hXd
    let b : Fin (nv φ) → Bool := fun v => decide (2 * (v : ℕ) ∈ X)
    have hsub : xOf φ b ⊆ X := by
      intro i hi
      obtain ⟨v, rfl⟩ := mem_xOf.1 hi
      by_cases h : 2 * (v : ℕ) ∈ X
      · simp [b, h]
      · simp only [b, h, decide_false]
        rcases aCount_eq_zero_iff.1 ha v v.isLt with h1 | h1
        · exact absurd h1 h
        · simpa using h1
    have hXeq : xOf φ b = X := eq_of_subset_of_card_le hsub (by rw [hcard, card_xOf])
    refine ⟨b, mem_filter.2 ⟨mem_univ _, ?_⟩, hXeq⟩
    -- the assignment
    let σ : ℕ → Bool := fun x => if h : x ∈ varList φ then
      b ⟨(varList φ).idxOf x, List.idxOf_lt_length_iff.2 h⟩ else false
    have hfσ : f σ = b := by
      funext v
      simp only [f, σ]
      rw [dif_pos (List.get_mem _ v)]
      congr 1
      exact Fin.ext (List.get_idxOf hnodup v)
    refine ⟨σ, ?_, hfσ⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨i, hi, hi2, hlit⟩ := bCount_eq_zero_iff.1 hbc c hc
    rw [← hXeq] at hi
    obtain ⟨v, rfl⟩ := mem_xOf.1 hi
    rw [lit_two_mul_add] at hlit
    rw [Clause.eval_eq_true_iff]
    exact ⟨_, hlit, congrFun hfσ v⟩

/-- The number of independent sets of the graph of `φ`. -/
theorem card_indep_gadget (φ : CNF ℕ) :
    ((Gf (2 * nv φ) (wList φ).length).powerset.filter
        fun B => Indep (adjOf φ) (2 * nv φ) (wList φ).length B).card =
      ∑ X ∈ (range (2 * nv φ)).powerset, (2 ^ mm φ) ^ dig φ X := by
  rw [card_indep_eq]
  refine sum_congr rfl fun X hX => ?_
  rw [card_freeSet_eq φ (mem_powerset.1 hX), pow_mul]

/-- **#SAT as a digit of the number of independent sets.** -/
theorem sharpSAT_eq_digit (φ : CNF ℕ) :
    SharpSAT φ = ((Gf (2 * nv φ) (wList φ).length).powerset.filter
        fun B => Indep (adjOf φ) (2 * nv φ) (wList φ).length B).card /
      (2 ^ mm φ) ^ nv φ % 2 ^ mm φ := by
  rw [card_indep_gadget, digit_sum, card_dig_eq]
  intro e
  calc ((range (2 * nv φ)).powerset.filter fun X => dig φ X = e).card
      ≤ ((range (2 * nv φ)).powerset).card := card_filter_le _ _
    _ = 2 ^ (2 * nv φ) := by rw [card_powerset, card_range]
    _ < 2 ^ mm φ := Nat.pow_lt_pow_right (by norm_num) (by simp [mm])

end Reduction
