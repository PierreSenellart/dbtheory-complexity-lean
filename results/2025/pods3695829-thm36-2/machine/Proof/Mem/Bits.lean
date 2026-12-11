import Proof.Mem.Sem

/-!
# Membership in PSPACE: decoding moves, and sizes
-/

namespace Mem

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### Choosing an index -/

/-- The bits naming the index `c` among `n`. -/
def ind1 (n c : ℕ) : List Bool := List.replicate c false ++ true :: List.replicate (n - c - 1) false

theorem length_ind1 {n c : ℕ} (h : c < n) : (ind1 n c).length = n := by
  simp [ind1]; omega

theorem choice_ind1 (n c : ℕ) : GeneralizedGeography.choice (ind1 n c) = c := by
  rw [GeneralizedGeography.choice, ind1, List.idxOf_append_of_notMem (by simp),
    List.idxOf_cons_self]
  simp

/-! ### Binary values -/

/-- The `L` binary digits of `n`, most significant first. -/
def bitsOf : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, n => decide (2 ^ L ≤ n) :: bitsOf L (n % 2 ^ L)

theorem length_bitsOf : ∀ L n, (bitsOf L n).length = L
  | 0, _ => rfl
  | L + 1, n => by simp [bitsOf, length_bitsOf L]

theorem binaryValue_cons (b : Bool) (w : List Bool) :
    Cslib.BitString.binaryValue (b :: w) = b.toNat * 2 ^ w.length +
      Cslib.BitString.binaryValue w := by
  have key : ∀ (w : List Bool) (s : ℕ), w.foldl (fun value bit => 2 * value + bit.toNat) s =
      s * 2 ^ w.length + w.foldl (fun value bit => 2 * value + bit.toNat) 0 := by
    intro w
    induction w with
    | nil => intro s; simp
    | cons c w ih =>
      intro s
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, ih (2 * 0 + c.toNat)]
      ring
  simp only [Cslib.BitString.binaryValue, List.foldl_cons]
  rw [key w]
  simp

theorem binaryValue_bitsOf : ∀ L n, n < 2 ^ L → Cslib.BitString.binaryValue (bitsOf L n) = n
  | 0, n, h => by simp at h; subst h; rfl
  | L + 1, n, h => by
    rw [bitsOf, binaryValue_cons, length_bitsOf, binaryValue_bitsOf L _ (Nat.mod_lt _ (by
      positivity))]
    by_cases hn : 2 ^ L ≤ n
    · simp only [hn, decide_true, Bool.toNat_true, one_mul]
      rw [pow_succ] at h
      have : n % 2 ^ L = n - 2 ^ L := by
        rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hn, decide_false, Bool.toNat_false, zero_mul, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

/-! ### Slots -/

theorem slot_flatten {pre : List Bool} {ws : List (List Bool)} {pad : List Bool} {L j : ℕ}
    (hws : ∀ w ∈ ws, w.length = L) (hj : j < ws.length) :
    slot (pre ++ ws.flatten ++ pad) (pre.length + j * L) L = ws[j] := by
  induction ws generalizing pre j with
  | nil => simp at hj
  | cons w ws ih =>
    cases j with
    | zero =>
      simp only [slot, zero_mul, add_zero, List.flatten_cons, List.append_assoc,
        List.drop_left, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hws w (by simp)])]
      rw [List.take_of_length_le (by rw [hws w (by simp)])]
    | succ j =>
      have := ih (pre := pre ++ w) (j := j) (fun w' hw' => hws w' (by simp [hw']))
        (by simpa using hj)
      simp only [List.length_append, hws w (by simp)] at this
      simp only [List.flatten_cons, List.getElem_cons_succ, ← List.append_assoc]
      rw [← this]
      congr 1
      ring

theorem moverBits_take (B : ℕ) (first : Bool) (z : List Bool) :
    GeneralizedGeography.moverBits B first (z.take (2 * B)) =
      GeneralizedGeography.moverBits B first z := by
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by split <;> omega)]

/-! ### Sizes -/

variable (a : Instance)

theorem toFinset_elems {α : Type} [Nonempty α] [DecidableEq α] (e : α ↪ List Bool)
    (s : Finset α) : (elems e s).toFinset = s := by
  ext x; simp [mem_elems]

theorem sum_elems {α : Type} [Nonempty α] [DecidableEq α] (e : α ↪ List Bool) (s : Finset α)
    (g : α → ℕ) : ((elems e s).map g).sum = ∑ x ∈ s, g x := by
  rw [← List.sum_toFinset g (nodup_elems e s), toFinset_elems]

theorem len_eq : Len a = 2 * (Spec.encFinset Spec.encFact a.db).length + 1 +
    (2 * (encList encNat a.tuple).length + 1 + (Spec.encFinset Spec.encBagPair a.bag).length) :=
  Spec.length_enc a

theorem one_le_len : 1 ≤ Len a := by rw [len_eq]; omega

theorem length_args_le (f : Fact) : f.args.length ≤ (Spec.encFact f).length := by
  rw [Spec.length_encFact]
  have : f.args.length ≤ (f.args.map fun a => 2 * Nat.size a + 1).sum := by
    have h := List.sum_le_sum (l := f.args) (f := fun _ => 1) (g := fun a => 2 * Nat.size a + 1)
      (fun _ _ => by omega)
    simpa using h
  omega

theorem length_domL_le : (domL a).length ≤ Len a := by
  have h1 : (domL a).length = ∑ f ∈ a.db, f.args.length := by
    rw [domL, List.length_flatMap, dbL, sum_elems]
  have h2 : ∑ f ∈ a.db, f.args.length ≤ ∑ f ∈ a.db, (2 * (Spec.encFact f).length + 1) :=
    Finset.sum_le_sum fun f _ => by have := length_args_le f; omega
  rw [len_eq, Spec.length_encFinset]
  omega

theorem length_bagL_le : (bagL a).length ≤ Len a := by
  have h1 : (bagL a).length = ∑ p ∈ a.bag, 1 := by
    rw [bagL, ← sum_elems Spec.encBagPair a.bag (fun _ => 1)]; simp
  have h2 : ∑ p ∈ a.bag, 1 ≤ ∑ p ∈ a.bag, (2 * (Spec.encBagPair p).length + 1) :=
    Finset.sum_le_sum fun f _ => by omega
  rw [len_eq, Spec.length_encFinset (s := a.bag)]
  omega

theorem lt_of_mem_bag {p : Fact × ℕ} (hp : p ∈ a.bag) : p.2 < 2 ^ Len a := by
  have h1 : Nat.size p.2 ≤ (Spec.encBagPair p).length := by
    rw [Spec.length_encBagPair]; omega
  have h2 : (Spec.encBagPair p).length ≤ ∑ q ∈ a.bag, (2 * (Spec.encBagPair q).length + 1) :=
    (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))).trans
      (Finset.single_le_sum (f := fun q => 2 * (Spec.encBagPair q).length + 1)
        (fun _ _ => Nat.zero_le _) hp)
  have h3 : ∑ q ∈ a.bag, (2 * (Spec.encBagPair q).length + 1) ≤ Len a := by
    rw [len_eq, Spec.length_encFinset (s := a.bag)]; omega
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

theorem lt_of_mem_B0 {n : ℕ} (hn : n ∈ B0 a) : n < 2 ^ Len a := by
  simp only [B0, List.mem_map] at hn
  obtain ⟨p, hp, rfl⟩ := hn
  exact lt_of_mem_bag a ((mem_bagL a).1 hp)

end Mem
