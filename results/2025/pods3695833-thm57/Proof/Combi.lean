import Proof.Auto

/-!
# The combinatorics of the reduction, on the instance
-/

namespace Proof

open Finset

/-! ### Subsets and the potential -/

theorem bc_mono {S' S : Finset ℕ} (h : S' ⊆ S) (k : ℕ) : bc S' k ≤ bc S k := by
  unfold bc; exact card_le_card (image_subset_image h)

theorem Pw_le_of_subset {S' S : Finset ℕ} (h : S' ⊆ S) (hS' : S'.Nonempty) : Pw S' ≤ Pw S := by
  have hS : S.Nonempty := hS'.mono h
  set N := max (bnd S') (bnd S)
  rw [Pw_eq hS' (le_max_left _ _), Pw_eq hS (le_max_right _ _)]
  apply sum_le_sum; intro k _
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (bc_mono h k) 1)

theorem bc_eq_of_Pw_eq {S' S : Finset ℕ} (h : S' ⊆ S) (hS' : S'.Nonempty) (he : Pw S' = Pw S) :
    ∀ k, 1 ≤ k → bc S' k = bc S k := by
  have hS : S.Nonempty := hS'.mono h
  set N := max (bnd S') (bnd S)
  intro k hk
  rcases Nat.lt_or_ge k N with hkN | hkN
  · rw [Pw_eq hS' (le_max_left _ _), Pw_eq hS (le_max_right _ _)] at he
    have := (sum_eq_sum_iff_of_le (fun i _ =>
      Nat.mul_le_mul_left (wt i) (Nat.sub_le_sub_right (bc_mono h i) 1))).mp he k (mem_Ico.mpr ⟨hk, hkN⟩)
    have h1 := Nat.eq_of_mul_eq_mul_left (wt_pos k) this
    have := bc_pos hS' k; have := bc_pos hS k
    omega
  · rw [bc_eq_one hS' (by simp only [N, bnd] at hkN; omega), bc_eq_one hS (by simp only [N, bnd] at hkN; omega)]

/-! ### Membership in the instance -/

section Mem

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]

theorem mem_inner (f : ℕ) (B : Finset ℕ) (y : ℕ) :
    y ∈ inner n Elems Mem f B ↔ y ∈ B ∨ ∃ e ∈ Elems, Mem e f ∧ y = 2 ^ valB n e f := by
  unfold inner
  rw [mem_chain]
  unfold innerL innerEs
  simp only [List.mem_map, mem_sort, mem_filter]
  constructor
  · rintro (h | ⟨_, ⟨e, he, rfl⟩, y', hy', rfl⟩)
    · exact Or.inl h
    · simp at hy'; subst hy'; exact Or.inr ⟨e, he.1, he.2, by simp⟩
  · rintro (h | ⟨e, he, hm, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨e, ⟨he, hm⟩, rfl⟩, 0, by simp, by simp⟩

theorem mem_inst (chI chP : ℕ → Finset ℕ) (x : ℕ) :
    x ∈ inst n Elems Fams Mem chI chP ↔
      x = 0 ∨ (∃ e ∈ Elems, x = 2 ^ sepB n e) ∨
      (∃ f ∈ Fams, (∃ y ∈ chI f, x = y + 2 ^ top1 n f) ∨
        ∃ e ∈ Elems, Mem e f ∧ x = 2 ^ valB n e f + 2 ^ top1 n f) ∨
      (∃ f ∈ Fams, ∃ y ∈ chP f, x = y + 2 ^ top2 n f) ∨ x = 2 ^ zB1 n ∨ x = 2 ^ zB2 n := by
  unfold inst
  rw [mem_chain]
  unfold topL
  simp only [mem_singleton, List.mem_append, List.mem_map, mem_sort, List.mem_cons, List.mem_nil_iff,
    or_false]
  constructor
  · rintro (h | ⟨p, (((⟨e, he, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩) | rfl | rfl), y, hy, rfl⟩)
    · exact Or.inl h
    · simp at hy; subst hy; exact Or.inr (Or.inl ⟨e, he, by simp⟩)
    · rw [mem_inner] at hy
      rcases hy with hy | ⟨e, he, hm, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨f, hf, Or.inl ⟨y, hy, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨f, hf, Or.inr ⟨e, he, hm, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hf, y, hy, rfl⟩)))
    · simp at hy; subst hy; simp
    · simp at hy; subst hy; simp
  · rintro (h | ⟨e, he, rfl⟩ | ⟨f, hf, (⟨y, hy, rfl⟩ | ⟨e, he, hm, rfl⟩)⟩ | ⟨f, hf, y, hy, rfl⟩ | rfl | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨_, Or.inl (Or.inl (Or.inl ⟨e, he, rfl⟩)), 0, by simp, by simp⟩
    · exact Or.inr ⟨_, Or.inl (Or.inl (Or.inr ⟨f, hf, rfl⟩)), y, (mem_inner f _ y).mpr (Or.inl hy), rfl⟩
    · exact Or.inr ⟨_, Or.inl (Or.inl (Or.inr ⟨f, hf, rfl⟩)), _,
        (mem_inner f _ _).mpr (Or.inr ⟨e, he, hm, rfl⟩), rfl⟩
    · exact Or.inr ⟨_, Or.inl (Or.inr ⟨f, hf, rfl⟩), y, hy, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl rfl), 0, by simp, by simp⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr rfl), 0, by simp, by simp⟩

end Mem

end Proof

namespace Proof

open Finset

section More

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
include hn hE hF

theorem card_inst {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f)) :
    (inst n Elems Fams Mem chI chP).card =
      1 + Elems.card + (∑ f ∈ Fams, ((chI f).card + (Elems.filter (fun e => Mem e f)).card)) +
        (∑ f ∈ Fams, (chP f).card) + 2 := by
  unfold inst
  rw [card_chain _ 1 _ (valid_top hn hE hF hI hP) (by intro x hx; simp at hx; subst hx; positivity)]
  unfold topL
  simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Function.comp, card_singleton]
  rw [list_sum_sort, list_sum_sort, list_sum_sort]
  have hi : ∀ f ∈ Fams, (inner n Elems Mem f (chI f)).card = (chI f).card + (Elems.filter (fun e => Mem e f)).card := by
    intro f hf
    obtain ⟨v, -, -⟩ := valid_inner (Mem := Mem) hn hE (hF f hf) (hI f)
    unfold inner
    rw [card_chain _ 1 _ v (choice_lt (hI f) le_rfl)]
    unfold innerL innerEs
    rw [List.map_map, list_sum_sort]; simp
  have c1 : ∑ x ∈ Elems, ((fun p : Finset ℕ × ℕ => p.1.card) ∘ fun e => (({0} : Finset ℕ), sepB n e)) x = Elems.card := by
    simp
  have c2 : ∑ x ∈ Fams, ((fun p : Finset ℕ × ℕ => p.1.card) ∘ fun f => (inner n Elems Mem f (chI f), top1 n f)) x =
      ∑ f ∈ Fams, ((chI f).card + (Elems.filter (fun e => Mem e f)).card) := sum_congr rfl (fun f hf => hi f hf)
  have c3 : ∑ x ∈ Fams, ((fun p : Finset ℕ × ℕ => p.1.card) ∘ fun f => (chP f, top2 n f)) x =
      ∑ f ∈ Fams, (chP f).card := rfl
  rw [c1, c2, c3]
  ring

theorem Pw_inst_eq {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f)) :
    Pw (inst n Elems Fams Mem chI chP) = Pw (inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1})) := by
  have hne : ∀ (cI cP : ℕ → Finset ℕ), (∀ f, Choice (cI f)) → (∀ f, Choice (cP f)) →
      (inst n Elems Fams Mem cI cP).Nonempty := fun cI cP h1 h2 =>
    (chain_props _ 1 {0} (valid_top hn hE hF h1 h2) (by simp)
      (by intro x hx; simp at hx; subst hx; positivity)).1
  have hfull : ∀ f : ℕ, Choice (({0, 1} : Finset ℕ)) := fun _ => choice_full
  set M := max (bnd (inst n Elems Fams Mem chI chP)) (bnd (inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1})))
  rw [Pw_nodes' (hne _ _ hI hP) (le_max_left _ _), Pw_nodes' (hne _ _ hfull hfull) (le_max_right _ _)]
  apply sum_congr rfl
  intro j hj
  rw [mem_Ico] at hj
  rw [nodes_inst_dec hn hE hF hI hP hj.1, nodes_inst_dec hn hE hF hfull hfull hj.1]

end More

/-! ### Powers of two -/

theorem pow2_inj {a b : ℕ} (h : 2 ^ a = 2 ^ b) : a = b := Nat.pow_right_injective le_rfl h

theorem two_pow_add_ne {a b c : ℕ} (hab : a ≠ b) : 2 ^ a + 2 ^ b ≠ 2 ^ c := by
  intro h
  have e : ∑ i ∈ ({a, b} : Finset ℕ), 2 ^ i = ∑ i ∈ ({c} : Finset ℕ), 2 ^ i := by
    rw [sum_pair hab, sum_singleton, h]
  have := congrArg (fun x => (Finset.equivBitIndices).symm.symm x) e
  simp only [Equiv.symm_symm] at this
  have h2 : ({a, b} : Finset ℕ) = {c} := by
    have h1 := Finset.toFinset_bitIndices_sum_two_pow ({a, b} : Finset ℕ)
    have h2 := Finset.toFinset_bitIndices_sum_two_pow ({c} : Finset ℕ)
    rw [← h1, ← h2, e]
  have := congrArg Finset.card h2
  rw [card_pair hab, card_singleton] at this
  omega

end Proof

namespace Proof

open Finset

theorem pos_inj {n g a b r g' a' b' r' : ℕ} (ha : a < n) (hb : b < n) (hr : r < 4) (ha' : a' < n)
    (hb' : b' < n) (hr' : r' < 4) (h : pos n g a b r = pos n g' a' b' r') :
    g = g' ∧ a = a' ∧ b = b' ∧ r = r' := by
  have := dec_pos (g := g) ha hb hr
  rw [h, dec_pos ha' hb' hr'] at this
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩

theorem shr1_cases {x y : ℕ} (hx : x % 2 = 0) (h : y >>> 1 = x >>> 1) : y = x ∨ y = x + 1 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h
  simp at h; omega

theorem even_two_pow {a : ℕ} (ha : 1 ≤ a) : 2 ^ a % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ]; simp

section Decomp

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
include hn hE hF

theorem bits_pos : (∀ e, 1 ≤ sepB n e) ∧ (∀ e f, 1 ≤ valB n e f) ∧ (∀ f, 1 ≤ top1 n f) ∧ (∀ f, 1 ≤ top2 n f) ∧
    1 ≤ zB1 n ∧ 1 ≤ zB2 n := by
  refine ⟨fun e => ?_, fun e f => ?_, fun f => ?_, fun f => ?_, ?_, ?_⟩ <;>
    simp only [sepB, valB, top1, top2, zB1, zB2, pos] <;> omega

/-- The single elements of the full instance. -/
def Single (n : ℕ) (Elems Fams : Finset ℕ) (Mem : ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  x = 0 ∨ (∃ e ∈ Elems, x = 2 ^ sepB n e) ∨ (∃ f ∈ Fams, ∃ e ∈ Elems, Mem e f ∧ x = 2 ^ valB n e f + 2 ^ top1 n f) ∨
    x = 2 ^ zB1 n ∨ x = 2 ^ zB2 n

theorem single_even {x : ℕ} (h : Single n Elems Fams Mem x) : x % 2 = 0 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bits_pos (n := n) hn hE hF
  rcases h with rfl | ⟨e, _, rfl⟩ | ⟨f, _, e, _, _, rfl⟩ | rfl | rfl
  · rfl
  · exact even_two_pow (b1 e)
  · have := even_two_pow (b2 e f); have := even_two_pow (b3 f); omega
  · exact even_two_pow b5
  · exact even_two_pow b6

theorem single_ne_top {x : ℕ} (h : Single n Elems Fams Mem x) {f : ℕ} (hf : f ∈ Fams) :
    x ≠ 2 ^ top1 n f ∧ x ≠ 2 ^ top2 n f := by
  have hf' := hF f hf
  have hn0 : 0 < n := by omega
  rcases h with rfl | ⟨e, he, rfl⟩ | ⟨f', hf2, e, he, _, rfl⟩ | rfl | rfl
  · constructor <;> exact (Nat.two_pow_pos _).ne
  · constructor <;> intro h <;> have := pow2_inj h
    · have := pos_inj (hE e he) hn0 (by norm_num) hf' hn0 (by norm_num) this; omega
    · have := pos_inj (hE e he) hn0 (by norm_num) hf' hn0 (by norm_num) this; omega
  · have hv : valB n e f' ≠ top1 n f' := by
      intro h; have := pos_inj (hE e he) (hF f' hf2) (by norm_num) (hF f' hf2) hn0 (by norm_num) h; omega
    exact ⟨two_pow_add_ne hv, two_pow_add_ne hv⟩
  · constructor <;> intro h <;> have := pow2_inj h
    · have := pos_inj hn0 hn0 (by norm_num) hf' hn0 (by norm_num) this; omega
    · have := pos_inj hn0 hn0 (by norm_num) hf' hn0 (by norm_num) this; omega
  · constructor <;> intro h <;> have := pow2_inj h
    · have := pos_inj hn0 hn0 (by norm_num) hf' hn0 (by norm_num) this; omega
    · have := pos_inj hn0 hn0 (by norm_num) hf' hn0 (by norm_num) this; omega

theorem odd_mem {x : ℕ} (hx : x ∈ inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1})) (ho : x % 2 = 1) :
    ∃ f ∈ Fams, x = 1 + 2 ^ top1 n f ∨ x = 1 + 2 ^ top2 n f := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bits_pos (n := n) hn hE hF
  rw [mem_inst] at hx
  rcases hx with rfl | ⟨e, _, rfl⟩ | ⟨f, hf, (⟨y, hy, rfl⟩ | ⟨e, _, _, rfl⟩)⟩ | ⟨f, hf, y, hy, rfl⟩ | rfl | rfl
  · simp at ho
  · have := even_two_pow (b1 e); omega
  · simp at hy
    rcases hy with rfl | rfl
    · have := even_two_pow (b3 f); omega
    · exact ⟨f, hf, Or.inl rfl⟩
  · have := even_two_pow (b2 e f); have := even_two_pow (b3 f); omega
  · simp at hy
    rcases hy with rfl | rfl
    · have := even_two_pow (b4 f); omega
    · exact ⟨f, hf, Or.inr rfl⟩
  · have := even_two_pow b5; omega
  · have := even_two_pow b6; omega

theorem single_block {x y : ℕ} (hx : Single n Elems Fams Mem x)
    (hy : y ∈ inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1})) (h : y >>> 1 = x >>> 1) : y = x := by
  rcases shr1_cases (single_even hn hE hF hx) h with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨f, hf, h2 | h2⟩ := odd_mem hn hE hF hy (by have := single_even hn hE hF hx; omega)
    · exact (single_ne_top hn hE hF hx hf).1 (by omega)
    · exact (single_ne_top hn hE hF hx hf).2 (by omega)

end Decomp

end Proof

namespace Proof

open Finset

theorem dbl_full : dbl ({0, 1} : Finset ℕ) := ⟨0, by simp, 1, by simp, by decide, by decide⟩

section Final

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
include hn hE hF

theorem decomp {S' : Finset ℕ} (hsub : S' ⊆ inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1}))
    (hbc : bc S' 1 = bc (inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1})) 1) :
    ∃ chI chP : ℕ → Finset ℕ, (∀ f, Choice (chI f)) ∧ (∀ f, Choice (chP f)) ∧
      S' = inst n Elems Fams Mem chI chP := by
  classical
  set S0 := inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1})
  have himg : S'.image (· >>> 1) = S0.image (· >>> 1) :=
    eq_of_subset_of_card_le (image_subset_image hsub) (by unfold bc at hbc; omega)
  have hhit : ∀ x ∈ S0, ∃ y ∈ S', y >>> 1 = x >>> 1 := by
    intro x hx
    have : x >>> 1 ∈ S'.image (· >>> 1) := by rw [himg]; exact mem_image_of_mem _ hx
    simpa using this
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bits_pos (n := n) hn hE hF
  let chI : ℕ → Finset ℕ := fun f => if f ∈ Fams then ({0, 1} : Finset ℕ).filter (fun y => y + 2 ^ top1 n f ∈ S') else {0}
  let chP : ℕ → Finset ℕ := fun f => if f ∈ Fams then ({0, 1} : Finset ℕ).filter (fun y => y + 2 ^ top2 n f ∈ S') else {0}
  have hpair : ∀ t, 1 ≤ t → 2 ^ t ∈ S0 → (({0, 1} : Finset ℕ).filter (fun y => y + 2 ^ t ∈ S')).Nonempty := by
    intro t ht hm
    obtain ⟨y, hy, e⟩ := hhit _ hm
    rcases shr1_cases (even_two_pow ht) e with rfl | rfl
    · exact ⟨0, by simp [hy]⟩
    · exact ⟨1, by simp; rw [Nat.add_comm]; exact hy⟩
  have hcI : ∀ f, Choice (chI f) := by
    intro f
    simp only [chI]
    split_ifs with hf
    · refine ⟨hpair _ (b3 f) ?_, filter_subset _ _⟩
      rw [mem_inst]; right; right; left; exact ⟨f, hf, Or.inl ⟨0, by simp, by simp⟩⟩
    · exact choice_zero
  have hcP : ∀ f, Choice (chP f) := by
    intro f
    simp only [chP]
    split_ifs with hf
    · refine ⟨hpair _ (b4 f) ?_, filter_subset _ _⟩
      rw [mem_inst]; right; right; right; left; exact ⟨f, hf, 0, by simp, by simp⟩
    · exact choice_zero
  refine ⟨chI, chP, hcI, hcP, ?_⟩
  ext x
  constructor
  · intro hx
    have hx0 := hsub hx
    rw [mem_inst] at hx0
    rw [mem_inst]
    rcases hx0 with h | h | ⟨f, hf, (⟨y, hy, rfl⟩ | h)⟩ | ⟨f, hf, y, hy, rfl⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Or.inl ⟨f, hf, Or.inl ⟨y, ?_, rfl⟩⟩))
      simp only [chI, if_pos hf, mem_filter]; exact ⟨hy, hx⟩
    · exact Or.inr (Or.inr (Or.inl ⟨f, hf, Or.inr h⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hf, y, ?_, rfl⟩)))
      simp only [chP, if_pos hf, mem_filter]; exact ⟨hy, hx⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · intro hx
    have forced : ∀ z, Single n Elems Fams Mem z → z ∈ S0 → z ∈ S' := by
      intro z hz hz0
      obtain ⟨y, hy, e⟩ := hhit z hz0
      have := single_block hn hE hF hz (hsub hy) e
      rw [← this]; exact hy
    rw [mem_inst] at hx
    rcases hx with h | h | ⟨f, hf, (⟨y, hy, rfl⟩ | h)⟩ | ⟨f, hf, y, hy, rfl⟩ | h | h
    · exact forced x (Or.inl h) (by rw [mem_inst]; exact Or.inl h)
    · exact forced x (Or.inr (Or.inl h)) (by rw [mem_inst]; exact Or.inr (Or.inl h))
    · simp only [chI, if_pos hf, mem_filter] at hy; exact hy.2
    · obtain ⟨e, he, hm, rfl⟩ := h
      exact forced _ (Or.inr (Or.inr (Or.inl ⟨f, hf, e, he, hm, rfl⟩)))
        (by rw [mem_inst]; exact Or.inr (Or.inr (Or.inl ⟨f, hf, Or.inr ⟨e, he, hm, rfl⟩⟩)))
    · simp only [chP, if_pos hf, mem_filter] at hy; exact hy.2
    · exact forced x (Or.inr (Or.inr (Or.inr (Or.inl h)))) (by rw [mem_inst]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact forced x (Or.inr (Or.inr (Or.inr (Or.inr h)))) (by rw [mem_inst]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- The size of the subsets. -/
def kk (Elems Fams : Finset ℕ) (Mem : ℕ → ℕ → Prop) [DecidableRel Mem] : ℕ :=
  3 + Elems.card + (∑ f ∈ Fams, (Elems.filter (fun e => Mem e f)).card) + 3 * Fams.card

theorem main_iff :
    (∃ S' ⊆ inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1}), S'.card = kk Elems Fams Mem ∧
      ((Pw (inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1})) + 1 : ℕ) : ℚ≥0) ≤ δ S') ↔
    ∃ G ⊆ Fams, ∀ e ∈ Elems, (G.filter (fun f => Mem e f)).card = 1 := by
  classical
  set S0 := inst n Elems Fams Mem (fun _ => {0, 1}) (fun _ => {0, 1}) with hS0
  constructor
  · rintro ⟨S', hsub, hcard, hle⟩
    have h3 : 3 ≤ S'.card := by rw [hcard]; unfold kk; omega
    have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
    rw [δ_big h3] at hle
    have hle' : Pw S0 + 1 ≤ Pw S' + (if β S' then 1 else 0) := by exact_mod_cast hle
    have hP := Pw_le_of_subset hsub hne
    obtain ⟨a, ha⟩ := Pw_even S'
    obtain ⟨b, hb⟩ := Pw_even S0
    have hPe : Pw S' = Pw S0 := by split_ifs at hle' <;> omega
    have hβ : β S' = true := by
      by_contra h; rw [if_neg h] at hle'; omega
    obtain ⟨chI, chP, hcI, hcP, rfl⟩ := decomp hn hE hF hsub (bc_eq_of_Pw_eq hsub hne hPe 1 le_rfl)
    rw [β_inst hn hE hF hcI hcP] at hβ
    refine ⟨Fams.filter (fun f => dbl (chI f)), filter_subset _ _, fun e he => ?_⟩
    have := hβ e he
    unfold mcount at this
    rw [filter_filter]
    convert this using 2
    ext f; simp only [mem_filter]; tauto
  · rintro ⟨G, hG, hcov⟩
    let chI : ℕ → Finset ℕ := fun f => if f ∈ G then {0, 1} else {0}
    let chP : ℕ → Finset ℕ := fun f => if f ∈ G then {0} else {0, 1}
    have hcI : ∀ f, Choice (chI f) := fun f => by simp only [chI]; split_ifs; exacts [choice_full, choice_zero]
    have hcP : ∀ f, Choice (chP f) := fun f => by simp only [chP]; split_ifs; exacts [choice_zero, choice_full]
    refine ⟨inst n Elems Fams Mem chI chP, ?_, ?_, ?_⟩
    · intro x hx
      rw [mem_inst] at hx ⊢
      rcases hx with h | h | ⟨f, hf, (⟨y, hy, rfl⟩ | h)⟩ | ⟨f, hf, y, hy, rfl⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨f, hf, Or.inl ⟨y, (hcI f).2 hy, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨f, hf, Or.inr h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hf, y, (hcP f).2 hy, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rw [card_inst hn hE hF hcI hcP]
      unfold kk
      have h3 : ∀ f, (chI f).card + (chP f).card = 3 := by
        intro f; simp only [chI, chP]; split_ifs <;> simp
      have : ∑ f ∈ Fams, ((chI f).card + (Elems.filter (fun e => Mem e f)).card) + ∑ f ∈ Fams, (chP f).card =
          ∑ f ∈ Fams, (Elems.filter (fun e => Mem e f)).card + 3 * Fams.card := by
        rw [← sum_add_distrib]
        rw [sum_congr rfl (fun f _ => show (chI f).card + (Elems.filter (fun e => Mem e f)).card + (chP f).card =
            (Elems.filter (fun e => Mem e f)).card + 3 by have := h3 f; omega)]
        rw [sum_add_distrib]; simp; ring
      omega
    · have hc : 3 ≤ (inst n Elems Fams Mem chI chP).card := by
        rw [card_inst hn hE hF hcI hcP]; omega
      rw [δ_big hc, Pw_inst_eq hn hE hF hcI hcP]
      have hβ : β (inst n Elems Fams Mem chI chP) = true := by
        rw [β_inst hn hE hF hcI hcP]
        intro e he
        unfold mcount
        rw [← hcov e he]
        congr 1
        ext f
        simp only [mem_filter, chI]
        constructor
        · rintro ⟨hf, hm, hd⟩
          by_cases hg : f ∈ G
          · exact ⟨hg, hm⟩
          · rw [if_neg hg] at hd; exact absurd hd (dbl_singleton 0)
        · rintro ⟨hg, hm⟩
          exact ⟨hG hg, hm, by rw [if_pos hg]; exact dbl_full⟩
      rw [if_pos hβ]

end Final

end Proof
