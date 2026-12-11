import Proof.Complete
import Proof.Poly

/-! # Length bounds for certificates -/

open Problem Turing.MultiTapeTM

namespace Proof.Mem

theorem le_of_mem_sum {β : Type} {l : List β} {a : β} (ha : a ∈ l) (f : β → ℕ) :
    f a ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩)

theorem db_le (I : Instance) :
    (encList Spec.encFact I.db).length ≤ (Spec.enc I).length := by
  rw [Spec.length_enc]; omega

theorem bag_le (I : Instance) :
    (encList Spec.encBagEntry I.bag).length ≤ (Spec.enc I).length := by
  rw [Spec.length_enc]; omega

theorem encFact_le {I : Instance} {f : Fact} (hf : f ∈ I.db) :
    (Spec.encFact f).length ≤ (Spec.enc I).length := by
  refine le_trans ?_ (db_le I)
  rw [length_encList]
  have := le_of_mem_sum hf (fun a => 2 * (Spec.encFact a).length + 1)
  omega

theorem args_le (f : Fact) : (encList encNat f.args).length ≤ (Spec.encFact f).length := by
  rw [Spec.length_encFact]; omega

theorem size_le_of_mem_db {I : Instance} {f : Fact} (hf : f ∈ I.db) {c : ℕ} (hc : c ∈ f.args) :
    Nat.size c ≤ (Spec.enc I).length := by
  refine le_trans ?_ ((args_le f).trans (encFact_le hf))
  rw [length_encList, ← Spec.length_encNat]
  have := le_of_mem_sum hc (fun a => 2 * (encNat a).length + 1)
  omega

theorem size_le_of_inDom {I : Instance} {c : ℕ} (hc : inDom I.db c) :
    Nat.size c ≤ (Spec.enc I).length := by
  obtain ⟨f, hf, hc⟩ := hc
  exact size_le_of_mem_db hf hc

theorem flatMap_args_le (I : Instance) :
    (I.db.flatMap (·.args)).length ≤ (Spec.enc I).length := by
  refine le_trans ?_ (db_le I)
  rw [List.length_flatMap, length_encList]
  refine List.sum_le_sum fun f _ => ?_
  have h1 := length_le_length_encList encNat f.args
  have h2 := args_le f
  omega

theorem db_length_le (I : Instance) : I.db.length ≤ (Spec.enc I).length :=
  (length_le_length_encList _ _).trans (db_le I)

theorem bag_length_le (I : Instance) : I.bag.length ≤ (Spec.enc I).length :=
  (length_le_length_encList _ _).trans (bag_le I)

theorem size_bag_le {I : Instance} {q : Fact × ℕ} (hq : q ∈ I.bag) :
    Nat.size q.2 ≤ (Spec.enc I).length := by
  refine le_trans ?_ (bag_le I)
  rw [length_encList]
  have := le_of_mem_sum hq (fun a => 2 * (Spec.encBagEntry a).length + 1)
  have h2 := Spec.length_encBagEntry q
  rw [Spec.length_encNat] at h2
  omega

theorem bagSum_le (I : Instance) :
    (I.bag.map Prod.snd).sum ≤ 2 ^ (2 * (Spec.enc I).length) := by
  set n := (Spec.enc I).length
  have h1 : (I.bag.map Prod.snd).sum ≤ I.bag.length * 2 ^ n := by
    have := List.sum_le_length_nsmul (I.bag.map Prod.snd) (2 ^ n) (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact (Nat.lt_size_self q.2).le.trans (Nat.pow_le_pow_right (by norm_num) (size_bag_le hq)))
    simpa using this
  have h2 : I.bag.length * 2 ^ n ≤ 2 ^ n * 2 ^ n :=
    Nat.mul_le_mul_right _ ((bag_length_le I).trans Nat.lt_two_pow_self.le)
  rw [two_mul, pow_add]
  exact h1.trans h2

theorem card_domS_le (I : Instance) : (domS I.db).card ≤ (Spec.enc I).length :=
  (List.toFinset_card_le _).trans (flatMap_args_le I)

theorem card_keys_le (P : Program) (I : Instance) :
    (keys P I.db).card ≤ P.length * ((Spec.enc I).length + 1) ^ (maxVar P + 1) := by
  rw [keys, Finset.card_product, Finset.card_range]
  refine Nat.mul_le_mul_left _ ((card_listsOver _ _).trans (Nat.pow_le_pow_left ?_ _))
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_domS_le I))

theorem card_labels_le (P : Program) (I : Instance) :
    (labels P I.db).card ≤
      P.length * ((Spec.enc I).length + 1) ^ (maxVar P + 1) + (Spec.enc I).length := by
  rw [labels]
  refine (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans
    (card_keys_le P I)) ((List.toFinset_card_le _).trans (db_length_le I)))

theorem le_two_pow_mul (n k : ℕ) (hk : 1 ≤ k) : n ≤ 2 ^ (n * k) :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right n hk))

theorem succ_pow_le (n V : ℕ) : (n + 1) ^ (V + 1) ≤ 2 ^ (n * (V + 1)) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _

theorem cnt_size_le {m V n Nb lab cnt : ℕ} (hNb : Nb ≤ 2 ^ (2 * n))
    (hlab : lab ≤ m * (n + 1) ^ (V + 1) + n) (hcnt : cnt ≤ Nb * (lab * (Nb + 1) + 1)) :
    Nat.size cnt ≤ n * (V + 5) + m + 4 := by
  have hm : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have h1 : lab ≤ 2 ^ (m + 1 + n * (V + 1)) := by
    have a := Nat.mul_le_mul hm (succ_pow_le n V)
    have b := le_two_pow_mul n (V + 1) (by omega)
    have c : 2 ^ (n * (V + 1)) ≤ 2 ^ m * 2 ^ (n * (V + 1)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    calc lab ≤ 2 ^ m * 2 ^ (n * (V + 1)) + 2 ^ m * 2 ^ (n * (V + 1)) := by omega
      _ = 2 ^ (m + 1 + n * (V + 1)) := by rw [pow_add, pow_add, pow_one]; ring
  have h2 : lab * (Nb + 1) + 1 ≤ 2 ^ (m + 2 + n * (V + 1)) * 2 ^ (2 * n + 1) := by
    have a : lab + 1 ≤ 2 ^ (m + 2 + n * (V + 1)) := by
      have : 2 ^ (m + 2 + n * (V + 1)) = 2 * 2 ^ (m + 1 + n * (V + 1)) := by
        rw [show m + 2 + n * (V + 1) = (m + 1 + n * (V + 1)) + 1 by ring, pow_succ]; ring
      have := Nat.one_le_two_pow (n := m + 1 + n * (V + 1))
      omega
    have b : Nb + 1 ≤ 2 ^ (2 * n + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 * n); omega
    calc lab * (Nb + 1) + 1 ≤ (lab + 1) * (Nb + 1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul a b
  have h3 : cnt ≤ 2 ^ (n * (V + 5) + m + 3) := by
    calc cnt ≤ Nb * (lab * (Nb + 1) + 1) := hcnt
      _ ≤ 2 ^ (2 * n) * (2 ^ (m + 2 + n * (V + 1)) * 2 ^ (2 * n + 1)) := Nat.mul_le_mul hNb h2
      _ = 2 ^ (n * (V + 5) + m + 3) := by rw [← pow_add, ← pow_add]; congr 1; ring
  rw [Nat.size_le]
  calc cnt ≤ 2 ^ (n * (V + 5) + m + 3) := h3
    _ < 2 ^ (n * (V + 5) + m + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem size_le_self (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

theorem entry_length_le {m V n : ℕ} {c : Entry} (h1 : c.1 < m) (h2 : c.2.1.length = V + 1)
    (h3 : ∀ v ∈ c.2.1, Nat.size v ≤ n) (h4 : Nat.size c.2.2 ≤ n * (V + 5) + m + 4) :
    (encEntry c).length ≤ (3 * m + 6 * V + 20) * (n + 1) := by
  have hl : (encEntry c).length = 2 * Nat.size c.1 + 1 +
      (2 * (encList encNat c.2.1).length + 1 + Nat.size c.2.2) := by
    simp only [encEntry, length_encPair, Spec.length_encNat]
  have hs : (encList encNat c.2.1).length ≤ (V + 1) * (2 * n + 1) := by
    rw [length_encList, ← h2]
    have := List.sum_le_length_nsmul (c.2.1.map fun a => 2 * (encNat a).length + 1) (2 * n + 1)
      (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
        rw [Spec.length_encNat]; have := h3 v hv; omega)
    simpa using this
  have h0 := size_le_self c.1
  rw [hl]
  nlinarith

end Proof.Mem
