import Proof.Red.Equiv
import Proof.Prune

/-!
# The reduction to hyperflows: correctness, and membership in NP
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem Multiset

open Classical

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### Multiplicities of bag entries -/

theorem bitRank_le' (hwf : Spec.WF q A) {p : A} (hp : Spec.Posn q p) :
    bitRank (Spec.Le q) (Spec.Posn q) p = bitRank (le' (q := q)) (Spec.Posn q) p := by
  unfold bitRank
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hr, hle, hne⟩; exact ⟨hr, Or.inl ⟨hr, hp, hle⟩, hne⟩
  · rintro ⟨hr, hle, hne⟩
    refine ⟨hr, ?_, hne⟩
    rcases hle with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hp h
    · exact absurd hr h

theorem mult_le' (hwf : Spec.WF q A) (e : A) :
    Spec.mult q e = binNum (le' (q := q)) (Spec.Posn q) (Spec.Bit q e) := by
  unfold Spec.mult binNum
  exact finsum_mem_congr rfl fun p hp => by rw [bitRank_le' hwf hp.1]

theorem mult_lt (hwf : Spec.WF q A) (e : A) : Spec.mult q e < 2 ^ Nat.card A := by
  rw [mult_le' hwf]
  refine lt_of_lt_of_le (binNum_lt_two_pow (isLinOrd_le' hwf) _ _ rfl _) ?_
  exact Nat.pow_le_pow_right (by norm_num) (Set.ncard_le_card _)

theorem mult_ne_zero_iff (hwf : Spec.WF q A) (e : A) :
    Spec.mult q e ≠ 0 ↔ ∃ b, Spec.Bit q e b := by
  rw [mult_le' hwf, binNum_ne_zero_iff (isLinOrd_le' hwf)]
  exact ⟨fun ⟨b, _, hb⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨b, (hwf.2.2.1 e b hb).2, hb⟩⟩

theorem mult_eq_iff (hwf : Spec.WF q A) (e e' : A) :
    Spec.mult q e = Spec.mult q e' ↔ ∀ b, Spec.Bit q e b ↔ Spec.Bit q e' b := by
  constructor
  · intro h b
    rw [mult_le' hwf, mult_le' hwf] at h
    by_cases hb : Spec.Posn q b
    · exact binNum_inj_on (isLinOrd_le' hwf) _ _ rfl _ _ h b hb
    · exact ⟨fun h' => absurd (hwf.2.2.1 e b h').2 hb, fun h' => absurd (hwf.2.2.1 e' b h').2 hb⟩
  · intro h
    exact binNum_congr h

/-! ### The guard is necessary -/

theorem exists_ofFn' {ν : A → ℕ} (l : List ℕ) (h : ∀ c ∈ l, ∃ a, ν a = c) {n : ℕ}
    (hn : l.length = n) : ∃ x : Fin n → A, l = List.ofFn (ν ∘ x) := by
  subst hn
  refine ⟨fun i => (h l[i] (List.getElem_mem _)).choose, ?_⟩
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [(h l[i] (List.getElem_mem _)).choose_spec]

theorem guard_of_holds (hwf : Spec.WF q A) (h : Spec.Holds q A) : GuardA q A := by
  obtain ⟨hfor, ν, hν, J, ⟨hdb, htup, hbag⟩, hy⟩ := h
  obtain ⟨hdbT, hlen, htupD, hbagD, hfun, -⟩ := hy
  have hrange : ∀ c, inDom J.db c → ∃ a, ν a = c := by
    rintro c ⟨f, hf, hc⟩
    obtain ⟨P, hP, x, -, rfl⟩ := (hdb f).mp hf
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
    exact ⟨x i, hi⟩
  have hdomA : ∀ a : A, inDom J.db (ν a) → InDomA (q := q) a := by
    rintro a ⟨f, hf, hc⟩
    obtain ⟨P, hP, x, hx, rfl⟩ := (hdb f).mp hf
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
    exact ⟨P, hP, x, i, hx, hν hi⟩
  obtain ⟨t, ht⟩ := exists_ofFn' (ν := ν) J.tuple (fun c hc => hrange c (htupD c hc)) hlen
  refine ⟨hwf, hfor, ⟨t, (htup t).mpr ht, fun s hs => ?_⟩, ?_, ?_⟩
  · have := (htup s).mp hs
    rw [ht] at this
    exact (ofFn_inj_of_inj ν hν this).symm
  · intro t' ht' s
    apply hdomA
    have h1 := (htup t').mp ht'
    apply htupD
    rw [h1]
    exact List.mem_ofFn.mpr ⟨s, rfl⟩
  · intro P hP e c hb
    have hmem : ((⟨P, List.ofFn (ν ∘ c)⟩ : Fact), Spec.mult q e) ∈ J.bag :=
      (hbag _ _).mpr ⟨P, hP, e, c, hb, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := hbagD _ hmem
    refine ⟨?_, (mult_ne_zero_iff hwf e).mp (by simp at h2; omega), fun e' he' b => ?_⟩
    · obtain ⟨P', hP', x', hx', he⟩ := (hdb _).mp h1
      simp only [Fact.mk.injEq] at he
      obtain ⟨rfl, hc⟩ := he
      rw [ofFn_inj_of_inj ν hν hc]
      exact hx'
    · have hmem' : ((⟨P, List.ofFn (ν ∘ c)⟩ : Fact), Spec.mult q e') ∈ J.bag :=
        (hbag _ _).mpr ⟨P, hP, e', c, he', rfl, rfl⟩
      exact (mult_eq_iff hwf e e').mp (hfun _ _ _ hmem hmem') b

/-! ### The concrete instance -/

variable (ν : A → ℕ) (hν : Function.Injective ν)

include hν

theorem db_edb {f : Fact} (hf : f ∈ (instOf (q := q) ν).db) : ¬ idb q.query.prog f.pred := by
  rw [mem_instOf_db] at hf
  obtain ⟨P, hP, c, -, rfl⟩ := hf
  exact hP.2

theorem isYes_iff (hG : GuardA q A) :
    IsYes q (instOf (q := q) ν) ↔ ∃ T : PTree, IsProofTree q.query.prog (instOf (q := q) ν).db T ∧
      T.label = rootFact (q := q) (A := A) ν ∧ ∀ α, T.leaves.count α = muJ (q := q) ν α := by
  have hans := ansTup_spec (q := q) (A := A) hG.2.2.1
  constructor
  · rintro ⟨-, -, -, -, -, T, hT, hl, hc1, hc0⟩
    refine ⟨T, hT, hl, fun α => ?_⟩
    by_cases hex : ∃ k, (α, k) ∈ (instOf (q := q) ν).bag
    · obtain ⟨k, hk⟩ := hex
      rw [muJ_eq ν hν hG hk]
      exact hc1 α k hk
    · rw [muJ, dif_neg hex]
      exact hc0 α (fun k hk => hex ⟨k, hk⟩)
  · rintro ⟨T, hT, hl, hc⟩
    refine ⟨?_, by simp [instOf], ?_, ?_, ?_, T, hT, hl, ?_, ?_⟩
    · intro f hf
      rw [mem_instOf_db] at hf
      obtain ⟨P, hP, c, -, rfl⟩ := hf
      exact ⟨hP, by simp⟩
    · intro c hc
      simp only [instOf, List.mem_ofFn, Function.comp_apply] at hc
      obtain ⟨s, rfl⟩ := hc
      exact (inDom_instOf_iff ν hν).mpr ⟨_, rfl, hG.2.2.2.1 _ hans.1 s⟩
    · rintro ⟨β, k⟩ hk
      obtain ⟨P, hP, e, c, hb, h1, h2⟩ := (mem_instOf_bag ν).mp hk
      simp only at h1 h2
      obtain ⟨hdb, hbit, -⟩ := hG.2.2.2.2 P hP e c hb
      refine ⟨(mem_instOf_db ν).mpr ⟨P, hP, c, hdb, h1⟩, ?_⟩
      rw [h2]
      exact Nat.pos_of_ne_zero ((mult_ne_zero_iff hG.1 e).mpr hbit)
    · intro α k k' hk hk'
      exact bag_fun ν hν hG hk hk'
    · intro α k hk
      rw [hc, muJ_eq ν hν hG hk]
    · intro α hα
      rw [hc, muJ, dif_neg]
      rintro ⟨k, hk⟩
      exact hα k hk

omit hν in
theorem cap_ineq (n E s d : ℕ) (hn : 2 ≤ n) (hd : d = 4 + s + E) :
    4 * (E * n ^ s * 2 ^ n) ≤ 2 ^ (n ^ d) := by
  have h1 : E ≤ 2 ^ E := (Nat.lt_two_pow_self).le
  have h2 : n ^ s ≤ 2 ^ (n * s) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le s
  have h3 : 4 * (E * n ^ s * 2 ^ n) ≤ 2 ^ (2 + E + n * s + n) := by
    calc 4 * (E * n ^ s * 2 ^ n) ≤ 4 * (2 ^ E * 2 ^ (n * s) * 2 ^ n) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
      _ = 2 ^ (2 + E + n * s + n) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
  have h4 : 2 + E + n * s + n ≤ n ^ d := by
    have hd1 : d ≤ 2 ^ (d - 1) := by
      have := Nat.lt_two_pow_self (n := d - 1); omega
    have hnd : n * d ≤ n ^ d := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ, mul_comm (n ^ d') n]
      apply Nat.mul_le_mul_left
      calc d' + 1 ≤ 2 ^ d' := by simpa using hd1
        _ ≤ n ^ d' := Nat.pow_le_pow_left hn d'
    have : n * d = 4 * n + n * s + n * E := by rw [hd]; ring
    nlinarith
  exact h3.trans (Nat.pow_le_pow_right (by norm_num) h4)

omit hν in
theorem edb_arity_le {P : Pred} (h : Spec.IsEdb q P) : P.arity ≤ progSize q := by
  obtain ⟨⟨σ, hσ, hP⟩, hn⟩ := h
  rcases hP with hP | ⟨a, ha, rfl⟩
  · exact absurd ⟨σ, hσ, hP⟩ hn
  · rw [← (q.wf.1 σ hσ).2.2.1 a ha]
    refine le_trans ?_ (rule_size_le hσ)
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : RAtom => a.args.length) ha)
    omega

theorem elv_mem_db {ε : Edge q.query.prog} (hε : EOk q.query.prog (instOf (q := q) ν).db ε)
    {φ : Fact} (hφ : φ ∈ elv q.query.prog ε) : φ ∈ dbSet (q := q) ν := by
  simp only [elv, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hφ
  obtain ⟨a, ⟨ha, hi⟩, rfl⟩ := hφ
  exact (mem_instOf_db ν).mp (hε.2.2 a ha hi)

theorem dbSet_card_le :
    (dbSet_finite (q := q) ν).toFinset.card ≤ (edbL q).length * Nat.card A ^ progSize q := by
  haveI : Fintype A := Fintype.ofFinite A
  let F : Finset Fact := (edbL q).toFinset.biUnion fun P =>
    (Finset.univ : Finset (Fin P.arity → A)).image fun c => (⟨P, List.ofFn (ν ∘ c)⟩ : Fact)
  have hsub : (dbSet_finite (q := q) ν).toFinset ⊆ F := by
    intro f hf
    rw [Set.Finite.mem_toFinset] at hf
    obtain ⟨P, hP, c, -, rfl⟩ := hf
    simp only [F, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨P, mem_edbL.mpr hP, c, rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc (∑ P ∈ (edbL q).toFinset, ((Finset.univ : Finset (Fin P.arity → A)).image
          fun c => (⟨P, List.ofFn (ν ∘ c)⟩ : Fact)).card)
      ≤ ∑ P ∈ (edbL q).toFinset, Nat.card A ^ progSize q := by
        apply Finset.sum_le_sum
        intro P hP
        refine (Finset.card_image_le).trans ?_
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
        exact Nat.pow_le_pow_right Finite.card_pos
          (edb_arity_le (q := q) (mem_edbL.mp (List.mem_toFinset.mp hP)))
    _ = (edbL q).toFinset.card * Nat.card A ^ progSize q := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (edbL q).length * Nat.card A ^ progSize q :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-- **The capacity bound**: the leaves fit in the positions of the interpreted structure. -/
theorem capacity (hG : GuardA q A) (M : Multiset (Edge q.query.prog))
    (hok : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε)
    (hbag : ∀ α, count α (M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact))) =
      muJ (q := q) (A := A) ν α) :
    4 * card (M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact))) ≤
      2 ^ hfW (MA q A) := by
  set X := M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact)) with hXdef
  by_cases hX : X = 0
  · rw [hX]; simp
  have hmu : ∀ α, muJ (q := q) (A := A) ν α < 2 ^ Nat.card A := by
    intro α
    unfold muJ
    split_ifs with hex
    · obtain ⟨P, hP, e, c, -, -, h2⟩ := (mem_instOf_bag ν).mp hex.choose_spec
      simp only at h2
      rw [h2]; exact mult_lt hG.1 e
    · exact Nat.two_pow_pos _
  -- the universe has two elements: an entry and a position
  have hn : 2 ≤ Nat.card A := by
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hX
    have h1 : muJ (q := q) (A := A) ν α ≠ 0 := by
      rw [← hbag]; exact Multiset.count_ne_zero.mpr hα
    unfold muJ at h1
    split_ifs at h1 with hex
    · obtain ⟨P, hP, e, c, -, -, h2⟩ := (mem_instOf_bag ν).mp hex.choose_spec
      simp only at h2
      rw [h2] at h1
      obtain ⟨b, hb⟩ := (mult_ne_zero_iff hG.1 e).mp h1
      obtain ⟨he, hbp⟩ := hG.1.2.2.1 e b hb
      have hne : e ≠ b := by
        intro h; subst h
        exact (hG.1.1 e).2.2.2.2.1 ⟨he, hbp⟩
      haveI : Nontrivial A := ⟨⟨e, b, hne⟩⟩
      exact Finite.one_lt_card
    · exact absurd rfl h1
  have hcard : card X ≤ (dbSet_finite (q := q) ν).toFinset.card * 2 ^ Nat.card A := by
    rw [← Multiset.toFinset_sum_count_eq]
    calc (∑ α ∈ X.toFinset, count α X) = ∑ α ∈ X.toFinset, muJ (q := q) (A := A) ν α :=
          Finset.sum_congr rfl fun α _ => hbag α
      _ ≤ ∑ α ∈ X.toFinset, 2 ^ Nat.card A := Finset.sum_le_sum fun α _ => (hmu α).le
      _ = X.toFinset.card * 2 ^ Nat.card A := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (dbSet_finite (q := q) ν).toFinset.card * 2 ^ Nat.card A := by
          apply Nat.mul_le_mul_right
          apply Finset.card_le_card
          intro α hα
          rw [Multiset.mem_toFinset] at hα
          obtain ⟨ε, hε, hα'⟩ := Multiset.mem_bind.mp hα
          rw [Set.Finite.mem_toFinset]
          exact elv_mem_db ν hν (hok ε hε) (Multiset.mem_coe.mp hα')
  have hdb := dbSet_card_le (q := q) ν hν
  have hW := hfW_ge (q := q) (A := A)
  calc 4 * card X ≤ 4 * ((edbL q).length * Nat.card A ^ progSize q * 2 ^ Nat.card A) := by
        apply Nat.mul_le_mul_left
        exact hcard.trans (Nat.mul_le_mul_right _ hdb)
    _ ≤ 2 ^ (Nat.card A ^ dimq q) := cap_ineq _ _ _ _ hn (by unfold dimq; ring)
    _ ≤ 2 ^ hfW (MA q A) := Nat.pow_le_pow_right (by norm_num) hW

/-- **Proof trees and hyperflows.** -/
theorem tree_iff_hfsem (hG : GuardA q A) :
    (∃ T : PTree, IsProofTree q.query.prog (instOf (q := q) ν).db T ∧
      T.label = rootFact (q := q) (A := A) ν ∧ ∀ α, T.leaves.count α = muJ (q := q) ν α) ↔
    HFSem (MA q A) := by
  have hD : ∀ f ∈ (instOf (q := q) ν).db, ¬ idb q.query.prog f.pred := fun f hf => db_edb ν hν hf
  constructor
  · rintro ⟨T, hT, hl, hc⟩
    obtain ⟨hl', hleaves, hpr, hpt⟩ := prune_spec T
    have hT' := hpt hT
    have hidb : idb q.query.prog (prune T).label.pred := by
      rw [hl', hl]; exact q.wf.2
    obtain ⟨M, hok, hcons, hreach, hlv, hcnt⟩ := multiset_of_tree q.wf.1 hD hT' hidb
    rw [hl', hl] at hcons hreach
    have hbag : ∀ α, count α (M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact)))
        = muJ (q := q) (A := A) ν α := by
      intro α
      rw [hlv, Multiset.coe_count, hleaves, hc]
    refine hfsem_of_M ν hν hG M hok hcons hreach hbag ?_ (capacity ν hν hG M hok hbag)
    intro φ
    rw [hcnt, hlv, Multiset.coe_card]
    exact cntI_le_of_pruned hpr φ
  · intro h
    obtain ⟨M, hok, hcons, hreach, hbag⟩ := M_of_hfsem ν hν hG h
    obtain ⟨T, hT, hl, hlv⟩ := tree_of_multiset q.wf.1 M _ hok hcons hreach
    refine ⟨T, hT, hl, fun α => ?_⟩
    rw [← Multiset.coe_count, hlv, hbag]

end Proof.Red
