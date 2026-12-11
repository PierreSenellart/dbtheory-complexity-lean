import Proof.MemComp3

/-!
# From a yes-instance to a certificate
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

open Classical

variable {q : Param} {A : Type} [(L q).Structure A] [Fintype A] [DecidableEq A] [Nonempty A]
  {ν : A → ℕ} {T : PTree}

theorem filterMap_id_length : ∀ {l : List (Option ℕ)}, (l.filterMap id).length = l.length →
    ∀ x ∈ l, x.isSome
  | [], _, x, hx => by simp at hx
  | none :: l, h, x, hx => by
    exfalso
    have h' : (l.filterMap id).length = l.length + 1 := by simpa using h
    have := List.length_filterMap_le id l
    omega
  | some b :: l, h, x, hx => by
    simp only [List.filterMap_cons, id, List.length_cons, Nat.add_right_cancel_iff] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact filterMap_id_length h x hx

theorem psize_lt_of_mem {S c : PTree} (hc : c ∈ S.children) :
    ProofDC.PTree.psize c < ProofDC.PTree.psize S := by
  obtain ⟨a, cs⟩ := S
  exact ProofDC.PTree.psize_child hc

section Main

variable (hT : PTree.IsUnambiguousProofTree q.query.program (dbR (rbOf q A) ν)
    ⟨q.query.answerPred, (readG (rbOf q A) ν).tuple⟩ T)
  (hν : Function.Injective ν) (hbag : BagSupportEq T (bagR (rbOf q A) ν))
  (hval : ValidInput q.query (readG (rbOf q A) ν))

/-! ## The answer tuple -/

include hval in
theorem tup_unique (j : Fin (ar q q.query.answerPred)) :
    ∃ y : A, (¬ Pos q y ∧ TupS j y) ∧ ∀ y', ¬ Pos q y' → TupS j y' → y' = y := by
  have hall := filterMap_id_length (l := List.ofFn (tupR (rbOf q A) ν)) (by
    have := hval.2.1
    simp only [List.length_ofFn]
    exact this)
  have hj := hall _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  unfold tupR at hj
  simp only at hj
  split_ifs at hj with hcard
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have hmem : ∀ y', y' ∈ (Finset.univ.filter fun y : A => isPosR (rbOf q A) y = false ∧
        rbOf q A (relTup q j) ![y] = true) ↔ (¬ Pos q y' ∧ TupS j y') := by
      intro y'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rbOf_eq_true]
      have : isPosR (rbOf q A) y' = false ↔ ¬ Pos q y' := by rw [← isPosR_iff]; simp
      rw [this]
      rfl
    refine ⟨y, (hmem y).mp (by rw [hy]; exact Finset.mem_singleton_self y), fun y' h1 h2 => ?_⟩
    have := (hmem y').mpr ⟨h1, h2⟩
    rw [hy] at this
    exact Finset.mem_singleton.mp this
  · simp at hj

include hval hν in
theorem tup_dom (j : Fin (ar q q.query.answerPred)) (y : A) (h1 : ¬ Pos q y) (h2 : TupS j y) :
    Dom q y := by
  obtain ⟨t, ht, hu⟩ := tup_unique hval j
  have hyt := hu y h1 h2
  subst hyt
  let tt : Fin (ar q q.query.answerPred) → A := fun j => (tup_unique hval j).choose
  have htt : ∀ j, ¬ Pos q (tt j) ∧ TupS j (tt j) := fun j => (tup_unique hval j).choose_spec.1
  have hut : ∀ j y, ¬ Pos q y → TupS j y → y = tt j := fun j => (tup_unique hval j).choose_spec.2
  have htup := tuple_eq ν tt htt hut
  have hmem : ν (tt j) ∈ (readG (rbOf q A) ν).tuple := by
    rw [htup]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  obtain ⟨y', hy', he⟩ := (mem_dom ν).mp (hval.2.2.1 _ hmem)
  have : y = tt j := hut j y h1 h2
  rw [this, ← hν he]
  exact hy'

/-! ## The bag -/

include hval hν in
theorem bag_fact (E : EI q) (x : Fin (ar q E.1) → A) (hx : ∀ i, ¬ Pos q (x i)) (p : A)
    (hp : Pos q p) (hm : MultS E x p) : FactS E x := by
  have hne : multR (rbOf q A) E.1 E.2 x ≠ 0 := by
    rw [multR_eq']
    apply Nat.pos_iff_ne_zero.mp
    refine lt_of_lt_of_le (Nat.two_pow_pos (rankR (rbOf q A) p)) ?_
    exact Finset.single_le_sum (f := fun p => 2 ^ rankR (rbOf q A) p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, hm⟩)
  have hbagm : (factR ν E.1 x, multR (rbOf q A) E.1 E.2 x) ∈ bagR (rbOf q A) ν :=
    (mem_bagR _ _).mpr ⟨E.1, E.2, x, (constTuple_iff' x).mpr hx, hne, rfl, rfl⟩
  obtain ⟨E', x', -, hf', he'⟩ := (mem_D ν).mp (hval.2.2.2.1 _ hbagm).1
  obtain ⟨e', he''⟩ := E'
  obtain ⟨e, hee⟩ := E
  have hp' : e' = e := congrArg Fact.pred he'
  subst hp'
  obtain ⟨-, rfl⟩ := factR_inj hν he'
  exact hf'

include hν hbag in
theorem leafCount_T_eq (E : EI q) (x : Fin (ar q E.1) → A) (hx : ∀ i, ¬ Pos q (x i)) :
    T.leafCount (factR ν E.1 x) = multR (rbOf q A) E.1 E.2 x := by
  by_cases h0 : multR (rbOf q A) E.1 E.2 x = 0
  · rw [h0]
    by_contra hne
    obtain ⟨k, hk⟩ := hbag.2 _ hne
    obtain ⟨P, hP, x', -, hne', he, rfl⟩ := (mem_bagR _ _).mp hk
    obtain ⟨e, hee⟩ := E
    have hp : P = e := congrArg Fact.pred he
    subst hp
    obtain ⟨-, rfl⟩ := factR_inj hν he
    exact hne' h0
  · exact hbag.1 _ ((mem_bagR _ _).mpr ⟨E.1, E.2, x, (constTuple_iff' x).mpr hx, h0, rfl, rfl⟩)

end Main

end ProofDC.Mem
