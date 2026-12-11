import Proof.MCSCount

/-!
# Hypergraphs given by edge predicates

A hypergraph on the vertices `0, …, n-1` is given by a list of edge predicates `P`. Its masks are
`mask n E`. We pass from Boolean lists to finite sets of vertices, and prove that the *pairing*
of a hypergraph (each vertex `k` becomes `2k`, with a new partner `2k+1` and the hyperedge
`{2k, 2k+1}`) has as many maximal independent sets as the original has independent sets.
-/

namespace MCSProof

open List Finset

theorem if_pos' {c : Prop} [Decidable c] (h : c) {α : Sort*} {t e : α} :
    (if c then t else e) = t := if_pos h

/-- The characteristic mask of an edge predicate. -/
def mask (n : ℕ) (E : ℕ → Bool) : List Bool := (List.range n).map E

/-- The characteristic list of a set of vertices. -/
def mk (n : ℕ) (U : Finset ℕ) : List Bool := (List.range n).map fun i => decide (i ∈ U)

/-- `U` is independent: every hyperedge has a vertex outside `U`. -/
def IndepS (P : List (ℕ → Bool)) (n : ℕ) (U : Finset ℕ) : Prop :=
  ∀ E ∈ P, ∃ i < n, E i = true ∧ i ∉ U

/-- `U` is a maximal independent set. -/
def MaxIndepS (P : List (ℕ → Bool)) (n : ℕ) (U : Finset ℕ) : Prop :=
  IndepS P n U ∧ ∀ i < n, i ∉ U → ¬ IndepS P n (insert i U)

theorem getElem?_mask (n : ℕ) (E : ℕ → Bool) (i : ℕ) :
    (mask n E)[i]? = if i < n then some (E i) else none := by
  simp only [mask, List.getElem?_map]
  split_ifs with h
  · simp [List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem getElem?_mk (n : ℕ) (U : Finset ℕ) (i : ℕ) :
    (mk n U)[i]? = if i < n then some (decide (i ∈ U)) else none := by
  simp only [mk, List.getElem?_map]
  split_ifs with h
  · simp [List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

@[simp] theorem length_mk (n : ℕ) (U : Finset ℕ) : (mk n U).length = n := by simp [mk]

@[simp] theorem length_mask (n : ℕ) (E : ℕ → Bool) : (mask n E).length = n := by simp [mask]

theorem hit_mask_mk (n : ℕ) (E : ℕ → Bool) (U : Finset ℕ) :
    hit (mask n E) (mk n U) = true ↔ ∃ i < n, E i = true ∧ i ∉ U := by
  rw [hit_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [getElem?_mask] at h1
    rw [getElem?_mk] at h2
    split_ifs at h1 h2 with hi
    · simp only [Option.some.injEq, decide_eq_false_iff_not] at h1 h2
      exact ⟨i, hi, h1, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, ?_, ?_⟩
    · rw [getElem?_mask, if_pos' hi, h1]
    · rw [getElem?_mk, if_pos' hi]; simp [h2]

theorem indep_mk_iff (P : List (ℕ → Bool)) (n : ℕ) (U : Finset ℕ) :
    Indep (P.map (mask n)) (mk n U) ↔ IndepS P n U := by
  simp only [Indep, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    hit_mask_mk, IndepS]

theorem mk_set_true (n : ℕ) (U : Finset ℕ) {i : ℕ} (hi : i < n) :
    (mk n U).set i true = mk n (insert i U) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set, getElem?_mk, getElem?_mk]
  simp only [length_mk, Finset.mem_insert]
  by_cases hij : i = j
  · subst hij; simp [hi]
  · simp only [hij, ite_false]
    split_ifs <;> simp [Ne.symm hij]

theorem maxIndep_mk_iff (P : List (ℕ → Bool)) (n : ℕ) (U : Finset ℕ) :
    MaxIndep (P.map (mask n)) (mk n U) ↔ MaxIndepS P n U := by
  unfold MaxIndep MaxIndepS
  rw [indep_mk_iff]
  refine and_congr Iff.rfl ⟨fun h i hi hiU => ?_, fun h i hi => ?_⟩
  · have := h i (by rw [getElem?_mk, if_pos' hi]; simp [hiU])
    rwa [mk_set_true n U hi, indep_mk_iff] at this
  · rw [getElem?_mk] at hi
    split_ifs at hi with hin
    · simp only [Option.some.injEq, decide_eq_false_iff_not] at hi
      rw [mk_set_true n U hin, indep_mk_iff]
      exact h i hin hi

theorem mk_injOn (n : ℕ) : Set.InjOn (mk n) ↑(Finset.range n).powerset := by
  intro U hU V hV h
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    at hU hV
  ext i
  by_cases hi : i < n
  · have := congrArg (fun l => l[i]?) h
    simp only [getElem?_mk, if_pos' hi, Option.some.injEq, decide_eq_decide] at this
    exact this
  · constructor
    · intro hiU; exact absurd (Finset.mem_range.1 (hU hiU)) hi
    · intro hiV; exact absurd (Finset.mem_range.1 (hV hiV)) hi

open Classical in
/-- **From masks to vertex sets.** -/
theorem ncard_maxIndep_eq (P : List (ℕ → Bool)) (n : ℕ) :
    {u : List Bool | u.length = n ∧ MaxIndep (P.map (mask n)) u}.ncard =
      ((Finset.range n).powerset.filter (MaxIndepS P n)).card := by
  have : {u : List Bool | u.length = n ∧ MaxIndep (P.map (mask n)) u} =
      mk n '' ↑((Finset.range n).powerset.filter (MaxIndepS P n)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_powerset, Set.mem_image]
    constructor
    · rintro ⟨hu, hmax⟩
      have hU : mk n ((Finset.range n).filter fun i => u.getD i false = true) = u := by
        apply List.ext_getElem?
        intro j
        rw [getElem?_mk]
        split_ifs with hj
        · rw [List.getElem?_eq_getElem (by omega)]
          simp [Finset.mem_filter, hj, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show j < u.length by omega)]
        · rw [List.getElem?_eq_none (by omega)]
      refine ⟨_, ⟨Finset.filter_subset _ _, ?_⟩, hU⟩
      rw [← maxIndep_mk_iff, hU]
      exact hmax
    · rintro ⟨U, ⟨-, hU⟩, rfl⟩
      exact ⟨length_mk n U, (maxIndep_mk_iff P n U).2 hU⟩
  rw [this, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  exact (mk_injOn n).mono (by
    intro U hU
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hU
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    exact hU.1)

/-! ### Pairing -/

/-- The copy of a hyperedge on the even vertices. -/
def liftE (E : ℕ → Bool) : ℕ → Bool := fun p => p % 2 == 0 && E (p / 2)

/-- The hyperedge `{2k, 2k+1}`. -/
def pairH (k : ℕ) : ℕ → Bool := fun p => p / 2 == k

/-- The pairing of the hypergraph `P` on `nK` vertices. -/
def PH (P : List (ℕ → Bool)) (nK : ℕ) : List (ℕ → Bool) :=
  P.map liftE ++ (List.range nK).map pairH

/-- The maximal independent set of the pairing that corresponds to `V`. -/
def lift (nK : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (Finset.range (2 * nK)).filter fun p => if p % 2 = 0 then p / 2 ∈ V else p / 2 ∉ V

/-- The even part of a vertex set of the pairing. -/
def evens (nK : ℕ) (U : Finset ℕ) : Finset ℕ := (Finset.range nK).filter fun k => 2 * k ∈ U

theorem mem_lift {nK : ℕ} {V : Finset ℕ} {p : ℕ} :
    p ∈ lift nK V ↔ p < 2 * nK ∧ (if p % 2 = 0 then p / 2 ∈ V else p / 2 ∉ V) := by
  simp [lift]

theorem indep_pair {P : List (ℕ → Bool)} {nK : ℕ} {U : Finset ℕ} (hU : IndepS (PH P nK) (2 * nK) U)
    {k : ℕ} (hk : k < nK) : ¬ (2 * k ∈ U ∧ 2 * k + 1 ∈ U) := by
  rintro ⟨h1, h2⟩
  obtain ⟨p, hp, hE, hpU⟩ := hU (pairH k) (List.mem_append_right _ (List.mem_map.2
    ⟨k, List.mem_range.2 hk, rfl⟩))
  simp only [pairH, beq_iff_eq] at hE
  have : p = 2 * k ∨ p = 2 * k + 1 := by omega
  rcases this with rfl | rfl <;> contradiction

theorem maxIndep_pair {P : List (ℕ → Bool)} {nK : ℕ} {U : Finset ℕ}
    (hU : MaxIndepS (PH P nK) (2 * nK) U) {k : ℕ} (hk : k < nK) :
    2 * k ∈ U ↔ 2 * k + 1 ∉ U := by
  refine ⟨fun h1 h2 => indep_pair hU.1 hk ⟨h1, h2⟩, fun h2 => ?_⟩
  by_contra h1
  apply hU.2 (2 * k + 1) (by omega) h2
  intro E hE
  obtain ⟨p, hp, hEp, hpU⟩ := hU.1 E hE
  by_cases hpk : p = 2 * k + 1
  · subst hpk
    simp only [PH, List.mem_append, List.mem_map, List.mem_range] at hE
    rcases hE with ⟨E', -, rfl⟩ | ⟨k', hk', rfl⟩
    · simp [liftE] at hEp
    · simp only [pairH, beq_iff_eq] at hEp
      refine ⟨2 * k, by omega, by simp [pairH]; omega, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, h1⟩
  · exact ⟨p, hp, hEp, by simp [hpk, hpU]⟩

open Classical in
/-- **Pairing**: the maximal independent sets of the pairing correspond to the independent sets
of the original hypergraph. -/
theorem card_maxIndep_PH (P : List (ℕ → Bool)) (nK : ℕ) :
    ((Finset.range (2 * nK)).powerset.filter (MaxIndepS (PH P nK) (2 * nK))).card =
      ((Finset.range nK).powerset.filter (IndepS P nK)).card := by
  refine Finset.card_nbij' (evens nK) (lift nK) ?_ ?_ ?_ ?_
  · -- `evens` maps maximal independent sets to independent sets
    intro U hU
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hU ⊢
    refine ⟨Finset.filter_subset _ _, fun E hE => ?_⟩
    obtain ⟨p, hp, hEp, hpU⟩ := hU.2.1 (liftE E) (List.mem_append_left _ (List.mem_map.2 ⟨E, hE, rfl⟩))
    simp only [liftE, Bool.and_eq_true, beq_iff_eq] at hEp
    refine ⟨p / 2, by omega, hEp.2, ?_⟩
    simp only [evens, Finset.mem_filter, Finset.mem_range, not_and]
    intro _
    rwa [show 2 * (p / 2) = p by omega]
  · -- `lift` maps independent sets to maximal independent sets
    intro V hV
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hV ⊢
    refine ⟨fun p hp => by simp [mem_lift] at hp; simp; omega, ?_, ?_⟩
    · intro E hE
      simp only [PH, List.mem_append, List.mem_map, List.mem_range] at hE
      rcases hE with ⟨E', hE', rfl⟩ | ⟨k, hk, rfl⟩
      · obtain ⟨k, hk, hE'k, hkV⟩ := hV.2 E' hE'
        refine ⟨2 * k, by omega, by simp [liftE]; simpa using hE'k, ?_⟩
        rw [mem_lift]; simp [hkV]
      · by_cases hkV : k ∈ V
        · refine ⟨2 * k + 1, by omega, by simp [pairH]; omega, ?_⟩
          rw [mem_lift]
          have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          simp [h1, h2, hkV]
        · refine ⟨2 * k, by omega, by simp [pairH], ?_⟩
          rw [mem_lift]; simp [hkV]
    · intro p hp hpU hind
      obtain ⟨q, hq, hEq, hqU⟩ := hind (pairH (p / 2))
        (List.mem_append_right _ (List.mem_map.2 ⟨p / 2, List.mem_range.2 (by omega), rfl⟩))
      simp only [pairH, beq_iff_eq] at hEq
      simp only [Finset.mem_insert, not_or] at hqU
      apply hqU.2
      rw [mem_lift] at hpU ⊢
      refine ⟨by omega, ?_⟩
      have hq' : q / 2 = p / 2 := hEq
      have hpq : q % 2 ≠ p % 2 := by
        intro h; apply hqU.1; omega
      rw [hq']
      simp only [hp, true_and] at hpU
      split_ifs at hpU ⊢ with h1 h2 h2 <;> first | omega | simp_all
  · -- left inverse
    intro U hU
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hU
    ext p
    rw [mem_lift]
    simp only [evens, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, h⟩
      split_ifs at h with h2
      · rw [show 2 * (p / 2) = p by omega] at h; exact h.2
      · simp only [not_and] at h
        have := h (by omega)
        have hk := (maxIndep_pair hU.2 (k := p / 2) (by omega)).not.1 (by simpa using this)
        rw [show 2 * (p / 2) + 1 = p by omega] at hk
        simpa using hk
    · intro hpU
      have hp := Finset.mem_range.1 (hU.1 hpU)
      refine ⟨hp, ?_⟩
      split_ifs with h2
      · exact ⟨by omega, by rwa [show 2 * (p / 2) = p by omega]⟩
      · simp only [not_and]
        intro _ h
        have := (maxIndep_pair hU.2 (k := p / 2) (by omega)).1 h
        rw [show 2 * (p / 2) + 1 = p by omega] at this
        exact this hpU
  · -- right inverse
    intro V hV
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hV
    ext k
    simp only [evens, Finset.mem_filter, Finset.mem_range, mem_lift]
    constructor
    · rintro ⟨hk, -, h⟩
      simpa using h
    · intro hkV
      have hk := Finset.mem_range.1 (hV.1 hkV)
      exact ⟨hk, by omega, by simpa using hkV⟩

end MCSProof
