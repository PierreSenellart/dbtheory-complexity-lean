import Proof.Red.Val

/-!
# Multisets of hyperedges and hyperflows on the interpreted structure
-/

set_option linter.unusedSectionVars false

namespace Proof

/-- Reachability in at most `k` steps. -/
def ReachIn {V E : Type} (src : E → V) (tg : E → List V) (ρ : Multiset V) (M : Multiset E) :
    ℕ → V → Prop
  | 0, v => v ∈ ρ
  | k + 1, v => ReachIn src tg ρ M k v ∨ ∃ e ∈ M, ReachIn src tg ρ M k (src e) ∧ v ∈ tg e

theorem reach_iff_reachIn {V E : Type} {src : E → V} {tg : E → List V} {ρ : Multiset V}
    {M : Multiset E} {v : V} : Reach src tg ρ M v ↔ ∃ k, ReachIn src tg ρ M k v := by
  constructor
  · intro h
    induction h with
    | base hv => exact ⟨0, hv⟩
    | step _ he hv ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, Or.inr ⟨_, he, hk, hv⟩⟩
  · rintro ⟨k, hk⟩
    induction k generalizing v with
    | zero => exact .base hk
    | succ k ih =>
      rcases hk with hk | ⟨e, he, hk, hv⟩
      · exact ih hk
      · exact .step (ih hk) he hv

end Proof

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem Multiset

open Classical

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [LinearOrder A] [Finite A] [Nonempty A]
variable (ν : A → ℕ)

/-- Intensional facts represented by points. -/
def IRepr (φ : Fact) : Prop := Repr ν φ ∧ φ.pred ∈ idbL q

/-- Extensional facts represented by points. -/
def ERepr (φ : Fact) : Prop := Repr ν φ ∧ φ.pred ∈ edbL q

variable (hν : Function.Injective ν)

include hν

theorem nPt_inj {φ ψ : Fact} (hφ : IRepr (q := q) ν φ) (hψ : IRepr (q := q) ν ψ)
    (h : nPt (q := q) (A := A) ν φ = nPt ν ψ) : φ = ψ :=
  nodePt_inj ν hν hφ.1 hψ.1 hφ.2 hψ.2 h

theorem fPt_inj {φ ψ : Fact} (hφ : ERepr (q := q) ν φ) (hψ : ERepr (q := q) ν ψ)
    (h : fPt (q := q) (A := A) ν φ = fPt ν ψ) : φ = ψ :=
  factPt_inj ν hν hφ.1 hψ.1 hφ.2 hψ.2 h

theorem inst_repr {ε : Edge q.query.prog} (hε : EOk q.query.prog (instOf (q := q) ν).db ε)
    {a : RAtom} (ha : a = (ruleOf ε.1).head ∨ a ∈ (ruleOf ε.1).body) :
    Repr ν (a.inst ε.h) := by
  have hσ : ruleOf ε.1 ∈ q.query.prog := List.get_mem _ ε.1
  refine ⟨?_, ?_⟩
  · simp only [RAtom.inst, List.length_map]
    rcases ha with rfl | ha
    · exact (q.wf.1 _ hσ).2.1
    · exact (q.wf.1 _ hσ).2.2.1 a ha
  · intro c hc
    simp only [RAtom.inst, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    have hxv : x ∈ varsOf ε.rule := by
      rcases ha with rfl | ha
      · exact mem_varsOf_head hx
      · exact mem_varsOf_body ha hx
    exact range_of_ok ν hν hε _ (hOf_mem hε.1 hxv)

theorem esrc_irepr {ε : Edge q.query.prog} (hε : EOk q.query.prog (instOf (q := q) ν).db ε) :
    IRepr (q := q) ν (esrc q.query.prog ε) :=
  ⟨inst_repr ν hν hε (Or.inl rfl), head_mem_idbL ε.1⟩

theorem etg_irepr {ε : Edge q.query.prog} (hε : EOk q.query.prog (instOf (q := q) ν).db ε)
    {φ : Fact} (hφ : φ ∈ etg q.query.prog ε) : IRepr (q := q) ν φ := by
  simp only [etg, List.mem_map, List.mem_filter, decide_eq_true_eq] at hφ
  obtain ⟨a, ⟨ha, hi⟩, rfl⟩ := hφ
  exact ⟨inst_repr ν hν hε (Or.inr ha), mem_idbL.mpr hi⟩

theorem elv_erepr {ε : Edge q.query.prog} (hε : EOk q.query.prog (instOf (q := q) ν).db ε)
    {φ : Fact} (hφ : φ ∈ elv q.query.prog ε) : ERepr (q := q) ν φ := by
  simp only [elv, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hφ
  obtain ⟨a, ⟨ha, hi⟩, rfl⟩ := hφ
  have hσ : ruleOf ε.1 ∈ q.query.prog := List.get_mem _ ε.1
  exact ⟨inst_repr ν hν hε (Or.inr ha),
    mem_edbL.mpr ⟨⟨ruleOf ε.1, hσ, Or.inr ⟨a, ha, rfl⟩⟩, hi⟩⟩

theorem rootFact_irepr (hG : GuardA q A) : IRepr (q := q) ν (rootFact (q := q) (A := A) ν) := by
  refine ⟨⟨by simp [rootFact, instOf], fun c hc => ?_⟩, mem_idbL.mpr q.wf.2⟩
  simp only [rootFact, instOf, List.mem_ofFn, Function.comp_apply] at hc
  obtain ⟨s, rfl⟩ := hc
  exact ⟨_, rfl⟩

/-- Filtering by the point of a fact counts that fact. -/
theorem card_filter_nPt (X : Multiset Fact) (hX : ∀ φ ∈ X, IRepr (q := q) ν φ) (φ₀ : Fact)
    (h₀ : IRepr (q := q) ν φ₀) :
    card (X.filter (fun φ => nPt (q := q) (A := A) ν φ = nPt ν φ₀)) = count φ₀ X := by
  rw [Multiset.count_eq_card_filter_eq]
  congr 1
  apply Multiset.filter_congr
  intro φ hφ
  exact ⟨fun h => (nPt_inj ν hν (hX φ hφ) h₀ h).symm, fun h => by rw [h]⟩

theorem card_filter_fPt (X : Multiset Fact) (hX : ∀ φ ∈ X, ERepr (q := q) ν φ) (φ₀ : Fact)
    (h₀ : ERepr (q := q) ν φ₀) :
    card (X.filter (fun φ => fPt (q := q) (A := A) ν φ = fPt ν φ₀)) = count φ₀ X := by
  rw [Multiset.count_eq_card_filter_eq]
  congr 1
  apply Multiset.filter_congr
  intro φ hφ
  exact ⟨fun h => (fPt_inj ν hν (hX φ hφ) h₀ h).symm, fun h => by rw [h]⟩

theorem card_filter_zero {X : Multiset Fact} {g : Fact → MA q A} {v : MA q A}
    (h : ∀ φ ∈ X, g φ ≠ v) : card (X.filter (fun φ => g φ = v)) = 0 := by
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  exact h

/-! ### The multiplicities of the points -/

theorem count_ePt (M : Multiset (Edge q.query.prog))
    (hM : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) :
    count (ePt (A := A) ν ε) (M.map (ePt ν)) = count ε M := by
  rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
  congr 1
  apply Multiset.filter_congr
  intro ε' hε'
  exact ⟨fun h => edgePt_inj ν hν hε (hM ε' hε') h, fun h => by rw [h]⟩

theorem count_portsOf {ε ε' : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε)
    (hε' : EOk q.query.prog (instOf (q := q) ν).db ε') {j : Fin (bodyBound q)}
    (hj : j.val < (ruleOf ε.1).body.length) :
    (portsOf (A := A) ν ε').count (pPt ν ε j) = if ε = ε' then 1 else 0 := by
  have hnd : (portsOf (A := A) ν ε').Nodup := by
    unfold portsOf
    refine List.Nodup.map (fun j₁ j₂ h => ?_) (List.nodup_finRange _)
    have := (portPt_inj ν hν hε' hε' h).2
    exact Fin.ext (by simpa [castJ] using congrArg Fin.val this)
  by_cases he : ε = ε'
  · subst he
    rw [if_pos rfl]
    apply List.count_eq_one_of_mem hnd
    unfold portsOf
    refine List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
    rfl
  · rw [if_neg he, List.count_eq_zero]
    intro hmem
    obtain ⟨j', hj'⟩ := mem_portsOf ν hmem
    exact he (portPt_inj ν hν hε hε' hj').1

theorem count_pPt (M : Multiset (Edge q.query.prog))
    (hM : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) {j : Fin (bodyBound q)}
    (hj : j.val < (ruleOf ε.1).body.length) :
    count (pPt (A := A) ν ε j) (Mports ν M) = count ε M := by
  unfold Mports
  rw [Multiset.count_bind]
  rw [Multiset.map_congr rfl (fun ε' hε' => by
    show count (pPt ν ε j) (portsOf ν ε' : Multiset (MA q A)) = if ε = ε' then 1 else 0
    rw [Multiset.coe_count, count_portsOf ν hν hε (hM ε' hε') hj])]
  clear hM
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : ε = a <;> simp [h, add_comm]

omit hν in
theorem count_le_count_map {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (s : Multiset X) (a : X) : count a s ≤ count (f a) (s.map f) := by
  rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro x hx
  rw [hx]

omit hν in
theorem mem_portsOf' {ε : Edge q.query.prog} {x : MA q A} (h : x ∈ portsOf ν ε) :
    ∃ j : Fin (ruleOf ε.1).body.length, x = pPt ν ε (castJ j) := by
  obtain ⟨j, -, hj⟩ := List.mem_map.mp h
  exact ⟨j, hj.symm⟩

theorem nM_ePt (M : Multiset (Edge q.query.prog))
    (hM : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) : nM ν M (ePt (A := A) ν ε) = count ε M := by
  have h1 : count (ePt (A := A) ν ε) (Mports ν M) = 0 :=
    count_Mports_of_tag (ν := ν) (hx := fun i j h => by simp [ePt, edgePt] at h)
  have h2 : ePt (A := A) ν ε ≠ rPt A := by
    intro h; have := congrArg Prod.fst h; simp [ePt, edgePt, rPt, rootPt] at this
  simp only [nM, h1, h2, if_false, add_zero]
  exact count_ePt ν hν M hM hε

theorem nM_pPt (M : Multiset (Edge q.query.prog))
    (hM : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) {j : Fin (bodyBound q)}
    (hj : j.val < (ruleOf ε.1).body.length) : nM ν M (pPt (A := A) ν ε j) = count ε M := by
  have h0 : count (pPt (A := A) ν ε j) (M.map (ePt ν)) = 0 :=
    count_edges_of_tag (ν := ν) (hx := fun i h => by simp [pPt, portPt] at h)
  simp only [nM, h0, zero_add, pPt_ne_rPt ν hν ε j, if_false, add_zero]
  exact count_pPt ν hν M hM hε hj

theorem nM_rPt (M : Multiset (Edge q.query.prog)) : nM ν M (rPt A) = 1 := by
  have h0 : count (rPt A) (M.map (ePt (q := q) ν)) = 0 :=
    count_edges_of_tag (ν := ν) (hx := fun i h => by simp [rPt, rootPt] at h)
  have h1 : count (rPt (q := q) A) (Mports ν M) = 0 :=
    count_Mports_of_tag (ν := ν) (hx := fun i j h => by simp [rPt, rootPt] at h)
  simp [nM, h0, h1]

/-- **From multisets of hyperedges to hyperflows.** -/
theorem hfsem_of_M (hG : GuardA q A) (M : Multiset (Edge q.query.prog))
    (hok : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε)
    (hcons : M.map (esrc q.query.prog) =
      {rootFact (q := q) (A := A) ν} + M.bind (fun ε => ((etg q.query.prog ε : List Fact) : Multiset Fact)))
    (hreach : ∀ ε ∈ M, Reach (esrc q.query.prog) (etg q.query.prog) {rootFact (q := q) (A := A) ν} M
      (esrc q.query.prog ε))
    (hbag : ∀ α, count α (M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact))) =
      muJ (q := q) (A := A) ν α)
    (hbound : ∀ φ, count φ (M.map (esrc q.query.prog)) + 2 ≤
      4 * card (M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact))))
    (hcap : 4 * card (M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact))) ≤
      2 ^ hfW (MA q A)) :
    HFSem (MA q A) := by
  set L := card (M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact))) with hL
  set r := rootFact (q := q) (A := A) ν
  have hrr : IRepr (q := q) ν r := rootFact_irepr ν hν hG
  have hedge : ∀ ε ∈ M, count ε M + 2 ≤ 4 * L := fun ε hε =>
    le_trans (Nat.add_le_add_right (count_le_count_map _ M ε) 2) (hbound _)
  have hL1 : 1 ≤ L := by have := hbound r; omega
  -- the strict order witnessing reachability
  let rk : Fact → ℕ := fun φ =>
    if h : ∃ k, ReachIn (esrc q.query.prog) (etg q.query.prog) {r} M k φ then Nat.find h else 0
  let prec : MA q A → MA q A → Prop := fun u v => ∃ φ ψ, IRepr (q := q) ν φ ∧
    IRepr (q := q) ν ψ ∧ u = nPt ν φ ∧ v = nPt ν ψ ∧ rk φ < rk ψ
  refine ⟨isLinOrd_hfOrd hG.1, ⟨rPt A, (one_iff ν hν hG _).mpr rfl⟩, nM ν M, prec,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the multiplicities fit
    intro x
    suffices nM ν M x + 1 ≤ 4 * L by
      have := Nat.lt_pow_self (n := hfW (MA q A)) (by norm_num : 1 < 2)
      omega
    by_cases h1 : x ∈ M.map (ePt ν)
    · obtain ⟨ε, hε, rfl⟩ := Multiset.mem_map.mp h1
      rw [nM_ePt ν hν M hok (hok ε hε)]
      have := hedge ε hε; omega
    by_cases h2 : x ∈ Mports ν M
    · unfold Mports at h2
      obtain ⟨ε, hε, hx⟩ := Multiset.mem_bind.mp h2
      obtain ⟨j, rfl⟩ := mem_portsOf' ν (Multiset.mem_coe.mp hx)
      rw [nM_pPt ν hν M hok (hok ε hε) j.2]
      have := hedge ε hε; omega
    have h0 : count x (M.map (ePt ν)) = 0 := Multiset.count_eq_zero.mpr h1
    have h0' : count x (Mports ν M) = 0 := Multiset.count_eq_zero.mpr h2
    have : nM ν M x ≤ 1 := by
      simp only [nM, h0, h0', zero_add]; split <;> omega
    omega
  · intro p hp
    rw [(one_iff ν hν hG p).mp hp]
    exact nM_rPt ν hν M
  · intro p e hpe
    obtain ⟨ε, j, hε, hj, hp, he⟩ := (pe_iff ν hν p e).mp hpe
    have hp' : p = pPt ν ε j := hp
    have he' : e = ePt ν ε := he
    rw [hp', he', nM_pPt ν hν M hok hε hj, nM_ePt ν hν M hok hε]
  · intro v
    rw [sum_src ν hν M hok v, sum_pt ν hν hG M hok v, hcons]
  · intro v
    rw [sum_pt ν hν hG M hok v, ← hcons]
    by_cases hv : ∃ φ ∈ M.map (esrc q.query.prog), nPt (A := A) ν φ = v
    · obtain ⟨φ, hφ, rfl⟩ := hv
      have hX : ∀ ψ ∈ M.map (esrc q.query.prog), IRepr (q := q) ν ψ := by
        intro ψ hψ
        obtain ⟨ε, hε, rfl⟩ := Multiset.mem_map.mp hψ
        exact esrc_irepr ν hν (hok ε hε)
      rw [card_filter_nPt ν hν _ hX φ (hX φ hφ)]
      have := hbound φ
      calc count φ _ < 4 * L := by omega
        _ ≤ _ := hcap
    · push Not at hv
      rw [card_filter_zero ν hν (fun φ hφ => hv φ hφ)]
      exact Nat.two_pow_pos _
  · intro f
    rw [sum_lf ν hν M hok f]
    have hX : ∀ ψ ∈ M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact)),
        ERepr (q := q) ν ψ := by
      intro ψ hψ
      obtain ⟨ε, hε, hψ'⟩ := Multiset.mem_bind.mp hψ
      exact elv_erepr ν hν (hok ε hε) (Multiset.mem_coe.mp hψ')
    by_cases hf : ∃ α, ERepr (q := q) ν α ∧ fPt (A := A) ν α = f
    · obtain ⟨α, hα, rfl⟩ := hf
      rw [card_filter_fPt ν hν _ hX α hα, hbag, hfVal_factPt ν hν hG α hα.1 hα.2]
    · push Not at hf
      rw [card_filter_zero ν hν (fun φ hφ => hf φ (hX φ hφ))]
      exact (hfVal_zero ν hν f fun α h1 h2 => hf α ⟨h1, h2⟩).symm
  · rintro x y z ⟨φ, ψ, hφ, hψ, rfl, rfl, h1⟩ ⟨ψ', χ, hψ', hχ, h2, rfl, h3⟩
    have := nPt_inj ν hν hψ hψ' h2
    subst this
    exact ⟨φ, χ, hφ, hχ, rfl, rfl, lt_trans h1 h3⟩
  · rintro x ⟨φ, ψ, hφ, hψ, h1, h2, h3⟩
    have := nPt_inj ν hν hφ hψ (h1.symm.trans h2)
    subst this
    exact lt_irrefl _ h3
  · intro v e he hne
    obtain ⟨ε, hε, he', hv⟩ := (src_iff ν hν e v).mp he
    have he'' : e = ePt ν ε := he'
    have hv' : v = nPt ν (esrc q.query.prog ε) := hv
    rw [he'', nM_ePt ν hν M hok hε] at hne
    have hεM : ε ∈ M := Multiset.count_ne_zero.mp hne
    have hex : ∃ k, ReachIn (esrc q.query.prog) (etg q.query.prog) {r} M k (esrc q.query.prog ε) :=
      reach_iff_reachIn.mp (hreach ε hεM)
    have hrk : rk (esrc q.query.prog ε) = Nat.find hex := dif_pos hex
    have hm := Nat.find_spec hex
    rcases hfind : Nat.find hex with _ | m'
    · rw [hfind] at hm
      have hφr : esrc q.query.prog ε = r := Multiset.mem_singleton.mp hm
      refine ⟨rPt A, ?_, by rw [nM_rPt ν hν M]; omega, Or.inl ((one_iff ν hν hG _).mpr rfl)⟩
      rw [pt_iff ν hν hG]
      exact Or.inr ⟨rfl, by rw [hv']; exact congrArg (nodePt ν) hφr⟩
    · rw [hfind] at hm
      rcases hm with hm | ⟨ε', hε'M, hk', hφ⟩
      · exact absurd hm (Nat.find_min hex (by omega))
      · have hε' := hok ε' hε'M
        simp only [etg, List.mem_map, List.mem_filter, decide_eq_true_eq] at hφ
        obtain ⟨a, ⟨ha, hai⟩, hai'⟩ := hφ
        obtain ⟨j, rfl⟩ := List.get_of_mem ha
        refine ⟨pPt ν ε' (castJ j), ?_, ?_, Or.inr ⟨ePt ν ε', nPt ν (esrc q.query.prog ε'), ?_, ?_, ?_⟩⟩
        · rw [pt_port_iff ν hν hG hε' j v]
          exact ⟨hai, by rw [hv', ← hai']; rfl⟩
        · rw [nM_pPt ν hν M hok hε' (show (castJ j).val < (ruleOf ε'.1).body.length from j.2)]
          exact Multiset.count_ne_zero.mpr hε'M
        · exact (pe_iff ν hν _ _).mpr ⟨ε', castJ j, hε', (show (castJ j).val < _ from j.2), rfl, rfl⟩
        · exact (src_iff ν hν _ _).mpr ⟨ε', hε', rfl, rfl⟩
        · refine ⟨esrc q.query.prog ε', esrc q.query.prog ε, esrc_irepr ν hν hε',
            esrc_irepr ν hν hε, rfl, hv', ?_⟩
          have hex' : ∃ k, ReachIn (esrc q.query.prog) (etg q.query.prog) {r} M k
              (esrc q.query.prog ε') := ⟨m', hk'⟩
          have hrk' : rk (esrc q.query.prog ε') = Nat.find hex' := dif_pos hex'
          rw [hrk', hrk, hfind]
          exact Nat.lt_succ_of_le (Nat.find_min' hex' hk')

/-- **From hyperflows to multisets of hyperedges.** -/
theorem M_of_hfsem (hG : GuardA q A) (h : HFSem (MA q A)) :
    ∃ M : Multiset (Edge q.query.prog),
      (∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε) ∧
      M.map (esrc q.query.prog) = {rootFact (q := q) (A := A) ν} +
        M.bind (fun ε => ((etg q.query.prog ε : List Fact) : Multiset Fact)) ∧
      (∀ ε ∈ M, Reach (esrc q.query.prog) (etg q.query.prog) {rootFact (q := q) (A := A) ν} M
        (esrc q.query.prog ε)) ∧
      ∀ α, count α (M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact))) =
        muJ (q := q) (A := A) ν α := by
  obtain ⟨-, -, n, prec, -, hone, hpe, hcons, -, hbag, htrans, hirr, hpar⟩ := h
  set r := rootFact (q := q) (A := A) ν
  have hrr : IRepr (q := q) ν r := rootFact_irepr ν hν hG
  -- the hyperedges of the ground hypergraph form a finite set
  have hfin : {ε : Edge q.query.prog | EOk q.query.prog (instOf (q := q) ν).db ε}.Finite := by
    refine Set.Finite.of_finite_image (f := ePt (A := A) ν) (Set.toFinite _) ?_
    intro ε hε ε' hε' he
    exact edgePt_inj ν hν hε hε' he
  let M : Multiset (Edge q.query.prog) :=
    hfin.toFinset.val.bind (fun ε => Multiset.replicate (n (ePt ν ε)) ε)
  have hcount : ∀ ε, count ε M =
      if EOk q.query.prog (instOf (q := q) ν).db ε then n (ePt ν ε) else 0 := by
    intro ε
    simp only [M, Multiset.count_bind, Multiset.count_replicate]
    rw [← Finset.sum_eq_multiset_sum]
    rw [Finset.sum_ite_eq']
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hMok : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε := by
    intro ε hε
    have := Multiset.count_pos.mpr hε
    rw [hcount] at this
    by_contra hc
    rw [if_neg hc] at this
    exact lt_irrefl 0 this
  -- `n` and the multiplicities defined by `M` agree where it matters
  have hagE : ∀ ε, EOk q.query.prog (instOf (q := q) ν).db ε → n (ePt ν ε) = nM ν M (ePt ν ε) := by
    intro ε hε
    rw [nM_ePt ν hν M hMok hε, hcount, if_pos hε]
  have hagP : ∀ ε j, EOk q.query.prog (instOf (q := q) ν).db ε →
      j.val < (ruleOf ε.1).body.length → n (pPt ν ε j) = nM ν M (pPt ν ε j) := by
    intro ε j hε hj
    rw [nM_pPt ν hν M hMok hε hj, hcount, if_pos hε]
    exact hpe _ _ ((pe_iff ν hν _ _).mpr ⟨ε, j, hε, hj, rfl, rfl⟩)
  have hagR : n (rPt A) = nM ν M (rPt A) := by
    rw [nM_rPt ν hν M]
    exact hone _ ((one_iff ν hν hG _).mpr rfl)
  have hsrcS : ∀ v, (∑ᶠ e ∈ {e : MA q A | Proof.HFSrc e v}, n e) =
      ∑ᶠ e ∈ {e : MA q A | Proof.HFSrc e v}, nM ν M e := by
    intro v
    refine finsum_mem_congr rfl fun e he => ?_
    obtain ⟨ε, hε, he', -⟩ := (src_iff ν hν e v).mp he
    have : e = ePt ν ε := he'
    rw [this]; exact hagE ε hε
  have hptS : ∀ v, (∑ᶠ p ∈ {p : MA q A | Proof.HFPt p v}, n p) =
      ∑ᶠ p ∈ {p : MA q A | Proof.HFPt p v}, nM ν M p := by
    intro v
    refine finsum_mem_congr rfl fun p hp => ?_
    rcases (pt_iff ν hν hG p v).mp hp with ⟨ε, j, hj, hε, -, hp', -⟩ | ⟨hp', -⟩
    · have : p = pPt ν ε j := hp'
      rw [this]; exact hagP ε j hε hj
    · have : p = rPt A := hp'
      rw [this]; exact hagR
  have hlfS : ∀ f, (∑ᶠ p ∈ {p : MA q A | Proof.HFLf p f}, n p) =
      ∑ᶠ p ∈ {p : MA q A | Proof.HFLf p f}, nM ν M p := by
    intro f
    refine finsum_mem_congr rfl fun p hp => ?_
    obtain ⟨ε, j, hj, hε, -, hp', -⟩ := (lf_iff ν hν p f).mp hp
    have : p = pPt ν ε j := hp'
    rw [this]; exact hagP ε j hε hj
  have hXs : ∀ ψ ∈ M.map (esrc q.query.prog), IRepr (q := q) ν ψ := by
    intro ψ hψ
    obtain ⟨ε, hε, rfl⟩ := Multiset.mem_map.mp hψ
    exact esrc_irepr ν hν (hMok ε hε)
  have hXt : ∀ ψ ∈ ({r} : Multiset Fact) +
      M.bind (fun ε => ((etg q.query.prog ε : List Fact) : Multiset Fact)), IRepr (q := q) ν ψ := by
    intro ψ hψ
    rcases Multiset.mem_add.mp hψ with hψ | hψ
    · rw [Multiset.mem_singleton.mp hψ]; exact hrr
    · obtain ⟨ε, hε, hψ'⟩ := Multiset.mem_bind.mp hψ
      exact etg_irepr ν hν (hMok ε hε) (Multiset.mem_coe.mp hψ')
  have hXl : ∀ ψ ∈ M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact)),
      ERepr (q := q) ν ψ := by
    intro ψ hψ
    obtain ⟨ε, hε, hψ'⟩ := Multiset.mem_bind.mp hψ
    exact elv_erepr ν hν (hMok ε hε) (Multiset.mem_coe.mp hψ')
  refine ⟨M, hMok, ?_, ?_, ?_⟩
  · -- conservation
    ext φ
    by_cases hφ : IRepr (q := q) ν φ
    · have h1 := card_filter_nPt (A := A) ν hν _ hXs φ hφ
      have h2 := card_filter_nPt (A := A) ν hν _ hXt φ hφ
      rw [← h1, ← h2, ← sum_src ν hν M hMok, ← sum_pt ν hν hG M hMok, ← hsrcS, ← hptS]
      exact hcons _
    · rw [Multiset.count_eq_zero.mpr (fun h => hφ (hXs φ h)),
        Multiset.count_eq_zero.mpr (fun h => hφ (hXt φ h))]
  · -- reachability, by well-founded induction along `prec`
    haveI : IsTrans (MA q A) prec := ⟨htrans⟩
    haveI : Std.Irrefl prec := ⟨hirr⟩
    have hwf : WellFounded prec := Finite.wellFounded_of_trans_of_irrefl prec
    have claim : ∀ v : MA q A, ∀ φ, IRepr (q := q) ν φ → v = nPt ν φ →
        (∃ ε ∈ M, esrc q.query.prog ε = φ) →
          Reach (esrc q.query.prog) (etg q.query.prog) {r} M φ := by
      intro v
      induction v using hwf.induction with
      | _ v ih =>
        rintro φ hφ hv ⟨ε, hεM, hεφ⟩
        have hε := hMok ε hεM
        have hsrc : Proof.HFSrc (ePt ν ε) v :=
          (src_iff ν hν _ v).mpr ⟨ε, hε, rfl, by rw [hv, ← hεφ]; rfl⟩
        have hne : n (ePt ν ε) ≠ 0 := by
          rw [hagE ε hε, nM_ePt ν hν M hMok hε]
          exact Multiset.count_ne_zero.mpr hεM
        obtain ⟨p, hpt, hnp, hp⟩ := hpar v _ hsrc hne
        rcases (pt_iff ν hν hG p v).mp hpt with ⟨ε', j, hj, hε', hi, hp', hv'⟩ | ⟨-, hv'⟩
        · have hφ' : φ = (atJ ε' j hj).inst ε'.h := by
            have hai : IRepr (q := q) ν ((atJ ε' j hj).inst ε'.h) :=
              ⟨inst_repr ν hν hε' (Or.inr (List.get_mem _ _)), mem_idbL.mpr hi⟩
            exact nPt_inj ν hν hφ hai (by rw [← hv]; exact hv')
          have hmem : φ ∈ etg q.query.prog ε' := by
            rw [hφ']
            simp only [etg, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨_, ⟨List.get_mem _ _, hi⟩, rfl⟩
          have hp'' : p = pPt ν ε' j := hp'
          have hε'M : ε' ∈ M := by
            rw [hp'', hagP ε' j hε' hj, nM_pPt ν hν M hMok hε' hj] at hnp
            exact Multiset.count_ne_zero.mp hnp
          rcases hp with hone' | ⟨e', u, hpe', hsrc', hprec⟩
          · exact absurd ((one_iff ν hν hG p).mp hone') (by rw [hp'']; exact pPt_ne_rPt ν hν ε' j)
          · obtain ⟨ε'', j'', hε'', -, hp₂, he₂⟩ := (pe_iff ν hν p e').mp hpe'
            obtain ⟨rfl, -⟩ := portPt_inj ν hν hε' hε'' (hp'.symm.trans hp₂)
            obtain ⟨ε₃, hε₃, he₃, hu⟩ := (src_iff ν hν e' u).mp hsrc'
            have := edgePt_inj ν hν hε' hε₃ (he₂.symm.trans he₃)
            subst this
            have hr' := ih u hprec (esrc q.query.prog ε') (esrc_irepr ν hν hε') hu ⟨ε', hε'M, rfl⟩
            exact .step hr' hε'M hmem
        · have : φ = r := nPt_inj ν hν hφ hrr (by rw [← hv]; exact hv')
          rw [this]
          exact .base (Multiset.mem_singleton_self _)
    intro ε hε
    exact claim _ _ (esrc_irepr ν hν (hMok ε hε)) rfl ⟨ε, hε, rfl⟩
  · -- the bag
    intro α
    by_cases hα : ERepr (q := q) ν α
    · rw [← card_filter_fPt (A := A) ν hν _ hXl α hα, ← sum_lf ν hν M hMok, ← hlfS, hbag,
        hfVal_factPt ν hν hG α hα.1 hα.2]
    · rw [Multiset.count_eq_zero.mpr (fun h => hα (hXl α h))]
      unfold muJ
      rw [dif_neg]
      rintro ⟨k, hk⟩
      apply hα
      obtain ⟨P, hP, e, c, -, h1, -⟩ := (mem_instOf_bag ν).mp hk
      simp only at h1
      rw [h1]
      refine ⟨⟨by simp, fun x hx => ?_⟩, mem_edbL.mpr hP⟩
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨_, rfl⟩

end Proof.Red
