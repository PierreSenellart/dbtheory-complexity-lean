import Proof.Red.Trans

/-!
# Multiplicities on the interpreted structure from multisets of hyperedges

A multiset `M` of hyperedges gives multiplicities `nM M` on the points: each hyperedge point and
each of its port points has the multiplicity of the hyperedge in `M`, and the root port `1`.
The sums of the hyperflow conditions are then cardinalities of filtered multisets of facts.
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem Multiset

open Classical

theorem finsum_count {X : Type} [Finite X] [DecidableEq X] (N : Multiset X) (p : X → Prop)
    [DecidablePred p] : (∑ᶠ x ∈ {x | p x}, count x N) = card (N.filter p) := by
  induction N using Multiset.induction with
  | empty => simp
  | cons a N ih =>
    have h1 : (∑ᶠ x ∈ {x | p x}, count x (a ::ₘ N)) =
        (∑ᶠ x ∈ {x | p x}, count x N) + ∑ᶠ x ∈ {x | p x}, (if x = a then 1 else 0) := by
      rw [← finsum_mem_add_distrib (Set.toFinite _)]
      exact finsum_mem_congr rfl fun x _ => by rw [count_cons]
    have h2 : (∑ᶠ x ∈ {x | p x}, (if x = a then 1 else 0)) = if p a then 1 else 0 := by
      rw [finsum_mem_def, finsum_eq_single _ a]
      · by_cases ha : p a <;> simp [Set.indicator, ha]
      · intro x hx; simp [Set.indicator, hx]
    rw [h1, ih, h2, filter_cons]
    by_cases ha : p a <;> simp [ha, add_comm]

theorem finsum_ite_eq {X : Type} [Finite X] [DecidableEq X] (a : X) (p : X → Prop)
    [DecidablePred p] : (∑ᶠ x ∈ {x | p x}, (if x = a then 1 else 0)) = if p a then 1 else 0 := by
  rw [finsum_mem_def, finsum_eq_single _ a]
  · by_cases ha : p a <;> simp [Set.indicator, ha]
  · intro x hx; simp [Set.indicator, hx]

theorem filter_finRange_length {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    ((List.finRange l.length).filter (fun j => p (l.get j))).length = (l.filter p).length := by
  conv_rhs => rw [← List.map_get_finRange l]
  rw [List.filter_map, List.length_map]
  rfl

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [LinearOrder A] [Finite A] [Nonempty A]
variable (ν : A → ℕ)

instance instFiniteMA : Finite (MA q A) := inferInstanceAs (Finite (Tg q × (Fin (dimq q) → A)))

/-- The point of a hyperedge, in the interpreted structure. -/
noncomputable def ePt (ε : Edge q.query.prog) : MA q A := edgePt ν ε

/-- The point of a port, in the interpreted structure. -/
noncomputable def pPt (ε : Edge q.query.prog) (j : Fin (bodyBound q)) : MA q A := portPt ν ε j

/-- The point of an intensional fact, in the interpreted structure. -/
noncomputable def nPt (φ : Fact) : MA q A := nodePt ν φ

/-- The point of a fact, in the interpreted structure. -/
noncomputable def fPt (α : Fact) : MA q A := factPt ν α

variable (A) in
/-- The root port, in the interpreted structure. -/
noncomputable def rPt : MA q A := rootPt A

/-- The index `j` of a body position, as a port index. -/
def castJ {i : Fin q.query.prog.length} (j : Fin (ruleOf i).body.length) : Fin (bodyBound q) :=
  ⟨j, lt_trans j.2 (body_length_lt i)⟩

/-- The port points of a hyperedge, one per body position. -/
noncomputable def portsOf (ε : Edge q.query.prog) : List (MA q A) :=
  (List.finRange (ruleOf ε.1).body.length).map (fun j => pPt ν ε (castJ j))

/-- The multiset of port points of a multiset of hyperedges. -/
noncomputable def Mports (M : Multiset (Edge q.query.prog)) : Multiset (MA q A) :=
  M.bind (fun ε => (portsOf ν ε : Multiset (MA q A)))

/-- The multiplicities defined by a multiset of hyperedges. -/
noncomputable def nM (M : Multiset (Edge q.query.prog)) (x : MA q A) : ℕ :=
  count x (M.map (ePt ν)) + count x (Mports ν M) + (if x = rPt A then 1 else 0)

theorem mem_portsOf {ε : Edge q.query.prog} {x : MA q A} (h : x ∈ portsOf ν ε) :
    ∃ j, x = pPt ν ε j := by
  obtain ⟨j, -, hj⟩ := List.mem_map.mp h
  exact ⟨_, hj.symm⟩

theorem mem_Mports {M : Multiset (Edge q.query.prog)} {x : MA q A} (h : x ∈ Mports ν M) :
    ∃ ε ∈ M, ∃ j, x = pPt ν ε j := by
  simp only [Mports, Multiset.mem_bind] at h
  obtain ⟨ε, hε, hx⟩ := h
  obtain ⟨j, rfl⟩ := mem_portsOf ν (Multiset.mem_coe.mp hx)
  exact ⟨ε, hε, j, rfl⟩

theorem count_Mports_of_tag {M : Multiset (Edge q.query.prog)} {x : MA q A}
    (hx : ∀ i j, x.1 ≠ .port i j) : count x (Mports ν M) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  obtain ⟨ε, -, j, rfl⟩ := mem_Mports ν h
  exact hx _ _ rfl

theorem count_edges_of_tag {M : Multiset (Edge q.query.prog)} {x : MA q A}
    (hx : ∀ i, x.1 ≠ .edge i) : count x (M.map (ePt ν)) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  obtain ⟨ε, -, rfl⟩ := Multiset.mem_map.mp h
  exact hx _ rfl

variable (hν : Function.Injective ν)

include hν

theorem edgePt_inj {ε ε' : Edge q.query.prog} (hε : EOk q.query.prog (instOf (q := q) ν).db ε)
    (hε' : EOk q.query.prog (instOf (q := q) ν).db ε') (h : edgePt (A := A) ν ε = edgePt ν ε') :
    ε = ε' := by
  simp only [edgePt, Prod.mk.injEq, Tg.edge.injEq] at h
  rw [← edgeOf_edgePt ν hν hε, ← edgeOf_edgePt ν hν hε', h.1, h.2]

theorem portPt_inj {ε ε' : Edge q.query.prog} (hε : EOk q.query.prog (instOf (q := q) ν).db ε)
    (hε' : EOk q.query.prog (instOf (q := q) ν).db ε') {j j' : Fin (bodyBound q)}
    (h : portPt (A := A) ν ε j = portPt ν ε' j') : ε = ε' ∧ j = j' := by
  simp only [portPt, Prod.mk.injEq, Tg.port.injEq] at h
  refine ⟨edgePt_inj ν hν hε hε' ?_, h.1.2⟩
  simp only [edgePt, Prod.mk.injEq, Tg.edge.injEq]
  exact ⟨h.1.1, h.2⟩

/-- **The sum over the hyperedges out of a point.** -/
theorem sum_src (M : Multiset (Edge q.query.prog))
    (hM : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε) (v : MA q A) :
    (∑ᶠ e ∈ {e : MA q A | Proof.HFSrc e v}, nM ν M e) =
      card ((M.map (esrc q.query.prog)).filter (fun φ => nPt ν φ = v)) := by
  have key : ∀ e ∈ {e : MA q A | Proof.HFSrc e v},
      nM ν M e = count e (M.map (ePt ν)) := by
    intro e he
    obtain ⟨ε, -, he', -⟩ := (src_iff ν hν e v).mp he
    have h1 : count e (Mports ν M) = 0 :=
      count_Mports_of_tag (ν := ν) (hx := fun i j h => by rw [he'] at h; simp [edgePt] at h)
    have h2 : e ≠ rPt A := by
      intro h; rw [he'] at h
      have := congrArg Prod.fst h
      simp [edgePt, rPt, rootPt] at this
    simp only [nM, h1, h2, if_false, add_zero]
  rw [finsum_mem_congr rfl key, finsum_count, Multiset.filter_map, Multiset.card_map,
    Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro ε hε
  simp only [Function.comp_apply]
  constructor
  · intro h
    obtain ⟨ε', hε', h1, h2⟩ := (src_iff ν hν _ v).mp h
    rw [edgePt_inj ν hν (hM ε hε) hε' h1]
    exact h2.symm
  · intro h
    exact (src_iff ν hν _ v).mpr ⟨ε, hM ε hε, rfl, h.symm⟩

theorem pPt_ne_rPt (ε : Edge q.query.prog) (j : Fin (bodyBound q)) : pPt ν ε j ≠ rPt A := by
  intro h
  have := congrArg Prod.fst h
  simp [pPt, portPt, rPt, rootPt] at this

theorem pt_port_iff (hG : GuardA q A) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) (j : Fin (ruleOf ε.1).body.length)
    (v : MA q A) :
    Proof.HFPt (pPt ν ε (castJ j)) v ↔
      idb q.query.prog ((ruleOf ε.1).body.get j).pred ∧
        nPt ν (((ruleOf ε.1).body.get j).inst ε.h) = v := by
  rw [pt_iff ν hν hG]
  constructor
  · rintro (⟨ε', j', hj', hε', hi, h1, h2⟩ | ⟨h1, -⟩)
    · obtain ⟨rfl, rfl⟩ := portPt_inj ν hν hε hε' h1
      exact ⟨hi, h2.symm⟩
    · exact absurd h1 (pPt_ne_rPt ν hν ε _)
  · rintro ⟨hi, h2⟩
    exact Or.inl ⟨ε, castJ j, j.2, hε, hi, rfl, h2.symm⟩

theorem lf_port_iff {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) (j : Fin (ruleOf ε.1).body.length)
    (f : MA q A) :
    Proof.HFLf (pPt ν ε (castJ j)) f ↔
      ¬ idb q.query.prog ((ruleOf ε.1).body.get j).pred ∧
        fPt ν (((ruleOf ε.1).body.get j).inst ε.h) = f := by
  rw [lf_iff ν hν]
  constructor
  · rintro ⟨ε', j', hj', hε', hi, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := portPt_inj ν hν hε hε' h1
    exact ⟨hi, h2.symm⟩
  · rintro ⟨hi, h2⟩
    exact ⟨ε, castJ j, j.2, hε, hi, rfl, h2.symm⟩

theorem ports_pt_length (hG : GuardA q A) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) (v : MA q A) :
    ((portsOf ν ε).filter (fun p => Proof.HFPt p v)).length =
      ((etg q.query.prog ε).filter (fun φ => nPt ν φ = v)).length := by
  rw [portsOf, List.filter_map, List.length_map]
  rw [List.filter_congr (q := fun j => decide (idb q.query.prog ((ruleOf ε.1).body.get j).pred ∧
      nPt ν (((ruleOf ε.1).body.get j).inst ε.h) = v))
    (fun j _ => by simp only [Function.comp_apply, decide_eq_decide]; exact pt_port_iff ν hν hG hε j v)]
  rw [filter_finRange_length (ruleOf ε.1).body
    (fun a => idb q.query.prog a.pred ∧ nPt ν (a.inst ε.h) = v)]
  simp only [etg, List.filter_map, List.length_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  simp [Bool.and_comm]

theorem ports_lf_length {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) (f : MA q A) :
    ((portsOf ν ε).filter (fun p => Proof.HFLf p f)).length =
      ((elv q.query.prog ε).filter (fun φ => fPt ν φ = f)).length := by
  rw [portsOf, List.filter_map, List.length_map]
  rw [List.filter_congr (q := fun j => decide (¬ idb q.query.prog ((ruleOf ε.1).body.get j).pred ∧
      fPt ν (((ruleOf ε.1).body.get j).inst ε.h) = f))
    (fun j _ => by simp only [Function.comp_apply, decide_eq_decide]; exact lf_port_iff ν hν hε j f)]
  rw [filter_finRange_length (ruleOf ε.1).body
    (fun a => ¬ idb q.query.prog a.pred ∧ fPt ν (a.inst ε.h) = f)]
  simp only [elv, List.filter_map, List.length_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  simp [Bool.and_comm]

/-- **The sum over the ports into a point.** -/
theorem sum_pt (hG : GuardA q A) (M : Multiset (Edge q.query.prog))
    (hM : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε) (v : MA q A) :
    (∑ᶠ p ∈ {p : MA q A | Proof.HFPt p v}, nM ν M p) =
      card ((({rootFact (q := q) ν} : Multiset Fact) +
        M.bind (fun ε => ((etg q.query.prog ε : List Fact) : Multiset Fact))).filter
          (fun φ => nPt ν φ = v)) := by
  have key : ∀ p ∈ {p : MA q A | Proof.HFPt p v},
      nM ν M p = count p (Mports ν M) + (if p = rPt A then 1 else 0) := by
    intro p hp
    have h0 : count p (M.map (ePt ν)) = 0 := by
      apply count_edges_of_tag (ν := ν)
      intro i hi
      rcases (pt_iff ν hν hG p v).mp hp with ⟨ε, j, -, -, -, h1, -⟩ | ⟨h1, -⟩
      · rw [h1] at hi; simp [portPt] at hi
      · rw [h1] at hi; simp [rootPt] at hi
    simp only [nM, h0, zero_add]
  rw [finsum_mem_congr rfl key, finsum_mem_add_distrib (Set.toFinite _), finsum_count,
    finsum_ite_eq]
  rw [Multiset.filter_add, Multiset.card_add]
  have e1 : card ((Mports ν M).filter (fun p => Proof.HFPt p v)) =
      card ((M.bind (fun ε => ((etg q.query.prog ε : List Fact) : Multiset Fact))).filter
        (fun φ => nPt ν φ = v)) := by
    unfold Mports
    rw [Multiset.filter_bind, Multiset.card_bind, Multiset.filter_bind, Multiset.card_bind]
    congr 1
    apply Multiset.map_congr rfl
    intro ε hε
    simp only [Function.comp_apply, Multiset.filter_coe, Multiset.coe_card]
    exact ports_pt_length ν hν hG (hM ε hε) v
  have hroot : Proof.HFPt (rPt A) v ↔ nPt ν (rootFact (q := q) ν) = v := by
    rw [pt_iff ν hν hG]
    constructor
    · rintro (⟨ε, j, -, -, -, h1, -⟩ | ⟨-, h2⟩)
      · exact absurd h1.symm (pPt_ne_rPt ν hν ε j)
      · exact h2.symm
    · intro h; exact Or.inr ⟨rfl, h.symm⟩
  have e2 : (if Proof.HFPt (rPt A) v then 1 else 0) =
      card (({rootFact (q := q) ν} : Multiset Fact).filter (fun φ => nPt ν φ = v)) := by
    rw [Multiset.filter_singleton]
    by_cases h : nPt ν (rootFact (q := q) ν) = v
    · rw [if_pos (hroot.mpr h), if_pos h]; rfl
    · rw [if_neg (fun h' => h (hroot.mp h')), if_neg h]; rfl
  rw [e1, e2, add_comm]

/-- **The sum over the ports into a fact.** -/
theorem sum_lf (M : Multiset (Edge q.query.prog))
    (hM : ∀ ε ∈ M, EOk q.query.prog (instOf (q := q) ν).db ε) (f : MA q A) :
    (∑ᶠ p ∈ {p : MA q A | Proof.HFLf p f}, nM ν M p) =
      card ((M.bind (fun ε => ((elv q.query.prog ε : List Fact) : Multiset Fact))).filter
          (fun φ => fPt ν φ = f)) := by
  have key : ∀ p ∈ {p : MA q A | Proof.HFLf p f}, nM ν M p = count p (Mports ν M) := by
    intro p hp
    obtain ⟨ε, j, -, -, -, h1, -⟩ := (lf_iff ν hν p f).mp hp
    have h0 : count p (M.map (ePt ν)) = 0 := by
      apply count_edges_of_tag (ν := ν)
      intro i hi
      rw [h1] at hi; simp [portPt] at hi
    have h2 : p ≠ rPt A := by rw [h1]; exact pPt_ne_rPt ν hν ε j
    simp only [nM, h0, zero_add, h2, if_false, add_zero]
  rw [finsum_mem_congr rfl key, finsum_count]
  unfold Mports
  rw [Multiset.filter_bind, Multiset.card_bind, Multiset.filter_bind, Multiset.card_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro ε hε
  simp only [Function.comp_apply, Multiset.filter_coe, Multiset.coe_card]
  exact ports_lf_length ν hν (hM ε hε) f

end Proof.Red
