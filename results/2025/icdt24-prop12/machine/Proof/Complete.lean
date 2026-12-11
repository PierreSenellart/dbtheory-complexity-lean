import Proof.Sound

/-!
# Completeness of the verifier
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

/-- The witness value of a variable. -/
def valOf (θ : Valuation) : PLabel → List (List TTok)
  | .nodeVar x => [[(θ.nodeVal x, 0)]]
  | .treeVar X => [ser (θ.treeVal X)]
  | .intVar Z => (θ.intVal Z).map ser
  | .sym _ => []

/-- The witness entries for the variables of a pattern. -/
def mkE (θ : Valuation) (σ : Pattern) : List Entry :=
  (σ.labels.filter fun l => isVarB (plabelBits l)).map fun l => (plabelBits l, valOf θ l)

theorem lookup_mkE (θ : Valuation) (σ : Pattern) (l : PLabel) (hl : l ∈ σ.labels)
    (hv : l.IsVar) : lookup (mkE θ σ) (plabelBits l) = valOf θ l := by
  unfold lookup
  have hall : ∀ e ∈ (mkE θ σ).filter (fun e => e.1 == plabelBits l), e.2 = valOf θ l := by
    intro e he
    simp only [mkE, List.mem_filter, List.mem_map, beq_iff_eq] at he
    obtain ⟨⟨l', -, rfl⟩, he⟩ := he
    rw [plabelBits_injective he]
  have hne : (mkE θ σ).filter (fun e => e.1 == plabelBits l) ≠ [] := by
    intro h
    have : (plabelBits l, valOf θ l) ∈ (mkE θ σ).filter (fun e => e.1 == plabelBits l) := by
      simp only [mkE, List.mem_filter, List.mem_map, beq_iff_eq, and_true]
      exact ⟨l, ⟨hl, (isVarB_iff l).2 hv⟩, rfl⟩
    rw [h] at this; simp at this
  obtain ⟨e, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  rw [hcons, List.headD_cons]
  exact hall e (by rw [hcons]; exact List.mem_cons_self)

theorem mkE_valid (θ : Valuation) (σ : Pattern) : EValid (mkE θ σ) := by
  intro e he L hL
  simp only [mkE, List.mem_map, List.mem_filter] at he
  obtain ⟨l, -, rfl⟩ := he
  cases l with
  | nodeVar x =>
    simp only [valOf, List.mem_singleton] at hL
    exact ⟨.node (θ.nodeVal x) [], by rw [hL]; rfl⟩
  | treeVar X =>
    simp only [valOf, List.mem_singleton] at hL
    exact ⟨_, hL.symm⟩
  | intVar Z =>
    simp only [valOf, List.mem_map] at hL
    obtain ⟨t, -, rfl⟩ := hL
    exact ⟨t, rfl⟩
  | sym a => simp [valOf] at hL

/-- Two valuations agree on the variables in `L`. -/
def Agree (θ₁ θ₂ : Valuation) (L : List PLabel) : Prop :=
  (∀ x, .nodeVar x ∈ L → θ₁.nodeVal x = θ₂.nodeVal x) ∧
  (∀ X, .treeVar X ∈ L → θ₁.treeVal X = θ₂.treeVal X) ∧
  (∀ Z, .intVar Z ∈ L → θ₁.intVal Z = θ₂.intVal Z)

theorem Agree.mono {θ₁ θ₂ : Valuation} {L M : List PLabel} (h : Agree θ₁ θ₂ L) (hML : M ⊆ L) :
    Agree θ₁ θ₂ M :=
  ⟨fun x hx => h.1 x (hML hx), fun X hX => h.2.1 X (hML hX), fun Z hZ => h.2.2 Z (hML hZ)⟩

mutual
theorem instF_congr {θ₁ θ₂ : Valuation} : ∀ σ : Pattern, Agree θ₁ θ₂ σ.labels →
    instF θ₁ σ = instF θ₂ σ
  | .node l cs, h => by
    rw [OTreeLemmas.labels_node] at h
    have hcs := instL_congr cs (h.mono (List.subset_cons_self _ _))
    cases l with
    | sym a => simp only [instF, hcs]
    | nodeVar x => simp only [instF, hcs, h.1 x List.mem_cons_self]
    | treeVar X => simp only [instF, h.2.1 X List.mem_cons_self]
    | intVar Z => simp only [instF, h.2.2 Z List.mem_cons_self]

theorem instL_congr {θ₁ θ₂ : Valuation} : ∀ cs : List Pattern,
    Agree θ₁ θ₂ (cs.flatMap OTree.labels) → instL θ₁ cs = instL θ₂ cs
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.flatMap_cons] at h
    rw [instL, instL, instF_congr c (h.mono (List.subset_append_left _ _)),
      instL_congr cs (h.mono (List.subset_append_right _ _))]
end

theorem agree_mkE (θ : Valuation) (σ : Pattern) : Agree (thetaE (mkE θ σ)) θ σ.labels := by
  refine ⟨fun x hx => ?_, fun X hX => ?_, fun Z hZ => ?_⟩
  · simp only [thetaE, lookup_mkE θ σ _ hx trivial, valOf, List.headD_cons]
  · simp only [thetaE, lookup_mkE θ σ _ hX trivial, valOf, List.headD_cons, parseT_ser]
  · simp only [thetaE, lookup_mkE θ σ _ hZ trivial, valOf, List.map_map]
    conv_rhs => rw [← List.map_id (θ.intVal Z)]
    exact List.map_congr_left fun t _ => parseT_ser t

theorem of_matchesWithRoot (θ : Valuation) (σ : Pattern) (hwf : σ.WellFormed) (t : OTree ℕ)
    (v : List ℕ) (h : MatchesWithRoot θ σ t v) :
    ∃ s, t.subtreeAt v = some s ∧ instF θ σ = [s] ∧ (IsIntRoot σ → v ≠ []) := by
  obtain ⟨s, hs, hm⟩ := h
  refine ⟨s, hs, ?_⟩
  obtain ⟨l, cs⟩ := σ
  cases l with
  | intVar Z =>
    obtain ⟨-, hv, hZ⟩ := hm
    exact ⟨by simpa [instF] using hZ, fun _ => hv⟩
  | sym a => exact ⟨(matches_iff θ _ hwf (fun h => h) s).1 hm, fun h => h.elim⟩
  | nodeVar x => exact ⟨(matches_iff θ _ hwf (fun h => h) s).1 hm, fun h => h.elim⟩
  | treeVar X => exact ⟨(matches_iff θ _ hwf (fun h => h) s).1 hm, fun h => h.elim⟩

theorem checkF_complete (i : Instance) (h : IsYes i) :
    ∃ s θ v P, i.source.subtreeAt v = some s ∧ instF θ i.body = [s] ∧
      ser i.source = P ++ ser s ++ ((ser i.source).drop (P.length + (ser s).length)) ∧
      checkF (toX i, (P.length, mkE θ i.body)) = true := by
  obtain ⟨hwf, hwf', hhv, θ, v, hb, hh, s', hs', ht'⟩ := h
  obtain ⟨s, hs, hsb, hrb⟩ := of_matchesWithRoot θ _ hwf _ v hb
  obtain ⟨s'', hs'', hsh, hrh⟩ := of_matchesWithRoot θ _ hwf' _ v hh
  rw [hs'] at hs''
  cases hs''
  obtain ⟨P, Q, hser, hPv, hrep⟩ := subtree_split v i.source s hs
  have hQ : Q = (ser i.source).drop (P.length + (ser s).length) := by
    rw [hser]; simp
  refine ⟨s, θ, v, P, hs, hsb, by rw [← hQ]; exact hser, ?_⟩
  set E := mkE θ i.body
  have hEv := mkE_valid θ i.body
  have hag := agree_mkE θ i.body
  have hb' : instF (thetaE E) i.body = [s] := by rw [instF_congr _ hag, hsb]
  have hag' : Agree (thetaE E) θ i.head.labels := by
    refine ⟨fun x hx => hag.1 x (hhv _ hx trivial), fun X hX => hag.2.1 X (hhv _ hX trivial),
      fun Z hZ => hag.2.2 Z (hhv _ hZ trivial)⟩
  have hh' : instF (thetaE E) i.head = [s'] := by rw [instF_congr _ hag', hsh]
  have hp : IsIntRoot i.body ∨ IsIntRoot i.head → 0 < P.length := by
    intro hr
    have hv : v ≠ [] := hr.elim hrb hrh
    have : P ≠ [] := fun hP => hv (hPv.1 hP)
    exact List.length_pos_of_ne_nil this
  simp only [checkF, syntaxB, matchB, toX, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨validA_pser _, validA_pser _⟩, validA_ser _⟩, validA_ser _⟩, canonAll_pser _⟩,
    canonAll_pser _⟩, (wfB_iff _).2 hwf⟩, (wfB_iff _).2 hwf'⟩, (headVarsB_iff _ _).2 hhv⟩,
    (entriesValid_iff E).2 hEv⟩, ?_⟩
  simp only [inst_eq E hEv _ hwf, inst_eq E hEv _ hwf', hb', hh', List.map_cons, List.map_nil,
    theTree, List.headD_cons, decide_true, and_self, true_and]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases hr : IsIntRoot i.body
    · exact Or.inr (hp (Or.inl hr))
    · left; simpa using mt (rootIntB_iff _).1 hr
  · by_cases hr : IsIntRoot i.head
    · exact Or.inr (hp (Or.inr hr))
    · left; simpa using mt (rootIntB_iff _).1 hr
  · rw [hser]; simp
  · rw [ht', hrep, hser]; simp

end Proof
