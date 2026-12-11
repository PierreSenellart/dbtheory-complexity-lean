import Proof.Basic

/-!
# Well-formedness and acyclicity of the interpreted structure
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

noncomputable section

namespace FNNRed

variable {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### Ranks -/

variable (A) in
/-- The increasing enumeration of `A`. -/
def σ : Fin (Nat.card A) ≃o A :=
  haveI := Fintype.ofFinite A
  monoEquivOfFin A (Nat.card_eq_fintype_card).symm

/-- The rank of an element. -/
def rk (v : A) : ℕ := ((σ A).symm v : ℕ)

theorem rk_lt (v : A) : rk v < Nat.card A := ((σ A).symm v).isLt

theorem rk_lt_rk {v w : A} : rk v < rk w ↔ v < w := by
  unfold rk
  rw [← Fin.lt_def, OrderIso.lt_iff_lt]

theorem rk_inj {v w : A} : rk v = rk w ↔ v = w := by
  unfold rk
  rw [← Fin.ext_iff, (σ A).symm.injective.eq_iff]

/-! ### Shape -/

theorem shape : Shape (M A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [node_iff, edge_iff, pos_iff]
    obtain ⟨⟨t, w⟩, h⟩ := x
    cases t <;> simp [Tag.isNode, Tag.isEdge]
  · intro x y h
    rw [le_iff] at h
    exact ⟨(pos_iff x).mpr h.1, (pos_iff y).mpr h.2.1⟩
  · intro x h
    rw [pos_iff] at h
    exact (le_iff x x).mpr ⟨h, h, le_rfl⟩
  · intro x y z h1 h2
    rw [le_iff] at *
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩
  · intro x y h1 h2
    rw [le_iff] at h1 h2
    rw [eq_posN h1.1, eq_posN h2.1, le_antisymm h1.2.2 h2.2.2]
  · intro x y hx hy
    rw [pos_iff] at hx hy
    rw [le_iff, le_iff]
    rcases le_total (co x 0) (co y 0) with h | h
    · exact Or.inl ⟨hx, hy, h⟩
    · exact Or.inr ⟨hy, hx, h⟩
  · intro e u h
    rw [edge_iff, node_iff]
    rw [src_iff'] at h
    obtain ⟨⟨t, w⟩, hx⟩ := e
    cases t <;> simp [endPt, Tag.srcSpec] at h <;> (try split at h) <;>
      simp_all [Tag.isEdge, Tag.isNode, tg] <;> rw [← h]
  · intro e u h
    rw [edge_iff, node_iff]
    rw [tgt_iff'] at h
    obtain ⟨⟨t, w⟩, hx⟩ := e
    cases t <;> simp [endPt, Tag.tgtSpec] at h <;>
      simp_all [Tag.isEdge, Tag.isNode, tg] <;> rw [← h]
  · intro x h
    rw [neg_iff] at h
    rw [node_iff, edge_iff]
    obtain ⟨⟨t, w⟩, hx⟩ := x
    cases t <;> simp_all [Tag.neg, Tag.isNode, Tag.isEdge]
  · intro x p h
    rw [num_iff] at h
    rw [node_iff, edge_iff, pos_iff]
    refine ⟨?_, h.1⟩
    have h2 := h.2
    obtain ⟨⟨t, w⟩, hx⟩ := x
    cases t <;> simp_all [Tag.numK, numSem, Tag.isNode, Tag.isEdge]
  · intro x p h
    rw [den_iff] at h
    rw [node_iff, edge_iff, pos_iff]
    exact ⟨h.1, h.2.1⟩

/-! ### Network conditions -/

theorem src_some (e : M A) (h : (tg e).isEdge = true) : ∃ p, Tag.srcSpec (tg e) = some p := by
  obtain ⟨⟨t, w⟩, hx⟩ := e
  cases t <;> simp_all [Tag.isEdge, Tag.srcSpec]

theorem tgt_some (e : M A) (h : (tg e).isEdge = true) : ∃ p, Tag.tgtSpec (tg e) = some p := by
  obtain ⟨⟨t, w⟩, hx⟩ := e
  cases t <;> simp_all [Tag.isEdge, Tag.tgtSpec]

theorem tag_inj : ∀ t t' : Tag, (Tag.srcSpec t).map Prod.fst = (Tag.srcSpec t').map Prod.fst →
    (Tag.tgtSpec t).map Prod.fst = (Tag.tgtSpec t').map Prod.fst → (Tag.srcSpec t).isSome →
    t = t' ∨ ∃ q s s', t = .eC q s ∧ t' = .eC q s' := by
  decide

theorem endPt_src_eq {e : M A} {t : Tag} {w : Fin 2 → A}
    (h : endPt A Tag.srcSpec e.1 = some (t, w)) : FNSrc e (mkPt t w (endPt_dom_src e t w h)) := by
  rw [src_iff', h]
  rfl

theorem endPt_tgt_eq {e : M A} {t : Tag} {w : Fin 2 → A}
    (h : endPt A Tag.tgtSpec e.1 = some (t, w)) : FNTgt e (mkPt t w (endPt_dom_tgt e t w h)) := by
  rw [tgt_iff', h]
  rfl

theorem endPt_map (spec : Tag → Option (Tag × Sel)) (x : Tag × (Fin 2 → A)) :
    (endPt A spec x).map Prod.fst = (spec x.1).map Prod.fst := by
  unfold endPt
  rcases spec x.1 with _ | ⟨t, s⟩ <;> rfl

/-- An edge is determined by its endpoints. -/
theorem edge_determined (e e' : M A) (h1 : endPt A Tag.srcSpec e.1 = endPt A Tag.srcSpec e'.1)
    (h2 : endPt A Tag.tgtSpec e.1 = endPt A Tag.tgtSpec e'.1)
    (h3 : (Tag.srcSpec (tg e)).isSome) : e = e' := by
  have hm1 := congrArg (Option.map Prod.fst) h1
  have hm2 := congrArg (Option.map Prod.fst) h2
  rw [endPt_map, endPt_map] at hm1 hm2
  have hd := mem_dom e
  have hd' := mem_dom e'
  obtain ⟨⟨t, w⟩, hx⟩ := e
  obtain ⟨⟨t', w'⟩, hx'⟩ := e'
  simp only [tg, co] at hm1 hm2 h3 hd hd'
  rcases tag_inj t t' hm1 hm2 h3 with rfl | ⟨q, s, s', rfl, rfl⟩
  · apply ext_iff'.mpr
    refine ⟨rfl, ?_⟩
    simp only [co]
    cases t <;> simp [endPt, Tag.srcSpec, Tag.tgtSpec, selCo] at h1 h2 h3 <;>
      simp_all [Tag.domK, domSem]
    · funext j; fin_cases j
      · exact congrFun h1 0
      · exact congrFun h2 0
    · rw [single_co hd, single_co hd']
  · simp only [endPt, Tag.srcSpec, Tag.tgtSpec, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, true_and, selCo] at h1 h2
    subst h2
    simp only [Tag.domK, domSem] at hd
    cases s <;> cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
      first
      | exact Subtype.ext rfl
      | exact absurd (congrFun h1 0) hd.2
      | exact absurd (congrFun h1 0).symm hd.2

theorem tgt_ne_inp (e u : M A) (h : tg u = .inp) : ¬ FNTgt e u := by
  rw [tgt_iff']
  intro he
  have := congrArg (Option.map Prod.fst) he
  rw [endPt_map] at this
  obtain ⟨⟨t, w⟩, hx⟩ := e
  simp only [tg] at h
  cases t <;> simp [Tag.tgtSpec, h] at this

theorem src_ne_out (e u : M A) (h : tg u = .out) : ¬ FNSrc e u := by
  rw [src_iff']
  intro he
  have := congrArg (Option.map Prod.fst) he
  rw [endPt_map] at this
  obtain ⟨⟨t, w⟩, hx⟩ := e
  simp only [tg] at h
  cases t <;> simp [Tag.srcSpec, h] at this

theorem has_in (u : M A) (hu : (tg u).isNode = true) (h : tg u ≠ .inp) : ∃ e, FNTgt e u := by
  have hd := mem_dom u
  cases ht : tg u <;> rw [ht] at hu h hd <;> simp [Tag.isNode] at hu h
  · refine ⟨mkPt (.ePQH false) (fun _ => m0 A) rfl, ?_⟩
    rw [tgt_iff', eq_hidN ht]
    rfl
  · refine ⟨mkPt .eHO (fun _ => m0 A) single_dom, ?_⟩
    rw [tgt_iff', eq_outN ht]
    rfl
  · rename_i q
    refine ⟨mkPt (.eInPQ q) (co u) hd, ?_⟩
    rw [tgt_iff']
    simp only [endPt, Tag.tgtSpec, mkPt, Option.map_some, selCo]
    rw [← ht]
  · refine ⟨mkPt (.eC false false) (co u) hd, ?_⟩
    rw [tgt_iff']
    simp only [endPt, Tag.tgtSpec, mkPt, Option.map_some, selCo]
    rw [← ht]
  · refine ⟨mkPt .eInM (co u) hd, ?_⟩
    rw [tgt_iff']
    simp only [endPt, Tag.tgtSpec, mkPt, Option.map_some, selCo]
    rw [← ht]

theorem has_out (u : M A) (hu : (tg u).isNode = true) (h : tg u ≠ .out) : ∃ e, FNSrc e u := by
  have hd := mem_dom u
  cases ht : tg u <;> rw [ht] at hu h hd <;> simp [Tag.isNode] at hu h
  · refine ⟨mkPt (.eInPQ false) (fun _ => m0 A) rfl, ?_⟩
    rw [src_iff', eq_inpN ht]
    rfl
  · refine ⟨mkPt .eHO (fun _ => m0 A) single_dom, ?_⟩
    rw [src_iff', eq_hidN ht]
    rfl
  · rename_i q
    refine ⟨mkPt (.ePQH q) (co u) hd, ?_⟩
    rw [src_iff']
    simp only [endPt, Tag.srcSpec, mkPt, Option.map_some, selCo]
    rw [← ht]
  · refine ⟨mkPt .eCH (co u) hd, ?_⟩
    rw [src_iff']
    simp only [endPt, Tag.srcSpec, mkPt, Option.map_some, selCo]
    rw [← ht]
  · refine ⟨mkPt .eMH (co u) hd, ?_⟩
    rw [src_iff']
    simp only [endPt, Tag.srcSpec, mkPt, Option.map_some, selCo]
    rw [← ht]

theorem isInput_iff (u : M A) (hu : FNNode u) : IsInput u ↔ tg u = .inp := by
  rw [node_iff] at hu
  constructor
  · intro h
    by_contra hne
    obtain ⟨e, he⟩ := has_in u hu hne
    exact h e he
  · intro h e
    exact tgt_ne_inp e u h

theorem isOutput_iff (u : M A) (hu : FNNode u) : IsOutput u ↔ tg u = .out := by
  rw [node_iff] at hu
  constructor
  · intro h
    by_contra hne
    obtain ⟨e, he⟩ := has_out u hu hne
    exact h e he
  · intro h e
    exact src_ne_out e u h

theorem netOK : NetOK (M A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [edge_iff] at he
    obtain ⟨⟨t, s⟩, hp⟩ := src_some e he
    have h : endPt A Tag.srcSpec e.1 = some (t, selCo A s (co e)) := by
      simp [endPt, hp]
    refine ⟨_, endPt_src_eq h, fun v hv => ?_⟩
    rw [src_iff', h] at hv
    exact Subtype.ext (Option.some.inj hv).symm
  · intro e he
    rw [edge_iff] at he
    obtain ⟨⟨t, s⟩, hp⟩ := tgt_some e he
    have h : endPt A Tag.tgtSpec e.1 = some (t, selCo A s (co e)) := by
      simp [endPt, hp]
    refine ⟨_, endPt_tgt_eq h, fun v hv => ?_⟩
    rw [tgt_iff', h] at hv
    exact Subtype.ext (Option.some.inj hv).symm
  · intro x hx
    refine ⟨posN (m0 A), (den_iff _ _).mpr ⟨?_, rfl, m0_le⟩⟩
    rwa [← node_iff, ← edge_iff]
  · intro e e' u v h1 h2 h3 h4
    rw [src_iff'] at h1 h3
    rw [tgt_iff'] at h2 h4
    refine edge_determined e e' (h1.trans h3.symm) (h2.trans h4.symm) ?_
    have := congrArg (Option.map Prod.fst) h1
    rw [endPt_map] at this
    rcases hs : Tag.srcSpec (tg e) with _ | p
    · rw [hs] at this; simp at this
    · rfl
  · refine ⟨inpN A, ⟨(node_iff _).mpr rfl, fun e => tgt_ne_inp e _ rfl⟩, ?_⟩
    rintro s ⟨hs, hin⟩
    exact eq_inpN ((isInput_iff s hs).mp hin)
  · refine ⟨outN A, ⟨(node_iff _).mpr rfl, fun e => src_ne_out e _ rfl⟩, ?_⟩
    rintro s ⟨hs, hout⟩
    exact eq_outN ((isOutput_iff s hs).mp hout)
  · intro u hu ⟨hin, hout⟩
    have hin' : tg u = .inp := (isInput_iff u hu).mp hin
    have hout' : tg u = .out := (isOutput_iff u hu).mp hout
    rw [hin'] at hout'
    exact Tag.noConfusion hout'

theorem wfProp : WFProp (M A) := ⟨shape, netOK⟩

/-! ### Acyclicity -/

/-- The level of a tagged tuple: edges go up. -/
def levP (x : Tag × (Fin 2 → A)) : ℕ :=
  match x.1 with
  | .inp => 0
  | .mk => 1
  | .pq _ => Nat.card A - rk (x.2 0)
  | .cut => Nat.card A + 1
  | .hid => Nat.card A + 2
  | .out => Nat.card A + 3
  | _ => 0

theorem lev_lt (u v : M A) (h : Spec.Adj u v) : levP u.1 < levP v.1 := by
  obtain ⟨e, -, hs, ht⟩ := h
  rw [src_iff'] at hs
  rw [tgt_iff'] at ht
  have hd := mem_dom e
  obtain ⟨⟨t, w⟩, hx⟩ := e
  simp only [co, tg] at hd
  have h1 := rk_lt (w 0)
  have h2 := rk_lt (w 1)
  cases t <;> simp [endPt, Tag.srcSpec, Tag.tgtSpec] at hs ht <;> (try split at hs) <;>
    simp [← hs, ← ht, levP, selCo] <;> (try omega)
  · simp only [Tag.domK, domSem] at hd
    have := rk_lt_rk.mpr hd
    omega

theorem acyclic : Acyclic (M A) := by
  intro u hu
  have key : ∀ a b : M A, Relation.TransGen Spec.Adj a b → levP a.1 < levP b.1 := by
    intro a b hab
    induction hab with
    | single h => exact lev_lt _ _ h
    | tail _ h ih => exact ih.trans (lev_lt _ _ h)
  exact lt_irrefl _ (key u u hu)

end FNNRed

end
