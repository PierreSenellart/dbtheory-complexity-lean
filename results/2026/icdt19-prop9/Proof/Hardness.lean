import Proof.HardWF

/-!
# The reduction from Vertex Cover: correctness
-/

namespace MFProof

open Spec DescriptiveComplexity FirstOrder Language Structure Classical

set_option linter.unusedSectionVars false

/-- The interpreted universe, as a product type. -/
abbrev W (A : Type) := VT × (Fin 2 → A)

noncomputable instance wStructure (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] :
    Spec.L.Structure (W A) := FOInterpretation.mapStructure mfInterp A

section Correct

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]
  {m : A} (hm : ∀ y : A, m ≤ y)

noncomputable instance : Fintype A := Fintype.ofFinite A

theorem w_node (t : VT) (w : Fin 2 → A) : MFNode (A := W A) (t, w) ↔ nodeP t w := i_node t w
theorem w_edge (t : VT) (w : Fin 2 → A) : MFEdge (A := W A) (t, w) ↔ edgeP t w := i_edge t w
theorem w_pos (t : VT) (w : Fin 2 → A) : MFPos (A := W A) (t, w) ↔ t = .pos := i_pos t w
theorem w_inf (t : VT) (w : Fin 2 → A) : MFInf (A := W A) (t, w) ↔ infP t w := i_inf t w
theorem w_kappa (t : VT) (w : Fin 2 → A) : MFKappa (A := W A) (t, w) ↔ kapP t w := i_kappa t w
theorem w_le (x y : W A) : MFLe x y ↔ tagTupleLe x y := i_le x y

include hm

theorem w_tail (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFTail (A := W A) (t, w) (t', w') ↔ edgeP t w ∧ ((t', w') : W A) = tl m t w :=
  tail_iff hm t w t' w'
theorem w_head (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFHead (A := W A) (t, w) (t', w') ↔ edgeP t w ∧ ((t', w') : W A) = hd m t w :=
  head_iff hm t w t' w'
theorem w_src (t : VT) (w : Fin 2 → A) :
    MFSrc (A := W A) (t, w) ↔ t = .sigma ∧ w = fun _ => m := src_iff' hm t w
theorem w_snk (t : VT) (w : Fin 2 → A) :
    MFSnk (A := W A) (t, w) ↔ t = .tau ∧ w = fun _ => m := snk_iff' hm t w
theorem w_bit (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFBit (A := W A) (t, w) (t', w') ↔ t = .eS ∧ realP w ∧ t' = .pos ∧ w' = fun _ => m :=
  bit_iff hm t w t' w'
theorem w_WF : WF (W A) := image_WF hm

/-! ### Sums over the edges entering or leaving a vertex -/

theorem inflow_eq' (G : W A → ℝ) (t' : VT) (w' : Fin 2 → A) :
    (netOf (W A)).inflow G (t', w') = ∑ e : W A,
      if edgeP e.1 e.2 ∧ ((t', w') : VT × (Fin 2 → A)) = hd m e.1 e.2 then G e else 0 := by
  rw [Net.inflow_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨t, w⟩ := e
  have : ((netOf (W A)).edge (t, w) ∧ (netOf (W A)).head (t, w) (t', w')) ↔
      (edgeP t w ∧ ((t', w') : VT × (Fin 2 → A)) = hd m t w) := by
    change MFEdge (A := W A) (t, w) ∧ MFHead (A := W A) (t, w) (t', w') ↔ _
    rw [w_edge, w_head hm]
    tauto
  simp only [this]

theorem outflow_eq' (G : W A → ℝ) (t' : VT) (w' : Fin 2 → A) :
    (netOf (W A)).outflow G (t', w') = ∑ e : W A,
      if edgeP e.1 e.2 ∧ ((t', w') : VT × (Fin 2 → A)) = tl m e.1 e.2 then G e else 0 := by
  rw [Net.outflow_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨t, w⟩ := e
  have : ((netOf (W A)).edge (t, w) ∧ (netOf (W A)).tail (t, w) (t', w')) ↔
      (edgeP t w ∧ ((t', w') : VT × (Fin 2 → A)) = tl m t w) := by
    change MFEdge (A := W A) (t, w) ∧ MFTail (A := W A) (t, w) (t', w') ↔ _
    rw [w_edge, w_tail hm]
    tauto
  simp only [this]

theorem inflow_zero (G : W A → ℝ) (t' : VT) (w' : Fin 2 → A)
    (h : ∀ (t : VT) (w : Fin 2 → A), edgeP t w → ((t', w') : VT × (Fin 2 → A)) ≠ hd m t w) :
    (netOf (W A)).inflow G (t', w') = 0 := by
  rw [inflow_eq' hm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [if_neg]
  rintro ⟨he, hh⟩
  exact h e.1 e.2 he hh

theorem outflow_zero (G : W A → ℝ) (t' : VT) (w' : Fin 2 → A)
    (h : ∀ (t : VT) (w : Fin 2 → A), edgeP t w → ((t', w') : VT × (Fin 2 → A)) ≠ tl m t w) :
    (netOf (W A)).outflow G (t', w') = 0 := by
  rw [outflow_eq' hm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [if_neg]
  rintro ⟨he, hh⟩
  exact h e.1 e.2 he hh

theorem inflow_enode (G : W A → ℝ) (w : Fin 2 → A) :
    (netOf (W A)).inflow G (.enode, w) = if realP w then G (.eS, w) else 0 := by
  rw [inflow_eq' hm, Finset.sum_eq_single ((.eS, w) : W A)]
  · simp [edgeP, hd]
  · rintro ⟨t, w''⟩ _ hne
    rw [if_neg]
    rintro ⟨he, hh⟩
    cases t <;> simp [hd, edgeP] at hh he
    exact hne (by rw [hh])
  · simp

theorem outflow_enode (G : W A → ℝ) (w : Fin 2 → A) :
    (netOf (W A)).outflow G (.enode, w) =
      if realP w then G (.eL, w) + G (.eR, w) else 0 := by
  rw [outflow_eq' hm, Finset.sum_eq_add ((.eL, w) : W A) ((.eR, w) : W A)]
  · by_cases hr : realP w <;> simp [edgeP, tl, hr]
  · simp
  · rintro ⟨t, w''⟩ _ ⟨h1, h2⟩
    rw [if_neg]
    rintro ⟨he, hh⟩
    cases t <;> simp [tl, edgeP] at hh he
    · exact h1 (by rw [hh])
    · exact h2 (by rw [hh])
  · simp
  · simp

theorem inflow_sigma (G : W A → ℝ) : (netOf (W A)).inflow G (.sigma, fun _ => m) = 0 :=
  inflow_zero hm G _ _ fun t w he hh => by cases t <;> simp [hd, edgeP] at hh he

theorem outflow_tau (G : W A → ℝ) : (netOf (W A)).outflow G (.tau, fun _ => m) = 0 :=
  outflow_zero hm G _ _ fun t w he hh => by cases t <;> simp [tl, edgeP] at hh he

theorem outflow_vtx (G : W A → ℝ) (a : A) :
    (netOf (W A)).outflow G (.vtx, fun _ => a) = G (.eT, fun _ => a) := by
  rw [outflow_eq' hm, Finset.sum_eq_single ((.eT, fun _ => a) : W A)]
  · simp [edgeP, tl]
  · rintro ⟨t, w''⟩ _ hne
    rw [if_neg]
    rintro ⟨he, hh⟩
    cases t <;> simp [tl, edgeP] at hh he
    apply hne
    have h1 : w'' 0 = a := (congrFun hh 0).symm
    have : w'' = fun _ => a := fin2_eq_const.mpr ⟨h1, he ▸ h1⟩
    rw [this]
  · simp

/-! ### The capacities -/

theorem cap_eS (w : Fin 2 → A) (hw : realP w) : (netOf (W A)).cap (.eS, w) = 1 := by
  change binNum MFLe MFPos (MFBit (A := W A) (.eS, w)) = 1
  have hset : {p : W A | MFPos p ∧ MFBit (A := W A) (.eS, w) p} = {((.pos, fun _ => m) : W A)} := by
    ext ⟨t', w'⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, w_pos, w_bit hm]
    constructor
    · rintro ⟨-, -, -, rfl, rfl⟩
      rfl
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [hw]
  have hrank : bitRank MFLe MFPos ((.pos, fun _ => m) : W A) = 0 := by
    rw [bitRank, Set.ncard_eq_zero]
    ext ⟨t', w'⟩
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, w_pos, w_le]
    rintro ⟨rfl, hle, hne⟩
    rcases hle with hlt | ⟨-, heq | ⟨j, -, hj⟩⟩
    · exact lt_irrefl _ hlt
    · exact hne (by simp only at heq; rw [heq])
    · exact absurd (hm (w' j)) (not_le.mpr hj)
  rw [binNum, hset, finsum_mem_singleton, hrank, pow_zero]

end Correct

section Flows

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

/-- The flow of a vertex cover, before the edges into the sink. -/
noncomputable def F0 (C : A → Prop) (e : W A) : ℝ :=
  match e.1 with
  | .eS => if realP e.2 then 1 else 0
  | .eL => if realP e.2 ∧ C (e.2 0) then 1 else 0
  | .eR => if realP e.2 ∧ ¬ C (e.2 0) then 1 else 0
  | _ => 0

/-- The flow of a vertex cover: each pair node sends its unit to a covering endpoint, and
each vertex forwards what it receives to the sink. -/
noncomputable def FC (C : A → Prop) (e : W A) : ℝ :=
  match e.1 with
  | .eT => if e.2 0 = e.2 1 then (netOf (W A)).inflow (F0 C) (.vtx, fun _ => e.2 0) else 0
  | _ => F0 C e

/-- The pair nodes. -/
def ENr (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] : Set (W A) :=
  (fun w => ((VT.enode, w) : W A)) '' {w | realP w}

/-- The vertex nodes of a set of vertices. -/
def VS (S : A → Prop) : Set (W A) := (fun a => ((VT.vtx, fun _ => a) : W A)) '' {a | S a}

theorem F0_nonneg (C : A → Prop) (e : W A) : 0 ≤ F0 C e := by
  obtain ⟨t, w⟩ := e
  cases t <;> simp only [F0] <;> (try split_ifs) <;> norm_num

theorem ncard_ENr : (ENr A).ncard = {w : Fin 2 → A | realP w}.ncard :=
  Set.ncard_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2

theorem ncard_VS (S : A → Prop) : (VS S).ncard = {a | S a}.ncard :=
  Set.ncard_image_of_injective _ fun _ _ h => congrFun (Prod.mk.inj h).2 0

theorem disjoint_ENr_VS (S : A → Prop) : Disjoint (ENr A) (VS S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, -, rfl⟩ ⟨a, -, h⟩
  exact absurd (Prod.mk.inj h).1 (by simp)

theorem kappa_set : {x : W A | MFKappa x} = ENr A ∪ VS MGMarked := by
  ext ⟨t, w⟩
  simp only [Set.mem_setOf_eq, w_kappa, Set.mem_union, ENr, VS, Set.mem_image]
  cases t <;> simp [kapP]
  constructor
  · rintro ⟨h01, hm⟩
    exact ⟨w 0, hm, fin2_eq_const.mpr ⟨rfl, h01.symm⟩ |>.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨rfl, ha⟩

theorem ncard_kappa' : {x : W A | MFKappa x}.ncard =
    {w : Fin 2 → A | realP w}.ncard + {a : A | MGMarked a}.ncard := by
  rw [kappa_set, Set.ncard_union_eq (disjoint_ENr_VS _) (Set.toFinite _) (Set.toFinite _),
    ncard_ENr, ncard_VS]

variable {m : A} (hm : ∀ y : A, m ≤ y)
include hm

theorem FC_nonneg (C : A → Prop) (e : W A) : 0 ≤ FC C e := by
  obtain ⟨t, w⟩ := e
  cases t <;> simp only [FC] <;> try exact F0_nonneg C _
  split_ifs
  · exact Net.inflow_nonneg _ (fun e _ => F0_nonneg C e) _
  · exact le_rfl

theorem inflow_FC_vtx (C : A → Prop) (a : A) :
    (netOf (W A)).inflow (FC C) (.vtx, fun _ => a) =
      (netOf (W A)).inflow (F0 C) (.vtx, fun _ => a) := by
  rw [inflow_eq' hm, inflow_eq' hm]
  refine Finset.sum_congr rfl fun ⟨t, w⟩ _ => ?_
  split_ifs with h
  · cases t <;> simp [hd] at h <;> rfl
  · rfl

theorem good_W : Good (netOf (W A)) (.sigma, fun _ => m) (.tau, fun _ => m) := by
  obtain ⟨s, t, hG⟩ := good_of_WF (w_WF hm)
  have hs : ((.sigma, fun _ => m) : W A) = s :=
    (hG.src_iff _).mp ((w_src hm _ _).mpr ⟨rfl, rfl⟩)
  have ht : ((.tau, fun _ => m) : W A) = t :=
    (hG.snk_iff _).mp ((w_snk hm _ _).mpr ⟨rfl, rfl⟩)
  rw [hs, ht]
  exact hG

theorem FC_isFlow (C : A → Prop) : (netOf (W A)).IsFlow (FC C) := by
  refine ⟨fun e _ => FC_nonneg hm C e, ?_, ?_⟩
  · rintro ⟨t, w⟩ he hinf
    change MFEdge (A := W A) (t, w) at he
    change ¬ MFInf (A := W A) (t, w) at hinf
    rw [w_edge] at he
    rw [w_inf] at hinf
    cases t <;> simp only [edgeP, infP, not_false_eq_true] at he hinf <;>
      try exact absurd he hinf
    rw [cap_eS hm w he]
    simp [FC, F0, he]
  · rintro ⟨t, w⟩ hv hs ht
    change MFNode (A := W A) (t, w) at hv
    change ¬ MFSrc (A := W A) (t, w) at hs
    change ¬ MFSnk (A := W A) (t, w) at ht
    rw [w_node] at hv
    rw [w_src hm] at hs
    rw [w_snk hm] at ht
    cases t
    · -- a vertex node
      by_cases h01 : w 0 = w 1
      · have hw : w = fun _ => w 0 := fin2_eq_const.mpr ⟨rfl, h01.symm⟩
        rw [hw, inflow_FC_vtx hm, outflow_vtx hm]
        simp [FC]
      · rw [inflow_zero hm, outflow_zero hm]
        · intro t' w' _ h
          cases t' <;> simp [tl] at h
          exact h01 (by rw [h])
        · intro t' w' _ h
          cases t' <;> simp [hd] at h
          · exact h01 (by rw [h])
          · exact h01 (by rw [h])
    · -- a pair node
      rw [inflow_enode hm, outflow_enode hm]
      split_ifs with hr
      · simp only [FC, F0, hr, true_and]
        by_cases hc : C (w 0) <;> simp [hc]
      · rfl
    · -- junk copies of the source
      rw [inflow_zero hm, outflow_zero hm]
      · intro t' w' he h
        cases t' <;> simp [tl, edgeP] at h he
        exact hs ⟨rfl, h⟩
      · intro t' w' _ h
        cases t' <;> simp [hd] at h
    · -- junk copies of the sink
      rw [inflow_zero hm, outflow_zero hm]
      · intro t' w' _ h
        cases t' <;> simp [tl] at h
      · intro t' w' he h
        cases t' <;> simp [hd, edgeP] at h he
        exact ht ⟨rfl, h⟩
    · exact absurd hv (by simp [nodeP])
    all_goals
      rw [inflow_zero hm, outflow_zero hm]
      · intro t' w' _ h
        cases t' <;> simp [tl] at h
      · intro t' w' _ h
        cases t' <;> simp [hd] at h

theorem FC_isMaxFlow (C : A → Prop) : (netOf (W A)).IsMaxFlow (FC C) := by
  refine (good_W hm).isMaxFlow_of_cut (fun x => x = ((.sigma, fun _ => m) : W A)) rfl
    (by simp) (FC_isFlow hm C) ?_ ?_ ?_
  · rintro ⟨t, w⟩ he ⟨v, rfl, htl⟩ -
    change MFTail (A := W A) (t, w) (.sigma, fun _ => m) at htl
    change ¬ MFInf (A := W A) (t, w)
    rw [w_tail hm] at htl
    rw [w_inf]
    cases t <;> simp [tl, edgeP, infP] at htl ⊢
  · rintro ⟨t, w⟩ he ⟨v, rfl, htl⟩ -
    change MFTail (A := W A) (t, w) (.sigma, fun _ => m) at htl
    rw [w_tail hm] at htl
    cases t <;> simp [tl, edgeP] at htl
    rw [cap_eS hm w htl]
    simp [FC, F0, htl]
  · rintro ⟨t, w⟩ he - ⟨v, rfl, hhd⟩
    change MFHead (A := W A) (t, w) (.sigma, fun _ => m) at hhd
    rw [w_head hm] at hhd
    cases t <;> simp [hd] at hhd

/-- The active vertices of the flow of a cover are pair nodes and cover vertices. -/
theorem FC_active (C : A → Prop) (hC : ∀ x y, x ≠ y → MGAdj x y → C x ∨ C y) (v : W A)
    (hv : (netOf (W A)).IsActive (FC C) v) : v ∈ ENr A ∪ VS C := by
  obtain ⟨⟨t1, w1⟩, -, hh1, hF1⟩ := Net.exists_of_inflow_pos _ hv.1
  obtain ⟨⟨t2, w2⟩, -, ht2, -⟩ := Net.exists_of_outflow_pos _ hv.2
  obtain ⟨t, w⟩ := v
  change MFHead (A := W A) (t1, w1) (t, w) at hh1
  change MFTail (A := W A) (t2, w2) (t, w) at ht2
  rw [w_head hm] at hh1
  rw [w_tail hm] at ht2
  obtain ⟨he1, hh1⟩ := hh1
  obtain ⟨-, ht2⟩ := ht2
  cases t1 <;> simp only [edgeP] at he1
  · -- through `σ → uv`
    simp only [hd, Prod.mk.injEq] at hh1
    rw [hh1.1, hh1.2]
    exact Or.inl ⟨w1, he1, rfl⟩
  · -- through `uv → u`
    simp only [hd, Prod.mk.injEq] at hh1
    rw [hh1.1, hh1.2]
    have hc : C (w1 0) := by
      by_contra hc
      exact hF1 (by simp [FC, F0, hc])
    exact Or.inr ⟨w1 0, hc, rfl⟩
  · -- through `uv → v`
    simp only [hd, Prod.mk.injEq] at hh1
    rw [hh1.1, hh1.2]
    have hc : ¬ C (w1 0) := by
      intro hc
      exact hF1 (by simp [FC, F0, hc])
    have hc' : C (w1 1) := (hC _ _ he1.2 he1.1).resolve_left hc
    exact Or.inr ⟨w1 1, hc', rfl⟩
  · -- through `u → τ`: the sink has no outgoing edge
    simp only [hd, Prod.mk.injEq] at hh1
    rw [hh1.1, hh1.2]
    rw [hh1.1, hh1.2] at ht2
    cases t2 <;> simp [tl] at ht2

theorem value_eq_out (G : W A → ℝ) : (netOf (W A)).value G =
    ∑ e : W A, if edgeP e.1 e.2 ∧ ((VT.sigma, fun _ => m) : W A) = tl m e.1 e.2 then G e else 0 := by
  rw [(good_W hm).value_eq, inflow_sigma hm, sub_zero, outflow_eq' hm]

/-- **Correctness of the reduction.** -/
theorem cover_iff_yes : CoverOn (MGAdj (A := A)) MGMarked ↔ (netOf (W A)).Yes := by
  constructor
  · rintro ⟨C, hC, hcard⟩
    refine ⟨FC C, FC_isMaxFlow hm C, ?_⟩
    have hsub : {v : W A | (netOf (W A)).node v ∧ (netOf (W A)).IsActive (FC C) v} ⊆
        ENr A ∪ VS C := fun v hv => FC_active hm C hC v hv.2
    calc _ ≤ (ENr A ∪ VS C).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (ENr A).ncard + (VS C).ncard := Set.ncard_union_le _ _
      _ = {w : Fin 2 → A | realP w}.ncard + {a | C a}.ncard := by rw [ncard_ENr, ncard_VS]
      _ ≤ {w : Fin 2 → A | realP w}.ncard + {a : A | MGMarked a}.ncard := by omega
      _ = _ := ncard_kappa'.symm
  · rintro ⟨F, hF, hcount⟩
    set N := netOf (W A)
    have hG := good_W hm
    have hFnn : ∀ e, N.edge e → 0 ≤ F e := hF.1.1
    -- every unit edge out of the source is saturated
    have hsat : ∀ w : Fin 2 → A, realP w → F (.eS, w) = 1 := by
      intro w hw
      set Fs : W A → ℝ := FC (fun _ => True)
      have hle : ∀ e ∈ (Finset.univ : Finset (W A)),
          (if edgeP e.1 e.2 ∧ ((VT.sigma, fun _ => m) : W A) = tl m e.1 e.2 then F e else 0) ≤
          (if edgeP e.1 e.2 ∧ ((VT.sigma, fun _ => m) : W A) = tl m e.1 e.2 then Fs e else 0) := by
        rintro ⟨t, w'⟩ -
        split_ifs with h
        · obtain ⟨he, htl⟩ := h
          cases t <;> simp [tl, edgeP] at he htl
          have h1 := hF.1.2.1 (.eS, w') ((w_edge _ _).mpr he)
            (show ¬ MFInf (A := W A) (.eS, w') by rw [w_inf]; simp [infP])
          rw [cap_eS hm w' he] at h1
          simp only [Fs, FC, F0, he, if_true]
          exact_mod_cast h1
        · exact le_rfl
      have hge := hF.2 Fs (FC_isFlow hm _)
      rw [value_eq_out hm, value_eq_out hm] at hge
      have heq := (Finset.sum_eq_sum_iff_of_le hle).mp
        (le_antisymm (Finset.sum_le_sum hle) hge) ((.eS, w) : W A) (Finset.mem_univ _)
      simp only [edgeP, tl, hw, true_and, if_true] at heq
      rw [heq]
      simp [Fs, FC, F0, hw]
    -- conservation at pair and vertex nodes
    have hcons : ∀ (t : VT) (w : Fin 2 → A), t = .enode ∨ t = .vtx →
        N.inflow F (t, w) = N.outflow F (t, w) := by
      intro t w ht
      refine hF.1.2.2 _ ?_ ?_ ?_
      · change MFNode (A := W A) (t, w)
        rw [w_node]
        rcases ht with rfl | rfl <;> simp [nodeP]
      · change ¬ MFSrc (A := W A) (t, w)
        rw [w_src hm]
        rcases ht with rfl | rfl <;> simp
      · change ¬ MFSnk (A := W A) (t, w)
        rw [w_snk hm]
        rcases ht with rfl | rfl <;> simp
    have hin_en : ∀ w : Fin 2 → A, realP w → N.inflow F (.enode, w) = 1 := fun w hw => by
      rw [inflow_enode hm, if_pos hw, hsat w hw]
    -- the cover
    set C : A → Prop := fun a => 0 < N.inflow F (.vtx, fun _ => a)
    have hC : ∀ x y, x ≠ y → MGAdj x y → C x ∨ C y := by
      intro x y hxy hadj
      have hw : realP ![x, y] := ⟨hadj, hxy⟩
      have h1 := hcons .enode ![x, y] (Or.inl rfl)
      rw [hin_en _ hw, outflow_enode hm, if_pos hw] at h1
      have hL := hFnn (.eL, ![x, y]) ((w_edge _ _).mpr hw)
      have hR := hFnn (.eR, ![x, y]) ((w_edge _ _).mpr hw)
      by_cases hpos : 0 < F (.eL, ![x, y])
      · left
        refine lt_of_lt_of_le hpos (Net.le_inflow N hFnn ((w_edge _ _).mpr hw) ?_)
        change MFHead (A := W A) (.eL, ![x, y]) (.vtx, fun _ => x)
        rw [w_head hm]
        exact ⟨hw, rfl⟩
      · right
        have : 0 < F (.eR, ![x, y]) := by linarith [not_lt.mp hpos]
        refine lt_of_lt_of_le this (Net.le_inflow N hFnn ((w_edge _ _).mpr hw) ?_)
        change MFHead (A := W A) (.eR, ![x, y]) (.vtx, fun _ => y)
        rw [w_head hm]
        exact ⟨hw, rfl⟩
    refine ⟨C, hC, ?_⟩
    -- the pair nodes and the cover vertices are active
    have hsub : ENr A ∪ VS C ⊆ {v : W A | N.node v ∧ N.IsActive F v} := by
      rintro _ (⟨w, hw, rfl⟩ | ⟨a, ha, rfl⟩)
      · refine ⟨(w_node _ _).mpr trivial, ?_, ?_⟩
        · rw [hin_en w hw]; norm_num
        · rw [← hcons _ _ (Or.inl rfl), hin_en w hw]; norm_num
      · refine ⟨(w_node _ _).mpr trivial, ha, ?_⟩
        rw [← hcons _ _ (Or.inr rfl)]
        exact ha
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq (disjoint_ENr_VS _) (Set.toFinite _) (Set.toFinite _), ncard_ENr,
      ncard_VS] at h1
    have h2 := hcount
    change _ ≤ {x : W A | MFKappa x}.ncard at h2
    rw [ncard_kappa'] at h2
    omega

end Flows

end MFProof
