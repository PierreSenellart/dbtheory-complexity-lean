import Proof.Interp

/-!
# The interpreted structures are well formed
-/

namespace Prop5

open FirstOrder Language Structure DescriptiveComplexity Problem OTree Spec

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

/-- An element of the output structure, from a raw tagged triple in the domain. -/
def mkOB (t : Tg) (w : Fin 3 → A) (h : DomRaw t w) : OB A := ⟨(t, w), (dom_iff t w).mpr h⟩

@[simp] theorem mkOB_tag (t : Tg) (w : Fin 3 → A) (h : DomRaw t w) : (mkOB t w h).1.1 = t := rfl
@[simp] theorem mkOB_w (t : Tg) (w : Fin 3 → A) (h : DomRaw t w) : (mkOB t w h).1.2 = w := rfl

theorem ob_ext' {t : Tg} {w w' : Fin 3 → A} {h : (interp.domFormula t).Realize w}
    {h' : (interp.domFormula t).Realize w'} (h0 : rk (w 0) = rk (w' 0))
    (h1 : rk (w 1) = rk (w' 1)) (h2 : rk (w 2) = rk (w' 2)) :
    (⟨(t, w), h⟩ : OB A) = ⟨(t, w'), h'⟩ :=
  ob_ext rfl h0 h1 h2

omit [Language.markedGraph.Structure A] in
theorem rk_le (x : A) : rk x ≤ Nat.card A - 1 := by
  have := rk_lt_card x
  omega

omit [Language.markedGraph.Structure A] in
/-- Three ranks. -/
theorem exists_vec (a b : A) (m : ℕ) (hm : m ≤ Nat.card A - 1) :
    ∃ w : Fin 3 → A, w 0 = a ∧ w 1 = b ∧ rk (w 2) = m := by
  have := rk_lt_card a
  obtain ⟨c, hc⟩ := exists_rk_eq (A := A) (m := m) (by omega)
  exact ⟨![a, b, c], rfl, rfl, hc⟩

theorem wf_bud (x y : OB A) : Bud x → ¬ Lab x ∧ ¬ FC x y ∧ ¬ FC y x ∧ ¬ NS x y ∧ ¬ NS y x ∧
    ¬ Pair x y ∧ ¬ Pair y x := by
  rw [bud_iff, lab_iff, fc_iff, fc_iff, ns_iff, ns_iff, pair_iff, pair_iff]
  obtain ⟨⟨tx, wx⟩, hx⟩ := x
  obtain ⟨⟨ty, wy⟩, hy⟩ := y
  dsimp only
  rintro rfl
  cases ty <;> simp [LabRaw, FCRaw, NSRaw, PairRaw]

theorem wf_fc_fun (x y z : OB A) (h1 : FC x y) (h2 : FC x z) : y = z := by
  rw [fc_iff] at h1 h2
  have dx := dom x; have dy := dom y; have dz := dom z
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h1 h2 dx dy dz
  cases tx <;> cases ty <;> simp only [FCRaw] at h1 <;> cases tz <;> simp only [FCRaw] at h2 <;>
    simp only [DomRaw, Edge, Eq2] at dx dy dz h1 h2 <;>
    first | (exfalso; omega) | exact ob_ext' (by omega) (by omega) (by omega)

theorem wf_ns_fun (x y z : OB A) (h1 : NS x y) (h2 : NS x z) : y = z := by
  rw [ns_iff] at h1 h2
  have dx := dom x; have dy := dom y; have dz := dom z
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h1 h2 dx dy dz
  cases tx <;> cases ty <;> simp only [NSRaw] at h1 <;> cases tz <;> simp only [NSRaw] at h2 <;>
    simp only [DomRaw, Edge, Eq2] at dx dy dz h1 h2 <;>
    first | (exfalso; omega) | exact ob_ext' (by omega) (by omega) (by omega)

theorem wf_fc_inj (x y z : OB A) (h1 : FC y x) (h2 : FC z x) : y = z := by
  rw [fc_iff] at h1 h2
  have dx := dom x; have dy := dom y; have dz := dom z
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h1 h2 dx dy dz
  cases tx <;> cases ty <;> simp only [FCRaw] at h1 <;> cases tz <;> simp only [FCRaw] at h2 <;>
    simp only [DomRaw, Edge, Eq2] at dx dy dz h1 h2 <;>
    first | (exfalso; omega) | exact ob_ext' (by omega) (by omega) (by omega)

theorem wf_ns_inj (x y z : OB A) (h1 : NS y x) (h2 : NS z x) : y = z := by
  rw [ns_iff] at h1 h2
  have dx := dom x; have dy := dom y; have dz := dom z
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h1 h2 dx dy dz
  cases tx <;> cases ty <;> simp only [NSRaw] at h1 <;> cases tz <;> simp only [NSRaw] at h2 <;>
    simp only [DomRaw, Edge, Eq2] at dx dy dz h1 h2 <;>
    first | (exfalso; omega) | exact ob_ext' (by omega) (by omega) (by omega)

theorem wf_fc_ns (x y z : OB A) (h1 : FC y x) : ¬ NS z x := by
  intro h2
  rw [fc_iff] at h1
  rw [ns_iff] at h2
  have dx := dom x; have dy := dom y; have dz := dom z
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h1 h2 dx dy dz
  cases tx <;> cases ty <;> simp only [FCRaw] at h1 <;> cases tz <;> simp only [NSRaw] at h2 <;>
    simp only [DomRaw, Edge, Eq2] at dx dy dz h1 h2 <;> omega

theorem wf_pair_roots (x y z : OB A) (h : Pair x y) :
    ¬ FC z x ∧ ¬ NS z x ∧ ¬ FC z y ∧ ¬ NS z y := by
  rw [pair_iff] at h
  rw [fc_iff, fc_iff, ns_iff, ns_iff]
  have dx := dom x; have dy := dom y; have dz := dom z
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h dx dy dz ⊢
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩ <;>
  cases tx <;> cases ty <;> simp only [PairRaw] at h <;> cases tz <;>
    simp only [FCRaw, NSRaw] at h1 <;> simp only [DomRaw, Edge, Eq2] at h dx dy dz h1 <;> omega

theorem wf_pair_fun (x y z : OB A) (h1 : Pair x y) (h2 : Pair x z) : y = z := by
  rw [pair_iff] at h1 h2
  have dx := dom x; have dy := dom y; have dz := dom z
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h1 h2 dx dy dz
  cases tx <;> cases ty <;> simp only [PairRaw] at h1 <;> cases tz <;> simp only [PairRaw] at h2 <;>
    simp only [DomRaw, Edge, Eq2] at dx dy dz h1 h2 <;>
    first | (exfalso; omega) | exact ob_ext' (by omega) (by omega) (by omega)

theorem wf_pair_inj (x y z : OB A) (h1 : Pair y x) (h2 : Pair z x) : y = z := by
  rw [pair_iff] at h1 h2
  have dx := dom x; have dy := dom y; have dz := dom z
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h1 h2 dx dy dz
  cases tx <;> cases ty <;> simp only [PairRaw] at h1 <;> cases tz <;> simp only [PairRaw] at h2 <;>
    simp only [DomRaw, Edge, Eq2] at dx dy dz h1 h2 <;>
    first | (exfalso; omega) | exact ob_ext' (by omega) (by omega) (by omega)

theorem wf_pair_side (x y z : OB A) (h1 : Pair x y) : ¬ Pair z x := by
  intro h2
  rw [pair_iff] at h1 h2
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y; obtain ⟨⟨tz, wz⟩, hz⟩ := z
  dsimp only at h1 h2
  cases tx <;> cases ty <;> simp only [PairRaw] at h1 <;> cases tz <;> simp [PairRaw] at h2

theorem wf_ns_pred (x y : OB A) (h : NS x y) : ∃ z, FC z x ∨ NS z x := by
  rw [ns_iff] at h
  have dx := dom x
  obtain ⟨⟨tx, wx⟩, hx⟩ := x; obtain ⟨⟨ty, wy⟩, hy⟩ := y
  dsimp only at h dx
  cases tx <;> cases ty <;> simp only [NSRaw] at h
  case sl.sp =>
    refine ⟨mkOB .sp wx (by simp only [DomRaw] at dx ⊢; exact dx.1), Or.inl ?_⟩
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
  case cs0.sp =>
    refine ⟨mkOB .sp ![wx 0, wx 1, wx 0] (by simp only [DomRaw] at dx ⊢; simpa using dx), Or.inl ?_⟩
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2, h.2.1]
  case cs1.sp =>
    refine ⟨mkOB .sp ![wx 0, wx 1, wx 1] (by simp only [DomRaw] at dx ⊢; simpa using dx), Or.inl ?_⟩
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2, h.2.1]
  case cl0.cs0 =>
    refine ⟨mkOB .cs0 wx (by simp only [DomRaw] at dx ⊢; exact dx), Or.inl ?_⟩
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
  case cl1.cs1 =>
    refine ⟨mkOB .cs1 wx (by simp only [DomRaw] at dx ⊢; exact dx), Or.inl ?_⟩
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
  case cl2.cs2 =>
    refine ⟨mkOB .cs2 wx (by simp only [DomRaw] at dx ⊢; exact dx), Or.inl ?_⟩
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]

theorem wf_roots (x : OB A) (hb : ¬ Bud x) (hr : ∀ z, ¬ FC z x ∧ ¬ NS z x) :
    ∃ y, Pair x y ∨ Pair y x := by
  rw [bud_iff] at hb
  have dx := dom x
  obtain ⟨⟨tx, wx⟩, hx⟩ := x
  dsimp only at hb dx
  have h0 := rk_le (wx 0)
  have h1 := rk_le (wx 1)
  have h2 := rk_le (wx 2)
  obtain ⟨m0, hm0⟩ := exists_rk_eq (A := A) (m := 0) (by have := rk_lt_card (wx 0); omega)
  obtain ⟨pr, hpr⟩ := exists_rk_eq (A := A) (m := rk (wx 2) - 1)
    (by have := rk_lt_card (wx 2); omega)
  cases tx
  case dS =>
    exact ⟨mkOB .dT wx dx, Or.inl (by apply (pair_iff _ _).mpr; simp [PairRaw, mkOB])⟩
  case dT =>
    exact ⟨mkOB .dS wx dx, Or.inr (by apply (pair_iff _ _).mpr; simp [PairRaw, mkOB])⟩
  case bud => exact absurd rfl hb
  case sp =>
    by_cases hz : rk (wx 2) = 0
    · exact ⟨mkOB .cs2 wx (by simp only [DomRaw] at dx ⊢; exact dx), Or.inl (by apply (pair_iff _ _).mpr; simp [PairRaw, Eq2, hz])⟩
    · exfalso
      simp only [DomRaw, Edge] at dx
      by_cases ha : rk pr = rk (wx 0)
      · refine (hr (mkOB .cs0 ![wx 0, wx 1, m0] (by simpa [DomRaw, Edge] using dx))).2 ?_
        apply (ns_iff _ _).mpr; simp [NSRaw, Eq2, hm0]; omega
      · by_cases hb' : rk pr = rk (wx 1)
        · refine (hr (mkOB .cs1 ![wx 0, wx 1, m0] (by simpa [DomRaw, Edge] using dx))).2 ?_
          apply (ns_iff _ _).mpr; simp [NSRaw, Eq2, hm0]; omega
        · refine (hr (mkOB .sl ![wx 0, wx 1, pr]
            (by simp [DomRaw, Edge]; exact ⟨dx, ha, hb'⟩))).2 ?_
          apply (ns_iff _ _).mpr; simp [NSRaw, Eq2]; omega
  case sl =>
    exfalso
    refine (hr (mkOB .sp wx (by simp only [DomRaw] at dx ⊢; exact dx.1))).1 ?_
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
  case cs0 =>
    exfalso
    by_cases hz : rk (wx 2) = 0
    · refine (hr (mkOB .sp ![wx 0, wx 1, wx 0] (by simp only [DomRaw] at dx ⊢; simpa using dx))).1 ?_
      apply (fc_iff _ _).mpr; simp [FCRaw, Eq2, hz]
    · refine (hr (mkOB .cl0 ![wx 0, wx 1, pr] (by simp only [DomRaw] at dx ⊢; simpa using dx))).2 ?_
      apply (ns_iff _ _).mpr; simp [NSRaw, Eq2]; omega
  case cs1 =>
    exfalso
    by_cases hz : rk (wx 2) = 0
    · refine (hr (mkOB .sp ![wx 0, wx 1, wx 1] (by simp only [DomRaw] at dx ⊢; simpa using dx))).1 ?_
      apply (fc_iff _ _).mpr; simp [FCRaw, Eq2, hz]
    · refine (hr (mkOB .cl1 ![wx 0, wx 1, pr] (by simp only [DomRaw] at dx ⊢; simpa using dx))).2 ?_
      apply (ns_iff _ _).mpr; simp [NSRaw, Eq2]; omega
  case cs2 =>
    by_cases hz : rk (wx 2) = 0
    · exact ⟨mkOB .sp wx (by simp only [DomRaw] at dx ⊢; exact dx), Or.inr (by apply (pair_iff _ _).mpr; simp [PairRaw, Eq2, hz])⟩
    · exfalso
      refine (hr (mkOB .cl2 ![wx 0, wx 1, pr] (by simp only [DomRaw] at dx ⊢; simpa using dx))).2 ?_
      apply (ns_iff _ _).mpr; simp [NSRaw, Eq2]; omega
  case cl0 =>
    exfalso
    refine (hr (mkOB .cs0 wx (by simp only [DomRaw] at dx ⊢; exact dx))).1 ?_
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
  case cl1 =>
    exfalso
    refine (hr (mkOB .cs1 wx (by simp only [DomRaw] at dx ⊢; exact dx))).1 ?_
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]
  case cl2 =>
    exfalso
    refine (hr (mkOB .cs2 wx (by simp only [DomRaw] at dx ⊢; exact dx))).1 ?_
    apply (fc_iff _ _).mpr; simp [FCRaw, Eq2]

/-- **The output structures are well formed.** -/
theorem wf_ob : WF (OB A) :=
  ⟨wf_bud, wf_fc_fun, wf_ns_fun, wf_fc_inj, wf_ns_inj, wf_fc_ns, wf_ns_pred, wf_pair_roots,
    wf_roots, wf_pair_fun, wf_pair_inj, wf_pair_side⟩

end Prop5
