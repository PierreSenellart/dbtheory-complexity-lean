import Proof.MemComp1

/-!
# Membership in NP: completeness, the match relation

From a valuation `θ` and the nodes `yv`, `yv'` at which the patterns are matched, the match
relation `Mrel` is defined top-down: a root is mapped to its chosen node, and a child `u`
of a pattern node `pu` mapped to `pc` is mapped to the segment of the children of `pc` that
`u` captures.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF

section Mrel

variable {S : FinPresentation L} (θ : Valuation)

/-- The segment of the children of `pc` captured by the child `u` of `pu`. -/
noncomputable def segOf (pu pc u : Fin S.card) : List (Fin S.card) :=
  ((segs θ (kids S pu) (kids S pc))[(kids S pu).idxOf u]?).getD []

theorem segs_sub : ∀ (ks ds : List (Fin S.card)), ∀ l ∈ segs θ ks ds, ∀ c ∈ l, c ∈ ds
  | [], _, l, hl, _, _ => by simp [segs] at hl
  | k :: ks, ds, l, hl, c, hc => by
    simp only [segs, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact List.mem_of_mem_take hc
    · exact List.mem_of_mem_drop (segs_sub ks _ l hl c hc)

theorem mem_segOf {pu pc u c : Fin S.card} (h : c ∈ segOf θ pu pc u) : Ch S pc c := by
  unfold segOf at h
  cases hs : (segs θ (kids S pu) (kids S pc))[(kids S pu).idxOf u]? with
  | none => rw [hs] at h; simp at h
  | some l =>
    rw [hs] at h
    simp only [Option.getD_some] at h
    exact (mem_kids S).mp (segs_sub θ _ _ l (List.mem_of_getElem? hs) c h)

theorem segOf_eq {pu pc u : Fin S.card} (hu : u ∈ kids S pu) :
    segOf θ pu pc u = (segs θ (kids S pu) (kids S pc))[(kids S pu).idxOf u]'(by
      rw [segs_length]; exact List.idxOf_lt_length_of_mem hu) := by
  unfold segOf
  rw [List.getElem?_eq_getElem]
  rfl

variable (rB rH yv yv' : Fin S.card)

/-- The match relation. -/
def Mrel (u c : Fin S.card) : Prop :=
  (u = rB ∧ c = yv) ∨ (u = rH ∧ c = yv') ∨
    ∃ pu, ∃ _ : pu < u, Ch S pu u ∧ ∃ pc, Mrel pu pc ∧ c ∈ segOf θ pu pc u
termination_by u.val
decreasing_by
  rename_i h
  exact h

variable {θ rB rH yv yv'}

theorem mrel_iff (hw : WF S) (u c : Fin S.card) : Mrel θ rB rH yv yv' u c ↔
    (u = rB ∧ c = yv) ∨ (u = rH ∧ c = yv') ∨
      ∃ pu, Ch S pu u ∧ ∃ pc, Mrel θ rB rH yv yv' pu pc ∧ c ∈ segOf θ pu pc u := by
  rw [Mrel.eq_1]
  constructor
  · rintro (h | h | ⟨pu, -, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨pu, h1, h2⟩)
  · rintro (h | h | ⟨pu, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨pu, hw.ch_lt _ _ h1, h1, h2⟩)

end Mrel

/-! ### Completeness -/

section Comp

open Classical

variable {S : FinPresentation L} (hw : WF S) {θ : Valuation} {v : List ℕ}
  {rB rH rS rT yv yv' : Fin S.card}
  (hB : IsRootOf S .body rB) (hH : IsRootOf S .head rH) (hS : IsRootOf S .src rS)
  (hT : IsRootOf S .tgt rT)
  (hyv : nodeAt S rS v = some yv) (hyv' : nodeAt S rT v = some yv')
  (hWB : Pattern.WellFormed (tau S (plabOf S) rB)) (hWH : Pattern.WellFormed (tau S (plabOf S) rH))
  (hMB : MatchesWithRoot θ (tau S (plabOf S) rB) (tau S (numOf S) rS) v)
  (hMH : MatchesWithRoot θ (tau S (plabOf S) rH) (tau S (numOf S) rT) v)

local notation "MR" => Mrel θ rB rH yv yv'

include hw hB hH hWB hWH in
theorem c_leaves (u : Fin S.card) (h : kT S u ∨ kI S u) : kids S u = [] := by
  have hpat : srtOf S u = .body ∨ srtOf S u = .head :=
    (hw.kind_iff u).mpr (by rcases h with h | h <;> simp [h])
  have key : ∀ r, Pattern.WellFormed (tau S (plabOf S) r) → Desc S r u → kids S u = [] := by
    intro r hW hd
    have hs := (mem_subtrees hw (plabOf S) r (tau S (plabOf S) u)).mpr ⟨u, hd, rfl⟩
    have := hW _ hs (by
      rw [label_tau hw]
      rcases h with h | h
      · rw [plab_kT hw u h]; trivial
      · rw [plab_kI hw u h]; trivial)
    rw [children_tau hw, List.map_eq_nil_iff] at this
    exact this
  rcases hpat with hp | hp
  · exact key rB hWB (desc_root hw hB u hp)
  · exact key rH hWH (desc_root hw hH u hp)

include hw in
theorem root_match {r t y : Fin S.card}
    (hm : MatchesWithRoot θ (tau S (plabOf S) r) (tau S (numOf S) t) v) (hy : nodeAt S t v = some y)
    (hl : kI S r → kids S r = []) :
    (kI S r → v ≠ [] ∧ θ.intVal (numOf S r) = [tau S (numOf S) y]) ∧
      (¬ kI S r → Matches θ (tau S (plabOf S) r) (tau S (numOf S) y)) := by
  rw [matchesWithRoot_iff] at hm
  obtain ⟨s, hs, hm⟩ := hm
  rw [subtreeAt_tau hw, hy, Option.map_some, Option.some.injEq] at hs
  subst hs
  constructor
  · intro hI
    rcases hm with ⟨Z, hZ, h1, h2⟩ | ⟨h, -⟩
    · rw [tau_eq hw, plab_kI hw r hI] at hZ
      have := (OTree.node.inj hZ).1
      simp only [PLabel.intVar.injEq] at this
      rw [this]
      exact ⟨h1, h2⟩
    · exfalso
      apply h (numOf S r) []
      rw [tau_eq hw, plab_kI hw r hI, hl hI]; rfl
  · intro hI
    rcases hm with ⟨Z, hZ, -⟩ | ⟨-, h⟩
    · rw [tau_eq hw] at hZ
      exact absurd (OTree.node.inj hZ).1 (plab_not_int r hI Z)
    · exact h

include hw in
theorem seg_facts {pu pc : Fin S.card} (hm : Matches θ (tau S (plabOf S) pu) (tau S (numOf S) pc))
    (hk : kS S pu ∨ kN S pu) (hl : ∀ k ∈ kids S pu, kI S k → kids S k = []) :
    (segs θ (kids S pu) (kids S pc)).flatten = kids S pc ∧ ∀ u ∈ kids S pu,
      (kI S u → (segOf θ pu pc u).map (tau S (numOf S)) = θ.intVal (numOf S u)) ∧
      (¬ kI S u → ∃ c, segOf θ pu pc u = [c] ∧ Matches θ (tau S (plabOf S) u) (tau S (numOf S) c)) := by
  have hseq : MatchesSeq θ ((kids S pu).map (tau S (plabOf S))) ((kids S pc).map (tau S (numOf S))) := by
    rw [tau_eq hw _ pu] at hm
    rcases hk with hk | hk
    · rw [plab_kS hw pu hk] at hm
      obtain ⟨ds, hds, hs⟩ := inv_sym hm
      rw [tau_eq hw] at hds
      rw [(OTree.node.inj hds).2]; exact hs
    · rw [plab_kN hw pu hk] at hm
      obtain ⟨ds, hds, hs⟩ := inv_nvar hm
      rw [tau_eq hw] at hds
      rw [(OTree.node.inj hds).2]; exact hs
  obtain ⟨h1, h2⟩ := decomp θ hw (kids S pu) (kids S pc) hl hseq
  refine ⟨h1, fun u hu => ?_⟩
  have hi := List.idxOf_lt_length_of_mem hu
  have hg : (kids S pu)[(kids S pu).idxOf u] = u := List.getElem_idxOf hi
  rw [segOf_eq θ hu]
  have := h2 _ hi
  simp only [hg] at this
  exact this

include hw hB hH hWB hWH in
theorem mr_kind {pu : Fin S.card} (hpat : Bd S pu ∨ Hd S pu) {u : Fin S.card} (hu : Ch S pu u) :
    kS S pu ∨ kN S pu := by
  have hl := c_leaves hw hB hH hWB hWH
  have hnl : ¬ (kT S pu ∨ kI S pu) := by
    intro h
    have := hl pu h
    have hm : u ∈ kids S pu := (mem_kids S).mpr hu
    rw [this] at hm
    simp at hm
  rcases kind_of_pat hw pu hpat with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (Or.inl h) hnl
  · exact absurd (Or.inr h) hnl

include hw in
theorem kind_excl {u : Fin S.card} (h : kS S u ∨ kN S u) : ¬ kI S u := by
  rcases h with h | h
  · exact (hw.kind_sym u h).2.2
  · exact (hw.kind_nvar u h).2

include hB hH in
theorem rB_ne_rH : rB ≠ rH := by
  intro h
  have h1 := hB.1
  rw [h, hH.1] at h1
  exact absurd h1 (by simp)

include hw hB hH hS hT hyv hyv' hWB hWH hMB hMH

/-- Matched pairs are typed and match. -/
theorem mr_match : ∀ u c, MR u c → ((Bd S u ∧ Sr S c) ∨ (Hd S u ∧ Tg S c)) ∧
    (¬ kI S u → Matches θ (tau S (plabOf S) u) (tau S (numOf S) c)) := by
  intro u
  induction u using WellFounded.induction (r := fun a b : Fin S.card => a < b)
    Finite.to_wellFoundedLT with
  | _ u ih =>
    intro c hc
    rw [mrel_iff hw] at hc
    have hl := c_leaves hw hB hH hWB hWH
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨pu, hpu, pc, hpc, hcs⟩
    · refine ⟨Or.inl ⟨(hw.body_iff _).mpr hB.1, (hw.src_iff _).mpr ?_⟩,
        (root_match hw hMB hyv (fun h => hl _ (Or.inr h))).2⟩
      exact (desc_srt hw (nodeAt_desc hw v rS _ hyv).1).symm.trans hS.1
    · refine ⟨Or.inr ⟨(hw.head_iff _).mpr hH.1, (hw.tgt_iff _).mpr ?_⟩,
        (root_match hw hMH hyv' (fun h => hl _ (Or.inr h))).2⟩
      exact (desc_srt hw (nodeAt_desc hw v rT _ hyv').1).symm.trans hT.1
    · obtain ⟨htyp, hmt⟩ := ih pu (hw.ch_lt _ _ hpu) pc hpc
      have hpc' := mem_segOf θ hcs
      have hsu := hw.ch_srt _ _ hpu
      have hsc := hw.ch_srt _ _ hpc'
      refine ⟨?_, ?_⟩
      · rcases htyp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨(hw.body_iff _).mpr (hsu.1.symm.trans ((hw.body_iff _).mp h1)),
            (hw.src_iff _).mpr (hsc.1.symm.trans ((hw.src_iff _).mp h2))⟩
        · right
          exact ⟨(hw.head_iff _).mpr (hsu.1.symm.trans ((hw.head_iff _).mp h1)),
            (hw.tgt_iff _).mpr (hsc.1.symm.trans ((hw.tgt_iff _).mp h2))⟩
      · intro hI
        have hnl : ¬ (kT S pu ∨ kI S pu) := by
          intro h
          have := hl pu h
          have hm : u ∈ kids S pu := (mem_kids S).mpr hpu
          rw [this] at hm
          simp at hm
        have hpat : Bd S pu ∨ Hd S pu := by
          rcases htyp with h | h
          · exact Or.inl h.1
          · exact Or.inr h.1
        have hk : kS S pu ∨ kN S pu := by
          rcases kind_of_pat hw pu hpat with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (Or.inl h) hnl
          · exact absurd (Or.inr h) hnl
        have hm := hmt (fun h => hnl (Or.inr h))
        obtain ⟨-, h2⟩ := seg_facts hw hm hk (fun k _ h => hl k (Or.inr h))
        obtain ⟨c0, hc0, hmc⟩ := (h2 u ((mem_kids S).mpr hpu)).2 hI
        rw [hc0, List.mem_singleton] at hcs
        rw [hcs]
        exact hmc

theorem mr_pat (u c : Fin S.card) (h : MR u c) : Bd S u ∨ Hd S u := by
  rcases (mr_match hw hB hH hS hT hyv hyv' hWB hWH hMB hMH u c h).1 with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Uniqueness of the image of a node that is not an interval variable. -/
theorem mr_sing : ∀ u c c', MR u c → MR u c' → ¬ kI S u → c = c' := by
  intro u
  induction u using WellFounded.induction (r := fun a b : Fin S.card => a < b)
    Finite.to_wellFoundedLT with
  | _ u ih =>
    intro c c' hc hc' hI
    have hne := rB_ne_rH hB hH
    rw [mrel_iff hw] at hc hc'
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨pu, hpu, pc, hpc, hcs⟩ <;>
      rcases hc' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨pu', hpu', pc', hpc', hcs'⟩
    · rfl
    · exact absurd h1 hne
    · exact absurd hpu' (hB.2.1 pu')
    · exact absurd h1.symm hne
    · rfl
    · exact absurd hpu' (hH.2.1 pu')
    · rw [h1] at hpu; exact absurd hpu (hB.2.1 pu)
    · rw [h1] at hpu; exact absurd hpu (hH.2.1 pu)
    · have e1 := hw.par_uniq _ _ _ hpu' hpu
      rw [e1] at hpc' hcs'
      have hpat := mr_pat hw hB hH hS hT hyv hyv' hWB hWH hMB hMH pu pc hpc
      have hk := mr_kind hw hB hH hWB hWH hpat hpu
      have e2 := ih pu (hw.ch_lt _ _ hpu) pc pc' hpc hpc' (kind_excl hw hk)
      rw [← e2] at hcs'
      have hm := (mr_match hw hB hH hS hT hyv hyv' hWB hWH hMB hMH pu pc hpc).2 (kind_excl hw hk)
      obtain ⟨-, h2⟩ := seg_facts hw hm hk (fun k _ h => c_leaves hw hB hH hWB hWH k (Or.inr h))
      obtain ⟨c0, hc0, -⟩ := (h2 u ((mem_kids S).mpr hpu)).2 hI
      rw [hc0, List.mem_singleton] at hcs hcs'
      rw [hcs, hcs']

/-- Every pattern node that is not an interval variable is matched. -/
theorem mr_exists : ∀ u, (Bd S u ∨ Hd S u) → ¬ kI S u → ∃ c, MR u c := by
  intro u
  induction u using WellFounded.induction (r := fun a b : Fin S.card => a < b)
    Finite.to_wellFoundedLT with
  | _ u ih =>
    intro hpat hI
    by_cases h1 : u = rB
    · exact ⟨yv, (mrel_iff hw _ _).mpr (Or.inl ⟨h1, rfl⟩)⟩
    by_cases h2 : u = rH
    · exact ⟨yv', (mrel_iff hw _ _).mpr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
    have hpar : ∃ pu, Ch S pu u := by
      rcases hpat with h | h
      · exact par_exists_of_not_root hw hB u ((hw.body_iff u).mp h) h1
      · exact par_exists_of_not_root hw hH u ((hw.head_iff u).mp h) h2
    obtain ⟨pu, hpu⟩ := hpar
    have hsrt := (hw.ch_srt _ _ hpu).1
    have hpat' : Bd S pu ∨ Hd S pu := by
      rcases hpat with h | h
      · exact Or.inl ((hw.body_iff _).mpr (hsrt.trans ((hw.body_iff _).mp h)))
      · exact Or.inr ((hw.head_iff _).mpr (hsrt.trans ((hw.head_iff _).mp h)))
    have hk := mr_kind hw hB hH hWB hWH hpat' hpu
    obtain ⟨pc, hpc⟩ := ih pu (hw.ch_lt _ _ hpu) hpat' (kind_excl hw hk)
    have hm := (mr_match hw hB hH hS hT hyv hyv' hWB hWH hMB hMH pu pc hpc).2 (kind_excl hw hk)
    obtain ⟨-, h2⟩ := seg_facts hw hm hk (fun k _ h => c_leaves hw hB hH hWB hWH k (Or.inr h))
    obtain ⟨c0, hc0, -⟩ := (h2 u ((mem_kids S).mpr hpu)).2 hI
    exact ⟨c0, (mrel_iff hw _ _).mpr (Or.inr (Or.inr ⟨pu, hpu, pc, hpc, by rw [hc0]; simp⟩))⟩

omit hw hB hH hS hT hyv hyv' hWB hWH hMB hMH in
theorem segs_pairwise {ks ds : List (Fin S.card)} (hds : ds.Pairwise (· < ·))
    (hf : (segs θ ks ds).flatten = ds) :
    (segs θ ks ds).Pairwise (fun l₁ l₂ => ∀ a ∈ l₁, ∀ b ∈ l₂, a < b) ∧
      ∀ l ∈ segs θ ks ds, l.Pairwise (· < ·) := by
  rw [← hf, List.pairwise_flatten] at hds
  exact ⟨hds.2, hds.1⟩

/-- The image of an interval variable. -/
theorem mr_block : ∀ u, (Bd S u ∨ Hd S u) → kI S u →
    (block MR u).map (tau S (numOf S)) = θ.intVal (numOf S u) := by
  intro u hpat hI
  have hl := c_leaves hw hB hH hWB hWH
  by_cases h1 : u = rB
  · rw [h1] at hI ⊢
    have : block MR rB = [yv] := by
      apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (block_pairwise u) (by simp)
      intro c
      rw [mem_block, List.mem_singleton, mrel_iff hw]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨pu, hpu, -⟩)
        · exact h
        · exact absurd h (rB_ne_rH hB hH)
        · exact absurd hpu (hB.2.1 pu)
      · intro h; exact Or.inl ⟨rfl, h⟩
    rw [this, ((root_match hw hMB hyv (fun h => hl _ (Or.inr h))).1 hI).2]
    rfl
  by_cases h2 : u = rH
  · rw [h2] at hI ⊢
    have : block MR rH = [yv'] := by
      apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (block_pairwise u) (by simp)
      intro c
      rw [mem_block, List.mem_singleton, mrel_iff hw]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨pu, hpu, -⟩)
        · exact absurd h.symm (rB_ne_rH hB hH)
        · exact h
        · exact absurd hpu (hH.2.1 pu)
      · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    rw [this, ((root_match hw hMH hyv' (fun h => hl _ (Or.inr h))).1 hI).2]
    rfl
  have hpar : ∃ pu, Ch S pu u := by
    rcases hpat with h | h
    · exact par_exists_of_not_root hw hB u ((hw.body_iff u).mp h) h1
    · exact par_exists_of_not_root hw hH u ((hw.head_iff u).mp h) h2
  obtain ⟨pu, hpu⟩ := hpar
  have hsrt := (hw.ch_srt _ _ hpu).1
  have hpat' : Bd S pu ∨ Hd S pu := by
    rcases hpat with h | h
    · exact Or.inl ((hw.body_iff _).mpr (hsrt.trans ((hw.body_iff _).mp h)))
    · exact Or.inr ((hw.head_iff _).mpr (hsrt.trans ((hw.head_iff _).mp h)))
  have hk := mr_kind hw hB hH hWB hWH hpat' hpu
  obtain ⟨pc, hpc⟩ := mr_exists hw hB hH hS hT hyv hyv' hWB hWH hMB hMH pu hpat' (kind_excl hw hk)
  have hm := (mr_match hw hB hH hS hT hyv hyv' hWB hWH hMB hMH pu pc hpc).2 (kind_excl hw hk)
  obtain ⟨hf, h3⟩ := seg_facts hw hm hk (fun k _ h => hl k (Or.inr h))
  have hu := (mem_kids S).mpr hpu
  have : block MR u = segOf θ pu pc u := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (block_pairwise u)
    · rw [segOf_eq θ hu]
      exact (segs_pairwise (kids_pairwise S pc) hf).2 _ (List.getElem_mem _)
    · intro c
      rw [mem_block, mrel_iff hw]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨pu', hpu', pc', hpc', hc⟩)
        · exact absurd h h1
        · exact absurd h h2
        · have e1 := hw.par_uniq _ _ _ hpu' hpu
          rw [e1] at hpc' hc
          have e2 := mr_sing hw hB hH hS hT hyv hyv' hWB hWH hMB hMH pu pc' pc hpc' hpc
            (kind_excl hw hk)
          rw [e2] at hc
          exact hc
      · intro hc
        exact Or.inr (Or.inr ⟨pu, hpu, pc, hpc, hc⟩)
  rw [this]
  exact (h3 u hu).1 hI

end Comp

end PF
