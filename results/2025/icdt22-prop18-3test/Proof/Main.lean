import Proof.Struct

/-!
# The reduction

The interpreted structure of an input `A` satisfies the generic tree description, hence is well
formed and represents the instance `instOf fillS`, which is testable iff the `∃SO[new]`
kernel has no model over `A`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

noncomputable section

open Classical

namespace KSetup

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (S : KSetup L)
variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The interpreted structure. -/
abbrev N : Type := S.interp.MapRel A

variable {A}

/-- The raw node of an element. -/
def raw (a : S.N A) : S.Raw A := (a.1.1.1.1, a.1.1.2, a.1.2)

theorem raw_valid (a : S.N A) : S.ValidR (S.raw a) :=
  ⟨a.1.1.1.2, (S.realize_domF a.1.1 a.1.2).mp a.2⟩

theorem raw_injective : Function.Injective (S.raw (A := A)) := by
  rintro ⟨⟨⟨⟨p, hp⟩, κ⟩, x⟩, hx⟩ ⟨⟨⟨⟨q, hq⟩, κ'⟩, y⟩, hy⟩ h
  simp only [raw, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- The element of a valid raw node. -/
def ofRaw (r : S.Raw A) (h : S.ValidR r) : S.N A :=
  ⟨((⟨r.1, h.1⟩, r.2.1), r.2.2), (S.realize_domF (⟨r.1, h.1⟩, r.2.1) r.2.2).mpr h.2⟩

@[simp] theorem raw_ofRaw (r : S.Raw A) (h : S.ValidR r) : S.raw (S.ofRaw r h) = r := rfl

theorem rkey_injective : Function.Injective (S.rkey (A := A)) := by
  rintro ⟨p, κ, x⟩ ⟨q, κ', y⟩ h
  simp only [rkey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, hk⟩, rfl⟩ := h
  rw [Kind.key_injective hk]

instance : LinearOrder (S.N A) :=
  LinearOrder.lift' (fun a => S.rkey (S.raw a)) (S.rkey_injective.comp S.raw_injective)

theorem N_lt_iff (a b : S.N A) : a < b ↔ S.rkey (S.raw a) < S.rkey (S.raw b) := Iff.rfl

theorem N_le_iff (a b : S.N A) : a ≤ b ↔ S.rkey (S.raw a) ≤ S.rkey (S.raw b) := Iff.rfl

theorem tupLeLex_iff (x y : Fin S.dim → A) : tupLeLex x y ↔ toLex x ≤ toLex y := by
  rw [le_iff_lt_or_eq, tupLeLex]
  constructor
  · rintro (rfl | h)
    · right; rfl
    · left; exact h
  · rintro (h | h)
    · right; exact h
    · left; exact toLex.injective h

theorem le_iff (a b : S.N A) : Spec.Le a b ↔ a ≤ b := by
  rw [Spec.Le, RelFOInterpretation.relMap_mapRel]
  change (lexLeF L S.dim a.1.1 b.1.1).Realize _ ↔ _
  rw [realize_lexLeF, N_le_iff]
  simp only [tagTupleLe, rkey, raw, Prod.Lex.toLex_le_toLex, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  rw [tupLeLex_iff]
  have e1 : a.1.1 < b.1.1 ↔ toLex (a.1.1.1.1, a.1.1.2.key) < toLex (b.1.1.1.1, b.1.1.2.key) :=
    Iff.rfl
  have e2 : a.1.1 = b.1.1 ↔ toLex (a.1.1.1.1, a.1.1.2.key) = toLex (b.1.1.1.1, b.1.1.2.key) :=
    S.tagKey_injective.eq_iff.symm
  rw [e1, e2]

theorem child_iff_raw (a b : S.N A) :
    Spec.Child a b ↔ S.childR (S.raw a).1 (S.raw a).2.1 (S.raw a).2.2
      (S.raw b).1 (S.raw b).2.1 (S.raw b).2.2 := by
  rw [Spec.Child, RelFOInterpretation.relMap_mapRel]
  change (S.childF a.1.1 b.1.1).Realize _ ↔ _
  rw [realize_childF]
  rfl

theorem lab_iff_raw (t : Tok) (a : S.N A) :
    Spec.Lab t a ↔ S.labOf (S.raw a).1 (S.raw a).2.1 = t := by
  rw [Spec.Lab, RelFOInterpretation.relMap_mapRel]
  change (if S.labOf a.1.1.1.1 a.1.1.2 = t then ⊤ else ⊥ :
    (L.sum Language.order).Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h, raw]

/-- The tree of an element. -/
def τ (a : S.N A) : RT := S.τR (S.raw a).1 (S.raw a).2.1 (S.raw a).2.2

/-- The children of an element. -/
def ch (a : S.N A) : List (S.N A) :=
  (S.chR (S.raw a).1 (S.raw a).2.1 (S.raw a).2.2).filterMap fun r =>
    if h : S.ValidR r then some (S.ofRaw r h) else none

theorem ch_map_raw (a : S.N A) :
    (S.ch a).map S.raw = S.chR (S.raw a).1 (S.raw a).2.1 (S.raw a).2.2 := by
  have hv := S.chR_valid _ (S.raw_valid a)
  simp only [ch]
  generalize S.chR (S.raw a).1 (S.raw a).2.1 (S.raw a).2.2 = l at hv ⊢
  induction l with
  | nil => rfl
  | cons r l ih =>
    have hr := hv r List.mem_cons_self
    rw [List.filterMap_cons, dif_pos hr]
    simp only [List.map_cons, raw_ofRaw]
    rw [ih fun r' h' => hv r' (List.mem_cons_of_mem _ h')]

theorem mem_ch (a b : S.N A) :
    b ∈ S.ch a ↔ S.raw b ∈ S.chR (S.raw a).1 (S.raw a).2.1 (S.raw a).2.2 := by
  rw [← ch_map_raw]
  constructor
  · intro h; exact List.mem_map_of_mem h
  · intro h
    obtain ⟨b', hb', e⟩ := List.mem_map.mp h
    rw [← S.raw_injective e]; exact hb'

theorem tauOK_of_valid (r : S.Raw A) (hv : S.ValidR r) : S.TauOK r := by
  obtain ⟨p, κ, x⟩ := r
  by_cases hκ : κ = .T
  · subst hκ; exact S.tauOK_T p x hv
  · exact S.tauOK_hole p κ hκ x hv

theorem τ_eq (a : S.N A) : S.τ a = .node (S.labOf (S.raw a).1 (S.raw a).2.1) ((S.ch a).map S.τ) := by
  have h := S.tauOK_of_valid _ (S.raw_valid a)
  unfold TauOK at h
  rw [τ, h, ← ch_map_raw, List.map_map]
  rfl

/-- The root element. -/
def root : S.N A := S.ofRaw S.rootR S.valid_root

theorem τ_root : S.τ (S.root (A := A)) = (tmpl S.B S.eB S.φ).fill (gOf (nB := S.nB) (S.fillS (A := A))) := by
  simp only [τ, root, raw_ofRaw, rootR, τR, HRT.sub]
  rfl


theorem treeDesc : TreeDesc (S.τ (A := A)) S.ch S.root where
  le := S.le_iff
  child x y := by
    rw [child_iff_raw, mem_ch]
    constructor
    · intro h
      exact S.mem_of_childR _ _ _ _ _ _ (S.raw_valid x) (S.raw_valid y) h
    · intro h
      exact S.childR_of_mem _ (S.raw_valid x) _ h
  sorted x := by
    have := S.chR_sorted (S.raw x).1 (S.raw x).2.1 (S.raw x).2.2
    rw [← ch_map_raw, List.pairwise_map] at this
    exact this
  cs x := by rw [S.τ_eq x]; rfl
  lab t x := by
    rw [lab_iff_raw, S.τ_eq x]
    rfl
  lt x y h := by
    rw [child_iff_raw] at h
    exact S.childR_lt _ _ _ _ _ _ h
  root y h := by
    rw [child_iff_raw] at h
    exact S.not_childR_root _ _ _ h
  parent x hx := by
    have hne : S.raw x ≠ S.rootR := fun e => hx (S.raw_injective (by rw [e]; rfl))
    obtain ⟨r, hr, hc⟩ := S.exists_parent _ _ _ (S.raw_valid x) hne
    exact ⟨S.ofRaw r hr, (child_iff_raw S _ _).mpr hc⟩
  uniq x y z hx hy := by
    rw [child_iff_raw] at hx hy
    exact S.raw_injective (S.childR_uniq _ _ _ _ _ _ _ _ _ (S.raw_valid x) (S.raw_valid y)
      (S.raw_valid z) hx hy)
  ok := by
    rw [τ_root]
    exact allOK_fill_tmpl S.B S.eB S.φ _
  inst := by
    rw [τ_root, fill_tmpl]
    rfl

variable (A) in
theorem wf_and_holds :
    WF (S.N A) ∧ (Holds (S.N A) ↔ ¬ ∃ m, SORealize (newLang L) (A ⊕ Fin m) [S.B] S.φ true) := by
  have h := S.treeDesc (A := A)
  haveI : Finite (S.N A) := RelFOInterpretation.mapRel_finite _ _
  refine ⟨h.wf, ?_⟩
  rw [h.holds_iff, S.τ_root, fromRT_fill_tmpl _ _ _ _ (S.idxLe_fillS _)]
  exact isYes_instOf _ _ _ _ A valOf valOf_injective S.fillOK_fillS

end KSetup

/-- **The reduction**: every problem whose complement is `∃SO[new]`-definable reduces to
testability. -/
theorem reduction {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (Q : DecisionProblem L)
    (hQ : SigmaSONewDefinable Qᶜ) : Nonempty (Q ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem)) := by
  obtain ⟨B, φ, hφ⟩ := hQ
  obtain ⟨nB, ⟨eB⟩⟩ := Finite.exists_equiv_fin B.ι
  let S : KSetup L := ⟨B, nB, eB, φ⟩
  exact ⟨{
    Tag := S.Tag
    dim := S.dim
    toRelInterpretation := S.interp
    dom_nonempty := fun A _ _ _ _ => by
      letI := Fintype.ofFinite A
      refine ⟨(⟨[], (S.valid_root (A := A)).1⟩, .T), S.minTup, ?_⟩
      exact (S.realize_domF (A := A) (⟨[], (S.valid_root (A := A)).1⟩, .T) S.minTup).mpr
        (S.valid_root (A := A)).2
    correct := fun A _ _ _ _ => by
      letI := Fintype.ofFinite A
      obtain ⟨hwf, hh⟩ := S.wf_and_holds A
      rw [DecisionProblem.min_holds]
      change Q A ↔ (S.N A ⊨ wfSentence) ∧ Holds (S.N A)
      rw [realize_wfSentence, hh]
      have := hφ A
      change ¬ Q A ↔ _ at this
      constructor
      · intro hq
        exact ⟨hwf, fun hm => (this.mpr hm) hq⟩
      · rintro ⟨-, hn⟩
        by_contra hq
        exact hn (this.mp hq) }⟩

end

end Proof
