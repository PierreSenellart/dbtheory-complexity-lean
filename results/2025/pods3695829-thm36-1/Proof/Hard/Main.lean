import Proof.Hard.Struct

/-!
# The reduction from Exact Cover: correctness, and NP-hardness
-/

set_option linter.unusedSectionVars false

namespace Proof.Hard

open FirstOrder Language Structure DescriptiveComplexity Problem

open Classical

variable {c : Case} {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Finite A]
  [Nonempty A]

instance instFiniteBB : Finite (BB c A) := inferInstanceAs (Finite (HT × (Fin 2 → A)))

instance instNonemptyBB : Nonempty (BB c A) :=
  inferInstanceAs (Nonempty (HT × (Fin 2 → A)))

theorem posPt_entry : (posPt c A).1.isEntry = false := rfl

theorem cPt_cst (a : A) : Spec.Cst (param0 c) (cPt c a) := (cst_iff _).mpr (Or.inl rfl)

/-- **The interpreted structures are well-formed.** -/
theorem wf_BB : Spec.WF (param0 c) (BB c A) := by
  refine ⟨fun a => ?_, fun a b h => ?_, fun a b h => ?_, fun a h => ?_, fun a b d h1 h2 => ?_,
    fun a b h1 h2 => ?_, fun a b h1 h2 => ?_, fun x _ i => i.elim0, fun P h x hx i => ?_,
    fun P h x hx => ?_⟩
  · have hp : a = posPt c A ↔ a.1 = .pos ∧ a.2 0 = Proof.Red.bot A ∧
        a.2 1 = Proof.Red.bot A := by
      unfold posPt; exact pt_eq_iff
    simp only [cst_iff, entry_iff, posn_iff, foreign_iff, or_false, not_false_eq_true,
      and_true, not_and, hp]
    cases h : a.1 <;> simp [HT.isEntry] <;> tauto
  · rw [le_iff] at h; rw [posn_iff, posn_iff]; exact h
  · rw [bit_iff] at h; rw [entry_iff, posn_iff]; exact h
  · rw [posn_iff] at h; rw [le_iff]; exact ⟨h, h⟩
  · rw [le_iff] at h1 h2 ⊢; exact ⟨h1.1, h2.2⟩
  · rw [le_iff] at h1; rw [h1.1, h1.2]
  · rw [posn_iff] at h1 h2; rw [le_iff]; exact Or.inl ⟨h1, h2⟩
  · rcases isEdb_cases h with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨s, -, hs⟩ := (db_pIn h x).mp hx
      fin_cases i; show Spec.Cst _ (x 0); rw [hs]; exact cPt_cst s
    · obtain ⟨s, -, hs⟩ := (db_pOut h x).mp hx
      fin_cases i; show Spec.Cst _ (x 0); rw [hs]; exact cPt_cst s
    · obtain ⟨s, y, -, -, -, hs, hy⟩ := (db_pMem h x).mp hx
      fin_cases i
      · show Spec.Cst _ (x 0); rw [hs]; exact cPt_cst s
      · show Spec.Cst _ (x 1); rw [hy]; exact cPt_cst y
    · obtain ⟨y, -, hy⟩ := (db_pElem h x).mp hx
      fin_cases i; show Spec.Cst _ (x 0); rw [hy]; exact cPt_cst y
    · exact i.elim0
  · rcases isEdb_cases h with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨s, -, h0, h1⟩ := (bag_pIn h x).mp hx
      refine ⟨(entry_iff _).mpr (by rw [h0]; rfl), fun i => ?_⟩
      fin_cases i; show Spec.Cst _ (x 1); rw [h1]; exact cPt_cst s
    · obtain ⟨s, -, h0, h1⟩ := (bag_pOut h x).mp hx
      refine ⟨(entry_iff _).mpr (by rw [h0]; rfl), fun i => ?_⟩
      fin_cases i; show Spec.Cst _ (x 1); rw [h1]; exact cPt_cst s
    · obtain ⟨s, y, -, -, -, h0, h1, h2⟩ := (bag_pMem h x).mp hx
      refine ⟨(entry_iff _).mpr (by rw [h0]; rfl), fun i => ?_⟩
      fin_cases i
      · show Spec.Cst _ (x 1); rw [h1]; exact cPt_cst s
      · show Spec.Cst _ (x 2); rw [h2]; exact cPt_cst y
    · obtain ⟨y, -, h0, h1⟩ := (bag_pElem h x).mp hx
      refine ⟨(entry_iff _).mpr (by rw [h0]; rfl), fun i => ?_⟩
      fin_cases i; show Spec.Cst _ (x 1); rw [h1]; exact cPt_cst y
    · have h0 := (bag_pEnd h x).mp hx
      exact ⟨(entry_iff _).mpr (by rw [h0]; rfl), fun i => i.elim0⟩

theorem ans_BB (t : Fin (param0 c).query.ans.arity → BB c A) :
    RelMap (L := Spec.L (param0 c)) Spec.Sym.ans t := by
  show (FOInterpretation.relFormula (ecInterp c) _ _).Realize _
  simp [ecInterp]

theorem entry_of_bag {P : Pred} (h : Spec.IsEdb (param0 c) P) {e : BB c A}
    {x : Fin P.arity → BB c A}
    (hb : RelMap (L := Spec.L (param0 c)) (Spec.Sym.bag P h) (Fin.cons e x)) :
    e.1.isEntry = true := by
  rcases isEdb_cases h with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨s, -, h0, -⟩ := (bag_pIn h _).mp hb; rw [show e = _ from h0]; rfl
  · obtain ⟨s, -, h0, -⟩ := (bag_pOut h _).mp hb; rw [show e = _ from h0]; rfl
  · obtain ⟨s, y, -, -, -, h0, -⟩ := (bag_pMem h _).mp hb; rw [show e = _ from h0]; rfl
  · obtain ⟨y, -, h0, -⟩ := (bag_pElem h _).mp hb; rw [show e = _ from h0]; rfl
  · have h0 := (bag_pEnd h _).mp hb; rw [show e = _ from h0]; rfl

theorem db_of_bag {P : Pred} (h : Spec.IsEdb (param0 c) P) {e : BB c A}
    {x : Fin P.arity → BB c A}
    (hb : RelMap (L := Spec.L (param0 c)) (Spec.Sym.bag P h) (Fin.cons e x)) :
    RelMap (L := Spec.L (param0 c)) (Spec.Sym.db P h) x := by
  rcases isEdb_cases h with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨s, hs, -, h1⟩ := (bag_pIn h _).mp hb
    exact (db_pIn h x).mpr ⟨s, hs, h1⟩
  · obtain ⟨s, hs, -, h1⟩ := (bag_pOut h _).mp hb
    exact (db_pOut h x).mpr ⟨s, hs, h1⟩
  · obtain ⟨s, y, hs, hy, hm, -, h1, h2⟩ := (bag_pMem h _).mp hb
    exact (db_pMem h x).mpr ⟨s, y, hs, hy, hm, h1, h2⟩
  · obtain ⟨y, hy, -, h1⟩ := (bag_pElem h _).mp hb
    exact (db_pElem h x).mpr ⟨y, hy, h1⟩
  · exact db_pEnd h x

/-- **The guard holds of the interpreted structures.** -/
theorem guard_BB : Proof.Red.GuardA (param0 c) (BB c A) := by
  refine ⟨wf_BB, foreign_iff, ⟨Fin.elim0, ans_BB _, fun t' _ => funext fun i => i.elim0⟩,
    fun t _ s => s.elim0, fun P h e x hb => ⟨db_of_bag h hb, ⟨posPt c A, ?_⟩, fun e' hb' b => ?_⟩⟩
  · exact (bit_iff _ _).mpr ⟨entry_of_bag h hb, rfl⟩
  · rw [bit_iff, bit_iff, entry_of_bag h hb, entry_of_bag h hb']

theorem mult_BB {e : BB c A} (he : e.1.isEntry = true) : Spec.mult (param0 c) e = 1 := by
  unfold Spec.mult binNum
  have hset : {p : BB c A | Spec.Posn (param0 c) p ∧ Spec.Bit (param0 c) e p} = {posPt c A} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, posn_iff, bit_iff, he, true_and,
      and_self]
  rw [hset, finsum_mem_singleton]
  have hr : bitRank (Spec.Le (param0 c)) (Spec.Posn (param0 c)) (posPt c A) = 0 := by
    unfold bitRank
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, posn_iff]
    rintro ⟨rfl, -, h⟩
    exact h rfl
  rw [hr]
  rfl

variable (ν : BB c A → ℕ)

/-- The constants. -/
noncomputable def cst0 (a : A) : ℕ := ν (cPt c a)

theorem ofFn1 (x : Fin 1 → BB c A) : List.ofFn (ν ∘ x) = [ν (x 0)] := by simp
theorem ofFn2 (x : Fin 2 → BB c A) : List.ofFn (ν ∘ x) = [ν (x 0), ν (x 1)] := by simp

variable (hν : Function.Injective ν)

include hν

theorem cst0_inj : Function.Injective (cst0 (c := c) ν) := fun a b h => cPt_inj (hν h)

/-- **The database read from the interpreted structure.** -/
theorem dspec_BB : DSpec (SSFam (A := A)) SSElem (fun x s => SSMem x s) (cst0 (c := c) ν)
    (Proof.Red.instOf (q := param0 c) ν).db := by
  intro f
  rw [Proof.Red.mem_instOf_db]
  constructor
  · rintro ⟨P, h, x, hx, rfl⟩
    rcases isEdb_cases h with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨s, hs, h0⟩ := (db_pIn h x).mp hx
      refine Or.inl ⟨s, hs, ?_⟩
      show (⟨pIn, List.ofFn (ν ∘ x)⟩ : Fact) = _
      rw [ofFn1, h0]; rfl
    · obtain ⟨s, hs, h0⟩ := (db_pOut h x).mp hx
      refine Or.inr (Or.inl ⟨s, hs, ?_⟩)
      show (⟨pOut, List.ofFn (ν ∘ x)⟩ : Fact) = _
      rw [ofFn1, h0]; rfl
    · obtain ⟨s, y, hs, hy, hm, h0, h1⟩ := (db_pMem h x).mp hx
      refine Or.inr (Or.inr (Or.inl ⟨s, y, hs, hy, hm, ?_⟩))
      show (⟨pMem, List.ofFn (ν ∘ x)⟩ : Fact) = _
      rw [ofFn2, h0, h1]; rfl
    · obtain ⟨y, hy, h0⟩ := (db_pElem h x).mp hx
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, ?_⟩)))
      show (⟨pElem, List.ofFn (ν ∘ x)⟩ : Fact) = _
      rw [ofFn1, h0]; rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      show (⟨pEnd, List.ofFn (ν ∘ x)⟩ : Fact) = _
      simp [fEnd]
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, y, hs, hy, hm, rfl⟩ | ⟨y, hy, rfl⟩ | rfl)
    · exact ⟨pIn, isEdb_pIn c, ![cPt c s], (db_pIn _ _).mpr ⟨s, hs, rfl⟩, by
        show fIn _ = (⟨pIn, List.ofFn (ν ∘ ![cPt c s])⟩ : Fact); rw [ofFn1]; rfl⟩
    · exact ⟨pOut, isEdb_pOut c, ![cPt c s], (db_pOut _ _).mpr ⟨s, hs, rfl⟩, by
        show fOut _ = (⟨pOut, List.ofFn (ν ∘ ![cPt c s])⟩ : Fact); rw [ofFn1]; rfl⟩
    · exact ⟨pMem, isEdb_pMem c, ![cPt c s, cPt c y], (db_pMem _ _).mpr ⟨s, y, hs, hy, hm, rfl, rfl⟩,
        by show fMem _ _ = (⟨pMem, List.ofFn (ν ∘ ![cPt c s, cPt c y])⟩ : Fact); rw [ofFn2]; rfl⟩
    · exact ⟨pElem, isEdb_pElem c, ![cPt c y], (db_pElem _ _).mpr ⟨y, hy, rfl⟩, by
        show fElem _ = (⟨pElem, List.ofFn (ν ∘ ![cPt c y])⟩ : Fact); rw [ofFn1]; rfl⟩
    · exact ⟨pEnd, isEdb_pEnd c, Fin.elim0, db_pEnd _ _, by simp [fEnd]⟩

theorem bag_mem_iff {α : Fact} {k : ℕ} :
    (α, k) ∈ (Proof.Red.instOf (q := param0 c) ν).bag ↔
      α ∈ (Proof.Red.instOf (q := param0 c) ν).db ∧ k = 1 := by
  rw [Proof.Red.mem_instOf_bag, Proof.Red.mem_instOf_db]
  constructor
  · rintro ⟨P, h, e, x, hb, h1, h2⟩
    simp only at h1 h2
    exact ⟨⟨P, h, x, db_of_bag h hb, h1⟩, by rw [h2, mult_BB (entry_of_bag h hb)]⟩
  · rintro ⟨⟨P, h, x, hx, rfl⟩, rfl⟩
    rcases isEdb_cases h with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨s, hs, h0⟩ := (db_pIn h x).mp hx
      refine ⟨pIn, h, (.inE, ![s, Proof.Red.bot A]), x, (bag_pIn h _).mpr ⟨s, hs, rfl, h0⟩, rfl, ?_⟩
      exact (mult_BB rfl).symm
    · obtain ⟨s, hs, h0⟩ := (db_pOut h x).mp hx
      refine ⟨pOut, h, (.outE, ![s, Proof.Red.bot A]), x, (bag_pOut h _).mpr ⟨s, hs, rfl, h0⟩, rfl,
        ?_⟩
      exact (mult_BB rfl).symm
    · obtain ⟨s, y, hs, hy, hm, h0, h1⟩ := (db_pMem h x).mp hx
      refine ⟨pMem, h, (.memE, ![s, y]), x, (bag_pMem h _).mpr ⟨s, y, hs, hy, hm, rfl, h0, h1⟩,
        rfl, ?_⟩
      exact (mult_BB rfl).symm
    · obtain ⟨y, hy, h0⟩ := (db_pElem h x).mp hx
      refine ⟨pElem, h, (.elemE, ![y, Proof.Red.bot A]), x, (bag_pElem h _).mpr ⟨y, hy, rfl, h0⟩,
        rfl, ?_⟩
      exact (mult_BB rfl).symm
    · refine ⟨pEnd, h, (.endE, ![Proof.Red.bot A, Proof.Red.bot A]), x,
        (bag_pEnd h _).mpr rfl, rfl, ?_⟩
      exact (mult_BB rfl).symm

theorem muJ_BB [LinearOrder (BB c A)] (α : Fact) :
    Proof.Red.muJ (q := param0 c) ν α =
      if α ∈ (Proof.Red.instOf (q := param0 c) ν).db then 1 else 0 := by
  unfold Proof.Red.muJ
  by_cases hα : α ∈ (Proof.Red.instOf (q := param0 c) ν).db
  · have hex : ∃ k, (α, k) ∈ (Proof.Red.instOf (q := param0 c) ν).bag :=
      ⟨1, (bag_mem_iff ν hν).mpr ⟨hα, rfl⟩⟩
    rw [dif_pos hex, if_pos hα]
    exact ((bag_mem_iff ν hν).mp hex.choose_spec).2
  · rw [if_neg hα, dif_neg]
    rintro ⟨k, hk⟩
    exact hα ((bag_mem_iff ν hν).mp hk).1

/-- **The interpreted structure is a yes-instance exactly when there is an exact cover.** -/
theorem holds_iff_cover :
    Spec.Holds (param0 c) (BB c A) ↔
      ∃ G, IsCover (SSFam (A := A)) SSElem (fun x s => SSMem x s) G := by
  letI : LinearOrder (BB c A) := LinearOrder.lift' ν hν
  haveI : Fintype A := Fintype.ofFinite A
  have hG : Proof.Red.GuardA (param0 c) (BB c A) := guard_BB
  have hR := Proof.Red.reads_instOf (q := param0 c) ν hν hG.2.2.1
  rw [Spec.holds_iff_of_reads hν hR]
  have h1 : ((∀ a : BB c A, ¬ Spec.Foreign (param0 c) a) ∧
      IsYes (param0 c) (Proof.Red.instOf (q := param0 c) ν)) ↔
      IsYes (param0 c) (Proof.Red.instOf (q := param0 c) ν) :=
    ⟨fun h => h.2, fun h => ⟨foreign_iff, h⟩⟩
  rw [h1, Proof.Red.isYes_iff ν hν hG]
  have hroot : Proof.Red.rootFact (q := param0 c) (A := BB c A) ν = fG := by
    simp [Proof.Red.rootFact, Proof.Red.instOf, fG, param0, query0]
  rw [hroot]
  have hD := dspec_BB (c := c) (A := A) ν hν
  have hcinj := cst0_inj (c := c) (A := A) ν hν
  have hDedb : ∀ f ∈ (Proof.Red.instOf (q := param0 c) ν).db, ¬ idb query0.prog f.pred :=
    fun f hf => Proof.Red.db_edb ν hν hf
  constructor
  · rintro ⟨T, hT, hl, hc⟩
    have hidb : idb query0.prog T.label.pred := by rw [hl]; exact i_pG
    obtain ⟨M, hok, hcons, hreach, hlv, -⟩ := multiset_of_tree query0_wf.1 hDedb hT hidb
    rw [hl] at hcons hreach
    refine cover_of_M hD hcinj M hok hreach fun α => ?_
    rw [hlv, Multiset.coe_count, hc, muJ_BB ν hν]
  · intro ⟨G, hGc⟩
    obtain ⟨M, hok, hcons, hreach, hcnt⟩ := M_of_cover hD hcinj G hGc
    obtain ⟨T, hT, hl, hlv⟩ := tree_of_multiset query0_wf.1 M fG hok hcons hreach
    refine ⟨T, hT, hl, fun α => ?_⟩
    rw [← Multiset.coe_count, hlv, hcnt, muJ_BB ν hν]

end Proof.Hard
