import Proof.Correct

/-!
# The database of the interpreted structure, and the reduction
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] {K : ℕ} {s t : ℚ≥0}

/-- Left vertices: `σ` and the left copies. -/
def iL (K : ℕ) (m : A) : Option A → GT K × (Fin 2 → A)
  | none => (GT.sig, ![m, m])
  | some x => (GT.lc, ![x, x])

/-- Right vertices: `τ` and the right copies. -/
def iR (K : ℕ) (m : A) : Option A → GT K × (Fin 2 → A)
  | none => (GT.tau, ![m, m])
  | some y => (GT.rc, ![y, y])

theorem diag_eq {w : Fin 2 → A} (h : w 0 = w 1) : w = ![w 0, w 0] :=
  (on_iff w (w 0)).mp ⟨rfl, h.symm⟩

theorem vec_inj {x y : A} (h : (![x, x] : Fin 2 → A) = ![y, y]) : x = y := by
  simpa using congrFun h 0

theorem iL_inj (m : A) : Function.Injective (iL K m) := by
  rintro (_ | x) (_ | y) h <;> simp only [iL, Prod.mk.injEq, reduceCtorEq, false_and] at h
  · rfl
  · rw [vec_inj h.2]

theorem iR_inj (m : A) : Function.Injective (iR K m) := by
  rintro (_ | x) (_ | y) h <;> simp only [iR, Prod.mk.injEq, reduceCtorEq, false_and] at h
  · rfl
  · rw [vec_inj h.2]

theorem valR_t {g : GT K} (h : g ≠ .fb ∧ g ≠ .xb) : valR s t g = t := by
  unfold valR
  exact ite_eq_right_iff.mpr (fun h => by tauto)

theorem valR_fb : valR s t (GT.fb : GT K) = s := by simp [valR]

theorem valR_xb : valR s t (GT.xb : GT K) = s := by simp [valR]

theorem shape [Fintype (MA K s t A)] {m : A} (hm : ∀ a, m ≤ a)
    (hK1 : ∀ g : GT K, (valR s t g).num < 2 ^ K) (hK2 : ∀ g : GT K, (valR s t g).den < 2 ^ K) :
    Shape (α := MA K s t A) (iL K m) (iR K m) (Mr (SGEdge (A := A)) SGSource SGTarget)
      ((GT.ba, ![m, m]) : GT K × (Fin 2 → A)) ((GT.bb, ![m, m]) : GT K × (Fin 2 → A)) s t
      (sdb (MA K s t A)) where
  injL := iL_inj m
  injR := iR_inj m
  neA x := by cases x <;> intro h <;> cases h
  neB y := by cases y <;> intro h <;> cases h
  memR a b v := by
    constructor
    · intro hmem
      obtain ⟨e, a', b', hf, heq⟩ := (mem_sdb_R _).mp hmem
      obtain ⟨ha, hb⟩ := rfact_det hm hf
      have hr := rtup_of_rfact hf
      have hv : valQ e = valR s t e.1 := valQ_eq hm hK1 hK2 e (Or.inl hr)
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨g, w⟩ := e
      simp only at hr ha hb hv
      rcases hr with ⟨rfl, h⟩ | ⟨rfl, h0, h⟩ | ⟨rfl, h0, h⟩ | ⟨rfl, h⟩
      · exact Or.inl ⟨some (w 0), some (w 1), h, ha, hb, hv.trans (valR_t (by simp))⟩
      · refine Or.inl ⟨none, some (w 0), h, ha, hb, hv.trans (valR_t (by simp))⟩
      · refine Or.inl ⟨some (w 0), none, h, ha, hb, hv.trans (valR_t (by simp))⟩
      · exact Or.inr ⟨ha, hb, hv.trans valR_fb⟩
    · rintro (⟨x, y, hxy, rfl, rfl, rfl⟩ | ⟨rfl, rfl, hv⟩)
      · rcases x with _ | x <;> rcases y with _ | y
        · exact hxy.elim
        · let e : GT K × (Fin 2 → A) := (GT.fs, ![y, y])
          have hr : RtupS e.1 e.2 := Or.inr (Or.inl ⟨rfl, rfl, hxy⟩)
          refine (mem_sdb_R _).mpr ⟨e, _, _, rfact_lft_rgt hm hr, ?_⟩
          rw [valQ_eq hm hK1 hK2 e (Or.inl hr), valR_t (by simp [e])]
          rfl
        · let e : GT K × (Fin 2 → A) := (GT.ft, ![x, x])
          have hr : RtupS e.1 e.2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hxy⟩))
          refine (mem_sdb_R _).mpr ⟨e, _, _, rfact_lft_rgt hm hr, ?_⟩
          rw [valQ_eq hm hK1 hK2 e (Or.inl hr), valR_t (by simp [e])]
          rfl
        · let e : GT K × (Fin 2 → A) := (GT.fe, ![x, y])
          have hr : RtupS e.1 e.2 := Or.inl ⟨rfl, hxy⟩
          refine (mem_sdb_R _).mpr ⟨e, _, _, rfact_lft_rgt hm hr, ?_⟩
          rw [valQ_eq hm hK1 hK2 e (Or.inl hr), valR_t (by simp [e])]
          rfl
      · let e : GT K × (Fin 2 → A) := (GT.fb, ![m, m])
        have hr : RtupS e.1 e.2 := Or.inr (Or.inr (Or.inr ⟨rfl, low_mk hm⟩))
        refine (mem_sdb_R _).mpr ⟨e, _, _, rfact_lft_rgt hm hr, ?_⟩
        rw [valQ_eq hm hK1 hK2 e (Or.inl hr)]
        rw [hv]
        show (_, _, valR s t (GT.fb : GT K)) = _
        rw [valR_fb]
        rfl
  mem1 b a := by
    refine (mem_sdb_S1 _).trans ((s1_iff b a).trans ?_)
    obtain ⟨gb, wb⟩ := b
    obtain ⟨ga, wa⟩ := a
    constructor
    · rintro (⟨⟨rfl, rfl⟩, ⟨ha, hb⟩, h⟩ | ⟨⟨rfl, rfl⟩, ⟨ha, hb⟩, h⟩ | ⟨⟨rfl, rfl⟩, ⟨ha, hb⟩, h⟩ |
        ⟨⟨rfl, rfl⟩, ha, hb⟩)
      · exact Or.inl ⟨some (wa 0), some (wb 0), h, Prod.ext rfl (diag_eq ha),
          Prod.ext rfl (diag_eq hb)⟩
      · exact Or.inl ⟨none, some (wb 0), h, Prod.ext rfl ((low_iff hm _).mp ha),
          Prod.ext rfl (diag_eq hb)⟩
      · exact Or.inl ⟨some (wa 0), none, h, Prod.ext rfl (diag_eq ha),
          Prod.ext rfl ((low_iff hm _).mp hb)⟩
      · exact Or.inr ⟨Prod.ext rfl ((low_iff hm _).mp ha), Prod.ext rfl ((low_iff hm _).mp hb)⟩
    · rintro (⟨x, y, hxy, ha, hb⟩ | ⟨ha, hb⟩)
      · rcases x with _ | x <;> rcases y with _ | y
        · exact hxy.elim
        · simp only [iL, iR] at ha hb
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨rfl, rfl⟩ := hb
          exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨low_mk hm, rfl⟩, hxy⟩)
        · simp only [iL, iR] at ha hb
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨rfl, rfl⟩ := hb
          exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, low_mk hm⟩, hxy⟩))
        · simp only [iL, iR] at ha hb
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨rfl, rfl⟩ := hb
          exact Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hxy⟩
      · cases ha
        cases hb
        exact Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, low_mk hm, low_mk hm⟩))
  mem2 b a := by
    refine (mem_sdb_S2 _).trans ((s2_iff b a).trans ?_)
    obtain ⟨gb, wb⟩ := b
    obtain ⟨ga, wa⟩ := a
    constructor
    · rintro (⟨⟨rfl, rfl⟩, ⟨ha, hb⟩, h⟩ | ⟨⟨rfl, rfl⟩, ⟨ha, hb⟩, h⟩ | ⟨⟨rfl, rfl⟩, ⟨ha, hb⟩, h⟩ |
        ⟨⟨rfl, rfl⟩, ha, hb⟩)
      · exact Or.inl ⟨some (wa 0), some (wb 0), h, Prod.ext rfl (diag_eq ha),
          Prod.ext rfl (diag_eq hb)⟩
      · exact Or.inl ⟨none, some (wb 0), h, Prod.ext rfl ((low_iff hm _).mp ha),
          Prod.ext rfl (diag_eq hb)⟩
      · exact Or.inl ⟨some (wa 0), none, h, Prod.ext rfl (diag_eq ha),
          Prod.ext rfl ((low_iff hm _).mp hb)⟩
      · exact Or.inr ⟨Prod.ext rfl ((low_iff hm _).mp ha), Prod.ext rfl ((low_iff hm _).mp hb)⟩
    · rintro (⟨x, y, hxy, ha, hb⟩ | ⟨ha, hb⟩)
      · rcases x with _ | x <;> rcases y with _ | y
        · exact hxy.elim
        · simp only [iL, iR] at ha hb
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨rfl, rfl⟩ := hb
          exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨low_mk hm, rfl⟩, hxy⟩)
        · simp only [iL, iR] at ha hb
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨rfl, rfl⟩ := hb
          exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, low_mk hm⟩, hxy⟩))
        · simp only [iL, iR] at ha hb
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨rfl, rfl⟩ := hb
          exact Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hxy⟩
      · cases ha
        cases hb
        exact Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, low_mk hm, low_mk hm⟩))

theorem denOK_map {m : A} (hm : ∀ a, m ≤ a) (hK2 : ∀ g : GT K, (valR s t g).den < 2 ^ K) :
    DenOK (MA K s t A) := by
  refine ⟨fun e a b h => ?_, fun e h => ?_⟩
  · rw [denV_eq hm hK2 e (Or.inl (rtup_of_rfact h))]; exact NNRat.den_ne_zero _
  · rw [denV_eq hm hK2 e (Or.inr ((tgt_iff e).mp h))]; exact NNRat.den_ne_zero _

/-- The target entries carrying `t`. -/
def iX (K : ℕ) (m : A) : Option A → GT K × (Fin 2 → A)
  | none => (GT.xs, ![m, m])
  | some x => (GT.xv, ![x, x])

theorem iX_inj (m : A) : Function.Injective (iX K m) := by
  rintro (_ | x) (_ | y) h
  · rfl
  · cases h
  · cases h
  · simp only [iX, Prod.mk.injEq, true_and] at h
    rw [vec_inj h]

/-- The target entries carrying `t`, as an embedding. -/
def embX (K : ℕ) (s t : ℚ≥0) (m : A) : Option A ↪ MA K s t A := ⟨iX K m, iX_inj m⟩

theorem embX_fst (m : A) (o : Option A) :
    (embX K s t m o).1 = (if o.isSome then GT.xv else GT.xs) := by
  cases o <;> rfl

theorem stgt_map [Fintype A] [Fintype (MA K s t A)] {m : A} (hm : ∀ a, m ≤ a)
    (hK1 : ∀ g : GT K, (valR s t g).num < 2 ^ K) (hK2 : ∀ g : GT K, (valR s t g).den < 2 ^ K) :
    stgt (MA K s t A) = s ::ₘ Multiset.replicate (Fintype.card (Option A)) t := by
  classical
  let xb : MA K s t A := (GT.xb, ![m, m])
  let emb : Option A ↪ MA K s t A := embX K s t m
  have hnot : xb ∉ Finset.univ.map emb := by
    intro h
    obtain ⟨o, -, ho⟩ := Finset.mem_map.mp h
    have h1 := congrArg Prod.fst ho
    rw [embX_fst] at h1
    cases o <;> simp [xb] at h1
  rw [stgt_eq_of (insert xb (Finset.univ.map emb)) fun e => ?_]
  · rw [Finset.insert_val_of_notMem hnot, Multiset.map_cons, Finset.map_val, Multiset.map_map]
    congr 1
    · rw [valQ_eq hm hK1 hK2 xb (Or.inr (Or.inr (Or.inr ⟨rfl, low_mk hm⟩)))]
      exact valR_xb
    · rw [Multiset.eq_replicate]
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨o, -, rfl⟩ := Multiset.mem_map.mp hb
      have hit : TgtS (emb o).1 (emb o).2 := by
        rcases o with _ | x
        · exact Or.inr (Or.inl ⟨rfl, low_mk hm⟩)
        · exact Or.inl ⟨rfl, rfl⟩
      simp only [Function.comp_apply]
      rw [valQ_eq hm hK1 hK2 (emb o) (Or.inr hit)]
      apply valR_t
      rw [embX_fst]
      cases o <;> simp
  · refine Iff.trans ?_ (tgt_iff e).symm
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · subst h; exact Or.inr (Or.inr ⟨rfl, low_mk hm⟩)
      · obtain ⟨o, -, rfl⟩ := Finset.mem_map.mp h
        rcases o with _ | x
        · exact Or.inr (Or.inl ⟨rfl, low_mk hm⟩)
        · exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨g, w⟩ := e
      rintro (⟨hg, h⟩ | ⟨hg, h⟩ | ⟨hg, h⟩) <;> simp only at hg h <;> subst hg
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨some (w 0), Finset.mem_univ _, Prod.ext rfl (diag_eq h).symm⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨none, Finset.mem_univ _, Prod.ext rfl ((low_iff hm _).mp h).symm⟩)
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl ((low_iff hm _).mp h)))

/-- Correctness of the reduction. -/
theorem correct (q : Problem.Param) {s t : ℚ≥0}
    (hchain : ∀ i : ℕ, q.F (s ::ₘ Multiset.replicate (i + 1) t) <
      q.F (s ::ₘ Multiset.replicate i t))
    {K : ℕ} (hK1 : ∀ g : GT K, (valR s t g).num < 2 ^ K)
    (hK2 : ∀ g : GT K, (valR s t g).den < 2 ^ K)
    (A : Type) [Language.stGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A] :
    REACH A ↔ (wellFormed q ⊓ problem q) ((interp K s t).Map A) := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨m, hm⟩ : ∃ m : A, ∀ a, m ≤ a := Finite.exists_min id
  have hwf : WF (MA K s t A) := wf_map hm
  rw [DecisionProblem.min_holds]
  change Reachable A ↔ (MA K s t A ⊨ wfSentence q) ∧ Holds (MA K s t A) q
  rw [realize_wfSentence]
  refine reach_iff_matching.trans ?_
  constructor
  · intro hmatch
    have : Finite (MA K s t A) := FOInterpretation.map_finite _ _
    let inst : Fintype (MA K s t A) := Fintype.ofFinite _
    refine ⟨hwf, inst, denOK_map hm hK2, ?_⟩
    rw [stgt_map hm hK1 hK2]
    exact ((shape hm hK1 hK2).glb_iff q hchain).mpr hmatch
  · rintro ⟨-, inst, -, hglb⟩
    rw [stgt_map hm hK1 hK2] at hglb
    exact ((shape hm hK1 hK2).glb_iff q hchain).mp hglb

end Proof
