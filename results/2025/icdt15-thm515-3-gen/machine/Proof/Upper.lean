import Proof.UpperSmall

/-!
# `⪯^edit-dist`-generalization-verification is in `Σ^p_3`
-/

set_option linter.deprecated false

namespace Upper

open Problem Turing.MultiTapeTM Cslib.Complexity

def HypSet : Set A2 := {z | Hyp z.1.1 z.2.1 z.2.2}

theorem hypSet_mem : HypSet ∈ SigmaP 2 encA2 := by
  have h1 : {z : A2 | inLangB z.1.1 (dCQ z.1.1 z.2.2) = true} ∈ SigmaP 2 encA2 :=
    mem_SigmaP_of_decide 2 _ (by unfold dCQ; fun_prop) fun _ => Iff.rfl
  have h2 : {z : A2 | ((dCQ z.1.1 z.2.2, z.1.1.pos) : FitIn) ∈ FitsPos} ∈ SigmaP 2 encA2 :=
    SigmaP_le (by norm_num) (SigmaP_preimage (fun z : A2 => ((dCQ z.1.1 z.2.2, z.1.1.pos) : FitIn))
      (by unfold dCQ; fun_prop) fitsPos_mem fun _ => Iff.rfl)
  have h3 : {z : A2 | ((dCQ z.1.1 z.2.2, z.1.1.neg) : FitIn) ∈ FitsNeg} ∈ SigmaP 2 encA2 :=
    SigmaP_of_PiP (by norm_num) (PiP_preimage (fun z : A2 => ((dCQ z.1.1 z.2.2, z.1.1.neg) : FitIn))
      (by unfold dCQ; fun_prop) fitsNeg_mem fun _ => Iff.rfl)
  have h4 : {z : A2 | ((z.1.1.query, dCQ z.1.1 z.2.2) : CQ2) ∈ ContSet} ∈ SigmaP 2 encA2 :=
    SigmaP_le (by norm_num) (SigmaP_preimage (fun z : A2 => ((z.1.1.query, dCQ z.1.1 z.2.2) : CQ2))
      (by unfold dCQ; fun_prop) contSet_mem fun _ => Iff.rfl)
  have h5 : {z : A2 | ((z.1.1.query, z.2.1) : CoreOfIn) ∈ CoreOfSet} ∈ SigmaP 2 encA2 :=
    SigmaP_preimage (fun z : A2 => ((z.1.1.query, z.2.1) : CoreOfIn)) (by fun_prop)
      coreOfSet_mem_SigmaP fun _ => Iff.rfl
  have h6 : {z : A2 | ((z.2.2, z.1.1.query.answer) : CoreIn) ∈ CoreSet} ∈ SigmaP 2 encA2 :=
    SigmaP_of_PiP (by norm_num) (PiP_preimage (fun z : A2 => ((z.2.2, z.1.1.query.answer) : CoreIn))
      (by fun_prop) coreSet_mem fun _ => Iff.rfl)
  convert inter_mem_SigmaP h1 (inter_mem_SigmaP (inter_mem_SigmaP h2 h3)
    (inter_mem_SigmaP h4 (inter_mem_SigmaP h5 h6))) using 1
  ext z
  simp only [HypSet, Hyp, GenCandidate, Fits, Set.mem_setOf_eq, Set.mem_inter_iff, inLangB_iff,
    FitsPos, FitsNeg, ContSet, CoreOfSet, CoreSet]
  tauto

def S2 : Set A2 := {z | Inner z.1.1 (val z.1.2) z.2.1 z.2.2}

theorem s2_mem : S2 ∈ PiP 2 encA2 := by
  have h1 := compl_mem_PiP_of_mem_SigmaP hypSet_mem
  have h2 : {z : A2 | decide (valB z.1.2 ≤ symmCard z.2.1 z.2.2) = true} ∈ PiP 2 encA2 :=
    mem_PiP_of_decide 2 _ (by fun_prop) fun _ => Iff.rfl
  convert union_mem_PiP h1 h2 using 1
  ext z
  simp only [S2, Inner, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, HypSet,
    decide_eq_true_eq, valB_eq, symmCard_eq]
  tauto

def S1' : Set A1 := {y | ∀ cd : W2, (y, cd) ∈ S2}

theorem s1'_mem : S1' ∈ PiP 2 encA1 := by
  obtain ⟨p, hp⟩ := small_W2
  refine mem_PiP_of_forall_value (by norm_num) decW2 s2_mem p fun y cd hcd => ?_
  simp only [S2, Inner, Set.mem_setOf_eq, not_imp, not_le] at hcd
  obtain ⟨hyp, hlt⟩ := hcd
  obtain ⟨C1', D', hyp', heq, hlen⟩ := hp y.1 y.2 cd.1 cd.2 hyp hlt
  refine ⟨(C1', D'), ?_, hlen⟩
  simp only [S2, Inner, Set.mem_setOf_eq, not_imp, not_le]
  exact ⟨hyp', heq ▸ hlt⟩

def G1 : Set A1 := {y | Good1 y.1 y.2}

theorem g1_mem : G1 ∈ PiP 2 encA1 := by
  have h1 : {y : A1 | ((y.1.query, y.2.1) : CoreOfIn) ∈ CoreOfSet} ∈ PiP 2 encA1 :=
    PiP_preimage (fun y : A1 => ((y.1.query, y.2.1) : CoreOfIn)) (by fun_prop)
      coreOfSet_mem_PiP fun _ => Iff.rfl
  have h2 : {y : A1 | ((y.1.candidate, y.2.2.1) : CoreOfIn) ∈ CoreOfSet} ∈ PiP 2 encA1 :=
    PiP_preimage (fun y : A1 => ((y.1.candidate, y.2.2.1) : CoreOfIn)) (by fun_prop)
      coreOfSet_mem_PiP fun _ => Iff.rfl
  have h3 : {y : A1 | injB y.1 y.2 = true} ∈ PiP 2 encA1 :=
    mem_PiP_of_decide 2 _ injB_pt fun _ => Iff.rfl
  have h4 : {y : A1 | mapB y.1 y.2 = true} ∈ PiP 2 encA1 :=
    mem_PiP_of_decide 2 _ mapB_pt fun _ => Iff.rfl
  convert inter_mem_PiP h1 (inter_mem_PiP h2 (inter_mem_PiP h3 h4)) using 1
  ext y
  simp only [G1, Good1, Set.mem_setOf_eq, Set.mem_inter_iff, CoreOfSet, injB_iff, mapB_iff]

def S1 : Set A1 := G1 ∩ S1'

def E1 : Set Instance := {x | ∃ w : W1, (x, w) ∈ S1}

theorem e1_mem : E1 ∈ SigmaP 3 Spec.encInstance := by
  obtain ⟨p, hp⟩ := small_W1
  refine mem_SigmaP_of_exists_value (by norm_num) decW1
    (SigmaP_of_PiP le_rfl (inter_mem_PiP g1_mem s1'_mem)) p fun x w hw => ?_
  obtain ⟨hg, hall⟩ := hw
  obtain ⟨w', hg', hval, hlen⟩ := hp x w hg
  refine ⟨w', ⟨hg', fun cd => ?_⟩, hlen⟩
  have := hall cd
  simp only [S2, Set.mem_setOf_eq] at this ⊢
  rw [hval]; exact this

def CandSet : Set Instance := {x | Cand x}

theorem candSet_mem : CandSet ∈ SigmaP 3 Spec.encInstance := by
  have h1 : {x : Instance | wfB x = true} ∈ PiP 2 Spec.encInstance :=
    mem_PiP_of_decide 2 _ wfB_pt fun _ => Iff.rfl
  have h2 : {x : Instance | inLangB x x.candidate = true} ∈ PiP 2 Spec.encInstance :=
    mem_PiP_of_decide 2 _ (inLangB_comp ComputableInPolyTime.id' (by fun_prop)) fun _ => Iff.rfl
  have h3 : {x : Instance | ((x.candidate, x.pos) : FitIn) ∈ FitsPos} ∈ PiP 2 Spec.encInstance :=
    PiP_of_SigmaP (by norm_num) (SigmaP_preimage (fun x : Instance => ((x.candidate, x.pos) : FitIn))
      (by fun_prop) fitsPos_mem fun _ => Iff.rfl)
  have h4 : {x : Instance | ((x.candidate, x.neg) : FitIn) ∈ FitsNeg} ∈ PiP 2 Spec.encInstance :=
    PiP_le (by norm_num) (PiP_preimage (fun x : Instance => ((x.candidate, x.neg) : FitIn))
      (by fun_prop) fitsNeg_mem fun _ => Iff.rfl)
  have h5 : {x : Instance | ((x.query, x.candidate) : CQ2) ∈ ContSet} ∈ PiP 2 Spec.encInstance :=
    PiP_of_SigmaP (by norm_num) (SigmaP_preimage (fun x : Instance => ((x.query, x.candidate) : CQ2))
      (by fun_prop) contSet_mem fun _ => Iff.rfl)
  refine SigmaP_of_PiP le_rfl ?_
  convert inter_mem_PiP h1 (inter_mem_PiP h2 (inter_mem_PiP (inter_mem_PiP h3 h4) h5)) using 1
  ext x
  simp only [CandSet, Cand, GenCandidate, Fits, Set.mem_setOf_eq, Set.mem_inter_iff, wfB_iff,
    inLangB_iff, FitsPos, FitsNeg, ContSet]

end Upper

open Cslib.Complexity in
theorem upper : {i | Problem.IsYes i} ∈ SigmaP 3 Spec.enc := by
  have := inter_mem_SigmaP Upper.candSet_mem Upper.e1_mem
  change {i | Problem.IsYes i} ∈ SigmaP 3 Spec.encInstance
  convert this using 1
  ext x
  rw [Set.mem_inter_iff]
  simp only [Set.mem_setOf_eq, Upper.CandSet, Upper.E1, Upper.isYes_iff]
  constructor
  · rintro ⟨hc, w, hg, hall⟩
    exact ⟨hc, w, hg, fun cd => hall cd.1 cd.2⟩
  · rintro ⟨hc, w, hg, hall⟩
    exact ⟨hc, w, hg, fun C1 D => hall (C1, D)⟩
