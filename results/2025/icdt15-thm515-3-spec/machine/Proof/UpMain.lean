import Proof.UpClass

/-!
# `⪯^edit-dist-specialization-verification` is in `Σᵖ₃`
-/

namespace Up

open Problem Turing.MultiTapeTM Spec Cslib.Complexity ComputableInPolyTime

abbrev X1 := Instance × W1
abbrev encX1 : X1 ↪ List Bool := encPair enc encW1
abbrev X2 := X1 × W2
abbrev encX2 : X2 ↪ List Bool := encPair encX1 encW2

/-! ### The universal block -/

/-- The polynomial-time part of `Good2`. -/
def p2B (p : X2) : Bool :=
  !(decide p.2.1.Nodup) || !(decide p.2.2.Nodup) ||
    !(inLB (schemaL p.1.1.query p.1.1.pos p.1.1.neg) p.1.1.query.head.length
      ⟨p.1.1.query.head, p.2.2⟩) ||
    !(p.2.1.all (fun f => p.1.1.query.body.contains f)) ||
    decide (valL p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ sdCard p.2.1 p.2.2)

def rD2 (p : X2) : CQ := ⟨p.1.1.query.head, p.2.2⟩

def PosEx : Set X2 :=
  {p | ∃ i < p.1.1.pos.length, (p, i) ∈
    (fun z : X2 × ℕ => accRed (rD2 z.1) (z.1.1.1.pos.getD z.2 dflt)) ⁻¹' HOMsᶜ}
def NegEx : Set X2 :=
  {p | ∃ i < p.1.1.neg.length, (p, i) ∈
    (fun z : X2 × ℕ => accRed (rD2 z.1) (z.1.1.1.neg.getD z.2 dflt)) ⁻¹' HOMs}
def ContNot : Set X2 :=
  (fun p : X2 => (((p.1.1.query.body, p.1.1.query.head), (p.2.2, p.1.1.query.head)) : HI)) ⁻¹'
    HOMsᶜ
def NSE1 : Set X2 := (fun p : X2 => (p.2.1, p.1.1.query.head)) ⁻¹' NSEs
def HomNot1 : Set X2 :=
  (fun p : X2 => (((p.1.1.query.body, p.1.1.query.head), (p.2.1, p.1.1.query.head)) : HI)) ⁻¹'
    HOMsᶜ
def NSE2 : Set X2 := (fun p : X2 => (p.2.2, p.1.1.query.head)) ⁻¹' NSEs

def G2 : Set X2 := {p | p2B p = true} ∪ PosEx ∪ NegEx ∪ ContNot ∪ NSE1 ∪ HomNot1 ∪ NSE2

lemma spec_iff (x : Instance) (r : CQ) : SpecCandidate x.query x.pos x.neg r ↔
    inLB (schemaL x.query x.pos x.neg) x.query.head.length r = true ∧
      (∀ i < x.pos.length, accRed r (x.pos.getD i dflt) ∈ HOMs) ∧
      (∀ i < x.neg.length, accRed r (x.neg.getD i dflt) ∉ HOMs) ∧
      (((x.query.body, x.query.head), (r.body, r.head)) : HI) ∈ HOMs := by
  rw [inLB_iff, schemaL_eq, ← containedIn_iff_HOMs]
  unfold SpecCandidate CQ.Fits
  rw [forall_mem_iff_getD (P := fun e => r.Accepts e),
    forall_mem_iff_getD (P := fun e => ¬ r.Accepts e)]
  simp only [accepts_iff_HOMs, and_assoc]

lemma good2_iff (p : X2) : Good2 p.1.1 p.1.2 p.2 ↔ p ∈ G2 := by
  obtain ⟨⟨x, w⟩, ⟨D₁, D₂⟩⟩ := p
  have hspec := spec_iff x ⟨x.query.head, D₂⟩
  have hcore1 : CoreOfL D₁ x.query.body x.query.head ↔
      (D₁.all fun f => x.query.body.contains f) = true ∧ (D₁, x.query.head) ∉ NSEs ∧
        (((x.query.body, x.query.head), (D₁, x.query.head)) : HI) ∈ HOMs := by
    rw [coreOfL_iff']; simp
  have hcore2 : IsCore D₂.toFinset x.query.head ↔ (D₂, x.query.head) ∉ NSEs := isCore_iff
  have hp2 : p2B ((x, w), (D₁, D₂)) = true ↔
      ¬ D₁.Nodup ∨ ¬ D₂.Nodup ∨
        ¬ inLB (schemaL x.query x.pos x.neg) x.query.head.length ⟨x.query.head, D₂⟩ = true ∨
        ¬ (D₁.all fun f => x.query.body.contains f) = true ∨
        valL w.1 w.2.1 w.2.2 ≤ sdCard D₁ D₂ := by
    simp only [p2B, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, Bool.eq_false_iff, ne_eq, or_assoc]
  show Good2 x w (D₁, D₂) ↔ _
  unfold Good2 G2
  simp only [Set.mem_union, Set.mem_ofPred_eq, PosEx, NegEx, ContNot, NSE1, HomNot1, NSE2,
    Set.mem_preimage, Set.mem_compl_iff, rD2]
  rw [hspec, hcore1, hcore2, hp2]
  have e1 : (∀ i < x.pos.length, accRed ⟨x.query.head, D₂⟩ (x.pos.getD i dflt) ∈ HOMs) ↔
      ¬ ∃ i < x.pos.length, accRed ⟨x.query.head, D₂⟩ (x.pos.getD i dflt) ∉ HOMs := by
    push Not; rfl
  have e2 : (∀ i < x.neg.length, accRed ⟨x.query.head, D₂⟩ (x.neg.getD i dflt) ∉ HOMs) ↔
      ¬ ∃ i < x.neg.length, accRed ⟨x.query.head, D₂⟩ (x.neg.getD i dflt) ∈ HOMs := by
    push Not; rfl
  rw [e1, e2]
  dsimp only
  generalize D₁.Nodup = a1
  generalize D₂.Nodup = a2
  generalize (inLB (schemaL x.query x.pos x.neg) x.query.head.length ⟨x.query.head, D₂⟩ = true) = a3
  generalize (∃ i < x.pos.length, accRed ⟨x.query.head, D₂⟩ (x.pos.getD i dflt) ∉ HOMs) = a4
  generalize (∃ i < x.neg.length, accRed ⟨x.query.head, D₂⟩ (x.neg.getD i dflt) ∈ HOMs) = a5
  generalize ((((x.query.body, x.query.head), (D₂, x.query.head)) : HI) ∈ HOMs) = a6
  generalize ((D₁.all fun f => x.query.body.contains f) = true) = a7
  generalize ((D₁, x.query.head) ∈ NSEs) = a8
  generalize ((((x.query.body, x.query.head), (D₁, x.query.head)) : HI) ∈ HOMs) = a9
  generalize ((D₂, x.query.head) ∈ NSEs) = a10
  generalize (valL w.1 w.2.1 w.2.2 ≤ sdCard D₁ D₂) = a11
  constructor
  · intro h
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2, h3, h7, h11⟩, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩, h10⟩ := hc
    exact h11 (h h1 h2 ⟨h3, h4, h5, h6⟩ ⟨h7, h8, h9⟩ h10)
  · rintro h h1 h2 ⟨h3, h4, h5, h6⟩ ⟨h7, h8, h9⟩ h10
    rcases h with ((((((h | h | h | h | h) | h) | h) | h) | h) | h) | h
    all_goals first | exact h | exact absurd h ‹_› | exact absurd ‹_› h

theorem G2_mem : G2 ∈ PiP 2 encX2 := by
  have hpred : {p : X2 | p2B p = true} ∈ PiP 2 encX2 := by
    refine P_Pi ⟨p2B, ?_, fun _ => Iff.rfl⟩
    have h1 := decide_nodup (encA := encAtom) (encIn := encX2) (list := fun p => p.2.1)
      (by fun_prop)
    have h2 := decide_nodup (encA := encAtom) (encIn := encX2) (list := fun p => p.2.2)
      (by fun_prop)
    have h3 : ComputableInPolyTime (fun p : X2 =>
        inLB (schemaL p.1.1.query p.1.1.pos p.1.1.neg) p.1.1.query.head.length
          ⟨p.1.1.query.head, p.2.2⟩) encX2 encBool := by
      have h := schemaL_pt.comp (show ComputableInPolyTime (fun p : X2 => p.1.1) encX2 enc by
        polytime)
      have hin : ComputableInPolyTime (fun p : X2 => (schemaL p.1.1.query p.1.1.pos p.1.1.neg,
          p.1.1.query.head.length, (⟨p.1.1.query.head, p.2.2⟩ : CQ))) encX2
          (encPair (encList (encPair encNat encNat)) (encPair encNat encCQ)) := by polytime
      exact inLB_pt.comp hin
    have h4 : ComputableInPolyTime (fun p : X2 => p.2.1.all fun f => p.1.1.query.body.contains f)
        encX2 encBool := by polytime
    have h5 : ComputableInPolyTime (fun p : X2 =>
        decide (valL p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ sdCard p.2.1 p.2.2)) encX2 encBool := by
      have := sdCard_pt; have := valL_pt; polytime
    unfold p2B
    exact bool_or' (bool_or' (bool_or' (bool_or' (bool_not.comp h1) (bool_not.comp h2))
      (bool_not.comp h3)) (bool_not.comp h4)) h5
  have hpos : PosEx ∈ PiP 2 encX2 := by
    refine PiP_mono (by norm_num : 1 ≤ 2) (mem_PiP_exists_lt (by polytime) (coNP_Pi le_rfl ?_))
    refine pre_coNP ?_ HOMs_NP
    unfold accRed rD2 dflt; polytime
  have hneg : NegEx ∈ PiP 2 encX2 := by
    refine PiP_mono (by norm_num : 2 ≤ 2) (SigmaP_subset_PiP_succ 1
      (mem_SigmaP_exists_lt (by polytime) (NP_S le_rfl ?_)))
    refine pre_NP ?_ HOMs_NP
    unfold accRed rD2 dflt; polytime
  have hc := pre_NP (encγ := encX2)
    (f := fun p : X2 => (((p.1.1.query.body, p.1.1.query.head), (p.2.2, p.1.1.query.head)) : HI))
    (by polytime) HOMs_NP
  have hcont : ContNot ∈ PiP 2 encX2 := coNP_Pi (by norm_num) (by simpa [ContNot] using hc)
  have hnse1 : NSE1 ∈ PiP 2 encX2 := NP_Pi le_rfl (pre_NP (encγ := encX2)
    (f := fun p : X2 => (p.2.1, p.1.1.query.head)) (by polytime) NSEs_NP)
  have hh := pre_NP (encγ := encX2)
    (f := fun p : X2 => (((p.1.1.query.body, p.1.1.query.head), (p.2.1, p.1.1.query.head)) : HI))
    (by polytime) HOMs_NP
  have hhom1 : HomNot1 ∈ PiP 2 encX2 := coNP_Pi (by norm_num) (by simpa [HomNot1] using hh)
  have hnse2 : NSE2 ∈ PiP 2 encX2 := NP_Pi le_rfl (pre_NP (encγ := encX2)
    (f := fun p : X2 => (p.2.2, p.1.1.query.head)) (by polytime) NSEs_NP)
  unfold G2
  exact union_mem_PiP (union_mem_PiP (union_mem_PiP (union_mem_PiP (union_mem_PiP
    (union_mem_PiP hpred hpos) hneg) hcont) hnse1) hhom1) hnse2

def Fa : Set X1 := {p | ∀ u, (encW2 u).length ≤ N2 p.1 → (p, u) ∈ G2}

theorem Fa_mem : Fa ∈ PiP 2 encX1 :=
  mem_PiP_forall_decoded (by norm_num) W2D (N := fun p : X1 => N2 p.1)
    (by unfold N2; polytime) G2_mem

/-! ### The existential block -/

def p1B (p : X1) : Bool :=
  decide p.2.1.Nodup && decide p.2.2.1.Nodup &&
    p.2.1.all (fun f => p.1.query.body.contains f) &&
    p.2.2.1.all (fun f => p.1.candidate.body.contains f) &&
    validRen p.2.2.2 p.2.2.1 p.1.candidate.head p.1.query.head

def B1 : Set X1 :=
  {p | p1B p = true} ∩
    ((fun p : X1 => (p.2.1, p.1.query.head)) ⁻¹' NSEsᶜ) ∩
    ((fun p : X1 => (p.2.2.1, p.1.candidate.head)) ⁻¹' NSEsᶜ) ∩
    ((fun p : X1 => (((p.1.query.body, p.1.query.head), (p.2.1, p.1.query.head)) : HI)) ⁻¹'
      HOMs) ∩
    ((fun p : X1 =>
      (((p.1.candidate.body, p.1.candidate.head), (p.2.2.1, p.1.candidate.head)) : HI)) ⁻¹'
      HOMs) ∩
    Fa

lemma B1_iff (p : X1) : p ∈ B1 ↔ Good1 p.1 p.2 ∧ ∀ u : W2, (encW2 u).length ≤ N2 p.1 →
    Good2 p.1 p.2 u := by
  obtain ⟨x, C₁, C₂, π⟩ := p
  have hc1 := coreOfL_iff' (C := C₁) (I := x.query.body) (a := x.query.head)
  have hc2 := coreOfL_iff' (C := C₂) (I := x.candidate.body) (a := x.candidate.head)
  simp only [B1, Fa, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
    p1B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    Good1, hc1, hc2]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨⟨h1, h2, ⟨h3, h6, h8⟩, ⟨h4, h7, h9⟩, h5⟩, fun u hu => (good2_iff _).2 (h10 u hu)⟩
  · rintro ⟨⟨h1, h2, ⟨h3, h6, h8⟩, ⟨h4, h7, h9⟩, h5⟩, h10⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
      fun u hu => (good2_iff ((x, C₁, C₂, π), u)).1 (h10 u hu)⟩

theorem B1_mem : B1 ∈ SigmaP 3 encX1 := by
  have hp : {p : X1 | p1B p = true} ∈ SigmaP 3 encX1 := by
    refine P_S ⟨p1B, ?_, fun _ => Iff.rfl⟩
    have := validRen_pt
    have h1 := decide_nodup (encA := encAtom) (encIn := encX1) (list := fun p => p.2.1)
      (by fun_prop)
    have h2 := decide_nodup (encA := encAtom) (encIn := encX1) (list := fun p => p.2.2.1)
      (by fun_prop)
    unfold p1B
    polytime
  have hn1 : ((fun p : X1 => (p.2.1, p.1.query.head)) ⁻¹' NSEsᶜ) ∈ SigmaP 3 encX1 :=
    coNP_S (by norm_num) (by simpa using pre_NP (by polytime) NSEs_NP)
  have hn2 : ((fun p : X1 => (p.2.2.1, p.1.candidate.head)) ⁻¹' NSEsᶜ) ∈ SigmaP 3 encX1 :=
    coNP_S (by norm_num) (by simpa using pre_NP (by polytime) NSEs_NP)
  have hh1 := NP_S (k := 3) (by norm_num) (pre_NP (encγ := encX1)
    (f := fun p : X1 => (((p.1.query.body, p.1.query.head), (p.2.1, p.1.query.head)) : HI))
    (by polytime) HOMs_NP)
  have hh2 := NP_S (k := 3) (by norm_num) (pre_NP (encγ := encX1)
    (f := fun p : X1 =>
      (((p.1.candidate.body, p.1.candidate.head), (p.2.2.1, p.1.candidate.head)) : HI))
    (by polytime) HOMs_NP)
  have hfa : Fa ∈ SigmaP 3 encX1 := PiP_subset_SigmaP_succ 2 Fa_mem
  unfold B1
  exact inter_mem_SigmaP (inter_mem_SigmaP (inter_mem_SigmaP (inter_mem_SigmaP
    (inter_mem_SigmaP hp hn1) hn2) hh1) hh2) hfa

/-! ### Assembly -/

theorem mem_SigmaP_three : {i : Instance | IsYes i} ∈ SigmaP 3 enc := by
  have hwf : {x : Instance | wfB x = true} ∈ SigmaP 3 enc := P_S ⟨wfB, wfB_pt, fun _ => Iff.rfl⟩
  have hinL : {x : Instance | inLB (schemaL x.query x.pos x.neg) x.query.head.length
      x.candidate = true} ∈ SigmaP 3 enc := by
    refine P_S ⟨_, ?_, fun _ => Iff.rfl⟩
    have := inLB_pt; polytime
  have hpos : {x : Instance | ∀ i < x.pos.length, (x, i) ∈
      (fun z : Instance × ℕ => accRed z.1.candidate (z.1.pos.getD z.2 dflt)) ⁻¹' HOMs} ∈
      SigmaP 3 enc := by
    refine SigmaP_mono (by norm_num : 1 ≤ 3) (mem_SigmaP_of_forall_lt (by polytime)
      (NP_S le_rfl (pre_NP ?_ HOMs_NP)))
    unfold accRed dflt; polytime
  have hneg : {x : Instance | ∀ i < x.neg.length, (x, i) ∈
      ((fun z : Instance × ℕ => accRed z.1.candidate (z.1.neg.getD z.2 dflt)) ⁻¹' HOMsᶜ)} ∈
      SigmaP 3 enc := by
    refine SigmaP_mono (by norm_num : 2 ≤ 3) (PiP_subset_SigmaP_succ 1
      (mem_PiP_of_forall_lt (by polytime) (coNP_Pi le_rfl ?_)))
    refine pre_coNP ?_ HOMs_NP
    unfold accRed dflt; polytime
  have hcont := NP_S (k := 3) (by norm_num) (pre_NP (encγ := enc)
    (f := fun x : Instance =>
      (((x.query.body, x.query.head), (x.candidate.body, x.candidate.head)) : HI))
    (by polytime) HOMs_NP)
  have hE : {x : Instance | ∃ w, (encW1 w).length ≤ N1 x ∧ (x, w) ∈ B1} ∈ SigmaP 3 enc :=
    mem_SigmaP_exists_decoded (by norm_num) W1D (by unfold N1; polytime) B1_mem
  convert inter_mem_SigmaP (inter_mem_SigmaP (inter_mem_SigmaP (inter_mem_SigmaP
    (inter_mem_SigmaP hwf hinL) hpos) hneg) hcont) hE using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
  rw [char x, ← wfB_iff, spec_iff]
  simp only [B1_iff]
  constructor
  · rintro ⟨h1, ⟨h2, h3, h4, h5⟩, w, h6, h7⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, w, h6, h7⟩
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, w, h6, h7⟩
    exact ⟨h1, ⟨h2, h3, h4, h5⟩, w, h6, h7⟩

end Up
