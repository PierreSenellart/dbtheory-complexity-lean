import Proof.Sem

/-!
# Witness words and reachability
-/

namespace Sem

open Reg FirstOrder Language Structure DescriptiveComplexity Classical

set_option linter.unusedSectionVars false

variable {A : Type} [Language.transSys.Structure A]

def ClOK (s : ℕ) (β : A → Bool) : Prop := ∀ c, RelMap (grpOf s) ![c] → ¬ Viol β c

def ConsP (s : ℕ) (β β' : A → Bool) : Prop :=
  ∀ x z, RelMap tsStateVar ![x] → cond2 s x z → β z = β' x

def tl (βs : List (A → Bool)) (βG : A → Bool) : List (ℕ × (A → Bool)) :=
  βs.map (fun β => ((11 : ℕ), β)) ++ [(12, βG)]

def headB : List (A → Bool) → (A → Bool) → (A → Bool)
  | [], βG => βG
  | β :: _, _ => β

def TailOK (βs : List (A → Bool)) (βG : A → Bool) : Prop :=
  (∀ c ∈ tl βs βG, ClOK c.1 c.2) ∧
    ∀ pre post a b, tl βs βG = pre ++ a :: b :: post → ConsP a.1 a.2 b.2

theorem tl_head (βs : List (A → Bool)) (βG : A → Bool) :
    ∃ s rest, tl βs βG = (s, headB βs βG) :: rest := by
  cases βs with
  | nil => exact ⟨12, [], rfl⟩
  | cons β βs => exact ⟨11, _, rfl⟩

theorem clausesHold_iff (s : ℕ) (β : A → Bool) :
    ClausesHold A (fun p => β p = true) (grpOf s) ↔ ClOK s β := by
  unfold ClausesHold ClOK Viol posI negI
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, h⟩ hv
    obtain ⟨h1, h2⟩ := hv x
    rcases h with ⟨hp, hb⟩ | ⟨hn, hb⟩
    · rw [h1 hp] at hb; cases hb
    · exact hb (h2 hn)
  · intro h
    by_contra hc
    push Not at hc
    refine h fun p => ⟨fun hp => ?_, fun hn => ?_⟩
    · have := (hc p).1 hp; simpa using this
    · have := (hc p).2 hn; simpa using this

theorem grpOf_10 : (grpOf 10 : Language.transSys.Relations 1) = tsSrcCl := by simp [grpOf]
theorem grpOf_11 : (grpOf 11 : Language.transSys.Relations 1) = tsStepCl := by simp [grpOf]
theorem grpOf_12 : (grpOf 12 : Language.transSys.Relations 1) = tsTgtCl := by simp [grpOf]

theorem tail_reach : ∀ (βs : List (A → Bool)) (βG : A → Bool), TailOK βs βG →
    ∃ S', IsGoal A S' ∧ Relation.ReflTransGen (StepRel A) (fun x => headB βs βG x = true) S'
  | [], βG, ⟨hc, _⟩ => by
    refine ⟨fun x => βG x = true, ⟨fun x => βG x = true, ?_, fun _ _ => Iff.rfl⟩,
      Relation.ReflTransGen.refl⟩
    have := hc (12, βG) (by simp [tl])
    rw [← grpOf_12, clausesHold_iff]; exact this
  | ν :: βs, βG, ⟨hc, hp⟩ => by
    have hok : TailOK βs βG := by
      constructor
      · intro c h
        apply hc c
        have : tl (ν :: βs) βG = (11, ν) :: tl βs βG := rfl
        rw [this]
        exact List.mem_cons_of_mem _ h
      · intro pre post a b h
        apply hp ((11, ν) :: pre) post a b
        have : tl (ν :: βs) βG = (11, ν) :: tl βs βG := rfl
        rw [this, h]; rfl
    obtain ⟨S', hG, hr⟩ := tail_reach βs βG hok
    refine ⟨S', hG, Relation.ReflTransGen.head ?_ hr⟩
    refine ⟨fun p => ν p = true, ?_, fun _ _ => Iff.rfl, ?_⟩
    · have := hc (11, ν) (by simp [tl])
      rw [← grpOf_11, clausesHold_iff]; exact this
    · intro x y hx hxy
      obtain ⟨s1, rest, hrest⟩ := tl_head βs βG
      have := hp [] rest (11, ν) (s1, headB βs βG) (by
        simp only [tl, List.map_cons, List.cons_append, List.nil_append] at hrest ⊢
        rw [hrest]) x y hx (Or.inr ⟨rfl, hxy⟩)
      simp only at this
      show ν y = true ↔ headB βs βG x = true
      rw [this]

theorem reach_tail {S S' : A → Prop} (h : Relation.ReflTransGen (StepRel A) S S')
    (hG : IsGoal A S') :
    ∃ βs βG, TailOK βs βG ∧ ∀ x, RelMap tsStateVar ![x] → (headB βs βG x = true ↔ S x) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨μ, hcl, hr⟩ := hG
    refine ⟨[], fun p => decide (μ p), ⟨fun c hc => ?_, fun pre post a b h => ?_⟩, fun x hx => ?_⟩
    · simp only [tl, List.map_nil, List.nil_append, List.mem_singleton] at hc
      subst hc
      rw [← clausesHold_iff, grpOf_12]
      simpa using hcl
    · exfalso
      have := congrArg List.length h
      simp [tl] at this
      omega
    · simpa [headB] using hr x hx
  | head hstep _ ih =>
    rename_i S0 S1
    obtain ⟨βs, βG, ⟨hc, hp⟩, hh⟩ := ih
    obtain ⟨ν, hcl, hr, hw⟩ := hstep
    refine ⟨(fun p => decide (ν p)) :: βs, βG, ⟨fun c hcm => ?_, fun pre post a b h => ?_⟩,
      fun x hx => ?_⟩
    · simp only [tl, List.map_cons, List.cons_append, List.mem_cons] at hcm
      rcases hcm with rfl | hcm
      · rw [← clausesHold_iff, grpOf_11]
        simpa using hcl
      · exact hc c hcm
    · simp only [tl, List.map_cons, List.cons_append] at h
      rcases pre with _ | ⟨a0, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨s1, rest, hr1⟩ := tl_head βs βG
        have hb : b = (s1, headB βs βG) := by
          have : tl βs βG = b :: post := hrest
          rw [hr1] at this; exact (List.cons.inj this).1.symm
        subst hb
        intro x z hx hz
        rcases hz with ⟨h10, -⟩ | ⟨-, hxz⟩
        · cases h10
        · have := (hh x hx)
          show decide (ν z) = headB βs βG x
          rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
          exact hw x z hx hxz
      · simp only [List.cons_append, List.cons.injEq] at h
        exact hp pre post a b h.2
    · simp only [headB, decide_eq_true_eq]
      exact hr x hx

theorem notBad1_iff (ch : List (ℕ × (A → Bool))) : ¬ Bad1 ch ↔ ∀ c ∈ ch, ClOK c.1 c.2 := by
  unfold Bad1 ClOK
  constructor
  · intro h c hc d hd hv
    exact h ⟨c.1, c.2, hc, d, hd, hv⟩
  · rintro h ⟨s, β, hm, d, hd, hv⟩
    exact h (s, β) hm d hd hv

theorem notBad2_iff (ch : List (ℕ × (A → Bool))) : ¬ Bad2 ch ↔
    ∀ pre post a b, ch = pre ++ a :: b :: post → (b.1 = 11 ∨ b.1 = 12) → ConsP a.1 a.2 b.2 := by
  unfold Bad2 ConsP
  constructor
  · intro h pre post a b he hs x z hx hz
    by_contra hne
    exact h ⟨pre, post, a.1, a.2, b.1, b.2, by simpa using he, hs, x, z, hx, hz, hne⟩
  · rintro h ⟨pre, post, s, β, s', β', he, hs, x, z, hx, hz, hne⟩
    exact hne (h pre post (s, β) (s', β') he hs x z hx hz)

theorem tl_sep (βs : List (A → Bool)) (βG : A → Bool) : ∀ c ∈ tl βs βG, c.1 = 11 ∨ c.1 = 12 := by
  intro c hc
  simp only [tl, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨β, -, rfl⟩ | rfl <;> simp

theorem fCh_eq (β0 : A → Bool) (βs : List (A → Bool)) (βG : A → Bool) :
    fCh β0 βs βG = (10, β0) :: tl βs βG := rfl

theorem sr_iff_good :
    SuccinctReachable A ↔ ∃ (β0 : A → Bool) (βs : List (A → Bool)) (βG : A → Bool), ¬ Bad1 (fCh β0 βs βG) ∧ ¬ Bad2 (fCh β0 βs βG) := by
  constructor
  · rintro ⟨S, S', ⟨ν, hcl, hr⟩, hG, hreach⟩
    obtain ⟨βs, βG, ⟨hc, hp⟩, hh⟩ := reach_tail hreach hG
    refine ⟨fun p => decide (ν p), βs, βG, ?_, ?_⟩
    · rw [notBad1_iff, fCh_eq]
      intro c hcm
      rcases List.mem_cons.mp hcm with rfl | hcm
      · rw [← clausesHold_iff, grpOf_10]; simpa using hcl
      · exact hc c hcm
    · rw [notBad2_iff, fCh_eq]
      intro pre post a b he hs
      rcases pre with _ | ⟨a0, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, hrest⟩ := he
        obtain ⟨s1, rest, hr1⟩ := tl_head βs βG
        have hb : b = (s1, headB βs βG) := by
          rw [hr1] at hrest; exact (List.cons.inj hrest).1.symm
        subst hb
        intro x z hx hz
        rcases hz with ⟨-, hzx⟩ | ⟨h11, -⟩
        · rw [hzx]
          rw [Bool.eq_iff_iff, decide_eq_true_iff, hh x hx]
          exact hr x hx
        · cases h11
      · simp only [List.cons_append, List.cons.injEq] at he
        exact hp pre post a b he.2
  · rintro ⟨β0, βs, βG, h1, h2⟩
    rw [notBad1_iff, fCh_eq] at h1
    rw [notBad2_iff, fCh_eq] at h2
    have hok : TailOK βs βG := by
      refine ⟨fun c hc => h1 c (List.mem_cons_of_mem _ hc), fun pre post a b he => ?_⟩
      exact h2 ((10, β0) :: pre) post a b (by rw [he]; rfl)
        (tl_sep βs βG b (by rw [he]; simp))
    obtain ⟨S', hG, hr⟩ := tail_reach βs βG hok
    refine ⟨_, S', ⟨fun p => β0 p = true, ?_, ?_⟩, hG, hr⟩
    · have := h1 (10, β0) (by simp)
      rw [← grpOf_10, clausesHold_iff]; exact this
    · intro x hx
      obtain ⟨s1, rest, hr1⟩ := tl_head βs βG
      have := h2 [] rest (10, β0) (s1, headB βs βG) (by rw [hr1]; rfl)
        (tl_sep βs βG _ (by rw [hr1]; simp)) x x hx (Or.inl ⟨rfl, rfl⟩)
      simp only at this
      show β0 x = true ↔ headB βs βG x = true
      rw [this]

theorem contain_iff (els : List A) (hnd : els.Nodup) (hall : ∀ a, a ∈ els) :
    (regF els).matches' ≤ (regR els).matches' ↔ ¬ SuccinctReachable A := by
  rw [sr_iff_good]
  constructor
  · rintro h ⟨β0, βs, βG, h1, h2⟩
    have hw := h ((mem_regF els hnd).mpr ⟨β0, βs, βG, rfl⟩)
    rcases (mem_regR els hall (fCh_sep β0 βs βG)).mp hw with h' | h'
    · exact h1 h'
    · exact h2 h'
  · intro h w hw
    obtain ⟨β0, βs, βG, rfl⟩ := (mem_regF els hnd).mp hw
    by_contra hn0
    have hn : ¬ (wordOf els (fCh β0 βs βG) ∈ (regR els).matches') := hn0
    rw [mem_regR els hall (fCh_sep β0 βs βG)] at hn
    push Not at hn
    exact h ⟨β0, βs, βG, hn.1, hn.2⟩

end Sem
