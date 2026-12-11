import Proof.Checks

/-!
# Characterization of the yes-instances

Following Theorem 4.4 of the paper: `q'` is a ⪯^cod-generalization for `(q, E)` iff it is a
most-specific fitting CQ for `(E⁺ ∪ {e_q}, E⁻)`, i.e. iff it fits these examples and is equivalent
to the product of `e_q` and the positive examples (when the number of examples is bounded, the
product has polynomial size).
-/

namespace Proof

open Problem

noncomputable section

@[simp] theorem raw_fst (x : Instance) : (raw x).1 = (x.q.head, x.q.body) := rfl
@[simp] theorem raw_q' (x : Instance) : (raw x).2.2 = (x.q'.head, x.q'.body) := rfl

def B1 (b : ℕ) : Set Instance := {x | check1 b (raw x) = true}

def B2 : Set Instance := {x | ∀ e ∈ exs (raw x), ∃ h, HomL x.q'.body x.q'.head e.1 e.2 h}

def B3 (b : ℕ) : Set Instance :=
  {x | ∃ g : List ℕ → ℕ, (∀ c ∈ combos b (raw x), ((patom c).1, (patom c).2.map g) ∈ x.q'.body) ∧
    (headT b (raw x)).map g = x.q'.head}

def Cn : Set Instance := {x | ∃ e ∈ (raw x).2.1.2, ∃ h, HomL x.q'.body x.q'.head e.1 e.2 h}

/-- The product of `e_q` and the (first `b`) positive examples. -/
def qP (b : ℕ) (x : Instance) : CQ := qPL (b + 1) x.q.head.length (exsT b (raw x))

theorem forall_posneg (x : Instance) (P : REx → Prop) :
    (∀ r ∈ (raw x).2.1.1 ++ (raw x).2.1.2, P r) ↔ ∀ e ∈ x.E.pos ∪ x.E.neg, P (rawEx e) := by
  constructor
  · intro h e he
    rcases Finset.mem_union.1 he with he | he
    · exact h _ (List.mem_append_left _ ((mem_pos x _).2 ⟨e, he, rfl⟩))
    · exact h _ (List.mem_append_right _ ((mem_neg x _).2 ⟨e, he, rfl⟩))
  · intro h r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨e, he, rfl⟩ := (mem_pos x r).1 hr
      exact h e (Finset.mem_union_left _ he)
    · obtain ⟨e, he, rfl⟩ := (mem_neg x r).1 hr
      exact h e (Finset.mem_union_right _ he)

theorem exists_posneg (x : Instance) (P : REx → Prop) :
    (∃ r ∈ (raw x).2.1.1 ++ (raw x).2.1.2, P r) ↔ ∃ e ∈ x.E.pos ∪ x.E.neg, P (rawEx e) := by
  have := forall_posneg x (fun r => ¬ P r)
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨r, hr, hP⟩ := h
    exact this.2 hc r hr hP
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨e, he, hP⟩ := h
    exact this.1 hc e he hP

theorem safeB_iff (q : CQ) : safeB (q.head, q.body) = true ↔ q.Safe := by
  simp [safeB, CQ.Safe]

theorem wfB_iff (x : Instance) : wfB (raw x) = true ↔ WellFormed x := by
  have h := forall_posneg x (fun e => e.2.length = x.q.head.length ∧ ∀ a ∈ e.2, ∃ f ∈ e.1, a ∈ f.2)
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  simp only [raw_fst, raw_q', safeB_iff]
  rw [h]
  simp only [WellFormed, CQ.arity, rawEx_snd, mem_rawEx, adom, Set.mem_ofPred_eq]
  tauto

theorem symB_iff (x : Instance) :
    symB (raw x) = true ↔ x.q'.symbols ⊆ x.q.symbols ∪ x.E.symbols := by
  simp only [symB, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [Set.subset_def]
  constructor
  · rintro h s ⟨α, hα, rfl⟩
    rcases h α hα with ⟨β, hβ, h1, h2⟩ | hE
    · exact Or.inl ⟨β, hβ, by simp [relSym, h1, h2]⟩
    · obtain ⟨e, he, f, hf, h1, h2⟩ := (exists_posneg x _).1 hE
      exact Or.inr ⟨e, he, f, (mem_rawEx e f).1 hf, by simp [relSym, h1, h2]⟩
  · intro h α hα
    rcases h (relSym α) ⟨α, hα, rfl⟩ with ⟨β, hβ, hs⟩ | ⟨e, he, f, hf, hs⟩
    · simp only [relSym, Prod.mk.injEq] at hs
      exact Or.inl ⟨β, hβ, hs⟩
    · simp only [relSym, Prod.mk.injEq] at hs
      exact Or.inr ((exists_posneg x _).2 ⟨e, he, f, (mem_rawEx e f).2 hf, hs⟩)

theorem check1_iff (b : ℕ) (x : Instance) :
    x ∈ B1 b ↔ WellFormed x ∧ x.numExamples ≤ b ∧ Candidate x.q x.E x.q' := by
  simp only [B1, Set.mem_ofPred_eq, check1, Bool.and_eq_true, decide_eq_true_eq, wfB_iff,
    symB_iff, length_pos, length_neg, Instance.numExamples, Candidate]
  constructor
  · rintro ⟨⟨hw, hs⟩, hc⟩
    exact ⟨hw, hc, hw.2.1, hw.2.2.1, hs⟩
  · rintro ⟨hw, hc, -, -, hs⟩
    exact ⟨⟨hw, hs⟩, hc⟩

theorem B2_iff (x : Instance) :
    x ∈ B2 ↔ (∀ e ∈ x.E.pos, e.2 ∈ x.q'.eval e.1) ∧ Contained x.q x.q' := by
  simp only [B2, Set.mem_ofPred_eq, exs, List.forall_mem_cons, contained_iff]
  rw [and_comm]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h e he
    exact (eval_iff _ _).2 (h _ ((mem_pos x _).2 ⟨e, he, rfl⟩))
  · intro h r hr
    obtain ⟨e, he, rfl⟩ := (mem_pos x r).1 hr
    exact (eval_iff _ _).1 (h e he)

theorem Cn_iff (x : Instance) : x ∈ Cn ↔ ∃ e ∈ x.E.neg, e.2 ∈ x.q'.eval e.1 := by
  simp only [Cn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨e, he, rfl⟩ := (mem_neg x r).1 hr
    exact ⟨e, he, (eval_iff _ _).2 h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨_, (mem_neg x _).2 ⟨e, he, rfl⟩, (eval_iff _ _).1 h⟩

theorem B3_iff (b : ℕ) (x : Instance) : x ∈ B3 b ↔ Contained x.q' (qP b x) := by
  rw [contained_iff]
  simp only [B3, Set.mem_ofPred_eq, qP, qPL, HomL, List.forall_mem_map, List.map_map]
  constructor
  · rintro ⟨g, hg1, hg2⟩
    refine ⟨unι g, fun c hc => ?_, ?_⟩
    · have : (unι g ∘ ι) = g := funext (unι_ι g)
      rw [this]
      exact hg1 c hc
    · have : (unι g ∘ ι) = g := funext (unι_ι g)
      rw [this]
      exact hg2
  · rintro ⟨h, h1, h2⟩
    exact ⟨h ∘ ι, h1, h2⟩

theorem exsT_length (b : ℕ) (R : RInst) : (exsT b R).length ≤ b + 1 := by
  simp only [exsT, List.length_cons, List.length_take]
  omega

theorem exsT_ne (b : ℕ) (R : RInst) : exsT b R ≠ [] := List.cons_ne_nil _ _

theorem homs_of_fits (b : ℕ) (x : Instance) (Q : CQ)
    (hpos : ∀ e ∈ x.E.pos, e.2 ∈ Q.eval e.1) (hq : Contained x.q Q) :
    ∀ r ∈ exsT b (raw x), ∃ h, HomL Q.body Q.head r.1 r.2 h := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact (contained_iff _ _).1 hq
  · obtain ⟨e, he, rfl⟩ := (mem_pos x r).1 (List.mem_of_mem_take hr)
    exact (eval_iff _ _).1 (hpos e he)

theorem qP_contained (b : ℕ) (x : Instance) (Q : CQ) (hk : Q.head.length = x.q.head.length)
    (hpos : ∀ e ∈ x.E.pos, e.2 ∈ Q.eval e.1) (hq : Contained x.q Q) :
    Contained (qP b x) Q := by
  classical
  have hH := homs_of_fits b x Q hpos hq
  let H : REx → ℕ → ℕ := fun e =>
    if h : ∃ h, HomL Q.body Q.head e.1 e.2 h then h.choose else id
  have hH' : ∀ r ∈ exsT b (raw x), HomL Q.body Q.head r.1 r.2 (H r) := fun r hr => by
    simp only [H, hH r hr, ↓reduceDIte]
    exact (hH r hr).choose_spec
  exact (contained_iff _ _).2
    ⟨_, prod_univ (exsT_length b (raw x)) (exsT_ne b (raw x)) hk H hH'⟩

theorem main_char (b : ℕ) (x : Instance) :
    IsYes b x ↔ x ∈ B1 b ∧ x ∈ B2 ∧ x ∈ B3 b ∧ x ∉ Cn := by
  rw [check1_iff, B2_iff, B3_iff, Cn_iff]
  constructor
  · rintro ⟨hWF, hcnt, hCand, ⟨⟨hfp, hfn⟩, hcont⟩, hmin⟩
    refine ⟨⟨hWF, hcnt, hCand⟩, ⟨hfp, hcont⟩, ?_, fun ⟨e, he, h⟩ => hfn e he h⟩
    by_contra hn3
    apply hmin
    have hk' : x.q'.head.length = x.q.head.length := hCand.2.1
    have hqPq' : Contained (qP b x) x.q' := qP_contained b x x.q' hk' hfp hcont
    have htake : (raw x).2.1.1.take b = (raw x).2.1.1 := by
      apply List.take_of_length_le
      rw [length_pos]
      simp only [Instance.numExamples] at hcnt
      omega
    have hkall : ∀ r ∈ exsT b (raw x), r.2.length = x.q.head.length := by
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · obtain ⟨e, he, rfl⟩ := (mem_pos x r).1 (List.mem_of_mem_take hr)
        exact (hWF.2.2.2 e (Finset.mem_union_left _ he)).1
    have hproj : ∀ r ∈ exsT b (raw x), ∃ h, HomL (qP b x).body (qP b x).head r.1 r.2 h := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact ⟨_, prod_proj (exsT_length b (raw x)) hkall i hi⟩
    have hqqP : Contained x.q (qP b x) :=
      (contained_iff _ _).2 (hproj _ List.mem_cons_self)
    refine ⟨qP b x, ⟨?_, ?_, ?_⟩, ⟨⟨fun e he => ?_, fun e he h => ?_⟩, hqqP⟩, ?_, ?_⟩
    · obtain ⟨h, hh⟩ := (contained_iff _ _).1 hqPq'
      exact safe_of_hom hCand.1 hh
    · exact qPL_head_length _ _ _
    · rintro s ⟨β, hβ, rfl⟩
      obtain ⟨α, hα, hs⟩ := qPL_sym (exsT_length b (raw x)) β hβ
      exact Or.inl ⟨α, hα, hs⟩
    · have hr : rawEx e ∈ exsT b (raw x) := by
        rw [exsT, htake]
        exact List.mem_cons_of_mem _ ((mem_pos x _).2 ⟨e, he, rfl⟩)
      exact (eval_iff _ _).2 (hproj _ hr)
    · exact hfn e he (hqPq' _ h)
    · exact codLE_of hqqP hqPq'
    · exact fun hle => hn3 (contained_of_codLE hle hqqP)
  · rintro ⟨⟨hWF, hcnt, hCand⟩, ⟨hfp, hcont⟩, h3, h4⟩
    refine ⟨hWF, hcnt, hCand, ⟨⟨hfp, fun e he h => h4 ⟨e, he, h⟩⟩, hcont⟩, ?_⟩
    rintro ⟨q'', hc'', ⟨⟨hp'', -⟩, hq''⟩, hlt⟩
    have h1 : Contained (qP b x) q'' := qP_contained b x q'' hc''.2.1 hp'' hq''
    exact hlt.2 (codLE_of hcont (contained_trans h3 h1))

end

end Proof
