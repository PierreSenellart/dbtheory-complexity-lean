import Proof.InterpNum

/-! # The yes-instances of the output -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- An element of the output with a given tag and coordinates. -/
noncomputable def mkEl (t : OutTag) (w : Fin 5 → A) (hw : (domCond t).eval w) : Out A :=
  ⟨(t, w), (dom_iff _ _).mpr hw⟩

@[simp] theorem tg_mkEl (t : OutTag) (w : Fin 5 → A) (hw) : tg (mkEl t w hw) = t := rfl
@[simp] theorem co_mkEl (t : OutTag) (w : Fin 5 → A) (hw) : co (mkEl t w hw) = w := rfl

theorem vec5_eta (w : Fin 5 → A) : w = ![w 0, w 1, w 2, w 3, w 4] := by
  funext i; fin_cases i <;> rfl

theorem vec3_eta (w : Fin 3 → A) : w = ![w 0, w 1, w 2] := by
  funext i; fin_cases i <;> rfl

theorem ownerC_congr (o : OTag) {w w' : Fin 5 → A} (h : w 0 = w' 0) :
    (ownerC o).eval w ↔ (ownerC o).eval w' := by
  rw [ownerC_eval, ownerC_eval, h]

theorem autNFA_accepts {a : Out A} {o : OTag} (h : tg a = .aut o) :
    (Spec.autNFA 8 a).accepts = (semNFA o (co a 0)).accepts := by
  have hown : ∀ w : Fin 5 → A, w 0 = co a 0 → (ownerC o).eval w := fun w hw =>
    (ownerC_congr o (hw.trans rfl)).mpr (coords_aut h).1
  refine accepts_eq_of_rename _ _ code code_injective ?_ ?_ ?_
  · intro p c q
    simp only [Spec.autNFA, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, htr, hp, hc, hq⟩
      obtain ⟨o', σ, c', σ', ht, ha, h0⟩ := (trans_iff t a).mp htr
      rw [h] at ha
      cases ha
      rw [num_lbit ht] at hc
      have hc' : c' = c := Fin.ext hc
      subst hc'
      refine ⟨(σ, co t 1, co t 2), (σ', co t 3, co t 4), ?_, ?_, ?_⟩
      · rw [← hp, num_src (Or.inl ⟨o, c', σ', ht⟩)]; rfl
      · rw [← hq, num_tgt ht]; rfl
      · have hd := dom t
        rw [ht] at hd
        show (stepCond o σ c' σ').eval ![co a 0, co t 1, co t 2, co t 3, co t 4]
        rw [← h0, ← vec5_eta]
        exact hd.2
    · rintro ⟨⟨σ, s1, s2⟩, ⟨σ', t1, t2⟩, rfl, rfl, hst⟩
      let t := mkEl (.tr o σ c σ') ![co a 0, s1, s2, t1, t2] ⟨hown _ rfl, hst⟩
      refine ⟨t, (trans_iff t a).mpr ⟨o, σ, c, σ', rfl, h, rfl⟩, ?_, ?_, ?_⟩
      · rw [num_src (Or.inl ⟨o, c, σ', rfl⟩)]; rfl
      · rw [num_lbit (rfl : tg t = _)]
      · rw [num_tgt (rfl : tg t = _)]; rfl
  · intro q
    simp only [Spec.autNFA, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, hin, rfl⟩
      obtain ⟨o', σ, he, ha, h0⟩ := (init_iff e a).mp hin
      rw [h] at ha
      cases ha
      refine ⟨(σ, co e 1, co e 2), ?_, ?_⟩
      · have hd := dom e
        rw [he] at hd
        have := hd.2.1
        rw [Cond.eval_map] at this
        show (initCond o σ).eval ![co a 0, co e 1, co e 2]
        rw [← h0]
        convert this using 1
        funext i; fin_cases i <;> rfl
      · rw [num_src (Or.inr (Or.inl ⟨o, he⟩))]; rfl
    · rintro ⟨⟨σ, s1, s2⟩, hs, rfl⟩
      let e := mkEl (.ini o σ) ![co a 0, s1, s2, m0 A, m0 A]
        ⟨hown _ rfl, by
          rw [Cond.eval_map]
          have : (![co a 0, s1, s2, m0 A, m0 A] ∘ emb3) = ![co a 0, s1, s2] := by
            funext i; fin_cases i <;> rfl
          rw [this]; exact hs,
          by simp [amin_iff], by simp [amin_iff]⟩
      exact ⟨e, (init_iff e a).mpr ⟨o, σ, rfl, h, rfl⟩, by
        rw [num_src (Or.inr (Or.inl ⟨o, rfl⟩))]; rfl⟩
  · intro q
    simp only [Spec.autNFA, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, hin, rfl⟩
      obtain ⟨o', σ, he, ha, h0⟩ := (final_iff e a).mp hin
      rw [h] at ha
      cases ha
      refine ⟨(σ, co e 1, co e 2), ?_, ?_⟩
      · have hd := dom e
        rw [he] at hd
        have := hd.2.1
        rw [Cond.eval_map] at this
        show (finalCond o σ).eval ![co a 0, co e 1, co e 2]
        rw [← h0]
        convert this using 1
        funext i; fin_cases i <;> rfl
      · rw [num_src (Or.inr (Or.inr ⟨o, he⟩))]; rfl
    · rintro ⟨⟨σ, s1, s2⟩, hs, rfl⟩
      let e := mkEl (.fin o σ) ![co a 0, s1, s2, m0 A, m0 A]
        ⟨hown _ rfl, by
          rw [Cond.eval_map]
          have : (![co a 0, s1, s2, m0 A, m0 A] ∘ emb3) = ![co a 0, s1, s2] := by
            funext i; fin_cases i <;> rfl
          rw [this]; exact hs,
          by simp [amin_iff], by simp [amin_iff]⟩
      exact ⟨e, (final_iff e a).mpr ⟨o, σ, rfl, h, rfl⟩, by
        rw [num_src (Or.inr (Or.inr ⟨o, rfl⟩))]; rfl⟩

theorem rank_pos_lt_top (σ : StTag) (u1 u2 : A) :
    rank (mkPos σ u1 u2 : Out A) < rank (mkTop : Out A) := by
  have := stIdx_lt σ
  refine rank_lt (by simp [IsPosTag]) (by simp [IsPosTag]) ?_ (fun h => by
    have := congrArg (tg (A := A)) h; simp at this)
  rw [keyLe_iff]
  left
  simp [key, mkTop, tg, mkPos]
  omega

theorem autWF_out {a : Out A} {o : OTag} (h : tg a = .aut o) : Spec.AutWF 8 a := by
  have hsrc : ∀ (x : Out A) σ, SrcTag x σ → Spec.num Spec.CCBit x < Spec.num Spec.CCBit a := by
    intro x σ hx
    rw [num_src hx, num_aut h]
    exact Nat.pow_lt_pow_right (by norm_num) (rank_pos_lt_top _ _ _)
  refine ⟨fun t ht => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨o', σ, c, σ', htg, -, -⟩ := (trans_iff t a).mp ht
    refine ⟨hsrc t σ (Or.inl ⟨o', c, σ', htg⟩), ?_, ?_⟩
    · rw [num_lbit htg]; exact c.isLt
    · rw [num_tgt htg, num_aut h]
      exact Nat.pow_lt_pow_right (by norm_num) (rank_pos_lt_top _ _ _)
  · obtain ⟨o', σ, htg, -, -⟩ := (init_iff e a).mp he
    exact hsrc e σ (Or.inr (Or.inl ⟨o', htg⟩))
  · obtain ⟨o', σ, htg, -, -⟩ := (final_iff e a).mp he
    exact hsrc e σ (Or.inr (Or.inr ⟨o', htg⟩))

/-- The right-hand languages, indexed by `L₀` (`none`) and the `L_y` (`some y`). -/
noncomputable def rhsLang (A : Type) [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A] :
    Option A → _root_.Language (Fin 8)
  | none => (semNFA .L0 (m0 A)).accepts
  | some y => (semNFA .Ly y).accepts

/-- **The yes-instances of the output.** -/
theorem holds_out : Spec.Holds (Out A) 8 ↔
    Spec.SemYes 8 True (semNFA .K (m0 A)).accepts (fun _ : Option A => True) (rhsLang A) := by
  rw [Spec.holds_iff 8 autK ((aut_iff _).mpr ⟨_, rfl⟩) ((isK_iff _).mpr rfl) (fun a ha hk =>
    aut_ext ((isK_iff a).mp hk) rfl (by
      have := (coords_aut ((isK_iff a).mp hk)).1
      simp only [ownerC, Cond.eval_amin, amin_iff] at this
      exact this))]
  rw [propext (iff_true_intro (autWF_out (rfl : tg (autK : Out A) = _))),
    autNFA_accepts (rfl : tg (autK : Out A) = _)]
  have hco : co (autK : Out A) 0 = m0 A := rfl
  rw [hco]
  refine Spec.semYes_congr 8 _ _ _ _ _ _
    (fun a j => (j = none ∧ tg a.1 = .aut .L0) ∨ (j = some (co a.1 0) ∧ tg a.1 = .aut .Ly))
    (fun a => ?_) (fun j => ?_) (fun a j hR => ?_) (fun a j _ => ?_)
  · obtain ⟨o, ho⟩ := (aut_iff _).mp a.2.1
    have hk : ¬ tg a.1 = .aut .K := fun h => a.2.2 ((isK_iff _).mpr h)
    cases o with
    | K => exact absurd ho hk
    | L0 => exact ⟨none, Or.inl ⟨rfl, ho⟩⟩
    | Ly => exact ⟨some (co a.1 0), Or.inr ⟨rfl, ho⟩⟩
  · cases j with
    | none =>
      refine ⟨⟨mkAut .L0 (m0 A) (by simp [ownerC, amin_iff]), (aut_iff _).mpr ⟨_, rfl⟩,
        fun h => by have := (isK_iff _).mp h; simp [mkAut, tg] at this⟩, Or.inl ⟨rfl, rfl⟩⟩
    | some y =>
      refine ⟨⟨mkAut .Ly y (by simp [ownerC]), (aut_iff _).mpr ⟨_, rfl⟩,
        fun h => by have := (isK_iff _).mp h; simp [mkAut, tg] at this⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rcases hR with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
    · rw [autNFA_accepts ho]
      have := (coords_aut ho).1
      simp only [ownerC, Cond.eval_amin, amin_iff] at this
      rw [this]; rfl
    · rw [autNFA_accepts ho]; rfl
  · obtain ⟨o, ho⟩ := (aut_iff _).mp a.2.1
    exact iff_of_true (autWF_out ho) trivial

end Proof
