import Proof.MSim5

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Inhabited A] {N : ℕ} {e : Fin N → A}

noncomputable def cnt0 (q : Param) (A : Type) [(L q).Structure A] (γ : GFact A) : ℕ :=
  if (sInst q A).inBag γ then (sInst q A).mult γ else 0

theorem bits_val (hW : WF q A) (p : Edb q) (c : Fin (arity q p) → A) :
    binNum (LeRel q) (IsPos q) (fun x => RelMap (rBit p) (Fin.snoc c x)) =
      cnt0 q A ⟨p.1, List.ofFn c⟩ := by
  unfold cnt0
  split_ifs with hb
  · simp only [sInst, dif_pos p.2]
    refine binNum_congr fun x => ?_
    rw [← Spec.ofFn_snoc, Spec.relOn_ofFn]
  · rw [binNum_congr_on (b' := fun _ => False) fun x _ => ⟨fun hx => ?_, False.elim⟩]
    · exact binNum_bot _ _
    · apply hb
      have := (hW.bit_bag p _ hx).1
      simp only [Fin.snoc_castSucc] at this
      exact ⟨p.2, (Spec.relOn_ofFn _ _).mpr this⟩

theorem cnt0_supp (γ : GFact A) (h : cnt0 q A γ ≠ 0) :
    ∃ hp : γ.pred ∈ edbPreds q, γ.args.length = arity q γ.pred := by
  unfold cnt0 at h
  split_ifs at h with hb
  · obtain ⟨hp, hr⟩ := hb
    exact ⟨hp, hr.1⟩
  · exact absurd rfl h

theorem src_enc (hW : WF q A) {ρ : MSt q A} (h : SrcR ρ) :
    ∃ s, Init q (sInst q A) s ∧ Enc ρ s := by
  obtain ⟨σ, y, hpred, hans, hbase, hfr, hanc, hcnt⟩ := h
  let F0 : Frame q A := ⟨σ, y, 0⟩
  have hF0 : F0.fact = ⟨q.answer, (factN σ y).args⟩ := by
    show factN σ y = _
    rw [← hpred]
  refine ⟨([F0], cnt0 q A), ⟨F0, _, rfl, rfl, hans, hF0, hbase, rfl⟩, ⟨?_, by simp, ?_, ?_, ?_,
    ?_, cnt0_supp⟩⟩
  · intro F hF; simp only [List.mem_singleton] at hF; subst hF; simp [F0]
  · intro σ2 j2 z
    rw [hfr]
    simp only [List.mem_singleton, exists_eq_left, F0]
    constructor
    · rintro ⟨rfl, h2, rfl⟩; exact ⟨rfl, h2.symm, rfl⟩
    · rintro ⟨rfl, h2, rfl⟩; exact ⟨rfl, h2.symm, rfl⟩
  · intro σ1 σ2 z1 z2
    simp only [hanc, false_iff]
    rintro ⟨k1, k2, hk1, hk2, hlt, -⟩
    simp at hk1 hk2; omega
  · intro p c x hc
    have := (hW.bit_bag p _ ((hcnt p c x).mp hc)).2
    simpa using this
  · intro p c
    show binNum _ _ (CntR ρ p c) = cnt0 q A ⟨p.1, List.ofFn c⟩
    rw [← bits_val hW p c]
    exact binNum_congr fun x => hcnt p c x

theorem tgt_iff [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) {ρ : MSt q A} {s : State q A}
    (h : Enc ρ s) : TgtR ρ ↔ Accept s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun γ => ?_⟩
    · cases hs : s.1 with
      | nil => rfl
      | cons F rest =>
        exfalso
        exact h1 _ _ _ (fr_of_mem h (by rw [hs]; exact List.mem_cons_self))
    · by_contra hne
      obtain ⟨hp, hl⟩ := h.csupp γ hne
      let c : Fin (arity q γ.pred) → A := fun i => γ.args.get (Fin.cast hl.symm i)
      have hc : List.ofFn c = γ.args :=
        List.ext_getElem (by simp [hl]) (fun n h1 h2 => by simp [c])
      have := h.cval ⟨γ.pred, hp⟩ c
      rw [hc] at this
      have hpos : 0 < binNum (LeRel q) (IsPos q) (CntR ρ ⟨γ.pred, hp⟩ c) := by
        rw [this]; exact Nat.pos_of_ne_zero hne
      obtain ⟨x, -, hx⟩ := exists_bit he hpos
      exact h2 _ _ _ hx
  · rintro ⟨h1, h2⟩
    refine ⟨fun σ j z hz => ?_, fun p c x hc => ?_⟩
    · obtain ⟨F, hF, -⟩ := (h.fr _ _ _).mp hz
      rw [h1] at hF; simp at hF
    · have := binNum_pos he (h.cpos p c x hc) hc
      rw [h.cval, h2] at this
      omega

theorem init_src [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) (hW : WF q A) {s : State q A}
    (h : Init q (sInst q A) s) : SrcR (canon e s) ∧ Enc (canon e s) s := by
  obtain ⟨F, t, h1, hj, hans, hf, hbase, h2⟩ := h
  have hlt : ∀ γ, s.2 γ < 2 ^ N := by
    intro γ
    rw [h2]
    show cnt0 q A γ < 2 ^ N
    by_cases h0 : cnt0 q A γ = 0
    · rw [h0]; positivity
    · obtain ⟨hp, hl⟩ := cnt0_supp γ h0
      let c : Fin (arity q γ.pred) → A := fun i => γ.args.get (Fin.cast hl.symm i)
      have hc : List.ofFn c = γ.args :=
        List.ext_getElem (by simp [hl]) (fun n h1 h2 => by simp [c])
      have := bits_val hW ⟨γ.pred, hp⟩ c
      rw [hc] at this
      rw [← this]
      exact binNum_lt he _
  have henc : Enc (canon e s) s := enc_canon he s
    (fun G hG => by rw [h1] at hG; simp at hG; subst hG; omega)
    (by rw [h1]; exact List.nodup_singleton _)
    (fun γ hγ => cnt0_supp γ (by rw [h2] at hγ; exact hγ)) hlt
  refine ⟨⟨F.σ, F.y, ?_, ?_, ?_, fun σ2 j2 z => ?_, fun σ1 σ2 z1 z2 => ?_, fun p c x => ?_⟩, henc⟩
  · show F.fact.pred = _; rw [hf]
  · show (sInst q A).ans F.fact.args; rw [hf]; exact hans
  · exact hbase
  · rw [canon_fr, h1]
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨h1', h2', h3'⟩; exact ⟨h1'.symm, by omega, h3'.symm⟩
    · rintro ⟨h1', h2', h3'⟩; exact ⟨h1'.symm, by omega, h3'.symm⟩
  · rw [canon_anc, h1]
    rintro ⟨k1, k2, hk1, hk2, hlt', -⟩
    simp at hk1 hk2; omega
  · have hbits := bits_val hW p c
    have hcv := henc.cval p c
    have hs2 : s.2 ⟨p.1, List.ofFn c⟩ = cnt0 q A ⟨p.1, List.ofFn c⟩ := by rw [h2]; rfl
    rw [hs2, ← hbits] at hcv
    by_cases hx : IsPos q x
    · exact bits_eq he hcv x hx
    · constructor
      · intro hc; exact absurd (henc.cpos p c x hc) hx
      · intro hb; exact absurd (by simpa using (hW.bit_bag p _ hb).2) hx

/-- **The walk and the machine have the same accepting runs.** -/
theorem walk_iff [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) (hW : WF q A) :
    (∃ ρ0 ρf : MSt q A, SrcR ρ0 ∧ TgtR ρf ∧ Relation.ReflTransGen RStep ρ0 ρf) ↔
      ∃ s0 sf, Init q (sInst q A) s0 ∧ Accept sf ∧
        Relation.ReflTransGen (AStep q (sInst q A)) s0 sf := by
  constructor
  · rintro ⟨ρ0, ρf, hsrc, htgt, hr⟩
    obtain ⟨s0, hinit, henc⟩ := src_enc hW hsrc
    have key : ∀ ρ, Relation.ReflTransGen RStep ρ ρf → ∀ s, Enc ρ s →
        ∃ sf, Enc ρf sf ∧ Relation.ReflTransGen (AStep q (sInst q A)) s sf := by
      intro ρ hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun s h => ⟨s, h, .refl⟩
      | head hst _ ih =>
        intro s h
        obtain ⟨s', h', hst'⟩ := sim_fwd he h hst
        obtain ⟨sf, hf, hr'⟩ := ih s' h'
        exact ⟨sf, hf, .head hst' hr'⟩
    obtain ⟨sf, hf, hr'⟩ := key ρ0 hr s0 henc
    exact ⟨s0, sf, hinit, (tgt_iff he hf).mp htgt, hr'⟩
  · rintro ⟨s0, sf, hinit, hacc, hr⟩
    obtain ⟨hsrc, henc⟩ := init_src he hW hinit
    have key : ∀ s, Relation.ReflTransGen (AStep q (sInst q A)) s sf → ∀ ρ, Enc ρ s →
        ∃ ρf, Enc ρf sf ∧ Relation.ReflTransGen RStep ρ ρf := by
      intro s hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun ρ h => ⟨ρ, h, .refl⟩
      | head hst _ ih =>
        intro ρ h
        obtain ⟨h', hst'⟩ := sim_bwd he h hst
        obtain ⟨ρf, hf, hr'⟩ := ih _ h'
        exact ⟨ρf, hf, .head hst' hr'⟩
    obtain ⟨ρf, hf, hr'⟩ := key s0 hr _ henc
    exact ⟨_, ρf, hsrc, (tgt_iff he hf).mpr hacc, hr'⟩

end Mem
