import Proof.InterpWF

/-! # Numbers in the output, and the automata it encodes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

instance : Finite (Out A) := RelFOInterpretation.mapRel_finite _ _

@[simp] theorem tg_mkLb (i : Fin 3) : tg (mkLb i : Out A) = .lb i := rfl
@[simp] theorem tg_mkTop : tg (mkTop : Out A) = .top := rfl
@[simp] theorem tg_mkPos (σ : StTag) (u1 u2 : A) : tg (mkPos σ u1 u2) = .pos σ := rfl
@[simp] theorem co_mkPos0 (σ : StTag) (u1 u2 : A) : co (mkPos σ u1 u2) 0 = u1 := rfl
@[simp] theorem co_mkPos1 (σ : StTag) (u1 u2 : A) : co (mkPos σ u1 u2) 1 = u2 := rfl

theorem cle_iff (x y : Out A) : Spec.CCLe x y ↔
    IsPosTag (tg x) ∧ IsPosTag (tg y) ∧ KeyLe (key x) (key y) := le_iff x y

theorem cpos_iff (x : Out A) : Spec.CCPos x ↔ IsPosTag (tg x) := pos_iff x

/-- The rank of a position. -/
noncomputable def rank (p : Out A) : ℕ := bitRank Spec.CCLe Spec.CCPos p

theorem rank_lt {p q : Out A} (hp : IsPosTag (tg p)) (hq : IsPosTag (tg q))
    (h : KeyLe (key p) (key q)) (hne : p ≠ q) : rank p < rank q := by
  unfold rank bitRank
  refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset ?_).mpr ⟨p, ?_, ?_⟩) (Set.toFinite _)
  · intro r ⟨hr, hle, hne'⟩
    refine ⟨hr, ?_, ?_⟩
    · rw [cle_iff] at hle ⊢
      exact ⟨hle.1, hq, keyLe_trans hle.2.2 h⟩
    · rintro rfl
      rw [cle_iff] at hle
      exact hne' (key_inj hle.1 hp (keyLe_antisymm hle.2.2 h))
  · exact ⟨(cpos_iff p).mpr hp, (cle_iff p q).mpr ⟨hp, hq, h⟩, hne⟩
  · rintro ⟨-, -, h'⟩
    exact h' rfl

theorem rank_inj {p q : Out A} (hp : IsPosTag (tg p)) (hq : IsPosTag (tg q))
    (h : rank p = rank q) : p = q := by
  by_contra hne
  rcases keyLe_total (key p) (key q) with h' | h'
  · exact absurd h (rank_lt hp hq h' hne).ne
  · exact absurd h.symm (rank_lt hq hp h' (Ne.symm hne)).ne

theorem key_mkLb (i : Fin 3) : key (mkLb i : Out A) = (i.val, m0 A, m0 A) := rfl

theorem rank_mkLb (i : Fin 3) : rank (mkLb i : Out A) = i.val := by
  unfold rank bitRank
  have : {q : Out A | Spec.CCPos q ∧ Spec.CCLe q (mkLb i) ∧ q ≠ mkLb i} =
      (fun j => mkLb j) '' {j : Fin 3 | j < i} := by
    ext q
    constructor
    · rintro ⟨hq, hle, hne⟩
      rw [cpos_iff] at hq
      rw [cle_iff, key_mkLb, keyLe_iff] at hle
      obtain ⟨-, -, hle⟩ := hle
      rcases hqt : tg q with o | σ | j | _ | ⟨o, σ, c, σ'⟩ | ⟨o, σ⟩ | ⟨o, σ⟩ <;>
        rw [hqt] at hq <;> simp [IsPosTag] at hq
      · have := i.isLt
        simp [key, hqt] at hle
        omega
      · refine ⟨j, ?_, ?_⟩
        · simp only [key, hqt] at hle
          rcases hle with hle | ⟨hle, -⟩
          · exact hle
          · exact absurd (key_inj (by rw [hqt]; trivial) (by simp [IsPosTag])
              (by simp [key, hqt, hle])) hne
        · exact key_inj (by simp [IsPosTag]) (by rw [hqt]; trivial) (by simp [key, hqt])
      · have := i.isLt
        simp [key, hqt] at hle
        omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(cpos_iff _).mpr (by simp [IsPosTag]),
        (cle_iff _ _).mpr ⟨by simp [IsPosTag], by simp [IsPosTag], ?_⟩, fun h => ?_⟩
      · rw [key_mkLb, key_mkLb, keyLe_iff]; exact Or.inl hj
      have := congrArg tg h
      simp only [tg_mkLb, OutTag.lb.injEq] at this
      exact absurd this (ne_of_lt hj)
  rw [this, Set.ncard_image_of_injective _ (fun a b h => by
    simpa using congrArg tg h)]
  rw [show {j : Fin 3 | j < i} = ((Finset.univ.filter fun j : Fin 3 => j < i : Finset (Fin 3)) :
    Set (Fin 3)) by ext; simp]
  rw [Set.ncard_coe_finset]
  fin_cases i <;> decide

theorem binNum_single (b : Out A → Prop) (p0 : Out A)
    (h : ∀ p, Spec.CCPos p ∧ b p ↔ p = p0) :
    binNum Spec.CCLe Spec.CCPos b = 2 ^ rank p0 := by
  unfold binNum
  rw [show {p | Spec.CCPos p ∧ b p} = {p0} by ext p; exact h p, finsum_mem_singleton]
  rfl

theorem mkTop_eq {p : Out A} (h : tg p = .top) : p = mkTop :=
  out_ext h fun j => coords_top h j

theorem mkPos_eq {p : Out A} {σ : StTag} (h : tg p = .pos σ) : p = mkPos σ (co p 0) (co p 1) := by
  obtain ⟨h2, h3, h4⟩ := coords_pos h
  refine out_ext h fun j => ?_
  fin_cases j <;> simp_all [mkPos, co]

theorem num_aut {a : Out A} {o : OTag} (h : tg a = .aut o) :
    Spec.num Spec.CCBit a = 2 ^ rank (mkTop : Out A) := by
  unfold Spec.num
  apply binNum_single
  intro p
  rw [cpos_iff, Spec.CCBit, bit_iff]
  constructor
  · rintro ⟨-, ⟨-, ht⟩ | ⟨σ, -, -, -, -, hx⟩⟩
    · exact mkTop_eq ht
    · rcases hx with ⟨o', c, σ', hx⟩ | ⟨o', hx⟩ | ⟨o', hx⟩ <;> rw [h] at hx <;> cases hx
  · rintro rfl
    exact ⟨trivial, Or.inl ⟨⟨o, h⟩, rfl⟩⟩

/-- The source state tag of an entry. -/
def SrcTag (x : Out A) (σ : StTag) : Prop :=
  (∃ o c σ', tg x = .tr o σ c σ') ∨ (∃ o, tg x = .ini o σ) ∨ (∃ o, tg x = .fin o σ)

theorem num_src {t : Out A} {σ : StTag} (h : SrcTag t σ) :
    Spec.num Spec.CCBit t = 2 ^ rank (mkPos σ (co t 1) (co t 2)) := by
  unfold Spec.num
  apply binNum_single
  intro p
  rw [cpos_iff, Spec.CCBit, bit_iff]
  constructor
  · rintro ⟨-, ⟨⟨o, ha⟩, -⟩ | ⟨σ₂, -, hp, h0, h1, hx⟩⟩
    · rcases h with ⟨o', c, σ', hx⟩ | ⟨o', hx⟩ | ⟨o', hx⟩ <;> rw [ha] at hx <;> cases hx
    · have : σ₂ = σ := by
        rcases h with ⟨o', c, σ', h⟩ | ⟨o', h⟩ | ⟨o', h⟩ <;>
          rcases hx with ⟨o₃, c', σ₃, hx⟩ | ⟨o₃, hx⟩ | ⟨o₃, hx⟩ <;> rw [h] at hx <;>
          cases hx <;> rfl
      subst this
      rw [mkPos_eq hp, h0, h1]
  · rintro rfl
    exact ⟨trivial, Or.inr ⟨σ, trivial, rfl, rfl, rfl, h⟩⟩

theorem num_tgt {t : Out A} {o σ c σ'} (h : tg t = .tr o σ c σ') :
    Spec.num Spec.CCTbit t = 2 ^ rank (mkPos σ' (co t 3) (co t 4)) := by
  unfold Spec.num
  apply binNum_single
  intro p
  rw [cpos_iff, Spec.CCTbit, tbit_iff]
  constructor
  · rintro ⟨-, o', σ₁, c₁, σ₂, hx, hp, h0, h1⟩
    rw [h] at hx
    cases hx
    rw [mkPos_eq hp, h0, h1]
  · rintro rfl
    exact ⟨trivial, o, σ, c, σ', h, rfl, rfl, rfl⟩

theorem sum_testBit (c : Fin 8) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => c.val.testBit i.val), 2 ^ i.val) = c.val := by
  revert c
  decide

theorem num_lbit {t : Out A} {o σ c σ'} (h : tg t = .tr o σ c σ') :
    Spec.num Spec.CCLbit t = c.val := by
  classical
  unfold Spec.num binNum
  have hset : {p : Out A | Spec.CCPos p ∧ Spec.CCLbit t p} =
      ((Finset.univ.filter (fun i : Fin 3 => c.val.testBit i.val)).image
        (fun i => (mkLb i : Out A)) : Set (Out A)) := by
    ext p
    simp only [Set.mem_ofPred_eq, cpos_iff, Spec.CCLbit, lbit_iff, Finset.coe_image,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨-, o', σ₁, c₁, σ₂, i, hx, hp, hb⟩
      rw [h] at hx
      cases hx
      exact ⟨i, hb, (out_ext hp fun j => coords_lb hp j).symm⟩
    · rintro ⟨i, hb, rfl⟩
      exact ⟨trivial, o, σ, c, σ', i, h, rfl, hb⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_image (fun a _ b _ hab => by
    simpa using congrArg tg hab)]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (sum_testBit c)
  rw [← rank, rank_mkLb]

/-- The number of a state. -/
noncomputable def code (s : StTag × A × A) : ℕ := 2 ^ rank (mkPos s.1 s.2.1 s.2.2 : Out A)

theorem code_injective : Function.Injective (code (A := A)) := by
  intro s s' h
  have h1 := Nat.pow_right_injective (le_refl 2) h
  have h2 := rank_inj (by simp [IsPosTag]) (by simp [IsPosTag]) h1
  have ht := congrArg tg h2
  have h0 := congrArg (fun x => co x 0) h2
  have h1' := congrArg (fun x => co x 1) h2
  simp only [tg_mkPos, OutTag.pos.injEq, co_mkPos0, co_mkPos1] at ht h0 h1'
  exact Prod.ext ht (Prod.ext h0 h1')

/-- Renaming the states of an automaton injectively does not change its language. -/
theorem accepts_eq_of_rename {α S : Type} (M : NFA α S) (N : NFA α ℕ) (f : S → ℕ)
    (hf : Function.Injective f)
    (hstep : ∀ p c q, q ∈ N.step p c ↔ ∃ s s', f s = p ∧ f s' = q ∧ s' ∈ M.step s c)
    (hstart : ∀ q, q ∈ N.start ↔ ∃ s ∈ M.start, f s = q)
    (hacc : ∀ q, q ∈ N.accept ↔ ∃ s ∈ M.accept, f s = q) : N.accepts = M.accepts := by
  have key : ∀ (w : List α) (S0 : Set S), N.evalFrom (f '' S0) w = f '' (M.evalFrom S0 w) := by
    intro w
    induction w with
    | nil => intro S0; simp
    | cons a w ih =>
      intro S0
      rw [NFA.evalFrom_cons, NFA.evalFrom_cons, ← ih]
      congr 1
      ext q
      simp only [NFA.mem_stepSet, Set.mem_image, hstep]
      constructor
      · rintro ⟨p, ⟨s, hs, rfl⟩, s₁, s', h1, h2, hst⟩
        cases hf h1
        exact ⟨s', ⟨s, hs, hst⟩, h2⟩
      · rintro ⟨s', ⟨s, hs, hst⟩, rfl⟩
        exact ⟨f s, ⟨s, hs, rfl⟩, s, s', rfl, rfl, hst⟩
  have hS : N.start = f '' M.start := by
    ext q; rw [hstart]; simp only [Set.mem_image]
  ext w
  simp only [NFA.mem_accepts, hS, key, Set.mem_image, hacc]
  constructor
  · rintro ⟨q, ⟨s, hs, rfl⟩, s', hs', h⟩
    cases hf h
    exact ⟨s, hs, hs'⟩
  · rintro ⟨s, hs, hs'⟩
    exact ⟨f s, ⟨s, hs, rfl⟩, s, hs', rfl⟩

end Proof
