import Proof.FOBasic

/-!
# Simulating a content machine on a word structure in FO(TC)
-/

namespace Proof

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator

variable {α : Type} {S : Type} [Fintype S]

/-- A numeric code of the states. -/
noncomputable def code (s : S) : ℕ := (Fintype.equivFin S s).val

theorem code_injective : Function.Injective (code (S := S)) := by
  intro a b h
  exact (Fintype.equivFin S).injective (Fin.ext h)

theorem code_lt (s : S) : code s < Fintype.card S := (Fintype.equivFin S s).isLt

/-- The word structure `M` presents the word `w` padded by `c ≥ 1` positions, and is large enough
for the states of `S`. -/
structure WordCtx (M : Ordered.Structure wordLang) (w : List Bool) (c : ℕ) (S : Type) [Fintype S] :
    Prop where
  size_eq : w.length + c = M.size
  c_pos : 1 ≤ c
  bits : ∀ x : Fin M.size, (hx : x.val < w.length) → bitB M x = w[x.val]
  card_le : Fintype.card S ≤ M.size

/-- `x` is a position of the word. -/
def fInWord (c : ℕ) (x : α) : Fm α := fEx (fAnd (fIsTop (c - 1) none) (fLt (some x) none))

/-- `x` codes the state `s`. -/
noncomputable def fCode (s : S) (x : α) : Fm α := fIsConst (code s) x

/-- One step of the machine on the bit at `p`, from the state coded by `q` to that coded by `q'`. -/
noncomputable def fTrans (m : CM S) (p q q' : α) : Fm α :=
  fBigOr (Finset.univ : Finset S).toList fun s =>
    fAnd (fCode s q) (fAnd (fImp (fBit p) (fCode (m.step s (some true)).1 q'))
      (fImp (fNot (fBit p)) (fCode (m.step s (some false)).1 q')))

/-- The indices of `Fin (2 * 2)`. -/
def i4 : ℕ → Fin (2 * 2)
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | _ => ⟨3, by decide⟩

/-- The body of the run closure. -/
noncomputable def runBody (m : CM S) (c : ℕ) : Fm (α ⊕ Fin (2 * 2)) :=
  fAnd (fInWord c (.inr (i4 0))) (fAnd (fSucc (.inr (i4 0)) (.inr (i4 2)))
    (fTrans m (.inr (i4 0)) (.inr (i4 1)) (.inr (i4 3))))

/-- The state of the machine at position `x` (after reading the bits before `x`) is coded by
`y`. -/
noncomputable def fRunSt (m : CM S) (c : ℕ) (x y : α) : Fm α :=
  fEx (fAnd (fCode m.init none) (TC.tc (k := 2) (runBody m c)
    (TC.pair ![Ordered.zero wordLang, Term.var none] ![Term.var (some x), Term.var (some y)])))

section Semantics

variable {M : Ordered.Structure wordLang} {w : List Bool} {c : ℕ}

theorem rl_inWord (h : WordCtx M w c S) (v : α → Fin M.size) (x : α) :
    Rl M (fInWord c x) v ↔ (v x).val < w.length := by
  have h1 := h.size_eq; have h2 := h.c_pos
  simp only [fInWord, rl_ex, rl_and, rl_isTop, rl_lt, Option.elim]
  constructor
  · rintro ⟨a, ha, hlt⟩; have := Fin.lt_def.mp hlt; omega
  · intro hx
    exact ⟨⟨w.length, by omega⟩, by simp only; omega, Fin.lt_def.mpr (by simp only; omega)⟩

theorem rl_code (v : α → Fin M.size) (s : S) (x : α) :
    Rl M (fCode s x) v ↔ (v x).val = code s := rl_isConst M (code s) v x

theorem rl_trans (m : CM S) (v : α → Fin M.size) (p q q' : α) :
    Rl M (fTrans m p q q') v ↔
      ∃ s, (v q).val = code s ∧ (v q').val = code (m.step s (some (bitB M (v p)))).1 := by
  simp only [fTrans, rl_bigOr, Finset.mem_toList, Finset.mem_univ, true_and, rl_and, rl_code,
    rl_imp, rl_bit, rl_not]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  by_cases hb : bitOf M (v p)
  · have : bitB M (v p) = true := by simp [bitB, hb]
    simp [hb, this]
  · have : bitB M (v p) = false := by simp [bitB, hb]
    simp [hb, this]

theorem rl_tc {k : ℕ} (body : Fm (α ⊕ Fin (2 * k))) (xs ys : Fin k → Lw.Term α)
    (v : α → Fin M.size) :
    Rl M (TC.tc body (TC.pair xs ys)) v ↔
      Relation.ReflTransGen (fun us vs => Rl M body (Sum.elim v (TC.pair us vs)))
        (fun i => (xs i).realize v) (fun i => (ys i).realize v) :=
  TC.realize_tc_pair _ _ _ _ _

/-- The step relation of the run closure, on pairs (position, state code). -/
def RunRel (m : CM S) (M : Ordered.Structure wordLang) (w : List Bool)
    (us vs : Fin 2 → Fin M.size) : Prop :=
  (us 0).val < w.length ∧ (vs 0).val = (us 0).val + 1 ∧
    ∃ s, (us 1).val = code s ∧ (vs 1).val = code (m.step s (some (bitB M (us 0)))).1

theorem rl_runBody (h : WordCtx M w c S) (m : CM S) (v : α → Fin M.size)
    (us vs : Fin 2 → Fin M.size) :
    Rl M (runBody m c) (Sum.elim v (TC.pair us vs)) ↔ RunRel m M w us vs := by
  simp only [runBody, rl_and, rl_inWord h, rl_succ, rl_trans, Sum.elim_inr, RunRel]
  rfl

theorem fin2_ext {A : Type} {a b : Fin 2 → A} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext i; fin_cases i <;> assumption

/-- The state after the first `n` bits. -/
def stAt (m : CM S) (w : List Bool) (n : ℕ) : S := m.runS m.init ((w.map some).take n)

theorem rtg_run_iff (h : WordCtx M w c S) (m : CM S) (a b : Fin 2 → Fin M.size)
    (ha0 : (a 0).val = 0) (ha1 : (a 1).val = code m.init) :
    Relation.ReflTransGen (RunRel m M w) a b ↔
      (b 0).val ≤ w.length ∧ (b 1).val = code (stAt m w (b 0).val) := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨by omega, by rw [ha0, ha1]; rfl⟩
    | tail _ hbc ih =>
      obtain ⟨_, hb1⟩ := ih
      obtain ⟨hlt, h0, s, hs, h1⟩ := hbc
      rw [hb1] at hs
      have := code_injective hs
      subst this
      refine ⟨by omega, ?_⟩
      rw [h1, h0, h.bits _ hlt]
      unfold stAt
      rw [CM.runS_take_succ _ _ _ _ (by simpa using hlt)]
      simp
  · rintro ⟨hle, hb⟩
    have key : ∀ n ≤ w.length, ∀ b : Fin 2 → Fin M.size, (b 0).val = n →
        (b 1).val = code (stAt m w n) → Relation.ReflTransGen (RunRel m M w) a b := by
      intro n
      induction n with
      | zero =>
        intro _ b hb0 hb1
        have : b = a := fin2_ext (Fin.ext (by omega)) (Fin.ext (by rw [hb1, ha1]; rfl))
        rw [this]
      | succ n ih =>
        intro hn b hb0 hb1
        have hc := code_lt (stAt m w n)
        have := h.card_le; have := h.size_eq
        let b' : Fin 2 → Fin M.size := ![⟨n, by omega⟩, ⟨code (stAt m w n), by omega⟩]
        refine (ih (by omega) b' rfl rfl).tail ⟨by simp [b']; omega, by simp [b']; omega,
          stAt m w n, rfl, ?_⟩
        rw [hb1]
        have hb'0 : (b' 0).val = n := rfl
        have hlt : (b' 0).val < w.length := by rw [hb'0]; omega
        rw [h.bits _ hlt]
        unfold stAt
        rw [CM.runS_take_succ _ _ _ _ (by simp; omega)]
        simp [b']
    exact key _ hle b rfl hb

theorem rl_runSt (h : WordCtx M w c S) (m : CM S) (v : α → Fin M.size) (x y : α) :
    Rl M (fRunSt m c x y) v ↔
      (v x).val ≤ w.length ∧ (v y).val = code (stAt m w (v x).val) := by
  simp only [fRunSt, rl_ex, rl_and, rl_code, Option.elim, rl_tc]
  have hc := code_lt m.init
  have := h.card_le
  have heq : ∀ v' : Option α → Fin M.size,
      (fun us vs => Rl M (runBody m c) (Sum.elim v' (TC.pair us vs))) = RunRel m M w :=
    fun v' => funext₂ fun us vs => propext (rl_runBody h m v' us vs)
  constructor
  · rintro ⟨z, hz, hr⟩
    rw [heq] at hr
    have := (rtg_run_iff h m _ _ (by simp [Ordered.realize_zero_val]) (by simpa using hz)).mp hr
    simpa using this
  · rintro ⟨hx, hy⟩
    refine ⟨⟨code m.init, by omega⟩, rfl, ?_⟩
    rw [heq]
    refine (rtg_run_iff h m _ _ (by simp [Ordered.realize_zero_val]) (by simp)).mpr ?_
    simpa using ⟨hx, hy⟩

/-- The output of the machine at position `x` satisfies `P`. -/
noncomputable def fRole (m : CM S) (c : ℕ) (P : Option Ev → Bool) (x : α) : Fm α :=
  fEx (fAnd (fRunSt m c (some x) none) (fAnd (fInWord c (some x))
    (fBigOr (Finset.univ : Finset S).toList fun s =>
      fAnd (fCode s none) (fAnd (fImp (fBit (some x)) (fConst (P (m.step s (some true)).2)))
        (fImp (fNot (fBit (some x))) (fConst (P (m.step s (some false)).2)))))))

/-- The outputs of the machine on the word. -/
def outsW (m : CM S) (w : List Bool) : List (Option Ev) := m.outs m.init (w.map some)

@[simp] theorem length_outsW (m : CM S) (w : List Bool) : (outsW m w).length = w.length := by
  simp [outsW]

theorem outsW_getElem (m : CM S) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (outsW m w)[i]'(by simpa using hi) = (m.step (stAt m w i) (some w[i])).2 := by
  unfold outsW stAt
  rw [CM.outs_getElem]
  simp

theorem rl_role (h : WordCtx M w c S) (m : CM S) (P : Option Ev → Bool) (v : α → Fin M.size)
    (x : α) :
    Rl M (fRole m c P x) v ↔
      ∃ hx : (v x).val < w.length, P ((outsW m w)[(v x).val]'(by simpa using hx)) = true := by
  simp only [fRole, rl_ex, rl_and, rl_runSt h, rl_inWord h, Option.elim, rl_bigOr,
    Finset.mem_toList, Finset.mem_univ, true_and, rl_code, rl_imp, rl_bit, rl_not, rl_const]
  constructor
  · rintro ⟨a, ⟨-, ha⟩, hx, s, hs, h1, h2⟩
    rw [ha] at hs
    have := code_injective hs
    subst this
    refine ⟨hx, ?_⟩
    rw [outsW_getElem _ _ _ hx, ← h.bits _ hx]
    by_cases hb : bitOf M (v x)
    · have : bitB M (v x) = true := by simp [bitB, hb]
      rw [this]; exact h1 hb
    · have : bitB M (v x) = false := by simp [bitB, hb]
      rw [this]; exact h2 hb
  · rintro ⟨hx, hP⟩
    have hc := code_lt (stAt m w (v x).val)
    have := h.card_le
    refine ⟨⟨code (stAt m w (v x).val), by omega⟩, ⟨hx.le, rfl⟩, hx, stAt m w (v x).val, rfl,
      fun hb => ?_, fun hb => ?_⟩
    · have : bitB M (v x) = true := by simp [bitB, hb]
      rw [outsW_getElem _ _ _ hx, ← h.bits _ hx, this] at hP; exact hP
    · have : bitB M (v x) = false := by simp [bitB, hb]
      rw [outsW_getElem _ _ _ hx, ← h.bits _ hx, this] at hP; exact hP

end Semantics

end Proof
