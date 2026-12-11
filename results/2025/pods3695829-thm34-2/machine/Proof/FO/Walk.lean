import Proof.FO.DSL
import Proof.FO.Layout

/-!
# Walking along frames in a word structure
-/

namespace WM.FO
open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator
open Turing.MultiTapeTM

/-- The ordered word structure of a word: positions `0, …, |w| - 1`, `Bit(x)` iff `w[x] = 1`. -/
def WS (w : List Bool) (h : 2 ≤ w.length) : Ordered.Structure Lw :=
  Ordered.decoded vw (w.length, [w]) h

variable {w : List Bool} {hw : 2 ≤ w.length}

theorem size_WS : (WS w hw).size = w.length := rfl

theorem B_WS (x : WS w hw) : B (WS w hw) x ↔ w[x.val]? = some true := by
  change ([w].getD (vw.symbol.symm ⟨1, WRel.bit⟩) []).getD (tupleIndex ![x]) false = true ↔ _
  have h0 : vw.symbol.symm ⟨1, WRel.bit⟩ = (0 : Fin 1) :=
    Fin.ext (by have := (vw.symbol.symm ⟨1, WRel.bit⟩).isLt; change _ < 1 at this; simp; omega)
  rw [h0]
  have h1 : tupleIndex ![x] = x.val := by rw [tupleIndex_apply]; simp
  rw [h1]
  simp only [Fin.val_zero, List.getD_cons_zero]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact x.isLt)]
  simp

abbrev M' (w : List Bool) (hw : 2 ≤ w.length) := WS w hw

/-- A position of the word as an element. -/
def pos (w : List Bool) (hw : 2 ≤ w.length) (k : ℕ) (hk : k < w.length) : WS w hw := ⟨k, hk⟩

/-! ### A generic arithmetic walk -/

theorem rtg_arith {n : ℕ} {P : Fin n → Prop} {d : ℕ} (hd : 0 < d) {p L : ℕ}
    (hL : p + d * L < n) (hP : ∀ m < L, ∀ x : Fin n, x.val = p + d * m → P x)
    (hPL : ∀ x : Fin n, x.val = p + d * L → ¬ P x) (a y : Fin n) (ha : a.val = p) :
    Relation.ReflTransGen (fun x z : Fin n => P x ∧ z.val = x.val + d) a y ↔
      ∃ m ≤ L, y.val = p + d * m := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, Nat.zero_le _, by simp [ha]⟩
    | tail _ hyz ih =>
      obtain ⟨m, hm, hy⟩ := ih
      rcases Nat.lt_or_ge m L with hlt | hge
      · exact ⟨m + 1, hlt, by rw [hyz.2, hy]; ring⟩
      · exact absurd hyz.1 (hPL _ (by rw [hy, show m = L by omega]))
  · rintro ⟨m, hm, hy⟩
    induction m generalizing y with
    | zero => have : y = a := Fin.ext (by simp [hy, ha]); rw [this]
    | succ m ih =>
      have hlt : p + d * m < n := by nlinarith
      refine (ih ⟨p + d * m, hlt⟩ (by omega) rfl).tail ⟨hP m (by omega) _ rfl, ?_⟩
      simp only [hy]; ring

/-- Positions reached by a walk whose steps increase the position stay at or above the start. -/
theorem rtg_le {n : ℕ} {R : Fin n → Fin n → Prop} (hR : ∀ x z, R x z → x.val ≤ z.val)
    {a y : Fin n} (h : Relation.ReflTransGen R a y) : a.val ≤ y.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hyz ih => exact ih.trans (hR _ _ hyz)

/-! ### The end of a frame -/

/-- `e` is the end marker of the frame at `p` with stride `s`. -/
def endF (s : ℕ) : F (Fin 2) :=
  andF (tc1 (andF (ap bitA ![Sum.inr 0]) (ap (addA (2 * s)) ![Sum.inr 0, Sum.inr 1])) 0 1)
    (notF (ap bitA ![1]))

theorem sat_endF_iff (s : ℕ) {M : Ordered.Structure Lw} (v : Fin 2 → M) :
    Sat M (endF s) v ↔
      Relation.ReflTransGen (fun x z : M => B M x ∧ z.val = x.val + 2 * s) (v 0) (v 1) ∧
        ¬ B M (v 1) := by
  simp only [endF, sat_andF, sat_tc1, sat_ap, sat_bitA, sat_addA, sat_notF]
  rfl

theorem endF_le {s : ℕ} {M : Ordered.Structure Lw} {v : Fin 2 → M} (h : Sat M (endF s) v) :
    (v 0).val ≤ (v 1).val :=
  rtg_le (fun x z hxz => by omega) ((sat_endF_iff s v).mp h).1

theorem sat_endF {p s : ℕ} {X : List Bool} (hX : FrameAt w p s X) (hs : 0 < s)
    (v : Fin 2 → WS w hw) (hv : (v 0).val = p) :
    Sat (WS w hw) (endF s) v ↔ (v 1).val = p + 2 * s * X.length := by
  rw [sat_endF_iff, rtg_arith (P := B (WS w hw)) (d := 2 * s) (L := X.length) (p := p) (by omega)
    hX.lt_length
    (fun m hm x hx => by rw [B_WS, hx]; exact ((frameAt_iff.mp hX).1 m hm).1)
    (fun x hx => by rw [B_WS, hx, (frameAt_iff.mp hX).2]; simp) _ _ hv]
  constructor
  · rintro ⟨⟨m, hm, hy⟩, hb⟩
    rcases Nat.lt_or_ge m X.length with hlt | hge
    · exact absurd (by rw [B_WS, hy]; exact ((frameAt_iff.mp hX).1 m hlt).1) hb
    · rw [hy, show m = X.length by omega]
  · intro h
    refine ⟨⟨X.length, le_rfl, h⟩, ?_⟩
    rw [B_WS, h, (frameAt_iff.mp hX).2]; simp


/-! ### Equality of two frames -/

section EqF
variable (s s' : ℕ)

abbrev Cq := (Fin 2 ⊕ Fin 2) ⊕ Fin (2 * 2)

def dataEqF : F Cq :=
  exsF 2 (andF (ap (addA s) ![Sum.inl (lft (α := Fin 2 ⊕ Fin 2) (k := 2) 0), Sum.inr 0])
    (andF (ap (addA s') ![Sum.inl (lft (α := Fin 2 ⊕ Fin 2) (k := 2) 1), Sum.inr 1])
      (iffF (ap bitA ![Sum.inr 0]) (ap bitA ![Sum.inr 1]))))

def eqStepF : F Cq :=
  andF (ap bitA ![lft (α := Fin 2 ⊕ Fin 2) (k := 2) 0])
    (andF (ap bitA ![lft (α := Fin 2 ⊕ Fin 2) (k := 2) 1])
      (andF (dataEqF s s')
        (andF (ap (addA (2 * s)) ![lft (k := 2) 0, rgt (k := 2) 0])
          (ap (addA (2 * s')) ![lft (k := 2) 1, rgt (k := 2) 1]))))

/-- The frames at `p` (stride `s`) and `p'` (stride `s'`) are equal. -/
def eqF : F (Fin 2) :=
  exsF 2 (andF (tcK (k := 2) (eqStepF s s') (fun i => Sum.inl i) (fun i => Sum.inr i))
    (andF (notF (ap bitA ![Sum.inr 0])) (notF (ap bitA ![Sum.inr 1]))))

end EqF

theorem sat_eqF_iff (s s' : ℕ) {M : Ordered.Structure Lw} (v : Fin 2 → M) :
    Sat M (eqF s s') v ↔ ∃ es : Fin 2 → M,
      Relation.ReflTransGen (fun as bs : Fin 2 → M => B M (as 0) ∧ B M (as 1) ∧
        (∃ cs : Fin 2 → M, (cs 0).val = (as 0).val + s ∧ (cs 1).val = (as 1).val + s' ∧
          (B M (cs 0) ↔ B M (cs 1))) ∧
        (bs 0).val = (as 0).val + 2 * s ∧ (bs 1).val = (as 1).val + 2 * s') v es ∧
      ¬ B M (es 0) ∧ ¬ B M (es 1) := by
  simp only [eqF, eqStepF, dataEqF, sat_exsF, sat_andF, sat_tcK, sat_ap, sat_bitA, sat_addA,
    sat_notF, sat_iffF, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Sum.elim_inl, Sum.elim_inr, elim_lft, elim_rgt]
  rfl

theorem sat_eqF {p s p' s' : ℕ} {X Y : List Bool} (hX : FrameAt w p s X) (hY : FrameAt w p' s' Y)
    (hs : 0 < s) (hs' : 0 < s') (v : Fin 2 → WS w hw) (hv0 : (v 0).val = p)
    (hv1 : (v 1).val = p') : Sat (WS w hw) (eqF s s') v ↔ X = Y := by
  rw [sat_eqF_iff]
  have hXf := frameAt_iff.mp hX
  have hYf := frameAt_iff.mp hY
  have hXl := hX.lt_length
  have hYl := hY.lt_length
  -- reachable pairs
  have reach : ∀ es : Fin 2 → WS w hw, Relation.ReflTransGen (fun as bs : Fin 2 → WS w hw =>
      B (WS w hw) (as 0) ∧ B (WS w hw) (as 1) ∧
        (∃ cs : Fin 2 → WS w hw, (cs 0).val = (as 0).val + s ∧ (cs 1).val = (as 1).val + s' ∧
          (B (WS w hw) (cs 0) ↔ B (WS w hw) (cs 1))) ∧
        (bs 0).val = (as 0).val + 2 * s ∧ (bs 1).val = (as 1).val + 2 * s') v es →
      ∃ m ≤ X.length, m ≤ Y.length ∧ X.take m = Y.take m ∧ (es 0).val = p + 2 * s * m ∧
        (es 1).val = p' + 2 * s' * m := by
    intro es h
    induction h with
    | refl => exact ⟨0, Nat.zero_le _, Nat.zero_le _, by simp, by simp [hv0], by simp [hv1]⟩
    | tail _ hst ih =>
      obtain ⟨m, hmX, hmY, htake, h0, h1⟩ := ih
      obtain ⟨hb0, hb1, ⟨cs, hc0, hc1, hcc⟩, hn0, hn1⟩ := hst
      have hmX' : m < X.length := by
        by_contra hc
        rw [B_WS, h0, show m = X.length by omega, hXf.2] at hb0; simp at hb0
      have hmY' : m < Y.length := by
        by_contra hc
        rw [B_WS, h1, show m = Y.length by omega, hYf.2] at hb1; simp at hb1
      refine ⟨m + 1, hmX', hmY', ?_, by rw [hn0, h0]; ring, by rw [hn1, h1]; ring⟩
      rw [B_WS, B_WS, hc0, hc1, h0, h1, (hXf.1 m hmX').2, (hYf.1 m hmY').2] at hcc
      rw [List.take_add_one, List.take_add_one, htake, List.getElem?_eq_getElem hmX',
        List.getElem?_eq_getElem hmY']
      simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hmX', List.getElem?_eq_getElem hmY'] at hcc
      simpa using hcc
  constructor
  · rintro ⟨es, hr, hb0, hb1⟩
    obtain ⟨m, hmX, hmY, htake, h0, h1⟩ := reach es hr
    have hmX' : m = X.length := by
      by_contra hc
      exact hb0 (by rw [B_WS, h0]; exact (hXf.1 m (by omega)).1)
    have hmY' : m = Y.length := by
      by_contra hc
      exact hb1 (by rw [B_WS, h1]; exact (hYf.1 m (by omega)).1)
    rw [show List.take m X = X by rw [hmX']; exact List.take_length,
      show List.take m Y = Y by rw [hmY']; exact List.take_length] at htake
    exact htake
  · rintro rfl
    refine ⟨![⟨p + 2 * s * X.length, hXl⟩, ⟨p' + 2 * s' * X.length, hYl⟩], ?_, ?_, ?_⟩
    · have key : ∀ m (hm : m ≤ X.length), Relation.ReflTransGen (fun as bs : Fin 2 → WS w hw =>
          B (WS w hw) (as 0) ∧ B (WS w hw) (as 1) ∧
            (∃ cs : Fin 2 → WS w hw, (cs 0).val = (as 0).val + s ∧ (cs 1).val = (as 1).val + s' ∧
              (B (WS w hw) (cs 0) ↔ B (WS w hw) (cs 1))) ∧
            (bs 0).val = (as 0).val + 2 * s ∧ (bs 1).val = (as 1).val + 2 * s') v
          ![⟨p + 2 * s * m, lt_of_le_of_lt (by have := Nat.mul_le_mul_left (2 * s) hm; omega) hXl⟩,
            ⟨p' + 2 * s' * m, lt_of_le_of_lt (by have := Nat.mul_le_mul_left (2 * s') hm; omega)
              hYl⟩] := by
        intro m hm
        induction m with
        | zero =>
          have : v = ![⟨p + 2 * s * 0, by omega⟩, ⟨p' + 2 * s' * 0, by omega⟩] := by
            funext i; fin_cases i
            · exact Fin.ext (by simp [hv0])
            · exact Fin.ext (by simp [hv1])
          rw [← this]
        | succ m ih =>
          refine (ih (by omega)).tail ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [B_WS]; exact (hXf.1 m (by omega)).1
          · rw [B_WS]; exact (hYf.1 m (by omega)).1
          · refine ⟨![⟨p + 2 * s * m + s, ?_⟩, ⟨p' + 2 * s' * m + s', ?_⟩], rfl, rfl, ?_⟩
            · have := (List.getElem?_eq_some_iff.mp (hXf.1 m (by omega)).2).1; exact this
            · have := (List.getElem?_eq_some_iff.mp (hYf.1 m (by omega)).2).1; exact this
            · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, B_WS]
              rw [(hXf.1 m (by omega)).2, (hYf.1 m (by omega)).2]
          · simp; ring
          · simp; ring
      exact key _ le_rfl
    · simp only [Matrix.cons_val_zero, B_WS, hXf.2]; simp
    · rw [B_WS]; show ¬ w[p' + 2 * s' * X.length]? = some true
      rw [hYf.2]; simp


/-! ### A frame with fixed content -/

/-- The literal `Bit(x)` or `¬Bit(x)`. -/
def litF {α : Type} (b : Bool) (x : α) : F α := if b then ap bitA ![x] else notF (ap bitA ![x])

@[simp] theorem sat_litF {α : Type} {M : Ordered.Structure Lw} (b : Bool) (x : α) (v : α → M) :
    Sat M (litF b x) v ↔ (B M (v x) ↔ b = true) := by
  cases b <;> simp [litF]

/-- The frame at `p` with stride `s` has content `bs`. -/
def eqBitsF (s : ℕ) (bs : List Bool) : F (Fin 1) :=
  andF (conjL (List.range bs.length) fun m =>
      exsF 2 (andF (ap (addA (2 * s * m)) ![Sum.inl 0, Sum.inr 0])
        (andF (ap bitA ![Sum.inr 0]) (andF (ap (addA s) ![Sum.inr 0, Sum.inr 1])
          (litF bs[m]! (Sum.inr 1))))))
    (exsF 1 (andF (ap (addA (2 * s * bs.length)) ![Sum.inl 0, Sum.inr 0])
      (notF (ap bitA ![Sum.inr 0]))))

theorem sat_eqBitsF {p s : ℕ} {X : List Bool} (hX : FrameAt w p s X) (bs : List Bool)
    (v : Fin 1 → WS w hw) (hv : (v 0).val = p) :
    Sat (WS w hw) (eqBitsF s bs) v ↔ X = bs := by
  have hXf := frameAt_iff.mp hX
  have hXl := hX.lt_length
  simp only [eqBitsF, sat_andF, sat_conjL, List.mem_range, sat_exsF, sat_ap, sat_addA, sat_bitA,
    sat_litF, sat_notF, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Sum.elim_inl, Sum.elim_inr, hv, B_WS]
  constructor
  · rintro ⟨h1, ⟨q, hq, hqb⟩⟩
    have hlen : X.length = bs.length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · obtain ⟨cs, hc0, hcb, -⟩ := h1 X.length h
        rw [hc0, hXf.2] at hcb; simp at hcb
      · exact hqb (by rw [hq]; exact (hXf.1 _ h).1)
    · apply List.ext_getElem hlen
      intro m hm1 hm2
      obtain ⟨cs, hc0, -, hc1, hcb⟩ := h1 m hm2
      rw [hc1, hc0, (hXf.1 m hm1).2] at hcb
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hm1] at hcb
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hm2] at hcb
      simp at hcb
      cases h1' : X[m] <;> cases h2' : bs[m] <;> simp_all
  · rintro rfl
    refine ⟨fun m hm => ?_, ⟨![⟨p + 2 * s * X.length, hXl⟩], rfl, by
      show ¬ w[p + 2 * s * X.length]? = some true; rw [hXf.2]; simp⟩⟩
    have h2 := (hXf.1 m hm)
    have hlt1 : p + 2 * s * m + s < w.length := (List.getElem?_eq_some_iff.mp h2.2).1
    have hlt0 : p + 2 * s * m < (WS w hw).size := by rw [size_WS]; omega
    refine ⟨![⟨p + 2 * s * m, hlt0⟩, ⟨p + 2 * s * m + s, hlt1⟩], rfl, h2.1, rfl, ?_⟩
    show w[p + 2 * s * m + s]? = some true ↔ _
    rw [h2.2]; simp


/-! ### Exactly `k` inner frames -/

/-- The frame at `p` (stride `s`, variable `inl 0`) is the concatenation of exactly `k` frames
starting at the variables `inr j`. -/
def seqIn (s : ℕ) : (k : ℕ) → F (Fin 1 ⊕ Fin k)
  | 0 => notF (ap bitA ![Sum.inl 0])
  | k + 1 => andF (ap (addA s) ![Sum.inl 0, Sum.inr 0])
    (andF (conjL (List.finRange k) fun j =>
        exsF 1 (andF (ap (endF (2 * s)) ![Sum.inl (Sum.inr j.castSucc), Sum.inr 0])
          (ap (addA (2 * s)) ![Sum.inr 0, Sum.inl (Sum.inr j.succ)])))
      (exsF 2 (andF (ap (endF (2 * s)) ![Sum.inl (Sum.inr (Fin.last k)), Sum.inr 0])
        (andF (ap (endF s) ![Sum.inl (Sum.inl 0), Sum.inr 1])
          (ap (addA s) ![Sum.inr 0, Sum.inr 1])))))

theorem sat_seqIn {p s : ℕ} {Xs : List (List Bool)} (hX : FrameAt w p s (Xs.flatMap frame))
    (hs : 0 < s) (k : ℕ) (v : Fin 1 ⊕ Fin k → WS w hw) (hv : (v (Sum.inl 0)).val = p) :
    Sat (WS w hw) (seqIn s k) v ↔
      Xs.length = k ∧ ∀ j : Fin k, (v (Sum.inr j)).val = off (p + s) (2 * s) Xs j := by
  have hFr : FramesAt w (p + s) (2 * s) Xs := hX.inner
  have hXl := hX.lt_length
  have hXf := frameAt_iff.mp hX
  have hoL : off (p + s) (2 * s) Xs Xs.length = p + 2 * s * (Xs.flatMap frame).length + s := by
    rw [off_length]; ring
  have h2s : 0 < 2 * s := by omega
  cases k with
  | zero =>
    simp only [seqIn, sat_notF, sat_ap, sat_bitA, Function.comp_apply, Matrix.cons_val_zero,
      B_WS, hv, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      rcases Xs with _ | ⟨X, Xs'⟩
      · rfl
      · exfalso
        have := (hXf.1 0 (by simp [frame])).1
        simp at this; exact h this
    · intro h
      rw [List.length_eq_zero_iff.mp h] at hXf
      simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.add_zero] at hXf
      rw [hXf.2]; simp
  | succ k =>
    simp only [seqIn, sat_andF, sat_ap, sat_addA, sat_conjL, List.mem_finRange, true_implies,
      sat_exsF, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl,
      Sum.elim_inr, hv]
    have endF_at : ∀ j (hj : j < Xs.length), ∀ a e : WS w hw, a.val = off (p + s) (2 * s) Xs j →
        (Sat (WS w hw) (endF (2 * s)) ![a, e] ↔
          e.val = off (p + s) (2 * s) Xs j + 2 * (2 * s) * Xs[j].length) := by
      intro j hj a e ha
      have := sat_endF (hw := hw) (hFr.get hj) h2s ![a, e] ha
      simpa using this
    have endOuter : ∀ e : WS w hw, Sat (WS w hw) (endF s) ![v (Sum.inl 0), e] ↔
        e.val = p + 2 * s * (Xs.flatMap frame).length := by
      intro e
      have := sat_endF (hw := hw) hX hs ![v (Sum.inl 0), e] hv
      simpa using this
    constructor
    · rintro ⟨h0, hstep, ⟨es, hek, he', hadd⟩⟩
      simp only [comp_vec2, Sum.elim_inl, Sum.elim_inr] at hek he' hadd
      rw [endOuter] at he'
      -- Claim A
      have hA : ∀ j : ℕ, (hj : j < k + 1) → j ≤ Xs.length →
          (v (Sum.inr ⟨j, hj⟩)).val = off (p + s) (2 * s) Xs j := by
        intro j
        induction j with
        | zero => intro _ _; rw [off_zero]; exact h0
        | succ j ih =>
          intro hj hjL
          obtain ⟨es', h1, h2⟩ := hstep ⟨j, by omega⟩
          simp only [comp_vec2, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one] at h1 h2
          have hyj := ih (by omega) (by omega)
          replace h1 := (endF_at j (by omega) _ _ hyj).mp h1
          have h2' : (v (Sum.inr ⟨j + 1, hj⟩)).val = (es' 0).val + 2 * s := h2
          rw [h2', h1, off_succ _ _ _ (by omega)]
          ring
      -- Claim B
      have hB : ∀ j : ℕ, (hj : j < k + 1) → Xs.length ≤ j →
          off (p + s) (2 * s) Xs Xs.length ≤ (v (Sum.inr ⟨j, hj⟩)).val := by
        intro j
        induction j with
        | zero => intro _ hL; rw [hA 0 (by omega) (Nat.zero_le _), show Xs.length = 0 by omega]
        | succ j ih =>
          intro hj hL
          rcases Nat.eq_or_lt_of_le hL with heq | hlt
          · rw [hA (j + 1) hj (by omega), heq]
          · obtain ⟨es', h1, h2⟩ := hstep ⟨j, by omega⟩
            simp only [comp_vec2, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
              Matrix.cons_val_one] at h1 h2
            have hle := endF_le h1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
            have hih := ih (by omega) (by omega)
            have h2' : (v (Sum.inr ⟨j + 1, hj⟩)).val = (es' 0).val + 2 * s := h2
            have hc : (v (Sum.inr (Fin.castSucc ⟨j, by omega⟩))).val =
                (v (Sum.inr ⟨j, by omega⟩)).val := rfl
            rw [h2']
            omega
      have hkL : k < Xs.length := by
        by_contra hc
        have h1 := hB k (by omega) (by omega)
        have h2 := endF_le hek
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
        have h3 : (v (Sum.inr (Fin.last k))).val = (v (Sum.inr ⟨k, by omega⟩)).val := rfl
        omega
      have hyk := hA k (by omega) hkL.le
      replace hek := (endF_at k hkL _ _ hyk).mp hek
      have hsucc := off_succ (p + s) (2 * s) Xs hkL
      have hkk : k + 1 = Xs.length := by
        apply off_injective (b := p + s) h2s Xs (by omega) le_rfl
        rw [hsucc, hoL]
        have : (es 1).val = (es 0).val + s := hadd
        rw [he'] at this
        rw [hek] at this
        have e2 : 2 * s * (2 * Xs[k].length + 1) = 2 * (2 * s) * Xs[k].length + 2 * s := by ring
        omega
      exact ⟨hkk.symm, fun j => hA j.val j.isLt (by omega)⟩
    · rintro ⟨hL, hys⟩
      have hyv : ∀ j : Fin (k + 1), (v (Sum.inr j)).val = off (p + s) (2 * s) Xs j := hys
      have hlt : ∀ j (hj : j < Xs.length),
          off (p + s) (2 * s) Xs j + 2 * (2 * s) * Xs[j].length < w.length := fun j hj =>
        (hFr.get hj).lt_length
      refine ⟨by rw [hyv 0]; simp [off_zero], fun j => ?_, ?_⟩
      · refine ⟨![⟨_, hlt j (by omega)⟩], ?_, ?_⟩
        · simp only [comp_vec2, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
          rw [endF_at j (by omega) _ _ (by rw [hyv]; rfl)]
        · simp only [comp_vec2, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [hyv j.succ]
          simp only [Fin.val_succ]
          rw [off_succ _ _ _ (by omega)]
          ring
      · refine ⟨![⟨_, hlt k (by omega)⟩, ⟨p + 2 * s * (Xs.flatMap frame).length, hXl⟩], ?_, ?_, ?_⟩
        · simp only [comp_vec2, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
          rw [endF_at k (by omega) _ _ (by rw [hyv]; rfl)]
        · simp only [comp_vec2, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [endOuter]
        · simp only [comp_vec2, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          have hsucc := off_succ (p + s) (2 * s) Xs (j := k) (by omega)
          rw [show k + 1 = Xs.length by omega, hoL] at hsucc
          have e2 : 2 * s * (2 * Xs[k].length + 1) = 2 * (2 * s) * Xs[k].length + 2 * s := by ring
          omega

/-! ### Walking along a list of frames -/

def walkStepF (s : ℕ) : F (Fin 2 ⊕ Fin 2) :=
  exsF 1 (andF (ap (endF s) ![Sum.inl (Sum.inr 0), Sum.inr 0])
    (ap (addA s) ![Sum.inr 0, Sum.inl (Sum.inr 1)]))

/-- `x` is reached from `a` by skipping frames of stride `s`. -/
def walkF (s : ℕ) : F (Fin 2) := tc1 (walkStepF s) 0 1

theorem sat_walkF_iff (s : ℕ) {M : Ordered.Structure Lw} (v : Fin 2 → M) :
    Sat M (walkF s) v ↔ Relation.ReflTransGen
      (fun y z : M => ∃ e : M, Sat M (endF s) ![y, e] ∧ z.val = e.val + s) (v 0) (v 1) := by
  rw [walkF, sat_tc1]
  apply Iff.of_eq
  congr 1
  funext y z
  simp only [walkStepF, sat_exsF, sat_andF, sat_ap, sat_addA, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl, Sum.elim_inr]
  apply propext
  constructor
  · rintro ⟨es, h1, h2⟩
    refine ⟨es 0, ?_, h2⟩
    convert h1 using 2
    funext i; fin_cases i <;> rfl
  · rintro ⟨e, h1, h2⟩
    refine ⟨![e], ?_, h2⟩
    convert h1 using 2
    funext i; fin_cases i <;> rfl

theorem walk_reach {b s : ℕ} {Xs : List (List Bool)} (hX : FramesAt w b s Xs) (hs : 0 < s)
    (a : WS w hw) (ha : a.val = b) :
    ∀ j ≤ Xs.length, (hj : off b s Xs j < w.length) →
      Relation.ReflTransGen
        (fun y z : WS w hw => ∃ e : WS w hw, Sat (WS w hw) (endF s) ![y, e] ∧
          z.val = e.val + s) a ⟨off b s Xs j, hj⟩ := by
  intro j
  induction j with
  | zero => intro _ _; have : a = ⟨off b s Xs 0, by assumption⟩ := Fin.ext (by simp [ha, off_zero])
            rw [← this]
  | succ j ih =>
    intro hj hlt
    have hj' : j < Xs.length := by omega
    have hfr := hX.get hj'
    have hl := hfr.lt_length
    refine (ih (by omega) (by have := off_lt_off (b := b) hs Xs (Nat.lt_succ_self j) hj; omega)).tail
      ⟨⟨off b s Xs j + 2 * s * Xs[j].length, hl⟩, ?_, ?_⟩
    · rw [sat_endF hfr hs _ (by simp)]; simp
    · simp [off_succ _ _ _ hj']; ring

theorem walk_cases {b s : ℕ} {Xs : List (List Bool)} (hX : FramesAt w b s Xs) (hs : 0 < s)
    (a x : WS w hw) (ha : a.val = b)
    (h : Relation.ReflTransGen
        (fun y z : WS w hw => ∃ e : WS w hw, Sat (WS w hw) (endF s) ![y, e] ∧
          z.val = e.val + s) a x) :
    (∃ j ≤ Xs.length, x.val = off b s Xs j) ∨ off b s Xs Xs.length < x.val := by
  induction h with
  | refl => exact Or.inl ⟨0, Nat.zero_le _, by simp [ha, off_zero]⟩
  | tail _ hyz ih =>
    obtain ⟨e, he, hz⟩ := hyz
    have hle := endF_le he
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    rcases ih with ⟨j, hj, hy⟩ | hgt
    · rcases Nat.lt_or_ge j Xs.length with hlt | hge
      · have hfr := hX.get hlt
        rw [sat_endF hfr hs _ (by simpa using hy)] at he
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at he
        refine Or.inl ⟨j + 1, hlt, ?_⟩
        rw [off_succ _ _ _ hlt, hz, he]; ring
      · right; rw [hz]; have : j = Xs.length := by omega
        subst this; omega
    · right; rw [hz]; omega

end WM.FO
