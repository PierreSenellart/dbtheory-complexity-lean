import Proof.PosMain

/-!
# The guessed relations are determined by their defining conditions
-/

namespace Spec

variable (w : List Sym)

theorem valFrom_of_lt {p : ℕ} (hp : p < w.length) :
    valFrom w p = if w[p] = .zero then 2 * valFrom w (p + 1)
      else if w[p] = .one then 2 * valFrom w (p + 1) + 1 else 0 := by
  unfold valFrom
  rw [List.drop_eq_getElem_cons hp]
  cases h : w[p] <;> simp [valList]

theorem valFrom_ge {p : ℕ} (hp : w.length ≤ p) : valFrom w p = 0 := by
  unfold valFrom
  rw [List.drop_eq_nil_of_le hp]
  rfl

theorem digAt_lt {p : ℕ} (hp : p < w.length) : digAt w p = w[p].isDig := by
  simp [digAt, List.getElem?_eq_getElem hp]

/-- The defining conditions of the relation `Z` (value `0`). -/
def ZOK (Z : ℕ → Prop) : Prop :=
  ∀ p < w.length, Z p ↔ (digAt w p = false ∨ (w[p]? = some .zero ∧
    (p + 1 = w.length ∨ (p + 1 < w.length ∧ Z (p + 1)))))

theorem zOK_true : ZOK w fun p => valFrom w p = 0 := by
  intro p hp
  show valFrom w p = 0 ↔ _
  rw [valFrom_of_lt w hp, digAt_lt w hp, List.getElem?_eq_getElem hp]
  rcases Nat.lt_or_ge (p + 1) w.length with h1 | h1
  · cases h : w[p] <;> simp [Sym.isDig, h1.ne, h1]
  · have : p + 1 = w.length := by omega
    cases h : w[p] <;> simp [Sym.isDig, this, valFrom_ge w le_rfl]

theorem zOK_unique {Z : ℕ → Prop} (hZ : ZOK w Z) : ∀ p < w.length, Z p ↔ valFrom w p = 0 := by
  intro p hp
  induction h : w.length - p generalizing p with
  | zero => omega
  | succ k ih =>
    have ht := zOK_true w p hp
    simp only at ht
    rw [hZ p hp, ht]
    rcases Nat.lt_or_ge (p + 1) w.length with h1 | h1
    · rw [ih (p + 1) h1 (by omega)]
    · simp [not_lt.mpr h1]

/-- The condition defining `V` beyond the current digits. -/
def NX (Z : ℕ → Prop) (V : ℕ → ℕ → Prop) (p q : ℕ) : Prop :=
  (p + 1 = w.length ∧ q + 1 = w.length) ∨
  (p + 1 = w.length ∧ q + 1 < w.length ∧ Z (q + 1)) ∨
  (q + 1 = w.length ∧ p + 1 < w.length ∧ Z (p + 1)) ∨
  (p + 1 < w.length ∧ q + 1 < w.length ∧ V (p + 1) (q + 1))

/-- The defining conditions of the relation `V` (equal values). -/
def VOK (Z : ℕ → Prop) (V : ℕ → ℕ → Prop) : Prop :=
  ∀ p < w.length, ∀ q < w.length, V p q ↔
    ((digAt w p = false ∧ digAt w q = false) ∨
     (digAt w p = true ∧ digAt w q = false ∧ Z p) ∨
     (digAt w p = false ∧ digAt w q = true ∧ Z q) ∨
     (digAt w p = true ∧ digAt w q = true ∧ (w[p]? = some .one ↔ w[q]? = some .one) ∧
       NX w Z V p q))

theorem vOK_true : VOK w (fun p => valFrom w p = 0) (fun p q => valFrom w p = valFrom w q) := by
  intro p hp q hq
  have hnx : NX w (fun p => valFrom w p = 0) (fun p q => valFrom w p = valFrom w q) p q ↔
      valFrom w (p + 1) = valFrom w (q + 1) := by
    unfold NX
    rcases Nat.lt_or_ge (p + 1) w.length with h1 | h1 <;>
    rcases Nat.lt_or_ge (q + 1) w.length with h2 | h2
    · simp [h1, h2, h1.ne, h2.ne]
    · have : q + 1 = w.length := by omega
      simp [h1, h1.ne, this, valFrom_ge w le_rfl, eq_comm]
    · have : p + 1 = w.length := by omega
      simp [h2, h2.ne, this, valFrom_ge w le_rfl, eq_comm]
    · have e1 : p + 1 = w.length := by omega
      have e2 : q + 1 = w.length := by omega
      simp [e1, e2, valFrom_ge w le_rfl]
  simp only
  rw [hnx, valFrom_of_lt w hp, valFrom_of_lt w hq, digAt_lt w hp, digAt_lt w hq,
    List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq]
  cases w[p] <;> cases w[q] <;> simp [Sym.isDig] <;> omega

theorem vOK_unique {Z : ℕ → Prop} {V : ℕ → ℕ → Prop} (hZ : ZOK w Z) (hV : VOK w Z V) :
    ∀ p < w.length, ∀ q < w.length, V p q ↔ valFrom w p = valFrom w q := by
  intro p hp
  induction h : w.length - p generalizing p with
  | zero => omega
  | succ k ih =>
    intro q hq
    have ht := vOK_true w p hp q hq
    simp only at ht
    rw [hV p hp q hq, ht]
    have hz : ∀ r < w.length, Z r ↔ valFrom w r = 0 := zOK_unique w hZ
    have hnx : NX w Z V p q ↔ NX w (fun p => valFrom w p = 0)
        (fun p q => valFrom w p = valFrom w q) p q := by
      unfold NX
      rcases Nat.lt_or_ge (p + 1) w.length with h1 | h1 <;>
      rcases Nat.lt_or_ge (q + 1) w.length with h2 | h2
      · simp [h1, h2, h1.ne, h2.ne, ih (p + 1) h1 (by omega) (q + 1) h2]
      · simp [h1, h2, h1.ne, not_lt.mpr h2, hz (p + 1) h1]
      · simp [h1, h2, h2.ne, not_lt.mpr h1, hz (q + 1) h2]
      · simp [not_lt.mpr h1, not_lt.mpr h2]
    rw [hnx, hz p hp, hz q hq]

/-- `v` is the token just before `u`, a number. -/
def PrevNum (v u : ℕ) : Prop :=
  v < u ∧ w[v]? = some .endNum ∧ ∀ r, v < r → r < u → tokAtP w r = false

theorem tokAtP_of_endNum {v : ℕ} (h : w[v]? = some .endNum) : tokAtP w v = true :=
  tokAtP_of_letter w h rfl

theorem prevNum_unique {v v' u : ℕ} (h : PrevNum w v u) (h' : PrevNum w v' u) : v = v' := by
  rcases lt_trichotomy v v' with hl | rfl | hl
  · have := h.2.2 v' hl h'.1
    rw [tokAtP_of_endNum w h'.2.1] at this
    exact absurd this (by simp)
  · rfl
  · have := h'.2.2 v hl h.1
    rw [tokAtP_of_endNum w h.2.1] at this
    exact absurd this (by simp)

/-- The predicate counted by `ixRun`. -/
def runPred (u r : ℕ) : Bool :=
  decide (r < u ∧ ∀ r' ∈ tokPos w, r ≤ r' → r' < u → w[r']? = some .endNum)

theorem countP_succ {l : List ℕ} (hl : l.Nodup) {P Q : ℕ → Bool} {x : ℕ} (hx : x ∈ l)
    (hQ : ∀ y ∈ l, Q y = true ↔ (P y = true ∨ y = x)) (hP : P x = false) :
    l.countP Q = l.countP P + 1 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hQ' : ∀ y ∈ l, Q y = true ↔ (P y = true ∨ y = x) :=
      fun y hy => hQ y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hx with rfl | hx
    · have hQa : Q x = true := (hQ x List.mem_cons_self).mpr (Or.inr rfl)
      have hPQ : l.countP Q = l.countP P := by
        apply List.countP_congr
        intro y hy
        rw [hQ' y hy]
        constructor
        · rintro (h | rfl)
          · exact h
          · exact absurd hy hl.1
        · exact Or.inl
      simp [List.countP_cons, hQa, hP, hPQ]
    · have hne : a ≠ x := fun h => hl.1 (h ▸ hx)
      have := ih hl.2 hx hQ'
      have hQa : Q a = P a := by
        have := hQ a List.mem_cons_self
        cases hPa : P a <;> cases hQa : Q a <;> simp_all
      simp [List.countP_cons, hQa, this]
      omega

theorem ixRun_prev {v u : ℕ} (h : PrevNum w v u) : ixRun w u = ixRun w v + 1 := by
  unfold ixRun
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have hv : v ∈ tokPos w := (mem_tokPos w v).mpr (tokAtP_of_endNum w h.2.1)
  refine countP_succ ((tokPos_sorted w).nodup) hv (fun r hr => ?_) ?_
  · simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hru, hall⟩
      rcases lt_trichotomy r v with hrv | rfl | hrv
      · exact Or.inl ⟨hrv, fun r' hr' h1 h2 => hall r' hr' h1 (h2.trans h.1)⟩
      · exact Or.inr rfl
      · exfalso
        have := h.2.2 r hrv hru
        rw [(mem_tokPos w r).mp hr] at this
        exact absurd this (by simp)
    · rintro (⟨hrv, hall⟩ | rfl)
      · refine ⟨hrv.trans h.1, fun r' hr' h1 h2 => ?_⟩
        rcases lt_trichotomy r' v with h3 | rfl | h3
        · exact hall r' hr' h1 h3
        · exact h.2.1
        · have := h.2.2 r' h3 h2
          rw [(mem_tokPos w r').mp hr'] at this
          exact absurd this (by simp)
      · refine ⟨h.1, fun r' hr' h1 h2 => ?_⟩
        rcases h1.lt_or_eq with h1 | rfl
        · have := h.2.2 r' h1 h2
          rw [(mem_tokPos w r').mp hr'] at this
          exact absurd this (by simp)
        · exact h.2.1
  · simp

theorem ixRun_noprev {u : ℕ} (h : ¬ ∃ v, PrevNum w v u) : ixRun w u = 0 := by
  unfold ixRun
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro r hr hP
  simp only [decide_eq_true_eq] at hP
  obtain ⟨hru, hall⟩ := hP
  -- the last token before `u`
  let L := (tokPos w).filter fun x => decide (x < u)
  have hrL : r ∈ L := List.mem_filter.mpr ⟨hr, by simpa using hru⟩
  obtain ⟨v, hvL, hvmax⟩ : ∃ v ∈ L, ∀ x ∈ L, x ≤ v :=
    ⟨L.maximum_of_length_pos (List.length_pos_of_mem hrL),
      List.maximum_of_length_pos_mem _, fun x hx => List.le_maximum_of_length_pos_of_mem hx _⟩
  have hv := List.mem_filter.mp hvL
  simp only [decide_eq_true_eq] at hv
  apply h ⟨v, hv.2, hall v hv.1 (hvmax r hrL) hv.2, fun x hvx hxu => ?_⟩
  by_contra hx
  have hxt : x ∈ tokPos w := (mem_tokPos w x).mpr (by simpa using hx)
  have := hvmax x (List.mem_filter.mpr ⟨hxt, by simpa using hxu⟩)
  omega

/-- The defining conditions of the relation `I` (equal indices). -/
def IOK (I : ℕ → ℕ → Prop) : Prop :=
  ∀ u < w.length, ∀ u' < w.length, I u u' ↔
    ((¬ ∃ v, PrevNum w v u) ∧ (¬ ∃ v', PrevNum w v' u')) ∨
    ∃ v v', PrevNum w v u ∧ PrevNum w v' u' ∧ I v v'

theorem iOK_true : IOK w fun u u' => ixRun w u = ixRun w u' := by
  intro u hu u' hu'
  simp only
  by_cases h : ∃ v, PrevNum w v u
  · obtain ⟨v, hv⟩ := h
    by_cases h' : ∃ v', PrevNum w v' u'
    · obtain ⟨v', hv'⟩ := h'
      rw [ixRun_prev w hv, ixRun_prev w hv']
      constructor
      · intro he
        exact Or.inr ⟨v, v', hv, hv', by omega⟩
      · rintro (⟨h1, _⟩ | ⟨x, x', hx, hx', he⟩)
        · exact absurd ⟨v, hv⟩ h1
        · rw [prevNum_unique w hx hv, prevNum_unique w hx' hv'] at he
          omega
    · rw [ixRun_prev w hv, ixRun_noprev w h']
      constructor
      · intro he; omega
      · rintro (⟨h1, _⟩ | ⟨x, x', _, hx', _⟩)
        · exact absurd ⟨v, hv⟩ h1
        · exact absurd ⟨x', hx'⟩ h'
  · rw [ixRun_noprev w h]
    by_cases h' : ∃ v', PrevNum w v' u'
    · obtain ⟨v', hv'⟩ := h'
      rw [ixRun_prev w hv']
      constructor
      · intro he; omega
      · rintro (⟨_, h2⟩ | ⟨x, x', hx, _, _⟩)
        · exact absurd ⟨v', hv'⟩ h2
        · exact absurd ⟨x, hx⟩ h
    · rw [ixRun_noprev w h']
      simp only [true_iff]
      exact Or.inl ⟨h, h'⟩

theorem prevNum_lt {v u : ℕ} (h : PrevNum w v u) : v < w.length :=
  (List.getElem?_eq_some_iff.mp h.2.1).1

theorem iOK_unique {I : ℕ → ℕ → Prop} (hI : IOK w I) :
    ∀ u < w.length, ∀ u' < w.length, I u u' ↔ ixRun w u = ixRun w u' := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu u' hu'
    have ht := iOK_true w u hu u' hu'
    simp only at ht
    rw [hI u hu u' hu', ht]
    refine or_congr Iff.rfl ⟨fun ⟨v, v', hv, hv', h⟩ => ⟨v, v', hv, hv', ?_⟩,
      fun ⟨v, v', hv, hv', h⟩ => ⟨v, v', hv, hv', ?_⟩⟩
    · exact (ih v hv.1 (prevNum_lt w hv) v' (prevNum_lt w hv')).mp h
    · exact (ih v hv.1 (prevNum_lt w hv) v' (prevNum_lt w hv')).mpr h

/-- `s` is the start of the run of digits just before `u`. -/
def RS (u s : ℕ) : Prop :=
  s ≤ u ∧ (∀ r, s ≤ r → r < u → digAt w r = true) ∧ ∀ r, r + 1 = s → digAt w r = false

theorem rs_runStart (u : ℕ) : RS w u (runStart w u) := by
  induction u with
  | zero => exact ⟨le_rfl, fun r h1 h2 => by simp [runStart] at h1; omega, fun r h => by
      simp [runStart] at h⟩
  | succ u ih =>
    unfold RS
    rw [runStart]
    split_ifs with hd
    · obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by omega, fun r hr1 hr2 => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hr | rfl
      · exact h2 r hr1 hr
      · exact hd
    · refine ⟨le_rfl, fun r h1 h2 => by omega, fun r hr => ?_⟩
      have : r = u := by omega
      subst this
      simpa using hd

theorem rs_iff (u s : ℕ) : RS w u s ↔ s = runStart w u := by
  constructor
  · intro h
    have h' := rs_runStart w u
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · -- s < runStart: the position before runStart is a digit
      have := h.2.1 (runStart w u - 1) (by omega) (by have := h'.1; omega)
      rw [h'.2.2 (runStart w u - 1) (by omega)] at this
      exact absurd this (by simp)
    · have := h'.2.1 (s - 1) (by omega) (by have := h.1; omega)
      rw [h.2.2 (s - 1) (by omega)] at this
      exact absurd this (by simp)
  · rintro rfl
    exact rs_runStart w u

end Spec
