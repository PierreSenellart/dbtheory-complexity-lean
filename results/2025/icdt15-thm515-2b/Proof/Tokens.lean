import Spec

/-!
# The tokenizer, position by position

The tokens of a word are at its non-digit positions; a terminator carries the value of the
run of digits just before it.
-/

namespace Spec

/-- Whether a letter is a binary digit. -/
def Sym.isDig : Sym → Bool
  | .zero => true
  | .one => true
  | _ => false

/-- Position `p` carries a digit. -/
def digAt (w : List Sym) (p : ℕ) : Bool :=
  match w[p]? with
  | some c => c.isDig
  | none => false

/-- Position `p` carries a token (a non-digit letter). -/
def tokAtP (w : List Sym) (p : ℕ) : Bool :=
  match w[p]? with
  | some c => !c.isDig
  | none => false

/-- The token positions, in increasing order. -/
def tokPos (w : List Sym) : List ℕ := (List.range w.length).filter (tokAtP w)

/-- The value of the run of digits at the head of a word (least significant first). -/
def valList : List Sym → ℕ
  | .zero :: l => 2 * valList l
  | .one :: l => 2 * valList l + 1
  | _ => 0

/-- The value of the run of digits starting at `s` (least significant first). -/
def valFrom (w : List Sym) (s : ℕ) : ℕ := valList (w.drop s)

/-- The start of the run of digits ending just before `p`. -/
def runStart (w : List Sym) : ℕ → ℕ
  | 0 => 0
  | p + 1 => if digAt w p then runStart w p else p + 1

/-- The value of the run of digits just before `p`. -/
def runVal (w : List Sym) (p : ℕ) : ℕ := valFrom w (runStart w p)

/-- The token at a token position. -/
def tokAt (w : List Sym) (p : ℕ) : Tok :=
  match w[p]? with
  | some .endNum => .num (runVal w p)
  | some .endRel => .rel (runVal w p)
  | some .pos => .pos
  | some .neg => .neg
  | _ => .query

theorem tokPos_cons (a : Sym) (w : List Sym) :
    tokPos (a :: w) = (if a.isDig then [] else [0]) ++ (tokPos w).map (· + 1) := by
  unfold tokPos
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have h0 : tokAtP (a :: w) 0 = !a.isDig := rfl
  have hs : (tokAtP (a :: w) ∘ fun x => x + 1) = tokAtP w := by
    funext p
    rfl
  rw [h0, hs]
  cases a.isDig <;> simp

theorem valFrom_cons (a : Sym) (w : List Sym) (s : ℕ) :
    valFrom (a :: w) (s + 1) = valFrom w s := rfl

theorem valFrom_cons_zero (a : Sym) (w : List Sym) :
    valFrom (a :: w) 0 = if a.isDig then 2 * valFrom w 0 + (if a = .one then 1 else 0) else 0 := by
  cases a <;> simp [valFrom, valList, Sym.isDig]

theorem runStart_cons (a : Sym) (w : List Sym) (p : ℕ) :
    runStart (a :: w) (p + 1) = if runStart w p = 0 ∧ a.isDig then 0 else runStart w p + 1 := by
  induction p with
  | zero =>
    simp only [runStart]
    have : digAt (a :: w) 0 = a.isDig := rfl
    rw [this]
    cases a.isDig <;> simp
  | succ p ih =>
    have hd : digAt (a :: w) (p + 1) = digAt w p := rfl
    rw [runStart, hd, ih]
    simp only [runStart]
    split_ifs <;> simp_all

theorem runStart_eq_zero_iff (w : List Sym) (p : ℕ) :
    runStart w p = 0 ↔ ∀ r < p, digAt w r = true := by
  induction p with
  | zero => simp [runStart]
  | succ p ih =>
    rw [runStart]
    split_ifs with h
    · rw [ih]
      constructor
      · intro h' r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
        · exact h' r hr
        · exact h
      · exact fun h' r hr => h' r (by omega)
    · simp only [Nat.add_one_ne_zero, false_iff, not_forall]
      exact ⟨p, by omega, h⟩

theorem runStart_le (w : List Sym) (p : ℕ) : runStart w p ≤ p := by
  induction p with
  | zero => simp [runStart]
  | succ p ih => rw [runStart]; split_ifs <;> omega

theorem tokAt_cons (a : Sym) (w : List Sym) (p : ℕ) (h : runStart w p ≠ 0 ∨ a.isDig = false) :
    tokAt (a :: w) (p + 1) = tokAt w p := by
  have hr : runVal (a :: w) (p + 1) = runVal w p := by
    rw [runVal, runVal, runStart_cons, if_neg (by rcases h with h | h <;> simp [h]), valFrom_cons]
  unfold tokAt
  simp only [List.getElem?_cons_succ, hr]

theorem tokPos_sorted (w : List Sym) : (tokPos w).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

theorem mem_tokPos (w : List Sym) (p : ℕ) : p ∈ tokPos w ↔ tokAtP w p = true := by
  unfold tokPos
  rw [List.mem_filter, List.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hp
    simp [tokAtP, List.getElem?_eq_none (not_lt.mp hp)] at h

theorem digAt_of_tokAtP {w : List Sym} {p : ℕ} (h : tokAtP w p = true) : digAt w p = false := by
  unfold tokAtP at h
  unfold digAt
  cases hc : w[p]? with
  | none => simp [hc] at h
  | some c => simp only [hc] at h ⊢; simpa using h

theorem digAt_of_not_tokPos {w : List Sym} {r : ℕ} (hr : r < w.length) (h : r ∉ tokPos w) :
    digAt w r = true := by
  rw [mem_tokPos] at h
  unfold tokAtP at h
  unfold digAt
  rw [List.getElem?_eq_getElem hr] at h ⊢
  simpa using h

theorem tokenize_eq (w : List Sym) : tokenize w = (tokPos w).map (tokAt w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ht : tokenize (a :: w) = symStep a (tokenize w) := rfl
    rw [ht, ih, tokPos_cons]
    cases hd : a.isDig with
    | false =>
      have hmap : ((tokPos w).map (· + 1)).map (tokAt (a :: w)) = (tokPos w).map (tokAt w) := by
        rw [List.map_map]
        exact List.map_congr_left fun p _ => tokAt_cons a w p (Or.inr hd)
      simp only [Bool.false_eq_true, ite_false, List.singleton_append, List.map_cons, hmap]
      cases a <;> simp_all [Sym.isDig, symStep, tokAt, runVal, runStart, valFrom, valList]
    | true =>
      simp only [ite_true, List.nil_append, List.map_map]
      cases hp : tokPos w with
      | nil =>
        cases a <;> simp_all [Sym.isDig, symStep, pushBit]
      | cons p0 rest =>
        have hsorted := tokPos_sorted w
        rw [hp] at hsorted
        have hp0 : p0 ∈ tokPos w := by rw [hp]; exact List.mem_cons_self
        have hrest : ∀ p ∈ rest, runStart w p ≠ 0 := by
          intro p hpr h0
          rw [runStart_eq_zero_iff] at h0
          have := h0 p0 (List.rel_of_pairwise_cons hsorted hpr)
          rw [digAt_of_tokAtP ((mem_tokPos w p0).mp hp0)] at this
          exact Bool.false_ne_true this
        have hlt : p0 < w.length := by
          by_contra h
          have := (mem_tokPos w p0).mp hp0
          simp [tokAtP, List.getElem?_eq_none (not_lt.mp h)] at this
        have h0 : runStart w p0 = 0 := by
          rw [runStart_eq_zero_iff]
          intro r hr
          refine digAt_of_not_tokPos (by omega) fun hm => ?_
          rw [hp] at hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact lt_irrefl _ hr
          · exact lt_asymm hr (List.rel_of_pairwise_cons hsorted hm)
        have hmap : rest.map (tokAt (a :: w) ∘ fun x => x + 1) = rest.map (tokAt w) :=
          List.map_congr_left fun p hpr => tokAt_cons a w p (Or.inl (hrest p hpr))
        simp only [List.map_cons, hmap]
        have hrv : runVal (a :: w) (p0 + 1) = 2 * runVal w p0 + (if a = .one then 1 else 0) := by
          rw [runVal, runVal, runStart_cons, h0, hd]
          simp [valFrom_cons_zero, hd]
        unfold tokAt
        simp only [Function.comp_apply, List.getElem?_cons_succ, hrv]
        cases a <;> simp [Sym.isDig] at hd <;>
          split <;> simp [symStep, pushBit]

end Spec
