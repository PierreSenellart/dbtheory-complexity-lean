import Proof.KModes

/-!
# Rows of encoded words

The bottom-row condition of the automaton is the bottom-row condition of the corridor, and
the cells of an encoded word without counter errors run through the columns in order.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

variable {A : Type} [Language.wtile.Structure A] [Finite A]

set_option quotPrecheck false in
local notation "NN" => (ds (A := A)).length

set_option quotPrecheck false in
local notation "WW" => (Wd.cols (A := A)).length

theorem xor_decide (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P ^^ decide Q) = true ↔ (P ↔ ¬Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem getElem_idx_eq {α : Type} (l : List α) {i j : ℕ} (h : i = j) (hi : i < l.length) :
    l[i] = l[j]'(h ▸ hi) := by
  subst h; rfl

section Lin

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

/-- **The bottom row**: the automaton's condition on a cell is the corridor's. -/
theorem kfirst_iff (s : A → Prop) (hs : Wd.IsPos s) (t : A) :
    KFirst s t ↔ (wideTileData A).FirstTile (Sum.inl s) (Sum.inr t) := by
  have hds : ∀ d, d ∈ ds (A := A) ↔ WTDig d := mem_ds hlin
  -- the segment of `m`
  have hseg : ∀ m, (Static m ∧ ∀ d ∈ ds (A := A), (s d ↔ WTLe d m ∧ WTHasFirst d)) ↔
      WMFileSeg WTLe WTHasFirst s m := by
    intro m
    constructor
    · rintro ⟨hst, h⟩ y
      by_cases hy : WTDig y
      · exact h y ((hds y).mpr hy)
      · exact iff_of_false (fun h' => hy (hs y h')) (hst y hy)
    · intro h
      refine ⟨fun y hy hc => hy (hs y ((h y).mpr hc)), fun d _ => h d⟩
  have hfirst : ∀ t', (wideTileData A).First (Sum.inl s) (Sum.inr t') ↔
      ∃ m, WTFirst m t' ∧ Static m ∧ ∀ d ∈ ds (A := A), (s d ↔ WTLe d m ∧ WTHasFirst d) := by
    intro t'
    change (∃ x, WMFileSeg WTLe WTHasFirst s x ∧ WTFirst x t') ↔ _
    constructor
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, h2, (hseg x).mpr h1⟩
    · rintro ⟨m, h1, h2⟩
      exact ⟨m, (hseg m).mp h2, h1⟩
  have hnone : (∀ u, ¬(wideTileData A).First (Sum.inl s) u) ↔
      ¬∃ m, WTHasFirst m ∧ WMFileSeg WTLe WTHasFirst s m := by
    constructor
    · rintro h ⟨m, ⟨t', ht'⟩, hm⟩
      exact h (Sum.inr t') ((hfirst t').mpr ⟨m, ht', (hseg m).mpr hm⟩)
    · intro h u hu
      rcases u with u | t'
      · exact hu
      · obtain ⟨m, h1, h2⟩ := (hfirst t').mp hu
        exact h ⟨m, ⟨t', h1⟩, (hseg m).mp h2⟩
  -- no segment
  have hns : (¬∃ m, WTHasFirst m ∧ WMFileSeg WTLe WTHasFirst s m) ↔
      ((∀ d ∈ ds (A := A), ¬s d) ∨ (∃ d ∈ ds (A := A), s d ∧ ¬WTHasFirst d) ∨
        (∃ y, WTHasFirst y ∧ (¬WTDig y ∨ ∃ d ∈ ds (A := A), d = y ∧ ¬s d) ∧
          ∃ d ∈ ds (A := A), s d ∧ Wd.Lt y d)) := by
    constructor
    · intro h
      by_contra hc
      have hA : ¬∀ d ∈ ds (A := A), ¬s d := fun h' => hc (Or.inl h')
      have hB : ∀ d, s d → WTHasFirst d := fun d hd => by
        by_contra hnh
        exact hc (Or.inr (Or.inl ⟨d, (hds d).mpr (hs d hd), hd, hnh⟩))
      obtain ⟨d₀, -, hsd₀⟩ : ∃ d ∈ ds (A := A), s d := by
        by_contra hn
        exact hA fun d hd hsd => hn ⟨d, hd, hsd⟩
      obtain ⟨m, hm, hmax⟩ := exists_greatest hlin (P := fun x => s x) ⟨d₀, hsd₀⟩
      have hmd : m ∈ ds (A := A) := (hds m).mpr (hs m hm)
      refine h ⟨m, hB m hm, fun y => ⟨fun hy => ⟨hmax y hy, hB y hy⟩, fun ⟨hym, hyh⟩ => ?_⟩⟩
      by_contra hsy
      have hne : y ≠ m := fun he => hsy (he ▸ hm)
      refine hc (Or.inr (Or.inr ⟨y, hyh, ?_, m, hmd, hm, ⟨hym, hne⟩⟩))
      by_cases hy : WTDig y
      · exact Or.inr ⟨y, (hds y).mpr hy, rfl, hsy⟩
      · exact Or.inl hy
    · rintro (hA | ⟨d, hd, hsd, hnh⟩ | ⟨y, hyh, hy, d, hd, hsd, hlt⟩) ⟨m, hmh, hm⟩
      · have hmm : s m := (hm m).mpr ⟨hlin.1 m, hmh⟩
        exact hA m ((hds m).mpr (hs m hmm)) hmm
      · exact hnh ((hm d).mp hsd).2
      · have hdm := ((hm d).mp hsd).1
        have hys : s y := (hm y).mpr ⟨hlin.2.1 _ _ _ hlt.1 hdm, hyh⟩
        rcases hy with hy | ⟨d', -, rfl, hd'⟩
        · exact hy (hs y hys)
        · exact hd' hys
  unfold KFirst TileData.FirstTile
  rw [← hfirst t, hnone, hns]
  exact or_congr Iff.rfl (and_comm.trans Iff.rfl)

/-! ### Cycling through the columns -/

theorem W_pos' : 0 < WW := Wd.W_pos hlin

/-- The cells run through the columns in order, the row starts being the empty column. -/
def Proper (cs : List (Cell A)) : Prop :=
  0 < cs.length ∧ cs.length % WW = 0 ∧
    ∀ i (hi : i < cs.length), cs[i].s = (Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ (W_pos' hlin)) ∧
      (cs[i].r = true ↔ i % WW = 0)

open Classical in
/-- The bits of the next cell are those of the binary increment. -/
def IncrCells (cs : List (Cell A)) : Prop :=
  ∀ i o (hi : i + 1 < cs.length) (ho : o < NN),
    decide (cs[i + 1].s (ds (A := A))[o]) =
      xor (decide (cs[i].s (ds (A := A))[o])) (decide (Wd.carry cs[i].s (ds (A := A))[o]))

theorem allOnes_cols (c : ℕ) (hc : c < WW) :
    AllOnes ((Wd.cols (A := A))[c]) ↔ c = WW - 1 := by
  constructor
  · intro h
    have heq : (Wd.cols (A := A))[c] = fun x => WTDig x :=
      funext fun x => propext ⟨Wd.cols_isPos hlin c hc x, h x⟩
    rw [← Wd.cols_last hlin] at heq
    exact Wd.cols_inj hlin hc _ heq
  · rintro rfl
    rw [Wd.cols_last hlin]
    exact fun d hd => hd

/-- Positions with the same bits are equal. -/
theorem pos_ext {s t : A → Prop} (hs : Wd.IsPos s) (ht : Wd.IsPos t)
    (h : ∀ o (ho : o < NN), (s (ds (A := A))[o] ↔ t (ds (A := A))[o])) : s = t := by
  funext x
  apply propext
  by_cases hx : WTDig x
  · obtain ⟨o, ho, rfl⟩ := exists_ds hlin hx
    exact h o ho
  · exact iff_of_false (fun h => hx (hs x h)) (fun h => hx (ht x h))

open Classical in
theorem incr_next (s t : A → Prop) (hs : Wd.IsPos s) (ht : Wd.IsPos t)
    (h : ∀ o (ho : o < NN), decide (t (ds (A := A))[o]) =
      xor (decide (s (ds (A := A))[o])) (decide (Wd.carry s (ds (A := A))[o]))) :
    ∀ c (hc : c < WW), s = (Wd.cols (A := A))[c] →
      t = (Wd.cols (A := A))[(c + 1) % WW]'(Nat.mod_lt _ (W_pos' hlin)) := by
  intro c hc hsc
  refine pos_ext hlin ht (Wd.cols_isPos hlin _ _) fun o ho => ?_
  have h1 := h o ho
  have hd := ds_dig hlin o ho
  by_cases hlast : c + 1 < WW
  · rw [getElem_idx_eq _ (Nat.mod_eq_of_lt hlast)]
    have hinc := Wd.incrBits_cols hlin c hlast _ hd
    rw [← hsc] at hinc
    rw [hinc]
    rw [Bool.eq_iff_iff] at h1
    simp only [decide_eq_true_eq, xor_decide] at h1
    rw [h1]
  · have hc' : c = WW - 1 := by omega
    rw [getElem_idx_eq _ (show (c + 1) % WW = 0 by rw [show c + 1 = WW by omega, Nat.mod_self]),
      Wd.cols_zero hlin]
    have hD : AllOnes s := by rw [hsc]; exact (allOnes_cols hlin c hc).mpr hc'
    have hcar : Wd.carry s (ds (A := A))[o] := fun e he _ => hD e he
    have hsd : s (ds (A := A))[o] := hD _ hd
    rw [Bool.eq_iff_iff] at h1
    simp only [decide_eq_true_eq, xor_decide] at h1
    simp only [iff_false]
    intro htd
    exact absurd (h1.mp htd) (by simp [hsd, hcar])

theorem succ_mod_eq_zero (i W : ℕ) (hW : 0 < W) : (i + 1) % W = 0 ↔ i % W = W - 1 := by
  obtain ⟨q, c, hc, rfl⟩ : ∃ q c, c < W ∧ i = c + W * q :=
    ⟨i / W, i % W, Nat.mod_lt _ hW, by rw [Nat.add_comm]; exact (Nat.div_add_mod i W).symm⟩
  rw [show c + W * q + 1 = (c + 1) + W * q by omega, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  rcases Nat.lt_or_ge (c + 1) W with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : c + 1 = W := by omega
    rw [this, Nat.mod_self]; omega

/-- **Cells without counter errors run through the columns.** -/
theorem proper_of (cs : List (Cell A)) (hpos : ∀ i (hi : i < cs.length), Wd.IsPos cs[i].s)
    (hf : Flags cs) (hz : ∀ d ∈ ds (A := A), ¬(cs[0]'hf.1).s d) (hinc : IncrCells cs) :
    Proper hlin cs := by
  obtain ⟨hne, hr0, hrs, hlast⟩ := hf
  have hW := W_pos' hlin
  have hcol : ∀ i (hi : i < cs.length), cs[i].s = (Wd.cols (A := A))[i % WW]'(Nat.mod_lt _ hW) := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp only [Nat.zero_mod]
      rw [Wd.cols_zero hlin]
      funext x
      exact propext ⟨fun h => hz x ((mem_ds hlin x).mpr (hpos 0 hne x h)) h, fun h => h.elim⟩
    | succ i ih =>
      intro hi
      have := incr_next hlin _ _ (hpos i (by omega)) (hpos (i + 1) hi) (hinc i · hi ·)
        (i % WW) (Nat.mod_lt _ hW) (ih (by omega))
      rw [this]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  refine ⟨hne, ?_, fun i hi => ⟨hcol i hi, ?_⟩⟩
  · have h1 := hcol (cs.length - 1) (by omega)
    have h2 : AllOnes cs[cs.length - 1].s := hlast
    rw [h1, allOnes_cols hlin _ (Nat.mod_lt _ hW)] at h2
    have := Nat.div_add_mod (cs.length - 1) WW
    rw [h2] at this
    have e : cs.length = WW * ((cs.length - 1) / WW + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.mul_mod_right]
  · rcases i with _ | i
    · simp [hr0]
    · rw [hrs i hi, hcol i (by omega), allOnes_cols hlin _ (Nat.mod_lt _ hW),
        succ_mod_eq_zero hlin i _ hW]

end Lin

end Enc
