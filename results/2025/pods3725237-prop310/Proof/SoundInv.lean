import Proof.Sound

/-!
# From a tiling to a word without errors: the invariants

For each state of the error automata, an invariant relating the first annotation of
the infix read, the state and the current annotation. The invariants of the final
states of the errors `E1`–`E10` are `False`: the word of a tiling has none of these
errors. The invariants of the final states of `G_*` and `G_a` describe the infix as
going from a cell of row `k` to a cell of row `k + 1`, with incompatible tiles,
resp. agreeing on the digit `a`; together they contradict the tiling.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

section Inv

variable (hlin : IsLinOrd (WTLe (A := A))) (h : ℕ) (τ : ℕ → WPoint A → WPoint A) (j : A)

/-- In the first cell of a row (or at the marker before it). -/
def FirstCell (a : Ann) : Prop := a = .beg ∨ (∃ k, a = .sep k) ∨ ∃ k e, a = .bit k 0 e

/-- In row `k`, at or after the tile of cell `i`. -/
def AfterInRow (k i : ℕ) (a : Ann) : Prop :=
  (∃ i', a = .tile k i' ∧ i ≤ i') ∨ ∃ i' e, a = .bit k i' e ∧ i < i'

/-- In row `k + 1`, or at the separator before it. -/
def InNextRow (k : ℕ) (a : Ann) : Prop :=
  a = .sep k ∨ (∃ i' e, a = .bit (k + 1) i' e) ∨ ∃ i', a = .tile (k + 1) i'

/-- The carry into `p`, over the elements of index at most `e`. -/
def CarryUpTo (i : ℕ) (p : A) (e : ℕ) : Prop :=
  ∀ e' ≤ e, (WTDig (elD e' : A) ∧ Pr p (elD e')) → colD hlin i (elD e')

/-- **The invariants.** -/
def Inv (a0 : Ann) (q : STag × A) (a : Ann) : Prop :=
  match q.1 with
  | .e1s => FirstCell a
  | .e2s => ∃ k i e, a0 = .bit k i e ∧ ¬ colD hlin i (elD e) ∧ WTDig (elD e : A) ∧
      ∃ e', a = .bit k i e'
  | .e2t => ∃ k i, a = .tile k i ∧ ¬ Full (colD hlin i)
  | .e3c => ∃ k i e, a0 = .bit k i 0 ∧ a = .bit k i e ∧
      ∀ e' ≤ e, (colD hlin i (elD e') ↔ WTDig (elD e' : A))
  | .e3t => ∃ k i, a = .tile k i ∧ Full (colD hlin i)
  | .e4pre f => ∃ k i e, a0 = .bit k i 0 ∧ a = .bit k i e ∧ WTDig q.2 ∧ e < idx q.2 ∧
      (f = true ↔ CarryUpTo hlin i q.2 e)
  | .e4post b f => ∃ k i e, a0 = .bit k i 0 ∧ a = .bit k i e ∧ WTDig q.2 ∧ idx q.2 ≤ e ∧
      (b = true ↔ colD hlin i q.2) ∧ (f = true ↔ CarryUpTo hlin i q.2 e)
  | .e4nxt e => ∃ k i, a0 = .bit k i 0 ∧ WTDig q.2 ∧ (e = true ↔ IncOf (colD hlin i) q.2) ∧
      (a = .tile k i ∨ ∃ e', a = .bit k (i + 1) e' ∧ e' < idx q.2)
  | .e5h => ∃ k i, q.2 = tileOf hlin τ k i ∧ (a = .tile k i ∨ ∃ e, a = .bit k (i + 1) e)
  | .e6s => FirstCell a
  | .e7t => ∃ k i, a = .tile k i ∧ ¬ WTEdgeR (tileOf hlin τ k i)
  | .e8s => a = .beg ∨ ∃ e, a = .bit 0 0 e
  | .e9p => a = .beg ∨ (∃ i e, a = .bit 0 i e) ∨ ∃ i, a = .tile 0 i
  | .e9a => ∃ i e, a = .bit 0 i e ∧ WTHasFirst q.2 ∧
      ∀ e' ≤ e, (colD hlin i (elD e') ↔ (WTLe (elD e' : A) q.2 ∧ WTHasFirst (elD e' : A)))
  | .e9b f => ∃ i e, a = .bit 0 i e ∧
      (∀ e' ≤ e, OkB q.2 (elD e') (decide (colD hlin i (elD e')))) ∧
      (f = true ↔ ∃ e' ≤ e, Viol q.2 (elD e') (decide (colD hlin i (elD e'))))
  | .e10s => ∃ k, ((a0 = .beg ∧ k = 0) ∨ ∃ k', a0 = .sep k' ∧ k = k' + 1) ∧
      (a = a0 ∨ (∃ i e, a = .bit k i e ∧ ∀ i' < i, ¬ WTAcc (tileOf hlin τ k i')) ∨
        ∃ i, a = .tile k i ∧ ∀ i' ≤ i, ¬ WTAcc (tileOf hlin τ k i'))
  | .gs1 => ∃ k i e, a0 = .bit k i 0 ∧ a = .bit k i e
  | .gs2 => ∃ k i, a0 = .bit k i 0 ∧ q.2 = tileOf hlin τ k i ∧ AfterInRow k i a
  | .gs3 => ∃ k i, a0 = .bit k i 0 ∧ q.2 = tileOf hlin τ k i ∧ k < h ∧ InNextRow k a
  | .gs4 => ∃ k i i', a0 = .bit k i 0 ∧ a = .tile (k + 1) i' ∧ k < h ∧
      ¬ WTVert (tileOf hlin τ k i) (tileOf hlin τ (k + 1) i')
  | .ga0 => ∃ k i e e', a0 = .bit k i e ∧ a = .bit k i e'
  | .ga1 b => ∃ k i e e', a0 = .bit k i e ∧ a = .bit k i e' ∧ (b = true ↔ colD hlin i j)
  | .ga2 b => ∃ k i e, a0 = .bit k i e ∧ (b = true ↔ colD hlin i j) ∧ AfterInRow k i a
  | .ga3 b => ∃ k i e, a0 = .bit k i e ∧ (b = true ↔ colD hlin i j) ∧ k < h ∧ InNextRow k a
  | .ga4 => ∃ k i e i' e', a0 = .bit k i e ∧ a = .bit (k + 1) i' e' ∧
      (colD hlin i' j ↔ colD hlin i j)
  | .ga5 => ∃ k i e i', a0 = .bit k i e ∧ a = .tile (k + 1) i' ∧
      (colD hlin i' j ↔ colD hlin i j)
  | .kS | .kF | .qI | .qB | .qT | .qE | .qF => True
  | _ => False

end Inv

end Proof

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable (hlin : IsLinOrd (WTLe (A := A))) (h : ℕ) (τ : ℕ → WPoint A → WPoint A) (j : A)

/-! ### Facts on columns -/

theorem colD_zero (x : A) : ¬ colD hlin 0 x := by
  rw [colD_eq hlin (posL_length_pos hlin)]; exact posL_zero hlin x

theorem colD_last : Full (colD hlin ((posL hlin).length - 1)) := by
  rw [colD_eq hlin (by have := posL_length_pos hlin; omega)]; exact posL_last hlin

theorem colD_succ {i : ℕ} (hi : i + 1 < (posL hlin).length) :
    colD hlin (i + 1) = IncOf (colD hlin i) := by
  rw [colD_eq hlin hi, colD_eq hlin (by omega)]; exact posL_inc hlin hi

theorem colD_notFull {i : ℕ} (hi : i + 1 < (posL hlin).length) : ¬ Full (colD hlin i) := by
  rw [colD_eq hlin (by omega)]; exact posL_not_full hlin hi

theorem colD_inj {i i' : ℕ} (hi : i < (posL hlin).length) (hi' : i' < (posL hlin).length)
    (he : colD hlin i = colD hlin i') : i = i' := by
  rw [colD_eq hlin hi, colD_eq hlin hi'] at he; exact posL_inj hlin he

theorem carryUpTo_succ {i : ℕ} {p : A} {e : ℕ} : CarryUpTo hlin i p (e + 1) ↔
    CarryUpTo hlin i p e ∧ ((WTDig (elD (e + 1) : A) ∧ Pr p (elD (e + 1))) →
      colD hlin i (elD (e + 1))) := by
  constructor
  · intro h; exact ⟨fun e' he' => h e' (by omega), h (e + 1) le_rfl⟩
  · rintro ⟨h1, h2⟩ e' he'
    rcases Nat.lt_or_eq_of_le he' with h' | rfl
    · exact h1 e' (by omega)
    · exact h2

theorem carryUpTo_last {i : ℕ} {p : A} :
    CarryUpTo hlin i p ((els A).length - 1) ↔ Carry (colD hlin i) p := by
  constructor
  · intro h y hy hpr
    have := h (idx y) (by have := idx_lt y; omega)
    rw [elD_idx] at this
    exact this ⟨hy, hpr⟩
  · intro h e' _ ⟨h1, h2⟩
    exact h _ h1 h2

theorem elD_ne_amin {e : ℕ} (he : e < (els A).length) (h0 : (elD e : A) = amin A) : e = 0 := by
  have := idx_elD he; rw [h0, idx_amin] at this; omega

/-! ### The bottom row -/

theorem e9a_contra (hT : TilingFacts hlin h τ) {i : ℕ} (hi : i < (posL hlin).length) {m : A}
    (hH : WTHasFirst m) (hseg : ∀ y, colD hlin i y ↔ (WTLe y m ∧ WTHasFirst y))
    (hnf : ¬ WTFirst m (tileOf hlin τ 0 i)) : False := by
  have hm : colD hlin i m := (hseg m).2 ⟨hlin.1 m, hH⟩
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact (colD_zero hlin m hm).elim
    · exact h0
  rcases hT.first i hi0 hi with ⟨x, hx, hf⟩ | ⟨hno, -⟩
  · have hHx : WTHasFirst x := ⟨_, hf⟩
    have hxs : colD hlin i x := (hx x).2 ⟨hlin.1 x, hHx⟩
    have h1 : WTLe x m := ((hseg x).1 hxs).1
    have h2 : WTLe m x := ((hx m).1 hm).1
    have := hlin.2.2.1 _ _ h1 h2
    subst this; exact hnf hf
  · obtain ⟨u, hu⟩ := hH; exact hno m u hseg hu

theorem e9b_contra (hT : TilingFacts hlin h τ) {i : ℕ} (hi : i < (posL hlin).length) {m : A}
    (hok : ∀ y, OkB m y (decide (colD hlin i y)))
    (hviol : ∃ y, Viol m y (decide (colD hlin i y)))
    (hnb : ¬ WTBase (tileOf hlin τ 0 i)) : False := by
  have hm : colD hlin i m := by simpa using (hok m).1 rfl
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact (colD_zero hlin m hm).elim
    · exact h0
  rcases hT.first i hi0 hi with ⟨x, hx, hf⟩ | ⟨-, hb⟩
  · have hHx : WTHasFirst x := ⟨_, hf⟩
    have hxs : colD hlin i x := (hx x).2 ⟨hlin.1 x, hHx⟩
    have h1 : WTLe x m := le_of_not_pr hlin fun hpr => by
      have := (hok x).2 hpr; simp [hxs] at this
    have h2 : WTLe m x := ((hx m).1 hm).1
    have := hlin.2.2.1 _ _ h1 h2
    subst this
    obtain ⟨y, hy1, hy2⟩ := hviol
    have := hx y
    by_cases hc : colD hlin i y
    · simp [hc] at hy2; exact hy2 (this.1 hc).2
    · simp [hc] at hy2; exact hc (this.2 ⟨hy1, hy2⟩)
  · exact hnb hb

/-! ### The steps -/

theorem inv_step (hT : TilingFacts hlin h τ) {κ : Kind} {a0 a a' : Ann}
    (ha : a ∈ anns (els A).length (posL hlin).length h)
    (ha' : a' ∈ anns (els A).length (posL hlin).length h) (hs : Succ hlin h a a')
    {q q' : STag × A} (hinv : Inv hlin h τ j a0 q a)
    (hst : q' ∈ (nfa A κ j).step q (lbl hlin τ a')) : Inv hlin h τ j a0 q' a' := by
  obtain ⟨n, -, htags, -, -, -, hsem⟩ := hst
  obtain ⟨q1, q2⟩ := q
  obtain ⟨r1, r2⟩ := q'
  have hok := annOk_of_mem ha
  have hok' := annOk_of_mem ha'
  have hn := els_pos (A := A)
  cases n <;> simp only [Rule.tags, Prod.mk.injEq] at htags <;> obtain ⟨rfl, hlt, rfl⟩ := htags <;>
    simp only [Inv] at hinv ⊢ <;> simp only [Rule.sem] at hsem
  all_goals first | trivial | exact hinv.elim | skip
  case e1loop b | e6loop b =>
    rcases hinv with rfl | ⟨k, rfl⟩ | ⟨k, e, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt <;>
      simp [FirstCell]
  case e1hit =>
    rcases hinv with rfl | ⟨k, rfl⟩ | ⟨k, e, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt <;>
      exact colD_zero hlin _ hlt
  case e2loop b =>
    obtain ⟨k, i, e, rfl, h1, h2, e', rfl⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt
    exact ⟨k, i, e, rfl, h1, h2, _, rfl⟩
  case e2tile =>
    obtain ⟨k, i, e, rfl, h1, h2, e', rfl⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt
    exact ⟨k, i, rfl, fun hf => h1 (hf _ h2)⟩
  case e2sep | e2fin =>
    obtain ⟨k, i, rfl, hf⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt
    all_goals exact hf (colD_last hlin)
  case e3loop b =>
    obtain ⟨k, i, e, rfl, rfl, hall⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
    refine ⟨k, i, _, rfl, rfl, fun e' he' => ?_⟩
    rcases Nat.lt_or_eq_of_le he' with h' | rfl
    · exact hall e' (by omega)
    · rw [hlt] at hsem; simpa using hsem
  case e3tile =>
    obtain ⟨k, i, e, rfl, rfl, hall⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt
    refine ⟨k, i, rfl, fun d hd => ?_⟩
    have := (hall (idx d) (by have := idx_lt d; omega)).2 (by rwa [elD_idx])
    rwa [elD_idx] at this
  case e3next b =>
    obtain ⟨k, i, rfl, hf⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt
    exact colD_notFull hlin ‹_› hf
  case e4pre f bb f' =>
    obtain ⟨k, i, e, rfl, rfl, hd, hlt', hf⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
    obtain ⟨rfl, hne, hf'⟩ := hsem
    refine ⟨k, i, e + 1, rfl, rfl, hd, ?_, ?_⟩
    · have : e + 1 ≠ idx r2 := fun h0 => hne (by rw [h0, elD_idx])
      omega
    · rw [hf', Upd, carryUpTo_succ, ← hf]
      subst hlt; simp
  case e4toPost f bb =>
    obtain ⟨k, i, e, rfl, rfl, hd, hlt', hf⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
    obtain ⟨rfl, heq⟩ := hsem
    refine ⟨k, i, e + 1, rfl, rfl, hd, ?_, ?_, ?_⟩
    · rw [← heq, idx_elD ‹_›]
    · rw [← heq]; subst hlt; simp
    · rw [hf, carryUpTo_succ, heq]
      exact ⟨fun h1 => ⟨h1, fun h2 => absurd h2.2 (pr_irrefl _)⟩, fun h1 => h1.1⟩
  case e4post b f bb f' =>
    obtain ⟨k, i, e, rfl, rfl, hd, hle, hb, hf⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
    obtain ⟨rfl, hf'⟩ := hsem
    refine ⟨k, i, e + 1, rfl, rfl, hd, by omega, hb, ?_⟩
    rw [hf', Upd, carryUpTo_succ, ← hf]
    subst hlt; simp
  case e4tile b f =>
    obtain ⟨k, i, e, rfl, rfl, hd, hle, hb, hf⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt
    subst hsem
    refine ⟨k, i, rfl, hd, ?_, Or.inl rfl⟩
    rw [carryUpTo_last] at hf
    simp only [IncOf, hd, true_and]
    cases b <;> cases f <;> simp_all
  case e4nxt e bb =>
    obtain ⟨k, i, rfl, hd, he, ha⟩ := hinv
    rcases ha with rfl | ⟨e', rfl, he'⟩
    · cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
      obtain ⟨rfl, hne⟩ := hsem
      refine ⟨k, i, rfl, hd, he, Or.inr ⟨0, rfl, ?_⟩⟩
      have : idx r2 ≠ 0 := fun h0 => hne (by rw [← h0, elD_idx])
      omega
    · cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
      obtain ⟨rfl, hne⟩ := hsem
      refine ⟨k, i, rfl, hd, he, Or.inr ⟨e' + 1, rfl, ?_⟩⟩
      have : e' + 1 ≠ idx r2 := fun h0 => hne (by rw [h0, elD_idx])
      omega
  case e4hit e =>
    obtain ⟨k, i, rfl, hd, he, ha⟩ := hinv
    rcases ha with rfl | ⟨e', rfl, he'⟩
    · cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
      rw [colD_succ hlin ‹_›, hsem] at hlt
      cases e <;> simp_all
    · cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
      rw [colD_succ hlin hok'.2.1, hsem] at hlt
      cases e <;> simp_all
  case e5loop b =>
    obtain ⟨k, i, hq, ha⟩ := hinv
    subst hsem
    rcases ha with rfl | ⟨e, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt <;>
      exact ⟨k, i, hq, Or.inr ⟨_, rfl⟩⟩
  case e5hit =>
    obtain ⟨k, i, rfl, ha⟩ := hinv
    rcases ha with rfl | ⟨e, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
    exact hsem (hT.horiz k i hok.1 hok.2.1)
  case e6hit =>
    rcases hinv with rfl | ⟨k, rfl⟩ | ⟨k, e, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
    exact hsem (hT.edgeL k hok.1)
  case e7sep | e7fin =>
    obtain ⟨k, i, rfl, hne⟩ := hinv
    cases hs <;> simp [lbl, sepL, finL, begL] at hlt
    all_goals exact hne (hT.edgeR _ hok.1)
  case e8loop b =>
    rcases hinv with rfl | ⟨e, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt <;> simp
  case e8hit =>
    rcases hinv with rfl | ⟨e, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt hsem
    exact hsem hT.start
  case e9loopB b =>
    rcases hinv with rfl | ⟨i, e, rfl⟩ | ⟨i, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt <;> simp
  case e9loopT =>
    rcases hinv with rfl | ⟨i, e, rfl⟩ | ⟨i, rfl⟩ <;> cases hs <;> simp [lbl, sepL, finL, begL] at hlt <;> simp
  case e9aStart bb =>
    rcases hinv with rfl | ⟨i, e, rfl⟩ | ⟨i, rfl⟩
    · cases hs; simp [lbl] at hlt hsem
      refine ⟨0, 0, rfl, hsem.2.1, fun e' he' => ?_⟩
      obtain rfl : e' = 0 := by omega
      subst hlt; simpa using hsem.2.2
    · cases hs <;> simp [lbl] at hlt hsem
      have := elD_ne_amin ‹_› hsem.1; omega
    · cases hs <;> simp [lbl, sepL, finL] at hlt hsem
      refine ⟨_, 0, rfl, hsem.2.1, fun e' he' => ?_⟩
      obtain rfl : e' = 0 := by omega
      subst hlt; simpa using hsem.2.2
  case e9aLoop bb =>
    obtain ⟨i, e, rfl, hH, hall⟩ := hinv
    cases hs <;> simp [lbl] at hlt hsem
    obtain ⟨rfl, hb⟩ := hsem
    refine ⟨i, e + 1, rfl, hH, fun e' he' => ?_⟩
    rcases Nat.lt_or_eq_of_le he' with h' | rfl
    · exact hall e' (by omega)
    · subst hlt; simpa using hb
  case e9aHit =>
    obtain ⟨i, e, rfl, hH, hall⟩ := hinv
    cases hs <;> simp [lbl] at hlt hsem
    exact e9a_contra hlin h τ hT hok.2.1 hH (fun y => by
      have := hall (idx y) (by have := idx_lt y; omega); rwa [elD_idx] at this) hsem
  case e9bStart bb f' =>
    rcases hinv with rfl | ⟨i, e, rfl⟩ | ⟨i, rfl⟩
    · cases hs; simp [lbl] at hlt hsem
      refine ⟨0, 0, rfl, fun e' he' => ?_, ?_⟩
      · obtain rfl : e' = 0 := by omega
        subst hlt; exact hsem.2.1
      · rw [hsem.2.2]; subst hlt
        exact ⟨fun hv => ⟨0, le_rfl, hv⟩, fun ⟨e', he', hv⟩ => by obtain rfl : e' = 0 := (by omega); exact hv⟩
    · cases hs <;> simp [lbl] at hlt hsem
      have := elD_ne_amin ‹_› hsem.1; omega
    · cases hs <;> simp [lbl, sepL, finL] at hlt hsem
      refine ⟨_, 0, rfl, fun e' he' => ?_, ?_⟩
      · obtain rfl : e' = 0 := by omega
        subst hlt; exact hsem.2.1
      · rw [hsem.2.2]; subst hlt
        exact ⟨fun hv => ⟨0, le_rfl, hv⟩, fun ⟨e', he', hv⟩ => by obtain rfl : e' = 0 := (by omega); exact hv⟩
  case e9bLoop f bb f' =>
    obtain ⟨i, e, rfl, hokB, hf⟩ := hinv
    cases hs <;> simp [lbl] at hlt hsem
    obtain ⟨rfl, hb, hf'⟩ := hsem
    refine ⟨i, e + 1, rfl, fun e' he' => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le he' with h' | rfl
      · exact hokB e' (by omega)
      · subst hlt; exact hb
    · rw [hf', hf]; subst hlt
      constructor
      · rintro (⟨e', he', hv⟩ | hv)
        · exact ⟨e', by omega, hv⟩
        · exact ⟨e + 1, le_rfl, hv⟩
      · rintro ⟨e', he', hv⟩
        rcases Nat.lt_or_eq_of_le he' with h' | rfl
        · exact Or.inl ⟨e', by omega, hv⟩
        · exact Or.inr hv
  case e9bHit =>
    obtain ⟨i, e, rfl, hokB, hf⟩ := hinv
    cases hs <;> simp [lbl] at hlt hsem
    obtain ⟨e', -, hv⟩ := hf.1 trivial
    exact e9b_contra hlin h τ hT hok.2.1 (fun y => by
      have := hokB (idx y) (by have := idx_lt y; omega); rwa [elD_idx] at this) ⟨_, hv⟩ hsem
  case e10loopB b =>
    obtain ⟨k, hst, ha⟩ := hinv
    rcases ha with rfl | ⟨i, e, rfl, hacc⟩ | ⟨i, rfl, hacc⟩
    · rcases hst with ⟨rfl, rfl⟩ | ⟨k', rfl, rfl⟩
      · cases hs; exact ⟨0, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨0, 0, rfl, by simp⟩)⟩
      · cases hs; exact ⟨k' + 1, Or.inr ⟨k', rfl, rfl⟩, Or.inr (Or.inl ⟨0, 0, rfl, by simp⟩)⟩
    · cases hs <;> simp [lbl] at hlt
      exact ⟨k, hst, Or.inr (Or.inl ⟨i, _, rfl, hacc⟩)⟩
    · cases hs <;> simp [lbl, sepL, finL] at hlt
      exact ⟨k, hst, Or.inr (Or.inl ⟨i + 1, 0, rfl, fun i' hi' => hacc i' (by omega)⟩)⟩
  case e10loopT =>
    obtain ⟨k, hst, ha⟩ := hinv
    rcases ha with rfl | ⟨i, e, rfl, hacc⟩ | ⟨i, rfl, hacc⟩
    · rcases hst with ⟨rfl, rfl⟩ | ⟨k', rfl, rfl⟩ <;> cases hs <;> simp [lbl] at hlt
    · cases hs <;> simp [lbl] at hlt hsem
      refine ⟨k, hst, Or.inr (Or.inr ⟨i, rfl, fun i' hi' => ?_⟩)⟩
      rcases Nat.lt_or_eq_of_le hi' with h' | rfl
      · exact hacc i' h'
      · exact hsem
    · cases hs <;> simp [lbl, sepL, finL] at hlt
  case e10fin =>
    obtain ⟨k, hst, ha⟩ := hinv
    rcases ha with rfl | ⟨i, e, rfl, hacc⟩ | ⟨i, rfl, hacc⟩
    · rcases hst with ⟨rfl, rfl⟩ | ⟨k', rfl, rfl⟩ <;> cases hs <;> simp [lbl, finL] at hlt
    · cases hs <;> simp [lbl, finL] at hlt
    · cases hs <;> simp [lbl, sepL, finL] at hlt
      obtain ⟨i0, hi0, hacc0⟩ := hT.acc
      exact hacc i0 (by omega) hacc0
  case gs1loop b =>
    obtain ⟨k, i, e, rfl, rfl⟩ := hinv
    cases hs <;> simp [lbl] at hlt
    exact ⟨k, i, _, rfl, rfl⟩
  case gs1tile =>
    obtain ⟨k, i, e, rfl, rfl⟩ := hinv
    cases hs <;> simp [lbl] at hlt hsem
    exact ⟨k, i, rfl, hsem, Or.inl ⟨i, rfl, le_rfl⟩⟩
  case gs2loopB b =>
    obtain ⟨k, i, rfl, hq, ha⟩ := hinv
    subst hsem
    rcases ha with ⟨i', rfl, hi'⟩ | ⟨i', e, rfl, hi'⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    · exact ⟨k, i, rfl, hq, Or.inr ⟨i' + 1, 0, rfl, by omega⟩⟩
    · exact ⟨k, i, rfl, hq, Or.inr ⟨i', _, rfl, hi'⟩⟩
  case gs2loopT =>
    obtain ⟨k, i, rfl, hq, ha⟩ := hinv
    subst hsem
    rcases ha with ⟨i', rfl, hi'⟩ | ⟨i', e, rfl, hi'⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    exact ⟨k, i, rfl, hq, Or.inl ⟨i', rfl, le_of_lt hi'⟩⟩
  case gs2sep =>
    obtain ⟨k, i, rfl, hq, ha⟩ := hinv
    subst hsem
    rcases ha with ⟨i', rfl, hi'⟩ | ⟨i', e, rfl, hi'⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    exact ⟨k, i, rfl, hq, ‹_›, Or.inl rfl⟩
  case gs3loopB b =>
    obtain ⟨k, i, rfl, hq, hk, ha⟩ := hinv
    subst hsem
    rcases ha with rfl | ⟨i', e, rfl⟩ | ⟨i', rfl⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    · exact ⟨k, i, rfl, hq, hk, Or.inr (Or.inl ⟨0, 0, rfl⟩)⟩
    · exact ⟨k, i, rfl, hq, hk, Or.inr (Or.inl ⟨i', _, rfl⟩)⟩
    · exact ⟨k, i, rfl, hq, hk, Or.inr (Or.inl ⟨i' + 1, 0, rfl⟩)⟩
  case gs3loopT =>
    obtain ⟨k, i, rfl, hq, hk, ha⟩ := hinv
    subst hsem
    rcases ha with rfl | ⟨i', e, rfl⟩ | ⟨i', rfl⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    exact ⟨k, i, rfl, hq, hk, Or.inr (Or.inr ⟨i', rfl⟩)⟩
  case gsHit =>
    obtain ⟨k, i, rfl, rfl, hk, ha⟩ := hinv
    rcases ha with rfl | ⟨i', e, rfl⟩ | ⟨i', rfl⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt hsem
    exact ⟨k, i, i', rfl, rfl, hk, hsem⟩
  case ga0loop b =>
    obtain ⟨k, i, e, e', rfl, rfl⟩ := hinv
    cases hs <;> simp [lbl] at hlt
    exact ⟨k, i, e, _, rfl, rfl⟩
  case ga0hit b =>
    obtain ⟨k, i, e, e', rfl, rfl⟩ := hinv
    cases hs <;> simp [lbl] at hlt hsem
    refine ⟨k, i, e, _, rfl, rfl, ?_⟩
    rw [← hsem]; subst hlt; simp
  case ga1loop b c =>
    obtain ⟨k, i, e, e', rfl, rfl, hb⟩ := hinv
    cases hs <;> simp [lbl] at hlt
    exact ⟨k, i, e, _, rfl, rfl, hb⟩
  case ga1tile b =>
    obtain ⟨k, i, e, e', rfl, rfl, hb⟩ := hinv
    cases hs <;> simp [lbl] at hlt
    exact ⟨k, i, e, rfl, hb, Or.inl ⟨i, rfl, le_rfl⟩⟩
  case ga2loopB b c =>
    obtain ⟨k, i, e0, rfl, hb, ha⟩ := hinv
    rcases ha with ⟨i', rfl, hi'⟩ | ⟨i', e, rfl, hi'⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    · exact ⟨k, i, e0, rfl, hb, Or.inr ⟨i' + 1, 0, rfl, by omega⟩⟩
    · exact ⟨k, i, e0, rfl, hb, Or.inr ⟨i', _, rfl, hi'⟩⟩
  case ga2loopT b =>
    obtain ⟨k, i, e0, rfl, hb, ha⟩ := hinv
    rcases ha with ⟨i', rfl, hi'⟩ | ⟨i', e, rfl, hi'⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    exact ⟨k, i, e0, rfl, hb, Or.inl ⟨i', rfl, le_of_lt hi'⟩⟩
  case ga2sep b =>
    obtain ⟨k, i, e0, rfl, hb, ha⟩ := hinv
    rcases ha with ⟨i', rfl, hi'⟩ | ⟨i', e, rfl, hi'⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    exact ⟨k, i, e0, rfl, hb, ‹_›, Or.inl rfl⟩
  case ga3loopB b c =>
    obtain ⟨k, i, e0, rfl, hb, hk, ha⟩ := hinv
    rcases ha with rfl | ⟨i', e, rfl⟩ | ⟨i', rfl⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    · exact ⟨k, i, e0, rfl, hb, hk, Or.inr (Or.inl ⟨0, 0, rfl⟩)⟩
    · exact ⟨k, i, e0, rfl, hb, hk, Or.inr (Or.inl ⟨i', _, rfl⟩)⟩
    · exact ⟨k, i, e0, rfl, hb, hk, Or.inr (Or.inl ⟨i' + 1, 0, rfl⟩)⟩
  case ga3loopT b =>
    obtain ⟨k, i, e0, rfl, hb, hk, ha⟩ := hinv
    rcases ha with rfl | ⟨i', e, rfl⟩ | ⟨i', rfl⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt
    exact ⟨k, i, e0, rfl, hb, hk, Or.inr (Or.inr ⟨i', rfl⟩)⟩
  case ga3hit b =>
    obtain ⟨k, i, e0, rfl, hb, hk, ha⟩ := hinv
    rcases ha with rfl | ⟨i', e, rfl⟩ | ⟨i', rfl⟩ <;> cases hs <;>
      simp [lbl, sepL, finL] at hlt hsem
    all_goals
      refine ⟨k, i, e0, _, _, rfl, rfl, ?_⟩
      rw [← hb]; subst hlt; rw [hsem]; simp
  case ga4loop c =>
    obtain ⟨k, i, e0, i', e', rfl, rfl, hb⟩ := hinv
    cases hs <;> simp [lbl] at hlt
    exact ⟨k, i, e0, i', _, rfl, rfl, hb⟩
  case ga4tile =>
    obtain ⟨k, i, e0, i', e', rfl, rfl, hb⟩ := hinv
    cases hs <;> simp [lbl] at hlt
    exact ⟨k, i, e0, i', rfl, rfl, hb⟩

end Proof

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable (hlin : IsLinOrd (WTLe (A := A))) (h : ℕ) (τ : ℕ → WPoint A → WPoint A) (j : A)

theorem inv_init {κ : Kind} (hκ : κ ≠ .K) {a : Ann}
    (ha : a ∈ anns (els A).length (posL hlin).length h) {q0 q1 : STag × A}
    (hq0 : q0 ∈ (nfa A κ j).start) (hq1 : q1 ∈ (nfa A κ j).step q0 (lbl hlin τ a)) :
    Inv hlin h τ j a q1 a := by
  obtain ⟨n, -, htags, -, -, -, hsem⟩ := hq1
  obtain ⟨q1', q2⟩ := q0
  obtain ⟨r1, r2⟩ := q1
  obtain ⟨hin, -⟩ := hq0
  have hok := annOk_of_mem ha
  cases n <;> simp only [Rule.tags, Prod.mk.injEq] at htags <;> obtain ⟨rfl, hlt, rfl⟩ := htags <;>
    simp only [Inv] <;> simp only [Rule.sem] at hsem
  all_goals first | trivial | (cases κ <;> simp [inits] at hin hκ) | skip
  all_goals cases a <;> simp [lbl, sepL, finL, begL] at hlt hsem ⊢
  all_goals first
    | simp [FirstCell]; done
    | exact ⟨hlt, hsem⟩
    | exact hsem
    | exact elD_ne_amin hok.2.2 hsem
    | (rw [← hsem]; subst hlt; simp; done)
    | skip
  case e3start.Ls.bit | e3start.Ld.bit =>
    obtain rfl := elD_ne_amin hok.2.2 hsem.1
    refine ⟨rfl, fun e' he' => ?_⟩
    obtain rfl : e' = 0 := (by omega)
    rw [hlt] at hsem; simpa using hsem.2
  case e4sPre.Ls.bit | e4sPre.Ld.bit =>
    obtain ⟨h0, hne, hd, hf⟩ := hsem
    obtain rfl := elD_ne_amin hok.2.2 h0
    refine ⟨rfl, hd, ?_, ?_⟩
    · have : idx r2 ≠ 0 := fun h' => hne (by rw [← h', elD_idx])
      omega
    · rw [hf, Upd]; subst hlt
      constructor
      · rintro ⟨-, h1⟩ e' he' h2
        obtain rfl : e' = 0 := (by omega)
        simpa using h1 h2
      · intro h1
        exact ⟨rfl, fun h2 => by simpa using h1 0 le_rfl h2⟩
  case e4sPost.Ls.bit | e4sPost.Ld.bit =>
    obtain ⟨h0, heq, hd⟩ := hsem
    obtain rfl := elD_ne_amin hok.2.2 h0
    subst heq
    refine ⟨rfl, hd, by rw [idx_elD hok.2.2], by subst hlt; simp, fun e' he' ⟨_, hpr⟩ => ?_⟩
    obtain rfl : e' = 0 := (by omega)
    exact absurd hpr (pr_irrefl _)

end Proof

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable (hlin : IsLinOrd (WTLe (A := A))) (h : ℕ) (τ : ℕ → WPoint A → WPoint A)

/-- The invariant at the end of an accepting run of an error automaton on an infix of
the word of a tiling. -/
theorem inv_accept (hT : TilingFacts hlin h τ) {κ : Kind} (hκ : κ ≠ .K) (j : A)
    {a0 : Ann} {rest : List Ann}
    (hinf : (a0 :: rest) <:+: anns (els A).length (posL hlin).length h)
    (hacc : (a0 :: rest).map (lbl hlin τ) ∈ (nfa A κ j).accepts) :
    ∃ r ∈ (nfa A κ j).accept, Inv hlin h τ j a0 r ((a0 :: rest).getLast (by simp)) := by
  obtain ⟨q0, hq0, r, hr, hp⟩ := accepts_iff.1 hacc
  refine ⟨r, hr, inv_of_run (anns_chain hlin h).1 (Inv hlin h τ j)
    (fun a ha q0 hq0 q1 hq1 => inv_init hlin h τ j hκ ha hq0 hq1)
    (fun a0 a a' ha ha' hs q q' hinv hst => inv_step hlin h τ j hT ha ha' hs hinv hst)
    hinf hq0 hp⟩

/-- **The word of a tiling has no infix in every `L_j`.** -/
theorem no_common_infix (hT : TilingFacts hlin h τ) (f : List (LTag × A))
    (hf : f <:+: word hlin h τ) (hs : f ∈ (nfa A .Ls (amin A)).accepts)
    (hd : ∀ d, WTDig d → f ∈ (nfa A .Ld d).accepts) : False := by
  obtain ⟨seg, hseg, rfl⟩ := List.infix_map_iff.1 hf
  rcases seg with _ | ⟨a0, rest⟩
  · obtain ⟨q0, hq0, r, hr, hp⟩ := accepts_iff.1 hs
    cases hp
    obtain ⟨h1, -⟩ := hq0
    obtain ⟨h2, -⟩ := hr
    obtain ⟨q1, q2⟩ := q0
    simp only [inits, finals, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at h2
  have hmem0 : a0 ∈ anns (els A).length (posL hlin).length h := hseg.subset (by simp)
  have hmemL : (a0 :: rest).getLast (by simp) ∈ anns (els A).length (posL hlin).length h :=
    hseg.subset (List.getLast_mem _)
  obtain ⟨⟨r1, r2⟩, ⟨hr1, -⟩, hI⟩ := inv_accept hlin h τ hT (κ := .Ls) (by simp) (amin A) hseg hs
  simp only [finals, List.mem_cons, List.mem_nil_iff, or_false] at hr1
  rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Inv] at hI
  obtain ⟨k, i, i', ha0, hlast, hk, hnv⟩ := hI
  have hok0 := annOk_of_mem hmem0
  have hokL := annOk_of_mem hmemL
  rw [ha0] at hok0
  rw [hlast] at hokL
  have hagree : ∀ d, WTDig d → (colD hlin i' d ↔ colD hlin i d) := by
    intro d hdd
    obtain ⟨⟨s1, s2⟩, ⟨hs1, -⟩, hJ⟩ := inv_accept hlin h τ hT (κ := .Ld) (by simp) d hseg (hd d hdd)
    simp only [finals, List.mem_cons, List.mem_nil_iff, or_false] at hs1
    rcases hs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Inv] at hJ
    obtain ⟨k2, i2, e2, i2', hb0, hbL, hiff⟩ := hJ
    rw [ha0] at hb0
    rw [hlast] at hbL
    simp only [Ann.bit.injEq, Ann.tile.injEq] at hb0 hbL
    obtain ⟨rfl, rfl, -⟩ := hb0
    obtain ⟨-, rfl⟩ := hbL
    exact hiff
  have heq : colD hlin i' = colD hlin i := by
    funext d
    apply propext
    by_cases hdd : WTDig d
    · exact hagree d hdd
    · exact iff_of_false (fun h' => hdd (colD_isPos hlin i' d h'))
        (fun h' => hdd (colD_isPos hlin i d h'))
  have := colD_inj hlin hokL.2 hok0.2.1 heq
  subst this
  exact hnv (hT.vert k i' hk hokL.2)

end Proof
