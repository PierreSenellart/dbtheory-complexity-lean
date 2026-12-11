import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF
import CslibFrontier.Logics.Propositional.QBF.Assignment

/-! # The counter and the values of the quantifier prefix -/

namespace Proof.Hard
open Cslib Cslib.Logic.PL

/-! ### The binary counter (least significant bit first) -/

theorem getD_increment : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (BitString.increment w).getD i false = (w.getD i false ^^ (w.take i).all id)
  | [], _, h => by simp at h
  | false :: w, 0, _ => rfl
  | false :: w, i + 1, _ => by simp [BitString.increment]
  | true :: w, 0, _ => rfl
  | true :: w, i + 1, h => by
    simp only [BitString.increment, List.getD_cons_succ, List.take_succ_cons, List.all_cons, id_eq,
      Bool.true_and]
    exact getD_increment w i (by simpa using h)

theorem drop_increment : ∀ (w : List Bool) (i : ℕ), (∃ j < i, w.getD j false = false) →
    (BitString.increment w).drop i = w.drop i
  | [], _, _ => rfl
  | false :: w, 0, ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | false :: w, i + 1, _ => by simp [BitString.increment]
  | true :: w, 0, ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | true :: w, i + 1, ⟨j, hj, hw⟩ => by
    simp only [BitString.increment, List.drop_succ_cons]
    rcases j with _ | j
    · simp at hw
    · exact drop_increment w i ⟨j, by omega, by simpa using hw⟩

/-- The word of the counter at time `t` (meaningful for `t ≥ 1`). -/
def wd (N : ℕ) (t : ℤ) : List Bool := BitString.increment^[(t - 1).toNat] (List.replicate N false)

theorem length_wd (N : ℕ) (t : ℤ) : (wd N t).length = N := by simp [wd]

theorem wd_succ (N : ℕ) {t : ℤ} (ht : 1 ≤ t) : wd N (t + 1) = BitString.increment (wd N t) := by
  unfold wd
  rw [show (t + 1 - 1).toNat = (t - 1).toNat + 1 by omega, Function.iterate_succ_apply']

theorem wd_one (N : ℕ) : wd N 1 = List.replicate N false := by simp [wd]

theorem wd_top (N : ℕ) : wd N (2 ^ N) = List.replicate N true := by
  unfold wd
  have h1 : ((2 : ℤ) ^ N - 1).toNat = 2 ^ N - 1 := by
    have : (1 : ℤ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    zify [Nat.one_le_two_pow]; push_cast; omega
  rw [h1]
  obtain ⟨hv, hl⟩ := BitString.iterate_increment N (2 ^ N - 1) (by have := Nat.one_le_two_pow (n := N); omega)
  apply BitString.lsbValue_injective (by simp [hl])
  rw [hv]
  have := BitString.lsbValue_replicate_true N
  omega

/-! ### Quantifier prefixes -/

/-- Quantifiers: `true` for `∃`. -/
def quant : List (ℕ × Bool) → QBF ℕ → QBF ℕ
  | [], φ => φ
  | (v, true) :: r, φ => .ex v (quant r φ)
  | (v, false) :: r, φ => .all v (quant r φ)

def qlist (ps : List (ℕ × ℕ)) : List (ℕ × Bool) := ps.flatMap fun p => [(p.1, true), (p.2, false)]

theorem rounds_eq_quant (ps : List (ℕ × ℕ)) (φ : QBF ℕ) : QBF.rounds ps φ = quant (qlist ps) φ := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [QBF.rounds, List.foldr_cons, qlist, List.flatMap_cons, List.cons_append,
      List.nil_append, quant] at ih ⊢
    rw [ih]

theorem map_fst_qlist (ps : List (ℕ × ℕ)) : (qlist ps).map Prod.fst = QBF.roundVars ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [qlist, QBF.roundVars] at ih ⊢; exact ih

theorem length_qlist (ps : List (ℕ × ℕ)) : (qlist ps).length = 2 * ps.length := by
  rw [← List.length_map (f := Prod.fst), map_fst_qlist, QBF.length_roundVars]

theorem snd_qlist (ps : List (ℕ × ℕ)) (j : ℕ) (hj : j < (qlist ps).length) :
    ((qlist ps).getD j (0, true)).2 = decide (j % 2 = 0) := by
  induction ps generalizing j with
  | nil => simp [qlist] at hj
  | cons p ps ih =>
    simp only [qlist, List.flatMap_cons, List.cons_append, List.nil_append] at hj ⊢
    rcases j with _ | _ | j
    · rfl
    · rfl
    · simp only [List.getD_cons_succ]
      have := ih j (by simp [qlist] at hj ⊢; omega)
      simp only [qlist] at this
      rw [this]
      simp only [decide_eq_decide]
      omega

/-- The value at a node of depth `N - d` of the tree of assignments, the bits added so far in `u`
(most recent first), from the leaf values `leaf` on complete words. -/
def V (ql : List (ℕ × Bool)) (leaf : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, u => leaf u
  | d + 1, u =>
    if (ql.getD (ql.length - d - 1) (0, true)).2 then V ql leaf d (false :: u) || V ql leaf d (true :: u)
    else V ql leaf d (false :: u) && V ql leaf d (true :: u)

theorem updates_append_single {σ : ℕ → Bool} : ∀ (vs : List ℕ) (bs : List Bool), vs.length = bs.length →
    ∀ (v : ℕ) (b : Bool), QBF.updates σ (vs ++ [v]) (bs ++ [b]) = Function.update (QBF.updates σ vs bs) v b
  | [], [], _, v, b => rfl
  | v0 :: vs, b0 :: bs, h, v, b => by
    simp only [List.cons_append, QBF.updates]
    exact updates_append_single vs bs (by simpa using h) v b

theorem eval_quant (ql : List (ℕ × Bool)) (φ : QBF ℕ) (σ : ℕ → Bool) :
    ∀ d u, d ≤ ql.length → u.length = ql.length - d →
      (quant (ql.drop (ql.length - d)) φ).eval
          (QBF.updates σ ((ql.take (ql.length - d)).map Prod.fst) u.reverse) =
        V ql (fun w => φ.eval (QBF.updates σ (ql.map Prod.fst) w.reverse)) d u := by
  intro d
  induction d with
  | zero =>
    intro u _ hu
    simp only [Nat.sub_zero, List.drop_length, quant, List.take_length, V]
  | succ d ih =>
    intro u hd hu
    obtain ⟨n, hn⟩ : ∃ n, ql.length - d = n + 1 := ⟨ql.length - d - 1, by omega⟩
    have hn' : ql.length - (d + 1) = n := by omega
    have hlt : n < ql.length := by omega
    have hg : ql.getD (ql.length - d - 1) (0, true) = ql[n] := by
      rw [List.getD_eq_getElem _ _ (by omega)]; congr 1
    rw [hn'] at hu ⊢
    rw [hn] at ih
    have hsplit : ql.drop n = ql[n] :: ql.drop (n + 1) := List.drop_eq_getElem_cons hlt
    have htake : ql.take (n + 1) = ql.take n ++ [ql[n]] := List.take_succ_eq_append_getElem hlt
    have hupd : ∀ x : Bool, Function.update
        (QBF.updates σ ((ql.take n).map Prod.fst) u.reverse) ql[n].1 x =
        QBF.updates σ ((ql.take (n + 1)).map Prod.fst) (x :: u).reverse := by
      intro x
      rw [htake, List.map_append, List.reverse_cons, List.map_cons, List.map_nil]
      rw [updates_append_single _ _ (by simp [hu]; omega)]
    have ih' := fun x : Bool => ih (x :: u) (by omega) (by simp [hu])
    rw [hsplit, V, hg]
    rcases hq : ql[n] with ⟨v, b⟩
    rw [hq] at hupd
    cases b
    · simp only [quant, QBF.eval_all, Bool.false_eq_true, if_false]
      rw [hupd false, hupd true, ih' false, ih' true]
    · simp only [quant, QBF.eval_ex, if_true]
      rw [hupd false, hupd true, ih' false, ih' true]

theorem eval_quant_top (ql : List (ℕ × Bool)) (φ : QBF ℕ) (σ : ℕ → Bool) :
    (quant ql φ).eval σ = V ql (fun w => φ.eval (QBF.updates σ (ql.map Prod.fst) w.reverse))
      ql.length [] := by
  have := eval_quant ql φ σ ql.length [] le_rfl (by simp)
  simpa [QBF.updates] using this

/-- The value of a variable after updates is its value at its last occurrence. -/
theorem updates_last {σ : ℕ → Bool} : ∀ (vs : List ℕ) (bs : List Bool), vs.length = bs.length →
    ∀ j < vs.length, ∀ v, vs.getD j 0 = v → v ∉ vs.drop (j + 1) →
      QBF.updates σ vs bs v = bs.getD j false
  | [], [], _, j, hj, _, _, _ => by simp at hj
  | v0 :: vs, b0 :: bs, h, 0, _, v, hv, hn => by
    simp only [List.getD_cons_zero] at hv
    subst hv
    simp only [QBF.updates, List.getD_cons_zero]
    rw [QBF.updates_of_notMem (by simpa using hn)]
    simp
  | v0 :: vs, b0 :: bs, h, j + 1, hj, v, hv, hn => by
    simp only [QBF.updates, List.getD_cons_succ]
    exact updates_last vs bs (by simpa using h) j (by simpa using hj) v (by simpa using hv)
      (by simpa using hn)

end Proof.Hard
