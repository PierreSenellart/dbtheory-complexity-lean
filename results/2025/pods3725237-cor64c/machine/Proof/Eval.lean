import Proof.Csp

/-!
# Boolean solutions of the constraints simulate the evaluation of the matrix

The constraints of `allCons L toks` describe, for the reversed prefix tokens `toks` of a
quantifier-free formula, the right-to-left stack evaluation of the formula (with the stack as an
infinite sequence of truth values, `gv j p` being position `p` after `j` tokens), the value of a
variable token being read off the assignment `QBF.updates (fun _ => false) L w` by a chain of
copy constraints (`cv j i`).
-/

namespace Proof
open Problem Cslib.Logic.PL

/-! ## Stack semantics -/

def stepK (val : Bool) (k : QBF.Kind) (S : ℕ → Bool) (p : ℕ) : Bool :=
  match k with
  | .var => if p = 0 then val else S (p - 1)
  | .top => if p = 0 then true else S (p - 1)
  | .bot => if p = 0 then false else S (p - 1)
  | .not => if p = 0 then !S 0 else S p
  | .and => if p = 0 then S 0 && S 1 else S (p + 1)
  | .or => if p = 0 then S 0 || S 1 else S (p + 1)
  | .ex => S p
  | .all => S p

def runS (ρ : ℕ → Bool) (S0 : ℕ → Bool) (toks : List (QBF.Kind × ℕ)) : ℕ → Bool :=
  toks.foldl (fun S t => stepK (ρ t.2) t.1 S) S0

def consS (b : Bool) (S : ℕ → Bool) : ℕ → Bool := fun p => if p = 0 then b else S (p - 1)

theorem runS_tokens {φ : QBF ℕ} (hφ : φ.QuantifierFree) (ρ : ℕ → Bool) (S0 : ℕ → Bool) :
    runS ρ S0 φ.tokens.reverse = consS (φ.eval ρ) S0 := by
  induction φ generalizing S0 with
  | var v => rfl
  | top => rfl
  | bot => rfl
  | not φ ih =>
    simp only [runS, QBF.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [ih hφ]
    funext p
    simp only [stepK, consS, QBF.eval_not]
    split_ifs <;> simp_all
  | and φ ψ ihφ ihψ =>
    simp only [runS, QBF.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at ihφ ihψ ⊢
    rw [ihψ hφ.2, ihφ hφ.1]
    funext p
    simp only [stepK, consS, QBF.eval_and]
    split_ifs <;> simp_all
  | or φ ψ ihφ ihψ =>
    simp only [runS, QBF.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at ihφ ihψ ⊢
    rw [ihψ hφ.2, ihφ hφ.1]
    funext p
    simp only [stepK, consS]
    split_ifs <;> simp_all [QBF.eval]
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

theorem runS_take_succ (ρ S0 : ℕ → Bool) (toks : List (QBF.Kind × ℕ)) {j : ℕ}
    (hj : j < toks.length) :
    runS ρ S0 (toks.take (j + 1)) = stepK (ρ toks[j].2) toks[j].1 (runS ρ S0 (toks.take j)) := by
  simp only [runS]
  rw [← List.take_concat_get' toks j hj, List.foldl_append]
  rfl

/-! ## Constraint semantics -/

theorem opCopy_eval (a : Bool) : opCopy.eval a a = a := by cases a <;> rfl

theorem opF_eval (a b : Bool) : opF.eval a b = false := by cases a <;> cases b <;> rfl

theorem gridCon_out (nL j p : ℕ) (k : QBF.Kind) : (gridCon nL j p k).2.2.2 = gv (j + 1) p := by
  cases k <;> simp only [gridCon] <;> (try split_ifs) <;> rfl

theorem gridCon_eval (β : ℕ → Bool) (S : ℕ → Bool) (nL j p : ℕ) (k : QBF.Kind) (val : Bool)
    (hS : ∀ q ≤ p + 1, β (gv j q) = S q) (hval : β (cv j nL) = val) :
    (gridCon nL j p k).1.eval (β (gridCon nL j p k).2.1) (β (gridCon nL j p k).2.2.1) =
      stepK val k S p := by
  have h0 := hS p (by omega)
  have h1 := hS (p + 1) le_rfl
  have hm : p - 1 ≤ p + 1 := by omega
  have h2 := hS (p - 1) hm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h00 := hS 0 (by omega)
    have h01 := hS 1 (by omega)
    cases k <;>
      simp only [gridCon, stepK, ite_true, opCopy, opT, opF, opNot, opAnd, opOr, Op.eval,
        zero_add, h00, h01, hval] <;>
      (try cases S 0) <;> (try cases S 1) <;> (try cases val) <;> rfl
  · have hp' : p ≠ 0 := by omega
    cases k <;>
      simp only [gridCon, stepK, hp', ite_false, h0, h1, h2, opCopy_eval]

/-! ## Membership in `allCons` -/

section Mem
variable {L : List ℕ} {toks : List (QBF.Kind × ℕ)}

theorem mem_zipIdx_get {α : Type} (xs : List α) {j : ℕ} (hj : j < xs.length) :
    (xs[j], j) ∈ xs.zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]
  simp [hj]

theorem mem_allCons_chain0 {j : ℕ} (hj : j < toks.length) :
    ((opF, cv j 0, cv j 0, cv j 0) : Con) ∈ allCons L toks := by
  simp only [allCons, List.mem_append, List.mem_flatMap]
  exact .inl (.inl ⟨_, mem_zipIdx_get toks hj, by simp [chainCons]⟩)

theorem mem_allCons_chainStep {j i : ℕ} (hj : j < toks.length) (hi : i < L.length) :
    chainStep j toks[j].2 (L[i], i) ∈ allCons L toks := by
  simp only [allCons, List.mem_append, List.mem_flatMap]
  refine .inl (.inl ⟨_, mem_zipIdx_get toks hj, ?_⟩)
  simp only [chainCons, List.mem_cons, List.mem_map]
  exact .inr ⟨_, mem_zipIdx_get L hi, rfl⟩

theorem mem_allCons_grid {j p : ℕ} (hj : j < toks.length) (hp : p ≤ toks.length) :
    gridCon L.length j p toks[j].1 ∈ allCons L toks := by
  simp only [allCons, List.mem_append, List.mem_flatMap]
  refine .inl (.inr ⟨_, mem_zipIdx_get toks hj, ?_⟩)
  exact List.mem_map.2 ⟨p, List.mem_range.2 (by omega), rfl⟩

theorem mem_allCons_final :
    ((opF, gv toks.length 0, gv toks.length 0, gv toks.length 0) : Con) ∈ allCons L toks := by
  simp [allCons]

theorem allCons_cases {c : Con} (hc : c ∈ allCons L toks) :
    (∃ j, ∃ hj : j < toks.length, c = (opF, cv j 0, cv j 0, cv j 0)) ∨
    (∃ j, ∃ hj : j < toks.length, ∃ i, ∃ hi : i < L.length, c = chainStep j toks[j].2 (L[i], i)) ∨
    (∃ j, ∃ hj : j < toks.length, ∃ p ≤ toks.length, c = gridCon L.length j p toks[j].1) ∨
    c = (opF, gv toks.length 0, gv toks.length 0, gv toks.length 0) := by
  simp only [allCons, List.mem_append, List.mem_flatMap, List.mem_singleton] at hc
  rcases hc with (⟨q, hq, hc⟩ | ⟨q, hq, hc⟩) | rfl
  · obtain ⟨hj, hqe⟩ := List.mem_zipIdx' (x := q.1) (i := q.2) hq
    simp only [chainCons, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨r, hr, rfl⟩
    · exact .inl ⟨q.2, hj, rfl⟩
    · obtain ⟨hi, hre⟩ := List.mem_zipIdx' (x := r.1) (i := r.2) hr
      refine .inr (.inl ⟨q.2, hj, r.2, hi, ?_⟩)
      rw [← hqe, ← hre]
  · obtain ⟨hj, hqe⟩ := List.mem_zipIdx' (x := q.1) (i := q.2) hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    refine .inr (.inr (.inl ⟨q.2, hj, p, by simp at hp; omega, ?_⟩))
    rw [← hqe]
  · exact .inr (.inr (.inr rfl))

end Mem

/-! ## The update chains -/

theorem updates_single (σ : ℕ → Bool) (x : ℕ) (b : Bool) :
    QBF.updates σ [x] [b] = Function.update σ x b := rfl

theorem updates_take_succ (σ : ℕ → Bool) (L : List ℕ) (w : List Bool) {i : ℕ}
    (hi : i < L.length) (hw : i < w.length) (v : ℕ) :
    QBF.updates σ (L.take (i + 1)) (w.take (i + 1)) v =
      if L[i] = v then w[i] else QBF.updates σ (L.take i) (w.take i) v := by
  rw [← List.take_concat_get' L i hi, ← List.take_concat_get' w i hw,
    QBF.updates_append (by simp; omega), updates_single]
  by_cases h : L[i] = v
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne (Ne.symm h)]

theorem chain_val {L : List ℕ} {toks : List (QBF.Kind × ℕ)} (β : ℕ → Bool)
    (hβ : ∀ c ∈ allCons L toks, β c.2.2.2 = c.1.eval (β c.2.1) (β c.2.2.1))
    (w : List Bool) (hw : w.length = L.length) (hwb : ∀ i < L.length, β (bv i) = w.getD i false)
    {j : ℕ} (hj : j < toks.length) :
    ∀ i ≤ L.length, β (cv j i) = QBF.updates (fun _ => false) (L.take i) (w.take i) toks[j].2 := by
  intro i hi
  induction i with
  | zero =>
    have := hβ _ (mem_allCons_chain0 (L := L) hj)
    simp only [opF_eval] at this
    exact this
  | succ i ih =>
    have := hβ _ (mem_allCons_chainStep (L := L) hj (show i < L.length by omega))
    simp only [chainStep] at this
    rw [this, updates_take_succ _ _ _ (by omega) (by omega)]
    by_cases h : L[i] = toks[j].2
    · simp only [h, ite_true, opCopy_eval]
      rw [hwb i (by omega), List.getD_eq_getElem]
    · simp only [h, ite_false, opCopy_eval]
      exact ih (by omega)

/-! ## The equivalence -/

theorem take_eq_of_getD {w1 w : List Bool} {n1 : ℕ} (hw1 : w1.length = n1) (hn : n1 ≤ w.length)
    (h : ∀ i < n1, w.getD i false = w1.getD i false) : w.take n1 = w1 := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  have := h i (by omega)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h2] at this
  simpa using this

theorem csp_iff {L : List ℕ} {φ : QBF ℕ} (hφ : φ.QuantifierFree) {n1 : ℕ} {w1 : List Bool}
    (hw1 : w1.length = n1) (hn1 : n1 ≤ L.length) :
    (∃ β : ℕ → Bool,
      (∀ c ∈ allCons L φ.tokens.reverse, β c.2.2.2 = c.1.eval (β c.2.1) (β c.2.2.1)) ∧
      ∀ i < n1, β (bv i) = w1.getD i false) ↔
    ∃ w2 : List Bool, w2.length = L.length - n1 ∧
      φ.eval (QBF.updates (fun _ => false) L (w1 ++ w2)) = false := by
  set toks := φ.tokens.reverse with htoks
  constructor
  · rintro ⟨β, hβ, hσ⟩
    let w := (List.range L.length).map fun i => β (bv i)
    have hw : w.length = L.length := by simp [w]
    have hwb : ∀ i < L.length, β (bv i) = w.getD i false := by
      intro i hi
      simp [w, List.getD_eq_getElem?_getD, hi]
    have htake : w.take n1 = w1 := take_eq_of_getD hw1 (by omega) fun i hi => by
      rw [← hwb i (by omega), hσ i hi]
    refine ⟨w.drop n1, by simp [hw], ?_⟩
    rw [← htake, List.take_append_drop]
    set ρ := QBF.updates (fun _ => false) L w
    let S0 : ℕ → Bool := fun p => β (gv 0 p)
    have hagree : ∀ j ≤ toks.length, ∀ p, p + j ≤ toks.length →
        β (gv j p) = runS ρ S0 (toks.take j) p := by
      intro j
      induction j with
      | zero => intro _ p _; rfl
      | succ j ih =>
        intro hj p hp
        have hc := hβ _ (mem_allCons_grid (L := L) (show j < toks.length by omega)
          (show p ≤ toks.length by omega))
        rw [runS_take_succ _ _ _ (by omega)]
        have hval : β (cv j L.length) = ρ toks[j].2 := by
          rw [chain_val β hβ w hw hwb (by omega) _ le_rfl, List.take_length, ← hw,
            List.take_length]
        rw [← gridCon_eval β _ L.length j p _ _ (fun q hq => ih (by omega) q (by omega)) hval]
        rw [gridCon_out] at hc
        exact hc
    have hfin := hβ _ (mem_allCons_final (L := L) (toks := toks))
    rw [opF_eval, hagree _ le_rfl 0 (by omega), List.take_length, htoks,
      runS_tokens hφ] at hfin
    simpa [consS] using hfin
  · rintro ⟨w2, hw2, heval⟩
    set w := w1 ++ w2 with hwdef
    have hw : w.length = L.length := by simp [w, hw1, hw2]; omega
    set ρ := QBF.updates (fun _ => false) L w
    let β : ℕ → Bool := fun v =>
      if (Nat.unpair (v / 2)).1 = 0 then w.getD (Nat.unpair (Nat.unpair (v / 2)).2).1 false
      else if (Nat.unpair (v / 2)).1 = 1 then
        QBF.updates (fun _ => false) (L.take (Nat.unpair (Nat.unpair (v / 2)).2).2)
          (w.take (Nat.unpair (Nat.unpair (v / 2)).2).2)
          (toks.getD (Nat.unpair (Nat.unpair (v / 2)).2).1 (.var, 0)).2
      else if (Nat.unpair (v / 2)).1 = 2 then
        runS ρ (fun _ => false) (toks.take (Nat.unpair (Nat.unpair (v / 2)).2).1)
          (Nat.unpair (Nat.unpair (v / 2)).2).2
      else false
    have hbv : ∀ i, β (bv i) = w.getD i false := by
      intro i; simp [β, bv, vid_div]
    have hcv : ∀ j i, β (cv j i) =
        QBF.updates (fun _ => false) (L.take i) (w.take i) (toks.getD j (.var, 0)).2 := by
      intro j i; simp [β, cv, vid_div]
    have hgv : ∀ j p, β (gv j p) = runS ρ (fun _ => false) (toks.take j) p := by
      intro j p; simp [β, gv, vid_div]
    refine ⟨β, fun c hc => ?_, fun i hi => ?_⟩
    · rcases allCons_cases hc with ⟨j, hj, rfl⟩ | ⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, p, hp, rfl⟩ | rfl
      · simp only [hcv, opF_eval, List.take_zero]
        rfl
      · simp only [chainStep, hcv, List.getD_eq_getElem _ _ hj]
        rw [updates_take_succ _ _ _ hi (by omega)]
        by_cases h : L[i] = toks[j].2
        · simp only [h, ite_true, opCopy_eval, hbv, List.getD_eq_getElem _ _ (show i < w.length by omega)]
        · simp only [h, ite_false, opCopy_eval, hcv, List.getD_eq_getElem _ _ hj]
      · rw [gridCon_eval β (runS ρ (fun _ => false) (toks.take j)) L.length j p _ (ρ toks[j].2)
          (fun q _ => hgv j q) (by rw [hcv, List.getD_eq_getElem _ _ hj, List.take_length, ← hw,
            List.take_length])]
        rw [gridCon_out, hgv, runS_take_succ _ _ _ hj]
      · rw [hgv, opF_eval, List.take_length, htoks, runS_tokens hφ]
        simpa [consS] using heval
    · rw [hbv, hwdef, List.getD_append _ _ _ _ (by omega)]

end Proof
