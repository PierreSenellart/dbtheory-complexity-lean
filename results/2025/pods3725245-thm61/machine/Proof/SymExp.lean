import Proof.SymDefs

/-!
# The expansion of a symbolic gadget: facts, walks and their decomposition
-/

namespace Res

namespace MG

variable (G : MG) (σ : ℕ → List ℕ)

/-- The facts at positions `s, …, s + n - 1` of the path of edge `e`. -/
def seg (e s n : ℕ) : List Problem.Fact := (List.range' s n).map (G.rfact σ e)

theorem rf_eq_seg (e : ℕ) : G.rf σ e = G.seg σ e 0 (G.m σ e) := by
  simp [rf, seg, List.range_eq_range']

theorem seg_succ (e s n : ℕ) : G.seg σ e s (n + 1) = G.rfact σ e s :: G.seg σ e (s + 1) n := by
  simp [seg, List.range'_succ]

theorem mem_seg {e s n : ℕ} {f : Problem.Fact} :
    f ∈ G.seg σ e s n ↔ ∃ j, s ≤ j ∧ j < s + n ∧ f = G.rfact σ e j := by
  simp only [seg, List.mem_map, List.mem_range']
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨s + i, by omega, by omega, by simp⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j, ⟨j - s, by omega, by simp; omega⟩, rfl⟩

theorem mem_rf {e : ℕ} {f : Problem.Fact} :
    f ∈ G.rf σ e ↔ ∃ j, j < G.m σ e ∧ f = G.rfact σ e j := by
  rw [rf_eq_seg, mem_seg]
  constructor
  · rintro ⟨j, -, h, rfl⟩; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, h, rfl⟩; exact ⟨j, by omega, by omega, rfl⟩

theorem mem_RD {f : Problem.Fact} :
    f ∈ G.RD σ ↔ ∃ e, e < G.E ∧ ∃ j, j < G.m σ e ∧ f = G.rfact σ e j := by
  simp only [RD, List.mem_flatMap, List.mem_range, mem_rf]

theorem lbl_seg (e s n : ℕ) (h : s + n ≤ G.m σ e) :
    lbl (G.seg σ e s n) = ((G.word σ e).drop s).take n := by
  apply List.ext_getElem
  · simp [seg, m] at h ⊢; omega
  · intro i h1 h2
    simp only [lbl, seg, List.length_map, List.length_range'] at h1
    simp only [lbl, seg, List.getElem_map, List.getElem_range', rfact, List.getElem_take,
      List.getElem_drop]
    rw [List.getD_eq_getElem]
    · simp
    · simp [m] at h; omega

theorem lbl_rf (e : ℕ) : lbl (G.rf σ e) = G.word σ e := by
  rw [rf_eq_seg, lbl_seg _ _ _ _ _ (by simp)]
  simp [m]

theorem lbl_flatMap_rf (P : List ℕ) : lbl (P.flatMap (G.rf σ)) = P.flatMap (G.word σ) := by
  induction P with
  | nil => simp
  | cons e P ih => simp [ih, lbl_rf]

theorem flatMap_word (P : List ℕ) : P.flatMap (G.word σ) = (G.seqOf P).flatMap σ := by
  simp only [seqOf, List.flatMap_assoc]
  rfl

/-! ### Nodes -/

theorem node_zero (e : ℕ) : G.node σ e 0 = 2 * G.src e := by simp [node]

theorem node_m (e : ℕ) (h : 0 < G.m σ e) : G.node σ e (G.m σ e) = 2 * G.dst e := by
  simp [node]; omega

theorem node_int (e j : ℕ) (h1 : 0 < j) (h2 : j < G.m σ e) :
    G.node σ e j = 2 * Nat.pair e j + 1 := by
  simp only [node]
  rw [if_neg (by omega), if_neg (by omega)]

theorem rfact_cons (e j : ℕ) (h : j + 1 < G.m σ e) :
    (G.rfact σ e j).2.2 = (G.rfact σ e (j + 1)).1 := rfl

/-- Consecutive real facts. -/
theorem rfact_step {e e' j j' : ℕ} (hj : j < G.m σ e) (hj' : j' < G.m σ e')
    (h : (G.rfact σ e j).2.2 = (G.rfact σ e' j').1) :
    (j + 1 < G.m σ e ∧ e' = e ∧ j' = j + 1) ∨ (j + 1 = G.m σ e ∧ j' = 0 ∧ G.src e' = G.dst e) := by
  simp only [rfact] at h
  by_cases hj1 : j + 1 < G.m σ e
  · rw [node_int _ _ _ _ (by omega) hj1] at h
    rcases Nat.eq_zero_or_pos j' with rfl | hj'0
    · rw [node_zero] at h; omega
    · rw [node_int _ _ _ _ hj'0 hj'] at h
      have := Nat.pair_eq_pair.1 (by omega : Nat.pair e (j + 1) = Nat.pair e' j')
      exact Or.inl ⟨hj1, this.1.symm, this.2.symm⟩
  · have hm : j + 1 = G.m σ e := by omega
    rw [hm, node_m _ _ _ (by omega)] at h
    rcases Nat.eq_zero_or_pos j' with rfl | hj'0
    · rw [node_zero] at h
      exact Or.inr ⟨hm, rfl, by omega⟩
    · rw [node_int _ _ _ _ hj'0 hj'] at h; omega

theorem isW_seg (e s n : ℕ) (h : s + n ≤ G.m σ e) : IsW (G.seg σ e s n) := by
  induction n generalizing s with
  | zero => simp [seg]
  | succ n ih =>
    rw [seg_succ, isW_cons_iff]
    refine ⟨fun g hg => ?_, ih (s + 1) (by omega)⟩
    cases n with
    | zero => simp [seg] at hg
    | succ n =>
      rw [seg_succ] at hg
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
      subst hg
      exact rfact_cons _ _ _ _ (by omega)

theorem isW_rf (e : ℕ) : IsW (G.rf σ e) := by
  rw [rf_eq_seg]; exact G.isW_seg σ e 0 _ (by simp)

theorem rf_ne_nil {e : ℕ} (h : 0 < G.m σ e) : G.rf σ e ≠ [] := by
  simp [rf]; omega

theorem rf_head {e : ℕ} (h : 0 < G.m σ e) : (G.rf σ e).head? = some (G.rfact σ e 0) := by
  rw [rf_eq_seg]
  obtain ⟨k, hk⟩ : ∃ k, G.m σ e = k + 1 := ⟨G.m σ e - 1, by omega⟩
  rw [hk, seg_succ]; rfl

theorem rf_last {e : ℕ} (h : 0 < G.m σ e) :
    (G.rf σ e).getLast? = some (G.rfact σ e (G.m σ e - 1)) := by
  simp only [rf, List.getLast?_eq_getElem?, List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- A consecutive macro walk expands to a walk. -/
theorem isW_flatMap (hpos : ∀ e < G.E, 0 < G.m σ e) :
    ∀ P : List ℕ, G.consec P = true → (∀ e ∈ P, e < G.E) → IsW (P.flatMap (G.rf σ))
  | [] => fun _ _ => trivial
  | [e] => fun _ _ => by simpa using G.isW_rf σ e
  | e :: f :: P => fun hc hE => by
    simp only [consec, Bool.and_eq_true, beq_iff_eq] at hc
    have ih := isW_flatMap hpos (f :: P) hc.2 (fun x hx => hE x (by simp [hx]))
    rw [List.flatMap_cons, isW_append]
    refine ⟨G.isW_rf σ e, ih, ?_⟩
    intro x hx y hy
    have he := hpos e (hE e (by simp))
    have hf := hpos f (hE f (by simp))
    rw [rf_last _ _ he] at hx
    rw [List.flatMap_cons, List.head?_append, rf_head _ _ hf] at hy
    simp only [Option.mem_def, Option.some.injEq, Option.some_or] at hx hy
    subst hx; subst hy
    simp only [rfact]
    rw [show G.m σ e - 1 + 1 = G.m σ e by omega, node_m _ _ _ he, node_zero, hc.1]

/-- **Decomposition of real walks** along macro walks. -/
theorem decomp (hpos : ∀ e < G.E, 0 < G.m σ e) :
    ∀ W : List Problem.Fact, W ≠ [] → IsW W → (∀ f ∈ W, f ∈ G.RD σ) →
    (∃ e s n, e < G.E ∧ 0 < n ∧ s + n ≤ G.m σ e ∧ W = G.seg σ e s n) ∨
    (∃ e0 mid er s t, G.consec (e0 :: (mid ++ [er])) = true ∧
      (∀ e ∈ e0 :: (mid ++ [er]), e < G.E) ∧ s < G.m σ e0 ∧ 0 < t ∧ t ≤ G.m σ er ∧
      W = G.seg σ e0 s (G.m σ e0 - s) ++ mid.flatMap (G.rf σ) ++ G.seg σ er 0 t)
  | [] => fun h => absurd rfl h
  | f :: W' => fun _ hW hsub => by
    obtain ⟨e, he, j, hj, rfl⟩ := (G.mem_RD σ).1 (hsub f (List.mem_cons_self ..))
    rcases W' with _ | ⟨g, W''⟩
    · left
      exact ⟨e, j, 1, he, by omega, by omega, by simp [seg]⟩
    have ih := decomp hpos (g :: W'') (by simp) hW.tail (fun x hx => hsub x (by simp [hx]))
    have hstep : (G.rfact σ e j).2.2 = g.1 := hW.1
    rcases ih with ⟨e', s', n', he', hn', hsn', hW'⟩ | ⟨e0, mid, er, s', t, hc, hE, hs', ht, htm, hW'⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
      rw [seg_succ] at hW'
      simp only [List.cons.injEq] at hW'
      obtain ⟨rfl, rfl⟩ := hW'
      rcases G.rfact_step σ hj (by omega) hstep with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · subst e' s'
        left
        exact ⟨e, j, k + 2, he, by omega, by omega, by rw [seg_succ, seg_succ]⟩
      · subst s'
        right
        refine ⟨e, [], e', j, k + 1, ?_, ?_, hj, by omega, by omega, ?_⟩
        · simp [consec, h3]
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [show G.m σ e - j = 0 + 1 by omega, seg_succ, seg_succ]
          simp [seg]
    · have hm0 : 0 < G.m σ e0 - s' := by omega
      obtain ⟨k, hk⟩ : ∃ k, G.m σ e0 - s' = k + 1 := ⟨G.m σ e0 - s' - 1, by omega⟩
      have hW'' := hW'
      rw [hk, seg_succ] at hW''
      simp only [List.cons_append, List.cons.injEq] at hW''
      obtain ⟨rfl, -⟩ := hW''
      rcases G.rfact_step σ hj (by omega) hstep with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · subst e0 s'
        right
        refine ⟨e, mid, er, j, t, hc, hE, hj, ht, htm, ?_⟩
        rw [hW', show G.m σ e - j = (G.m σ e - (j + 1)) + 1 by omega, seg_succ]
        rfl
      · subst s'
        right
        refine ⟨e, e0 :: mid, er, j, t, ?_, ?_, hj, ht, htm, ?_⟩
        · simp only [List.cons_append, consec, h3, beq_self_eq_true, Bool.true_and]
          simpa using hc
        · intro x hx
          simp only [List.cons_append, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact he
          · exact hE x (by simpa using hx)
        · rw [hW', show G.m σ e - j = 0 + 1 by omega, seg_succ, List.flatMap_cons, rf_eq_seg]
          simp [seg]

/-- Real facts of distinct edges, or at distinct positions, are distinct. -/
theorem rfact_inj (hnp : ∀ e < G.E, ∀ e' < G.E, G.src e = G.src e' → G.dst e = G.dst e' → e = e')
    {e e' j j' : ℕ} (he : e < G.E) (he' : e' < G.E) (hj : j < G.m σ e) (hj' : j' < G.m σ e')
    (h : G.rfact σ e j = G.rfact σ e' j') : e = e' ∧ j = j' := by
  have hh := congrArg (fun f => f.2.2) h
  have ht := congrArg (fun f => f.1) h
  simp only [rfact] at hh ht
  by_cases h1 : j + 1 < G.m σ e
  · rw [node_int _ _ _ _ (by omega) h1] at hh
    by_cases h1' : j' + 1 < G.m σ e'
    · rw [node_int _ _ _ _ (by omega) h1'] at hh
      have := Nat.pair_eq_pair.1 (by omega : Nat.pair e (j + 1) = Nat.pair e' (j' + 1))
      exact ⟨this.1, by omega⟩
    · rw [show j' + 1 = G.m σ e' by omega, node_m _ _ _ (by omega)] at hh; omega
  · rw [show j + 1 = G.m σ e by omega, node_m _ _ _ (by omega)] at hh
    by_cases h1' : j' + 1 < G.m σ e'
    · rw [node_int _ _ _ _ (by omega) h1'] at hh; omega
    rw [show j' + 1 = G.m σ e' by omega, node_m _ _ _ (by omega)] at hh
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [node_zero] at ht
      rcases Nat.eq_zero_or_pos j' with rfl | hj0'
      · rw [node_zero] at ht
        exact ⟨hnp e he e' he' (by omega) (by omega), rfl⟩
      · rw [node_int _ _ _ _ hj0' hj'] at ht; omega
    · rw [node_int _ _ _ _ hj0 hj] at ht
      rcases Nat.eq_zero_or_pos j' with rfl | hj0'
      · rw [node_zero] at ht; omega
      · rw [node_int _ _ _ _ hj0' hj'] at ht
        have := Nat.pair_eq_pair.1 (by omega : Nat.pair e j = Nat.pair e' j')
        exact this

end MG

end Res
