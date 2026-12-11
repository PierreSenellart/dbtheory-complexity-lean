import Proof.Core

/-!
# Correctness of the core construction

`core_holds_iff`: the frame `coreFrame e adj` holds iff the graph `adj` is 3-colorable.

* From a coloring `c` (Lemma 13 of the paper, "if" direction): the transaction of `v` is
  shifted by `c v`, i.e. `s (v, p) = idx p + c v`, and the serial order sorts the
  transactions by color.
* From a schedule (Lemma 13, "only if" direction, and Proposition 11): the offset
  `s (v, p) - idx p` of an operation is between `0` and `2` and is nondecreasing along each
  transaction; along a conflict it strictly increases in the direction of the serial order.
  A path of three edges in the orientation given by the serial order would therefore need
  four distinct offsets (using the three blocks in turn), so the orientation has no such
  path, and coloring each vertex by the length of the longest path ending at it is proper.
-/

namespace SchedProof

open Spec Classical

variable {V : Type} {n : ℕ} {e : V ≃ Fin n} {adj : V → V → Prop}

theorem idx_block (k : Fin 3) (a b : V) :
    (k : ℕ) * (n * n) ≤ idx e (k, a, b) ∧ idx e (k, a, b) < (k : ℕ) * (n * n) + n * n := by
  have := inner_lt (e := e) a b
  unfold idx
  constructor <;> simp only <;> omega

theorem core_holds_of_coloring (c : V → Fin 3) (hc : ∀ x y, adj x y → c x ≠ c y) :
    (coreFrame e adj).Holds := by
  have hnl : ∀ a, ¬adj a a := fun a h => hc a a h rfl
  let B : V → ℕ := fun v => (c v : ℕ) * n + e v
  let s : V × Slot V → ℕ := fun x => idx e x.2 + c x.1
  let s' : V × Slot V → ℕ := fun x => B x.1 * (3 * (n * n)) + idx e x.2
  have hconf : ∀ x y, (coreFrame e adj).Conflict x y → x.2 = y.2 ∧ x.1 ≠ y.1 ∧ c x.1 ≠ c y.1 := by
    rintro ⟨u, k, a, b⟩ ⟨v, q⟩ ⟨-, -, hne, hobj, -⟩
    obtain ⟨rfl, hadj, hu, hv⟩ := obj_conflict hnl hobj hne
    refine ⟨rfl, hne, ?_⟩
    simp only at hu hv hadj hne ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · exact hc _ _ hadj
    · exact (hc _ _ hadj).symm
    · exact absurd rfl hne
  have hB : ∀ u v, B u < B v ↔ (c u : ℕ) < c v ∨ ((c u : ℕ) = c v ∧ (e u : ℕ) < e v) :=
    fun u v => lex_lt (e u).2 (e v).2
  have hBne : ∀ u v, u ≠ v → B u ≠ B v := by
    intro u v huv h
    have := (lex_eq (e u).2 (e v).2).1 h
    exact huv (e.injective (Fin.ext this.2))
  have hs' : ∀ x y, s' x < s' y ↔ B x.1 < B y.1 ∨ (B x.1 = B y.1 ∧ idx e x.2 < idx e y.2) :=
    fun x y => lex_lt (idx_lt _) (idx_lt _)
  have hs'ne : ∀ x y : V × Slot V, x.1 ≠ y.1 → (s' x < s' y ↔ B x.1 < B y.1) := by
    intro x y hxy
    rw [hs']
    have := hBne _ _ hxy
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h this
    · exact Or.inl
  have hs's : ∀ x y : V × Slot V, x.1 ≠ y.1 → c x.1 ≠ c y.1 →
      (s' x < s' y ↔ (c x.1 : ℕ) < c y.1) := by
    intro x y hxy hcxy
    rw [hs'ne x y hxy, hB]
    have : (c x.1 : ℕ) ≠ c y.1 := fun h => hcxy (Fin.ext h)
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h this
    · exact Or.inl
  refine ⟨?_, s, ⟨?_, ?_⟩, ⟨s', ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨u, p⟩ ⟨v, q⟩ - - hne (huv : u = v) - (hobj : obj adj u p = obj adj v q)
    subst huv
    exact hne (by rw [obj_same hnl hobj])
  · rintro ⟨u, p⟩ ⟨v, q⟩ - - ⟨huv, hlt⟩
    simp only at huv hlt
    subst huv
    simp only [s]
    omega
  · intro x y hxy
    obtain ⟨h1, -, h3⟩ := hconf x y hxy
    have : (c x.1 : ℕ) ≠ c y.1 := fun h => h3 (Fin.ext h)
    simp only [s, h1]
    omega
  · rintro ⟨u, p⟩ ⟨v, q⟩ - - ⟨huv, hlt⟩
    simp only at huv hlt
    subst huv
    exact (hs' _ _).2 (Or.inr ⟨rfl, hlt⟩)
  · intro x y hxy
    obtain ⟨-, h2, -⟩ := hconf x y hxy
    have := hBne _ _ h2
    rcases lt_or_gt_of_ne this with h | h
    · exact Or.inl ((hs' _ _).2 (Or.inl h))
    · exact Or.inr ((hs' _ _).2 (Or.inl h))
  · rintro ⟨u, p⟩ ⟨v, q⟩ - - hne
    by_cases huv : u = v
    · subst huv
      have hpq : p ≠ q := fun h => hne (by rw [h])
      have : idx e p ≠ idx e q := fun h => hpq (idx_inj h)
      rcases lt_or_gt_of_ne this with h | h
      · exact Or.inl ((hs' _ _).2 (Or.inr ⟨rfl, h⟩))
      · exact Or.inr ((hs' _ _).2 (Or.inr ⟨rfl, h⟩))
    · rcases lt_or_gt_of_ne (hBne _ _ huv) with h | h
      · exact Or.inl ((hs' _ _).2 (Or.inl h))
      · exact Or.inr ((hs' _ _).2 (Or.inl h))
  · rintro x x' y - - - (hxx' : x.1 = x'.1) - (hyx : ¬ y.1 = x.1) - ⟨h1, h2⟩
    have hxy : x.1 ≠ y.1 := fun h => hyx h.symm
    have hyx' : y.1 ≠ x'.1 := fun h => hyx (h.trans hxx'.symm)
    rw [hs'ne _ _ hxy] at h1
    rw [hs'ne _ _ hyx', ← hxx'] at h2
    exact lt_asymm h1 h2
  · intro x y hxy
    obtain ⟨h1, h2, h3⟩ := hconf x y hxy
    unfold Frame.Depends
    rw [hs's x y h2 h3]
    have : (c x.1 : ℕ) ≠ c y.1 := fun h => h3 (Fin.ext h)
    simp only [s, h1]
    constructor
    · rintro ⟨hc', h⟩
      exact ⟨hc', by omega⟩
    · rintro ⟨hc', h⟩
      exact ⟨hc', by omega⟩
  · rintro ⟨v, p⟩ -
    have := idx_lt (e := e) p
    have := (c v).2
    change idx e p + c v + 1 ≤ 3 * (n * n) + 2
    omega

theorem coloring_of_core_holds (h : (coreFrame e adj).Holds) :
    ∃ c : V → Fin 3, ∀ x y, adj x y → c x ≠ c y := by
  obtain ⟨hrw, s, ⟨hs1, hs2⟩, ⟨s', ⟨⟨-, -⟩, h3c, h3n⟩, hce⟩, hspan⟩ := h
  have hnl : ∀ a, ¬ adj a a := by
    intro a ha
    refine hrw (a, (0, a, a)) (a, (1, a, a)) trivial trivial (by simp) rfl Iff.rfl ?_
    change obj adj a (0, a, a) = obj adj a (1, a, a)
    rw [obj_edge ha 0 (Or.inl rfl), obj_edge ha 1 (Or.inl rfl)]
    simp
  have hmono : ∀ v d p q, idx e q = idx e p + d → s (v, p) + d ≤ s (v, q) := by
    intro v d
    induction d with
    | zero =>
      intro p q h
      rw [idx_inj (h.trans (add_zero _))]
      simp
    | succ d ih =>
      intro p q h
      obtain ⟨q', hq'⟩ := idx_surj (e := e) (j := idx e p + d) (by have := idx_lt (e := e) q; omega)
      have h1 := ih p q' hq'
      have h2 := hs1 (v, q') (v, q) trivial trivial ⟨rfl, by simp only; omega⟩
      omega
  have hge : ∀ v p, idx e p ≤ s (v, p) := by
    intro v p
    obtain ⟨p0, hp0⟩ := idx_surj (e := e) (j := 0) (by have := idx_lt (e := e) p; omega)
    have := hmono v (idx e p) p0 p (by omega)
    omega
  have hle : ∀ v p, s (v, p) ≤ idx e p + 2 := by
    intro v p
    have hp := idx_lt (e := e) p
    obtain ⟨pl, hpl⟩ := idx_surj (e := e) (j := 3 * (n * n) - 1) (by omega)
    have := hmono v (3 * (n * n) - 1 - idx e p) p pl (by omega)
    have := hspan (v, pl) trivial
    change s (v, pl) + 1 ≤ 3 * (n * n) + 2 at this
    omega
  -- the serial schedule orders whole transactions
  have hser : ∀ x x' y : V × Slot V, x.1 = x'.1 → y.1 ≠ x.1 → (s' x < s' y ↔ s' x' < s' y) := by
    intro x x' y hxx' hy
    by_cases heq : x = x'
    · rw [heq]
    have hyx : y ≠ x := fun h => hy (by rw [h])
    have hyx' : y ≠ x' := fun h => hy (by rw [h, hxx'])
    constructor
    · intro hxy
      by_contra hn
      rcases h3c y x' trivial trivial hyx' with h | h
      · exact h3n x x' y trivial trivial trivial hxx' heq hy (hxy.trans h) ⟨hxy, h⟩
      · exact hn h
    · intro hx'y
      by_contra hn
      rcases h3c y x trivial trivial hyx with h | h
      · exact h3n x' x y trivial trivial trivial hxx'.symm (Ne.symm heq) (fun h' => hy
          (h'.trans hxx'.symm)) (hx'y.trans h) ⟨hx'y, h⟩
      · exact hn h
  have hser2 : ∀ x x' y y' : V × Slot V, x.1 = x'.1 → y.1 = y'.1 → x.1 ≠ y.1 →
      (s' x < s' y ↔ s' x' < s' y') := by
    intro x x' y y' hx hy hxy
    rw [hser x x' y hx (Ne.symm hxy)]
    have hx'y : x'.1 ≠ y.1 := hx ▸ hxy
    have h1 := hser y y' x' hy hx'y
    have hne1 : x' ≠ y := fun h => hx'y (by rw [h])
    have hne2 : x' ≠ y' := fun h => hx'y (by rw [h, hy])
    constructor
    · intro h
      rcases h3c x' y' trivial trivial hne2 with h' | h'
      · exact h'
      · exact absurd (h1.2 h') (lt_asymm h)
    · intro h
      rcases h3c x' y trivial trivial hne1 with h' | h'
      · exact h'
      · exact absurd (h1.1 h') (lt_asymm h)
  -- the orientation
  let D : V → V → Prop := fun u v => (adj u v ∨ adj v u) ∧ s' (u, (0, u, u)) < s' (v, (0, u, u))
  have hD : ∀ u v (k : Fin 3) a b, D u v → adj a b → (u = a ∧ v = b ∨ u = b ∧ v = a) →
      s (u, (k, a, b)) < s (v, (k, a, b)) := by
    intro u v k a b hDuv hab huv
    have huv' : u ≠ v := by
      rintro rfl
      exact lt_irrefl _ hDuv.2
    have hconf : (coreFrame e adj).Conflict (u, (k, a, b)) (v, (k, a, b)) := by
      refine ⟨trivial, trivial, huv', ?_, Or.inl trivial⟩
      change obj adj u (k, a, b) = obj adj v (k, a, b)
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [obj_edge hab k (Or.inl rfl), obj_edge hab k (Or.inr rfl)]
      · rw [obj_edge hab k (Or.inr rfl), obj_edge hab k (Or.inl rfl)]
    have h' := (hce _ _ hconf).2
    have hs'lt : s' (u, (k, a, b)) < s' (v, (k, a, b)) :=
      (hser2 (u, (0, u, u)) (u, (k, a, b)) (v, (0, u, u)) (v, (k, a, b)) rfl rfl huv').1 hDuv.2
    exact (h' ⟨hconf, hs'lt⟩).2
  have hslot : ∀ u v, D u v → ∃ a b, adj a b ∧ (u = a ∧ v = b ∨ u = b ∧ v = a) := by
    rintro u v ⟨h | h, -⟩
    · exact ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩
  have hpath : ∀ w u v x, D w u → D u v → D v x → False := by
    intro w u v x h1 h2 h3
    obtain ⟨a1, b1, e1, f1⟩ := hslot _ _ h1
    obtain ⟨a2, b2, e2, f2⟩ := hslot _ _ h2
    obtain ⟨a3, b3, e3, f3⟩ := hslot _ _ h3
    have g1 := hD w u 0 a1 b1 h1 e1 f1
    have g2 := hD u v 1 a2 b2 h2 e2 f2
    have g3 := hD v x 2 a3 b3 h3 e3 f3
    have i1 := idx_block (e := e) 0 a1 b1
    have i2 := idx_block (e := e) 1 a2 b2
    have i3 := idx_block (e := e) 2 a3 b3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at i1 i2 i3
    have m1 := hmono u (idx e (1, a2, b2) - idx e (0, a1, b1)) (0, a1, b1) (1, a2, b2) (by omega)
    have m2 := hmono v (idx e (2, a3, b3) - idx e (1, a2, b2)) (1, a2, b2) (2, a3, b3) (by omega)
    have l1 := hge w (0, a1, b1)
    have l3 := hle x (2, a3, b3)
    omega
  have hlt : ∀ u v, D u v →
      ((if ∃ w u', D w u' ∧ D u' u then 2 else if ∃ u', D u' u then 1 else 0 : Fin 3) : ℕ) <
      ((if ∃ w u', D w u' ∧ D u' v then 2 else if ∃ u', D u' v then 1 else 0 : Fin 3) : ℕ) := by
    intro u v huv
    have h2 : ¬ ∃ w u', D w u' ∧ D u' u := fun ⟨w, u', a, b⟩ => hpath w u' u v a b huv
    rw [ite_neg' h2]
    by_cases h1 : ∃ u', D u' u
    · have h3 : ∃ w u', D w u' ∧ D u' v := let ⟨u', h⟩ := h1; ⟨u', u, h, huv⟩
      rw [ite_pos' h1, ite_pos' h3]
      decide
    · rw [ite_neg' h1]
      by_cases h3 : ∃ w u', D w u' ∧ D u' v
      · rw [ite_pos' h3]
        decide
      · rw [ite_neg' h3, ite_pos' ⟨u, huv⟩]
        decide
  refine ⟨fun v => if ∃ w u, D w u ∧ D u v then 2 else if ∃ u, D u v then 1 else 0, ?_⟩
  intro x y hxy hcol
  have hne : x ≠ y := by
    rintro rfl
    exact hnl x hxy
  rcases h3c (x, (0, x, x)) (y, (0, x, x)) trivial trivial (by simp [hne]) with h | h
  · have := hlt x y ⟨Or.inl hxy, h⟩
    simp only at hcol
    rw [hcol] at this
    exact lt_irrefl _ this
  · have h' : s' (y, (0, y, y)) < s' (x, (0, y, y)) :=
      (hser2 (y, (0, x, x)) (y, (0, y, y)) (x, (0, x, x)) (x, (0, y, y)) rfl rfl
        (Ne.symm hne)).1 h
    have := hlt y x ⟨Or.inr hxy, h'⟩
    simp only at hcol
    rw [hcol] at this
    exact lt_irrefl _ this

/-- **The core of the reduction**: the instance built from a graph has a
conflict-serializable schedule within the bound iff the graph is 3-colorable. -/
theorem core_holds_iff : (coreFrame e adj).Holds ↔ ∃ c : V → Fin 3, ∀ x y, adj x y → c x ≠ c y :=
  ⟨coloring_of_core_holds, fun ⟨c, hc⟩ => core_holds_of_coloring c hc⟩

end SchedProof
