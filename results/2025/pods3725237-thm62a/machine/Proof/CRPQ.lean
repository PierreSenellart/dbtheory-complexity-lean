import Proof.NFA

/-!
# The reduction of Theorem 6.2

Given NFAs `K` and `L₁, …, Lₚ`, the Boolean query

  `δ() = x —K→ y ∧ x —A*→ u ∧ ⋀ⱼ u —Lⱼ→ v ∧ v —A*→ y`

is equivalent to a CRPQ with at most one atom exactly when every word of `K` has a factor in
`⋂ⱼ Lⱼ` (`Proof.isYes_delta_iff`), provided no language contains the empty word and every `Lᵢ`
contains a word without factor in `⋂ⱼ Lⱼ`.

The proof follows Claims E.1 and E.2 of the paper, using the canonical databases of the queries
involved: a path (`Proof.pathDB`), and the "flower" of `δ` made of the branches `u ∈ K` and
`vᵢ ∈ Lᵢ` between two nodes (`Proof.flowerDB`).
-/

namespace Proof

open Problem

/-! ### Paths in databases -/

theorem dbPath_append {n : ℕ} (G : GraphDB n) (a b : G.V) (s r : List ℕ) :
    G.Path a (s ++ r) b ↔ ∃ c, G.Path a s c ∧ G.Path c r b := by
  induction s generalizing a with
  | nil => simp [GraphDB.Path]
  | cons x s ih =>
    simp only [List.cons_append, GraphDB.Path]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨c, h1, h2⟩ := (ih t).1 h
      exact ⟨c, ⟨t, ht, h1⟩, h2⟩
    · rintro ⟨c, ⟨t, ht, h1⟩, h2⟩
      exact ⟨t, ht, (ih t).2 ⟨c, h1, h2⟩⟩

theorem dbPath_lt {n : ℕ} (G : GraphDB n) {a b : G.V} {w : List ℕ} (h : G.Path a w b) :
    ∀ x ∈ w, x < n := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih =>
    obtain ⟨t, ht, h⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact G.label_lt _ _ _ ht
    · exact ih h y hy

/-! ### The path database of a word -/

/-- The database made of a path labelled by `m`. -/
def pathDB (N : ℕ) (m : List ℕ) (hm : ∀ x ∈ m, x < N) : GraphDB N where
  V := Fin (m.length + 1)
  fin := inferInstance
  E i a j := j.val = i.val + 1 ∧ m[i.val]? = some a
  label_lt := by
    rintro i a j ⟨-, h⟩
    exact hm a (List.mem_of_getElem? h)

theorem pathDB_path {N : ℕ} {m : List ℕ} {hm : ∀ x ∈ m, x < N} :
    ∀ (w : List ℕ) (i j : (pathDB N m hm).V), (pathDB N m hm).Path i w j →
      j.val = i.val + w.length ∧ w = (m.drop i.val).take w.length := by
  intro w
  induction w with
  | nil => intro i j h; simp only [GraphDB.Path] at h; subst h; simp
  | cons a w ih =>
    intro i j h
    obtain ⟨t, ⟨ht, ha⟩, h⟩ := h
    obtain ⟨h1, h2⟩ := ih t j h
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    have hi : i.val < m.length := by
      by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at ha
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.length_cons, List.take_succ_cons, List.cons.injEq]
    refine ⟨by simpa [List.getElem?_eq_getElem hi] using ha.symm, ?_⟩
    rw [h2, ht]; simp [List.drop_drop, Nat.add_comm]

theorem pathDB_path_full {N : ℕ} {m : List ℕ} {hm : ∀ x ∈ m, x < N} :
    ∀ (i : ℕ) (hi : i ≤ m.length),
      (pathDB N m hm).Path ⟨i, by omega⟩ (m.drop i) ⟨m.length, by omega⟩ := by
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = m.length - k := ⟨m.length - i, by omega⟩
  induction k with
  | zero => simp only [Nat.sub_zero, List.drop_length]; rfl
  | succ k ih =>
    by_cases hk : k < m.length
    · have hlt : m.length - (k + 1) < m.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      refine ⟨⟨m.length - (k + 1) + 1, by omega⟩, ⟨rfl, List.getElem?_eq_getElem hlt⟩, ?_⟩
      have := ih (by omega)
      have e : m.length - (k + 1) + 1 = m.length - k := by omega
      simp only [e]
      exact this
    · have e : m.length - (k + 1) = m.length - k := by omega
      simp only [e]
      exact ih (by omega)

/-! ### Databases without edges -/

/-- The empty database. -/
def emptyDB (N : ℕ) : GraphDB N where
  V := Empty
  fin := inferInstance
  E _ _ _ := False
  label_lt := by intro _ _ _ h; exact h.elim

/-- The database with one node and no edge. -/
def unitDB (N : ℕ) : GraphDB N where
  V := Unit
  fin := inferInstance
  E _ _ _ := False
  label_lt := by intro _ _ _ h; exact h.elim

theorem unitDB_path {N : ℕ} {a b : (unitDB N).V} {w : List ℕ} (h : (unitDB N).Path a w b) :
    w = [] := by
  cases w with
  | nil => rfl
  | cons x w => obtain ⟨_, h, -⟩ := h; exact h.elim

/-! ### The flower database -/

/-- The nodes of the flower: its source (`inl false`), its target (`inl true`), and internal
nodes. -/
abbrev FV (B : ℕ) := Bool ⊕ (Fin (B + 1) × Fin (B + 1))

/-- Position `j` on branch `i` (of length `len`). -/
def fnode (B : ℕ) (len i j : ℕ) : FV B :=
  if j = 0 then .inl false else if j = len then .inl true else .inr (Fin.ofNat (B + 1) i, Fin.ofNat (B + 1) j)

/-- The flower database whose branches, from the source to the target, are labelled by the
words of `ws`. -/
def flowerDB (N B : ℕ) (ws : List (List ℕ)) (hws : ∀ w ∈ ws, ∀ x ∈ w, x < N) : GraphDB N where
  V := FV B
  fin := inferInstance
  E x a y := ∃ i, ∃ hi : i < ws.length, ∃ j, ∃ hj : j < (ws[i]'hi).length,
    (ws[i]'hi)[j] = a ∧ x = fnode B (ws[i]'hi).length i j ∧ y = fnode B (ws[i]'hi).length i (j + 1)
  label_lt := by
    rintro x a y ⟨i, hi, j, hj, rfl, -, -⟩
    exact hws _ (List.getElem_mem hi) _ (List.getElem_mem hj)

theorem fnode_inj {B len len' i i' j j' : ℕ} (hi : i ≤ B) (hi' : i' ≤ B) (hj : j ≤ B) (hj' : j' ≤ B)
    (h0 : 0 < j) (h0' : 0 < j') (hl : j < len) (hl' : j' < len')
    (h : fnode B len i j = fnode B len' i' j') : i = i' ∧ j = j' := by
  simp only [fnode, Nat.pos_iff_ne_zero.mp h0, Nat.pos_iff_ne_zero.mp h0', hl.ne, hl'.ne,
    ite_false, Sum.inr.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg Fin.val h1
  have e2 := congrArg Fin.val h2
  simp only [Fin.val_ofNat] at e1 e2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1 e2
  exact ⟨e1, e2⟩

section Flower

variable {N B : ℕ} {ws : List (List ℕ)} {hws : ∀ w ∈ ws, ∀ x ∈ w, x < N}

theorem flowerDB_path (hB : ws.length ≤ B) (hB' : ∀ w ∈ ws, w.length ≤ B) (hne : ∀ w ∈ ws, w ≠ []) :
    ∀ (m : List ℕ) (x y : (flowerDB N B ws hws).V), (flowerDB N B ws hws).Path x m y →
      (m = [] ∧ x = y) ∨ ∃ i, ∃ hi : i < ws.length, ∃ j₁ j₂, j₁ < j₂ ∧ j₂ ≤ (ws[i]'hi).length ∧
        x = fnode B (ws[i]'hi).length i j₁ ∧ y = fnode B (ws[i]'hi).length i j₂ ∧
        m = ((ws[i]'hi).drop j₁).take (j₂ - j₁) := by
  intro m
  induction m with
  | nil => intro x y h; exact Or.inl ⟨rfl, h⟩
  | cons a m ih =>
    intro x y h
    obtain ⟨t, ⟨i, hi, j, hj, rfl, rfl, rfl⟩, h⟩ := h
    right
    rcases ih _ y h with ⟨rfl, rfl⟩ | ⟨i', hi', j₁, j₂, hlt, hle, hx, rfl, rfl⟩
    · refine ⟨i, hi, j, j + 1, by omega, hj, rfl, rfl, ?_⟩
      rw [show j + 1 - j = 1 by omega, List.drop_eq_getElem_cons hj]; rfl
    · -- the intermediate node is internal, on branch `i`
      have hlen := hB' _ (List.getElem_mem hi)
      have hlen' := hB' _ (List.getElem_mem hi')
      have hj1 : j + 1 < (ws[i]'hi).length := by
        by_contra hc
        have e : j + 1 = (ws[i]'hi).length := by omega
        have : fnode B (ws[i]'hi).length i (j + 1) = .inl true := by
          unfold fnode; rw [if_neg (by omega), if_pos e]
        rw [this] at hx
        unfold fnode at hx
        split_ifs at hx with h1 h2 <;> (try cases hx) <;> omega
      have hj1' : 0 < j₁ := by
        rcases Nat.eq_zero_or_pos j₁ with h0 | h0
        · subst h0
          have : fnode B (ws[i]'hi).length i (j + 1) =
              .inr (Fin.ofNat (B + 1) i, Fin.ofNat (B + 1) (j + 1)) := by
            unfold fnode; rw [if_neg (by omega), if_neg hj1.ne]
          rw [this] at hx
          unfold fnode at hx
          simp at hx
        · exact h0
      obtain ⟨rfl, rfl⟩ := fnode_inj (by omega) (by omega) (by omega) (by omega) (by omega) hj1'
        hj1 (by omega) hx
      refine ⟨i, hi, j, j₂, by omega, hle, rfl, rfl, ?_⟩
      rw [List.drop_eq_getElem_cons hj, show j₂ - j = (j₂ - (j + 1)) + 1 by omega,
        List.take_succ_cons]

theorem flowerDB_acyclic (hB : ws.length ≤ B) (hB' : ∀ w ∈ ws, w.length ≤ B)
    (hne : ∀ w ∈ ws, w ≠ []) {m : List ℕ} {x : (flowerDB N B ws hws).V}
    (h : (flowerDB N B ws hws).Path x m x) : m = [] := by
  rcases flowerDB_path hB hB' hne m x x h with ⟨rfl, -⟩ | ⟨i, hi, j₁, j₂, hlt, hle, h1, h2, -⟩
  · rfl
  · exfalso
    have hlen := hB' _ (List.getElem_mem hi)
    have e : fnode B (ws[i]'hi).length i j₁ = fnode B (ws[i]'hi).length i j₂ := h1.symm.trans h2
    rcases Nat.eq_zero_or_pos j₁ with h0 | h0
    · subst h0; unfold fnode at e; split_ifs at e <;> (try cases e) <;> omega
    · by_cases hj2 : j₂ = (ws[i]'hi).length
      · unfold fnode at e; split_ifs at e <;> (try cases e) <;> omega
      · have := fnode_inj (by omega) (by omega) (by omega) (by omega) h0 (by omega) (by omega)
          (by omega) e
        omega

theorem flowerDB_path_branch (hB' : ∀ w ∈ ws, w.length ≤ B) (hne : ∀ w ∈ ws, w ≠ [])
    {i : ℕ} (hi : i < ws.length) :
    (flowerDB N B ws hws).Path (.inl false) (ws[i]'hi) (.inl true) := by
  have key : ∀ j, j ≤ (ws[i]'hi).length →
      (flowerDB N B ws hws).Path (fnode B (ws[i]'hi).length i j) ((ws[i]'hi).drop j)
        (fnode B (ws[i]'hi).length i (ws[i]'hi).length) := by
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = (ws[i]'hi).length - k := ⟨(ws[i]'hi).length - j, by omega⟩
    induction k with
    | zero => simp only [Nat.sub_zero, List.drop_length]; rfl
    | succ k ih =>
      by_cases hk : k < (ws[i]'hi).length
      · have hlt : (ws[i]'hi).length - (k + 1) < (ws[i]'hi).length := by omega
        rw [List.drop_eq_getElem_cons hlt]
        refine ⟨_, ⟨i, hi, _, hlt, rfl, rfl, rfl⟩, ?_⟩
        have e : (ws[i]'hi).length - (k + 1) + 1 = (ws[i]'hi).length - k := by omega
        rw [e]
        exact ih (by omega)
      · have e : (ws[i]'hi).length - (k + 1) = (ws[i]'hi).length - k := by omega
        rw [e]
        exact ih (by omega)
  have h := key 0 (Nat.zero_le _)
  have hl : (ws[i]'hi).length ≠ 0 := by
    have := hne _ (List.getElem_mem hi)
    simpa [List.length_eq_zero_iff] using this
  simpa [fnode, hl] using h

end Flower

/-! ### The query `δ` -/

/-- The query `δ` of the proof of Theorem 6.2, with variables `x = 0`, `y = 1`, `u = 2`, `v = 3`. -/
def deltaQuery (N : ℕ) (K : NFA) (Ls : List NFA) : CRPQ where
  outputs := []
  atoms := ⟨0, K, 1⟩ :: ⟨0, allNFA N, 2⟩ :: ⟨3, allNFA N, 1⟩ :: Ls.map fun L => ⟨2, L, 3⟩

/-- The instance of the minimization problem produced by the reduction. -/
def deltaInstance (N : ℕ) (K : NFA) (Ls : List NFA) : Instance :=
  ⟨N, deltaQuery N K Ls, 1⟩

/-- The single-atom query `x —K→ y`. -/
def gammaOne (K : NFA) : CRPQ := ⟨[], [⟨0, K, 1⟩]⟩

theorem forall₂_nil_left {α β : Type} {R : α → β → Prop} {u : List β} :
    List.Forall₂ R [] u ↔ u = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil


theorem wellFormed_deltaQuery {N : ℕ} {K : NFA} {Ls : List NFA} (hK : K.WellFormed N)
    (hL : ∀ L ∈ Ls, L.WellFormed N) : (deltaQuery N K Ls).WellFormed N := by
  intro at_ hat
  simp only [deltaQuery, List.mem_cons, List.mem_map] at hat
  rcases hat with rfl | rfl | rfl | ⟨L, hL', rfl⟩
  · exact hK
  · exact wellFormed_allNFA N
  · exact wellFormed_allNFA N
  · exact hL L hL'

theorem mem_delta_K {N : ℕ} {K : NFA} {Ls : List NFA} :
    (⟨0, K, 1⟩ : Atom) ∈ (deltaInstance N K Ls).query.atoms := by
  simp [deltaInstance, deltaQuery]

theorem mem_delta_L {N : ℕ} {K L : NFA} {Ls : List NFA} (h : L ∈ Ls) :
    (⟨2, L, 3⟩ : Atom) ∈ (deltaInstance N K Ls).query.atoms := by
  simp only [deltaInstance, deltaQuery, List.mem_cons, List.mem_map]
  exact Or.inr (Or.inr (Or.inr ⟨L, h, rfl⟩))

/-- **Theorem 6.2, the reduction.** Under the hypotheses of Proposition 6.1 (no language contains
the empty word, and every `Lᵢ` has a word without factor in `⋂ⱼ Lⱼ`), `δ` is equivalent to a
CRPQ with at most one atom iff every word of `K` has a factor in `⋂ⱼ Lⱼ`. -/
theorem isYes_delta_iff {N : ℕ} {K : NFA} {Ls : List NFA}
    (hK : K.WellFormed N) (hL : ∀ L ∈ Ls, L.WellFormed N)
    (hKe : ¬ K.Accepts []) (hLe : ∀ L ∈ Ls, ¬ L.Accepts []) (hne : Ls ≠ [])
    (v : NFA → List ℕ)
    (hv : ∀ L ∈ Ls, L.Accepts (v L) ∧ (∀ a ∈ v L, a < N) ∧
      ∀ f, f <:+: v L → ¬ ∀ L' ∈ Ls, L'.Accepts f) :
    IsYes (deltaInstance N K Ls) ↔
      ∀ u, K.Accepts u → (∀ a ∈ u, a < N) → ∃ f, f <:+: u ∧ ∀ L ∈ Ls, L.Accepts f := by
  constructor
  · rintro ⟨-, ζ, -, hat1, ⟨hlen, h1⟩, ⟨-, h2⟩⟩ u hu hun
    have hout : ζ.outputs = [] := by
      have : ζ.outputs.length = 0 := by simpa [deltaInstance, deltaQuery] using hlen.symm
      exact List.length_eq_zero_iff.mp this
    have hune : u ≠ [] := fun h => hKe (h ▸ hu)
    have hδE : ¬ (deltaQuery N K Ls).Satisfies (emptyDB N) [] := by
      rintro ⟨f, -, hat⟩
      obtain ⟨a, -⟩ := hat ⟨0, K, 1⟩ mem_delta_K
      exact a.elim
    have hδU : ¬ (deltaQuery N K Ls).Satisfies (unitDB N) [] := by
      rintro ⟨f, -, hat⟩
      obtain ⟨a, b, -, -, w, hw, hp⟩ := hat ⟨0, K, 1⟩ mem_delta_K
      exact hKe (unitDB_path hp ▸ hw)
    simp only [CRPQ.numAtoms, deltaInstance] at hat1
    rcases hza : ζ.atoms with _ | ⟨at_, rest⟩
    · exfalso
      apply hδE
      apply h2 (emptyDB N) []
      exact ⟨fun _ => none, by rw [hout]; exact .nil, by simp [hza]⟩
    have hrest : rest = [] := by
      rw [hza] at hat1; simp only [List.length_cons] at hat1
      exact List.length_eq_zero_iff.mp (by omega)
    subst hrest
    obtain ⟨s, M, t⟩ := at_
    -- the flower database of `δ` for `u` and the words `v L`
    set ws : List (List ℕ) := u :: Ls.map v with hws_def
    have hwsN : ∀ w ∈ ws, ∀ x ∈ w, x < N := by
      intro w hw
      simp only [hws_def, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨L, hL', rfl⟩
      · exact hun
      · exact (hv L hL').2.1
    have hwsne : ∀ w ∈ ws, w ≠ [] := by
      intro w hw
      simp only [hws_def, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨L, hL', rfl⟩
      · exact hune
      · intro h; exact hLe L hL' (h ▸ (hv L hL').1)
    set B := (ws.map List.length).sum + ws.length with hB_def
    have hB : ws.length ≤ B := by omega
    have hB' : ∀ w ∈ ws, w.length ≤ B := by
      intro w hw
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hw)
      omega
    set D := flowerDB N B ws hwsN
    have hδD : (deltaQuery N K Ls).Satisfies D [] := by
      refine ⟨fun x => if x = 0 ∨ x = 2 then some (.inl false) else
        if x = 1 ∨ x = 3 then some (.inl true) else none, .nil, ?_⟩
      intro at_ hat
      simp only [deltaQuery, List.mem_cons, List.mem_map] at hat
      rcases hat with rfl | rfl | rfl | ⟨L, hL', rfl⟩
      · refine ⟨.inl false, .inl true, by simp, by simp, u, hu, ?_⟩
        exact flowerDB_path_branch (i := 0) hB' hwsne (by simp [hws_def])
      · exact ⟨.inl false, .inl false, by simp, by simp, [], (accepts_allNFA_iff _ _).2 (by simp),
          rfl⟩
      · exact ⟨.inl true, .inl true, by simp, by simp, [], (accepts_allNFA_iff _ _).2 (by simp),
          rfl⟩
      · refine ⟨.inl false, .inl true, by simp, by simp, v L, (hv L hL').1, ?_⟩
        have hmem : v L ∈ ws := by simp only [hws_def, List.mem_cons, List.mem_map]; exact Or.inr ⟨L, hL', rfl⟩
        obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hmem
        have := flowerDB_path_branch (hws := hwsN) hB' hwsne hi
        rw [hiv] at this
        exact this
    obtain ⟨f, -, hfat⟩ := h1 D [] hδD
    obtain ⟨x, y, hx, hy, mm, hmm, hpath⟩ := hfat ⟨s, M, t⟩ (by simp [hza])
    simp only at hx hy hmm hpath
    by_cases hst : s = t
    · -- a self-loop: the flower is acyclic, so `ε ∈ M`
      exfalso
      subst hst
      rw [hx] at hy; cases hy
      have := flowerDB_acyclic hB hB' hwsne hpath
      subst this
      apply hδU
      apply h2 (unitDB N) []
      refine ⟨fun _ => some (), by rw [hout]; exact .nil, ?_⟩
      intro at_ hat
      rw [hza, List.mem_singleton] at hat
      subst hat
      exact ⟨(), (), rfl, rfl, [], hmm, rfl⟩
    · -- the canonical database of `ζ` satisfies `δ`
      have hmmN : ∀ x ∈ mm, x < N := dbPath_lt D hpath
      set P := pathDB N mm hmmN
      have hζP : ζ.Satisfies P [] := by
        refine ⟨fun z => if z = s then some ⟨0, by omega⟩ else if z = t then
          some ⟨mm.length, by omega⟩ else none, by rw [hout]; exact .nil, ?_⟩
        intro at_ hat
        rw [hza, List.mem_singleton] at hat
        subst hat
        refine ⟨⟨0, by omega⟩, ⟨mm.length, by omega⟩, by simp, by simp [Ne.symm hst], mm, hmm, ?_⟩
        have := pathDB_path_full (hm := hmmN) 0 (Nat.zero_le _)
        simpa using this
      obtain ⟨g, -, hgat⟩ := h2 P [] hζP
      obtain ⟨L0, hL0⟩ := List.exists_mem_of_ne_nil Ls hne
      obtain ⟨a0, b0, ha0, hb0, -⟩ := hgat ⟨2, L0, 3⟩ (mem_delta_L hL0)
      set f' := (mm.drop a0.val).take (b0.val - a0.val) with hf'
      have hf'L : ∀ L ∈ Ls, L.Accepts f' := by
        intro L hL'
        obtain ⟨a, b, ha, hb, w, hw, hp⟩ := hgat ⟨2, L, 3⟩ (mem_delta_L hL')
        simp only at ha hb
        obtain rfl : a = a0 := Option.some.inj (ha.symm.trans ha0)
        obtain rfl : b = b0 := Option.some.inj (hb.symm.trans hb0)
        obtain ⟨h1', h2'⟩ := pathDB_path w a b hp
        rw [hf', h1', Nat.add_sub_cancel_left, ← h2']
        exact hw
      have hf'mm : f' <:+: mm := (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
      rcases flowerDB_path hB hB' hwsne mm x y hpath with ⟨rfl, -⟩ | ⟨i, hi, j₁, j₂, -, -, -, -, hmmi⟩
      · exact ⟨f', by simp [hf'], hf'L⟩
      · have hinf : mm <:+: ws[i] := by
          rw [hmmi]; exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
        cases i with
        | zero => exact ⟨f', hf'mm.trans (by simpa [hws_def] using hinf), hf'L⟩
        | succ i =>
          exfalso
          have hi' : i < Ls.length := by simp [hws_def] at hi; omega
          have e : ws[i + 1] = v (Ls[i]) := by simp [hws_def]
          rw [e] at hinf
          exact (hv _ (List.getElem_mem hi')).2.2 f' (hf'mm.trans hinf) hf'L
  · intro H
    refine ⟨wellFormed_deltaQuery hK hL, gammaOne K, ?_, by simp [CRPQ.numAtoms, gammaOne, deltaInstance],
      ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · intro at_ hat; simp only [gammaOne, List.mem_singleton] at hat; subst hat; exact hK
    · intro G u hsat
      obtain ⟨f, hout, hat⟩ := hsat
      refine ⟨f, hout, ?_⟩
      intro at_ hat'
      simp only [gammaOne, List.mem_singleton] at hat'
      subst hat'
      exact hat _ mem_delta_K
    · intro G u hsat
      obtain ⟨f, hout, hat⟩ := hsat
      obtain ⟨a, b, ha, hb, w, hw, hp⟩ := hat ⟨0, K, 1⟩ (by simp [gammaOne])
      obtain ⟨fa, hfa, hfL⟩ := H w hw (dbPath_lt G hp)
      obtain ⟨s, t, rfl⟩ := hfa
      obtain ⟨d, h1, h3⟩ := (dbPath_append G a b (s ++ fa) t).1 hp
      obtain ⟨c, h0, h2⟩ := (dbPath_append G a d s fa).1 h1
      refine ⟨fun x => if x = 0 then some a else if x = 1 then some b else if x = 2 then some c
        else if x = 3 then some d else none,
        forall₂_nil_left.2 (forall₂_nil_left.1 hout), ?_⟩
      intro at_ hat'
      simp only [deltaInstance, deltaQuery, List.mem_cons, List.mem_map] at hat'
      rcases hat' with rfl | rfl | rfl | ⟨L, hL', rfl⟩
      · exact ⟨a, b, by simp, by simp, _, hw, hp⟩
      · exact ⟨a, c, by simp, by simp, s, (accepts_allNFA_iff _ _).2 (dbPath_lt G h0), h0⟩
      · exact ⟨d, b, by simp, by simp, t, (accepts_allNFA_iff _ _).2 (dbPath_lt G h3), h3⟩
      · exact ⟨c, d, by simp, by simp, fa, hfL L hL', h2⟩

end Proof
