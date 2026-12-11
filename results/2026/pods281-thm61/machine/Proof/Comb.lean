import Proof.Defs

/-! # Combinatorics of the answer tuples

For a formula with at most three occurrences per variable, the tuples of two distinct
occurrences share a value at a common position when the occurrences conflict (same clause or
complementary), and share no value at all otherwise; each tuple has three distinct values.
-/

open Cslib.Logic.PL Cslib.Complexity

namespace Thm61

variable {φ : CNF ℕ}

/-- Conflicting occurrences: same clause, or complementary. -/
def Conf (o o' : Occ) : Prop := o.clause = o'.clause ∨ compl o o' = true

theorem occ_ext {o o' : Occ} (ho : o ∈ occurrences φ) (ho' : o' ∈ occurrences φ)
    (hc : o.clause = o'.clause) (hp : o.pos = o'.pos) : o = o' := by
  obtain ⟨i, j, l⟩ := o
  obtain ⟨i', j', l'⟩ := o'
  simp only at hc hp
  subst hc hp
  obtain ⟨h1, h2, hl⟩ := mem_occurrences.1 ho
  obtain ⟨_, _, hl'⟩ := mem_occurrences.1 ho'
  simp only at hl hl'
  rw [hl, hl']

theorem vertex_inj {o o' : Occ} (ho : o ∈ occurrences φ) (ho' : o' ∈ occurrences φ)
    (h : o.vertex = o'.vertex) : o = o' := by
  simp only [Occurrence.vertex, Nat.pair_eq_pair] at h
  exact occ_ext ho ho' h.1 h.2

/-! ### First occurrences -/

def key (o : Occ) : ℕ ×ₗ ℕ := toLex (o.clause, o.pos)

theorem before_iff (a b : Occ) : before a b = true ↔ key a < key b := by
  simp [before, key, Prod.Lex.toLex_lt_toLex]

theorem isFirst_iff (occs : List Occ) (o : Occ) :
    isFirst occs o = true ↔ ∀ o' ∈ occs, o'.lit = o.lit → ¬ key o' < key o := by
  simp [isFirst, before_iff]

theorem first_unique {o o' : Occ} (ho : o ∈ occurrences φ) (ho' : o' ∈ occurrences φ)
    (hl : o.lit = o'.lit) (hf : isFirst (occurrences φ) o = true)
    (hf' : isFirst (occurrences φ) o' = true) : o = o' := by
  rw [isFirst_iff] at hf hf'
  rcases lt_trichotomy (key o) (key o') with h | h | h
  · exact absurd h (hf' o ho hl)
  · simp only [key, toLex_inj, Prod.mk.injEq] at h
    exact occ_ext ho ho' h.1 h.2
  · exact absurd h (hf o' ho' hl.symm)

theorem exists_first {o : Occ} (ho : o ∈ occurrences φ) :
    ∃ z ∈ occurrences φ, z.lit = o.lit ∧ isFirst (occurrences φ) z = true := by
  classical
  let T := ((occurrences φ).filter fun x => decide (x.lit = o.lit)).toFinset
  have hT : T.Nonempty := ⟨o, by simp [T, ho]⟩
  obtain ⟨z, hz, hmin⟩ := T.exists_min_image key hT
  simp only [T, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz
  refine ⟨z, hz.1, hz.2, (isFirst_iff _ _).2 fun o' ho' hl => ?_⟩
  exact not_lt.2 (hmin o' (by simp [T, ho', hl, hz.2]))

theorem exists_before {o : Occ} (hf : isFirst (occurrences φ) o = false) :
    ∃ o'' ∈ occurrences φ, o''.lit = o.lit ∧ o'' ≠ o := by
  have : ¬ isFirst (occurrences φ) o = true := by simp [hf]
  rw [isFirst_iff] at this
  push Not at this
  obtain ⟨o'', h1, h2, h3⟩ := this
  exact ⟨o'', h1, h2, fun h => (lt_irrefl _ (h ▸ h3))⟩

/-! ### At most three occurrences per variable -/

theorem count_vars (v : ℕ) :
    φ.vars.count v = (occurrences φ).countP (fun o => decide (o.lit.1 = v)) := by
  rw [← map_occurrences, List.count, List.countP_map]
  congr 1

theorem no_four (h3 : ∀ v, φ.vars.count v ≤ 3) {a b c d : Occ}
    (ha : a ∈ occurrences φ) (hb : b ∈ occurrences φ) (hc : c ∈ occurrences φ)
    (hd : d ∈ occurrences φ) (hab : a.lit.1 = b.lit.1) (hac : a.lit.1 = c.lit.1)
    (had : a.lit.1 = d.lit.1) (h1 : a ≠ b) (h2 : a ≠ c) (h3' : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : False := by
  classical
  have hsub : ({a, b, c, d} : Finset Occ) ⊆
      ((occurrences φ).filter fun o => decide (o.lit.1 = a.lit.1)).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha, rfl⟩
    · exact ⟨hb, hab.symm⟩
    · exact ⟨hc, hac.symm⟩
    · exact ⟨hd, had.symm⟩
  have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [← List.countP_eq_length_filter, ← count_vars] at hcard
  have := h3 a.lit.1
  rw [Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]),
    Finset.card_pair h6] at hcard
  omega

/-! ### Complementary occurrences and slots -/

theorem compl_symm {o o' : Occ} (h : compl o o' = true) : compl o' o = true := by
  simp only [compl, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h ⊢
  exact ⟨h.1.symm, fun e => h.2 e.symm⟩

theorem compl_lit {o x y : Occ} (hx : compl o x = true) (hy : compl o y = true) :
    x.lit = y.lit := by
  simp only [compl, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hx hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  apply Prod.ext
  · rw [← hx1, ← hy1]
  · cases h1 : x.lit.2 <;> cases h2 : y.lit.2 <;> cases h : o.lit.2 <;> simp_all

theorem compl_ne {o x : Occ} (h : compl o x = true) : o ≠ x := by
  rintro rfl
  simp [compl] at h

theorem compl_lit_ne {o x : Occ} (h : compl o x = true) : o.lit ≠ x.lit := by
  intro e
  unfold compl at h
  rw [e] at h
  simp at h

theorem compl_var {o x : Occ} (h : compl o x = true) : o.lit.1 = x.lit.1 := by
  simp only [compl, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem slot1_unique {o x y : Occ} (hx : x ∈ occurrences φ) (hy : y ∈ occurrences φ)
    (h1 : slot1 (occurrences φ) o x = true) (h2 : slot1 (occurrences φ) o y = true) :
    x = y := by
  simp only [slot1, Bool.and_eq_true] at h1 h2
  exact first_unique hx hy (compl_lit h1.1.1 h2.1.1) h1.2 h2.2

theorem slot2_unique (h3 : ∀ v, φ.vars.count v ≤ 3) {o x y : Occ} (ho : o ∈ occurrences φ)
    (hx : x ∈ occurrences φ) (hy : y ∈ occurrences φ)
    (h1 : slot2 (occurrences φ) o x = true) (h2 : slot2 (occurrences φ) o y = true) :
    x = y := by
  simp only [slot2, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h1 h2
  by_contra hxy
  have hl := compl_lit h1.1 h2.1
  have hox := compl_ne h1.1
  have hoy := compl_ne h2.1
  cases hfo : isFirst (occurrences φ) o
  · obtain ⟨o'', ho'', hl'', hne⟩ := exists_before hfo
    have h1' : o''.lit ≠ x.lit := hl'' ▸ compl_lit_ne h1.1
    have h2' : o''.lit ≠ y.lit := hl'' ▸ compl_lit_ne h2.1
    exact no_four h3 ho ho'' hx hy (by rw [hl'']) (compl_var h1.1) (compl_var h2.1)
      hne.symm hox hoy (fun e => h1' (e ▸ rfl)) (fun e => h2' (e ▸ rfl)) hxy
  · have hfx : isFirst (occurrences φ) x = false := by
      rcases h1.2 with h | h
      · simp [hfo] at h
      · exact h
    have hfy : isFirst (occurrences φ) y = false := by
      rcases h2.2 with h | h
      · simp [hfo] at h
      · exact h
    obtain ⟨z, hz, hzl, hzf⟩ := exists_first hx
    have hzx : z ≠ x := by rintro rfl; simp [hzf] at hfx
    have hzy : z ≠ y := by rintro rfl; simp [hzf] at hfy
    have hoz : o ≠ z := by
      rintro rfl
      exact compl_lit_ne h1.1 hzl
    exact no_four h3 ho hx hy hz (compl_var h1.1) (compl_var h2.1)
      (by rw [compl_var h1.1, ← hzl]) hox hoy hoz hxy hzx.symm hzy.symm

/-! ### Values -/

theorem token_symm {o o' : Occ} (h : compl o o' = true) : token o o' = token o' o := by
  have := compl_lit_ne h
  simp only [compl, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  unfold token
  cases h1 : o.lit.2 <;> cases h2 : o'.lit.2 <;> simp_all

theorem token_inj {o x o' y : Occ} (_hx : compl o x = true) (_hy : compl o' y = true)
    (h : token o x = token o' y) :
    (o.vertex = o'.vertex ∧ x.vertex = y.vertex) ∨ (o.vertex = y.vertex ∧ x.vertex = o'.vertex) := by
  unfold token at h
  cases h1 : o.lit.2 <;> cases h2 : o'.lit.2 <;> simp_all [Nat.pair_eq_pair]

theorem s1_cases (o : Occ) :
    s1 (occurrences φ) o = dummy o 1 ∨
      ∃ x ∈ occurrences φ, slot1 (occurrences φ) o x = true ∧ s1 (occurrences φ) o = token o x := by
  unfold s1
  cases h : (occurrences φ).find? (slot1 (occurrences φ) o) with
  | none => simp
  | some x =>
    right
    exact ⟨x, List.mem_of_find?_eq_some h, List.find?_some h, rfl⟩

theorem s2_cases (o : Occ) :
    s2 (occurrences φ) o = dummy o 2 ∨
      ∃ x ∈ occurrences φ, slot2 (occurrences φ) o x = true ∧ s2 (occurrences φ) o = token o x := by
  unfold s2
  cases h : (occurrences φ).find? (slot2 (occurrences φ) o) with
  | none => simp
  | some x =>
    right
    exact ⟨x, List.mem_of_find?_eq_some h, List.find?_some h, rfl⟩

theorem s1_eq {o x : Occ} (hx : x ∈ occurrences φ) (h : slot1 (occurrences φ) o x = true) :
    s1 (occurrences φ) o = token o x := by
  rcases s1_cases (φ := φ) o with h' | ⟨y, hy, hs, he⟩
  · unfold s1 at h'
    cases hf : (occurrences φ).find? (slot1 (occurrences φ) o) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd h (hf x hx)
    | some y =>
      have := List.find?_some hf
      rw [hf] at h'
      simp [dummy, token] at h'
  · rw [he, slot1_unique hy hx hs h]

theorem s2_eq (h3 : ∀ v, φ.vars.count v ≤ 3) {o x : Occ} (ho : o ∈ occurrences φ)
    (hx : x ∈ occurrences φ) (h : slot2 (occurrences φ) o x = true) :
    s2 (occurrences φ) o = token o x := by
  rcases s2_cases (φ := φ) o with h' | ⟨y, hy, hs, he⟩
  · unfold s2 at h'
    cases hf : (occurrences φ).find? (slot2 (occurrences φ) o) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd h (hf x hx)
    | some y =>
      rw [hf] at h'
      simp [dummy, token] at h'
  · rw [he, slot2_unique h3 ho hy hx hs h]

/-! ### The three properties of the tuples -/

/-- The shape of a slot value of `o`. -/
def SVal (o : Occ) (a : ℕ) : Prop :=
  a = dummy o 1 ∨ a = dummy o 2 ∨ ∃ x ∈ occurrences φ, compl o x = true ∧ a = token o x

theorem sval_s1 (o : Occ) : SVal (φ := φ) o (s1 (occurrences φ) o) := by
  rcases s1_cases (φ := φ) o with h | ⟨x, hx, hs, he⟩
  · exact Or.inl h
  · simp only [slot1, Bool.and_eq_true] at hs
    exact Or.inr (Or.inr ⟨x, hx, hs.1.1, he⟩)

theorem sval_s2 (o : Occ) : SVal (φ := φ) o (s2 (occurrences φ) o) := by
  rcases s2_cases (φ := φ) o with h | ⟨x, hx, hs, he⟩
  · exact Or.inr (Or.inl h)
  · simp only [slot2, Bool.and_eq_true] at hs
    exact Or.inr (Or.inr ⟨x, hx, hs.1, he⟩)

theorem clause_ne_sval {o o' : Occ} {a : ℕ} (h : SVal (φ := φ) o' a) : Nat.pair 0 o.clause ≠ a := by
  rcases h with rfl | rfl | ⟨x, -, -, rfl⟩ <;> simp [dummy, token, Nat.pair_eq_pair]

theorem sval_disjoint {o o' : Occ} (ho : o ∈ occurrences φ) (ho' : o' ∈ occurrences φ)
    (hne : o ≠ o') (hc : compl o o' = false) {a b : ℕ} (ha : SVal (φ := φ) o a)
    (hb : SVal (φ := φ) o' b) : a ≠ b := by
  have hdd : ∀ s s', dummy o s ≠ dummy o' s' := fun s s' h => by
    simp only [dummy, Nat.pair_eq_pair, true_and] at h
    exact hne (vertex_inj ho ho' h.1)
  have hdt : ∀ s x y, dummy x s ≠ token o' y := fun s x y => by simp [dummy, token, Nat.pair_eq_pair]
  have htd : ∀ s x y, token x y ≠ dummy o' s := fun s x y h => hdt s o' x (by
    simp only [dummy, token, Nat.pair_eq_pair] at h ⊢; omega)
  rcases ha with rfl | rfl | ⟨x, hx, hcx, rfl⟩ <;>
    rcases hb with rfl | rfl | ⟨y, hy, hcy, rfl⟩
  all_goals first | exact hdd _ _ | exact hdt _ _ _ | exact htd _ _ _ | skip
  intro h
  rcases token_inj hcx hcy h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hne (vertex_inj ho ho' h1)
  · have := vertex_inj ho hy h1
    subst this
    have := vertex_inj hx ho' h2
    subst this
    rw [compl_symm hcy] at hc
    exact Bool.noConfusion hc

theorem mem_tup {occs : List Occ} {o : Occ} {a : ℕ} :
    a ∈ tup occs o ↔ a = Nat.pair 0 o.clause ∨ a = s1 occs o ∨ a = s2 occs o := by
  simp [tup]

/-- Tuples of distinct non-conflicting occurrences share no value. -/
theorem tup_disjoint {o o' : Occ} (ho : o ∈ occurrences φ) (ho' : o' ∈ occurrences φ)
    (hne : o ≠ o') (hnc : ¬ Conf o o') {a : ℕ} (ha : a ∈ tup (occurrences φ) o) :
    a ∉ tup (occurrences φ) o' := by
  simp only [Conf, not_or, Bool.not_eq_true] at hnc
  have hcl : ∀ b, SVal (φ := φ) o b → ∀ b', SVal (φ := φ) o' b' → b ≠ b' :=
    fun b hb b' hb' => sval_disjoint ho ho' hne hnc.2 hb hb'
  intro ha'
  rw [mem_tup] at ha ha'
  rcases ha with rfl | rfl | rfl <;> rcases ha' with h | h | h
  · simp only [Nat.pair_eq_pair, true_and] at h
    exact hnc.1 h
  · exact clause_ne_sval (sval_s1 o') h
  · exact clause_ne_sval (sval_s2 o') h
  · exact clause_ne_sval (sval_s1 o) h.symm
  · exact hcl _ (sval_s1 o) _ (sval_s1 o') h
  · exact hcl _ (sval_s1 o) _ (sval_s2 o') h
  · exact clause_ne_sval (sval_s2 o) h.symm
  · exact hcl _ (sval_s2 o) _ (sval_s1 o') h
  · exact hcl _ (sval_s2 o) _ (sval_s2 o') h

/-- Tuples of conflicting occurrences share a value at a common position. -/
theorem tup_share (h3 : ∀ v, φ.vars.count v ≤ 3) {o o' : Occ} (ho : o ∈ occurrences φ)
    (ho' : o' ∈ occurrences φ) (hc : Conf o o') :
    ∃ p : ℕ, (tup (occurrences φ) o)[p]? = (tup (occurrences φ) o')[p]? ∧
      (tup (occurrences φ) o)[p]?.isSome := by
  rcases hc with hc | hc
  · exact ⟨0, by simp [tup, hc], by simp [tup]⟩
  · cases hf : (isFirst (occurrences φ) o && isFirst (occurrences φ) o')
    · have h1 : slot2 (occurrences φ) o o' = true := by simp [slot2, hc, hf]
      have h2 : slot2 (occurrences φ) o' o = true := by
        simp only [slot2, compl_symm hc, Bool.true_and, Bool.not_eq_true']
        rw [Bool.and_comm]; exact hf
      refine ⟨2, ?_, by simp [tup]⟩
      simp only [tup, List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [s2_eq h3 ho ho' h1, s2_eq h3 ho' ho h2, token_symm hc]
    · have h1 : slot1 (occurrences φ) o o' = true := by
        simp only [slot1, hc, Bool.true_and]; exact hf
      have h2 : slot1 (occurrences φ) o' o = true := by
        simp only [slot1, compl_symm hc, Bool.true_and]
        rw [Bool.and_comm]; exact hf
      refine ⟨1, ?_, by simp [tup]⟩
      simp only [tup, List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [s1_eq ho' h1, s1_eq ho h2, token_symm hc]

/-- The three values of a tuple are distinct. -/
theorem tup_nodup (_h3 : ∀ v, φ.vars.count v ≤ 3) {o : Occ} (ho : o ∈ occurrences φ) :
    (tup (occurrences φ) o).Nodup := by
  have h12 : s1 (occurrences φ) o ≠ s2 (occurrences φ) o := by
    rcases s1_cases (φ := φ) o with h | ⟨x, hx, hs, he⟩ <;>
      rcases s2_cases (φ := φ) o with h' | ⟨y, hy, hs', he'⟩
    · rw [h, h']; simp [dummy, Nat.pair_eq_pair]
    · rw [h, he']; simp [dummy, token, Nat.pair_eq_pair]
    · rw [h', he]; simp [dummy, token, Nat.pair_eq_pair]
    · rw [he, he']
      intro e
      simp only [slot1, slot2, Bool.and_eq_true, Bool.not_eq_true'] at hs hs'
      rcases token_inj hs.1.1 hs'.1 e with ⟨-, h2⟩ | ⟨h1, -⟩
      · have := vertex_inj hx hy h2
        subst this
        rw [hs.1.2, hs.2] at hs'
        simp at hs'
      · have := vertex_inj ho hy h1
        subst this
        exact compl_ne hs'.1 rfl
  simp only [tup, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  exact ⟨⟨clause_ne_sval (sval_s1 o), clause_ne_sval (sval_s2 o)⟩, h12, fun h => h⟩

end Thm61
