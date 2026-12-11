import Spec

/-!
# Variable minimization versus a containment condition

For a Boolean CRPQ of the shape

  `x —K→ y ∧ x —{a}→ x ∧ y —{b}→ y ∧ ⋀ⱼ u —Lⱼ→ v`

(with `a`, `b`, `c` fresh letters, `[c] ∈ Lⱼ`), the query is equivalent to a (U)CRPQ with
at most two variables per disjunct iff every word of `K` has a factor lying in every `Lⱼ`.
This is the argument of Theorem E.7 of the paper (variable marking by self-loops),
specialized to the case where `γ₁` is a single atom.
-/

namespace VM

open Problem

/-! ## Paths -/

section Paths

variable {V : Type} {E : V → ℕ → V → Prop}

theorem hasPath_append {s t : V} {w₁ w₂ : List ℕ} :
    HasPath E s (w₁ ++ w₂) t ↔ ∃ m, HasPath E s w₁ m ∧ HasPath E m w₂ t := by
  induction w₁ generalizing s with
  | nil =>
    constructor
    · intro h; exact ⟨s, HasPath.nil s, h⟩
    · rintro ⟨m, hm, h⟩
      cases hm
      exact h
  | cons c w₁ ih =>
    constructor
    · intro h
      cases h with
      | cons _ _ v _ _ he hp =>
        obtain ⟨m, h1, h2⟩ := ih.mp hp
        exact ⟨m, HasPath.cons _ _ _ _ _ he h1, h2⟩
    · rintro ⟨m, h1, h2⟩
      cases h1 with
      | cons _ _ v _ _ he hp =>
        exact HasPath.cons _ _ _ _ _ he (ih.mpr ⟨m, hp, h2⟩)

theorem hasPath_single {s t : V} {c : ℕ} : HasPath E s [c] t ↔ E s c t := by
  constructor
  · intro h
    cases h with
    | cons _ _ v _ _ he hp =>
      cases hp
      exact he
  · intro h
    exact HasPath.cons _ _ _ _ _ h (HasPath.nil t)

theorem hasPath_mono {E' : V → ℕ → V → Prop} (hE : ∀ p c q, E p c q → E' p c q)
    {s t : V} {w : List ℕ} (h : HasPath E s w t) : HasPath E' s w t := by
  induction h with
  | nil u => exact HasPath.nil u
  | cons u a v w x he _ ih => exact HasPath.cons _ _ _ _ _ (hE _ _ _ he) ih

/-- A path all of whose edges belong to `E'` is a path of `E'`. -/
theorem hasPath_restrict {E' : V → ℕ → V → Prop} :
    ∀ {s t : V} {w : List ℕ}, HasPath E s w t →
      (∀ w₁ c w₂ p q, w = w₁ ++ c :: w₂ → HasPath E s w₁ p → E p c q →
        HasPath E q w₂ t → E' p c q) → HasPath E' s w t := by
  intro s t w h
  induction h with
  | nil u => intro _; exact HasPath.nil u
  | cons u a v w x he hp ih =>
    intro hall
    refine HasPath.cons _ _ _ _ _ (hall [] a w u v rfl (HasPath.nil u) he hp) (ih ?_)
    intro w₁ c w₂ p q hw h1 h2 h3
    exact hall (a :: w₁) c w₂ p q (by rw [hw]; rfl) (HasPath.cons _ _ _ _ _ he h1) h2 h3

end Paths

/-! ## Words of NFAs over an alphabet -/

theorem NFA_evalFrom_empty {α σ : Type} (M : NFA α σ) (w : List α) :
    M.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [NFA.evalFrom_cons]
    have : M.stepSet ∅ c = ∅ := by
      ext q; simp
    rw [this, ih]

theorem letters_lt_of_mem_language {n : ℕ} {M : NFAData} (hM : M.OverAlphabet n)
    {w : List ℕ} (hw : w ∈ M.language) : ∀ c ∈ w, c < n := by
  have key : ∀ (w : List ℕ) (S : Set ℕ), (M.toNFA.evalFrom S w).Nonempty → ∀ c ∈ w, c < n := by
    intro w
    induction w with
    | nil => intro _ _ c hc; simp at hc
    | cons a w ih =>
      intro S hS c hc
      rw [NFA.evalFrom_cons] at hS
      have ha : a < n := by
        by_contra hna
        have : M.toNFA.stepSet S a = ∅ := by
          ext q
          simp only [NFA.mem_stepSet, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro p _ hq
          exact hna (hM _ hq)
        rw [this, NFA_evalFrom_empty] at hS
        exact Set.not_nonempty_empty hS
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact ih _ hS c hc
  obtain ⟨q, hq, hqw⟩ := hw
  exact key w _ ⟨q, hqw⟩

/-! ## The shape of the query -/

/-- The variables of a CRPQ without output: sources and targets of atoms. -/
theorem mem_vars_of_output_nil {γ : CRPQ} (h : γ.output = []) {z : ℕ} :
    z ∈ γ.vars ↔ ∃ at' ∈ γ.atoms, at'.src = z ∨ at'.tgt = z := by
  simp only [CRPQ.vars, h, List.toFinset_nil, Finset.empty_union, Finset.mem_union,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, Or.inl rfl⟩
    · exact ⟨a, ha, Or.inr rfl⟩
  · rintro ⟨a, ha, h | h⟩
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩

/-- The hypotheses on the query `γ`. -/
structure Shape (n a b c x y u v : ℕ) (K : Language ℕ) (γ : CRPQ) : Prop where
  out : γ.output = []
  alph : γ.OverAlphabet n
  hxy : x ≠ y
  hxu : x ≠ u
  hxv : x ≠ v
  hyu : y ≠ u
  hyv : y ≠ v
  huv : u ≠ v
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  atoms : ∀ at' ∈ γ.atoms,
    (at'.src = x ∧ at'.tgt = y ∧ at'.lang.language = K) ∨
    (at'.src = x ∧ at'.tgt = x ∧ at'.lang.language = {[a]}) ∨
    (at'.src = y ∧ at'.tgt = y ∧ at'.lang.language = {[b]}) ∨
    (at'.src = u ∧ at'.tgt = v ∧ [c] ∈ at'.lang.language ∧
      ∀ z ∈ at'.lang.language, z = [c] ∨ (z ≠ [] ∧ a ∉ z ∧ b ∉ z ∧ c ∉ z))
  hasK : ∃ at' ∈ γ.atoms, at'.src = x ∧ at'.tgt = y ∧ at'.lang.language = K
  hasA : ∃ at' ∈ γ.atoms, at'.src = x ∧ at'.tgt = x ∧ at'.lang.language = {[a]}
  hasB : ∃ at' ∈ γ.atoms, at'.src = y ∧ at'.tgt = y ∧ at'.lang.language = {[b]}
  hasL : ∃ at' ∈ γ.atoms, at'.src = u
  wordsK : ∀ w ∈ K, w ≠ [] ∧ a ∉ w ∧ b ∉ w ∧ c ∉ w
  ha : a < n
  hb : b < n
  hc : c < n

/-- The containment condition: every word of `K` has a factor in every `Lⱼ`. -/
def Cont (u : ℕ) (K : Language ℕ) (γ : CRPQ) : Prop :=
  ∀ w ∈ K, ∃ w₁ z w₂, w = w₁ ++ z ++ w₂ ∧ ∀ at' ∈ γ.atoms, at'.src = u → z ∈ at'.lang.language

variable {n a b c x y u v : ℕ} {K : Language ℕ} {γ : CRPQ}

/-- The atoms with source `u` are exactly the `Lⱼ` atoms. -/
theorem Shape.src_u (h : Shape n a b c x y u v K γ) {at' : Atom} (ha : at' ∈ γ.atoms)
    (hs : at'.src = u) : at'.tgt = v ∧ [c] ∈ at'.lang.language ∧
      ∀ z ∈ at'.lang.language, z = [c] ∨ (z ≠ [] ∧ a ∉ z ∧ b ∉ z ∧ c ∉ z) := by
  rcases h.atoms at' ha with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h2, h3, h4⟩
  · exact absurd (h1.symm.trans hs) h.hxu
  · exact absurd (h1.symm.trans hs) h.hxu
  · exact absurd (h1.symm.trans hs) h.hyu
  · exact ⟨h2, h3, h4⟩

/-- The query `δ₁`: the atoms of `γ` that are not `Lⱼ` atoms. -/
def delta1 (u : ℕ) (γ : CRPQ) : CRPQ := ⟨[], γ.atoms.filter fun at' => at'.src ≠ u⟩

theorem Shape.vars_delta1 (h : Shape n a b c x y u v K γ) :
    ∀ z ∈ (delta1 u γ).vars, z = x ∨ z = y := by
  intro z hz
  rw [mem_vars_of_output_nil rfl] at hz
  obtain ⟨at', hat, hz⟩ := hz
  simp only [delta1, List.mem_filter, decide_eq_true_eq] at hat
  rcases h.atoms at' hat.1 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -, -⟩
  · rcases hz with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr h2
  · rcases hz with rfl | rfl
    · exact Or.inl h1
    · exact Or.inl h2
  · rcases hz with rfl | rfl
    · exact Or.inr h1
    · exact Or.inr h2
  · exact absurd h1 hat.2

theorem Shape.numVars_delta1 (h : Shape n a b c x y u v K γ) : (delta1 u γ).numVars ≤ 2 := by
  unfold CRPQ.numVars
  have : (delta1 u γ).vars ⊆ {x, y} := by
    intro z hz
    rcases h.vars_delta1 z hz with rfl | rfl <;> simp
  exact (Finset.card_le_card this).trans (Finset.card_le_two)

theorem Shape.over_delta1 (h : Shape n a b c x y u v K γ) : (delta1 u γ).OverAlphabet n := by
  intro at' hat
  simp only [delta1, List.mem_filter] at hat
  exact h.alph at' hat.1

/-- `γ` implies `δ₁`. -/
theorem satisfies_delta1_of (hout : γ.output = []) {V : Type} {E : V → ℕ → V → Prop}
    {w : List V} (h : γ.Satisfies E w) : (delta1 u γ).Satisfies E w := by
  refine Spec.satisfies_of_rename id ?_ ?_ ?_ ?_ h
  · intro z hz
    simp only [CRPQ.vars, Finset.mem_union, List.mem_toFinset, List.mem_map] at hz ⊢
    simp only [delta1, List.not_mem_nil, false_or, List.mem_filter] at hz
    rcases hz with ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩
    · exact Or.inl (Or.inr ⟨a', ha'.1, rfl⟩)
    · exact Or.inr ⟨a', ha'.1, rfl⟩
  · simp [delta1, hout]
  · intro t h1; simp [hout] at h1
  · intro a' ha'
    simp only [delta1, List.mem_filter] at ha'
    exact ⟨a', ha'.1, rfl, rfl, rfl⟩

theorem Shape.vars (h : Shape n a b c x y u v K γ) :
    ∀ z ∈ γ.vars, z = x ∨ z = y ∨ z = u ∨ z = v := by
  intro z hz
  rw [mem_vars_of_output_nil h.out] at hz
  obtain ⟨at', hat, hz⟩ := hz
  rcases h.atoms at' hat with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    rcases hz with rfl | rfl <;> simp_all

theorem Shape.x_mem (h : Shape n a b c x y u v K γ) : x ∈ (delta1 u γ).vars := by
  obtain ⟨at', hat, h1, -, -⟩ := h.hasK
  rw [mem_vars_of_output_nil rfl]
  refine ⟨at', ?_, Or.inl h1⟩
  simp only [delta1, List.mem_filter, decide_eq_true_eq]
  exact ⟨hat, h1 ▸ h.hxu⟩

theorem Shape.y_mem (h : Shape n a b c x y u v K γ) : y ∈ (delta1 u γ).vars := by
  obtain ⟨at', hat, h1, h2, -⟩ := h.hasK
  rw [mem_vars_of_output_nil rfl]
  refine ⟨at', ?_, Or.inr h2⟩
  simp only [delta1, List.mem_filter, decide_eq_true_eq]
  exact ⟨hat, h1 ▸ h.hxu⟩

/-- Under the containment condition, `δ₁` implies `γ`. -/
theorem Shape.satisfies_of_delta1 (h : Shape n a b c x y u v K γ) (hC : Cont u K γ)
    {V : Type} {E : V → ℕ → V → Prop} (hd : (delta1 u γ).Satisfies E []) :
    γ.Satisfies E [] := by
  classical
  obtain ⟨f, -, hA⟩ := hd
  obtain ⟨aK, haK, hKs, hKt, hKl⟩ := h.hasK
  have haK' : aK ∈ (delta1 u γ).atoms := by
    simp only [delta1, List.mem_filter, decide_eq_true_eq]
    exact ⟨haK, hKs ▸ h.hxu⟩
  obtain ⟨w, hw, hp⟩ := hA aK haK'
  rw [hKl] at hw
  obtain ⟨w₁, z, w₂, rfl, hz⟩ := hC _ hw
  obtain ⟨m₂, hp1, -⟩ := hasPath_append.mp hp
  obtain ⟨m₁, -, hp12⟩ := hasPath_append.mp hp1
  have hmem : ∀ t ∈ γ.vars, t ≠ u → t ≠ v → t ∈ (delta1 u γ).vars := by
    intro t ht h1 h2
    rcases h.vars t ht with rfl | rfl | rfl | rfl
    · exact h.x_mem
    · exact h.y_mem
    · exact absurd rfl h1
    · exact absurd rfl h2
  let F : γ.vars → V := fun t =>
    if h1 : t.1 = u then m₁ else if h2 : t.1 = v then m₂ else f ⟨t.1, hmem t.1 t.2 h1 h2⟩
  refine ⟨F, by simp [h.out], fun at' hat => ?_⟩
  by_cases hsu : at'.src = u
  · obtain ⟨htv, -, -⟩ := h.src_u hat hsu
    refine ⟨z, hz at' hat hsu, ?_⟩
    have e1 : F ⟨at'.src, CRPQ.src_mem_vars hat⟩ = m₁ := by simp [F, hsu]
    have e2 : F ⟨at'.tgt, CRPQ.tgt_mem_vars hat⟩ = m₂ := by
      simp [F, htv, Ne.symm h.huv]
    rw [e1, e2]; exact hp12
  · have hat' : at' ∈ (delta1 u γ).atoms := by
      simp only [delta1, List.mem_filter, decide_eq_true_eq]
      exact ⟨hat, hsu⟩
    obtain ⟨w', hw', hp'⟩ := hA at' hat'
    refine ⟨w', hw', ?_⟩
    have hs : at'.src ≠ v := by
      intro e
      rcases h.atoms at' hat with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · exact h.hxv (h1.symm.trans e)
      · exact h.hxv (h1.symm.trans e)
      · exact h.hyv (h1.symm.trans e)
      · exact hsu h1
    have ht1 : at'.tgt ≠ u ∧ at'.tgt ≠ v := by
      rcases h.atoms at' hat with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨h0, -, -⟩
      · exact ⟨fun e => h.hyu (h1.symm.trans e), fun e => h.hyv (h1.symm.trans e)⟩
      · exact ⟨fun e => h.hxu (h1.symm.trans e), fun e => h.hxv (h1.symm.trans e)⟩
      · exact ⟨fun e => h.hyu (h1.symm.trans e), fun e => h.hyv (h1.symm.trans e)⟩
      · exact absurd h0 hsu
    have e1 : F ⟨at'.src, CRPQ.src_mem_vars hat⟩ = f ⟨at'.src, CRPQ.src_mem_vars hat'⟩ := by
      simp [F, hsu, hs]
    have e2 : F ⟨at'.tgt, CRPQ.tgt_mem_vars hat⟩ = f ⟨at'.tgt, CRPQ.tgt_mem_vars hat'⟩ := by
      simp [F, ht1.1, ht1.2]
    rw [e1, e2]; exact hp'

/-! ## The test database: a path labelled `w`, marked at both ends, and a `c`-loop -/

section PathDB

variable (w : List ℕ) (a b c : ℕ)

/-- The path `0 —w→ |w|` with an `a`-loop on `0`, a `b`-loop on `|w|`, and an isolated
vertex `|w| + 1` with a `c`-loop. -/
def pathDB (i : Fin (w.length + 2)) (l : ℕ) (j : Fin (w.length + 2)) : Prop :=
  (i.val < w.length ∧ j.val = i.val + 1 ∧ w[i.val]? = some l) ∨
    (i.val = 0 ∧ j.val = 0 ∧ l = a) ∨
    (i.val = w.length ∧ j.val = w.length ∧ l = b) ∨
    (i.val = w.length + 1 ∧ j.val = w.length + 1 ∧ l = c)

variable {w a b c}

theorem pathDB_into_zero (hw : w ≠ []) {p q : Fin (w.length + 2)} {z : List ℕ}
    (h : HasPath (pathDB w a b c) p z q) (hq : q.val = 0) : p.val = 0 := by
  have hl : 0 < w.length := List.length_pos_iff.mpr hw
  induction h with
  | nil _ => exact hq
  | cons p l p' z q he _ ih =>
    have := ih hq
    rcases he with ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> omega

theorem pathDB_from_end (hw : w ≠ []) {p q : Fin (w.length + 2)} {z : List ℕ}
    (h : HasPath (pathDB w a b c) p z q) (hp : p.val = w.length) : q.val = w.length := by
  have hl : 0 < w.length := List.length_pos_iff.mpr hw
  induction h with
  | nil _ => exact hp
  | cons p l p' z q he _ ih =>
    apply ih
    rcases he with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -, -⟩ <;> omega

theorem pathDB_into_extra {p q : Fin (w.length + 2)} {z : List ℕ}
    (h : HasPath (pathDB w a b c) p z q) (hq : q.val = w.length + 1) :
    p.val = w.length + 1 := by
  induction h with
  | nil _ => exact hq
  | cons p l p' z q he _ ih =>
    have := ih hq
    rcases he with ⟨h1, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -, -⟩ <;> omega

theorem pathDB_edge_extra {p q : Fin (w.length + 2)} {l : ℕ} (he : pathDB w a b c p l q)
    (hp : p.val = w.length + 1) : l = c ∧ q.val = w.length + 1 := by
  rcases he with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h2, h3⟩
  · omega
  · omega
  · omega
  · exact ⟨h3, h2⟩

theorem pathDB_segment
    {p q : Fin (w.length + 2)} {z : List ℕ}
    (h : HasPath (pathDB w a b c) p z q) (hp : p.val ≤ w.length)
    (hz : ∀ l ∈ z, l ≠ a ∧ l ≠ b ∧ l ≠ c) :
    q.val = p.val + z.length ∧ q.val ≤ w.length ∧ z = (w.drop p.val).take z.length := by
  induction h with
  | nil p => simp [hp]
  | cons p l p' z q he _ ih =>
    have hl := hz l (List.mem_cons_self ..)
    rcases he with ⟨h1, h2, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · obtain ⟨e1, e2, e3⟩ := ih (by omega) (fun l' hl' => hz l' (List.mem_cons_of_mem _ hl'))
      refine ⟨by simp [e1, h2]; omega, e2, ?_⟩
      rw [List.drop_eq_getElem_cons h1]
      have : w[p.val] = l := by
        rw [List.getElem?_eq_getElem h1] at h3; exact Option.some.inj h3
      rw [this, h2] at *
      simp only [List.length_cons, List.take_succ_cons]
      rw [← e3]
    · exact absurd h3 hl.1
    · exact absurd h3 hl.2.1
    · exact absurd h3 hl.2.2

theorem pathDB_suffix : ∀ (k : ℕ) (hk : k ≤ w.length),
    HasPath (pathDB w a b c) ⟨w.length - k, by omega⟩ (w.drop (w.length - k))
      ⟨w.length, by omega⟩
  | 0, _ => by simpa using HasPath.nil _
  | k + 1, hk => by
    have hlt : w.length - (k + 1) < w.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    refine HasPath.cons _ _ ⟨w.length - k, by omega⟩ _ _ ?_ ?_
    · exact Or.inl ⟨hlt, by simp; omega, List.getElem?_eq_getElem hlt⟩
    · have := pathDB_suffix k (by omega)
      have e : w.length - (k + 1) + 1 = w.length - k := by omega
      rw [e]; exact this

theorem pathDB_full : HasPath (pathDB w a b c) ⟨0, by omega⟩ w ⟨w.length, by omega⟩ := by
  have := pathDB_suffix (w := w) (a := a) (b := b) (c := c) w.length le_rfl
  simpa using this

end PathDB

/-- **The converse**: if `γ` is equivalent to a UCRPQ with at most two variables per
disjunct, the containment condition holds. -/
theorem Shape.cont_of_equiv (h : Shape n a b c x y u v K γ) (Δ : UCRPQ)
    (hΔ : ∀ ζ ∈ Δ.disjuncts, ζ.numVars ≤ 2) (heq : UCRPQ.Equiv n ⟨0, [γ]⟩ Δ) :
    Cont u K γ := by
  classical
  intro w hwK
  by_contra hno
  push Not at hno
  obtain ⟨hwne, haw, hbw, hcw⟩ := h.wordsK w hwK
  have hlen : 0 < w.length := List.length_pos_iff.mpr hwne
  set D := pathDB w a b c with hDdef
  -- the database is over the alphabet
  have hwlt : ∀ l ∈ w, l < n := by
    obtain ⟨aK, haK, -, -, hKl⟩ := h.hasK
    exact letters_lt_of_mem_language (h.alph aK haK) (hKl ▸ hwK)
  have hD : IsGraphDB n (w.length + 2) D := by
    intro i l j hij
    rcases hij with ⟨h1, -, h3⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact hwlt l (List.mem_of_getElem? h3)
    · exact h.ha
    · exact h.hb
    · exact h.hc
  -- it satisfies `γ`
  let f : γ.vars → Fin (w.length + 2) := fun t =>
    if t.1 = x then ⟨0, by omega⟩ else if t.1 = y then ⟨w.length, by omega⟩
    else ⟨w.length + 1, by omega⟩
  have hfu : ∀ t (ht : t ∈ γ.vars), t = u ∨ t = v → f ⟨t, ht⟩ = ⟨w.length + 1, by omega⟩ := by
    intro t ht htuv
    rcases htuv with rfl | rfl
    · simp [f, Ne.symm h.hxu, Ne.symm h.hyu]
    · simp [f, Ne.symm h.hxv, Ne.symm h.hyv]
  have hsatD : γ.Satisfies D [] := by
    refine ⟨f, by simp [h.out], fun at' hat => ?_⟩
    rcases h.atoms at' hat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩
    · refine ⟨w, h3 ▸ hwK, ?_⟩
      have e1 : f ⟨at'.src, CRPQ.src_mem_vars hat⟩ = ⟨0, by omega⟩ := by simp [f, h1]
      have e2 : f ⟨at'.tgt, CRPQ.tgt_mem_vars hat⟩ = ⟨w.length, by omega⟩ := by
        simp [f, h2, Ne.symm h.hxy]
      rw [e1, e2]; exact pathDB_full
    · refine ⟨[a], by rw [h3]; rfl, ?_⟩
      have e1 : f ⟨at'.src, CRPQ.src_mem_vars hat⟩ = ⟨0, by omega⟩ := by simp [f, h1]
      have e2 : f ⟨at'.tgt, CRPQ.tgt_mem_vars hat⟩ = ⟨0, by omega⟩ := by simp [f, h2]
      rw [e1, e2, hasPath_single]
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · refine ⟨[b], by rw [h3]; rfl, ?_⟩
      have e1 : f ⟨at'.src, CRPQ.src_mem_vars hat⟩ = ⟨w.length, by omega⟩ := by
        simp [f, h1, Ne.symm h.hxy]
      have e2 : f ⟨at'.tgt, CRPQ.tgt_mem_vars hat⟩ = ⟨w.length, by omega⟩ := by
        simp [f, h2, Ne.symm h.hxy]
      rw [e1, e2, hasPath_single]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · refine ⟨[c], h3, ?_⟩
      rw [hfu _ _ (Or.inl h1), hfu _ _ (Or.inr h2), hasPath_single]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  -- hence it satisfies a disjunct `ζ` of `Δ`
  have hΔD : Δ.Satisfies D [] := (heq.2 _ D hD [] (by rfl)).mp ⟨γ, List.mem_singleton_self _, hsatD⟩
  obtain ⟨ζ, hζ, fζ, hζout, hζA⟩ := hΔD
  -- the sub-database of the edges used by the witnessing paths of `ζ`
  let E' : Fin (w.length + 2) → ℕ → Fin (w.length + 2) → Prop := fun p l q =>
    D p l q ∧ ∃ at' ∈ ζ.atoms, ∃ (hat : at' ∈ ζ.atoms) (w₁ w₂ : List ℕ),
      HasPath D (fζ ⟨at'.src, CRPQ.src_mem_vars hat⟩) w₁ p ∧
      HasPath D q w₂ (fζ ⟨at'.tgt, CRPQ.tgt_mem_vars hat⟩)
  have hE'D : ∀ p l q, E' p l q → D p l q := fun _ _ _ he => he.1
  have hE' : IsGraphDB n (w.length + 2) E' := fun i l j he => hD i l j he.1
  have hsatE'ζ : ζ.Satisfies E' [] := by
    refine ⟨fζ, hζout, fun at' hat => ?_⟩
    obtain ⟨w', hw', hp'⟩ := hζA at' hat
    refine ⟨w', hw', hasPath_restrict hp' ?_⟩
    intro w₁ l w₂ p q _ h1 h2 h3
    exact ⟨h2, at', hat, hat, w₁, w₂, h1, h3⟩
  have hsatE' : γ.Satisfies E' [] := by
    obtain ⟨γ', hγ', hs⟩ := (heq.2 _ E' hE' [] (by rfl)).mpr ⟨ζ, hζ, hsatE'ζ⟩
    rw [List.mem_singleton.mp hγ'] at hs
    exact hs
  obtain ⟨g, -, hgA⟩ := hsatE'
  -- the `a`-loop
  obtain ⟨aA, haA, hAs, hAt, hAl⟩ := h.hasA
  obtain ⟨wa, hwa, hpa⟩ := hgA aA haA
  have hwa' : wa = [a] := by rw [hAl] at hwa; exact hwa
  subst hwa'
  have eA : (⟨aA.tgt, CRPQ.tgt_mem_vars haA⟩ : γ.vars) = ⟨aA.src, CRPQ.src_mem_vars haA⟩ :=
    Subtype.ext (by simp [hAs, hAt])
  rw [eA, hasPath_single] at hpa
  obtain ⟨hDa, at₁, -, hat₁, w₁, -, hp₁, -⟩ := hpa
  have hgx : (g ⟨aA.src, CRPQ.src_mem_vars haA⟩).val = 0 := by
    rcases hDa with ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · omega
    · exact h1
    · exact absurd h3 h.hab
    · exact absurd h3 h.hac
  have hs₁ := pathDB_into_zero hwne hp₁ hgx
  -- the `b`-loop
  obtain ⟨bA, hbA, hBs, hBt, hBl⟩ := h.hasB
  obtain ⟨wb, hwb, hpb⟩ := hgA bA hbA
  have hwb' : wb = [b] := by rw [hBl] at hwb; exact hwb
  subst hwb'
  have eB : (⟨bA.tgt, CRPQ.tgt_mem_vars hbA⟩ : γ.vars) = ⟨bA.src, CRPQ.src_mem_vars hbA⟩ :=
    Subtype.ext (by simp [hBs, hBt])
  rw [eB, hasPath_single] at hpb
  obtain ⟨hDb, at₂, -, hat₂, -, w₂, -, hp₂⟩ := hpb
  have hgy : (g ⟨bA.src, CRPQ.src_mem_vars hbA⟩).val = w.length := by
    rcases hDb with ⟨-, h2, -⟩ | ⟨-, -, h3⟩ | ⟨h1, -, -⟩ | ⟨-, -, h3⟩
    · omega
    · exact absurd h3.symm h.hab
    · exact h1
    · exact absurd h3 h.hbc
  have ht₂ := pathDB_from_end hwne hp₂ hgy
  -- the `Lⱼ` atoms
  obtain ⟨aL, haL, hLs⟩ := h.hasL
  obtain ⟨hLt, -, hLw⟩ := h.src_u haL hLs
  have memu : u ∈ γ.vars := hLs ▸ CRPQ.src_mem_vars haL
  have memv : v ∈ γ.vars := hLt ▸ CRPQ.tgt_mem_vars haL
  set G := g ⟨u, memu⟩ with hG
  set H := g ⟨v, memv⟩ with hH
  have hpathL : ∀ at' ∈ γ.atoms, at'.src = u → ∃ z ∈ at'.lang.language, HasPath E' G z H ∧
      (z = [c] ∨ (z ≠ [] ∧ a ∉ z ∧ b ∉ z ∧ c ∉ z)) := by
    intro at' hat hs
    obtain ⟨ht, -, hw⟩ := h.src_u hat hs
    obtain ⟨z, hz, hp⟩ := hgA at' hat
    have e1 : (⟨at'.src, CRPQ.src_mem_vars hat⟩ : γ.vars) = ⟨u, memu⟩ := Subtype.ext hs
    have e2 : (⟨at'.tgt, CRPQ.tgt_mem_vars hat⟩ : γ.vars) = ⟨v, memv⟩ := Subtype.ext ht
    rw [e1, e2] at hp
    exact ⟨z, hz, hp, hw z hz⟩
  obtain ⟨zL, hzL, hpL, hzLw⟩ := hpathL aL haL hLs
  by_cases hgu : G.val ≤ w.length
  · -- the `Lⱼ` paths all read the same factor of `w`
    have hseg : ∀ z, HasPath E' G z H → (z = [c] ∨ (z ≠ [] ∧ a ∉ z ∧ b ∉ z ∧ c ∉ z)) →
        H.val = G.val + z.length ∧ H.val ≤ w.length ∧ z = (w.drop G.val).take z.length := by
      intro z hp hz
      rcases hz with rfl | ⟨-, hza, hzb, hzc⟩
      · exfalso
        rw [hasPath_single] at hp
        rcases hE'D _ _ _ hp with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨h1, -, -⟩
        · exact hcw (List.mem_of_getElem? h3)
        · exact h.hac h3.symm
        · exact h.hbc h3.symm
        · omega
      · refine pathDB_segment (hasPath_mono hE'D hp) hgu fun l hl => ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hza hl
        · rintro rfl; exact hzb hl
        · rintro rfl; exact hzc hl
    obtain ⟨hHG, hHle, -⟩ := hseg zL hpL hzLw
    obtain ⟨at', hat', hs', hnot⟩ := hno (w.take G.val) ((w.drop G.val).take (H.val - G.val))
      (w.drop H.val) (by
        have e : H.val = G.val + (H.val - G.val) := by omega
        conv_lhs => rw [← List.take_append_drop G.val w,
          ← List.take_append_drop (H.val - G.val) (w.drop G.val)]
        rw [List.drop_drop, List.append_assoc, ← e])
    obtain ⟨z, hz, hp, hzw⟩ := hpathL at' hat' hs'
    obtain ⟨e1, -, e3⟩ := hseg z hp hzw
    apply hnot
    have : z.length = H.val - G.val := by omega
    rw [← this, ← e3]
    exact hz
  · -- the `Lⱼ` paths start on the extra vertex
    have hgu' : G.val = w.length + 1 := by have := G.2; omega
    have hzne : zL ≠ [] := by
      rcases hzLw with rfl | ⟨hne, -⟩
      · simp
      · exact hne
    obtain ⟨l, zL', rfl⟩ := List.exists_cons_of_ne_nil hzne
    cases hpL with
    | cons _ _ p' _ _ he _ =>
      obtain ⟨-, at₃, -, hat₃, w₃, -, hp₃, -⟩ := he
      have hs₃ := pathDB_into_extra hp₃ hgu'
      -- three distinct variables in `ζ`
      have hcard := hΔ ζ hζ
      unfold CRPQ.numVars at hcard
      have h12 : at₁.src ≠ at₂.tgt := by
        intro e
        have := congrArg (fun t => (fζ t).val)
          (Subtype.ext e : (⟨at₁.src, CRPQ.src_mem_vars hat₁⟩ : ζ.vars) =
            ⟨at₂.tgt, CRPQ.tgt_mem_vars hat₂⟩)
        omega
      have h13 : at₁.src ≠ at₃.src := by
        intro e
        have := congrArg (fun t => (fζ t).val)
          (Subtype.ext e : (⟨at₁.src, CRPQ.src_mem_vars hat₁⟩ : ζ.vars) =
            ⟨at₃.src, CRPQ.src_mem_vars hat₃⟩)
        omega
      have h23 : at₂.tgt ≠ at₃.src := by
        intro e
        have := congrArg (fun t => (fζ t).val)
          (Subtype.ext e : (⟨at₂.tgt, CRPQ.tgt_mem_vars hat₂⟩ : ζ.vars) =
            ⟨at₃.src, CRPQ.src_mem_vars hat₃⟩)
        omega
      have hsub : ({at₁.src, at₂.tgt, at₃.src} : Finset ℕ) ⊆ ζ.vars := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact CRPQ.src_mem_vars hat₁
        · exact CRPQ.tgt_mem_vars hat₂
        · exact CRPQ.src_mem_vars hat₃
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_eq_three.mpr ⟨_, _, _, h12, h13, h23, rfl⟩] at h3
      omega

/-- The instance: alphabet `{0, …, n-1}`, the query `γ` alone, the bound `2`. -/
def inst (n : ℕ) (γ : CRPQ) : Instance := ⟨n, ⟨0, [γ]⟩, 2⟩

theorem Shape.equiv_delta1 (h : Shape n a b c x y u v K γ) (hC : Cont u K γ) :
    UCRPQ.Equiv n ⟨0, [γ]⟩ (delta1 u γ).toUCRPQ := by
  refine ⟨rfl, fun m E _ w hw => ?_⟩
  have hw' : w = [] := List.length_eq_zero_iff.mp hw
  subst hw'
  constructor
  · rintro ⟨γ', hγ', hs⟩
    rw [List.mem_singleton.mp hγ'] at hs
    exact ⟨_, List.mem_singleton_self _, satisfies_delta1_of h.out hs⟩
  · rintro ⟨δ', hδ', hs⟩
    rw [List.mem_singleton.mp hδ'] at hs
    exact ⟨_, List.mem_singleton_self _, h.satisfies_of_delta1 hC hs⟩

theorem Shape.wellFormed (h : Shape n a b c x y u v K γ) :
    UCRPQ.WellFormed n ⟨0, [γ]⟩ := by
  intro γ' hγ'
  rw [List.mem_singleton.mp hγ']
  exact ⟨by simp [h.out], h.alph⟩

/-- **Variable minimization against containment**, for both classes of queries. -/
theorem Shape.isYes_iff (h : Shape n a b c x y u v K γ) (q : Param) :
    IsYes q (inst n γ) ↔ Cont u K γ := by
  cases q
  · constructor
    · rintro ⟨-, -, δ, -, hδ, heq⟩
      refine h.cont_of_equiv δ.toUCRPQ (fun ζ hζ => ?_) heq
      rw [List.mem_singleton.mp hζ]; exact hδ
    · intro hC
      exact ⟨rfl, h.wellFormed, delta1 u γ, h.over_delta1, h.numVars_delta1, h.equiv_delta1 hC⟩
  · constructor
    · rintro ⟨-, Δ, -, hΔ, heq⟩
      exact h.cont_of_equiv Δ hΔ heq
    · intro hC
      refine ⟨h.wellFormed, (delta1 u γ).toUCRPQ, ?_, ?_, h.equiv_delta1 hC⟩
      · intro γ' hγ'
        rw [List.mem_singleton.mp hγ']
        exact ⟨rfl, h.over_delta1⟩
      · intro γ' hγ'
        rw [List.mem_singleton.mp hγ']
        exact h.numVars_delta1

end VM
