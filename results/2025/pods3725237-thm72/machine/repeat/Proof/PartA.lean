import Proof.NFABasic

/-!
# From "factor containment" to variable minimization (Part A)

Following the proof of Theorem E.7 of the paper (variable minimization is harder than
containment), specialized to containment instances of the shape

  `γ₁() = x —K→ y`  ⊆?  `γ₂() = ⋀_{L ∈ Ls} x' —L→ y'`,

which holds iff every word of `K` has a factor in every `L ∈ Ls` (simultaneously).
The instance is `δ₁ ∧ γ₂` with `δ₁ = γ₁ ∧ x —{A}→ x ∧ y —{B}→ y` for fresh letters `A, B`,
and bound `2 = ‖δ₁‖_var`.
-/

namespace PartA

open Problem Problem.NFAData

/-! ## Paths -/

theorem hasPath_append {V : Type} {E : V → ℕ → V → Prop} {x y : V} {w₁ w₂ : List ℕ} :
    HasPath E x (w₁ ++ w₂) y ↔ ∃ z, HasPath E x w₁ z ∧ HasPath E z w₂ y := by
  induction w₁ generalizing x with
  | nil =>
    constructor
    · intro h; exact ⟨x, .nil x, h⟩
    · rintro ⟨z, hz, h⟩
      cases hz
      exact h
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | cons _ _ v _ _ he hp =>
        obtain ⟨z, h1, h2⟩ := ih.mp hp
        exact ⟨z, .cons _ _ _ _ _ he h1, h2⟩
    · rintro ⟨z, hz, h⟩
      cases hz with
      | cons _ _ v _ _ he hp =>
        exact .cons _ _ _ _ _ he (ih.mpr ⟨z, hp, h⟩)

/-- Paths in a graph on `Fin m` are paths in the underlying graph on `ℕ`. -/
theorem hasPath_fin_iff {m : ℕ} {D : ℕ → ℕ → ℕ → Prop}
    (hD : ∀ p c q, D p c q → q < m) {u v : Fin m} {w : List ℕ} :
    HasPath (fun (a : Fin m) c (b : Fin m) => D a c b) u w v ↔ HasPath D u.val w v.val := by
  constructor
  · intro h
    induction h with
    | nil u => exact .nil _
    | cons u a v w x he _ ih => exact .cons _ _ _ _ _ he ih
  · intro h
    suffices H : ∀ (a b : ℕ) (x : List ℕ), HasPath D a x b → ∀ (u v : Fin m), u.val = a →
        v.val = b → HasPath (fun (a : Fin m) c (b : Fin m) => D a c b) u x v from
      H _ _ _ h u v rfl rfl
    intro a b x hab
    induction hab with
    | nil x =>
      intro u v hu hv
      have : u = v := Fin.ext (hu.trans hv.symm)
      subst this
      exact .nil _
    | cons x a y w z he hp ih =>
      intro u v hu hv
      have hy : y < m := hD _ _ _ he
      refine .cons _ _ ⟨y, hy⟩ _ _ ?_ (ih ⟨y, hy⟩ v rfl hv)
      simp only [hu]
      exact he

theorem hasPath_le {D : ℕ → ℕ → ℕ → Prop} (hmono : ∀ p c q, D p c q → p ≤ q)
    {u v : ℕ} {w : List ℕ} (h : HasPath D u w v) : u ≤ v := by
  induction h with
  | nil => exact le_rfl
  | cons u a y w x he _ ih => exact le_trans (hmono _ _ _ he) ih

theorem hasPath_transfer {D D' : ℕ → ℕ → ℕ → Prop} (hmono : ∀ p c q, D p c q → p ≤ q)
    {u v : ℕ} {w : List ℕ} (h : HasPath D u w v)
    (hDD' : ∀ p c q, u ≤ p → q ≤ v → D p c q → D' p c q) : HasPath D' u w v := by
  induction h with
  | nil x => exact .nil x
  | cons x a y w z he hp ih =>
    have hyz := hasPath_le hmono hp
    exact .cons _ _ _ _ _ (hDD' _ _ _ le_rfl hyz he)
      (ih fun p c q hp' hq' hd => hDD' p c q (le_trans (hmono _ _ _ he) hp') hq' hd)

theorem hasPath_stay {D : ℕ → ℕ → ℕ → Prop} {X : ℕ} (hX : ∀ p c q, D p c q → p ≤ X → q ≤ X)
    {u v : ℕ} {w : List ℕ} (h : HasPath D u w v) (hu : u ≤ X) : v ≤ X := by
  induction h with
  | nil => exact hu
  | cons x a y w z he _ ih => exact ih (hX _ _ _ he hu)

theorem hasPath_of_steps {D : ℕ → ℕ → ℕ → Prop} (u : List ℕ) (o : ℕ)
    (h : ∀ j (hj : j < u.length), D (o + j) u[j] (o + j + 1)) :
    HasPath D o u (o + u.length) := by
  induction u generalizing o with
  | nil => simpa using HasPath.nil (E := D) o
  | cons a u ih =>
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have := ih (o + 1) (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    refine .cons _ _ _ _ _ h0 ?_
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-! ## Boolean satisfaction with total assignments -/

/-- Satisfaction of a Boolean CRPQ with an assignment defined on all of `ℕ`. -/
def SatB (γ : CRPQ) {V : Type} (E : V → ℕ → V → Prop) : Prop :=
  ∃ g : ℕ → V, ∀ a ∈ γ.atoms, ∃ w ∈ a.lang.language, HasPath E (g a.src) w (g a.tgt)

theorem satisfies_iff_satB {γ : CRPQ} (hout : γ.output = []) {V : Type} [Nonempty V]
    (E : V → ℕ → V → Prop) : γ.Satisfies E [] ↔ SatB γ E := by
  obtain ⟨out, atoms⟩ := γ
  simp only at hout
  subst hout
  classical
  constructor
  · rintro ⟨f, -, hf⟩
    refine ⟨fun z => if h : z ∈ CRPQ.vars ⟨[], atoms⟩ then f ⟨z, h⟩ else Classical.arbitrary V,
      fun a ha => ?_⟩
    obtain ⟨w, hw, hp⟩ := hf a ha
    refine ⟨w, hw, ?_⟩
    simp only [dif_pos (CRPQ.src_mem_vars ha), dif_pos (CRPQ.tgt_mem_vars ha)]
    exact hp
  · rintro ⟨g, hg⟩
    exact ⟨fun z => g z.1, by simp, fun a ha => hg a ha⟩

theorem not_satisfies_of_isEmpty {γ : CRPQ} {V : Type} [IsEmpty V] (E : V → ℕ → V → Prop)
    (u : List V) {z : ℕ} (hz : z ∈ γ.vars) : ¬ γ.Satisfies E u := by
  rintro ⟨f, -, -⟩
  exact IsEmpty.false (f ⟨z, hz⟩)

/-! ## The instance -/

/-- The atoms of `δ₁ = x —K→ y ∧ x —{A}→ x ∧ y —{B}→ y`, with `x = 0` and `y = 1`. -/
def deltaAtoms (K : NFAData) (A B : ℕ) : List Atom :=
  [⟨0, K, 1⟩, ⟨0, letter A, 0⟩, ⟨1, letter B, 1⟩]

/-- `δ₁` as a Boolean CRPQ. -/
def delta (n₀ : ℕ) (K : NFAData) : CRPQ := ⟨[], deltaAtoms K n₀ (n₀ + 1)⟩

/-- The query `δ₁ ∧ γ₂`, with `x' = 2` and `y' = 3`. -/
def query (n₀ : ℕ) (K : NFAData) (Ls : List NFAData) : CRPQ :=
  ⟨[], deltaAtoms K n₀ (n₀ + 1) ++ Ls.map fun L => ⟨2, L, 3⟩⟩

/-- The instance of variable minimization built from `K` and `Ls`. -/
def inst (n₀ : ℕ) (K : NFAData) (Ls : List NFAData) : Instance :=
  ⟨n₀ + 2, ⟨0, [query n₀ K Ls]⟩, 2⟩

/-- Every word of `K` has a factor which lies in every `L ∈ Ls`. -/
def FactorContained (K : NFAData) (Ls : List NFAData) : Prop :=
  ∀ w ∈ K.language, ∃ pre u suf, w = pre ++ u ++ suf ∧ ∀ L ∈ Ls, u ∈ L.language

/-- Hypotheses on the containment instance. -/
structure Hyp (n₀ : ℕ) (K : NFAData) (Ls : List NFAData) : Prop where
  K_over : K.OverAlphabet n₀
  Ls_over : ∀ L ∈ Ls, L.OverAlphabet n₀
  nil_not_mem : [] ∉ K.language
  witness : ∃ w₀ : List ℕ, (∀ a ∈ w₀, a < n₀) ∧ ∀ L ∈ Ls, w₀ ∈ L.language

theorem zero_mem_vars_query (n₀ : ℕ) (K : NFAData) (Ls : List NFAData) :
    0 ∈ (query n₀ K Ls).vars :=
  CRPQ.src_mem_vars (a := ⟨0, K, 1⟩) (by simp [query, deltaAtoms])

theorem zero_mem_vars_delta (n₀ : ℕ) (K : NFAData) : 0 ∈ (delta n₀ K).vars :=
  CRPQ.src_mem_vars (a := ⟨0, K, 1⟩) (by simp [delta, deltaAtoms])

theorem numVars_delta (n₀ : ℕ) (K : NFAData) : (delta n₀ K).numVars = 2 := by
  have : (delta n₀ K).vars = {0, 1} := by
    ext z
    simp [delta, deltaAtoms, CRPQ.vars]
  simp [CRPQ.numVars, this]

theorem query_wellFormed {n₀ : ℕ} {K : NFAData} {Ls : List NFAData} (h : Hyp n₀ K Ls) :
    UCRPQ.WellFormed (n₀ + 2) ⟨0, [query n₀ K Ls]⟩ := by
  intro γ hγ
  simp only [List.mem_singleton] at hγ
  subst hγ
  refine ⟨rfl, fun a ha => ?_⟩
  simp only [query, deltaAtoms, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_map] at ha
  rcases ha with rfl | rfl | rfl | ⟨L, hL, rfl⟩
  · exact h.K_over.mono (by omega)
  · exact letter_overAlphabet (by omega)
  · exact letter_overAlphabet (by omega)
  · exact (h.Ls_over L hL).mono (by omega)

theorem delta_overAlphabet {n₀ : ℕ} {K : NFAData} {Ls : List NFAData} (h : Hyp n₀ K Ls) :
    (delta n₀ K).OverAlphabet (n₀ + 2) := by
  intro a ha
  simp only [delta, deltaAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact h.K_over.mono (by omega)
  · exact letter_overAlphabet (by omega)
  · exact letter_overAlphabet (by omega)

/-! ## Containment implies a yes-instance -/

theorem satB_query_iff_delta {n₀ : ℕ} {K : NFAData} {Ls : List NFAData}
    (hc : FactorContained K Ls) {V : Type} (E : V → ℕ → V → Prop) :
    SatB (query n₀ K Ls) E ↔ SatB (delta n₀ K) E := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, fun a ha => hg a (by simp only [query, delta] at ha ⊢; exact List.mem_append_left _ ha)⟩
  · rintro ⟨g, hg⟩
    obtain ⟨w, hw, hp⟩ := hg ⟨0, K, 1⟩ (by simp [delta, deltaAtoms])
    obtain ⟨pre, u, suf, rfl, hu⟩ := hc w hw
    obtain ⟨z₂, hz, h3⟩ := hasPath_append.mp hp
    obtain ⟨z₁, h1, h2⟩ := hasPath_append.mp hz
    refine ⟨fun i => if i = 2 then z₁ else if i = 3 then z₂ else g i, fun a ha => ?_⟩
    simp only [query, List.mem_append, List.mem_map] at ha
    rcases ha with ha | ⟨L, hL, rfl⟩
    · obtain ⟨w', hw', hp'⟩ := hg a (by simpa [delta] using ha)
      simp only [deltaAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
      refine ⟨w', hw', ?_⟩
      rcases ha with rfl | rfl | rfl <;> simpa using hp'
    · exact ⟨u, hu L hL, by simpa using h2⟩

theorem isYes_of_factorContained {n₀ : ℕ} {K : NFAData} {Ls : List NFAData}
    (h : Hyp n₀ K Ls) (hc : FactorContained K Ls) (q : Param) : IsYes q (inst n₀ K Ls) := by
  have hequiv : UCRPQ.Equiv (n₀ + 2) ⟨0, [query n₀ K Ls]⟩ (delta n₀ K).toUCRPQ := by
    refine ⟨rfl, fun m E _ u hu => ?_⟩
    simp only [List.length_eq_zero_iff] at hu
    subst hu
    simp only [UCRPQ.Satisfies, CRPQ.toUCRPQ, List.mem_singleton, exists_eq_left]
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact iff_of_false (not_satisfies_of_isEmpty E [] (zero_mem_vars_query n₀ K Ls))
        (not_satisfies_of_isEmpty E [] (zero_mem_vars_delta n₀ K))
    · rw [satisfies_iff_satB rfl, satisfies_iff_satB rfl]
      exact satB_query_iff_delta hc E
  cases q with
  | crpq =>
    exact ⟨rfl, query_wellFormed h, delta n₀ K, delta_overAlphabet h,
      (numVars_delta n₀ K).le, hequiv⟩
  | ucrpq =>
    refine ⟨query_wellFormed h, (delta n₀ K).toUCRPQ, ?_, ?_, hequiv⟩
    · intro γ hγ
      simp only [CRPQ.toUCRPQ, List.mem_singleton] at hγ
      subst hγ
      exact ⟨rfl, delta_overAlphabet h⟩
    · intro γ hγ
      simp only [CRPQ.toUCRPQ, List.mem_singleton] at hγ
      subst hγ
      exact (numVars_delta n₀ K).le

/-! ## The test databases -/

section DB

variable (n₀ : ℕ) (w w₀ : List ℕ)

/-- Edges of the test database: the path labelled `w` on `0, …, |w|`, an `A`-loop on `0` (if
`α`), a `B`-loop on `|w|` (if `β`), and the path labelled `w₀` on `|w|+1, …, |w|+1+|w₀|` (if
`γ`). -/
def DE (α β γ : Prop) (p c q : ℕ) : Prop :=
  (p < w.length ∧ q = p + 1 ∧ w[p]? = some c) ∨
  (α ∧ p = 0 ∧ q = 0 ∧ c = n₀) ∨
  (β ∧ p = w.length ∧ q = w.length ∧ c = n₀ + 1) ∨
  (γ ∧ w.length + 1 ≤ p ∧ p < w.length + 1 + w₀.length ∧ q = p + 1 ∧
    w₀[p - (w.length + 1)]? = some c)

/-- Number of nodes. -/
def nn : ℕ := w.length + 1 + w₀.length + 1

/-- The test database on `Fin (nn w w₀)`. -/
def DB (α β γ : Prop) : Fin (nn w w₀) → ℕ → Fin (nn w w₀) → Prop :=
  fun a c b => DE n₀ w w₀ α β γ a c b

variable {n₀ w w₀}

theorem DE_mono {α β γ : Prop} : ∀ p c q, DE n₀ w w₀ α β γ p c q → p ≤ q := by
  intro p c q h
  rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;> omega

theorem DE_lt {α β γ : Prop} : ∀ p c q, DE n₀ w w₀ α β γ p c q → q < nn w w₀ := by
  intro p c q h
  unfold nn
  rcases h with ⟨h, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, -, h, rfl, -⟩ <;> omega

theorem DE_stay {α β γ : Prop} : ∀ p c q, DE n₀ w w₀ α β γ p c q → p ≤ w.length →
    q ≤ w.length := by
  intro p c q h hp
  rcases h with ⟨h, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, h, -, rfl, -⟩ <;> omega

theorem DB_hasPath_iff {α β γ : Prop} {u v : Fin (nn w w₀)} {x : List ℕ} :
    HasPath (DB n₀ w w₀ α β γ) u x v ↔ HasPath (DE n₀ w w₀ α β γ) u.val x v.val :=
  hasPath_fin_iff DE_lt

theorem DB_isGraphDB {α β γ : Prop} (hw : ∀ a ∈ w, a < n₀) (hw₀ : ∀ a ∈ w₀, a < n₀) :
    IsGraphDB (n₀ + 2) (nn w w₀) (DB n₀ w w₀ α β γ) := by
  intro u c v h
  rcases h with ⟨-, -, h⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, h⟩
  · have := hw c (List.mem_of_getElem? h); omega
  · omega
  · omega
  · have := hw₀ c (List.mem_of_getElem? h); omega

/-- Paths over the alphabet `{0, …, n₀-1}` without the `w₀` part read factors of `w`. -/
theorem DE_factor {α β : Prop} {p q : ℕ} {x : List ℕ} (hx : ∀ a ∈ x, a < n₀)
    (h : HasPath (DE n₀ w w₀ α β False) p x q) :
    x = (w.drop p).take x.length ∧ q = p + x.length := by
  induction h with
  | nil => simp
  | cons p c y x z he _ ih =>
    have ⟨ih1, ih2⟩ := ih (fun a ha => hx a (by simp [ha]))
    have hc : c < n₀ := hx c (by simp)
    rcases he with ⟨hp, rfl, hwp⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨h, -⟩
    · refine ⟨?_, by simp [ih2]; omega⟩
      rw [List.drop_eq_getElem_cons hp]
      simp only [List.length_cons, List.take_succ_cons]
      rw [List.getElem?_eq_getElem hp] at hwp
      simp only [Option.some.injEq] at hwp
      rw [hwp, ← ih1]
    · omega
    · omega
    · exact h.elim

end DB

/-! ## A yes-instance implies containment -/

theorem card_two_cases {s : Finset ℕ} (hs : s.card ≤ 2) {a b c : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hc : c ∈ s) : c = a ∨ c = b := by
  by_contra hne
  push Not at hne
  have : ({a, b, c} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hne.1.symm]),
      Finset.card_insert_of_notMem (by simp [hne.2.symm]), Finset.card_singleton]
  have := Finset.card_le_card this
  omega

/-- The core of Claim E.10: a CRPQ `ζ` with at most two variables that holds on the full test
database and implies the query on every database forces the factor property for `w`. -/
theorem factor_of_small {n₀ : ℕ} {K : NFAData} {Ls : List NFAData} (h : Hyp n₀ K Ls)
    {w w₀ : List ℕ} (hwK : w ∈ K.language) (hw₀ : ∀ a ∈ w₀, a < n₀)
    (hw₀L : ∀ L ∈ Ls, w₀ ∈ L.language)
    (ζ : CRPQ) (hvars : ζ.numVars ≤ 2) (hout : ζ.output = [])
    (hfull : ζ.Satisfies (DB n₀ w w₀ True True True) [])
    (hsound : ∀ (m : ℕ) (E : Fin m → ℕ → Fin m → Prop), IsGraphDB (n₀ + 2) m E →
      ζ.Satisfies E [] → (query n₀ K Ls).Satisfies E []) :
    ∃ pre u suf, w = pre ++ u ++ suf ∧ ∀ L ∈ Ls, u ∈ L.language := by
  have hw : ∀ a ∈ w, a < n₀ := letters_lt_of_mem_language h.K_over hwK
  have hwne : w.length ≠ 0 := by
    intro h0
    rw [List.length_eq_zero_iff] at h0
    subst h0
    exact h.nil_not_mem hwK
  have : Nonempty (Fin (nn w w₀)) := ⟨⟨0, by unfold nn; omega⟩⟩
  obtain ⟨f, hfout, hf⟩ := hfull
  -- transfer `ζ` to a modified database
  have transfer : ∀ α β γ : Prop,
      (∀ (a : Atom) (ha : a ∈ ζ.atoms) (p c q : ℕ),
        (f ⟨a.src, CRPQ.src_mem_vars ha⟩).val ≤ p → q ≤ (f ⟨a.tgt, CRPQ.tgt_mem_vars ha⟩).val →
        DE n₀ w w₀ True True True p c q → DE n₀ w w₀ α β γ p c q) →
      SatB (query n₀ K Ls) (DB n₀ w w₀ α β γ) := by
    intro α β γ hpres
    rw [← satisfies_iff_satB rfl]
    refine hsound _ _ (DB_isGraphDB hw hw₀) ⟨f, hfout, fun a ha => ?_⟩
    obtain ⟨x, hx, hp⟩ := hf a ha
    refine ⟨x, hx, DB_hasPath_iff.mpr ?_⟩
    exact hasPath_transfer DE_mono (DB_hasPath_iff.mp hp) (hpres a ha)
  -- a query satisfied without the `B`-loop or without the `A`-loop is impossible
  have noLetter : ∀ (α β γ : Prop) (b : ℕ), (b = n₀ → ¬ α) → (b = n₀ + 1 → ¬ β) → n₀ ≤ b →
      ⟨if b = n₀ then 0 else 1, letter b, if b = n₀ then 0 else 1⟩ ∈ (query n₀ K Ls).atoms →
      ¬ SatB (query n₀ K Ls) (DB n₀ w w₀ α β γ) := by
    rintro α β γ b hα hβ hb hmem ⟨g, hg⟩
    obtain ⟨x, hx, hp⟩ := hg _ hmem
    rw [mem_letter_language] at hx
    subst hx
    rw [DB_hasPath_iff] at hp
    cases hp with
    | cons _ _ y _ _ he _ =>
      rcases he with ⟨-, -, hwp⟩ | ⟨hα', -, -, rfl⟩ | ⟨hβ', -, -, rfl⟩ | ⟨-, -, -, -, hwp⟩
      · have := hw b (List.mem_of_getElem? hwp); omega
      · exact hα rfl hα'
      · exact hβ rfl hβ'
      · have := hw₀ b (List.mem_of_getElem? hwp); omega
  by_cases hB : ∃ z, (f z).val = w.length
  · by_cases hA : ∃ z, (f z).val = 0
    · -- both loops are pinned: all variables lie on the `w` path
      obtain ⟨z₁, hz₁⟩ := hB
      obtain ⟨z₀, hz₀⟩ := hA
      have hne : z₀.val ≠ z₁.val := by
        intro he
        have : z₀ = z₁ := Subtype.ext he
        subst this
        omega
      have hall : ∀ z, (f z).val ≤ w.length := by
        intro z
        rcases card_two_cases hvars z₀.2 z₁.2 hne z.2 with he | he
        · rw [show z = z₀ from Subtype.ext he, hz₀]; omega
        · rw [show z = z₁ from Subtype.ext he, hz₁]
      obtain ⟨g, hg⟩ := transfer True True False (by
        intro a ha p c q hp hq hd
        have hq' : q ≤ w.length := le_trans hq (hall _)
        rcases hd with hd | hd | hd | ⟨-, h1, -, rfl, -⟩
        · exact Or.inl hd
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr (Or.inl hd))
        · omega)
      -- the `γ₂` atoms give a common factor
      have hL : ∀ L ∈ Ls, ∃ x ∈ L.language,
          HasPath (DE n₀ w w₀ True True False) (g 2).val x (g 3).val := by
        intro L hL
        obtain ⟨x, hx, hp⟩ := hg ⟨2, L, 3⟩ (by simp only [query, List.mem_append, List.mem_map]; exact Or.inr ⟨L, hL, rfl⟩)
        exact ⟨x, hx, DB_hasPath_iff.mp hp⟩
      refine ⟨w.take (g 2).val, (w.drop (g 2).val).take ((g 3).val - (g 2).val),
        (w.drop (g 2).val).drop ((g 3).val - (g 2).val), ?_, ?_⟩
      · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      · intro L hL'
        obtain ⟨x, hx, hp⟩ := hL L hL'
        have ⟨h1, h2⟩ := DE_factor (letters_lt_of_mem_language (h.Ls_over L hL') hx) hp
        rw [show (g 3).val - (g 2).val = x.length by omega, ← h1]
        exact hx
    · exfalso
      push Not at hA
      refine noLetter False True True n₀ (fun _ h => h) (by omega) le_rfl
        (by simp [query, deltaAtoms]) (transfer False True True ?_)
      intro a ha p c q hp hq hd
      rcases hd with hd | ⟨-, rfl, rfl, -⟩ | hd | hd
      · exact Or.inl hd
      · exact absurd (Nat.le_zero.mp hp) (hA _)
      · exact Or.inr (Or.inr (Or.inl hd))
      · exact Or.inr (Or.inr (Or.inr hd))
  · exfalso
    push Not at hB
    refine noLetter True False True (n₀ + 1) (by omega) (fun _ h => h) (by omega)
      (by simp [query, deltaAtoms]) (transfer True False True ?_)
    intro a ha p c q hp hq hd
    rcases hd with hd | hd | ⟨-, rfl, rfl, -⟩ | hd
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
    · obtain ⟨x, -, hpath⟩ := hf a ha
      have := hasPath_stay (D := DE n₀ w w₀ True True True) (X := w.length) DE_stay
        (DB_hasPath_iff.mp hpath) hp
      exact absurd (le_antisymm this hq) (hB _)
    · exact Or.inr (Or.inr (Or.inr hd))

/-- The full test database satisfies the query. -/
theorem full_satisfies {n₀ : ℕ} {K : NFAData} {Ls : List NFAData} {w w₀ : List ℕ}
    (hwK : w ∈ K.language) (hw₀L : ∀ L ∈ Ls, w₀ ∈ L.language) :
    (query n₀ K Ls).Satisfies (DB n₀ w w₀ True True True) [] := by
  have : Nonempty (Fin (nn w w₀)) := ⟨⟨0, by unfold nn; omega⟩⟩
  rw [satisfies_iff_satB rfl]
  refine ⟨fun i => if i = 0 then ⟨0, by unfold nn; omega⟩
    else if i = 1 then ⟨w.length, by unfold nn; omega⟩
    else if i = 2 then ⟨w.length + 1, by unfold nn; omega⟩
    else ⟨w.length + 1 + w₀.length, by unfold nn; omega⟩, fun a ha => ?_⟩
  simp only [query, deltaAtoms, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_map] at ha
  rcases ha with rfl | rfl | rfl | ⟨L, hL, rfl⟩
  · refine ⟨w, hwK, DB_hasPath_iff.mpr ?_⟩
    simpa using hasPath_of_steps (D := DE n₀ w w₀ True True True) w 0
      (fun j hj => Or.inl ⟨by omega, by omega, by simp [List.getElem?_eq_getElem hj]⟩)
  · refine ⟨[n₀], (mem_letter_language _ _).mpr rfl, DB_hasPath_iff.mpr ?_⟩
    exact .cons _ _ _ _ _ (Or.inr (Or.inl ⟨trivial, rfl, rfl, rfl⟩)) (.nil _)
  · refine ⟨[n₀ + 1], (mem_letter_language _ _).mpr rfl, DB_hasPath_iff.mpr ?_⟩
    exact .cons _ _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨trivial, rfl, rfl, rfl⟩))) (.nil _)
  · refine ⟨w₀, hw₀L L hL, DB_hasPath_iff.mpr ?_⟩
    simpa using hasPath_of_steps (D := DE n₀ w w₀ True True True) w₀ (w.length + 1)
      (fun j hj => Or.inr (Or.inr (Or.inr ⟨trivial, by omega, by omega, by omega,
        by simp [List.getElem?_eq_getElem hj]⟩)))

theorem factorContained_of_isYes {n₀ : ℕ} {K : NFAData} {Ls : List NFAData}
    (h : Hyp n₀ K Ls) (q : Param) (hy : IsYes q (inst n₀ K Ls)) : FactorContained K Ls := by
  intro w hwK
  obtain ⟨w₀, hw₀, hw₀L⟩ := h.witness
  have hw : ∀ a ∈ w, a < n₀ := letters_lt_of_mem_language h.K_over hwK
  have hG := DB_isGraphDB (α := True) (β := True) (γ := True) hw hw₀
  have hQ := full_satisfies (n₀ := n₀) (K := K) (Ls := Ls) hwK hw₀L
  cases q with
  | crpq =>
    obtain ⟨-, -, δ, -, hδvars, hequiv⟩ := hy
    have hout : δ.output = [] := by
      have := hequiv.1
      simp only [inst, CRPQ.toUCRPQ] at this
      exact List.length_eq_zero_iff.mp this.symm
    have key : ∀ (m : ℕ) (E : Fin m → ℕ → Fin m → Prop), IsGraphDB (n₀ + 2) m E →
        ((query n₀ K Ls).Satisfies E [] ↔ δ.Satisfies E []) := by
      intro m E hE
      have := hequiv.2 m E hE [] rfl
      simpa [UCRPQ.Satisfies, CRPQ.toUCRPQ, inst] using this
    exact factor_of_small h hwK hw₀ hw₀L δ hδvars hout ((key _ _ hG).mp hQ)
      (fun m E hE hδ => (key m E hE).mpr hδ)
  | ucrpq =>
    obtain ⟨-, Δ, hΔwf, hΔvars, hequiv⟩ := hy
    have harity : Δ.arity = 0 := hequiv.1.symm
    have key : ∀ (m : ℕ) (E : Fin m → ℕ → Fin m → Prop), IsGraphDB (n₀ + 2) m E →
        ((query n₀ K Ls).Satisfies E [] ↔ Δ.Satisfies E []) := by
      intro m E hE
      have := hequiv.2 m E hE [] rfl
      simpa [UCRPQ.Satisfies, inst] using this
    obtain ⟨ζ, hζ, hζsat⟩ := (key _ _ hG).mp hQ
    have hout : ζ.output = [] := List.length_eq_zero_iff.mp ((hΔwf ζ hζ).1.trans harity)
    exact factor_of_small h hwK hw₀ hw₀L ζ (hΔvars ζ hζ) hout hζsat
      (fun m E hE hζ' => (key m E hE).mpr ⟨ζ, hζ, hζ'⟩)

/-- **Part A.** Under the hypotheses `Hyp`, the instance is a yes-instance (for either class of
queries) iff every word of `K` has a factor in all the languages of `Ls`. -/
theorem isYes_inst_iff {n₀ : ℕ} {K : NFAData} {Ls : List NFAData} (h : Hyp n₀ K Ls)
    (q : Param) : IsYes q (inst n₀ K Ls) ↔ FactorContained K Ls :=
  ⟨factorContained_of_isYes h q, fun hc => isYes_of_factorContained h hc q⟩

end PartA
