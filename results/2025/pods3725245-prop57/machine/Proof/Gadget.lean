import Proof.Data

/-!
# The abstract gadget database and its walks

A *layout* is a list of `G` gadgets; gadget `g` joins the light vertex `src g` to the light
vertex `dst g`, and is of kind `X` (`kind g = true`, legs `α`, `β`) or `Y` (legs `γ`, `δ`).
Every light vertex `w` has a *vertex fact* `s w -c-> t w`. Every gadget `g` has `N` copies
`j < N` of three heavy paths:

* the `P`-path, labelled by the left leg, from fresh nodes to `s (src g)`;
* the `M`-path, labelled by `μ`, from `t (src g)` to `s (dst g)`;
* the `Q`-path, labelled by the right leg, from `t (dst g)` to fresh nodes.

We show that if `U` is a set of light vertices containing no gadget's two endpoints, then the
database made of all heavy facts and the vertex facts of `U` has no walk labelled by a word of `L`
(`no_walk`).
-/

namespace Proof

open Problem

/-- Abstract nodes. -/
inductive Nd
  | s (w : ℕ)
  | t (w : ℕ)
  | p (g j i : ℕ)
  | m (g j i : ℕ)
  | q (g j i : ℕ)
  deriving DecidableEq

/-- The shape of the gadget graph. -/
structure Layout where
  G : ℕ
  N : ℕ
  src : ℕ → ℕ
  dst : ℕ → ℕ
  kind : ℕ → Bool

/-- Walks in an abstract database. -/
def AW {n : ℕ} (D : Set (Nd × Fin n × Nd)) : Nd → List (Fin n) → Prop
  | _, [] => True
  | v, a :: ω => ∃ v', (v, a, v') ∈ D ∧ AW D v' ω

@[simp] theorem AW_nil {n : ℕ} (D : Set (Nd × Fin n × Nd)) (v : Nd) : AW D v [] := trivial

theorem AW_cons {n : ℕ} (D : Set (Nd × Fin n × Nd)) (v : Nd) (a : Fin n) (ω : List (Fin n)) :
    AW D v (a :: ω) ↔ ∃ v', (v, a, v') ∈ D ∧ AW D v' ω := Iff.rfl

theorem AW_mono {n : ℕ} {D D' : Set (Nd × Fin n × Nd)} (h : D ⊆ D') :
    ∀ (ω : List (Fin n)) (v : Nd), AW D v ω → AW D' v ω := by
  intro ω
  induction ω with
  | nil => intros; trivial
  | cons a ω ih =>
    rintro v ⟨v', h1, h2⟩
    exact ⟨v', h h1, ih v' h2⟩

theorem drop_eq_getD_cons {α : Type} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.drop i = l.getD i d :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]

/-- Following a path whose inner nodes have a unique outgoing fact. -/
theorem walk_along {n : ℕ} {D : Set (Nd × Fin n × Nd)} (nd : ℕ → Nd) (ω : List (Fin n))
    (d : Fin n) (lo : ℕ)
    (hout : ∀ i, lo ≤ i → i < ω.length → ∀ a v', (nd i, a, v') ∈ D →
      a = ω.getD i d ∧ v' = nd (i + 1)) :
    ∀ (w : List (Fin n)) (i : ℕ), lo ≤ i → i ≤ ω.length → AW D (nd i) w →
      w <+: ω.drop i ∨ ∃ w', w = ω.drop i ++ w' ∧ AW D (nd ω.length) w' := by
  intro w
  induction w with
  | nil => intros; exact Or.inl List.nil_prefix
  | cons a w ih =>
    intro i hlo hle hw
    rcases Nat.lt_or_ge i ω.length with hlt | hge
    · obtain ⟨v', hf, hw'⟩ := hw
      obtain ⟨rfl, rfl⟩ := hout i hlo hlt a v' hf
      rw [drop_eq_getD_cons ω d hlt]
      rcases ih (i + 1) (by omega) hlt hw' with h | ⟨w', rfl, h⟩
      · left; exact List.cons_prefix_cons.mpr ⟨rfl, h⟩
      · right; exact ⟨w', rfl, h⟩
    · have : i = ω.length := le_antisymm hle hge
      subst this
      right
      exact ⟨a :: w, by simp, hw⟩

/-- Building a walk along a path. -/
theorem walk_path_fwd {n : ℕ} {D : Set (Nd × Fin n × Nd)} (d : Fin n) :
    ∀ (ω : List (Fin n)) (nd : ℕ → Nd),
      (∀ i < ω.length, (nd i, ω.getD i d, nd (i + 1)) ∈ D) →
      ∀ rest, AW D (nd ω.length) rest → AW D (nd 0) (ω ++ rest) := by
  intro ω
  induction ω with
  | nil => intro nd _ rest h; simpa using h
  | cons a ω ih =>
    intro nd hin rest h
    refine ⟨nd 1, by simpa using hin 0 (by simp), ?_⟩
    exact ih (fun i => nd (i + 1)) (fun i hi => by simpa using hin (i + 1) (by simp; omega))
      rest (by simpa using h)

section Layout

variable {n : ℕ} {L : Set (List (Fin n))} (D : GadgetData L) (Λ : Layout)

/-- The left leg of a gadget. -/
def Pw (g : ℕ) : List (Fin n) := if Λ.kind g then D.α else D.γ
/-- The right leg of a gadget. -/
def Qw (g : ℕ) : List (Fin n) := if Λ.kind g then D.β else D.δ

theorem Pw_ne (g : ℕ) : Pw D Λ g ≠ [] := by
  unfold Pw; split_ifs; exacts [D.hα, D.hγ]

theorem Qw_ne (g : ℕ) : Qw D Λ g ≠ [] := by
  unfold Qw; split_ifs; exacts [D.hβ, D.hδ]

/-- Nodes of the `P`-path (position `i`). -/
def pN (g j i : ℕ) : Nd := if i < (Pw D Λ g).length then Nd.p g j i else Nd.s (Λ.src g)
/-- Nodes of the `M`-path. -/
def mN (g j i : ℕ) : Nd :=
  if i = 0 then Nd.t (Λ.src g) else if i < D.μ.length then Nd.m g j i else Nd.s (Λ.dst g)
/-- Nodes of the `Q`-path. -/
def qN (g j i : ℕ) : Nd := if i = 0 then Nd.t (Λ.dst g) else Nd.q g j i

def factP (g j i : ℕ) : Nd × Fin n × Nd := (pN D Λ g j i, (Pw D Λ g).getD i D.c, pN D Λ g j (i + 1))
def factM (g j i : ℕ) : Nd × Fin n × Nd := (mN D Λ g j i, D.μ.getD i D.c, mN D Λ g j (i + 1))
def factQ (g j i : ℕ) : Nd × Fin n × Nd := (qN Λ g j i, (Qw D Λ g).getD i D.c, qN Λ g j (i + 1))

/-- The vertex fact of a light vertex. -/
def light (w : ℕ) : Nd × Fin n × Nd := (Nd.s w, D.c, Nd.t w)

/-- The heavy facts of copy `j` of gadget `g`. -/
def InCopy (g j : ℕ) (F : Nd × Fin n × Nd) : Prop :=
  (∃ i < (Pw D Λ g).length, F = factP D Λ g j i) ∨ (∃ i < D.μ.length, F = factM D Λ g j i) ∨
    (∃ i < (Qw D Λ g).length, F = factQ D Λ g j i)

/-- Heavy facts. -/
def IsHeavy (F : Nd × Fin n × Nd) : Prop := ∃ g < Λ.G, ∃ j < Λ.N, InCopy D Λ g j F

/-- The database with all heavy facts and the vertex facts of `U`. -/
def Dab (U : Set ℕ) : Set (Nd × Fin n × Nd) := {F | IsHeavy D Λ F ∨ ∃ w ∈ U, F = light D w}

variable {D Λ}

theorem mN_zero (g j : ℕ) : mN D Λ g j 0 = Nd.t (Λ.src g) := by simp [mN]

theorem mN_len (g j : ℕ) : mN D Λ g j D.μ.length = Nd.s (Λ.dst g) := by
  have := D.hμ
  unfold mN; split_ifs <;> first | omega | rfl

theorem pN_len (g j : ℕ) : pN D Λ g j (Pw D Λ g).length = Nd.s (Λ.src g) := by
  simp [pN]

theorem qN_zero (g j : ℕ) : qN Λ g j 0 = Nd.t (Λ.dst g) := by simp [qN]

/-! ### Outgoing facts of each kind of node -/

variable {U : Set ℕ}

theorem out_p {g j i : ℕ} {a : Fin n} {v' : Nd} (h : (Nd.p g j i, a, v') ∈ Dab D Λ U) :
    g < Λ.G ∧ i < (Pw D Λ g).length ∧ a = (Pw D Λ g).getD i D.c ∧ v' = pN D Λ g j (i + 1) := by
  rcases h with ⟨g', hg', j', hj', ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩⟩ | ⟨w, hw, hF⟩
  · simp only [factP, Prod.mk.injEq] at hF
    obtain ⟨h1, rfl, rfl⟩ := hF
    simp only [pN, hi', if_true, Nd.p.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨hg', hi', rfl, rfl⟩
  · simp only [factM, mN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp only [factQ, qN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp [light] at hF

theorem out_m {g j i : ℕ} {a : Fin n} {v' : Nd} (h : (Nd.m g j i, a, v') ∈ Dab D Λ U) :
    g < Λ.G ∧ 1 ≤ i ∧ i < D.μ.length ∧ a = D.μ.getD i D.c ∧ v' = mN D Λ g j (i + 1) := by
  rcases h with ⟨g', hg', j', hj', ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩⟩ | ⟨w, hw, hF⟩
  · simp only [factP, pN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp only [factM, Prod.mk.injEq] at hF
    obtain ⟨h1, rfl, rfl⟩ := hF
    unfold mN at h1
    split_ifs at h1 with h0 h2
    simp only [Nd.m.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨hg', by omega, hi', rfl, rfl⟩
  · simp only [factQ, qN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp [light] at hF

theorem out_q {g j i : ℕ} {a : Fin n} {v' : Nd} (h : (Nd.q g j i, a, v') ∈ Dab D Λ U) :
    g < Λ.G ∧ 1 ≤ i ∧ i < (Qw D Λ g).length ∧ a = (Qw D Λ g).getD i D.c ∧
      v' = qN Λ g j (i + 1) := by
  rcases h with ⟨g', hg', j', hj', ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩⟩ | ⟨w, hw, hF⟩
  · simp only [factP, pN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp only [factM, mN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp only [factQ, Prod.mk.injEq] at hF
    obtain ⟨h1, rfl, rfl⟩ := hF
    unfold qN at h1
    split_ifs at h1 with h0
    simp only [Nd.q.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨hg', by omega, hi', rfl, rfl⟩
  · simp [light] at hF

theorem out_s {w : ℕ} {a : Fin n} {v' : Nd} (h : (Nd.s w, a, v') ∈ Dab D Λ U) :
    w ∈ U ∧ a = D.c ∧ v' = Nd.t w := by
  rcases h with ⟨g', hg', j', hj', ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩⟩ | ⟨w', hw, hF⟩
  · simp only [factP, pN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp only [factM, mN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp only [factQ, qN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp only [light, Prod.mk.injEq, Nd.s.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    exact ⟨hw, rfl, rfl⟩

theorem out_t {w : ℕ} {a : Fin n} {v' : Nd} (h : (Nd.t w, a, v') ∈ Dab D Λ U) :
    (∃ g < Λ.G, ∃ j, Λ.src g = w ∧ a = D.μ.getD 0 D.c ∧ v' = mN D Λ g j 1) ∨
      (∃ g < Λ.G, ∃ j, Λ.dst g = w ∧ a = (Qw D Λ g).getD 0 D.c ∧ v' = qN Λ g j 1) := by
  rcases h with ⟨g', hg', j', hj', ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩ | ⟨i', hi', hF⟩⟩ | ⟨w', hw, hF⟩
  · simp only [factP, pN, Prod.mk.injEq] at hF
    obtain ⟨h1, -, -⟩ := hF
    split_ifs at h1
  · simp only [factM, Prod.mk.injEq] at hF
    obtain ⟨h1, rfl, rfl⟩ := hF
    unfold mN at h1
    split_ifs at h1 with h0 h2
    · simp only [Nd.t.injEq] at h1
      subst h0
      left
      exact ⟨g', hg', j', h1.symm, rfl, rfl⟩
  · simp only [factQ, Prod.mk.injEq] at hF
    obtain ⟨h1, rfl, rfl⟩ := hF
    unfold qN at h1
    split_ifs at h1 with h0
    · simp only [Nd.t.injEq] at h1
      subst h0
      right
      exact ⟨g', hg', j', h1.symm, rfl, rfl⟩
  · simp [light] at hF

/-! ### Walks from each kind of node -/

theorem walk_s {w : ℕ} {ω : List (Fin n)} (h : AW (Dab D Λ U) (Nd.s w) ω) :
    ω = [] ∨ (w ∈ U ∧ ∃ ω', ω = D.c :: ω' ∧ AW (Dab D Λ U) (Nd.t w) ω') := by
  rcases ω with _ | ⟨a, ω⟩
  · exact Or.inl rfl
  · obtain ⟨v', hf, hw⟩ := h
    obtain ⟨hU, rfl, rfl⟩ := out_s hf
    exact Or.inr ⟨hU, ω, rfl, hw⟩

/-- Walk along the `M`-path of gadget `g`, from position `i ≥ 1`. -/
theorem walk_M {g j i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ D.μ.length) {ω : List (Fin n)}
    (h : AW (Dab D Λ U) (mN D Λ g j i) ω) :
    ω <+: D.μ.drop i ∨ ∃ ω', ω = D.μ.drop i ++ ω' ∧ AW (Dab D Λ U) (Nd.s (Λ.dst g)) ω' := by
  have := walk_along (D := Dab D Λ U) (mN D Λ g j) D.μ D.c 1 ?_ ω i hi1 hi h
  · rwa [mN_len] at this
  · intro i' hlo hlt a v' hf
    have hm : mN D Λ g j i' = Nd.m g j i' := by
      unfold mN; rw [if_neg (by omega), if_pos hlt]
    rw [hm] at hf
    obtain ⟨-, -, -, h1, h2⟩ := out_m hf
    exact ⟨h1, h2⟩

/-- Walk along the `Q`-path of gadget `g`, from position `i ≥ 1`. -/
theorem walk_Q {g j i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ (Qw D Λ g).length) {ω : List (Fin n)}
    (h : AW (Dab D Λ U) (qN Λ g j i) ω) : ω <+: (Qw D Λ g).drop i := by
  have := walk_along (D := Dab D Λ U) (qN Λ g j) (Qw D Λ g) D.c 1 ?_ ω i hi1 hi h
  · rcases this with h | ⟨ω', rfl, h'⟩
    · exact h
    · rcases ω' with _ | ⟨a, ω'⟩
      · simp
      · exfalso
        obtain ⟨v', hf, -⟩ := h'
        have hq : qN Λ g j (Qw D Λ g).length = Nd.q g j (Qw D Λ g).length := by
          unfold qN; rw [if_neg (List.length_pos_iff.mpr (Qw_ne D Λ g)).ne']
        rw [hq] at hf
        have := (out_q hf).2.2.1
        omega
  · intro i' hlo hlt a v' hf
    have hq : qN Λ g j i' = Nd.q g j i' := by
      unfold qN; rw [if_neg (by omega)]
    rw [hq] at hf
    obtain ⟨-, -, -, h1, h2⟩ := out_q hf
    exact ⟨h1, h2⟩

/-- Walk along the `P`-path of gadget `g`, from position `i`. -/
theorem walk_P {g j i : ℕ} (hi : i < (Pw D Λ g).length) {ω : List (Fin n)}
    (h : AW (Dab D Λ U) (Nd.p g j i) ω) :
    ω <+: (Pw D Λ g).drop i ∨
      ∃ ω', ω = (Pw D Λ g).drop i ++ ω' ∧ AW (Dab D Λ U) (Nd.s (Λ.src g)) ω' := by
  have hp : pN D Λ g j i = Nd.p g j i := by unfold pN; rw [if_pos hi]
  rw [← hp] at h
  have := walk_along (D := Dab D Λ U) (pN D Λ g j) (Pw D Λ g) D.c 0 ?_ ω i (Nat.zero_le _)
    hi.le h
  · rwa [pN_len] at this
  · intro i' _ hlt a v' hf
    have hp' : pN D Λ g j i' = Nd.p g j i' := by unfold pN; rw [if_pos hlt]
    rw [hp'] at hf
    obtain ⟨-, -, h1, h2⟩ := out_p hf
    exact ⟨h1, h2⟩

/-- Walks from `t w`. -/
theorem walk_t {w : ℕ} {ω : List (Fin n)} (h : AW (Dab D Λ U) (Nd.t w) ω) :
    ω = [] ∨
      (∃ g < Λ.G, Λ.src g = w ∧ (ω <+: D.μ ∨
        ∃ ω', ω = D.μ ++ ω' ∧ AW (Dab D Λ U) (Nd.s (Λ.dst g)) ω')) ∨
      (∃ g < Λ.G, Λ.dst g = w ∧ ω <+: Qw D Λ g) := by
  rcases ω with _ | ⟨a, ω⟩
  · exact Or.inl rfl
  · obtain ⟨v', hf, hw⟩ := h
    have hμ := D.hμ
    rcases out_t hf with ⟨g, hg, j, hsrc, rfl, rfl⟩ | ⟨g, hg, j, hdst, rfl, rfl⟩
    · right; left
      refine ⟨g, hg, hsrc, ?_⟩
      have hd : D.μ = D.μ.getD 0 D.c :: D.μ.drop 1 := by
        rw [← drop_eq_getD_cons _ _ (by omega)]; simp
      rcases walk_M (by omega) (by omega) hw with h1 | ⟨ω', rfl, h2⟩
      · left
        rw [hd]
        exact List.cons_prefix_cons.mpr ⟨rfl, h1⟩
      · right
        refine ⟨ω', ?_, h2⟩
        conv_rhs => rw [hd]
        simp
    · right; right
      refine ⟨g, hg, hdst, ?_⟩
      have hQ := List.length_pos_iff.mpr (Qw_ne D Λ g)
      have hd : Qw D Λ g = (Qw D Λ g).getD 0 D.c :: (Qw D Λ g).drop 1 := by
        rw [← drop_eq_getD_cons _ _ hQ]; simp
      rw [hd]
      exact List.cons_prefix_cons.mpr ⟨rfl, walk_Q (le_refl 1) (by omega) hw⟩

/-! ### Classification of walk labels -/

variable (D Λ)

/-- Words entering a light vertex. -/
def InW (w : ℕ) (I : List (Fin n)) : Prop :=
  (∃ g < Λ.G, Λ.src g = w ∧ I = Pw D Λ g) ∨ (∃ g < Λ.G, Λ.dst g = w ∧ I = D.μ) ∨ I = []

/-- Words leaving a light vertex. -/
def OutW (w : ℕ) (O : List (Fin n)) : Prop :=
  (∃ g < Λ.G, Λ.src g = w ∧ O = D.μ) ∨ (∃ g < Λ.G, Λ.dst g = w ∧ O = Qw D Λ g) ∨ O = []

/-- The labels of walks avoiding the matches. -/
def Good (ω : List (Fin n)) : Prop :=
  (∃ g < Λ.G, ω <:+: Pw D Λ g ∨ ω <:+: Qw D Λ g) ∨ ω <:+: D.μ ∨
    ∃ w I O s r, InW D Λ w I ∧ OutW D Λ w O ∧ s <:+ I ∧ r <+: O ∧ ω = s ++ [D.c] ++ r

variable {D Λ}

/-- `U` contains no gadget's two endpoints. -/
def Indep (Λ : Layout) (U : Set ℕ) : Prop := ∀ g < Λ.G, Λ.src g ∉ U ∨ Λ.dst g ∉ U

theorem walk_t_indep (hU : Indep Λ U) {w : ℕ} (hw : w ∈ U) {ω : List (Fin n)}
    (h : AW (Dab D Λ U) (Nd.t w) ω) : ∃ O, OutW D Λ w O ∧ ω <+: O := by
  rcases walk_t h with rfl | ⟨g, hg, hsrc, h1 | ⟨ω', rfl, h2⟩⟩ | ⟨g, hg, hdst, h1⟩
  · exact ⟨[], Or.inr (Or.inr rfl), List.nil_prefix⟩
  · exact ⟨D.μ, Or.inl ⟨g, hg, hsrc, rfl⟩, h1⟩
  · have hd : Λ.dst g ∉ U := by
      rcases hU g hg with h | h
      · exact absurd (hsrc ▸ hw) h
      · exact h
    rcases walk_s h2 with rfl | ⟨hdU, -⟩
    · exact ⟨D.μ, Or.inl ⟨g, hg, hsrc, rfl⟩, by simp⟩
    · exact absurd hdU hd
  · exact ⟨Qw D Λ g, Or.inr (Or.inl ⟨g, hg, hdst, rfl⟩), h1⟩

theorem walk_s_indep (hU : Indep Λ U) {w : ℕ} {ω : List (Fin n)}
    (h : AW (Dab D Λ U) (Nd.s w) ω) :
    ω = [] ∨ ∃ O r, OutW D Λ w O ∧ r <+: O ∧ ω = D.c :: r := by
  rcases walk_s h with rfl | ⟨hw, ω', rfl, h'⟩
  · exact Or.inl rfl
  · obtain ⟨O, hO, hr⟩ := walk_t_indep hU hw h'
    exact Or.inr ⟨O, ω', hO, hr, rfl⟩

/-- Every walk of `Dab U` has a good label. -/
theorem walk_good (hU : Indep Λ U) (v : Nd) (ω : List (Fin n))
    (h : AW (Dab D Λ U) v ω) : Good D Λ ω := by
  -- the empty word is good
  have hnil : Good D Λ [] := Or.inr (Or.inl List.nil_infix)
  -- a word ending with the vertex fact of `w`
  have hmid : ∀ w I s ω', InW D Λ w I → s <:+ I → AW (Dab D Λ U) (Nd.s w) ω' →
      Good D Λ (s ++ ω') := by
    intro w I s ω' hI hs h'
    rcases walk_s_indep hU h' with rfl | ⟨O, r, hO, hr, rfl⟩
    · rcases hI with ⟨g, hg, -, rfl⟩ | ⟨g, hg, -, rfl⟩ | rfl
      · exact Or.inl ⟨g, hg, Or.inl (by simpa using hs.isInfix)⟩
      · exact Or.inr (Or.inl (by simpa using hs.isInfix))
      · rw [List.suffix_nil] at hs; subst hs; exact hnil
    · exact Or.inr (Or.inr ⟨w, I, O, s, r, hI, hO, hs, hr, by simp⟩)
  cases v with
  | s w =>
    have := hmid w [] [] ω (Or.inr (Or.inr rfl)) List.nil_suffix h
    simpa using this
  | t w =>
    rcases walk_t h with rfl | ⟨g, hg, hsrc, h1 | ⟨ω', rfl, h2⟩⟩ | ⟨g, hg, hdst, h1⟩
    · exact hnil
    · exact Or.inr (Or.inl h1.isInfix)
    · exact hmid (Λ.dst g) D.μ D.μ ω' (Or.inr (Or.inl ⟨g, hg, rfl, rfl⟩)) (List.suffix_refl _) h2
    · exact Or.inl ⟨g, hg, Or.inr h1.isInfix⟩
  | p g j i =>
    rcases ω with _ | ⟨a, ω₀⟩
    · exact hnil
    · obtain ⟨v', hf, -⟩ := id h
      obtain ⟨hg, hi, -, -⟩ := out_p hf
      rcases walk_P (j := j) hi h with h1 | ⟨ω', he, h2⟩
      · exact Or.inl ⟨g, hg, Or.inl (h1.isInfix.trans (List.drop_suffix _ _).isInfix)⟩
      · rw [he]
        exact hmid (Λ.src g) (Pw D Λ g) _ ω' (Or.inl ⟨g, hg, rfl, rfl⟩) (List.drop_suffix _ _) h2
  | m g j i =>
    rcases ω with _ | ⟨a, ω₀⟩
    · exact hnil
    · obtain ⟨v', hf, -⟩ := id h
      obtain ⟨hg, hi1, hi, -, -⟩ := out_m hf
      have hm : mN D Λ g j i = Nd.m g j i := by
        unfold mN; rw [if_neg (by omega), if_pos hi]
      rw [← hm] at h
      rcases walk_M hi1 hi.le h with h1 | ⟨ω', he, h2⟩
      · exact Or.inr (Or.inl (h1.isInfix.trans (List.drop_suffix _ _).isInfix))
      · rw [he]
        exact hmid (Λ.dst g) D.μ _ ω' (Or.inr (Or.inl ⟨g, hg, rfl, rfl⟩)) (List.drop_suffix _ _) h2
  | q g j i =>
    rcases ω with _ | ⟨a, ω₀⟩
    · exact hnil
    · obtain ⟨v', hf, -⟩ := id h
      obtain ⟨hg, hi1, hi, -, -⟩ := out_q hf
      have hq : qN Λ g j i = Nd.q g j i := by
        unfold qN; rw [if_neg (by omega)]
      rw [← hq] at h
      exact Or.inl ⟨g, hg, Or.inr ((walk_Q hi1 hi.le h).isInfix.trans
        (List.drop_suffix _ _).isInfix)⟩

/-- Role condition at a light vertex. -/
def RoleOK (D : GadgetData L) (Λ : Layout) (w : ℕ) : Prop :=
  ∀ I O s r, InW D Λ w I → OutW D Λ w O → s <:+ I → r <+: O → s ++ [D.c] ++ r ∉ L

theorem good_not_mem (hrole : ∀ w, RoleOK D Λ w) {ω : List (Fin n)} (h : Good D Λ ω) :
    ω ∉ L := by
  rcases h with ⟨g, hg, h1 | h1⟩ | h1 | ⟨w, I, O, s, r, hI, hO, hs, hr, rfl⟩
  · unfold Pw at h1
    split_ifs at h1
    · exact D.hZ _ (Or.inr (Or.inr (Or.inl h1)))
    · exact D.hZ _ (Or.inl h1)
  · unfold Qw at h1
    split_ifs at h1
    · exact D.hZ _ (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact D.hZ _ (Or.inr (Or.inl h1))
  · exact D.hZ _ (Or.inr (Or.inr (Or.inr (Or.inr h1))))
  · exact hrole w I O s r hI hO hs hr

/-- **No walk of `Dab U` is labelled by a word of `L`.** -/
theorem no_walk (hrole : ∀ w, RoleOK D Λ w) (hU : Indep Λ U) (v : Nd) (ω : List (Fin n))
    (h : AW (Dab D Λ U) v ω) : ω ∉ L :=
  good_not_mem hrole (walk_good hU v ω h)

/-! ### The matches -/

/-- The walk through copy `j` of gadget `g`, in any database containing its facts. -/
theorem match_walk {D' : Set (Nd × Fin n × Nd)} (g j : ℕ)
    (hc : ∀ F, InCopy D Λ g j F → F ∈ D') (hsrc : light D (Λ.src g) ∈ D')
    (hdst : light D (Λ.dst g) ∈ D') :
    AW D' (pN D Λ g j 0) (Pw D Λ g ++ [D.c] ++ D.μ ++ [D.c] ++ Qw D Λ g) := by
  have hQ : AW D' (qN Λ g j 0) (Qw D Λ g) := by
    have := walk_path_fwd (D := D') D.c (Qw D Λ g) (qN Λ g j)
      (fun i hi => hc _ (Or.inr (Or.inr ⟨i, hi, rfl⟩))) [] trivial
    simpa using this
  have hM : AW D' (mN D Λ g j 0) (D.μ ++ [D.c] ++ Qw D Λ g) := by
    have := walk_path_fwd (D := D') D.c D.μ (mN D Λ g j)
      (fun i hi => hc _ (Or.inr (Or.inl ⟨i, hi, rfl⟩))) ([D.c] ++ Qw D Λ g)
      (by rw [mN_len]; exact ⟨_, hdst, by rw [← qN_zero (j := j)]; exact hQ⟩)
    simpa using this
  have := walk_path_fwd (D := D') D.c (Pw D Λ g) (pN D Λ g j)
    (fun i hi => hc _ (Or.inl ⟨i, hi, rfl⟩)) ([D.c] ++ D.μ ++ [D.c] ++ Qw D Λ g)
    (by rw [pN_len]; exact ⟨_, hsrc, by rw [← mN_zero (j := j)]; simpa using hM⟩)
  simpa using this

/-- The copy index of a heavy fact. -/
def copyOf : Nd × Fin n × Nd → ℕ
  | (Nd.p _ j _, _, _) => j
  | (Nd.m _ j _, _, _) => j
  | (_, _, Nd.m _ j _) => j
  | (_, _, Nd.q _ j _) => j
  | _ => 0

theorem copyOf_of_inCopy {g j : ℕ} {F : Nd × Fin n × Nd} (h : InCopy D Λ g j F) :
    copyOf F = j := by
  have hμ := D.hμ
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · simp [factP, pN, hi, copyOf]
  · unfold factM mN
    by_cases h0 : i = 0
    · subst h0
      simp [copyOf, show 1 < D.μ.length by omega]
    · simp [h0, hi, copyOf]
  · unfold factQ qN
    by_cases h0 : i = 0
    · subst h0; simp [copyOf]
    · simp [h0, copyOf]

end Layout

end Proof
