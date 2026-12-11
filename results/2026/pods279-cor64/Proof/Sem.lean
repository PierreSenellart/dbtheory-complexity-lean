import Problem

/-!
# Facts about the semantics of `Problem.lean`
-/

set_option linter.unusedVariables false

namespace PGQ

open Problem

/-! ### Patterns -/

section Pattern

variable (G : View)

theorem bindOpt_some_iff {x : Option ℕ} {a : List ℕ} {y : ℕ} {l : List ℕ} :
    Assignment.bindOpt x a y = some l ↔ x = some y ∧ l = a := by
  cases x with
  | none => simp [Assignment.bindOpt, Assignment.empty]
  | some x =>
    simp only [Assignment.bindOpt]
    split_ifs with h
    · subst h; simp [eq_comm]
    · simp [Ne.symm h]

theorem join_some_iff {μ₁ μ₂ : Assignment} {x : ℕ} {l : List ℕ} :
    Assignment.join μ₁ μ₂ x = some l ↔ μ₁ x = some l ∨ (μ₁ x = none ∧ μ₂ x = some l) := by
  unfold Assignment.join
  cases h : μ₁ x <;> simp

theorem chain_endpoints {S : Set (List ℕ × List ℕ × Assignment)} {N : Set (List ℕ)}
    (hS : ∀ s t μ, (s, t, μ) ∈ S → s ∈ N ∧ t ∈ N) :
    ∀ {i s t}, Chain S i s t → s ∈ N ∧ t ∈ N
  | 0, s, t, ⟨μ, h⟩ => hS _ _ _ h
  | i + 1, s, t, ⟨u, μ, h, hc⟩ => ⟨(hS _ _ _ h).1, (chain_endpoints hS hc).2⟩

/-- Endpoints of matches are nodes, and variables are bound to nodes or edges. -/
theorem sem_props : ∀ (ψ : Pattern) {s t : List ℕ} {μ : Assignment}, (s, t, μ) ∈ ψ.sem G →
    (s ∈ G.N ∧ t ∈ G.N) ∧ ∀ x l, μ x = some l → l ∈ G.N ∨ l ∈ G.E
  | .node x, s, t, μ, h => by
    obtain ⟨n, hn, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨hn, hn⟩, fun y l hy => Or.inl ((bindOpt_some_iff.mp hy).2 ▸ hn)⟩
  | .fwd x, s, t, μ, h => by
    obtain ⟨e, n₁, n₂, he, h1, h2, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨h1.2.1, h2.2.1⟩, fun y l hy => Or.inr ((bindOpt_some_iff.mp hy).2 ▸ he)⟩
  | .bwd x, s, t, μ, h => by
    obtain ⟨e, n₁, n₂, he, h1, h2, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨h2.2.1, h1.2.1⟩, fun y l hy => Or.inr ((bindOpt_some_iff.mp hy).2 ▸ he)⟩
  | .alt a b, s, t, μ, h => by
    rcases h with h | h
    · exact sem_props a h
    · exact sem_props b h
  | .concat a b, s, t, μ, h => by
    obtain ⟨s₁, n, t₂, μ₁, μ₂, h1, h2, -, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨(sem_props a h1).1.1, (sem_props b h2).1.2⟩, fun x l hx => ?_⟩
    rcases join_some_iff.mp hx with hx | ⟨-, hx⟩
    · exact (sem_props a h1).2 x l hx
    · exact (sem_props b h2).2 x l hx
  | .filter ψ θ, s, t, μ, h => sem_props ψ h.1
  | .rep ψ n m, s, t, μ, h => by
    obtain ⟨i, -, -, h⟩ := h
    cases i with
    | zero =>
      obtain ⟨n, hn, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨hn, hn⟩, fun x l hx => by simp [Assignment.empty] at hx⟩
    | succ i =>
      obtain ⟨s', t', hc, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨chain_endpoints (fun s t μ h => (sem_props ψ h).1) hc,
        fun x l hx => by simp [Assignment.empty] at hx⟩

/-- The domain of a match is the set of free variables of the pattern. -/
theorem sem_dom : ∀ (ψ : Pattern), ψ.WF → ∀ {s t : List ℕ} {μ : Assignment},
    (s, t, μ) ∈ ψ.sem G → ∀ x, (μ x).isSome ↔ x ∈ ψ.fv
  | .node x, _, s, t, μ, h => by
    obtain ⟨n, hn, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    intro y
    cases x with
    | none => simp [Assignment.bindOpt, Assignment.empty, Pattern.fv]
    | some x => by_cases hy : y = x <;> simp [Assignment.bindOpt, Pattern.fv, hy]
  | .fwd x, _, s, t, μ, h => by
    obtain ⟨e, n₁, n₂, he, h1, h2, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    intro y
    cases x with
    | none => simp [Assignment.bindOpt, Assignment.empty, Pattern.fv]
    | some x => by_cases hy : y = x <;> simp [Assignment.bindOpt, Pattern.fv, hy]
  | .bwd x, _, s, t, μ, h => by
    obtain ⟨e, n₁, n₂, he, h1, h2, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    intro y
    cases x with
    | none => simp [Assignment.bindOpt, Assignment.empty, Pattern.fv]
    | some x => by_cases hy : y = x <;> simp [Assignment.bindOpt, Pattern.fv, hy]
  | .alt a b, hwf, s, t, μ, h => by
    intro x
    rcases h with h | h
    · exact sem_dom a hwf.1 h x
    · rw [sem_dom b hwf.2.1 h x, ← hwf.2.2]; rfl
  | .concat a b, hwf, s, t, μ, h => by
    obtain ⟨s₁, n, t₂, μ₁, μ₂, h1, h2, -, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    intro x
    simp only [Pattern.fv, Finset.mem_union, ← sem_dom a hwf.1 h1 x, ← sem_dom b hwf.2 h2 x,
      Assignment.join]
    cases μ₁ x <;> cases μ₂ x <;> simp
  | .filter ψ θ, hwf, s, t, μ, h => sem_dom ψ hwf h.1
  | .rep ψ n m, hwf, s, t, μ, h => by
    obtain ⟨i, -, -, h⟩ := h
    intro x
    cases i with
    | zero =>
      obtain ⟨n, hn, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Assignment.empty, Pattern.fv]
    | succ i =>
      obtain ⟨s', t', hc, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Assignment.empty, Pattern.fv]

end Pattern

/-! ### Queries -/

theorem hasArity_unique {S : List ℕ} : ∀ (q : Query) {n n' : ℕ},
    q.HasArity S n → q.HasArity S n' → n = n'
  | .rel r, n, n', h, h' => by
    simp only [Query.HasArity] at h h'; rw [h] at h'; exact Option.some.inj h'
  | .proj is q, n, n', h, h' => h.2.trans h'.2.symm
  | .sel θ q, n, n', h, h' => hasArity_unique q h h'
  | .prod q q', n, n', h, h' => by
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    obtain ⟨a', b', ha', hb', rfl⟩ := h'
    rw [hasArity_unique q ha ha', hasArity_unique q' hb hb']
  | .union q q', n, n', h, h' => hasArity_unique q h.1 h'.1
  | .diff q q', n, n', h, h' => hasArity_unique q h.1 h'.1
  | .const c, n, n', h, h' => h.trans h'.symm
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, n, n', h, h' => by
    obtain ⟨k, -, -, h1, -, -, -, -, -, -, -, rfl⟩ := h
    obtain ⟨k', -, -, h1', -, -, -, -, -, -, -, rfl⟩ := h'
    rw [hasArity_unique q₁ h1 h1']

theorem denotes_unique (D : Database) : ∀ (q : Query) {R R' : Set (List ℕ)},
    q.Denotes D R → q.Denotes D R' → R = R'
  | .rel r, R, R', h, h' => h.trans h'.symm
  | .proj is q, R, R', ⟨R₁, h1, h⟩, ⟨R₁', h1', h'⟩ => by
    rw [h, h', denotes_unique D q h1 h1']
  | .sel θ q, R, R', ⟨R₁, h1, h⟩, ⟨R₁', h1', h'⟩ => by
    rw [h, h', denotes_unique D q h1 h1']
  | .prod q q', R, R', ⟨R₁, R₂, h1, h2, h⟩, ⟨R₁', R₂', h1', h2', h'⟩ => by
    rw [h, h', denotes_unique D q h1 h1', denotes_unique D q' h2 h2']
  | .union q q', R, R', ⟨R₁, R₂, h1, h2, h⟩, ⟨R₁', R₂', h1', h2', h'⟩ => by
    rw [h, h', denotes_unique D q h1 h1', denotes_unique D q' h2 h2']
  | .diff q q', R, R', ⟨R₁, R₂, h1, h2, h⟩, ⟨R₁', R₂', h1', h2', h'⟩ => by
    rw [h, h', denotes_unique D q h1 h1', denotes_unique D q' h2 h2']
  | .const c, R, R', h, h' => h.2.trans h'.2.symm
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, R, R',
      ⟨R₁, R₂, R₃, R₄, R₅, R₆, h1, h2, h3, h4, h5, h6, _, h⟩,
      ⟨R₁', R₂', R₃', R₄', R₅', R₆', h1', h2', h3', h4', h5', h6', _, h'⟩ => by
    rw [h, h', denotes_unique D q₁ h1 h1', denotes_unique D q₂ h2 h2',
      denotes_unique D q₃ h3 h3', denotes_unique D q₄ h4 h4', denotes_unique D q₅ h5 h5',
      denotes_unique D q₆ h6 h6']

/-- The width of an output specification. -/
def wsum (k : ℕ) : List OutItem → ℕ
  | [] => 0
  | ω :: Ω => ω.width k + wsum k Ω

theorem wsum_eq (k : ℕ) (Ω : List OutItem) : wsum k Ω = (Ω.map (OutItem.width k)).sum := by
  induction Ω with
  | nil => rfl
  | cons ω Ω ih => simp [wsum, ih]

theorem conforms_mem {S : List ℕ} {D : Database} (hD : Conforms S D) {r n : ℕ}
    (hr : S[r]? = some n) {l : List ℕ} (hl : l ∈ D.getD r ∅) : l.length = n := by
  have hlen := hD.length_eq
  have hrS : r < S.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hr; exact absurd hr (by simp)
  have hrD : r < D.length := by omega
  rw [List.getD_eq_getElem _ _ hrD] at hl
  rw [List.getElem?_eq_getElem hrS, Option.some.injEq] at hr
  have := (List.forall₂_iff_get.mp hD).2 r hrD hrS
  simp only [List.get_eq_getElem] at this
  rw [← hr]
  exact this l hl

/-- Tuples of a denotation have the arity of the query, and their entries are in the active
domain. -/
theorem denotes_good {S : List ℕ} {D : Database} (hD : Conforms S D) : ∀ (q : Query) {n : ℕ}
    {R : Set (List ℕ)}, q.HasArity S n → q.Denotes D R → ∀ l ∈ R, l.length = n ∧ ∀ c ∈ l, c ∈ D.adom
  | .rel r, n, R, hn, h, l, hl => by
    simp only [Query.Denotes] at h
    subst h
    refine ⟨conforms_mem hD hn hl, fun c hc => ?_⟩
    have hrD : r < D.length := by
      by_contra hr; rw [List.getD_eq_default _ _ (by omega)] at hl; simp at hl
    rw [List.getD_eq_getElem _ _ hrD] at hl
    exact ⟨_, List.getElem_mem hrD, l, hl, hc⟩
  | .proj is q, n, R, ⟨⟨n', hq⟩, hn⟩, ⟨R', h1, h⟩, l, hl => by
    subst hn
    rw [h] at hl
    obtain ⟨t, ht, hf⟩ := hl
    refine ⟨hf.length_eq.symm, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hlen := hf.length_eq
    have := (List.forall₂_iff_get.mp hf).2 j (by omega) hj
    simp only [List.get_eq_getElem] at this
    exact (denotes_good hD q hq h1 t ht).2 _ (List.mem_of_getElem? this.2)
  | .sel θ q, n, R, hn, ⟨R', h1, h⟩, l, hl => by
    rw [h] at hl
    exact denotes_good hD q hn h1 l hl.1
  | .prod q q', n, R, ⟨a, b, ha, hb, hn⟩, ⟨R₁, R₂, h1, h2, h⟩, l, hl => by
    subst hn
    rw [h] at hl
    obtain ⟨x, hx, y, hy, rfl⟩ := hl
    have h1' := denotes_good hD q ha h1 x hx
    have h2' := denotes_good hD q' hb h2 y hy
    refine ⟨by simp [h1'.1, h2'.1], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact h1'.2 c hc
    · exact h2'.2 c hc
  | .union q q', n, R, ⟨ha, hb⟩, ⟨R₁, R₂, h1, h2, h⟩, l, hl => by
    rw [h] at hl
    rcases hl with hl | hl
    · exact denotes_good hD q ha h1 l hl
    · exact denotes_good hD q' hb h2 l hl
  | .diff q q', n, R, ⟨ha, hb⟩, ⟨R₁, R₂, h1, h2, h⟩, l, hl => by
    rw [h] at hl
    exact denotes_good hD q ha h1 l hl.1
  | .const c, n, R, hn, ⟨hc, h⟩, l, hl => by
    rw [h] at hl
    simp only [Set.mem_singleton_iff] at hl
    subst hl
    exact ⟨hn.symm, fun c' hc' => by simp at hc'; subst hc'; exact hc⟩
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, n, R,
      ⟨k, hk, _, a1, a2, a3, a4, a5, a6, hwf, hnd, hn⟩,
      ⟨R₁, R₂, R₃, R₄, R₅, R₆, h1, h2, h3, h4, h5, h6, _, h⟩, l, hl => by
    subst hn
    rw [h] at hl
    obtain ⟨s, t, μ, hm, vs, hvs, rfl⟩ := hl
    have hNE : ∀ x l, μ x = some l → l.length = k ∧ ∀ c ∈ l, c ∈ D.adom := by
      intro x l hx
      rcases (sem_props _ ψ hm).2 x l hx with hl | hl
      · exact denotes_good hD q₁ a1 h1 l hl
      · exact denotes_good hD q₂ a2 h2 l hl
    clear h hm hnd
    induction hvs with
    | nil => simp [List.map]
    | @cons ω l Ω' vs' hω _ ih =>
      simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons,
        List.mem_append]
      refine ⟨?_, fun c hc => ?_⟩
      · rw [ih.1]
        congr 1
        cases ω with
        | var x => exact (hNE x l hω).1
        | prop x c =>
          obtain ⟨a, v, -, -, rfl⟩ := hω
          rfl
      · rcases hc with hc | hc
        · cases ω with
          | var x => exact (hNE x l hω).2 c hc
          | prop x c' =>
            obtain ⟨a, v, -, hv, rfl⟩ := hω
            simp only [List.mem_singleton] at hc
            subst hc
            have := (denotes_good hD q₆ a6 h6 _ hv).2 c (by simp)
            exact this
        · exact ih.2 c hc

end PGQ
