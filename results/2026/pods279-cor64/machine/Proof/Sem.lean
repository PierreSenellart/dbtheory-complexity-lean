import Problem

/-!
# Basic semantic facts about PGQext queries
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

theorem List.Forall₂.exists_of_mem_right {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, .nil, b, hb => by simp at hb
  | a :: l₁, b' :: l₂, .cons h hl, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, by simp, h⟩
    · obtain ⟨a', ha', h'⟩ := List.Forall₂.exists_of_mem_right hl b hb
      exact ⟨a', by simp [ha'], h'⟩

namespace Problem

open Query

theorem Query.HasArity.unique {S : List ℕ} :
    ∀ {q : Query} {n n' : ℕ}, q.HasArity S n → q.HasArity S n' → n = n'
  | .rel r, n, n', h, h' => by
    simp only [HasArity] at h h'; rw [h] at h'; exact Option.some_inj.mp h'
  | .proj is q, n, n', h, h' => by
    simp only [HasArity] at h h'; rw [h.2, h'.2]
  | .sel _ q, n, n', h, h' => by
    simp only [HasArity] at h h'; exact HasArity.unique h h'
  | .prod q q', n, n', h, h' => by
    simp only [HasArity] at h h'
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    obtain ⟨a', b', ha', hb', rfl⟩ := h'
    rw [HasArity.unique ha ha', HasArity.unique hb hb']
  | .union q q', n, n', h, h' => by
    simp only [HasArity] at h h'; exact HasArity.unique h.1 h'.1
  | .diff q q', n, n', h, h' => by
    simp only [HasArity] at h h'; exact HasArity.unique h.1 h'.1
  | .const _, n, n', h, h' => by simp only [HasArity] at h h'; omega
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, n, n', h, h' => by
    simp only [HasArity] at h h'
    obtain ⟨k, -, -, h1, -, -, -, -, -, -, -, rfl⟩ := h
    obtain ⟨k', -, -, h1', -, -, -, -, -, -, -, rfl⟩ := h'
    rw [HasArity.unique h1 h1']

theorem Query.Denotes.unique {D : Database} :
    ∀ {q : Query} {R R' : Set (List ℕ)}, q.Denotes D R → q.Denotes D R' → R = R'
  | .rel r, R, R', h, h' => by simp only [Denotes] at h h'; rw [h, h']
  | .proj is q, R, R', h, h' => by
    simp only [Denotes] at h h'
    obtain ⟨A, hA, rfl⟩ := h
    obtain ⟨A', hA', rfl⟩ := h'
    rw [Denotes.unique hA hA']
  | .sel θ q, R, R', h, h' => by
    simp only [Denotes] at h h'
    obtain ⟨A, hA, rfl⟩ := h
    obtain ⟨A', hA', rfl⟩ := h'
    rw [Denotes.unique hA hA']
  | .prod q q', R, R', h, h' => by
    simp only [Denotes] at h h'
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    obtain ⟨A', B', hA', hB', rfl⟩ := h'
    rw [Denotes.unique hA hA', Denotes.unique hB hB']
  | .union q q', R, R', h, h' => by
    simp only [Denotes] at h h'
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    obtain ⟨A', B', hA', hB', rfl⟩ := h'
    rw [Denotes.unique hA hA', Denotes.unique hB hB']
  | .diff q q', R, R', h, h' => by
    simp only [Denotes] at h h'
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    obtain ⟨A', B', hA', hB', rfl⟩ := h'
    rw [Denotes.unique hA hA', Denotes.unique hB hB']
  | .const c, R, R', h, h' => by simp only [Denotes] at h h'; rw [h.2, h'.2]
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, R, R', h, h' => by
    simp only [Denotes] at h h'
    obtain ⟨A₁, A₂, A₃, A₄, A₅, A₆, h₁, h₂, h₃, h₄, h₅, h₆, -, rfl⟩ := h
    obtain ⟨B₁, B₂, B₃, B₄, B₅, B₆, h₁', h₂', h₃', h₄', h₅', h₆', -, rfl⟩ := h'
    rw [Denotes.unique h₁ h₁', Denotes.unique h₂ h₂', Denotes.unique h₃ h₃',
      Denotes.unique h₄ h₄', Denotes.unique h₅ h₅', Denotes.unique h₆ h₆']

/-! ### Patterns -/

theorem chain_endpoints {S : Set (List ℕ × List ℕ × Assignment)} {N : Set (List ℕ)}
    (hS : ∀ s t μ, (s, t, μ) ∈ S → s ∈ N ∧ t ∈ N) :
    ∀ {i : ℕ} {s t : List ℕ}, Chain S i s t → s ∈ N ∧ t ∈ N
  | 0, s, t, ⟨μ, h⟩ => hS _ _ _ h
  | i + 1, s, t, ⟨u, μ, h, hc⟩ => ⟨(hS _ _ _ h).1, (chain_endpoints hS hc).2⟩

theorem Pattern.mem_sem {G : View} :
    ∀ {ψ : Pattern}, ψ.WF → ∀ {s t : List ℕ} {μ : Assignment}, (s, t, μ) ∈ ψ.sem G →
      s ∈ G.N ∧ t ∈ G.N ∧ (∀ x, (μ x).isSome ↔ x ∈ ψ.fv) ∧
        ∀ x l, μ x = some l → l ∈ G.N ∪ G.E
  | .node x, _, s, t, μ, h => by
    simp only [Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq] at h
    obtain ⟨n, hn, rfl, rfl, rfl⟩ := h
    refine ⟨hn, hn, fun y => ?_, fun y l hl => ?_⟩
    · cases x <;> simp [Assignment.bindOpt, Assignment.empty, Pattern.fv]
    · cases x with
      | none => simp [Assignment.bindOpt, Assignment.empty] at hl
      | some x =>
        simp only [Assignment.bindOpt] at hl
        split_ifs at hl; cases hl; exact Or.inl hn
  | .fwd x, _, s, t, μ, h => by
    simp only [Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq] at h
    obtain ⟨e, n₁, n₂, he, h1, h2, rfl, rfl, rfl⟩ := h
    refine ⟨h1.2.1, h2.2.1, fun y => ?_, fun y l hl => ?_⟩
    · cases x <;> simp [Assignment.bindOpt, Assignment.empty, Pattern.fv]
    · cases x with
      | none => simp [Assignment.bindOpt, Assignment.empty] at hl
      | some x =>
        simp only [Assignment.bindOpt] at hl
        split_ifs at hl; cases hl; exact Or.inr he
  | .bwd x, _, s, t, μ, h => by
    simp only [Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq] at h
    obtain ⟨e, n₁, n₂, he, h1, h2, rfl, rfl, rfl⟩ := h
    refine ⟨h2.2.1, h1.2.1, fun y => ?_, fun y l hl => ?_⟩
    · cases x <;> simp [Assignment.bindOpt, Assignment.empty, Pattern.fv]
    · cases x with
      | none => simp [Assignment.bindOpt, Assignment.empty] at hl
      | some x =>
        simp only [Assignment.bindOpt] at hl
        split_ifs at hl; cases hl; exact Or.inr he
  | .concat a b, hwf, s, t, μ, h => by
    simp only [Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq] at h
    obtain ⟨s₁, n, t₂, μ₁, μ₂, ha, hb, -, rfl, rfl, rfl⟩ := h
    obtain ⟨hs, -, hfa, hla⟩ := Pattern.mem_sem hwf.1 ha
    obtain ⟨-, ht, hfb, hlb⟩ := Pattern.mem_sem hwf.2 hb
    refine ⟨hs, ht, fun y => ?_, fun y l hl => ?_⟩
    · simp only [Assignment.join, Pattern.fv, Finset.mem_union, ← hfa, ← hfb]
      cases μ₁ y <;> simp
    · simp only [Assignment.join] at hl
      cases h1 : μ₁ y with
      | none => rw [h1] at hl; exact hlb y l hl
      | some a => rw [h1] at hl; cases hl; exact hla y _ h1
  | .rep ψ n m, hwf, s, t, μ, h => by
    simp only [Pattern.sem, Set.mem_setOf_eq] at h
    obtain ⟨i, -, -, hi⟩ := h
    have hμ : μ = Assignment.empty ∧ s ∈ G.N ∧ t ∈ G.N := by
      cases i with
      | zero =>
        simp only [power, Set.mem_setOf_eq, Prod.mk.injEq] at hi
        obtain ⟨n, hn, rfl, rfl, rfl⟩ := hi
        exact ⟨rfl, hn, hn⟩
      | succ i =>
        simp only [power, Set.mem_setOf_eq, Prod.mk.injEq] at hi
        obtain ⟨s', t', hc, rfl, rfl, rfl⟩ := hi
        exact ⟨rfl, chain_endpoints (fun s t μ h => ⟨(Pattern.mem_sem (ψ := ψ) hwf.1 h).1,
          (Pattern.mem_sem (ψ := ψ) hwf.1 h).2.1⟩) hc⟩
    obtain ⟨rfl, hs, ht⟩ := hμ
    exact ⟨hs, ht, fun y => by simp [Assignment.empty, Pattern.fv],
      fun y l hl => by simp [Assignment.empty] at hl⟩
  | .filter ψ θ, hwf, s, t, μ, h => by
    simp only [Pattern.sem, Set.mem_setOf_eq] at h
    exact Pattern.mem_sem (ψ := ψ) hwf h.1
  | .alt a b, hwf, s, t, μ, h => by
    simp only [Pattern.sem, Set.mem_union] at h
    rcases h with h | h
    · exact Pattern.mem_sem hwf.1 h
    · obtain ⟨h1, h2, h3, h4⟩ := Pattern.mem_sem hwf.2.1 h
      refine ⟨h1, h2, fun y => ?_, h4⟩
      rw [h3, Pattern.fv, hwf.2.2]

theorem conforms_get {S : List ℕ} {D : Database} (hc : Conforms S D) {r n : ℕ}
    (hr : S[r]? = some n) : ∀ t ∈ D.getD r ∅, t.length = n := by
  have hl := hc.length_eq
  have hrS : r < S.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hr; cases hr
  have hrD : r < D.length := by omega
  rw [List.getElem?_eq_getElem hrS, Option.some_inj] at hr
  rw [List.getD_eq_getElem _ _ hrD]
  have := (List.forall₂_iff_get.mp hc).2 r hrD hrS
  simpa [← hr] using this

theorem mem_adom_of_getD {D : Database} {r : ℕ} {t : List ℕ} (ht : t ∈ D.getD r ∅) :
    ∀ c ∈ t, c ∈ D.adom := by
  intro c hc
  by_cases hr : r < D.length
  · rw [List.getD_eq_getElem _ _ hr] at ht
    exact ⟨_, List.getElem_mem hr, t, ht, hc⟩
  · rw [List.getD_eq_default _ _ (by omega)] at ht; simp at ht

/-- Every tuple in the result of a well-formed query on a database over the schema has the
arity of the query, and its entries are in the active domain. -/
theorem Query.denotes_arity {S : List ℕ} {D : Database} (hc : Conforms S D) :
    ∀ {q : Query} {n : ℕ} {R : Set (List ℕ)}, q.HasArity S n → q.Denotes D R →
      ∀ t ∈ R, t.length = n ∧ ∀ c ∈ t, c ∈ D.adom
  | .rel r, n, R, h, hR, t, ht => by
    simp only [HasArity] at h; simp only [Denotes] at hR; subst hR
    exact ⟨conforms_get hc h t ht, mem_adom_of_getD ht⟩
  | .proj is q, n, R, h, hR, u, hu => by
    simp only [HasArity] at h; simp only [Denotes] at hR
    obtain ⟨⟨n', hn'⟩, rfl⟩ := h
    obtain ⟨R', hR', rfl⟩ := hR
    obtain ⟨t, ht, hf⟩ := hu
    refine ⟨hf.length_eq.symm, fun c hc' => ?_⟩
    obtain ⟨i, -, -, hi⟩ := List.Forall₂.exists_of_mem_right hf c hc'
    exact (Query.denotes_arity hc hn' hR' t ht).2 c (List.mem_of_getElem? hi)
  | .sel θ q, n, R, h, hR, t, ht => by
    simp only [HasArity] at h; simp only [Denotes] at hR
    obtain ⟨R', hR', rfl⟩ := hR
    exact Query.denotes_arity hc h hR' t ht.1
  | .prod q q', n, R, h, hR, t, ht => by
    simp only [HasArity] at h; simp only [Denotes] at hR
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    obtain ⟨R₁, R₂, h₁, h₂, rfl⟩ := hR
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    have := Query.denotes_arity hc ha h₁ x hx
    have := Query.denotes_arity hc hb h₂ y hy
    refine ⟨by simp [*], fun c hc' => ?_⟩
    rcases List.mem_append.mp hc' with h | h
    · exact (Query.denotes_arity hc ha h₁ x hx).2 c h
    · exact (Query.denotes_arity hc hb h₂ y hy).2 c h
  | .union q q', n, R, h, hR, t, ht => by
    simp only [HasArity] at h; simp only [Denotes] at hR
    obtain ⟨R₁, R₂, h₁, h₂, rfl⟩ := hR
    rcases ht with ht | ht
    · exact Query.denotes_arity hc h.1 h₁ t ht
    · exact Query.denotes_arity hc h.2 h₂ t ht
  | .diff q q', n, R, h, hR, t, ht => by
    simp only [HasArity] at h; simp only [Denotes] at hR
    obtain ⟨R₁, R₂, h₁, h₂, rfl⟩ := hR
    exact Query.denotes_arity hc h.1 h₁ t ht.1
  | .const c, n, R, h, hR, t, ht => by
    simp only [HasArity] at h; simp only [Denotes] at hR
    obtain ⟨hc', rfl⟩ := hR
    rw [Set.mem_singleton_iff] at ht; subst ht
    exact ⟨by simp [h], fun c' hc'' => by simp at hc''; subst hc''; exact hc'⟩
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, n, R, h, hR, u, hu => by
    simp only [HasArity] at h; simp only [Denotes] at hR
    obtain ⟨k, -, -, h1, h2, -, -, -, h6, hwf, -, rfl⟩ := h
    obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, d₁, d₂, d₃, d₄, d₅, d₆, -, rfl⟩ := hR
    obtain ⟨s, t, μ, hm, vs, hvs, rfl⟩ := hu
    have hmem := Pattern.mem_sem hwf hm
    have hval : ∀ ω l, OutItem.Val ⟨R₁, R₂, R₃, R₄, R₅, R₆⟩ μ ω l →
        l.length = ω.width k ∧ ∀ c ∈ l, c ∈ D.adom := by
      intro ω l hl
      cases ω with
      | var x =>
        have hl' := hmem.2.2.2 x l hl
        rcases hl' with hl' | hl'
        · exact Query.denotes_arity hc h1 d₁ l hl'
        · exact Query.denotes_arity hc h2 d₂ l hl'
      | prop x key =>
        obtain ⟨a, v, -, hp, rfl⟩ := hl
        have := (Query.denotes_arity hc h6 d₆ _ hp).2 v (by simp)
        exact ⟨rfl, fun c hc' => by simp at hc'; subst hc'; exact this⟩
    clear hm hmem
    induction hvs with
    | nil => simp
    | @cons ω l Ω' vs' h₀ _ ih =>
      obtain ⟨hl, ha⟩ := hval ω l h₀
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨by simp [hl, ih1], fun c hc' => ?_⟩
      rw [List.flatten_cons, List.mem_append] at hc'
      rcases hc' with hc' | hc'
      · exact ha c hc'
      · exact ih2 c hc'

end Problem
