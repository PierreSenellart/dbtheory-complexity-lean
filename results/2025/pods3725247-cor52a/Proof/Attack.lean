import Problem

/-!
# Attack graphs: a cycle yields a cycle of length two

The classical lemma (Koutris–Wijsen): if `F` attacks `G` and `G` attacks a variable `x`, then
either `F` attacks `x` or `G` attacks `F`. Hence a cyclic attack graph has two atoms that
attack each other.
-/

namespace Problem

namespace Query

variable (q : Query)

/-- A walk of variables `a = x₁, …, xₙ = c` in which consecutive variables occur together in
some atom, and every variable satisfies `S`. -/
inductive Walk (S : ℕ → Prop) : ℕ → ℕ → Prop
  | single {a : ℕ} : S a → Walk S a a
  | cons {a b c : ℕ} : S a → q.Cooccur a b → Walk S b c → Walk S a c

variable {q}

theorem Walk.first {S : ℕ → Prop} {a c : ℕ} (w : q.Walk S a c) : S a := by
  cases w with
  | single h => exact h
  | cons h _ _ => exact h

theorem Walk.last {S : ℕ → Prop} {a c : ℕ} (w : q.Walk S a c) : S c := by
  induction w with
  | single h => exact h
  | cons _ _ _ ih => exact ih

theorem Walk.append {S : ℕ → Prop} {a b c : ℕ} (w₁ : q.Walk S a b) (w₂ : q.Walk S b c) :
    q.Walk S a c := by
  induction w₁ with
  | single _ => exact w₂
  | cons h hco _ ih => exact .cons h hco (ih w₂)

theorem Walk.append_step {S : ℕ → Prop} {a b c d : ℕ} (w₁ : q.Walk S a b) (hbc : q.Cooccur b c)
    (w₂ : q.Walk S c d) : q.Walk S a d := by
  induction w₁ with
  | single h => exact .cons h hbc w₂
  | cons h hco _ ih => exact .cons h hco (ih hbc)

theorem Walk.mono {S T : ℕ → Prop} (hST : ∀ x, S x → T x) {a c : ℕ} (w : q.Walk S a c) :
    q.Walk T a c := by
  induction w with
  | single h => exact .single (hST _ h)
  | cons h hco _ ih => exact .cons (hST _ h) hco ih

/-- A walk in `S` either stays in `T`, or has a prefix ending at a variable outside `T`. -/
theorem Walk.split {S : ℕ → Prop} (T : ℕ → Prop) {a c : ℕ} (w : q.Walk S a c) :
    q.Walk (fun x => S x ∧ T x) a c ∨ ∃ y, ¬ T y ∧ q.Walk S a y := by
  induction w with
  | @single a h =>
    by_cases hT : T a
    · exact .inl (.single ⟨h, hT⟩)
    · exact .inr ⟨a, hT, .single h⟩
  | @cons a b c h hco _ ih =>
    by_cases hT : T a
    · rcases ih with w' | ⟨y, hy, wy⟩
      · exact .inl (.cons ⟨h, hT⟩ hco w')
      · exact .inr ⟨y, hy, .cons h hco wy⟩
    · exact .inr ⟨a, hT, .single h⟩

theorem walk_of_list {S : ℕ → Prop} :
    ∀ (x₁ : ℕ) (rest : List ℕ) (x : ℕ), (x₁ :: rest).getLast? = some x →
      (x₁ :: rest).IsChain q.Cooccur → (∀ v ∈ x₁ :: rest, S v) → q.Walk S x₁ x := by
  intro x₁ rest
  induction rest generalizing x₁ with
  | nil =>
    intro x hl _ hS
    simp at hl
    subst hl
    exact .single (hS _ (by simp))
  | cons y rest ih =>
    intro x hl hc hS
    rw [List.isChain_cons_cons] at hc
    have hl' : (y :: rest).getLast? = some x := by
      rw [List.getLast?_cons_cons] at hl; exact hl
    exact .cons (hS _ (by simp)) hc.1
      (ih y x hl' hc.2 (fun v hv => hS v (List.mem_cons_of_mem _ hv)))

theorem list_of_walk {S : ℕ → Prop} {a c : ℕ} (w : q.Walk S a c) :
    ∃ rest : List ℕ, (a :: rest).getLast? = some c ∧ (a :: rest).IsChain q.Cooccur ∧
      ∀ v ∈ a :: rest, S v := by
  induction w with
  | @single a h => exact ⟨[], by simp, .singleton _, by simpa using h⟩
  | @cons a b c h hco _ ih =>
    obtain ⟨rest, hl, hc, hS⟩ := ih
    refine ⟨b :: rest, ?_, ?_, ?_⟩
    · rw [List.getLast?_cons_cons]; exact hl
    · exact List.isChain_cons_cons.mpr ⟨hco, hc⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h
      · exact hS v hv

theorem attacks_iff (i : Fin q.length) (x : ℕ) :
    q.Attacks i x ↔
      ∃ x₁ ∈ (q.atom i).nonkey, q.Walk (fun v => ¬ q.InKeyClosure i v) x₁ x := by
  constructor
  · rintro ⟨x₁, rest, h1, hl, hc, hS⟩
    exact ⟨x₁, h1, walk_of_list x₁ rest x hl hc hS⟩
  · rintro ⟨x₁, h1, w⟩
    obtain ⟨rest, hl, hc, hS⟩ := list_of_walk w
    exact ⟨x₁, rest, h1, hl, hc, hS⟩

theorem cooccur_of_mem {j : Fin q.length} {u v : ℕ} (hu : u ∈ (q.atom j).vars)
    (hv : v ∈ (q.atom j).vars) : q.Cooccur u v := ⟨j, hu, hv⟩

theorem mem_vars_of_key {a : Atom} {x : ℕ} (h : x ∈ a.key) : x ∈ a.vars :=
  List.mem_append_left _ h

theorem mem_vars_of_nonkey {a : Atom} {x : ℕ} (h : x ∈ a.nonkey) : x ∈ a.vars :=
  List.mem_append_right _ h

/-- If some key variable of `G` is outside `F⁺`, every variable of `F⁺ \ G⁺` is joined to a
key variable of `F` by a walk outside `G⁺`. -/
theorem closure_walk {F G : Fin q.length}
    (hKG : ∃ u ∈ (q.atom G).key, ¬ q.InKeyClosure F u) :
    ∀ w, q.InKeyClosure F w → ¬ q.InKeyClosure G w →
      ∃ z ∈ (q.atom F).key, q.Walk (fun v => ¬ q.InKeyClosure G v) w z := by
  intro w hw
  induction hw with
  | @base x hx => intro hG; exact ⟨x, hx, .single hG⟩
  | @step j x hjF hkeys hxj ih =>
    intro hG
    by_cases hjG : j = G
    · subst hjG
      obtain ⟨u, hu, hnu⟩ := hKG
      exact absurd (hkeys u hu) hnu
    · by_cases hall : ∀ y ∈ (q.atom j).key, q.InKeyClosure G y
      · exact absurd (InKeyClosure.step hjG hall hxj) hG
      · push Not at hall
        obtain ⟨y, hy, hny⟩ := hall
        obtain ⟨z, hz, wz⟩ := ih y hy hny
        exact ⟨z, hz, .cons hG (cooccur_of_mem hxj (mem_vars_of_key hy)) wz⟩

/-- **Koutris–Wijsen**: if `F` attacks `G` and `G` attacks `x`, then `F` attacks `x` or `G`
attacks `F`. -/
theorem attack_trans {F G : Fin q.length} (hFG : q.AttackEdge F G) {x : ℕ}
    (hGx : q.Attacks G x) : q.Attacks F x ∨ q.AttackEdge G F := by
  obtain ⟨hne, u, hu, hFu⟩ := hFG
  obtain ⟨x₁, hx₁, w1⟩ := (attacks_iff F u).mp hFu
  obtain ⟨y₁, hy₁, w2⟩ := (attacks_iff G x).mp hGx
  rcases w2.split (fun v => ¬ q.InKeyClosure F v) with w2' | ⟨y, hyF, wy⟩
  · left
    refine (attacks_iff F x).mpr ⟨x₁, hx₁, ?_⟩
    exact w1.append_step (cooccur_of_mem (mem_vars_of_key hu) (mem_vars_of_nonkey hy₁))
      (w2'.mono fun _ h => h.2)
  · right
    have hyF' : q.InKeyClosure F y := not_not.mp hyF
    obtain ⟨z, hz, wz⟩ := closure_walk ⟨u, hu, w1.last⟩ y hyF' wy.last
    exact ⟨Ne.symm hne, z, hz, (attacks_iff G z).mpr ⟨y₁, hy₁, wy.append wz⟩⟩

theorem transGen_edge_or_two_cycle {i j : Fin q.length}
    (h : Relation.TransGen q.AttackEdge i j) :
    q.AttackEdge i j ∨ ∃ F G, q.AttackEdge F G ∧ q.AttackEdge G F := by
  induction h with
  | single h => exact .inl h
  | @tail j k _ hjk ih =>
    rcases ih with hij | h2
    · obtain ⟨hjk', x, hx, hjx⟩ := hjk
      rcases attack_trans hij hjx with hix | hji
      · by_cases hik : i = k
        · subst hik
          exact .inr ⟨i, j, hij, ⟨hjk', x, hx, hjx⟩⟩
        · exact .inl ⟨hik, x, hx, hix⟩
      · exact .inr ⟨i, j, hij, hji⟩
    · exact .inr h2

/-- A cyclic attack graph has two atoms that attack each other. -/
theorem exists_two_cycle (h : q.AttackGraphHasCycle) :
    ∃ F G, q.AttackEdge F G ∧ q.AttackEdge G F := by
  obtain ⟨i, hi⟩ := h
  rcases transGen_edge_or_two_cycle hi with h1 | h2
  · exact absurd rfl h1.1
  · exact h2

end Query

end Problem
