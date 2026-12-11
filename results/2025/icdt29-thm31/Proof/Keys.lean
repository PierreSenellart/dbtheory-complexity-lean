import Spec

/-!
# Annotated tokens

Each token of `Spec.toks j` gets a *key*, a list of natural numbers recording its role in the
instance (which declaration, rule, atom, argument, letter). Keys are strictly increasing along
the token list, and the set of (key, token) pairs has an explicit description.
-/

namespace FCD

open Problem Spec

/-- The first token of an atom. -/
def atomHd : Atom → Tok
  | .eq x _ => .num .eqv x
  | .rel R _ => .num .rsym R

/-- The remaining tokens of an atom. -/
def atomIt : Atom → List Tok
  | .eq _ α => α.map psymTok
  | .rel _ args => args.map (.num .rarg)

theorem atomToks_eq (φ : Atom) : atomToks φ = atomHd φ :: atomIt φ := by
  cases φ <;> rfl

/-- Annotated tokens of an atom. -/
def atomKT (r a : ℕ) (φ : Atom) : List (List ℕ × Tok) :=
  ([3, r, 2, a, 0], atomHd φ) :: (atomIt φ).mapIdx (fun i t => ([3, r, 2, a, 1, i], t))

/-- Annotated tokens of a rule. -/
def ruleKT (r : ℕ) (ρ : Rule) : List (List ℕ × Tok) :=
  ([3, r, 0], .num .head ρ.head) :: (ρ.headArgs.mapIdx (fun i x => ([3, r, 1, i], .num .harg x)) ++
    (ρ.body.mapIdx (fun a φ => atomKT r a φ)).flatten)

/-- Annotated tokens of a declaration. -/
def relKT (m : ℕ) (p : RelSym × ℕ) : List (List ℕ × Tok) :=
  ([1, m, 0], .num .rel p.1) :: (List.range p.2).map (fun i => ([1, m, 1, i], .tally))

/-- Annotated tokens of an instance. -/
def kt (j : Instance) : List (List ℕ × Tok) :=
  ([0], .num .univ j.program.univ) :: ((j.program.rels.mapIdx relKT).flatten ++
    (([2], .num .ans j.program.ans) :: ((j.program.rules.mapIdx ruleKT).flatten ++
      j.word.mapIdx (fun l a => ([4, l], .num .letter a)))))

theorem map_snd_mapIdx {α β : Type} (f : ℕ → α → β) (k : ℕ → α → List ℕ) (l : List α) :
    (l.mapIdx (fun i x => (k i x, f i x))).map Prod.snd = l.mapIdx f := by
  apply List.ext_getElem <;> simp

theorem map_snd_mapIdx' {α : Type} (k : ℕ → α → List ℕ) (l : List α) :
    (l.mapIdx (fun i x => (k i x, x))).map Prod.snd = l := by
  apply List.ext_getElem <;> simp

theorem map_snd_flatten_mapIdx {α β : Type} (f : ℕ → α → List (List ℕ × β)) (g : α → List β)
    (l : List α) (h : ∀ i x, (f i x).map Prod.snd = g x) :
    ((l.mapIdx f).flatten).map Prod.snd = l.flatMap g := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [List.mapIdx_cons, List.flatten_cons, List.map_append, h, List.flatMap_cons,
      ih (fun i => f (i + 1)) (fun i => h (i + 1))]

theorem map_snd_atomKT (r a : ℕ) (φ : Atom) : (atomKT r a φ).map Prod.snd = atomToks φ := by
  rw [atomKT, atomToks_eq, List.map_cons, map_snd_mapIdx' (fun i _ => [3, r, 2, a, 1, i])]

theorem map_snd_ruleKT (r : ℕ) (ρ : Rule) : (ruleKT r ρ).map Prod.snd = ruleToks ρ := by
  rw [ruleKT, ruleToks, List.map_cons, List.map_append,
    map_snd_mapIdx (fun _ x => Tok.num .harg x) (fun i _ => [3, r, 1, i]),
    map_snd_flatten_mapIdx _ atomToks _ (fun a φ => map_snd_atomKT r a φ)]
  congr 2
  apply List.ext_getElem <;> simp

theorem map_snd_relKT (m : ℕ) (p : RelSym × ℕ) : (relKT m p).map Prod.snd = relToks p := by
  simp only [relKT, relToks, List.map_cons, List.map_map, List.cons.injEq, true_and]
  apply List.ext_getElem <;> simp

theorem map_snd_kt (j : Instance) : (kt j).map Prod.snd = toks j := by
  rw [kt, toks]
  simp only [List.map_cons, List.map_append]
  rw [map_snd_flatten_mapIdx _ relToks _ (fun m p => map_snd_relKT m p),
    map_snd_flatten_mapIdx _ ruleToks _ (fun r ρ => map_snd_ruleKT r ρ),
    map_snd_mapIdx (fun _ a => Tok.num .letter a) (fun l _ => [4, l])]
  congr 4
  apply List.ext_getElem <;> simp

/-! ### The explicit description of the annotated tokens -/

/-- The valid (key, token) pairs of an instance. -/
def Valid (j : Instance) (k : List ℕ) (t : Tok) : Prop :=
  (k = [0] ∧ t = .num .univ j.program.univ) ∨
  (∃ m p, j.program.rels[m]? = some p ∧ k = [1, m, 0] ∧ t = .num .rel p.1) ∨
  (∃ m p i, j.program.rels[m]? = some p ∧ i < p.2 ∧ k = [1, m, 1, i] ∧ t = .tally) ∨
  (k = [2] ∧ t = .num .ans j.program.ans) ∨
  (∃ r ρ, j.program.rules[r]? = some ρ ∧ k = [3, r, 0] ∧ t = .num .head ρ.head) ∨
  (∃ r ρ i x, j.program.rules[r]? = some ρ ∧ ρ.headArgs[i]? = some x ∧ k = [3, r, 1, i] ∧
    t = .num .harg x) ∨
  (∃ r ρ a φ, j.program.rules[r]? = some ρ ∧ ρ.body[a]? = some φ ∧ k = [3, r, 2, a, 0] ∧
    t = atomHd φ) ∨
  (∃ r ρ a φ i, j.program.rules[r]? = some ρ ∧ ρ.body[a]? = some φ ∧
    (atomIt φ)[i]? = some t ∧ k = [3, r, 2, a, 1, i]) ∨
  (∃ l a, j.word[l]? = some a ∧ k = [4, l] ∧ t = .num .letter a)

theorem mem_mapIdx_iff' {α β : Type} {f : ℕ → α → β} {b : β} {l : List α} :
    b ∈ l.mapIdx f ↔ ∃ i x, l[i]? = some x ∧ f i x = b := by
  rw [List.mem_mapIdx]
  constructor
  · rintro ⟨i, h, rfl⟩
    exact ⟨i, l[i], by simp [h], rfl⟩
  · rintro ⟨i, x, hx, rfl⟩
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨i, h, rfl⟩

theorem mem_flatten_mapIdx_iff {α β : Type} {f : ℕ → α → List β} {b : β} {l : List α} :
    b ∈ (l.mapIdx f).flatten ↔ ∃ i x, l[i]? = some x ∧ b ∈ f i x := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨s, hs, hb⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_mapIdx_iff'.mp hs
    exact ⟨i, x, hx, hb⟩
  · rintro ⟨i, x, hx, hb⟩
    exact ⟨f i x, mem_mapIdx_iff'.mpr ⟨i, x, hx, rfl⟩, hb⟩

theorem mem_atomKT (r a : ℕ) (φ : Atom) (k : List ℕ) (t : Tok) :
    (k, t) ∈ atomKT r a φ ↔ (k = [3, r, 2, a, 0] ∧ t = atomHd φ) ∨
      ∃ i, (atomIt φ)[i]? = some t ∧ k = [3, r, 2, a, 1, i] := by
  rw [atomKT, List.mem_cons, mem_mapIdx_iff']
  simp only [Prod.mk.injEq]
  constructor
  · rintro (h | ⟨i, x, hx, h1, h2⟩)
    · exact Or.inl h
    · subst h2; exact Or.inr ⟨i, hx, h1.symm⟩
  · rintro (h | ⟨i, hx, h1⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, t, hx, h1.symm, rfl⟩

theorem mem_ruleKT (r : ℕ) (ρ : Rule) (k : List ℕ) (t : Tok) :
    (k, t) ∈ ruleKT r ρ ↔ (k = [3, r, 0] ∧ t = .num .head ρ.head) ∨
      (∃ i x, ρ.headArgs[i]? = some x ∧ k = [3, r, 1, i] ∧ t = .num .harg x) ∨
      (∃ a φ, ρ.body[a]? = some φ ∧ k = [3, r, 2, a, 0] ∧ t = atomHd φ) ∨
      (∃ a φ i, ρ.body[a]? = some φ ∧ (atomIt φ)[i]? = some t ∧ k = [3, r, 2, a, 1, i]) := by
  rw [ruleKT, List.mem_cons, List.mem_append, mem_mapIdx_iff', mem_flatten_mapIdx_iff]
  simp only [Prod.mk.injEq, mem_atomKT]
  constructor
  · rintro (h | ⟨i, x, hx, h1, h2⟩ | ⟨a, φ, hφ, h | ⟨i, hi, h1⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, x, hx, h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, φ, hφ, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, φ, i, hφ, hi, h1⟩))
  · rintro (h | ⟨i, x, hx, h1, h2⟩ | ⟨a, φ, hφ, h⟩ | ⟨a, φ, i, hφ, hi, h1⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, x, hx, h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨a, φ, hφ, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨a, φ, hφ, Or.inr ⟨i, hi, h1⟩⟩)

theorem mem_relKT (m : ℕ) (p : RelSym × ℕ) (k : List ℕ) (t : Tok) :
    (k, t) ∈ relKT m p ↔ (k = [1, m, 0] ∧ t = .num .rel p.1) ∨
      (∃ i, i < p.2 ∧ k = [1, m, 1, i] ∧ t = .tally) := by
  rw [relKT, List.mem_cons, List.mem_map]
  simp only [Prod.mk.injEq, List.mem_range]
  constructor
  · rintro (h | ⟨i, hi, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h1.symm, h2.symm⟩
  · rintro (h | ⟨i, hi, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, h1.symm, h2.symm⟩

theorem mem_kt (j : Instance) (k : List ℕ) (t : Tok) : (k, t) ∈ kt j ↔ Valid j k t := by
  rw [kt, Valid]
  simp only [List.mem_cons, List.mem_append, mem_flatten_mapIdx_iff, mem_mapIdx_iff',
    Prod.mk.injEq, mem_relKT, mem_ruleKT]
  constructor
  · rintro (h | ⟨m, p, hp, h | ⟨i, hi, h1, h2⟩⟩ | h | ⟨r, ρ, hρ, h | ⟨i, x, hx, h1, h2⟩ |
      ⟨a, φ, hφ, h⟩ | ⟨a, φ, i, hφ, hi, h1⟩⟩ | ⟨l, a, ha, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨m, p, hp, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨m, p, i, hp, hi, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ρ, hρ, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ρ, i, x, hρ, hx, h1, h2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ρ, a, φ, hρ, hφ, h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨r, ρ, a, φ, i, hρ, hφ, hi, h1⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨l, a, ha, h1.symm, h2.symm⟩)))))))
  · rintro (h | ⟨m, p, hp, h⟩ | ⟨m, p, i, hp, hi, h1, h2⟩ | h | ⟨r, ρ, hρ, h⟩ |
      ⟨r, ρ, i, x, hρ, hx, h1, h2⟩ | ⟨r, ρ, a, φ, hρ, hφ, h⟩ | ⟨r, ρ, a, φ, i, hρ, hφ, hi, h1⟩ |
      ⟨l, a, ha, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨m, p, hp, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨m, p, hp, Or.inr ⟨i, hi, h1, h2⟩⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ρ, hρ, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ρ, hρ, Or.inr (Or.inl ⟨i, x, hx, h1, h2⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ρ, hρ, Or.inr (Or.inr (Or.inl ⟨a, φ, hφ, h⟩))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨r, ρ, hρ, Or.inr (Or.inr (Or.inr ⟨a, φ, i, hφ, hi, h1⟩))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, a, ha, h1.symm, h2.symm⟩)))

end FCD

namespace FCD

open Problem Spec

/-! ### Keys are strictly increasing -/

theorem pairwise_mapIdx_iff {α β : Type} {R : β → β → Prop} {f : ℕ → α → β} {l : List α} :
    (l.mapIdx f).Pairwise R ↔ ∀ i i' x x', i < i' → l[i]? = some x → l[i']? = some x' →
      R (f i x) (f i' x') := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i i' x x' hii hx hx'
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx'
    have := h i i' (by simpa using hi) (by simpa using hi') hii
    simpa using this
  · intro h i i' hi hi' hii
    simp only [List.getElem_mapIdx]
    simp only [List.length_mapIdx] at hi hi'
    exact h i i' _ _ hii (by simp [hi]) (by simp [hi'])

theorem pairwise_flatten_mapIdx_iff {α β : Type} {R : β → β → Prop} {f : ℕ → α → List β}
    {l : List α} :
    (l.mapIdx f).flatten.Pairwise R ↔ (∀ i x, l[i]? = some x → (f i x).Pairwise R) ∧
      ∀ i i' x x', i < i' → l[i]? = some x → l[i']? = some x' →
        ∀ y ∈ f i x, ∀ y' ∈ f i' x', R y y' := by
  rw [List.pairwise_flatten, pairwise_mapIdx_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i x hx => h1 _ (mem_mapIdx_iff'.mpr ⟨i, x, hx, rfl⟩), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, h2⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_mapIdx_iff'.mp hs
    exact h1 i x hx

/-- The order on keys, read on annotated tokens. -/
abbrev KLt (a b : List ℕ × Tok) : Prop := a.1 < b.1

theorem key_atomKT {r a : ℕ} {φ : Atom} {y : List ℕ × Tok} (h : y ∈ atomKT r a φ) :
    ∃ rest, y.1 = 3 :: r :: 2 :: a :: rest := by
  obtain ⟨k, t⟩ := y
  rcases (mem_atomKT r a φ k t).mp h with ⟨rfl, -⟩ | ⟨i, -, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem key_ruleKT {r : ℕ} {ρ : Rule} {y : List ℕ × Tok} (h : y ∈ ruleKT r ρ) :
    ∃ rest, y.1 = 3 :: r :: rest := by
  obtain ⟨k, t⟩ := y
  rcases (mem_ruleKT r ρ k t).mp h with ⟨rfl, -⟩ | ⟨i, x, -, rfl, -⟩ | ⟨a, φ, -, rfl, -⟩ |
    ⟨a, φ, i, -, -, rfl⟩ <;> exact ⟨_, rfl⟩

theorem key_relKT {m : ℕ} {p : RelSym × ℕ} {y : List ℕ × Tok} (h : y ∈ relKT m p) :
    ∃ rest, y.1 = 1 :: m :: rest := by
  obtain ⟨k, t⟩ := y
  rcases (mem_relKT m p k t).mp h with ⟨rfl, -⟩ | ⟨i, -, rfl, -⟩ <;> exact ⟨_, rfl⟩

theorem pairwise_atomKT (r a : ℕ) (φ : Atom) : (atomKT r a φ).Pairwise KLt := by
  rw [atomKT, List.pairwise_cons, pairwise_mapIdx_iff]
  refine ⟨fun y hy => ?_, fun i i' x x' hii _ _ => ?_⟩
  · obtain ⟨i, x, -, rfl⟩ := mem_mapIdx_iff'.mp hy
    simp [KLt, List.cons_lt_cons_iff]
  · simp [KLt, List.cons_lt_cons_iff, hii]

theorem pairwise_ruleKT (r : ℕ) (ρ : Rule) : (ruleKT r ρ).Pairwise KLt := by
  rw [ruleKT, List.pairwise_cons, List.pairwise_append, pairwise_mapIdx_iff,
    pairwise_flatten_mapIdx_iff]
  refine ⟨fun y hy => ?_, ⟨fun i i' x x' hii _ _ => ?_, ⟨fun a φ _ => pairwise_atomKT r a φ,
    fun a a' φ φ' haa _ _ y hy y' hy' => ?_⟩, fun y hy y' hy' => ?_⟩⟩
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨i, x, -, rfl⟩ := mem_mapIdx_iff'.mp hy
      simp [KLt, List.cons_lt_cons_iff]
    · obtain ⟨a, φ, -, hy⟩ := mem_flatten_mapIdx_iff.mp hy
      obtain ⟨rest, h⟩ := key_atomKT hy
      simp [KLt, h, List.cons_lt_cons_iff]
  · simp [KLt, List.cons_lt_cons_iff, hii]
  · obtain ⟨rest, h⟩ := key_atomKT hy
    obtain ⟨rest', h'⟩ := key_atomKT hy'
    simp [KLt, h, h', List.cons_lt_cons_iff, haa]
  · obtain ⟨i, x, -, rfl⟩ := mem_mapIdx_iff'.mp hy
    obtain ⟨a, φ, -, hy'⟩ := mem_flatten_mapIdx_iff.mp hy'
    obtain ⟨rest, h⟩ := key_atomKT hy'
    simp [KLt, h, List.cons_lt_cons_iff]

theorem pairwise_relKT (m : ℕ) (p : RelSym × ℕ) : (relKT m p).Pairwise KLt := by
  rw [relKT, List.pairwise_cons, List.pairwise_map]
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    simp [KLt, List.cons_lt_cons_iff]
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := p.2))
    intro i i' _ _ h
    simp [KLt, List.cons_lt_cons_iff, h]

theorem pairwise_kt (j : Instance) : (kt j).Pairwise KLt := by
  rw [kt, List.pairwise_cons, List.pairwise_append, List.pairwise_cons, List.pairwise_append,
    pairwise_flatten_mapIdx_iff, pairwise_flatten_mapIdx_iff, pairwise_mapIdx_iff]
  have hrel : ∀ y ∈ (j.program.rels.mapIdx relKT).flatten, ∃ rest, y.1 = 1 :: rest := by
    intro y hy
    obtain ⟨m, p, -, hy⟩ := mem_flatten_mapIdx_iff.mp hy
    obtain ⟨rest, h⟩ := key_relKT hy
    exact ⟨_, h⟩
  have hrule : ∀ y ∈ (j.program.rules.mapIdx ruleKT).flatten, ∃ rest, y.1 = 3 :: rest := by
    intro y hy
    obtain ⟨r, ρ, -, hy⟩ := mem_flatten_mapIdx_iff.mp hy
    obtain ⟨rest, h⟩ := key_ruleKT hy
    exact ⟨_, h⟩
  have hword : ∀ y ∈ j.word.mapIdx (fun l a => (([4, l] : List ℕ), Tok.num .letter a)),
      ∃ rest, y.1 = 4 :: rest := by
    intro y hy
    obtain ⟨l, a, -, rfl⟩ := mem_mapIdx_iff'.mp hy
    exact ⟨_, rfl⟩
  refine ⟨?_, ⟨fun m p _ => pairwise_relKT m p, fun m m' p p' hmm _ _ y hy y' hy' => ?_⟩,
    ⟨?_, ⟨fun r ρ _ => pairwise_ruleKT r ρ, fun r r' ρ ρ' hrr _ _ y hy y' hy' => ?_⟩,
      fun i i' x x' hii _ _ => ?_, ?_⟩, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨rest, h⟩ := hrel y hy; simp [KLt, h, List.cons_lt_cons_iff]
    · rcases List.mem_cons.mp hy with rfl | hy
      · simp [KLt, List.cons_lt_cons_iff]
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨rest, h⟩ := hrule y hy; simp [KLt, h, List.cons_lt_cons_iff]
      · obtain ⟨rest, h⟩ := hword y hy; simp [KLt, h, List.cons_lt_cons_iff]
  · obtain ⟨rest, h⟩ := key_relKT hy
    obtain ⟨rest', h'⟩ := key_relKT hy'
    simp [KLt, h, h', List.cons_lt_cons_iff, hmm]
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨rest, h⟩ := hrule y hy; simp [KLt, h, List.cons_lt_cons_iff]
    · obtain ⟨rest, h⟩ := hword y hy; simp [KLt, h, List.cons_lt_cons_iff]
  · obtain ⟨rest, h⟩ := key_ruleKT hy
    obtain ⟨rest', h'⟩ := key_ruleKT hy'
    simp [KLt, h, h', List.cons_lt_cons_iff, hrr]
  · simp [KLt, List.cons_lt_cons_iff, hii]
  · intro y hy y' hy'
    obtain ⟨rest, h⟩ := hrule y hy
    obtain ⟨rest', h'⟩ := hword y' hy'
    simp [KLt, h, h', List.cons_lt_cons_iff]
  · intro y hy y' hy'
    obtain ⟨rest, h⟩ := hrel y hy
    rcases List.mem_cons.mp hy' with rfl | hy'
    · simp [KLt, h, List.cons_lt_cons_iff]
    rcases List.mem_append.mp hy' with hy' | hy'
    · obtain ⟨rest', h'⟩ := hrule y' hy'; simp [KLt, h, h', List.cons_lt_cons_iff]
    · obtain ⟨rest', h'⟩ := hword y' hy'; simp [KLt, h, h', List.cons_lt_cons_iff]

end FCD
