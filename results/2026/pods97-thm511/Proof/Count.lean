import Proof.Algo

/-!
# The program of the reduction and its number of adornments

For a graph given by a list `V` of its vertices and a list `E` of its edges, the program
has, with a single variable `t`:
* for each vertex `a`: `s_a(t) ← x_a(t)` and `s_a(t) ← z(t)`;
* for each edge `(a, b)`: `p_ab(t) ← x_a(t)` and `p_ab(t) ← x_b(t)`;
* `q(t) ← z(t), s_a(t) (a ∈ V), p_ab(t) ((a, b) ∈ E)`.

Each adornment of `q` is `q(t) ← z(t), x_a(t) (a ∈ U)` for a vertex cover `U`.
-/

namespace Problem

open Finset

/-- The predicate names used by the program. -/
structure Names (A : Type) where
  Q : ℕ
  Z : ℕ
  x : A → ℕ
  s : A → ℕ
  p : A → A → ℕ

variable {A : Type}

/-- The names are pairwise distinct. -/
structure Names.Good (N : Names A) : Prop where
  x_inj : Function.Injective N.x
  s_inj : Function.Injective N.s
  p_inj : ∀ a b c d, N.p a b = N.p c d → a = c ∧ b = d
  QZ : N.Q ≠ N.Z
  Qx : ∀ a, N.Q ≠ N.x a
  Qs : ∀ a, N.Q ≠ N.s a
  Qp : ∀ a b, N.Q ≠ N.p a b
  Zx : ∀ a, N.Z ≠ N.x a
  Zs : ∀ a, N.Z ≠ N.s a
  Zp : ∀ a b, N.Z ≠ N.p a b
  xs : ∀ a b, N.x a ≠ N.s b
  xp : ∀ a b c, N.x a ≠ N.p b c
  sp : ∀ a b c, N.s a ≠ N.p b c

/-- The rules of a vertex. -/
def vRules (N : Names A) (a : A) : List Rule :=
  [⟨at0 (N.s a), [at0 (N.x a)]⟩, ⟨at0 (N.s a), [at0 N.Z]⟩]

/-- The rules of an edge. -/
def eRules (N : Names A) (e : A × A) : List Rule :=
  [⟨at0 (N.p e.1 e.2), [at0 (N.x e.1)]⟩, ⟨at0 (N.p e.1 e.2), [at0 (N.x e.2)]⟩]

/-- The IDB atoms of the body of the rule of `q`. -/
def qBody (N : Names A) (V : List A) (E : List (A × A)) : List Atom :=
  V.map (fun a => at0 (N.s a)) ++ E.map (fun e => at0 (N.p e.1 e.2))

/-- The rule of `q`. -/
def qRule (N : Names A) (V : List A) (E : List (A × A)) : Rule :=
  ⟨at0 N.Q, at0 N.Z :: qBody N V E⟩

/-- The program. -/
def prog (N : Names A) (V : List A) (E : List (A × A)) : Program :=
  V.flatMap (vRules N) ++ E.flatMap (eRules N) ++ [qRule N V E]

section Count

variable (N : Names A) (V : List A) (E : List (A × A))

theorem mem_prog (R : Rule) : R ∈ prog N V E ↔
    (∃ a ∈ V, R = ⟨at0 (N.s a), [at0 (N.x a)]⟩ ∨ R = ⟨at0 (N.s a), [at0 N.Z]⟩) ∨
    (∃ e ∈ E, R = ⟨at0 (N.p e.1 e.2), [at0 (N.x e.1)]⟩ ∨
      R = ⟨at0 (N.p e.1 e.2), [at0 (N.x e.2)]⟩) ∨
    R = qRule N V E := by
  simp only [prog, vRules, eRules, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc]

theorem isIDB_prog (n : ℕ) : isIDB (prog N V E) n = true ↔
    (∃ a ∈ V, n = N.s a) ∨ (∃ e ∈ E, n = N.p e.1 e.2) ∨ n = N.Q := by
  simp only [isIDB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, mem_prog]
  constructor
  · rintro ⟨R, (⟨a, ha, rfl | rfl⟩ | ⟨e, he, rfl | rfl⟩ | rfl), h1, -⟩
    · exact Or.inl ⟨a, ha, h1.symm⟩
    · exact Or.inl ⟨a, ha, h1.symm⟩
    · exact Or.inr (Or.inl ⟨e, he, h1.symm⟩)
    · exact Or.inr (Or.inl ⟨e, he, h1.symm⟩)
    · exact Or.inr (Or.inr h1.symm)
  · rintro (⟨a, ha, rfl⟩ | ⟨e, he, rfl⟩ | rfl)
    · exact ⟨_, Or.inl ⟨a, ha, Or.inl rfl⟩, rfl, by simp⟩
    · exact ⟨_, Or.inr (Or.inl ⟨e, he, Or.inl rfl⟩), rfl, by simp⟩
    · exact ⟨_, Or.inr (Or.inr rfl), rfl, by simp [qRule]⟩

variable {N}

theorem isIDB_x (hN : N.Good) (a : A) : isIDB (prog N V E) (N.x a) = false := by
  rw [Bool.eq_false_iff, ne_eq, isIDB_prog]
  rintro (⟨b, -, h⟩ | ⟨e, -, h⟩ | h)
  · exact hN.xs a b h
  · exact hN.xp a _ _ h
  · exact hN.Qx a h.symm

theorem isIDB_Z (hN : N.Good) : isIDB (prog N V E) N.Z = false := by
  rw [Bool.eq_false_iff, ne_eq, isIDB_prog]
  rintro (⟨b, -, h⟩ | ⟨e, -, h⟩ | h)
  · exact hN.Zs b h
  · exact hN.Zp _ _ h
  · exact hN.QZ h.symm

/-- The adornments of the `s` and `p` predicates. -/
def S1 (N : Names A) (V : List A) (E : List (A × A)) : Finset Adornment :=
  (V.flatMap (fun a => [baseAd (N.s a) (N.x a), baseAd (N.s a) N.Z]) ++
    E.flatMap (fun e => [baseAd (N.p e.1 e.2) (N.x e.1), baseAd (N.p e.1 e.2) (N.x e.2)])).toFinset

theorem mem_S1 (ρ : Adornment) : ρ ∈ S1 N V E ↔
    (∃ a ∈ V, ρ = baseAd (N.s a) (N.x a) ∨ ρ = baseAd (N.s a) N.Z) ∨
    (∃ e ∈ E, ρ = baseAd (N.p e.1 e.2) (N.x e.1) ∨ ρ = baseAd (N.p e.1 e.2) (N.x e.2)) := by
  simp [S1]

/-- The vertex covers. -/
def Covers (E : List (A × A)) (U : Finset A) : Prop := ∀ e ∈ E, e.1 ∈ U ∨ e.2 ∈ U

/-- The adornment of `q` of a vertex cover. -/
def qAd (N : Names A) (U : Finset A) : Adornment :=
  ⟨N.Q, [.var 0], insert (N.Z, [some 0]) (U.image (fun a => (N.x a, [some 0])))⟩

theorem unary_baseAd (p e : ℕ) : Unary (baseAd p e) := by
  refine ⟨rfl, ?_⟩
  intro b hb
  simp [baseAd] at hb
  rw [hb]

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ x ∈ l₁, ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, h⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ y ∈ l₂, ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨x, hx, h⟩ := ih y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem qBody_idb (a : Atom) (ha : a ∈ qBody N V E) :
    isIDB (prog N V E) a.pred = true ∧ a.args = [.var 0] := by
  simp only [qBody, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩ | ⟨e, he, rfl⟩
  · exact ⟨(isIDB_prog N V E _).mpr (Or.inl ⟨b, hb, rfl⟩), rfl⟩
  · exact ⟨(isIDB_prog N V E _).mpr (Or.inr (Or.inl ⟨e, he, rfl⟩)), rfl⟩

theorem filter_qRule (hN : N.Good) :
    (at0 N.Z :: qBody N V E).filter (fun a => isIDB (prog N V E) a.pred) = qBody N V E := by
  rw [List.filter_cons, List.filter_eq_self.mpr (fun a ha => (qBody_idb V E a ha).1)]
  simp [at0, isIDB_Z V E hN]

theorem mem_round_prog (hN : N.Good) (S : Finset Adornment) (ρ : Adornment) :
    ρ ∈ round (prog N V E) S ↔ ρ ∈ S ∨ ρ ∈ S1 N V E ∨ ∃ ρs,
      List.Forall₂ (fun ρ a => ρ ∈ S ∧ ρ.pred = a.pred) ρs (qBody N V E) ∧
        propagate (prog N V E) (qRule N V E) ρs = some ρ := by
  rw [mem_round]
  refine or_congr Iff.rfl ?_
  have hb : ∀ h e, isIDB (prog N V E) e = false → ∀ ρ, (∃ ρs, List.Forall₂
      (fun ρ a => ρ ∈ S ∧ ρ.pred = a.pred) ρs ([at0 e].filter (fun a => isIDB (prog N V E) a.pred))
      ∧ propagate (prog N V E) ⟨at0 h, [at0 e]⟩ ρs = some ρ) ↔ ρ = baseAd h e := by
    intro h e he ρ
    have : [at0 e].filter (fun a => isIDB (prog N V E) a.pred) = [] := by simp [at0, he]
    simp only [this, List.forall₂_nil_right_iff, exists_eq_left, propagate_base _ _ _ he,
      Option.some.injEq]
    exact eq_comm
  simp only [mem_prog, mem_S1]
  constructor
  · rintro ⟨R, (⟨a, ha, rfl | rfl⟩ | ⟨e, he, rfl | rfl⟩ | rfl), h⟩
    · exact Or.inl (Or.inl ⟨a, ha, Or.inl ((hb _ _ (isIDB_x V E hN a) ρ).mp h)⟩)
    · exact Or.inl (Or.inl ⟨a, ha, Or.inr ((hb _ _ (isIDB_Z V E hN) ρ).mp h)⟩)
    · exact Or.inl (Or.inr ⟨e, he, Or.inl ((hb _ _ (isIDB_x V E hN _) ρ).mp h)⟩)
    · exact Or.inl (Or.inr ⟨e, he, Or.inr ((hb _ _ (isIDB_x V E hN _) ρ).mp h)⟩)
    · rw [qRule, filter_qRule V E hN] at h
      exact Or.inr h
  · rintro ((⟨a, ha, rfl | rfl⟩ | ⟨e, he, rfl | rfl⟩) | h)
    · exact ⟨_, Or.inl ⟨a, ha, Or.inl rfl⟩, (hb _ _ (isIDB_x V E hN a) _).mpr rfl⟩
    · exact ⟨_, Or.inl ⟨a, ha, Or.inr rfl⟩, (hb _ _ (isIDB_Z V E hN) _).mpr rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨e, he, Or.inl rfl⟩), (hb _ _ (isIDB_x V E hN _) _).mpr rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨e, he, Or.inr rfl⟩), (hb _ _ (isIDB_x V E hN _) _).mpr rfl⟩
    · refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
      rw [qRule, filter_qRule V E hN]
      exact h

theorem pred_baseAd (p e : ℕ) : (baseAd p e).pred = p := rfl

/-- The adornments of the rule of `q` from a set of adornments that contains those of the
`s` and `p` predicates, and otherwise only adornments of `q`. -/
theorem qContrib [Fintype A] [DecidableEq A] (hN : N.Good) (hV : ∀ a, a ∈ V)
    (S : Finset Adornment) (hS1 : S1 N V E ⊆ S) (hS : ∀ ρ ∈ S, ρ ∈ S1 N V E ∨ ρ.pred = N.Q)
    (ρ : Adornment) :
    (∃ ρs, List.Forall₂ (fun ρ a => ρ ∈ S ∧ ρ.pred = a.pred) ρs (qBody N V E) ∧
        propagate (prog N V E) (qRule N V E) ρs = some ρ) ↔
      ∃ U, Covers E U ∧ ρ = qAd N U := by
  have hpq : ∀ a ∈ qBody N V E, a.pred ≠ N.Q := by
    intro a ha
    simp only [qBody, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨b, -, rfl⟩ | ⟨e, -, rfl⟩
    · exact (hN.Qs b).symm
    · exact (hN.Qp _ _).symm
  have hzx : ∀ a, (N.Z, [some 0]) ≠ ((N.x a, [some 0]) : AdAtom) := by
    intro a h
    exact hN.Zx a (Prod.ext_iff.mp h).1
  constructor
  · rintro ⟨ρs, hF, hp⟩
    have hin : ∀ ρ ∈ ρs, ρ ∈ S1 N V E := by
      intro ρ hρ
      obtain ⟨a, ha, h1, h2⟩ := forall₂_left hF ρ hρ
      rcases hS ρ h1 with h | h
      · exact h
      · exact absurd (h2.symm.trans h) (hpq a ha)
    have hun : ∀ ρ ∈ ρs, Unary ρ := by
      intro ρ hρ
      rcases (mem_S1 V E ρ).mp (hin ρ hρ) with ⟨a, -, rfl | rfl⟩ | ⟨e, -, rfl | rfl⟩ <;>
        exact unary_baseAd _ _
    rw [qRule, propagate_q _ _ _ _ (fun a ha => qBody_idb V E a ha) (isIDB_Z V E hN) ρs
      (hF.imp fun _ _ h => h.2) hun, Option.some.injEq] at hp
    subst hp
    set B := List.foldr (fun x1 x2 => x1 ∪ x2) ∅ (List.map Adornment.body ρs) with hB
    have hmemB : ∀ y, y ∈ B ↔ ∃ ρ ∈ ρs, y ∈ ρ.body := by
      intro y
      rw [hB, mem_foldr_union]
      simp
    refine ⟨Finset.univ.filter (fun a => (N.x a, [some 0]) ∈ B), ?_, ?_⟩
    · intro e he
      have hpe : at0 (N.p e.1 e.2) ∈ qBody N V E := by
        simp only [qBody, List.mem_append, List.mem_map]
        exact Or.inr ⟨e, he, rfl⟩
      obtain ⟨ρ, hρ, -, h2⟩ := forall₂_right hF _ hpe
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmemB]
      rcases (mem_S1 V E ρ).mp (hin ρ hρ) with ⟨a, -, rfl | rfl⟩ | ⟨e', -, rfl | rfl⟩
      · exact absurd h2 (hN.sp _ _ _)
      · exact absurd h2 (hN.sp _ _ _)
      · obtain ⟨h3, h4⟩ := hN.p_inj _ _ _ _ h2
        left
        exact ⟨_, hρ, by simp [baseAd, h3]⟩
      · obtain ⟨h3, h4⟩ := hN.p_inj _ _ _ _ h2
        right
        exact ⟨_, hρ, by simp [baseAd, h4]⟩
    · simp only [qAd, Adornment.mk.injEq, true_and]
      ext y
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | hy)
        · exact Or.inl rfl
        · obtain ⟨ρ, hρ, hy'⟩ := (hmemB y).mp hy
          rcases (mem_S1 V E ρ).mp (hin ρ hρ) with ⟨a, -, rfl | rfl⟩ | ⟨e', -, rfl | rfl⟩ <;>
            simp only [baseAd, Finset.mem_singleton] at hy' <;> subst hy'
          · exact Or.inr ⟨a, hy, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨_, hy, rfl⟩
          · exact Or.inr ⟨_, hy, rfl⟩
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ha
  · rintro ⟨U, hU, rfl⟩
    let ρs := V.map (fun a => if a ∈ U then baseAd (N.s a) (N.x a) else baseAd (N.s a) N.Z) ++
      E.map (fun e => if e.1 ∈ U then baseAd (N.p e.1 e.2) (N.x e.1)
        else baseAd (N.p e.1 e.2) (N.x e.2))
    have hρsS1 : ∀ ρ ∈ ρs, ρ ∈ S1 N V E := by
      intro ρ hρ
      rw [mem_S1]
      simp only [ρs, List.mem_append, List.mem_map] at hρ
      rcases hρ with ⟨a, ha, rfl⟩ | ⟨e, he, rfl⟩
      · exact Or.inl ⟨a, ha, by split_ifs <;> simp⟩
      · exact Or.inr ⟨e, he, by split_ifs <;> simp⟩
    have hF : List.Forall₂ (fun ρ a => ρ ∈ S ∧ ρ.pred = a.pred) ρs (qBody N V E) := by
      apply List.rel_append
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro a ha
        refine ⟨hS1 (hρsS1 _ (List.mem_append_left _ (List.mem_map_of_mem ha))), ?_⟩
        split_ifs <;> rfl
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro e he
        refine ⟨hS1 (hρsS1 _ (List.mem_append_right _ (List.mem_map_of_mem he))), ?_⟩
        split_ifs <;> rfl
    refine ⟨ρs, hF, ?_⟩
    have hun : ∀ ρ ∈ ρs, Unary ρ := by
      intro ρ hρ
      rcases (mem_S1 V E ρ).mp (hρsS1 ρ hρ) with ⟨a, -, rfl | rfl⟩ | ⟨e, -, rfl | rfl⟩ <;>
        exact unary_baseAd _ _
    rw [qRule, propagate_q _ _ _ _ (fun a ha => qBody_idb V E a ha) (isIDB_Z V E hN) ρs
      (hF.imp fun _ _ h => h.2) hun]
    simp only [qAd, Option.some.injEq, Adornment.mk.injEq, true_and]
    ext y
    rw [Finset.mem_insert, Finset.mem_insert, mem_foldr_union]
    simp only [Finset.notMem_empty, false_or, List.mem_map, exists_exists_and_eq_and,
      Finset.mem_image, ρs, List.mem_append]
    constructor
    · rintro (rfl | ⟨ρ, ⟨a, ha, rfl⟩ | ⟨e, he, rfl⟩, hy⟩)
      · exact Or.inl rfl
      · split_ifs at hy with h <;> simp only [baseAd, Finset.mem_singleton] at hy <;> subst hy
        · exact Or.inr ⟨a, h, rfl⟩
        · exact Or.inl rfl
      · split_ifs at hy with h <;> simp only [baseAd, Finset.mem_singleton] at hy <;> subst hy
        · exact Or.inr ⟨_, h, rfl⟩
        · exact Or.inr ⟨_, (hU e he).resolve_left h, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨_, Or.inl ⟨a, hV a, rfl⟩, ?_⟩
        simp [ha, baseAd]

open Classical in
/-- The adornments of `q`. -/
noncomputable def Qset [Fintype A] (N : Names A) (E : List (A × A)) : Finset Adornment :=
  (Finset.univ.filter (Covers E)).image (qAd N)

theorem mem_Qset [Fintype A] (ρ : Adornment) : ρ ∈ Qset N E ↔ ∃ U, Covers E U ∧ ρ = qAd N U := by
  classical
  simp [Qset, eq_comm]

theorem pred_S1 (hN : N.Good) (ρ : Adornment) (h : ρ ∈ S1 N V E) : ρ.pred ≠ N.Q := by
  rcases (mem_S1 V E ρ).mp h with ⟨a, -, rfl | rfl⟩ | ⟨e, -, rfl | rfl⟩
  · exact (hN.Qs a).symm
  · exact (hN.Qs a).symm
  · exact (hN.Qp _ _).symm
  · exact (hN.Qp _ _).symm

theorem round0 (hN : N.Good) (hV0 : V ≠ []) : round (prog N V E) ∅ = S1 N V E := by
  ext ρ
  rw [mem_round_prog V E hN]
  simp only [Finset.notMem_empty, false_and, false_or, or_iff_left_iff_imp]
  rintro ⟨ρs, hF, -⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil V hV0
  have : at0 (N.s a) ∈ qBody N V E := by
    simp only [qBody, List.mem_append, List.mem_map]
    exact Or.inl ⟨a, ha, rfl⟩
  obtain ⟨ρ, -, h, -⟩ := forall₂_right hF _ this

theorem round1 [Fintype A] [DecidableEq A] (hN : N.Good) (hV : ∀ a, a ∈ V) :
    round (prog N V E) (S1 N V E) = S1 N V E ∪ Qset N E := by
  ext ρ
  rw [mem_round_prog V E hN, qContrib V E hN hV _ (subset_refl _) (fun ρ h => Or.inl h),
    Finset.mem_union, mem_Qset]
  tauto

theorem round2 [Fintype A] [DecidableEq A] (hN : N.Good) (hV : ∀ a, a ∈ V) :
    round (prog N V E) (S1 N V E ∪ Qset N E) = S1 N V E ∪ Qset N E := by
  ext ρ
  rw [mem_round_prog V E hN, qContrib V E hN hV _ Finset.subset_union_left, Finset.mem_union,
    mem_Qset]
  · tauto
  · intro ρ h
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inl h
    · obtain ⟨U, -, rfl⟩ := (mem_Qset E ρ).mp h
      exact Or.inr rfl

theorem valid_prog : (Instance.valid ⟨prog N V E, N.Q⟩) = true := by
  have hargs : ∀ a ∈ allAtoms (prog N V E), a.args = [.var 0] := by
    intro a ha
    simp only [allAtoms, List.mem_flatMap, List.mem_cons] at ha
    obtain ⟨R, hR, ha⟩ := ha
    rcases (mem_prog N V E R).mp hR with ⟨b, -, rfl | rfl⟩ | ⟨e, -, rfl | rfl⟩ | rfl <;>
      simp only [qRule, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      first
      | (rcases ha with rfl | rfl <;> rfl)
      | (rcases ha with rfl | rfl | ha
         · rfl
         · rfl
         · exact (qBody_idb V E a ha).2)
  simp only [Instance.valid, Bool.and_eq_true]
  refine ⟨⟨(isIDB_prog N V E _).mpr (Or.inr (Or.inr rfl)), ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro R hR
    rcases (mem_prog N V E R).mp hR with ⟨b, -, rfl | rfl⟩ | ⟨e, -, rfl | rfl⟩ | rfl <;>
      simp [Rule.safe, at0, termVars, qRule]
  · simp only [arityConsistent, List.all_eq_true]
    intro a ha b hb
    simp [hargs a ha, hargs b hb]

theorem qAd_inj (hN : N.Good) [DecidableEq A] : Function.Injective (qAd N) := by
  intro U U' h
  simp only [qAd, Adornment.mk.injEq, true_and] at h
  ext a
  have key : ∀ U : Finset A, a ∈ U ↔
      (N.x a, [some 0]) ∈ insert (N.Z, [some (0 : ℕ)]) (U.image (fun a => (N.x a, [some 0]))) := by
    intro U
    simp only [Finset.mem_insert, Finset.mem_image, Prod.mk.injEq, and_true]
    constructor
    · intro ha; exact Or.inr ⟨a, ha, rfl⟩
    · rintro (h | ⟨b, hb, h⟩)
      · exact absurd h.symm (hN.Zx a)
      · rwa [← hN.x_inj h]
  rw [key U, key U', h]

open Classical in
/-- **The number of adornments of `q` is the number of vertex covers.** -/
theorem count_prog [Fintype A] (hN : N.Good) (hV : ∀ a, a ∈ V) (hV0 : V ≠ []) :
    count ⟨prog N V E, N.Q⟩ = (Finset.univ.filter (Covers E)).card := by
  have hP : prog N V E ≠ [] := by simp [prog]
  have hfix : round (prog N V E) (round (prog N V E) (round (prog N V E) ∅)) =
      round (prog N V E) (round (prog N V E) ∅) := by
    rw [round0 V E hN hV0, round1 V E hN hV, round2 V E hN hV]
  rw [count, if_pos (valid_prog V E), adornments_eq _ hP hfix, round0 V E hN hV0,
    round1 V E hN hV]
  have : (S1 N V E ∪ Qset N E).filter (fun ρ => ρ.pred = N.Q) = Qset N E := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hq⟩
      · exact absurd hq (pred_S1 V E hN ρ h)
      · exact h
    · intro h
      refine ⟨Or.inr h, ?_⟩
      obtain ⟨U, -, rfl⟩ := (mem_Qset E ρ).mp h
      rfl
  simp only at this ⊢
  rw [this, Qset, Finset.card_image_of_injective _ (qAd_inj hN)]

end Count

end Problem
