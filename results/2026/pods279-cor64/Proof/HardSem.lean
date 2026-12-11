import Proof.Pat

/-!
# Hardness: the fixed query on the view of a graph
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PGQ.Hard

open Problem

variable {V : Type} (ν : V → ℕ) (E : V → V → Prop) (Sr Tg : V → Prop)

/-- The view of a graph: node identifiers `(νa, 0)`, edge identifiers `(νa, νb)`, label `0`
on sources and `1` on targets. -/
def gView : View where
  N := {l | ∃ a, l = [ν a, 0]}
  E := {l | ∃ a b, E a b ∧ l = [ν a, ν b]}
  src := {l | ∃ a b, E a b ∧ l = [ν a, ν b, ν a, 0]}
  tgt := {l | ∃ a b, E a b ∧ l = [ν a, ν b, ν b, 0]}
  lab := {l | (∃ a, Sr a ∧ l = [ν a, 0, 0]) ∨ (∃ a, Tg a ∧ l = [ν a, 0, 1])}
  prop := ∅

/-- The pattern `(x)⟨0(x)⟩ ->* (y)⟨1(y)⟩`. -/
def ψh : Pattern :=
  .concat (.filter (.node (some 0)) (.label 0 0))
    (.concat (.rep (.fwd none) 0 none) (.filter (.node (some 1)) (.label 1 1)))

variable {ν} (hν : Function.Injective ν) (hν0 : ∀ a, ν a ≠ 0)
include hν hν0

theorem gView_valid : (gView ν E Sr Tg).Valid 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro t ⟨a, rfl⟩; rfl
  · rintro t ⟨a, b, -, rfl⟩; rfl
  · rintro t ⟨a, b, -, rfl⟩; rfl
  · rintro t ⟨a, b, -, rfl⟩; rfl
  · rintro t (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) <;> rfl
  · intro t h; exact h.elim
  · refine Set.disjoint_left.mpr ?_
    rintro t ⟨a, rfl⟩ ⟨b, c, -, h⟩
    simp only [List.cons.injEq, and_true] at h
    exact hν0 c h.2.symm
  · rintro t ⟨a, b, he, rfl⟩
    exact ⟨[ν a, ν b], ⟨a, b, he, rfl⟩, [ν a, 0], ⟨a, rfl⟩, rfl⟩
  · rintro x ⟨a, b, he, rfl⟩
    refine ⟨[ν a, 0], ⟨⟨a, rfl⟩, a, b, he, rfl⟩, ?_⟩
    rintro y ⟨⟨c, rfl⟩, a', b', -, h⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
    show [ν c, 0] = [ν a, 0]
    rw [h.2.2, ← h.1]
  · rintro t ⟨a, b, he, rfl⟩
    exact ⟨[ν a, ν b], ⟨a, b, he, rfl⟩, [ν b, 0], ⟨b, rfl⟩, rfl⟩
  · rintro x ⟨a, b, he, rfl⟩
    refine ⟨[ν b, 0], ⟨⟨b, rfl⟩, a, b, he, rfl⟩, ?_⟩
    rintro y ⟨⟨c, rfl⟩, a', b', -, h⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
    show [ν c, 0] = [ν b, 0]
    rw [h.2.2, ← h.2.1]
  · rintro t (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩)
    · exact ⟨[ν a, 0], Or.inl ⟨a, rfl⟩, 0, rfl⟩
    · exact ⟨[ν a, 0], Or.inl ⟨a, rfl⟩, 1, rfl⟩
  · intro t h; exact h.elim
  · intro x c v v' h; exact h.elim

theorem lab0_iff (a : V) : [ν a, 0, 0] ∈ (gView ν E Sr Tg).lab ↔ Sr a := by
  simp only [gView, Set.mem_ofPred_eq, List.cons.injEq, and_true]
  constructor
  · rintro (⟨a', h, ha⟩ | ⟨a', -, -, -, h⟩)
    · rwa [hν ha]
    · exact absurd h (by norm_num)
  · intro h; exact Or.inl ⟨a, h, rfl⟩

theorem lab1_iff (a : V) : [ν a, 0, 1] ∈ (gView ν E Sr Tg).lab ↔ Tg a := by
  simp only [gView, Set.mem_ofPred_eq, List.cons.injEq, and_true]
  constructor
  · rintro (⟨a', -, -, -, h⟩ | ⟨a', h, ha⟩)
    · exact absurd h (by norm_num)
    · rwa [hν ha]
  · intro h; exact Or.inr ⟨a, h, rfl⟩

theorem sem_F (l y : ℕ) (P : V → Prop)
    (hlab : ∀ a, [ν a, 0, l] ∈ (gView ν E Sr Tg).lab ↔ P a) (s t : List ℕ) (μ : Assignment) :
    (s, t, μ) ∈ (Pattern.filter (.node (some y)) (.label l y)).sem (gView ν E Sr Tg) ↔
      ∃ a, P a ∧ s = [ν a, 0] ∧ t = [ν a, 0] ∧ μ = Assignment.bindOpt (some y) [ν a, 0] := by
  simp only [Pattern.sem, Set.mem_ofPred_eq, Prod.mk.injEq, Cond.Sat, View.Lab]
  constructor
  · rintro ⟨⟨n, ⟨a, rfl⟩, rfl, rfl, rfl⟩, b, hb, hl⟩
    simp only [Assignment.bindOpt, ite_true, Option.some.injEq] at hb
    subst hb
    exact ⟨a, (hlab a).mp hl, rfl, rfl, rfl⟩
  · rintro ⟨a, hP, rfl, rfl, rfl⟩
    exact ⟨⟨[ν a, 0], ⟨a, rfl⟩, rfl, rfl, rfl⟩, [ν a, 0], by simp [Assignment.bindOpt],
      (hlab a).mpr hP⟩

theorem sem_fwd (s t : List ℕ) (μ : Assignment) :
    (s, t, μ) ∈ (Pattern.fwd none).sem (gView ν E Sr Tg) ↔
      μ = Assignment.empty ∧ ∃ a b, E a b ∧ s = [ν a, 0] ∧ t = [ν b, 0] := by
  simp only [Pattern.sem, Set.mem_ofPred_eq, Prod.mk.injEq, View.Src, View.Tgt, Assignment.bindOpt]
  constructor
  · rintro ⟨e, n₁, n₂, ⟨a, b, he, rfl⟩, ⟨-, ⟨c, rfl⟩, ⟨a', b', -, h1⟩⟩, ⟨-, ⟨d, rfl⟩, ⟨a'', b'', -, h2⟩⟩,
      rfl, rfl, rfl⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h1 h2
    refine ⟨rfl, a, b, he, ?_, ?_⟩
    · rw [h1.2.2, ← h1.1]
    · rw [h2.2.2, ← h2.2.1]
  · rintro ⟨rfl, a, b, he, rfl, rfl⟩
    exact ⟨[ν a, ν b], _, _, ⟨a, b, he, rfl⟩, ⟨⟨a, b, he, rfl⟩, ⟨a, rfl⟩, a, b, he, rfl⟩,
      ⟨⟨a, b, he, rfl⟩, ⟨b, rfl⟩, a, b, he, rfl⟩, rfl, rfl, rfl⟩

omit hν0 in
theorem rtg_lift {x : V} {t : List ℕ}
    (h : Relation.ReflTransGen (fun s t => ∃ a b, E a b ∧ s = [ν a, 0] ∧ t = [ν b, 0])
      [ν x, 0] t) : ∃ b, t = [ν b, 0] ∧ Relation.ReflTransGen E x b := by
  induction h with
  | refl => exact ⟨x, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hst ih =>
    obtain ⟨d, rfl, hd⟩ := ih
    obtain ⟨d', b, he, h1, rfl⟩ := hst
    simp only [List.cons.injEq, and_true] at h1
    rw [hν h1] at hd
    exact ⟨b, rfl, hd.tail he⟩

theorem sem_rep (s t : List ℕ) (μ : Assignment) :
    (s, t, μ) ∈ (Pattern.rep (.fwd none) 0 none).sem (gView ν E Sr Tg) ↔
      μ = Assignment.empty ∧ ∃ a b, s = [ν a, 0] ∧ t = [ν b, 0] ∧ Relation.ReflTransGen E a b := by
  let St : List ℕ → List ℕ → Prop := fun s t => ∃ a b, E a b ∧ s = [ν a, 0] ∧ t = [ν b, 0]
  have hSt : ∀ s t, (∃ μ, (s, t, μ) ∈ (Pattern.fwd none).sem (gView ν E Sr Tg)) ↔ St s t :=
    fun s t => ⟨fun ⟨μ, h⟩ => ((sem_fwd E Sr Tg hν hν0 s t μ).mp h).2,
      fun h => ⟨_, (sem_fwd E Sr Tg hν hν0 s t _).mpr ⟨rfl, h⟩⟩⟩
  have hfun : (fun s t => ∃ μ, (s, t, μ) ∈ (Pattern.fwd none).sem (gView ν E Sr Tg)) = St :=
    funext fun s => funext fun t => propext (hSt s t)
  rw [show (Pattern.rep (.fwd none) 0 none).sem (gView ν E Sr Tg) = {r | ∃ i, 0 ≤ i ∧
    (∀ m', (none : Option ℕ) = some m' → i ≤ m') ∧
      r ∈ power (gView ν E Sr Tg).N ((Pattern.fwd none).sem (gView ν E Sr Tg)) i} from rfl]
  simp only [Set.mem_ofPred_eq, zero_le, true_and, reduceCtorEq, false_implies,
    implies_true]
  constructor
  · rintro ⟨i, h⟩
    cases i with
    | zero =>
      simp only [power, Set.mem_ofPred_eq] at h
      obtain ⟨n, ⟨a, rfl⟩, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, a, a, rfl, rfl, Relation.ReflTransGen.refl⟩
    | succ i =>
      simp only [power, Set.mem_ofPred_eq] at h
      obtain ⟨s', t', hc, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [chain_iff, hfun] at hc
      obtain ⟨u, h1, h2⟩ := (chainR_ge_iff St 0 _ _).mp ⟨i, Nat.zero_le _, hc⟩
      obtain ⟨a, c, he, rfl, rfl⟩ := h1
      obtain ⟨b, rfl, hb⟩ := rtg_lift E hν h2
      exact ⟨rfl, a, b, rfl, rfl, Relation.ReflTransGen.head he hb⟩
  · rintro ⟨rfl, a, b, rfl, rfl, h⟩
    have hl : Relation.ReflTransGen St [ν a, 0] [ν b, 0] :=
      Relation.ReflTransGen.lift (fun x => [ν x, 0]) (fun x y hxy => ⟨x, y, hxy, rfl, rfl⟩) _ _ h
    rcases Relation.ReflTransGen.cases_head hl with he | ⟨u, h1, h2⟩
    · refine ⟨0, ?_⟩
      simp only [power, Set.mem_ofPred_eq]
      exact ⟨_, ⟨a, rfl⟩, by rw [← he]⟩
    · obtain ⟨i, -, hc⟩ := (chainR_ge_iff St 0 _ _).mpr ⟨u, h1, h2⟩
      refine ⟨i + 1, ?_⟩
      simp only [power, Set.mem_ofPred_eq]
      refine ⟨_, _, ?_, rfl⟩
      rw [chain_iff, hfun]
      exact hc

/-- The fixed pattern matches exactly when a target is reachable from a source. -/
theorem match_iff : (∃ s t μ, (s, t, μ) ∈ ψh.sem (gView ν E Sr Tg)) ↔
    ∃ a b, Sr a ∧ Tg b ∧ Relation.ReflTransGen E a b := by
  have F0 := sem_F E Sr Tg hν hν0 0 0 Sr (lab0_iff E Sr Tg hν hν0)
  have F1 := sem_F E Sr Tg hν hν0 1 1 Tg (lab1_iff E Sr Tg hν hν0)
  have R := sem_rep E Sr Tg hν hν0
  constructor
  · rintro ⟨s, t, μ, s₁, n, t₂, μ₁, μ₂, h1, h2, -, -⟩
    obtain ⟨n', n'', t₃, μ₃, μ₄, h3, h4, -, h5⟩ := h2
    simp only [Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl, -⟩ := h5
    obtain ⟨a, ha, -, rfl, -⟩ := (F0 _ _ _).mp h1
    obtain ⟨-, a', b', ha', rfl, hab⟩ := (R _ _ _).mp h3
    obtain ⟨b, hb, hbb, -, -⟩ := (F1 _ _ _).mp h4
    simp only [List.cons.injEq, and_true] at ha' hbb
    rw [← hν ha', hν hbb] at hab
    exact ⟨a, b, ha, hb, hab⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨[ν a, 0], [ν b, 0], _, [ν a, 0], [ν a, 0], [ν b, 0], _,
      Assignment.join Assignment.empty (Assignment.bindOpt (some 1) [ν b, 0]),
      (F0 _ _ _).mpr ⟨a, ha, rfl, rfl, rfl⟩, ⟨[ν a, 0], [ν b, 0], [ν b, 0], _, _,
        (R _ _ _).mpr ⟨rfl, a, b, rfl, rfl, hab⟩, (F1 _ _ _).mpr ⟨b, hb, rfl, rfl, rfl⟩,
        fun x l l' h _ => by simp [Assignment.empty] at h, rfl⟩, ?_, rfl⟩
    intro x l l' h h'
    simp only [Assignment.bindOpt] at h
    split_ifs at h with hx
    subst hx
    simp [Assignment.join, Assignment.empty, Assignment.bindOpt] at h'

end PGQ.Hard
