import DescriptiveComplexity.Problems.SuccinctReach

/-!
# SUCCINCT-REACH as the existence of a good sequence of blocks

A *block* is a kind (`0`: source, `1`: transition, `2`: target) together with a Boolean
valuation of the universe. A sequence of blocks is *good* when its kinds read `0 1* 2`,
every block satisfies the clauses of its group, and consecutive blocks are linked: the
state read by a block is the one written by the previous one. Good sequences are exactly
the witnesses of reachability.
-/

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.transSys.Structure A]

/-- The clause group of a block kind. -/
def grp : Fin 3 → Language.transSys.Relations 1
  | 0 => tsSrcCl
  | 1 => tsStepCl
  | 2 => tsTgtCl

/-- A block. -/
abbrev Blk (A : Type) := Fin 3 × (A → Bool)

/-- The Boolean valuation read as a predicate. -/
def toPred (ν : A → Bool) : A → Prop := fun x => ν x = true

/-- The valuation satisfies the clauses of the group of kind `g`. -/
def Sat (g : Fin 3) (ν : A → Bool) : Prop := ClausesHold A (toPred ν) (grp g)

/-- `Link g z x`: in a block of kind `g` followed by another block, the value of `z` must be
the value of `x` in the next block. -/
def Link (g : Fin 3) (z x : A) : Prop :=
  (g = 0 ∧ x = z ∧ RelMap tsStateVar ![x]) ∨
    (g = 1 ∧ RelMap tsStateVar ![x] ∧ RelMap tsNext ![x, z])

/-- Two consecutive blocks are linked. -/
def LinkOK (p p' : Blk A) : Prop := ∀ z x, Link p.1 z x → p.2 z = p'.2 x

/-- The kinds of a sequence of blocks read `0 1* 2`. -/
def KindsOK (κ : List (Fin 3)) : Prop := ∃ m, κ = 0 :: (List.replicate m 1 ++ [2])

/-- A good sequence of blocks. -/
def Good (bl : List (Blk A)) : Prop :=
  KindsOK (bl.map Prod.fst) ∧ (∀ p ∈ bl, Sat p.1 p.2) ∧ bl.IsChain LinkOK

theorem readsCur_iff {ν : A → Prop} {S : A → Prop} :
    ReadsCur A ν S ↔ ∀ x, RelMap tsStateVar ![x] → (ν x ↔ S x) := Iff.rfl

/-- The forward direction, on the transition part. -/
theorem tail_fwd {S S' : A → Prop} (h : Relation.ReflTransGen (StepRel A) S S')
    (hg : IsGoal A S') :
    ∃ rest : List (Blk A), (∃ m, rest.map Prod.fst = List.replicate m 1 ++ [2]) ∧
      (∀ p ∈ rest, Sat p.1 p.2) ∧ rest.IsChain LinkOK ∧
      ∃ p ∈ rest.head?, ∀ x, RelMap tsStateVar ![x] → (p.2 x = true ↔ S x) := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      obtain ⟨μ, hcl, hr⟩ := hg
      refine ⟨[(2, fun x => decide (μ x))], ⟨0, rfl⟩, ?_, List.isChain_singleton _, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        intro c hc
        obtain ⟨x, hx⟩ := hcl c hc
        exact ⟨x, by simpa [toPred] using hx⟩
      · refine ⟨_, rfl, fun x hx => ?_⟩
        simpa using hr x hx
  | head hst _ ih =>
      obtain ⟨rest, ⟨m, hm⟩, hsat, hch, p, hp, hrd⟩ := ih
      obtain ⟨μ, hcl, hr, hwr⟩ := hst
      have hrest : rest = p :: rest.tail := by
        cases rest with
        | nil => simp at hp
        | cons a t => simp at hp; simp [hp]
      refine ⟨(1, fun x => decide (μ x)) :: rest, ⟨m + 1, by simp [hm, List.replicate_succ]⟩, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · intro c hc
          obtain ⟨x, hx⟩ := hcl c hc
          exact ⟨x, by simpa [toPred] using hx⟩
        · exact hsat q hq
      · rw [hrest]
        refine List.IsChain.cons_cons ?_ (hrest ▸ hch)
        intro z x hl
        rcases hl with ⟨h0, -⟩ | ⟨-, hsv, hnx⟩
        · exact absurd h0 (by simp)
        · have h1 := hwr x z hsv hnx
          have h2 := hrd x hsv
          simp only
          rw [Bool.eq_iff_iff, decide_eq_true_iff, h2]
          exact h1
      · refine ⟨_, rfl, fun x hx => ?_⟩
        simpa using hr x hx

/-- The backward direction, on the transition part. -/
theorem tail_bwd : ∀ (m : ℕ) (rest : List (Blk A)),
    rest.map Prod.fst = List.replicate m 1 ++ [2] → (∀ p ∈ rest, Sat p.1 p.2) →
      rest.IsChain LinkOK → ∀ p ∈ rest.head?,
        ∃ S', IsGoal A S' ∧ Relation.ReflTransGen (StepRel A) (toPred p.2) S'
  | 0, rest, hm, hsat, _, p, hp => by
      cases rest with
      | nil => simp at hp
      | cons a t =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          simp only [List.replicate_zero, List.nil_append, List.map_cons, List.cons.injEq,
            List.map_eq_nil_iff] at hm
          refine ⟨toPred a.2, ⟨toPred a.2, ?_, fun x _ => Iff.rfl⟩, Relation.ReflTransGen.refl⟩
          have := hsat a List.mem_cons_self
          rw [Sat, hm.1] at this
          exact this
  | m + 1, rest, hm, hsat, hch, p, hp => by
      cases rest with
      | nil => simp at hp
      | cons a t =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          simp only [List.replicate_succ, List.cons_append, List.map_cons, List.cons.injEq] at hm
          cases t with
          | nil => simp at hm
          | cons b t' =>
              obtain ⟨hl, hch'⟩ := List.isChain_cons_cons.1 hch
              obtain ⟨S', hg, hr⟩ := tail_bwd m (b :: t') hm.2
                (fun q hq => hsat q (List.mem_cons_of_mem _ hq)) hch' b rfl
              refine ⟨S', hg, Relation.ReflTransGen.head ?_ hr⟩
              refine ⟨toPred a.2, ?_, fun x _ => Iff.rfl, fun x y hx hxy => ?_⟩
              · have := hsat a List.mem_cons_self
                rw [Sat, hm.1] at this
                exact this
              · have := hl y x (Or.inr ⟨hm.1, hx, hxy⟩)
                simp only [toPred]
                rw [this]

/-- **Reachability is the existence of a good sequence of blocks.** -/
theorem reach_iff : SuccinctReachable A ↔ ∃ bl : List (Blk A), Good bl := by
  classical
  constructor
  · rintro ⟨S, S', ⟨μ, hcl, hr⟩, hg, hreach⟩
    obtain ⟨rest, ⟨m, hm⟩, hsat, hch, p, hp, hrd⟩ := tail_fwd hreach hg
    have hrest : rest = p :: rest.tail := by
      cases rest with
      | nil => simp at hp
      | cons a t => simp at hp; simp [hp]
    refine ⟨(0, fun x => decide (μ x)) :: rest, ⟨⟨m, by simp [hm]⟩, ?_, ?_⟩⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · intro c hc
        obtain ⟨x, hx⟩ := hcl c hc
        exact ⟨x, by simpa [toPred] using hx⟩
      · exact hsat q hq
    · rw [hrest]
      refine List.IsChain.cons_cons ?_ (hrest ▸ hch)
      intro z x hl
      rcases hl with ⟨-, rfl, hsv⟩ | ⟨h1, -⟩
      · simp only
        rw [Bool.eq_iff_iff, decide_eq_true_iff, hrd x hsv]
        exact hr x hsv
      · exact absurd h1 (by simp)
  · rintro ⟨bl, ⟨m, hm⟩, hsat, hch⟩
    cases bl with
    | nil => simp at hm
    | cons a rest =>
        simp only [List.map_cons, List.cons.injEq] at hm
        cases rest with
        | nil => simp at hm
        | cons b t =>
            obtain ⟨hl, hch'⟩ := List.isChain_cons_cons.1 hch
            obtain ⟨S', hg, hr⟩ := tail_bwd m (b :: t) hm.2
              (fun q hq => hsat q (List.mem_cons_of_mem _ hq)) hch' b rfl
            refine ⟨toPred b.2, S', ⟨toPred a.2, ?_, fun x hx => ?_⟩, hg, hr⟩
            · have := hsat a List.mem_cons_self
              rw [Sat, hm.1] at this
              exact this
            · have := hl x x (Or.inl ⟨hm.1, rfl, hx⟩)
              simp only [toPred]
              rw [this]

end Thm1
