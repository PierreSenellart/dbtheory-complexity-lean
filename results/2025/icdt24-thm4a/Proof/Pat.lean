import Spec

/-!
# Lemmas on ordered trees, tree patterns and transformations
-/

open Problem

open Classical

namespace LTT

variable {α : Type}

theorem otree_ind' {P : OTree α → Prop} (h : ∀ a cs, (∀ c ∈ cs, P c) → P (.node a cs)) :
    ∀ t, P t
  | .node a cs => h a cs fun c _ => otree_ind' h c

/-- Root label and number of children. -/
def shape : OTree α → α × ℕ
  | .node a cs => (a, cs.length)

theorem subtree?_append' : ∀ (t : OTree α) (p q : List ℕ),
    t.subtree? (p ++ q) = (t.subtree? p).bind (·.subtree? q)
  | t, [], q => by simp [OTree.subtree?]
  | .node a cs, j :: p, q => by
    simp only [List.cons_append, OTree.subtree?, Option.bind_assoc]
    congr 1
    funext c
    exact subtree?_append' c p q

theorem subtree?_replaceAt : ∀ (t : OTree α) (v : List ℕ) (s : OTree α),
    (t.subtree? v).isSome → (t.replaceAt v s).subtree? v = some s
  | t, [], s, _ => by simp [OTree.replaceAt, OTree.subtree?]
  | .node a cs, i :: v, s, h => by
    simp only [OTree.subtree?] at h
    simp only [OTree.replaceAt, OTree.subtree?, List.getElem?_modify_eq]
    cases hc : cs[i]? with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      simp only [Option.map_eq_map, Option.map_some, Option.bind_some]
      exact subtree?_replaceAt c v s h

theorem shape_replaceAt : ∀ (π : List ℕ) (t : OTree α) (v : List ℕ) (s : OTree α),
    ¬v <+: π → ((t.replaceAt v s).subtree? π).map shape = (t.subtree? π).map shape
  | [], t, [], s, h => absurd List.nil_prefix h
  | [], .node a cs, i :: v, s, _ => by
    simp [OTree.replaceAt, OTree.subtree?, shape]
  | j :: π, t, [], s, h => absurd List.nil_prefix h
  | j :: π, .node a cs, i :: v, s, h => by
    simp only [OTree.replaceAt, OTree.subtree?]
    by_cases hij : i = j
    · subst hij
      rw [List.getElem?_modify_eq]
      cases hc : cs[i]? with
      | none => simp
      | some c =>
        simp only [Option.map_eq_map, Option.map_some, Option.bind_some]
        exact shape_replaceAt π c v s (fun h' => h ((List.prefix_cons_inj i).mpr h'))
    · rw [List.getElem?_modify_ne _ _ hij]

theorem mem_labels_of_child {a : α} {cs : List (OTree α)} {c : OTree α} (hc : c ∈ cs) {l : α}
    (hl : l ∈ c.labels) : l ∈ (OTree.node a cs).labels := by
  simp only [OTree.labels, List.mem_cons, List.mem_flatten, List.mem_map]
  exact Or.inr ⟨c.labels, ⟨c, hc, rfl⟩, hl⟩

theorem mem_labels_iff : ∀ (t : OTree α) (l : α),
    l ∈ t.labels ↔ ∃ w cs, t.subtree? w = some (.node l cs) := by
  intro t
  induction t using otree_ind' with
  | h a cs ih =>
    intro l
    constructor
    · intro hl
      simp only [OTree.labels, List.mem_cons, List.mem_flatten, List.mem_map] at hl
      rcases hl with rfl | ⟨_, ⟨c, hc, rfl⟩, hl⟩
      · exact ⟨[], cs, rfl⟩
      · obtain ⟨w, cs', hw⟩ := (ih c hc l).mp hl
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        refine ⟨i :: w, cs', ?_⟩
        simp only [OTree.subtree?, List.getElem?_eq_getElem hi, Option.bind_some]
        exact hw
    · rintro ⟨w, cs', hw⟩
      cases w with
      | nil =>
        simp only [OTree.subtree?, Option.some.injEq, OTree.node.injEq] at hw
        rw [hw.1]
        simp [OTree.labels]
      | cons i w =>
        simp only [OTree.subtree?] at hw
        cases hc : cs[i]? with
        | none => rw [hc] at hw; simp at hw
        | some c =>
          rw [hc, Option.bind_some] at hw
          exact mem_labels_of_child (List.mem_of_getElem? hc) ((ih c (List.mem_of_getElem? hc) l).mpr
            ⟨w, cs', hw⟩)

theorem inst_congr {β β' : Valuation} : ∀ σ : Pattern,
    (∀ x, PLabel.nvar x ∈ σ.labels → β.node x = β'.node x) →
    (∀ X, PLabel.tvar X ∈ σ.labels → β.tree X = β'.tree X) → σ.inst β = σ.inst β' := by
  intro σ
  induction σ using otree_ind' with
  | h a cs ih =>
    intro hn ht
    have hcs : cs.map (Pattern.inst β) = cs.map (Pattern.inst β') :=
      List.map_congr_left fun c hc => ih c hc (fun x hx => hn x (mem_labels_of_child hc hx))
        (fun X hX => ht X (mem_labels_of_child hc hX))
    cases a with
    | sym b => simp only [Pattern.inst, hcs]
    | nvar x =>
      simp only [Pattern.inst, hcs, hn x (by simp [OTree.labels])]
    | tvar X =>
      simp only [Pattern.inst, ht X (by simp [OTree.labels])]

/-- The simplified semantics of a valid transformation: one valuation suffices. -/
theorem transforms_iff {ρ : Transformation} (hv : ρ.IsValid) (t t' : OTree ℕ) :
    Transforms ρ t t' ↔ ∃ (v : List ℕ) (β : Valuation),
      t.subtree? v = some (ρ.body.inst β) ∧ t' = t.replaceAt v (ρ.head.inst β) := by
  constructor
  · rintro ⟨v, β, β', hb, hh, ht, hn, htv⟩
    let β'' : Valuation :=
      ⟨fun x => if PLabel.nvar x ∈ ρ.body.labels then β.node x else β'.node x,
        fun X => if PLabel.tvar X ∈ ρ.body.labels then β.tree X else β'.tree X⟩
    have h1 : ρ.body.inst β'' = ρ.body.inst β :=
      inst_congr _ (fun x hx => by simp [β'', hx]) (fun X hX => by simp [β'', hX])
    have h2 : ρ.head.inst β'' = ρ.head.inst β' := by
      apply inst_congr
      · intro x hx
        have hb' : PLabel.nvar x ∈ ρ.body.labels := hv.2.2 _ hx trivial
        simp only [β'', hb', if_true]
        exact hn x hb' hx
      · intro X hX
        have hb' : PLabel.tvar X ∈ ρ.body.labels := hv.2.2 _ hX trivial
        simp only [β'', hb', if_true]
        exact htv X hb' hX
    refine ⟨v, β'', ?_, ?_⟩
    · rw [h1]; exact hb
    · rw [h2]; exact ht
  · rintro ⟨v, β, h1, h2⟩
    refine ⟨v, β, β, h1, ?_, h2, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    show t'.subtree? v = some (ρ.head.inst β)
    rw [h2]
    exact subtree?_replaceAt t v _ (by rw [h1]; rfl)

/-- Positions of a tree pattern are positions of its instances. -/
theorem inst_subtree (β : Valuation) : ∀ (w : List ℕ) (σ σw : Pattern), IsTreePattern σ →
    σ.subtree? w = some σw → (σ.inst β).subtree? w = some (σw.inst β) ∧ IsTreePattern σw
  | [], σ, σw, hσ, h => by
    simp only [OTree.subtree?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hσ⟩
  | i :: w, σ, σw, hσ, h => by
    cases hσ with
    | sym a cs hcs =>
      simp only [OTree.subtree?] at h
      cases hc : cs[i]? with
      | none => rw [hc] at h; simp at h
      | some c =>
        rw [hc, Option.bind_some] at h
        simp only [Pattern.inst, OTree.subtree?, List.getElem?_map, hc, Option.map_some,
          Option.bind_some]
        exact inst_subtree β w c σw (hcs c (List.mem_of_getElem? hc)) h
    | nvar x cs hcs =>
      simp only [OTree.subtree?] at h
      cases hc : cs[i]? with
      | none => rw [hc] at h; simp at h
      | some c =>
        rw [hc, Option.bind_some] at h
        simp only [Pattern.inst, OTree.subtree?, List.getElem?_map, hc, Option.map_some,
          Option.bind_some]
        exact inst_subtree β w c σw (hcs c (List.mem_of_getElem? hc)) h
    | tvar X => simp [OTree.subtree?] at h

end LTT
