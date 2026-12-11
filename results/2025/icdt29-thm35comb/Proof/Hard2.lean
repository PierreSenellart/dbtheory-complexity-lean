import Proof.Hard1

/-!
# Hardness, part 2: the instance is a well-formed linear program
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A] [Fintype A]

theorem els_nodup : (els A).Nodup := (Lay.es_sorted (A := A)).imp ne_of_lt

theorem mem_els (a : A) : a ∈ els A := Lay.mem_es a

theorem rk_lt (e : A) : rk e < (els A).length := List.idxOf_lt_length_of_mem (mem_els e)

theorem rk_inj {e e' : A} (h : rk e = rk e') : e = e' :=
  (List.idxOf_inj (mem_els e)).mp h

theorem nm_inj {ρ ρ' : ℕ} {e e' : A} (hρ : ρ < 8) (hρ' : ρ' < 8) (h : nm ρ e = nm ρ' e') :
    ρ = ρ' ∧ e = e' := by
  unfold nm at h
  have h8 : ρ = ρ' := by omega
  subst h8
  have : 2 ^ rk e = 2 ^ rk e' := by omega
  exact ⟨rfl, rk_inj (Nat.pow_right_injective (le_refl 2) this)⟩

theorem nm_ge (ρ : ℕ) (e : A) : 8 ≤ nm ρ e := by
  unfold nm; have := Nat.one_le_two_pow (n := rk e); omega

theorem cR_inj {c c' : A} (h : cR c = cR c') : c = c' := (nm_inj (by omega) (by omega) h).2

theorem els_ne : ∀ [Nonempty A], els A ≠ [] := fun {_} =>
  List.ne_nil_of_mem (mem_els (Classical.arbitrary A))

/-! ### Membership in the rules and bodies -/

theorem mem_litRules {P : A → A → Prop} {α : Pattern} {ρ : Rule} :
    ρ ∈ litRules A P α ↔ ∃ c x, P c x ∧ ρ = ⟨cR c, (els A).map vV, [.eq (vV x) α] ++ selfAtoms A vV⟩ := by
  unfold litRules
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, -, x, ⟨-, hx⟩, rfl⟩; exact ⟨c, x, hx, rfl⟩
  · rintro ⟨c, x, hx, rfl⟩; exact ⟨c, mem_els c, x, ⟨mem_els x, hx⟩, rfl⟩

theorem mem_rules {ρ : Rule} : ρ ∈ (prog A).rules ↔ ρ = rule1 A ∨ ρ = rule2 A ∨ ρ = rule3 A ∨
    ρ ∈ litRules A PosP [.term 0] ∨ ρ ∈ litRules A NegP [] := by
  simp [prog, or_assoc]

theorem rel_clAtoms {P : A → Prop} {R : ℕ} {ys : List ℕ} :
    Atom.rel R ys ∈ clAtoms A P ↔ ∃ c, P c ∧ R = cR c ∧ ys = (els A).map vV := by
  unfold clAtoms
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Atom.rel.injEq]
  constructor
  · rintro ⟨c, ⟨-, hc⟩, h1, h2⟩; exact ⟨c, hc, h1.symm, h2.symm⟩
  · rintro ⟨c, hc, h1, h2⟩; exact ⟨c, ⟨mem_els c, hc⟩, h1.symm, h2.symm⟩

theorem rel_readAtoms {R : ℕ} {ys : List ℕ} : Atom.rel R ys ∉ readAtoms A := by
  simp [readAtoms]

theorem rel_writeAtoms {R : ℕ} {ys : List ℕ} : Atom.rel R ys ∉ writeAtoms A := by
  simp [writeAtoms]

theorem rel_selfAtoms {f : A → ℕ} {R : ℕ} {ys : List ℕ} : Atom.rel R ys ∉ selfAtoms A f := by
  simp [selfAtoms]

/-! ### Well-formedness -/

theorem hasArity_prog {R k : ℕ} : (prog A).HasArity R k ↔
    (R = 0 ∧ k = 0) ∨ (R = 1 ∧ k = (els A).length) ∨ ∃ c : A, R = cR c ∧ k = (els A).length := by
  unfold Program.HasArity prog
  simp only [List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.mem_map]
  constructor
  · rintro (h | h | ⟨c, -, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, h.1.symm, h.2.symm⟩)
  · rintro (h | h | ⟨c, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, mem_els c, h1.symm, h2.symm⟩)

theorem self_vars {f : A → ℕ} (e : A) : ∃ φ ∈ selfAtoms A f, f e ∈ φ.vars :=
  ⟨.eq (f e) [.var (f e)], List.mem_map.mpr ⟨e, mem_els e, rfl⟩, by simp [Atom.vars]⟩

theorem wellFormed_prog [Nonempty A] : (prog A).WellFormedBoolean := by
  refine ⟨?_, (hasArity_prog).mpr (Or.inl ⟨rfl, rfl⟩), fun ρ hρ => ?_⟩
  · simp only [prog, List.cons_append, List.nil_append, List.map_cons, List.map_map]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
    · simp only [List.mem_cons, List.mem_map, Function.comp]
      rintro (h | ⟨c, -, h⟩)
      · exact absurd h (by decide)
      · have := nm_ge 0 c; unfold cR at h; omega
    · simp only [List.mem_map, Function.comp]
      rintro ⟨c, -, h⟩
      have := nm_ge 0 c; unfold cR at h; omega
    · exact (List.nodup_map_iff_inj_on els_nodup).mpr fun x _ y _ h => cR_inj h
  rcases mem_rules.mp hρ with rfl | rfl | rfl | h | h
  · refine ⟨hasArity_prog.mpr (Or.inr (Or.inl ⟨rfl, by simp [rule1]⟩)), ?_, ?_, ?_⟩
    · simp [rule1, selfAtoms, els_ne]
    · intro x hx
      simp only [rule1, List.mem_map] at hx
      obtain ⟨e, -, rfl⟩ := hx
      obtain ⟨φ, hφ, h⟩ := self_vars (f := sV) e
      exact ⟨φ, by simp [rule1, hφ], h⟩
    · intro R ys h
      simp only [rule1, List.mem_append] at h
      rcases h with (h | h) | h
      · obtain ⟨c, -, rfl, rfl⟩ := rel_clAtoms.mp h
        exact hasArity_prog.mpr (Or.inr (Or.inr ⟨c, rfl, by simp⟩))
      · exact absurd h rel_readAtoms
      · exact absurd h rel_selfAtoms
  · refine ⟨hasArity_prog.mpr (Or.inr (Or.inl ⟨rfl, by simp [rule2]⟩)), by simp [rule2], ?_, ?_⟩
    · intro x hx
      simp only [rule2, List.mem_map] at hx
      obtain ⟨e, -, rfl⟩ := hx
      obtain ⟨φ, hφ, h⟩ := self_vars (f := tV) e
      exact ⟨φ, by simp [rule2, hφ], h⟩
    · intro R ys h
      simp only [rule2, List.mem_append, List.mem_singleton] at h
      rcases h with (((h | h) | h) | h) | h
      · cases h; exact hasArity_prog.mpr (Or.inr (Or.inl ⟨rfl, by simp⟩))
      · obtain ⟨c, -, rfl, rfl⟩ := rel_clAtoms.mp h
        exact hasArity_prog.mpr (Or.inr (Or.inr ⟨c, rfl, by simp⟩))
      · exact absurd h rel_readAtoms
      · exact absurd h rel_writeAtoms
      · exact absurd h rel_selfAtoms
  · refine ⟨hasArity_prog.mpr (Or.inl ⟨rfl, rfl⟩), by simp [rule3], by simp [rule3], ?_⟩
    intro R ys h
    simp only [rule3, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · cases h; exact hasArity_prog.mpr (Or.inr (Or.inl ⟨rfl, by simp⟩))
    · obtain ⟨c, -, rfl, rfl⟩ := rel_clAtoms.mp h
      exact hasArity_prog.mpr (Or.inr (Or.inr ⟨c, rfl, by simp⟩))
    · exact absurd h rel_readAtoms
  all_goals
    obtain ⟨c, x, -, rfl⟩ := mem_litRules.mp h
    refine ⟨hasArity_prog.mpr (Or.inr (Or.inr ⟨c, rfl, by simp⟩)), by simp, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨e, -, rfl⟩ := hy
      obtain ⟨φ, hφ, h⟩ := self_vars (f := vV) e
      exact ⟨φ, by simp [hφ], h⟩
    · intro R ys h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · cases h
      · exact absurd h rel_selfAtoms

/-! ### Linearity -/

theorem calls_prog {R R' : ℕ} (h : (prog A).Calls R R') :
    (R = 1 ∨ R = 0) ∧ (R' = 1 ∨ ∃ c : A, R' = cR c) := by
  obtain ⟨ρ, hρ, rfl, ys, hys⟩ := h
  rcases mem_rules.mp hρ with rfl | rfl | rfl | h | h
  · simp only [rule1, List.mem_append] at hys
    rcases hys with (h | h) | h
    · obtain ⟨c, -, rfl, -⟩ := rel_clAtoms.mp h; exact ⟨Or.inl rfl, Or.inr ⟨c, rfl⟩⟩
    · exact absurd h rel_readAtoms
    · exact absurd h rel_selfAtoms
  · simp only [rule2, List.mem_append, List.mem_singleton] at hys
    rcases hys with (((h | h) | h) | h) | h
    · cases h; exact ⟨Or.inl rfl, Or.inl rfl⟩
    · obtain ⟨c, -, rfl, -⟩ := rel_clAtoms.mp h; exact ⟨Or.inl rfl, Or.inr ⟨c, rfl⟩⟩
    · exact absurd h rel_readAtoms
    · exact absurd h rel_writeAtoms
    · exact absurd h rel_selfAtoms
  · simp only [rule3, List.mem_append, List.mem_singleton] at hys
    rcases hys with (h | h) | h
    · cases h; exact ⟨Or.inr rfl, Or.inl rfl⟩
    · obtain ⟨c, -, rfl, -⟩ := rel_clAtoms.mp h; exact ⟨Or.inr rfl, Or.inr ⟨c, rfl⟩⟩
    · exact absurd h rel_readAtoms
  all_goals
    obtain ⟨c, x, -, rfl⟩ := mem_litRules.mp h
    simp only [List.mem_append, List.mem_singleton] at hys
    rcases hys with h | h
    · cases h
    · exact absurd h rel_selfAtoms

theorem tg_prog {R R' : ℕ} (h : Relation.TransGen (prog A).Calls R R') :
    (R = 1 ∨ R = 0) ∧ (R' = 1 ∨ ∃ c : A, R' = cR c) := by
  induction h with
  | single h => exact calls_prog h
  | tail _ h ih => exact ⟨ih.1, (calls_prog h).2⟩

theorem linear_prog : (prog A).Linear := by
  intro ρ hρ i j hi hj hRi hRj
  have hrec : ∀ k (hk : k < ρ.body.length), (prog A).IsRecursiveAtom ρ.headRel ρ.body[k] →
      ρ.body[k] = .rel 1 ((els A).map sV) := by
    intro k hk hR
    have hmem := List.getElem_mem hk
    generalize ρ.body[k] = φ at hR hmem ⊢
    cases φ with
    | eq x α => exact absurd hR id
    | rel R ys =>
      obtain ⟨h1, h2⟩ := hR
      have hR1 := (tg_prog h2).2
      have hH := (tg_prog h1).1
      rcases mem_rules.mp hρ with rfl | rfl | rfl | h | h
      · simp only [rule1, List.mem_append] at hmem
        rcases hmem with (h | h) | h
        · obtain ⟨c, -, rfl, -⟩ := rel_clAtoms.mp h
          have := (tg_prog h2).1
          rcases this with h' | h'
          · have := nm_ge 0 c; unfold cR at h'; omega
          · have := nm_ge 0 c; unfold cR at h'; omega
        · exact absurd h rel_readAtoms
        · exact absurd h rel_selfAtoms
      · simp only [rule2, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with (((h | h) | h) | h) | h
        · exact h
        · obtain ⟨c, -, rfl, -⟩ := rel_clAtoms.mp h
          rcases (tg_prog h2).1 with h' | h'
          · have := nm_ge 0 c; unfold cR at h'; omega
          · have := nm_ge 0 c; unfold cR at h'; omega
        · exact absurd h rel_readAtoms
        · exact absurd h rel_writeAtoms
        · exact absurd h rel_selfAtoms
      · simp only [rule3] at hR1
        rcases hR1 with h' | ⟨c, h'⟩
        · exact absurd h' (by decide)
        · have := nm_ge 0 c; unfold cR at h'; omega
      all_goals
        obtain ⟨c, x, -, rfl⟩ := mem_litRules.mp h
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h | h
        · cases h
        · exact absurd h rel_selfAtoms
  have e1 := hrec i hi hRi
  have e2 := hrec j hj hRj
  -- only `rule2` has a recursive atom, at position 0
  rcases mem_rules.mp hρ with rfl | rfl | rfl | h | h
  · exfalso
    have hm := List.getElem_mem hi
    rw [e1] at hm
    simp only [rule1, List.mem_append] at hm
    rcases hm with (h | h) | h
    · obtain ⟨c, -, h, -⟩ := rel_clAtoms.mp h
      have := nm_ge 0 c; unfold cR at h; omega
    · exact rel_readAtoms h
    · exact rel_selfAtoms h
  · have hpos : ∀ k (hk : k < (rule2 A).body.length),
        (rule2 A).body[k] = .rel 1 ((els A).map sV) → k = 0 := by
      intro k hk h
      rcases k with _ | k
      · rfl
      · exfalso
        have hm : (rule2 A).body[k + 1] ∈ (rule2 A).body.tail := by
          simp only [rule2, List.cons_append, List.nil_append, List.tail_cons]
          simp only [rule2, List.cons_append, List.nil_append] at hk ⊢
          exact List.getElem_mem _
        rw [h] at hm
        simp only [rule2, List.cons_append, List.nil_append, List.tail_cons, List.mem_append] at hm
        rcases hm with ((h | h) | h) | h
        · obtain ⟨c, -, h, -⟩ := rel_clAtoms.mp h
          have := nm_ge 0 c; unfold cR at h; omega
        · exact rel_readAtoms h
        · exact rel_writeAtoms h
        · exact rel_selfAtoms h
    rw [hpos i hi e1, hpos j hj e2]
  · exfalso
    have hm := List.getElem_mem hi
    rw [e1] at hRi
    obtain ⟨-, h2⟩ := hRi
    rcases (tg_prog h2).2 with h' | ⟨c, h'⟩
    · exact absurd h' (by simp [rule3])
    · have := nm_ge 0 c; unfold cR at h'; simp [rule3] at h'; omega
  all_goals
    exfalso
    obtain ⟨c, x, -, rfl⟩ := mem_litRules.mp h
    have hm := List.getElem_mem hi
    rw [e1] at hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with h | h
    · cases h
    · exact rel_selfAtoms h

end FCD
