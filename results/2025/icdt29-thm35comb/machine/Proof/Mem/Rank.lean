import Problem

/-!
# Ranks of relation symbols

The rank of a relation symbol is the number of symbols it reaches through the relation `⇝*`.
Symbols called from a rule body without being mutually recursive with its head have smaller rank.
-/

open Problem

namespace Mem

/-- The relation symbols of the relation atoms of a body. -/
def relSyms (body : List Atom) : List ℕ :=
  body.flatMap fun a => match a with
    | .rel R _ => [R]
    | .eq _ _ => []

/-- The relation symbols of the rules of a program. -/
def syms (P : Program) : List ℕ := P.rules.flatMap fun r => r.headRel :: relSyms r.body

open Classical in
/-- The symbols reachable from `R`. -/
noncomputable def reach (P : Program) (R : ℕ) : Finset ℕ :=
  (syms P).toFinset.filter fun S => Relation.ReflTransGen P.Calls R S

/-- The rank of a relation symbol. -/
noncomputable def rank (P : Program) (R : ℕ) : ℕ := (reach P R).card

variable {P : Program}

theorem mem_relSyms {body : List Atom} {R : ℕ} : R ∈ relSyms body ↔ ∃ ys, Atom.rel R ys ∈ body := by
  simp only [relSyms, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eq _ _ => simp at h
    | rel R' ys => simp at h; subst h; exact ⟨ys, ha⟩
  · rintro ⟨ys, h⟩
    exact ⟨_, h, by simp⟩

theorem head_mem_syms {r : Rule} (hr : r ∈ P.rules) : r.headRel ∈ syms P :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self ..⟩

theorem calls_mem_syms {R R' : ℕ} (h : P.Calls R R') : R' ∈ syms P := by
  obtain ⟨r, hr, -, ys, hys⟩ := h
  exact List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (mem_relSyms.2 ⟨ys, hys⟩)⟩

theorem mem_reach {R S : ℕ} : S ∈ reach P R ↔ S ∈ syms P ∧ Relation.ReflTransGen P.Calls R S := by
  simp [reach]

theorem reach_subset {R R' : ℕ} (h : Relation.ReflTransGen P.Calls R R') :
    reach P R' ⊆ reach P R := by
  intro S hS
  rw [mem_reach] at hS ⊢
  exact ⟨hS.1, h.trans hS.2⟩

theorem rank_lt {R R' : ℕ} (hR : R ∈ syms P) (h : P.Calls R R')
    (hnm : ¬P.MutuallyRecursive R R') : rank P R' < rank P R := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨reach_subset (.single h), ?_⟩)
  intro heq
  have : R ∈ reach P R' := heq ▸ mem_reach.2 ⟨hR, .refl⟩
  obtain ⟨-, hback⟩ := mem_reach.1 this
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hback with h' | h'
  · subst h'
    exact hnm ⟨.single h, .single h⟩
  · exact hnm ⟨.single h, h'⟩

theorem rank_eq {R R' : ℕ} (h : P.MutuallyRecursive R R') : rank P R' = rank P R := by
  unfold rank
  rw [Finset.Subset.antisymm (reach_subset h.1.to_reflTransGen)
    (reach_subset h.2.to_reflTransGen)]

theorem rank_pos {R : ℕ} (hR : R ∈ syms P) : 1 ≤ rank P R :=
  Finset.card_pos.2 ⟨R, mem_reach.2 ⟨hR, .refl⟩⟩

theorem rank_le (R : ℕ) : rank P R ≤ (syms P).length := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)

end Mem
