import Proof.MemDefs

/-!
# Lemmas for the membership proof

Arities of atoms, groundings, reading a structure along an injective naming, and the
arithmetic of numbers written on wide positions.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

/-! ## Arities and groundings -/

theorem arity_of_mem_atoms {prog : Program} (hc : prog.ArityConsistent) {a : Atom}
    (ha : a ∈ prog.atoms) : prog.arity a.pred = a.args.length := by
  unfold Program.arity
  obtain ⟨b, hb⟩ : ∃ b, prog.atoms.find? (fun b => b.pred == a.pred) = some b := by
    rcases h : prog.atoms.find? (fun b => b.pred == a.pred) with _ | b
    · exfalso
      have := List.find?_eq_none.mp h a ha
      simp at this
    · exact ⟨b, h⟩
  rw [hb]
  have hbm := List.mem_of_find?_eq_some hb
  have hbp : b.pred = a.pred := by simpa using List.find?_some hb
  exact hc b hbm a ha hbp

variable (q : Param)

theorem mem_atoms_head (r : RI q) : (rl q r).head ∈ q.query.program.atoms := by
  unfold Program.atoms
  exact List.mem_flatMap.mpr ⟨rl q r, List.get_mem _ _, List.mem_cons_self⟩

theorem mem_atoms_body (r : RI q) (j : Fin (bl q r)) :
    atomAt q r j ∈ q.query.program.atoms := by
  unfold Program.atoms
  exact List.mem_flatMap.mpr ⟨rl q r, List.get_mem _ _,
    List.mem_cons_of_mem _ (List.get_mem _ _)⟩

theorem ar_head (r : RI q) : ar q (rl q r).head.pred = (rl q r).head.args.length :=
  arity_of_mem_atoms q.wf.1.1 (mem_atoms_head q r)

theorem ar_body (r : RI q) (j : Fin (bl q r)) :
    ar q (atomAt q r j).pred = (atomAt q r j).args.length :=
  arity_of_mem_atoms q.wf.1.1 (mem_atoms_body q r j)

theorem ofFn_getD {m : ℕ} {l : List ℕ} (h : m = l.length) (f : ℕ → ℕ) :
    List.ofFn (fun i : Fin m => f (l.getD i 0)) = l.map f := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem]

theorem toV_val (r : RI q) {v : ℕ}
    (hv : v ∈ ((rl q r).head :: (rl q r).body).flatMap Atom.args) : (toV q r v : ℕ) = v := by
  unfold toV
  simp only
  have : v ≤ (((rl q r).head :: (rl q r).body).flatMap Atom.args).foldr max 0 := by
    generalize ((rl q r).head :: (rl q r).body).flatMap Atom.args = l at hv
    induction l with
    | nil => simp at hv
    | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact le_max_left _ _
      · exact (ih hv).trans (le_max_right _ _)
  unfold nv
  omega

theorem bl_pos (r : RI q) : 0 < bl q r := by
  have := (q.wf.1.2 (rl q r) (List.get_mem _ _)).1
  unfold bl
  exact List.length_pos_of_ne_nil this

/-- The grounding of an atom, read as a fact. -/
theorem factR_gr {A : Type} (ν : A → ℕ) (r : RI q) (z : Fin (nv q r) → A) {a : Atom}
    (ha : a ∈ (rl q r).head :: (rl q r).body) :
    factR ν a.pred (gr q r z a (ar q a.pred)) =
      a.ground (fun v => ν (z (toV q r v))) := by
  have hlen : ar q a.pred = a.args.length := by
    rcases List.mem_cons.mp ha with rfl | hb
    · exact ar_head q r
    · obtain ⟨j, rfl⟩ := List.get_of_mem hb
      exact ar_body q r j
  simp only [factR, gr, Atom.ground, Fact.mk.injEq, true_and]
  exact ofFn_getD hlen (fun v => ν (z (toV q r v)))

theorem atomAt_mem (r : RI q) (j : Fin (bl q r)) :
    atomAt q r j ∈ (rl q r).head :: (rl q r).body :=
  List.mem_cons_of_mem _ (List.get_mem _ _)

theorem head_mem (r : RI q) : (rl q r).head ∈ (rl q r).head :: (rl q r).body :=
  List.mem_cons_self

theorem idb_of_mem_idbF {P : ℕ} (h : P ∈ idbF q.query.program) :
    ∃ r : RI q, (rl q r).head.pred = P := by
  simp only [idbF, List.mem_toFinset, List.mem_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨i, rfl⟩ := List.get_of_mem hr
  exact ⟨i, rfl⟩

theorem head_mem_idbF (r : RI q) : (rl q r).head.pred ∈ idbF q.query.program := by
  simp only [idbF, List.mem_toFinset, List.mem_map]
  exact ⟨rl q r, List.get_mem _ _, rfl⟩

theorem sch_of_idbF {P : ℕ} (h : P ∈ idbF q.query.program) : P ∈ q.query.program.sch := by
  obtain ⟨r, rfl⟩ := idb_of_mem_idbF q h
  exact ⟨_, mem_atoms_head q r, rfl⟩

theorem not_edb_of_idb {P : ℕ} (h : P ∈ idbF q.query.program) : P ∉ edbF q.query.program := by
  intro he
  simp only [edbF, Finset.mem_sdiff] at he
  exact he.2 h

end ProofDC.Mem
