import Proof.Instance
import Proof.Tau

/-! The fixed part of the problem for a case, the validity of the gadget instances, and the
value of the counting function on them. -/

namespace Proof

open Problem Finset Polynomial

/-- The schema of the relations of a query. -/
def schemaOf (Q : CQ) : Schema := (Q.body.map fun a => (a.rel, a.args.length)).toFinset

lemma mem_schemaOf {Q : CQ} {p : ℕ × ℕ} :
    p ∈ schemaOf Q ↔ ∃ a ∈ Q.body, (a.rel, a.args.length) = p := by
  simp [schemaOf]

lemma schemaOf_wf {Q : CQ} (hQ : Q.SelfJoinFree) : (schemaOf Q).WellFormed := by
  intro p hp q hq hpq
  obtain ⟨a, ha, rfl⟩ := mem_schemaOf.1 hp
  obtain ⟨b, hb, rfl⟩ := mem_schemaOf.1 hq
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hb
  have : i = j := by
    have hn : (Q.body.map Atom.rel).Nodup := hQ
    have := (List.Nodup.get_inj_iff hn (i := ⟨i, by simp⟩) (j := ⟨j, by simp⟩)).1 (by simpa using hpq)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  rw [this]

lemma isOver_schemaOf (Q : CQ) : Q.IsOver (schemaOf Q) := fun a ha =>
  mem_schemaOf.2 ⟨a, ha, rfl⟩

/-- The fixed part for a case, with `τ ≡ 1`. -/
def paramOf (c : Case) (W : Witness c.1.query) : Param where
  schema := schemaOf c.1.query
  schema_wf := schemaOf_wf c.1.selfJoinFree
  cq := c.1
  cq_over := isOver_schemaOf _
  agg := c.2
  tau := fun _ => 1
  tau_localized := ⟨W.i1, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  tau_efficient := const_efficient _

lemma caseOf_paramOf (c : Case) (W : Witness c.1.query) : caseOf (paramOf c W) = c := rfl

section Valid

variable {Q : CQ} (W : Witness Q) (hQ : Q.SelfJoinFree)

lemma fact_isOver (j : Fin Q.body.length) (a b : ℕ) : (fact W j a b).IsOver (schemaOf Q) := by
  unfold Fact.IsOver
  refine mem_schemaOf.2 ⟨Q.body.get j, List.get_mem _ _, ?_⟩
  simp [fact, CQ.atomImage]

include hQ in
lemma inst_valid (A : List (List Bool)) (m : ℕ) (p : Param) (hp : p.schema = schemaOf Q) :
    Database.IsOver p.schema (inst W (rst A m)).endo ∧
      Database.IsOver p.schema (inst W (rst A m)).exo ∧
      Disjoint (inst W (rst A m)).endo (inst W (rst A m)).exo ∧
      (inst W (rst A m)).fact ∈ (inst W (rst A m)).endo := by
  rw [hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases (mem_endoList W).1 (List.mem_toFinset.1 hu) with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩ <;>
      exact fact_isOver W _ _ _
  · intro u hu
    rcases (mem_exoList W).1 (List.mem_toFinset.1 hu) with ⟨b, -, rfl⟩ | ⟨j, -, -, e, -, rfl⟩ <;>
      exact fact_isOver W _ _ _
  · rw [Finset.disjoint_left]
    intro u hu hu'
    rcases (mem_endoList W).1 (List.mem_toFinset.1 hu) with ⟨a, -, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases (mem_exoList W).1 (List.mem_toFinset.1 hu') with ⟨b, -, h⟩ | ⟨j, hj1, -, e, -, h⟩
      · exact fact13_ne W hQ _ _ _ _ h
      · exact hj1 (rel_inj hQ (by rw [← fact_rel W j e.1 e.2, ← h]; rfl)).symm
    · rcases (mem_exoList W).1 (List.mem_toFinset.1 hu') with ⟨b', hb', h⟩ | ⟨j, -, hj3, e, -, h⟩
      · have := (fact3_inj W).1 h
        simp only [rst, List.mem_singleton] at hb'
        simp only [rst, List.mem_map] at hb
        obtain ⟨d, hd, rfl⟩ := hb
        have hd' := ((mem_edges A).1 ((mem_elist A).1 hd)).1
        rw [← this] at hb'
        have := (Nat.pair_eq_pair.1 hb').1
        omega
      · exact hj3 (rel_inj hQ (by rw [← fact_rel W j e.1 e.2, ← h]; rfl)).symm
  · show fF A W ∈ (endoList W (rst A m)).toFinset
    rw [endo_eq]; exact Finset.mem_insert_self _ _

end Valid

/-- **The value of the counting function on the gadget instances.** -/
theorem count_inst (c : Case) (W : Witness c.1.query) (A : List (List Bool)) (m : ℕ) :
    count (paramOf c W) (inst W (rst A m)) = encodeRat (ilin (X ^ m * Ppoly A (reps A))) := by
  unfold count
  have hv : Instance.Valid (paramOf c W) (inst W (rst A m)) :=
    inst_valid W c.1.selfJoinFree A m _ rfl
  rw [if_pos hv]
  congr 1
  unfold shapleyValue
  rw [← Jpoly_eq A W c.1.selfJoinFree]
  exact shapley_rst A W c.1.selfJoinFree c.1.safe c.2 m

end Proof
