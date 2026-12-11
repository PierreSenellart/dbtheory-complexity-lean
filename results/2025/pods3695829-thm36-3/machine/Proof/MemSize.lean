import Proof.MemCorrect

open Turing.MultiTapeTM Problem

namespace ProofAux

variable (Q : Param)

/-- A constant bounding every syntactic quantity of the fixed query. -/
def Kq : ℕ := (vars Q).length + (schPreds Q).sum + ((schPreds Q).map Q.ar).sum +
  (Q.program.map (·.body.length)).sum + (schPreds Q).length + 1

variable {Q}

theorem one_le_Kq : 1 ≤ Kq Q := by unfold Kq; omega

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem pred_le_Kq {f : Fact} {D : Finset Fact} (hf : InBase Q D f) :
    f.pred + 1 ≤ Kq Q ∧ f.args.length + 1 ≤ Kq Q := by
  have hp : f.pred ∈ schPreds Q := mem_schPreds.2 hf.1
  have h1 := List.le_sum_of_mem hp
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := Q.ar) hp)
  rw [hf.2.1]
  unfold Kq; omega

section Instance

variable (i : Instance)

/-- The constants of the database. -/
def domF : Finset ℕ := i.db.biUnion fun f => f.args.toFinset

theorem mem_domF {c : ℕ} : c ∈ domF i ↔ InDom i.db c := by
  simp [domF, InDom]

theorem sum_encFact_le :
    (i.db.val.map fun f => (Spec.encFact f).length).sum ≤ (Spec.enc i).length := by
  rw [Spec.length_enc]
  have : (i.db.val.map fun f => (Spec.encFact f).length).sum ≤
      (i.db.val.map fun f => 2 * (Spec.encFact f).length + 1).sum :=
    Multiset.sum_map_le_sum_map _ _ fun _ _ => by omega
  omega

theorem encFact_le_of_mem {f : Fact} (hf : f ∈ i.db) :
    (Spec.encFact f).length ≤ (Spec.enc i).length := by
  refine le_trans ?_ (sum_encFact_le i)
  exact Multiset.le_sum_of_mem (m := i.db.val.map fun f => (Spec.encFact f).length)
    (Multiset.mem_map_of_mem _ hf)

theorem size_le_encFact {f : Fact} {c : ℕ} (hc : c ∈ f.args) :
    2 * c.size + 1 ≤ (Spec.encFact f).length := by
  rw [Spec.length_encFact]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * a.size + 1) hc)
  omega

theorem length_le_encFact (f : Fact) : f.args.length ≤ (Spec.encFact f).length := by
  rw [Spec.length_encFact]
  have := List.length_le_sum_of_one_le (f.args.map fun a => 2 * a.size + 1)
    (by simp)
  simp only [List.length_map] at this
  omega

theorem size_le_of_inDom {c : ℕ} (hc : InDom i.db c) : c.size ≤ (Spec.enc i).length := by
  obtain ⟨f, hf, hcf⟩ := hc
  have := size_le_encFact hcf
  have := encFact_le_of_mem i hf
  omega

theorem card_domF_le : (domF i).card ≤ (Spec.enc i).length := by
  refine le_trans Finset.card_biUnion_le (le_trans ?_ (sum_encFact_le i))
  rw [Finset.sum_eq_multiset_sum]
  refine Multiset.sum_map_le_sum_map _ _ fun f _ => ?_
  exact (List.toFinset_card_le _).trans (length_le_encFact f)

variable {i}

theorem encFact_le_inBase {f : Fact} (hf : InBase Q i.db f) :
    (Spec.encFact f).length ≤ 4 * Kq Q * ((Spec.enc i).length + 1) := by
  rw [Spec.length_encFact]
  obtain ⟨h1, h2⟩ := pred_le_Kq hf
  have hs : (f.args.map fun a => 2 * a.size + 1).sum ≤
      f.args.length * (2 * (Spec.enc i).length + 1) := by
    have := List.sum_le_length_nsmul (f.args.map fun a => 2 * a.size + 1)
      (2 * (Spec.enc i).length + 1) (by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        have := size_le_of_inDom i (hf.2.2 c hc)
        omega)
    simpa using this
  have hp := size_le_self f.pred
  have hm : f.args.length * (2 * (Spec.enc i).length + 1) ≤
      Kq Q * (2 * (Spec.enc i).length + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith


theorem body_length_le {s : Step} (hv : stepValid Q s = true) : s.2.2.length ≤ Kq Q := by
  obtain ⟨σ, hσ, _, hb⟩ := stepValid_iff.1 hv
  rw [← hb, List.length_map]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun σ : Rule => σ.body.length) hσ)
  unfold Kq; omega

theorem encStep_le {s : Step} (hbase : ∀ f ∈ s.2.1 :: s.2.2, InBase Q i.db f)
    (hv : stepValid Q s = true) (hlen : s.1.length = (vars Q).length)
    (hc : ∀ c ∈ s.1, c = 0 ∨ InDom i.db c) :
    (encStep s).length ≤ 23 * Kq Q ^ 2 * ((Spec.enc i).length + 1) := by
  have hbody := body_length_le hv
  obtain ⟨hs, hd, body⟩ := s
  simp only at hbase hlen hc hbody
  have hK := one_le_Kq (Q := Q)
  have hV : (vars Q).length ≤ Kq Q := by unfold Kq; omega
  unfold encStep
  simp only [length_encPair, length_encList]
  have h1 : (hs.map fun a => 2 * (encNat a).length + 1).sum ≤ Kq Q * (2 * (Spec.enc i).length + 1) := by
    have := List.sum_le_length_nsmul (hs.map fun a => 2 * (encNat a).length + 1) (2 * (Spec.enc i).length + 1) (by
      intro x hx
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hx
      rw [Spec.length_encNat]
      rcases hc c hc' with rfl | hc''
      · simp
      · have := size_le_of_inDom i hc''; omega)
    simp only [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ (hlen ▸ hV))
  have h2 := encFact_le_inBase (hbase hd (by simp))
  have h3 : (body.map fun a => 2 * (Spec.encFact a).length + 1).sum ≤
      Kq Q * (2 * (4 * Kq Q * ((Spec.enc i).length + 1)) + 1) := by
    have := List.sum_le_length_nsmul (body.map fun a => 2 * (Spec.encFact a).length + 1)
      (2 * (4 * Kq Q * ((Spec.enc i).length + 1)) + 1) (by
        intro x hx
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
        have := encFact_le_inBase (hbase f (by simp [hf])); omega)
    simp only [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hbody)
  have hKL : Kq Q ≤ Kq Q * ((Spec.enc i).length + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hK2 : Kq Q * ((Spec.enc i).length + 1) ≤ Kq Q ^ 2 * ((Spec.enc i).length + 1) := Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith


theorem steps_le {w : List Step} (hnd : (w.map (·.2.1)).Nodup)
    (hbase : ∀ s ∈ w, InBase Q i.db s.2.1) :
    w.length ≤ Kq Q * ((Spec.enc i).length + 1) ^ Kq Q := by
  classical
  let cand : Finset Fact := (schPreds Q).toFinset.biUnion fun p =>
    (Fintype.piFinset fun _ : Fin (Kq Q) => insert 0 (domF i)).image
      fun g => (⟨p, (List.ofFn g).take (Q.ar p)⟩ : Fact)
  have hsub : (w.map (·.2.1)).toFinset ⊆ cand := by
    intro f hf
    rw [List.mem_toFinset] at hf
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hf
    have hb := hbase s hs
    obtain ⟨_, hlen⟩ := pred_le_Kq hb
    generalize s.2.1 = f at hb hlen ⊢
    simp only [cand, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image,
      Fintype.mem_piFinset]
    refine ⟨f.pred, mem_schPreds.2 hb.1, fun j => f.args.getD j 0, fun j => ?_, ?_⟩
    · show f.args.getD j 0 ∈ _
      by_cases hj : (j : ℕ) < f.args.length
      · rw [List.getD_eq_getElem _ _ hj]
        exact Finset.mem_insert_of_mem ((mem_domF i).2 (hb.2.2 _ (List.getElem_mem hj)))
      · rw [List.getD_eq_default _ _ (by omega)]
        exact Finset.mem_insert_self _ _
    · obtain ⟨_, har, _⟩ := hb
      cases f with
      | mk p args =>
        simp only at har hlen ⊢
        simp only [Fact.mk.injEq, true_and]
        apply List.ext_getElem
        · simp only [List.length_take, List.length_ofFn]; omega
        · intro n h1 h2
          simp only [List.getElem_take, List.getElem_ofFn]
          exact List.getD_eq_getElem _ _ h2
  have hcard : w.length ≤ cand.card := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, List.length_map] at this
  refine hcard.trans (Finset.card_biUnion_le.trans ?_)
  have hpi : ∀ p ∈ (schPreds Q).toFinset,
      ((Fintype.piFinset fun _ : Fin (Kq Q) => insert 0 (domF i)).image
        fun g => (⟨p, (List.ofFn g).take (Q.ar p)⟩ : Fact)).card ≤
        ((Spec.enc i).length + 1) ^ Kq Q := by
    intro p _
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply Nat.pow_le_pow_left
    exact (Finset.card_insert_le _ _).trans (by have := card_domF_le i; omega)
  refine (Finset.sum_le_card_nsmul _ _ _ hpi).trans ?_
  rw [smul_eq_mul]
  apply Nat.mul_le_mul_right
  refine (List.toFinset_card_le _).trans ?_
  unfold Kq; omega

end Instance

end ProofAux
