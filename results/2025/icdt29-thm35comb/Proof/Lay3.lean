import Proof.Lay2

/-!
# Layouts: the interpreted structure spells the generated string
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

attribute [local instance low] Classical.propDecidable

namespace Lay

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}

variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A]

/-- **The spelling theorem for layouts.** -/
theorem spells_interp (lay : Lay L D) (m0 : A) (hm0 : ∀ a, m0 ≤ a) (hs : Scoped A lay 0) :
    Spells ((interp lay).MapRel A) (run lay 0 (fun _ => m0)) := by
  set v0 : Fin D → A := fun _ => m0
  set ads := addrs lay 0 v0 with hads
  have hv0 : ∀ i : Fin D, 0 ≤ i.val → ∀ a, v0 i ≤ a := fun _ _ a => hm0 a
  have hsort := addrs_sorted lay 0 v0
  have hirr : ∀ a b, a ∈ ads → b ∈ ads → ltS lay a.1 b.1 0 a.2 b.2 → a ≠ b := by
    rintro a b - - h rfl
    exact ltS_asymm lay a.1 a.1 0 a.2 a.2 h h
  have hnd : ads.Nodup := (hsort.imp_of_mem fun ha hb h => hirr _ _ ha hb h)
  have hinfo : ∀ a ∈ ads, a.1 ∈ leaves lay ∧ (domFm lay a.1 0).Realize a.2 := fun a ha =>
    ⟨mem_leaves lay 0 v0 a ha, (realize_domFm lay a.1 0 a.2).mpr
      ((mem_addrs lay 0 v0 hs hv0 a.1 a.2).mp ha).2⟩
  let toB : {a // a ∈ ads} → (interp lay).MapRel A := fun a =>
    ⟨(⟨a.1.1, (hinfo a.1 a.2).1⟩, a.1.2), (hinfo a.1 a.2).2⟩
  have htoB : Function.Injective toB := by
    intro a b h
    have h' := congrArg (fun x => ((x.1.1.1 : List Bool), x.1.2)) h
    simp only [toB] at h'
    exact Subtype.ext h'
  let Lb := ads.attach.map toB
  have hLnd : Lb.Nodup := (List.nodup_attach.mpr hnd).map htoB
  have hLall : ∀ x, x ∈ Lb := by
    rintro ⟨⟨t, v⟩, hx⟩
    have hm : (t.1, v) ∈ ads := (mem_addrs lay 0 v0 hs hv0 t.1 v).mpr
      ⟨fun i hi => absurd hi (by omega), (realize_domFm lay t.1 0 v).mp hx⟩
    exact List.mem_map.mpr ⟨⟨_, hm⟩, List.mem_attach _ _, rfl⟩
  have hrun : ads.map (fun a => tokAt lay a.1 a.2) = run lay 0 v0 := run_eq lay 0 v0
  have hlen : Lb.length = (run lay 0 v0).length := by
    rw [← hrun]; simp [Lb]
  let e : Fin (run lay 0 v0).length ≃ (interp lay).MapRel A :=
    (finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList Lb hLnd hLall)
  have hlen' : ads.length = (run lay 0 v0).length := by rw [← hrun, List.length_map]
  have he : ∀ i : Fin (run lay 0 v0).length,
      (e i).1 = (⟨(ads[i.val]'(by omega)).1, (hinfo _ (List.getElem_mem _)).1⟩,
        (ads[i.val]'(by omega)).2) := by
    intro i
    change (Lb[i.val]'(by omega)).1 = _
    simp only [Lb]
    rw [List.getElem_map, List.getElem_attach]
  have hget : ∀ i : Fin (run lay 0 v0).length,
      (run lay 0 v0).get i = tokAt lay (ads[i.val]'(by omega)).1 (ads[i.val]'(by omega)).2 := by
    intro i
    rw [List.get_eq_getElem]
    simp only [← hrun, List.getElem_map]
  refine ⟨e, fun i j => ?_, fun i κ => ?_, fun i => ?_⟩
  · change (ltFm lay (e i).1.1.1 (e j).1.1.1 0).Realize _ ↔ _
    rw [realize_ltFm]
    simp only [he, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsg := List.pairwise_iff_getElem.mp hsort
    have hlen'' : (lay.addrs 0 v0).length = (run lay 0 v0).length := hlen'
    constructor
    · intro h
      by_contra hij
      rcases lt_or_eq_of_le (not_lt.mp hij) with h' | h'
      · exact ltS_asymm lay _ _ 0 _ _ (hsg j i (by omega) (by omega) h') h
      · subst h'
        exact ltS_asymm lay _ _ 0 _ _ h h
    · intro h
      exact hsg i j (by omega) (by omega) h
  · change (if leafKind lay (e i).1.1.1 = κ then ⊤ else ⊥ : (L.sum Language.order).Formula _).Realize _ ↔ _
    rw [hget, he]
    simp only [tokAt]
    split <;> simp_all
  · change (bitFm (leafBit lay (e i).1.1.1)).Realize _ ↔ _
    rw [realize_bitFm, hget]
    simp only [Matrix.cons_val_fin_one, he, tokAt]

end Lay

end FCD
