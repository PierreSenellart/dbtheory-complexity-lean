import Proof.Mem.Psi

/-!
# Lemmas for the semantic statement
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W] {α σ : Type}

theorem Side.facts_eq (S : Side α σ) : S.facts = S.ids.image S.atom := by
  unfold Side.facts; congr

namespace PD

variable (P : PD W)

theorem side_atom (h : W) (c : W → Prop) (a : W) : (P.side h c).atom a = P.atm a := rfl

theorem side_facts_image (h : W) (c : W → Prop) : (P.side h c).facts = (P.side h c).ids.image P.atm := by
  rw [Side.facts_eq]; rfl

/-- The counting of `Sstar`. -/
theorem card_Sstar (r1 : R1 W) (hn1 : P.NoDupAt P.hq r1.c1) (hn2 : P.NoDupAt P.hc r1.c2)
    {ρ : Equiv.Perm ℕ} (hc : Compat P.val (fun _ => True) P.val P.QArg r1.rs ρ)
    (hR : ∀ s w, r1.rs s w → True ∧ P.QArg w) :
    (P.Sstar r1).card =
      (symmDiff (P.side P.hq r1.c1).facts ((P.side P.hc r1.c2).facts.image (renameAtom ρ))).card := by
  classical
  rw [Sstar, card_tagged, P.side_facts_image P.hq]
  rw [card_symmDiff_hit P _ hn1 (P.side P.hc r1.c2) hn2 ρ (Hit P (P.side P.hc r1.c2) r1.rs)]
  intro a _ t ht
  apply hit_iff P _ hc hR (fun _ _ => trivial)
  intro b hb
  rw [P.side_ids] at ht
  exact ⟨t, ht.1, hb⟩

/-- The counting of `Srep`. -/
theorem card_Srep (r1 : R1 W) (r2 : R2 W) (hn1 : P.NoDupAt P.hq r1.c1) (hr : Rep.OK P r2.rep)
    {ρ : Equiv.Perm ℕ}
    (hc : Compat (Rep.rvar P r2.rep) (Rep.OccOK P r2.rep) P.val P.QArg r2.Rho ρ)
    (hR : ∀ s w, r2.Rho s w → Rep.OccOK P r2.rep s ∧ P.QArg w) :
    (P.Srep r1 r2).card =
      (symmDiff (P.side P.hq r1.c1).facts ((Rep.side P r2.rep).facts.image (renameAtom ρ))).card := by
  classical
  rw [Srep, card_tagged, P.side_facts_image P.hq]
  rw [card_symmDiff_hit P _ hn1 (Rep.side P r2.rep) (Rep.atom_injOn P r2.rep hr) ρ
    (Hit P (Rep.side P r2.rep) r2.Rho)]
  intro a ha t ht
  apply hit_iff P _ hc hR
  · intro s hs
    exact (Rep.isSlot_iff P r2.rep).mp ⟨a, ha, hs⟩
  · intro b hb
    rw [P.side_ids] at ht
    exact ⟨t, ht.1, hb⟩

/-- Positions of distinct atoms representing a set of atoms of a block. -/
noncomputable def pick (h : W) (C : Finset Atom) (t : W) : Prop :=
  ∃ β ∈ C, (P.al h).find? (fun s => decide (P.atm s = β)) = some t

theorem pick_spec (h : W) {C : Finset Atom} (hC : C ⊆ canonicalFacts (P.cqOf h)) :
    (P.side h (P.pick h C)).facts = C ∧ P.NoDupAt h (P.pick h C) := by
  classical
  have hids : ∀ t, t ∈ (P.side h (P.pick h C)).ids ↔ t ∈ P.al h ∧ P.pick h C t := fun t =>
    P.side_ids h _ t
  constructor
  · ext β
    rw [P.side_facts_image, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨-, β, hβ, hf⟩ := (hids t).mp ht
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      rw [this]; exact hβ
    · intro hβ
      have hm := hC hβ
      simp only [canonicalFacts, cqOf, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨s, hs, hsβ⟩ := hm
      obtain ⟨t, ht⟩ : ∃ t, (P.al h).find? (fun s => decide (P.atm s = β)) = some t := by
        rw [← Option.isSome_iff_exists, List.find?_isSome]
        exact ⟨s, hs, by simp [hsβ]⟩
      refine ⟨t, (hids t).mpr ⟨List.mem_of_find?_eq_some ht, β, hβ, ht⟩, ?_⟩
      have := List.find?_some ht
      simpa using this
  · intro t ht t' ht' he
    obtain ⟨-, β, -, hf⟩ := (hids t).mp ht
    obtain ⟨-, β', -, hf'⟩ := (hids t').mp ht'
    have e1 := List.find?_some hf
    have e2 := List.find?_some hf'
    simp only [decide_eq_true_eq] at e1 e2
    have : β = β' := by rw [← e1, ← e2]; exact he
    subst this
    rw [hf] at hf'
    exact Option.some_injective _ hf'

/-- Safety of the query, from well-formedness. -/
theorem query_safe (hw : WellFormed P.inst) :
    ∀ v ∈ (P.cqOf P.hq).answer, ∃ α ∈ (P.cqOf P.hq).body, v ∈ α.2 := hw.1.2.2.1

/-- Every answer value of the query is the value of an argument position. -/
theorem qarg_of_answer (hw : WellFormed P.inst) {t : W} (ht : t ∈ P.tl P.hq) :
    ∃ w, P.QArg w ∧ P.val w = P.val t := by
  obtain ⟨α, hα, hv⟩ := P.query_safe hw (P.val t) (List.mem_map.mpr ⟨t, ht, rfl⟩)
  simp only [cqOf, List.mem_map] at hα
  obtain ⟨s, hs, rfl⟩ := hα
  simp only [atm, List.mem_map] at hv
  obtain ⟨w, hw, he⟩ := hv
  exact ⟨w, ⟨s, hs, hw⟩, he⟩

/-- The number of atom positions of the query and of the candidate is at most the number of
positions. -/
theorem card_al_le (hP : P.Good) :
    (P.al P.hq).length + (P.al P.hc).length ≤ Fintype.card W := by
  classical
  rw [← List.toFinset_card_of_nodup (hP.al_nodup _), ← List.toFinset_card_of_nodup (hP.al_nodup _),
    ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_left]
    intro s hs hs'
    exact hP.disj s (List.mem_toFinset.mp hs) (List.mem_toFinset.mp hs')

theorem card_ids_le (h : W) (c : W → Prop) : (P.side h c).ids.card ≤ (P.al h).length := by
  classical
  have : (P.side h c).ids ⊆ (P.al h).toFinset := fun t ht => by
    rw [P.side_ids] at ht; simpa using ht.1
  exact (Finset.card_le_card this).trans (List.toFinset_card_le _)

end PD

/-! ### Queries replaced by their cores -/

theorem core_query_props {p : CQ} {C : Finset Atom} (hC : IsCoreOf p C) :
    canonicalFacts (⟨p.answer, C.toList⟩ : CQ) = C ∧
    (∀ I a, Answers p I a ↔ Answers (⟨p.answer, C.toList⟩ : CQ) I a) := by
  have hcf : canonicalFacts (⟨p.answer, C.toList⟩ : CQ) = C := by
    simp [canonicalFacts]
  obtain ⟨hsub, -, ⟨f, hf⟩, -⟩ := hC
  refine ⟨hcf, fun I a => answers_congr (f := f) (g := id) ?_ ?_ I a⟩
  · rw [hcf]; exact hf
  · rw [hcf]; exact isHom_id_of_subset hsub _

/-- A permutation sending a repetition-free list onto another one of the same length. -/
theorem exists_perm_map {l l' : List ℕ} (hl : l.Nodup) (hl' : l'.Nodup)
    (hlen : l.length = l'.length) : ∃ ρ : Equiv.Perm ℕ, l.map ρ = l' := by
  classical
  let f : ℕ → ℕ := fun v => if v ∈ l then l'.getD (l.idxOf v) 0 else 0
  have hf : ∀ (i : ℕ) (hi : i < l.length), f l[i] = l'[i]'(by omega) := by
    intro i hi
    have hidx : l.idxOf l[i] = i := by
      have := List.get_idxOf hl ⟨i, hi⟩; simpa using this
    simp only [f, if_pos (List.getElem_mem hi), hidx]
    rw [List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm ℕ, ∀ v ∈ ({v | v ∈ l} : Set ℕ), ρ v = f v := by
    apply exists_perm_extend_set (List.finite_toSet l)
    intro v hv v' hv' he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hv'
    rw [hf i hi, hf i' hi'] at he
    have := (List.Nodup.getElem_inj_iff hl').mp he
    subst this; rfl
  refine ⟨ρ, List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_⟩
  simp only [List.getElem_map]
  rw [hρ _ (List.getElem_mem _), hf]

end Mem
