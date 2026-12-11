import Proof.Mem.Rep2

/-!
# Every small query of the language has a representation
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type}

namespace Rep

variable [Fintype W] [DecidableEq W] [Inhabited W] (P : PD W)

open Classical

theorem exists_rep (hP : P.Good) (p : CQ)
    (h_len : p.answer.length = (P.tl P.hq).length) (h_nodup : p.answer.Nodup)
    (h_safe : ∀ v ∈ p.answer, v ∈ adom (canonicalFacts p))
    (h_schema : ∀ α ∈ canonicalFacts p, ∃ t, Annot P t ∧ P.val t = α.1 ∧
      (P.args t).length = α.2.length)
    (h_card : (canonicalFacts p).card ≤ Fintype.card (W × W)) :
    ∃ (r : Rep W) (σ : Equiv.Perm ℕ), OK P r ∧
      (side P r).facts = (canonicalFacts p).image (renameAtom σ) ∧
      (side P r).tuple = p.answer.map σ := by
  set C := canonicalFacts p with hC
  set L := C.toList with hL
  have hLnd : L.Nodup := Finset.nodup_toList C
  have hLlen : L.length = C.card := Finset.length_toList C
  obtain ⟨emb⟩ : Nonempty (Fin L.length ↪ W × W) :=
    Function.Embedding.nonempty_of_card_le (by simpa [hLlen] using h_card)
  -- templates
  let tm : Atom → W := fun α => if h : α ∈ C then (h_schema α h).choose else default
  have htm : ∀ α ∈ C, Annot P (tm α) ∧ P.val (tm α) = α.1 ∧ (P.args (tm α)).length = α.2.length :=
    fun α h => by simp only [tm, dif_pos h]; exact (h_schema α h).choose_spec
  -- the atom of an identifier
  let ofId : W × W → Atom := fun a => if h : ∃ k, emb k = a then L[h.choose] else (0, [])
  have hofId : ∀ k, ofId (emb k) = L[k] := by
    intro k
    have hex : ∃ k', emb k' = emb k := ⟨k, rfl⟩
    simp only [ofId, dif_pos hex]
    exact congrArg (fun i : Fin L.length => L[i]) (emb.injective hex.choose_spec)
  have hmemL : ∀ k : Fin L.length, L[k] ∈ C := fun k =>
    Finset.mem_toList.mp (List.getElem_mem k.isLt)
  let V : Occ W → Prop := fun o => (∃ k, emb k = (o.1, o.2.1)) ∧ o.2.2 ∈ P.args (tm (ofId (o.1, o.2.1)))
  let ov : Occ W → ℕ := fun o => (ofId (o.1, o.2.1)).2.getD (P.aIdx o.2.2) 0
  let r : Rep W :=
    { At := fun a1 a2 => ∃ k, emb k = (a1, a2)
      Tm := fun a1 a2 t => (∃ k, emb k = (a1, a2)) ∧ t = tm (ofId (a1, a2))
      VE := fun o o' => V o ∧ V o' ∧ ov o = ov o'
      Ans := fun t o => V o ∧ ov o = p.answer.getD (P.tIdx t) 0 }
  have htmpl : ∀ a : W × W, r.At a.1 a.2 → r.tmpl a = tm (ofId a) := by
    intro a ha
    have hex : ∃ t, r.Tm a.1 a.2 t := ⟨_, ha, rfl⟩
    simp only [tmpl, dif_pos hex]
    exact hex.choose_spec.2
  have hOcc : ∀ o, OccOK P r o ↔ V o := by
    intro o
    constructor
    · rintro ⟨h1, h2⟩; rw [htmpl _ h1] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [htmpl _ h1]; exact h2⟩
  -- an occurrence of a value of an atom
  have hocc : ∀ (k : Fin L.length) (j : ℕ) (hj : j < L[k].2.length),
      ∃ o, V o ∧ ov o = L[k].2[j] ∧ (o.1, o.2.1) = emb k := by
    intro k j hj
    have hl := (htm _ (hmemL k)).2.2
    rw [← hofId k] at hl
    refine ⟨((emb k).1, (emb k).2, (P.args (tm (ofId (emb k))))[j]'(by rw [hl, hofId]; exact hj)),
      ⟨⟨k, rfl⟩, List.getElem_mem _⟩, ?_, rfl⟩
    simp only [ov, hP.aIdx_get]
    rw [hofId, List.getD_eq_getElem _ _ hj]
  have hadom : ∀ v ∈ adom C, ∃ o, V o ∧ ov o = v := by
    rintro v ⟨α, hα, hv⟩
    have : α ∈ L := by rw [hL, Finset.mem_toList]; exact hα
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem this
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨o, h1, h2, -⟩ := hocc ⟨k, hk⟩ j hj
    exact ⟨o, h1, h2⟩
  have hr : OK P r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro a1 a2 ⟨k, hk⟩
      refine ⟨_, ⟨⟨k, hk⟩, rfl⟩, ?_⟩
      rw [← hk, hofId]; exact (htm _ (hmemL k)).1
    · rintro a1 a2 t t' - ⟨-, rfl⟩ ⟨-, rfl⟩; rfl
    · intro o ho; rw [hOcc] at ho; exact ⟨ho, ho, rfl⟩
    · rintro o o' - - ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩
    · rintro o o' o'' - - - ⟨h1, -, h3⟩ ⟨-, h2, h4⟩; exact ⟨h1, h2, h3.trans h4⟩
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hv : p.answer[i]'(by omega) ∈ adom C := h_safe _ (List.getElem_mem _)
      obtain ⟨o, ho, hov⟩ := hadom _ hv
      refine ⟨o, (hOcc o).mpr ho, ho, ?_⟩
      rw [hov, hP.tIdx_get, List.getD_eq_getElem _ _ (by omega)]
    · rintro t - o ⟨ho, -⟩; exact (hOcc o).mpr ho
    · rintro t - o o' ⟨h1, h2⟩ ⟨h1', h2'⟩; exact ⟨h1, h1', h2.trans h2'.symm⟩
    · rintro t ht t' ht' hne o o' ⟨h1, h2⟩ ⟨h1', h2'⟩ ⟨-, -, he⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem ht'
      rw [hP.tIdx_get, List.getD_eq_getElem _ _ (by omega)] at h2
      rw [hP.tIdx_get, List.getD_eq_getElem _ _ (by omega)] at h2'
      have hii : i = i' := by
        have := h2.symm.trans (he.trans h2')
        exact (List.Nodup.getElem_inj_iff h_nodup).mp this
      subst hii
      exact hne rfl
    · rintro a a' ha ha' hne ⟨h1, h2, h3⟩
      obtain ⟨k, hk⟩ := ha
      obtain ⟨k', hk'⟩ := ha'
      have e1 : r.tmpl a = tm L[k] := by rw [htmpl a ⟨k, hk⟩, ← hofId, hk]
      have e2 : r.tmpl a' = tm L[k'] := by rw [htmpl a' ⟨k', hk'⟩, ← hofId, hk']
      have hL1 := htm _ (hmemL k)
      have hL2 := htm _ (hmemL k')
      have heq : L[k] = L[k'] := by
        apply Prod.ext
        · rw [← hL1.2.1, ← hL2.2.1, ← e1, ← e2]; exact h1
        · apply List.ext_getElem
          · rw [← hL1.2.2, ← hL2.2.2, ← e1, ← e2]; exact h2
          · intro j hj hj'
            have hj1 : j < (P.args (r.tmpl a)).length := by rw [e1, hL1.2.2]; exact hj
            have hj2 : j < (P.args (r.tmpl a')).length := by rw [e2, hL2.2.2]; exact hj'
            have := (h3 j hj1 hj2).2.2
            simp only [ov] at this
            rw [hP.aIdx_get, hP.aIdx_get] at this
            rw [← (hk : emb k = a), ← (hk' : emb k' = a'), hofId, hofId,
              List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at this
            exact this
      have : k = k' := Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp heq)
      subst this
      exact hne (hk.symm.trans hk')
  -- the renaming of values to variables of the representation
  let σ0 : ℕ → ℕ := fun v => if h : ∃ o, V o ∧ ov o = v then rvar P r h.choose else 0
  have hσ0 : ∀ o, V o → σ0 (ov o) = rvar P r o := by
    intro o ho
    have hex : ∃ o', V o' ∧ ov o' = ov o := ⟨o, ho, rfl⟩
    simp only [σ0, dif_pos hex]
    rw [rvar_eq_iff P r hr ((hOcc _).mpr hex.choose_spec.1) ((hOcc _).mpr ho)]
    exact ⟨hex.choose_spec.1, ho, hex.choose_spec.2⟩
  have hinj : Set.InjOn σ0 (adom C) := by
    intro v hv v' hv' he
    obtain ⟨o, ho, rfl⟩ := hadom v hv
    obtain ⟨o', ho', rfl⟩ := hadom v' hv'
    rw [hσ0 o ho, hσ0 o' ho', rvar_eq_iff P r hr ((hOcc _).mpr ho) ((hOcc _).mpr ho')] at he
    exact he.2.2
  obtain ⟨σ, hσ⟩ := exists_perm_extend_set (adom_finite C) σ0 hinj
  -- the atom of an identifier, renamed
  have hatom : ∀ k : Fin L.length, (side P r).atom (emb k) = renameAtom σ L[k] := by
    intro k
    have hA : r.At (emb k).1 (emb k).2 := ⟨k, rfl⟩
    have e1 : r.tmpl (emb k) = tm L[k] := by rw [htmpl _ hA, hofId]
    have hL1 := htm _ (hmemL k)
    simp only [Side.atom, side, renameAtom, Prod.mk.injEq, List.map_map]
    refine ⟨by rw [e1, hL1.2.1], ?_⟩
    apply List.ext_getElem (by simp only [List.length_map, e1]; exact hL1.2.2)
    intro j hj hj'
    simp only [List.length_map] at hj hj'
    simp only [List.getElem_map, Function.comp_apply]
    have hv : L[k].2[j] ∈ adom C := ⟨L[k], hmemL k, List.getElem_mem _⟩
    rw [hσ _ hv]
    have ho : V ((emb k).1, (emb k).2, (P.args (r.tmpl (emb k)))[j]) :=
      ⟨⟨k, rfl⟩, by rw [← htmpl _ hA]; exact List.getElem_mem _⟩
    rw [← hσ0 _ ho]
    congr 1
    simp only [ov, hP.aIdx_get, hofId]
    rw [List.getD_eq_getElem _ _ hj']
  refine ⟨r, σ, hr, ?_, ?_⟩
  · ext β
    rw [Side.mem_facts, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simp only [side, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨k, hk⟩ := ha
      have : a = emb k := hk.symm
      subst this
      exact ⟨L[k], hmemL k, (hatom k).symm⟩
    · rintro ⟨α, hα, rfl⟩
      have : α ∈ L := by rw [hL, Finset.mem_toList]; exact hα
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem this
      exact ⟨emb ⟨k, hk⟩, by simp [side, r], hatom ⟨k, hk⟩⟩
  · simp only [Side.tuple, side, List.map_map]
    apply List.ext_getElem (by simp [h_len])
    intro i hi hi'
    simp only [List.length_map] at hi hi'
    simp only [List.getElem_map, Function.comp_apply]
    have ht : (P.tl P.hq)[i] ∈ P.tl P.hq := List.getElem_mem _
    obtain ⟨ho, hans⟩ := ansOcc_spec P r hr ht
    have hv : p.answer[i] ∈ adom C := h_safe _ (List.getElem_mem _)
    rw [hσ _ hv]
    have hov := hans.2
    rw [hP.tIdx_get, List.getD_eq_getElem _ _ hi'] at hov
    rw [← hov, hσ0 _ hans.1]

end Rep

end Mem
