import Proof.Mem.Rep

/-!
# Represented queries: language, distinct atoms, and existence of representations
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type}

namespace PD

variable (P : PD W)

theorem tl_nodup (hP : P.Good) (h : W) : (P.tl h).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have := hP.tIdx_get h i i.2
  rw [show (P.tl h)[(i : ℕ)] = (P.tl h).get i from rfl, hij] at this
  have h2 := hP.tIdx_get h j j.2
  exact Fin.ext (this.symm.trans h2)

theorem args_nodup (hP : P.Good) (s : W) : (P.args s).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have := hP.aIdx_get s i i.2
  rw [show (P.args s)[(i : ℕ)] = (P.args s).get i from rfl, hij] at this
  have h2 := hP.aIdx_get s j j.2
  exact Fin.ext (this.symm.trans h2)

theorem mem_annotated {β : Atom} : β ∈ annotatedAtoms P.inst ↔
    ∃ t, Rep.Annot P t ∧ P.atm t = β := by
  have : β ∈ annotatedAtoms P.inst ↔ (∃ t ∈ P.al P.hq, P.atm t = β) ∨
      (∃ e ∈ P.pos, ∃ t ∈ P.al e, P.atm t = β) ∨ (∃ e ∈ P.neg, ∃ t ∈ P.al e, P.atm t = β) := by
    constructor
    · intro h
      by_contra hn
      simp only [not_or, not_exists, not_and] at hn
      revert h
      simp only [annotatedAtoms, PD.inst, PD.cqOf, PD.exOf, List.mem_append, List.mem_map,
        List.mem_flatten, imp_false]
      simp only [not_or, not_exists, not_and]
      refine ⟨⟨fun t ht h => hn.1 t ht h, ?_⟩, ?_⟩
      · rintro l ⟨a, ⟨e, he, rfl⟩, rfl⟩ hβ
        simp only [List.mem_map] at hβ
        obtain ⟨t, ht, rfl⟩ := hβ
        exact hn.2.1 e he t ht rfl
      · rintro l ⟨a, ⟨e, he, rfl⟩, rfl⟩ hβ
        simp only [List.mem_map] at hβ
        obtain ⟨t, ht, rfl⟩ := hβ
        exact hn.2.2 e he t ht rfl
    · simp only [annotatedAtoms, PD.inst, PD.cqOf, PD.exOf, List.mem_append, List.mem_map,
        List.mem_flatten]
      rintro (⟨t, ht, rfl⟩ | ⟨e, he, t, ht, rfl⟩ | ⟨e, he, t, ht, rfl⟩)
      · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inl (Or.inr ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, List.mem_map.mpr ⟨t, ht, rfl⟩⟩)
      · exact Or.inr ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
  rw [this]
  simp only [Rep.Annot, List.mem_append]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨e, he, t, ht, rfl⟩ | ⟨e, he, t, ht, rfl⟩)
    · exact ⟨t, Or.inl ht, rfl⟩
    · exact ⟨t, Or.inr ⟨e, Or.inl he, ht⟩, rfl⟩
    · exact ⟨t, Or.inr ⟨e, Or.inr he, ht⟩, rfl⟩
  · rintro ⟨t, (ht | ⟨e, (he | he), ht⟩), rfl⟩
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨e, he, t, ht, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, he, t, ht, rfl⟩)

theorem mem_schema {n k : ℕ} : (n, k) ∈ schema P.inst ↔
    ∃ t, Rep.Annot P t ∧ P.val t = n ∧ (P.args t).length = k := by
  simp only [schema, List.mem_map, mem_annotated]
  constructor
  · rintro ⟨β, ⟨t, ht, rfl⟩, he⟩
    simp only [atm, Prod.mk.injEq, List.length_map] at he
    exact ⟨t, ht, he.1, he.2⟩
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨P.atm t, ⟨t, ht, rfl⟩, by simp [atm, h1, h2]⟩

end PD

namespace Rep

variable [Fintype W] [DecidableEq W] [Inhabited W] (P : PD W) (r : Rep W)

open Classical

theorem tmpl_spec (hr : OK P r) {a : W × W} (ha : r.At a.1 a.2) :
    r.Tm a.1 a.2 (r.tmpl a) ∧ Annot P (r.tmpl a) := by
  obtain ⟨t, ht, hann⟩ := hr.tm_tot a.1 a.2 ha
  have hex : ∃ t, r.Tm a.1 a.2 t := ⟨t, ht⟩
  have h1 : r.Tm a.1 a.2 (r.tmpl a) := by simp only [tmpl, dif_pos hex]; exact hex.choose_spec
  refine ⟨h1, ?_⟩
  rw [hr.tm_fun _ _ _ _ ha h1 ht]; exact hann

/-- The atoms of a well-formed representation are distinct. -/
theorem atom_injOn (hr : OK P r) : Set.InjOn (side P r).atom (side P r).ids := by
  intro a ha a' ha' he
  simp only [side, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha ha'
  by_contra hne
  apply hr.nodup a a' ha ha' hne
  simp only [Side.atom, side, Prod.mk.injEq, List.map_map] at he
  have hl : (P.args (r.tmpl a)).length = (P.args (r.tmpl a')).length := by
    have := congrArg List.length he.2; simpa using this
  refine ⟨he.1, hl, fun j h h' => ?_⟩
  have := congrArg (fun l => l[j]?) he.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
    Option.map_some, Option.some.injEq, Function.comp_apply] at this
  exact (rvar_eq_iff P r hr ⟨ha, List.getElem_mem h⟩ ⟨ha', List.getElem_mem h'⟩).mp this

/-- The query of a well-formed representation is in the language. -/
theorem inL_cq (hP : P.Good) (hr : OK P r) : InLanguage P.inst (cq P r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cq, Side.tuple, side, PD.inst, PD.cqOf]
  · simp only [cq, Side.tuple, side, List.map_map]
    refine List.Nodup.map_on ?_ (P.tl_nodup hP _)
    intro t ht t' ht' he
    by_contra hne
    obtain ⟨h1, h2⟩ := ansOcc_spec P r hr ht
    obtain ⟨h1', h2'⟩ := ansOcc_spec P r hr ht'
    exact hr.ans_nodup t ht t' ht' hne _ _ h2 h2' ((rvar_eq_iff P r hr h1 h1').mp he)
  · intro v hv
    simp only [cq, Side.tuple, side, List.map_map, List.mem_map, Function.comp_apply] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    obtain ⟨⟨hA, hb⟩, -⟩ := ansOcc_spec P r hr ht
    refine ⟨(side P r).atom ((ansOcc P r t).1, (ansOcc P r t).2.1), ?_, ?_⟩
    · simp only [cq, Finset.mem_toList]
      exact (Side.mem_facts _).mpr ⟨_, by simp [side, hA], rfl⟩
    · simp only [Side.atom, side, List.map_map, List.mem_map, Function.comp_apply]
      exact ⟨_, hb, rfl⟩
  · intro α hα
    simp only [cq, Finset.mem_toList] at hα
    obtain ⟨a, ha, rfl⟩ := (Side.mem_facts _).mp hα
    simp only [side, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [P.mem_schema]
    exact ⟨_, (tmpl_spec P r hr ha).2, rfl, by simp [Side.atom, side]⟩

end Rep

end Mem
