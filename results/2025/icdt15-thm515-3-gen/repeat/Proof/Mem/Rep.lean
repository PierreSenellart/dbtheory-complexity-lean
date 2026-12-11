import Proof.Mem.Count

/-!
# Queries represented by relations on positions

A query is represented by relations on positions: its atoms are identified by pairs of
positions (`At`), each atom has a *template* atom of the input (`Tm`) giving its relation
symbol and its arity, its variable occurrences are triples `(a₁, a₂, b)` with `b` an argument
position of the template, an equivalence `VE` on occurrences tells which occurrences carry the
same variable, and `Ans` gives an occurrence of each answer variable.
-/

set_option linter.unusedSectionVars false

namespace Mem

open Problem

variable {W : Type}

/-- Occurrences. -/
abbrev Occ (W : Type) := W × W × W

/-- The relations representing a query. -/
structure Rep (W : Type) where
  At : W → W → Prop
  Tm : W → W → W → Prop
  VE : Occ W → Occ W → Prop
  Ans : W → Occ W → Prop

namespace Rep

variable [Fintype W] [DecidableEq W] [Inhabited W] (P : PD W) (r : Rep W)

open Classical

/-- The template of an atom. -/
noncomputable def tmpl (a : W × W) : W := if h : ∃ t, r.Tm a.1 a.2 t then h.choose else default

/-- A valid occurrence. -/
def OccOK (o : Occ W) : Prop := r.At o.1 o.2.1 ∧ o.2.2 ∈ P.args (r.tmpl (o.1, o.2.1))

/-- Annotated atom positions. -/
def Annot (t : W) : Prop := t ∈ P.al P.hq ∨ ∃ e ∈ P.pos ++ P.neg, t ∈ P.al e

/-- Two atoms are the same. -/
def SameAt (a a' : W × W) : Prop :=
  P.val (r.tmpl a) = P.val (r.tmpl a') ∧
    (P.args (r.tmpl a)).length = (P.args (r.tmpl a')).length ∧
    ∀ (j : ℕ) (h : j < (P.args (r.tmpl a)).length) (h' : j < (P.args (r.tmpl a')).length),
      r.VE (a.1, a.2, (P.args (r.tmpl a))[j]) (a'.1, a'.2, (P.args (r.tmpl a'))[j])

/-- Well-formedness of a representation. -/
structure OK : Prop where
  tm_tot : ∀ a1 a2, r.At a1 a2 → ∃ t, r.Tm a1 a2 t ∧ Annot P t
  tm_fun : ∀ a1 a2 t t', r.At a1 a2 → r.Tm a1 a2 t → r.Tm a1 a2 t' → t = t'
  ve_refl : ∀ o, OccOK P r o → r.VE o o
  ve_symm : ∀ o o', OccOK P r o → OccOK P r o' → r.VE o o' → r.VE o' o
  ve_trans : ∀ o o' o'', OccOK P r o → OccOK P r o' → OccOK P r o'' → r.VE o o' →
    r.VE o' o'' → r.VE o o''
  ans_tot : ∀ t ∈ P.tl P.hq, ∃ o, OccOK P r o ∧ r.Ans t o
  ans_ok : ∀ t ∈ P.tl P.hq, ∀ o, r.Ans t o → OccOK P r o
  ans_fun : ∀ t ∈ P.tl P.hq, ∀ o o', r.Ans t o → r.Ans t o' → r.VE o o'
  ans_nodup : ∀ t ∈ P.tl P.hq, ∀ t' ∈ P.tl P.hq, t ≠ t' → ∀ o o', r.Ans t o → r.Ans t' o' →
    ¬ r.VE o o'
  nodup : ∀ a a' : W × W, r.At a.1 a.2 → r.At a'.1 a'.2 → a ≠ a' → ¬ SameAt P r a a'

/-- Codes of occurrences. -/
noncomputable def code (o : Occ W) : ℕ := (Fintype.equivFin (Occ W) o : ℕ)

theorem code_injective : Function.Injective (code (W := W)) := by
  intro o o' h
  exact (Fintype.equivFin (Occ W)).injective (Fin.ext h)

/-- The class of an occurrence. -/
noncomputable def cls (o : Occ W) : Finset ℕ :=
  insert (code o) ((Finset.univ.filter fun o' => OccOK P r o' ∧ r.VE o o').image code)

/-- The variable of an occurrence: the least code in its class. -/
noncomputable def rvar (o : Occ W) : ℕ := (cls P r o).min' (Finset.insert_nonempty _ _)

theorem cls_eq (hr : OK P r) {o : Occ W} (ho : OccOK P r o) :
    cls P r o = (Finset.univ.filter fun o' => OccOK P r o' ∧ r.VE o o').image code := by
  apply Finset.insert_eq_of_mem
  exact Finset.mem_image.mpr ⟨o, by simp [ho, hr.ve_refl o ho], rfl⟩

theorem rvar_eq_iff (hr : OK P r) {o o' : Occ W} (ho : OccOK P r o) (ho' : OccOK P r o') :
    rvar P r o = rvar P r o' ↔ r.VE o o' := by
  have hsame : r.VE o o' → cls P r o = cls P r o' := by
    intro h
    rw [cls_eq P r hr ho, cls_eq P r hr ho']
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨o'', ⟨h1, h2⟩, rfl⟩
      exact ⟨o'', ⟨h1, hr.ve_trans _ _ _ ho' ho h1 (hr.ve_symm _ _ ho ho' h) h2⟩, rfl⟩
    · rintro ⟨o'', ⟨h1, h2⟩, rfl⟩
      exact ⟨o'', ⟨h1, hr.ve_trans _ _ _ ho ho' h1 h h2⟩, rfl⟩
  constructor
  · intro h
    have m1 := Finset.min'_mem (cls P r o) (Finset.insert_nonempty _ _)
    have m2 := Finset.min'_mem (cls P r o') (Finset.insert_nonempty _ _)
    change rvar P r o ∈ cls P r o at m1
    change rvar P r o' ∈ cls P r o' at m2
    rw [h] at m1
    rw [cls_eq P r hr ho, Finset.mem_image] at m1
    rw [cls_eq P r hr ho', Finset.mem_image] at m2
    obtain ⟨u, hu, hu'⟩ := m1
    obtain ⟨u', hu2, hu2'⟩ := m2
    have := code_injective (hu'.trans hu2'.symm)
    subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hu2
    exact hr.ve_trans _ _ _ ho hu.1 ho' hu.2 (hr.ve_symm _ _ ho' hu.1 hu2.2)
  · intro h; simp only [rvar, hsame h]

/-- The answer occurrence of a tuple position. -/
noncomputable def ansOcc (t : W) : Occ W :=
  if h : ∃ o, OccOK P r o ∧ r.Ans t o then h.choose else default

theorem ansOcc_spec (hr : OK P r) {t : W} (ht : t ∈ P.tl P.hq) :
    OccOK P r (ansOcc P r t) ∧ r.Ans t (ansOcc P r t) := by
  have h := hr.ans_tot t ht
  simp only [ansOcc, dif_pos h]
  exact h.choose_spec

/-- The side of a representation. -/
noncomputable def side : Side (W × W) (Occ W) where
  ids := Finset.univ.filter fun a => r.At a.1 a.2
  symv a := P.val (r.tmpl a)
  slots a := (P.args (r.tmpl a)).map fun b => (a.1, a.2, b)
  ans := (P.tl P.hq).map (ansOcc P r)
  var := rvar P r

/-- The query of a representation. -/
noncomputable def cq : CQ := ⟨(side P r).tuple, (side P r).facts.toList⟩

theorem cf_cq : canonicalFacts (cq P r) = (side P r).facts := by
  simp [cq, canonicalFacts]

theorem isSlot_iff {o : Occ W} : (side P r).IsSlot o ↔ OccOK P r o := by
  constructor
  · rintro ⟨a, ha, ho⟩
    simp only [side, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map] at ha ho
    obtain ⟨b, hb, rfl⟩ := ho
    exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(o.1, o.2.1), by simp [side, h1], by
      simp only [side, List.mem_map]; exact ⟨o.2.2, h2, rfl⟩⟩

theorem rel_ok (hr : OK P r) {o : Occ W} (ho : (side P r).Rel o) : OccOK P r o := by
  rcases ho with ho | ho
  · exact (isSlot_iff P r).mp ho
  · simp only [side, List.mem_map] at ho
    obtain ⟨t, ht, rfl⟩ := ho
    exact (ansOcc_spec P r hr ht).1

end Rep

end Mem
