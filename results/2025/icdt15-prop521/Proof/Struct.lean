import Proof.Transfer
import Proof.Reading

/-!
# The yes-instances, read on the elements of a well-formed structure
-/

set_option linter.unusedSectionVars false

open FirstOrder Language Structure Spec Problem

namespace Proof

section Struct

variable {A : Type} [Spec.L.Structure A] [Fintype A]
  [∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A), Decidable (RelMap R x)]

/-- Structural consistency of arities: atoms with the same relation symbol have the same
number of arguments. -/
def ConsS (A : Type) [Spec.L.Structure A] : Prop :=
  ∀ a b r : A, AtomRel a r → AtomRel b r → ∀ j, (∃ v, Arg a j v) ↔ (∃ w, Arg b j w)

/-- Structural safety: every head variable occurs in an atom. -/
def SafeS (P : A → Prop) (H : A → A → Prop) : Prop :=
  ∀ j v, H j v → ∃ a j', P a ∧ Arg a j' v

/-- Structural equality of the arities of the two queries. -/
def ArityS (A : Type) [Spec.L.Structure A] : Prop :=
  ∀ j : A, (∃ v, HeadL j v) ↔ (∃ w, HeadR j w)

/-- Structural well-formedness of the input queries. -/
def WFF (A : Type) [Spec.L.Structure A] : Prop :=
  ConsS A ∧ SafeS (fun a : A => AtomL a) (fun j v => HeadL j v) ∧
    SafeS (fun a : A => AtomR a) (fun j v => HeadR j v) ∧ ArityS A

variable [Nonempty A]

/-- The body of a query on the elements: pairs (relation symbol, arguments). -/
noncomputable def bodyS (P : A → Prop) : Set (A × List A) :=
  {p | ∃ a, P a ∧ p = (relE a, elist fun j v => Arg a j v)}

theorem atom_of_atomRel (hwf : WF A) {a r : A} (h : AtomRel a r) : AtomL a ∨ AtomR a :=
  (hwf.2.2.2.2.2.1.1 a r h).1

theorem isRel_relE (hwf : WF A) {a : A} (ha : AtomL a ∨ AtomR a) : IsRel (relE a) :=
  (hwf.2.2.2.2.2.1.1 a _ (relE_spec hwf.2.2.2.2.2.1 ha)).2

theorem relE_eq_iff (hwf : WF A) {a b : A} (ha : AtomL a ∨ AtomR a) (hb : AtomL b ∨ AtomR b) :
    (∃ r, AtomRel a r ∧ AtomRel b r) ↔ relE a = relE b := by
  have hw := hwf.2.2.2.2.2.1
  constructor
  · rintro ⟨r, h1, h2⟩
    rw [← eq_relE hw h1, ← eq_relE hw h2]
  · intro h
    exact ⟨relE a, relE_spec hw ha, by rw [h]; exact relE_spec hw hb⟩

theorem listHL (hwf : WF A) : IsList (fun j v : A => HeadL j v) := isList_of_wfList hwf.2.2.2.1
theorem listHR (hwf : WF A) : IsList (fun j v : A => HeadR j v) :=
  isList_of_wfList hwf.2.2.2.2.1
theorem listArg (hwf : WF A) (a : A) : IsList (fun j v : A => Arg a j v) :=
  isList_arg hwf.2.2.2.2.2.2.1 a

theorem nameOf_injOn_var (hwf : WF A) : Set.InjOn (nameOf (A := A)) {x | IsVar x} :=
  fun _ hx _ hy h => nameOf_inj_var hwf hx hy h

/-! ### Well-formedness of the read instance -/

section WellFormed

variable (hwf : WF A) {i : Instance} (hr : Reads A i)
include hwf hr

theorem mem_body_iff {α : Atom} : α ∈ i.q.body ↔ ∃ a : A, AtomL a ∧
    α = ⟨nameOf (relE a), (elist fun j v => Arg a j v).map nameOf⟩ := by
  rw [hr.2.2.1]
  refine exists_congr fun a => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ readAtom_eq hwf (Or.inl h1)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ readAtom_eq hwf (Or.inl h1)⟩⟩

theorem mem_body'_iff {α : Atom} : α ∈ i.q'.body ↔ ∃ a : A, AtomR a ∧
    α = ⟨nameOf (relE a), (elist fun j v => Arg a j v).map nameOf⟩ := by
  rw [hr.2.2.2.1]
  refine exists_congr fun a => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ readAtom_eq hwf (Or.inr h1)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ readAtom_eq hwf (Or.inr h1)⟩⟩

theorem head_eq : i.q.head = (elist fun j v : A => HeadL j v).map nameOf :=
  hr.1.trans (readList_eq hwf.2.1 (listHL hwf))

theorem head'_eq : i.q'.head = (elist fun j v : A => HeadR j v).map nameOf :=
  hr.2.1.trans (readList_eq hwf.2.1 (listHR hwf))

theorem mem_atomsOf_iff {α : Atom} : α ∈ atomsOf i.q i.q' ↔ ∃ a : A, (AtomL a ∨ AtomR a) ∧
    α = ⟨nameOf (relE a), (elist fun j v => Arg a j v).map nameOf⟩ := by
  rw [atomsOf, List.mem_append, mem_body_iff hwf hr, mem_body'_iff hwf hr]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

theorem consistent_iff : ConsistentArities i.q i.q' ↔ ConsS A := by
  have hw := hwf.2.2.2.2.2.1
  constructor
  · intro H a b r ha hb
    have hra := atom_of_atomRel hwf ha
    have hrb := atom_of_atomRel hwf hb
    have := H _ ((mem_atomsOf_iff hwf hr).2 ⟨a, hra, rfl⟩) _
      ((mem_atomsOf_iff hwf hr).2 ⟨b, hrb, rfl⟩)
      (by simp only; rw [← eq_relE hw ha, ← eq_relE hw hb])
    simp only [List.length_map, length_elist hwf.2.1 (listArg hwf a),
      length_elist hwf.2.1 (listArg hwf b)] at this
    exact (listLen_eq_iff hwf.2.1 (listArg hwf a) (listArg hwf b)).1 this
  · intro H α hα β hβ hrel
    obtain ⟨a, ha, rfl⟩ := (mem_atomsOf_iff hwf hr).1 hα
    obtain ⟨b, hb, rfl⟩ := (mem_atomsOf_iff hwf hr).1 hβ
    simp only at hrel ⊢
    have hab := nameOf_inj_rel hwf (isRel_relE hwf ha) (isRel_relE hwf hb) hrel
    simp only [List.length_map, length_elist hwf.2.1 (listArg hwf a),
      length_elist hwf.2.1 (listArg hwf b)]
    refine (listLen_eq_iff hwf.2.1 (listArg hwf a) (listArg hwf b)).2 ?_
    exact H a b (relE a) (relE_spec hw ha) (hab ▸ relE_spec hw hb)

theorem safe_iff_aux {P : A → Prop} {H : A → A → Prop} [DecidableRel H] (hH : IsList H)
    {q : CQ} (hhead : q.head = (elist H).map nameOf)
    (hbody : ∀ α, α ∈ q.body ↔ ∃ a : A, P a ∧
      α = ⟨nameOf (relE a), (elist fun j v => Arg a j v).map nameOf⟩) :
    q.Safe ↔ SafeS P H := by
  constructor
  · intro hs j v hv
    have hx : nameOf v ∈ q.head := by
      rw [hhead]
      exact List.mem_map_of_mem ((mem_elist hwf.2.1 hH).2 ⟨j, hv⟩)
    obtain ⟨α, hα, hxα⟩ := hs _ hx
    obtain ⟨a, ha, rfl⟩ := (hbody α).1 hα
    obtain ⟨w, hw, hwv⟩ := List.mem_map.1 hxα
    have hwvar := isVar_of_mem_elist hwf.2.1 (listArg hwf a) hw
    rw [nameOf_inj_var hwf hwvar (hH.dom j v hv).2 hwv] at hw
    obtain ⟨j', hj'⟩ := (mem_elist hwf.2.1 (listArg hwf a)).1 hw
    exact ⟨a, j', ha, hj'⟩
  · intro hs x hx
    rw [hhead] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj⟩ := (mem_elist hwf.2.1 hH).1 hv
    obtain ⟨a, j', ha, harg⟩ := hs j v hj
    exact ⟨_, (hbody _).2 ⟨a, ha, rfl⟩,
      List.mem_map_of_mem ((mem_elist hwf.2.1 (listArg hwf a)).2 ⟨j', harg⟩)⟩

theorem wellFormed_iff : WellFormed i.q i.q' ↔ WFF A := by
  unfold WellFormed WFF
  rw [consistent_iff hwf hr,
    safe_iff_aux hwf hr (listHL hwf) (head_eq hwf hr) (fun α => mem_body_iff hwf hr),
    safe_iff_aux hwf hr (listHR hwf) (head'_eq hwf hr) (fun α => mem_body'_iff hwf hr)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [CQ.arity, CQ.arity, head_eq hwf hr, head'_eq hwf hr, List.length_map, List.length_map,
    length_elist hwf.2.1 (listHL hwf), length_elist hwf.2.1 (listHR hwf)]
  exact listLen_eq_iff hwf.2.1 (listHL hwf) (listHR hwf)

end WellFormed

/-! ### From names to elements -/

theorem bodySet_eq {P : A → Prop} {q : CQ}
    (hbody : ∀ α, α ∈ q.body ↔ ∃ a : A, P a ∧
      α = ⟨nameOf (relE a), (elist fun j v => Arg a j v).map nameOf⟩) :
    bodySet q = renBody nameOf nameOf (bodyS P) := by
  ext p
  simp only [bodySet, renBody, bodyS, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hbody α).1 hα
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, (hbody _).2 ⟨a, ha, rfl⟩, rfl⟩

theorem vars_of_rvars (hwf : WF A) {P : A → Prop} {H : A → A → Prop} [DecidableRel H]
    (hH : IsList H) {x : A} (hx : x ∈ rvars (bodyS P) (elist H)) : IsVar x := by
  rcases hx with ⟨β, ⟨a, -, rfl⟩, hx⟩ | hx
  · exact isVar_of_mem_elist hwf.2.1 (listArg hwf a) hx
  · exact isVar_of_mem_elist hwf.2.1 hH hx

theorem safeA_of_safeS (hwf : WF A) {P : A → Prop} {H : A → A → Prop} [DecidableRel H]
    (hH : IsList H) (hs : SafeS P H) : SafeA (bodyS P) (elist H) := by
  intro x hx
  obtain ⟨j, hj⟩ := (mem_elist hwf.2.1 hH).1 hx
  obtain ⟨a, j', ha, harg⟩ := hs j x hj
  exact ⟨_, ⟨a, ha, rfl⟩, (mem_elist hwf.2.1 (listArg hwf a)).2 ⟨j', harg⟩⟩

theorem c1_struct_iff (hwf : WF A) {PL PR : A → Prop} {HL HR : A → A → Prop}
    [DecidableRel HL] [DecidableRel HR] (hHL : IsList HL) (hHR : IsList HR)
    (hPL : ∀ a, PL a → AtomL a ∨ AtomR a) (hPR : ∀ a, PR a → AtomL a ∨ AtomR a)
    (hsafe : SafeS PL HL) (k : ℕ) :
    C1 ℕ (renBody nameOf nameOf (bodyS PL)) (renBody nameOf nameOf (bodyS PR))
        ((elist HL).map nameOf) ((elist HR).map nameOf) k ↔
      C1 A (bodyS PL) (bodyS PR) (elist HL) (elist HR) k := by
  rw [c1_rename]
  · constructor
    · refine c1_values (safeA_of_safeS hwf hHL hsafe) (fun x => (Fintype.equivFin A x).val) ?_
      intro x _ y _ h
      exact (Fintype.equivFin A).injective (Fin.ext h)
    · exact c1_values (safeA_of_safeS hwf hHL hsafe) (fun x : A => x) (fun _ _ _ _ h => h)
  · intro x hx y hy h
    refine nameOf_inj_var hwf ?_ ?_ h
    · rcases hx with hx | hx
      · exact vars_of_rvars hwf hHL hx
      · exact vars_of_rvars hwf hHR hx
    · rcases hy with hy | hy
      · exact vars_of_rvars hwf hHL hy
      · exact vars_of_rvars hwf hHR hy
  · have hrel : ∀ {P : A → Prop}, (∀ a, P a → AtomL a ∨ AtomR a) → ∀ x ∈ brels (bodyS P),
        IsRel x := by
      rintro P hP _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact isRel_relE hwf (hP a ha)
    intro x hx y hy h
    refine nameOf_inj_rel hwf ?_ ?_ h
    · rcases hx with hx | hx
      · exact hrel hPL x hx
      · exact hrel hPR x hx
    · rcases hy with hy | hy
      · exact hrel hPL y hy
      · exact hrel hPR y hy

/-- **The yes-instances on the elements of a well-formed structure.** -/
theorem isYes_iff_struct (hwf : WF A) {i : Instance} (hr : Reads A i) :
    IsYes i ↔ WFF A ∧
      C1 A (bodyS fun a => AtomL a) (bodyS fun a => AtomR a)
        (elist fun j v : A => HeadL j v) (elist fun j v : A => HeadR j v) (numUnits A) ∧
      C1 A (bodyS fun a => AtomR a) (bodyS fun a => AtomL a)
        (elist fun j v : A => HeadR j v) (elist fun j v : A => HeadL j v) (numUnits A) := by
  rw [isYes_iff, wellFormed_iff hwf hr, bodySet_eq (fun α => mem_body_iff hwf hr (α := α)),
    bodySet_eq (fun α => mem_body'_iff hwf hr (α := α)), head_eq hwf hr, head'_eq hwf hr, ← hr.2.2.2.2]
  constructor
  · rintro ⟨hw, h1, h2⟩
    exact ⟨hw, (c1_struct_iff hwf (listHL hwf) (listHR hwf) (fun a h => Or.inl h)
      (fun a h => Or.inr h) hw.2.1 _).1 h1, (c1_struct_iff hwf (listHR hwf) (listHL hwf)
      (fun a h => Or.inr h) (fun a h => Or.inl h) hw.2.2.1 _).1 h2⟩
  · rintro ⟨hw, h1, h2⟩
    exact ⟨hw, (c1_struct_iff hwf (listHL hwf) (listHR hwf) (fun a h => Or.inl h)
      (fun a h => Or.inr h) hw.2.1 _).2 h1, (c1_struct_iff hwf (listHR hwf) (listHL hwf)
      (fun a h => Or.inr h) (fun a h => Or.inl h) hw.2.2.1 _).2 h2⟩

end Struct

end Proof
