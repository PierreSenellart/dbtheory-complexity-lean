import Proof.Gadget
import Proof.Walks

/-! # From a vertex cover to a contingency set -/

namespace PropProof

open Problem (Letter)
open Classical

section

variable {A : Type} (Adj : A → A → Prop)

/-- The facts removed from a gadget whose tail vertex is in the cover. -/
def At : Fin 4 → Tag × Letter × Tag :=
  ![(.n4, .x, .n1), (.n8, .c, .n7), (.n12, .x, .n9), (.n15, .b, .n16)]

/-- The facts removed from a gadget whose tail vertex is not in the cover. -/
def Bt : Fin 4 → Tag × Letter × Tag :=
  ![(.n1, .b, .n2), (.n1, .d, .n3), (.n9, .d, .n10), (.n13, .a, .n12)]

/-- The contingency set built from a vertex cover `C`. -/
noncomputable def Sol (C : A → Prop) : Set (Spec.Edge (Node A)) :=
  vfact '' {v | C v} ∪
    (fun e : (A × A) × Fin 4 => gf (if C e.1.1 then At e.2 else Bt e.2) e.1.1 e.1.2) '' EF Adj

/-- Membership in `Sol`, in coordinates. -/
def SolP (C : A → Prop) (t1 : Tag) (p : Fin 2 → A) (l : Letter) (t2 : Tag)
    (q : Fin 2 → A) : Prop :=
  ((t1 = .s ∧ l = .a ∧ t2 = .t) ∧ p 0 = p 1 ∧ q 0 = p 0 ∧ q 1 = p 0 ∧ C (p 0)) ∨
  (E Adj (p 0) (p 1) ∧ q 0 = p 0 ∧ q 1 = p 1 ∧
    ((C (p 0) ∧ (t1, l, t2) ∈ [(.n4, .x, .n1), (.n8, .c, .n7), (.n12, .x, .n9),
        (.n15, .b, .n16)]) ∨
     (¬C (p 0) ∧ (t1, l, t2) ∈ [(.n1, .b, .n2), (.n1, .d, .n3), (.n9, .d, .n10),
        (.n13, .a, .n12)])))

theorem fin2_ext {p : Fin 2 → A} : p = ![p 0, p 1] := by
  funext i; fin_cases i <;> rfl

theorem mem_sol_of (C : A → Prop) {t1 t2 : Tag} {l : Letter} {p q : Fin 2 → A}
    (h : SolP Adj C t1 p l t2 q) : ((t1, p), l, (t2, q)) ∈ Sol Adj C := by
  rcases h with ⟨⟨rfl, rfl, rfl⟩, h1, h2, h3, hc⟩ | ⟨hE, h2, h3, hAB⟩
  · refine Or.inl ⟨p 0, hc, ?_⟩
    simp only [vfact, Prod.mk.injEq, true_and]
    constructor
    · funext i; fin_cases i <;> simp [h1]
    · funext i; fin_cases i <;> simp [h2, h3]
  · have hp : ![p 0, p 1] = p := fin2_ext.symm
    have hq : p = q := by
      funext i; fin_cases i <;> simp [h2, h3]
    subst hq
    rcases hAB with ⟨hc, hm⟩ | ⟨hc, hm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      have : ∃ i, At i = (t1, l, t2) := by
        rcases hm with h | h | h | h
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
        · exact ⟨2, h.symm⟩
        · exact ⟨3, h.symm⟩
      obtain ⟨i, hi⟩ := this
      refine Or.inr ⟨((p 0, p 1), i), hE, ?_⟩
      simp only [hc, ite_true, gf, hi, hp]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      have : ∃ i, Bt i = (t1, l, t2) := by
        rcases hm with h | h | h | h
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
        · exact ⟨2, h.symm⟩
        · exact ⟨3, h.symm⟩
      obtain ⟨i, hi⟩ := this
      refine Or.inr ⟨((p 0, p 1), i), hE, ?_⟩
      simp only [hc, ite_false, gf, hi, hp]

theorem no_walk (C : A → Prop) (hC : ∀ x y, x ≠ y → Adj x y → C x ∨ C y) :
    ¬ Spec.HasLWalk (Dset Adj \ Sol Adj C) := by
  rw [hasLWalk_iff]
  rintro ⟨⟨⟨t0, o⟩, l1, ⟨t1, p⟩⟩, ⟨w1, l2, ⟨t2, q⟩⟩, ⟨w2, l3, ⟨t3, r⟩⟩,
    ⟨h1, n1⟩, ⟨h2, n2⟩, ⟨h3, n3⟩, c12, c23, hl⟩
  simp only at c12 c23
  subst c12 c23
  simp only [Dset, Set.mem_ofPred_eq] at h1 h2 h3
  have n1' := fun h => n1 (mem_sol_of Adj C h)
  have n2' := fun h => n2 (mem_sol_of Adj C h)
  have n3' := fun h => n3 (mem_sol_of Adj C h)
  clear n1 n2 n3
  rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    cases t1 <;> cases t2 <;> simp [Fct, gEdge] at h2
  all_goals
    cases t0 <;> simp [Fct, gEdge] at h1 <;> cases t3 <;> simp [Fct, gEdge] at h3
  all_goals simp [SolP] at n1' n2' n3'
  all_goals
    rcases hC _ _ h3.2.2.1 h3.2.2.2 with hc | hc <;> simp_all

theorem sol_subset (C : A → Prop) : Sol Adj C ⊆ Dset Adj := by
  rintro f (⟨v, _, rfl⟩ | ⟨⟨⟨u, v⟩, i⟩, hE, rfl⟩)
  · simp [Dset, Fct, vfact]
  · simp only [EF, Set.mem_ofPred_eq] at hE
    by_cases hc : C u <;> fin_cases i <;> simp [Dset, Fct, gf, hc, At, Bt, gEdge, hE]

theorem sol_encard (C : A → Prop) :
    (Sol Adj C).encard ≤ {v | C v}.encard + (EF Adj).encard :=
  (Set.encard_union_le _ _).trans (add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _))

/-- A vertex cover at most as large as the marked set gives a contingency set
at most as large as the marked set of the encoding. -/
theorem forward [Finite A] (Mk : A → Prop) (C : A → Prop)
    (hC : ∀ x y, x ≠ y → Adj x y → C x ∨ C y)
    (hcard : {x | C x}.ncard ≤ {x | Mk x}.ncard) :
    Spec.ResLe (Dset Adj) (Mset Adj Mk).encard := by
  refine ⟨Sol Adj C, sol_subset Adj C, no_walk Adj C hC, ?_⟩
  rw [mset_encard]
  refine (sol_encard Adj C).trans (add_le_add_left ?_ _)
  rw [← (Set.toFinite {x | C x}).cast_ncard_eq, ← (Set.toFinite {x | Mk x}).cast_ncard_eq]
  exact_mod_cast hcard

end

end PropProof
