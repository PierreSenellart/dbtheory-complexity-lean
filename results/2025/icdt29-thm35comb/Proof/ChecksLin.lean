import Proof.ChecksWF

/-!
# The linearity check
-/

namespace FCD

open Spec Problem

variable {l : List Token}

theorem calls_iff {R R' : ℕ} :
    (viewInst l).program.Calls R R' ↔
      ∃ r1, kd l .rule r1 ∧ nameAt l r1 = R ∧ ∃ a ∈ atoms l r1, kk l a = .relAtom ∧ nameAt l a = R' := by
  unfold Program.Calls viewInst
  simp only [List.mem_map, mem_posIn, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨r1, ⟨-, hr1l, hr1k⟩, rfl⟩, hR, ys, hys⟩
    rw [ruleV_eq] at hys hR
    simp only [List.mem_map] at hys
    obtain ⟨a, ha, hae⟩ := hys
    have hak := ((mem_atoms hr1k).mp ha).1.2
    have hrel : kk l a = .relAtom := by
      by_contra hne
      have he : kk l a = .eqAtom := by revert hak hne; cases kk l a <;> simp [isAtomK]
      rw [atomV_eq he] at hae; exact absurd hae (by simp)
    rw [atomV_rel hrel, Atom.rel.injEq] at hae
    exact ⟨r1, ⟨hr1l, hr1k⟩, hR, a, ha, hrel, hae.1⟩
  · rintro ⟨r1, ⟨hr1l, hr1k⟩, hR, a, ha, hrel, hname⟩
    refine ⟨_, ⟨r1, ⟨Nat.zero_le _, hr1l, hr1k⟩, rfl⟩, by rw [ruleV_eq]; exact hR,
      (args l a).map (nameAt l), ?_⟩
    rw [ruleV_eq]
    exact List.mem_map.mpr ⟨a, ha, by rw [atomV_rel hrel, hname]⟩

theorem tg_head {R N : ℕ} (h : Relation.TransGen (viewInst l).program.Calls R N) :
    ∃ r1, kd l .rule r1 ∧ nameAt l r1 = R := by
  induction h with
  | single h => obtain ⟨r1, h1, h2, -⟩ := calls_iff.mp h; exact ⟨r1, h1, h2⟩
  | tail _ _ ih => exact ih

theorem isRec_atomV {H : ℕ} {a : ℕ} (hak : isAtomK (kk l a) = true)
    (h : (viewInst l).program.IsRecursiveAtom H (atomV l a)) :
    kk l a = .relAtom ∧ (viewInst l).program.MutuallyRecursive H (nameAt l a) := by
  by_cases he : kk l a = .eqAtom
  · rw [atomV_eq he] at h; exact absurd h id
  · have hrel : kk l a = .relAtom := by revert he hak; cases kk l a <;> simp [isAtomK]
    rw [atomV_rel hrel] at h
    exact ⟨hrel, h⟩

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem tg_T {D T : ℕ → ℕ → Prop} (hD : DOK l D) (hT : TOK l D T) {R N : ℕ}
    (h : Relation.TransGen (viewInst l).program.Calls R N) :
    ∀ r1, kd l .rule r1 → nameAt l r1 = R → ∀ r2, kd l .rule r2 → nameAt l r2 = N → T r1 r2 := by
  obtain ⟨t1, t2, t3⟩ := hT
  induction h with
  | single h =>
    intro r1 hr1 hn1 r2 hr2 hn2
    obtain ⟨r1', hr1', hn1', a, ha, hrel, hna⟩ := calls_iff.mp h
    obtain ⟨⟨hal, -⟩, hra⟩ := (mem_atoms hr1'.2).mp ha
    have h1 := t1 r1' hr1'.1 r2 hr2.1 a hal hr1' hr2 hra ⟨hal, hrel⟩
      ((nameEq_iff hD (by rw [hrel]; rfl) (by rw [hr2.2]; rfl)).mpr (hna.trans hn2.symm))
    exact t3 r1' hr1'.1 r1 hr1.1 r2 hr2.1 hr1
      ((nameEq_iff hD (by rw [hr1'.2]; rfl) (by rw [hr1.2]; rfl)).mpr (hn1'.trans hn1.symm)) h1
  | tail _ hc ih =>
    intro r1 hr1 hn1 r2 hr2 hn2
    obtain ⟨r3, hr3, hn3, a, ha, hrel, hna⟩ := calls_iff.mp hc
    obtain ⟨⟨hal, -⟩, hra⟩ := (mem_atoms hr3.2).mp ha
    have h1 := t1 r3 hr3.1 r2 hr2.1 a hal hr3 hr2 hra ⟨hal, hrel⟩
      ((nameEq_iff hD (by rw [hrel]; rfl) (by rw [hr2.2]; rfl)).mpr (hna.trans hn2.symm))
    exact t2 r1 hr1.1 r3 hr3.1 r2 hr2.1 (ih r1 hr1 hn1 r3 hr3 hn3) h1

omit hg hn in
theorem atoms_nodup {r : ℕ} : (atoms l r).Nodup := posIn_nodup _ _ _

/-- **Linearity from the check.** -/
theorem linear_of {D T : ℕ → ℕ → Prop} (hD : DOK l D) (hT : TOK l D T) (hL : LIN l D T) :
    (viewInst l).program.Linear := by
  intro rr hrr
  unfold viewInst at hrr
  simp only [List.mem_map, mem_posIn, beq_iff_eq] at hrr
  obtain ⟨r, ⟨-, hrl, hrk⟩, rfl⟩ := hrr
  have hr : kd l .rule r := ⟨hrl, hrk⟩
  intro i j hi hj hRi hRj
  simp only [ruleV_eq, List.getElem_map] at hRi hRj hi hj
  have hi' : i < (atoms l r).length := by simpa using hi
  have hj' : j < (atoms l r).length := by simpa using hj
  have hrec : ∀ k (hk : k < (atoms l r).length),
      (viewInst l).program.IsRecursiveAtom (nameAt l r) (atomV l (atoms l r)[k]) →
      kd l .relAtom (atoms l r)[k] ∧ InRule l r (atoms l r)[k] ∧ Rec l D T r (atoms l r)[k] := by
    intro k hk h
    obtain ⟨⟨hal, hak⟩, hra⟩ := (mem_atoms hrk).mp (List.getElem_mem hk)
    obtain ⟨hrel, h1, h2⟩ := isRec_atomV hak h
    obtain ⟨r2, hr2, hn2⟩ := tg_head h2
    refine ⟨⟨hal, hrel⟩, hra, r2, hr2.1, hr2,
      (nameEq_iff hD (by rw [hrel]; rfl) (by rw [hr2.2]; rfl)).mpr hn2.symm, ?_, ?_⟩
    · exact tg_T hg hn hD hT h1 r hr rfl r2 hr2 hn2
    · exact tg_T hg hn hD hT h2 r2 hr2 hn2 r hr rfl
  obtain ⟨hai, hri, hRi'⟩ := hrec i hi' hRi
  obtain ⟨haj, hrj, hRj'⟩ := hrec j hj' hRj
  have := hL r hrl _ hai.1 _ haj.1 hr hri hrj hai haj hRi' hRj'
  exact (List.Nodup.getElem_inj_iff atoms_nodup).mp this

/-- The closure used to witness the linearity check. -/
def T0 (l : List Token) (r1 r2 : ℕ) : Prop :=
  r1 < l.length ∧ r2 < l.length ∧ kd l .rule r1 ∧ kd l .rule r2 ∧
    Relation.TransGen (viewInst l).program.Calls (nameAt l r1) (nameAt l r2)

omit hg hn in
theorem tok_T0 {D : ℕ → ℕ → Prop} (hD : DOK l D) : TOK l D (T0 l) := by
  refine ⟨fun r1 hr1l r2 hr2l a hal hr1 hr2 hra hrel hne => ?_, fun r1 _ r2 _ r3 _ h1 h2 => ?_,
    fun r1 _ r1' hr1'l r2 _ hr1' hne h => ?_⟩
  · refine ⟨hr1l, hr2l, hr1, hr2, Relation.TransGen.single (calls_iff.mpr ⟨r1, hr1, rfl, a,
      (mem_atoms hr1.2).mpr ⟨⟨hal, by rw [hrel.2]; rfl⟩, hra⟩, hrel.2, ?_⟩)⟩
    exact (nameEq_iff hD (by rw [hrel.2]; rfl) (by rw [hr2.2]; rfl)).mp hne
  · exact ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩
  · refine ⟨hr1'l, h.2.1, hr1', h.2.2.2.1, ?_⟩
    rw [← (nameEq_iff hD (by rw [h.2.2.1.2]; rfl) (by rw [hr1'.2]; rfl)).mp hne]
    exact h.2.2.2.2

omit hg hn in
theorem lin_T0 {D : ℕ → ℕ → Prop} (hD : DOK l D) (hlin : (viewInst l).program.Linear) :
    LIN l D (T0 l) := by
  intro r hrl a hal a' ha'l hr hra hra' hrel hrel' hRa hRa'
  have hmem : ∀ x, InRule l r x → kd l .relAtom x → x ∈ atoms l r := fun x h1 h2 =>
    (mem_atoms hr.2).mpr ⟨⟨h2.1, by rw [h2.2]; rfl⟩, h1⟩
  have hrecx : ∀ x, kd l .relAtom x → Rec l D (T0 l) r x →
      (viewInst l).program.IsRecursiveAtom (nameAt l r) (atomV l x) := by
    rintro x hx ⟨r2, -, hr2, hne, h1, h2⟩
    rw [atomV_rel hx.2]
    have := (nameEq_iff hD (by rw [hx.2]; rfl) (by rw [hr2.2]; rfl)).mp hne
    show (viewInst l).program.MutuallyRecursive _ _
    rw [this]
    exact ⟨h1.2.2.2.2, h2.2.2.2.2⟩
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem (hmem a hra hrel)
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hmem a' hra' hrel')
  have hrr : ruleV l r ∈ (viewInst l).program.rules := ruleV_mem hr
  have := hlin _ hrr i j (by rw [ruleV_eq]; simpa using hi) (by rw [ruleV_eq]; simpa using hj)
    (by simp only [ruleV_eq, List.getElem_map, hie]; exact hrecx a hrel hRa)
    (by simp only [ruleV_eq, List.getElem_map, hje]; exact hrecx a' hrel' hRa')
  subst this
  rw [← hie, ← hje]

end WithGrammar

end FCD
