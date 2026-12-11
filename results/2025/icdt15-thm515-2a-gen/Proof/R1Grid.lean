import DescriptiveComplexity.Problems.Wide.Tiling
import DescriptiveComplexity.Problems.Wide.Increment

/-!
# The grid of the wide tiling

Positions of the wide tiling are the sets of digits, ordered as binary numbers by
`WMSetLe`. We transport them to the sets of the subtype of digits, where the
library's lemmas on binary increments apply, and characterize the least and
greatest positions and the successor relation.
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.wtile.Structure A]

/-- The digits. -/
abbrev Dg (A : Type) [Language.wtile.Structure A] := {x : A // WTDig x}

/-- The order on digits. -/
def LeD (x y : Dg A) : Prop := WTLe x.1 y.1

/-- A position: a set of digits. -/
def IsP (s : A → Prop) : Prop := ∀ x, s x → WTDig x

/-- A set of digits, as a set of elements. -/
def psi (S : Dg A → Prop) : A → Prop := fun a => ∃ h : WTDig a, S ⟨a, h⟩

/-- A set of elements, restricted to the digits. -/
def phi (s : A → Prop) : Dg A → Prop := fun x => s x.1

theorem isP_psi (S : Dg A → Prop) : IsP (psi S) := fun _ ⟨h, _⟩ => h

theorem phi_psi (S : Dg A → Prop) : phi (psi S) = S := by
  funext x; apply propext; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

theorem psi_phi {s : A → Prop} (hs : IsP s) : psi (phi s) = s := by
  funext a; apply propext; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs a h, h⟩⟩

theorem isLinOrd_LeD (h : IsLinOrd (WTLe (A := A))) : IsLinOrd (LeD (A := A)) :=
  ⟨fun a => h.1 a.1, fun a b c => h.2.1 a.1 b.1 c.1, fun a b h1 h2 => Subtype.ext (h.2.2.1 _ _ h1 h2),
    fun a b => h.2.2.2 a.1 b.1⟩

theorem wmSetLe_iff_phi {s t : A → Prop} (hs : IsP s) (ht : IsP t) :
    WMSetLe WTLe s t ↔ WMSetLe LeD (phi s) (phi t) := by
  constructor
  · rintro (h | ⟨x, hb, hns, hxt⟩)
    · exact Or.inl fun y => h y.1
    · exact Or.inr ⟨⟨x, ht x hxt⟩, fun y hy => hb y.1 hy, hns, hxt⟩
  · rintro (h | ⟨x, hb, hns, hxt⟩)
    · refine Or.inl fun a => ?_
      by_cases ha : WTDig a
      · exact h ⟨a, ha⟩
      · exact iff_of_false (fun h => ha (hs a h)) (fun h => ha (ht a h))
    · refine Or.inr ⟨x.1, fun y hy => ?_, hns, hxt⟩
      by_cases hy' : WTDig y
      · exact hb ⟨y, hy'⟩ hy
      · exact iff_of_false (fun h => hy' (hs y h)) (fun h => hy' (ht y h))

theorem phi_inj {s t : A → Prop} (hs : IsP s) (ht : IsP t) (h : phi s = phi t) : s = t := by
  rw [← psi_phi hs, ← psi_phi ht, h]

theorem wmSetLe_lt_or_eq {S T : Dg A → Prop} (h : WMSetLe LeD S T) : WMSetLt LeD S T ∨ S = T := by
  rcases h with h | h
  · exact Or.inr (funext fun x => propext (h x))
  · exact Or.inl h

variable [Finite A] (hlin : IsLinOrd (WTLe (A := A)))
include hlin

theorem hD : IsLinOrd (WMSetLe (LeD (A := A))) := isLinOrd_wmSetLe (isLinOrd_LeD hlin)

/-- The order of the wide tiling, on positions. -/
theorem wtpLe_inl {s t : A → Prop} (hs : IsP s) (ht : IsP t) :
    wtpLe (Sum.inl s : WPoint A) (Sum.inl t) ↔ WMSetLe LeD (phi s) (phi t) :=
  wmSetLe_iff_phi hs ht

theorem wtpPosn_iff (p : WPoint A) : wtpPosn p ↔ ∃ s, IsP s ∧ p = Sum.inl s := by
  rcases p with s | x
  · exact ⟨fun h => ⟨s, h, rfl⟩, fun ⟨t, ht, he⟩ => by cases he; exact ht⟩
  · exact ⟨fun h => h.elim, fun ⟨t, _, he⟩ => by cases he⟩

theorem succ_iff {s t : A → Prop} (hs : IsP s) (ht : IsP t) :
    SuccPos wtpLe wtpPosn (Sum.inl s : WPoint A) (Sum.inl t) ↔ WMIncr LeD (phi s) (phi t) := by
  have hDl := hD hlin
  have hLD := isLinOrd_LeD hlin
  have back : ∀ {s t : A → Prop}, IsP s → IsP t → WMIncr LeD (phi s) (phi t) →
      SuccPos wtpLe wtpPosn (Sum.inl s : WPoint A) (Sum.inl t) := by
    intro s t hs ht hi
    have hlt := (wmSetLt_iff_of_wmIncr hLD hi (phi s)).mpr (hDl.1 _)
    obtain ⟨x, -, hnx, hx⟩ := id hlt
    refine ⟨hs, ht, (wtpLe_inl hlin hs ht).mpr (Or.inr hlt), fun he => ?_, ?_⟩
    · cases he; exact hnx hx
    · rintro (u | y) hu h1 h2
      · have hu' : IsP u := hu
        rw [wtpLe_inl hlin hs hu'] at h1
        rw [wtpLe_inl hlin hu' ht] at h2
        rcases wmSetLe_lt_or_eq h2 with h2 | h2
        · have := (wmSetLt_iff_of_wmIncr hLD hi (phi u)).mp h2
          exact Or.inl (congrArg Sum.inl (phi_inj hu' hs (hDl.2.2.1 _ _ this h1)))
        · exact Or.inr (congrArg Sum.inl (phi_inj hu' ht h2))
      · exact hu.elim
  refine ⟨fun ⟨_, _, hle, hne, hbet⟩ => ?_, back hs ht⟩
  rw [wtpLe_inl hlin hs ht] at hle
  have hne' : phi s ≠ phi t := fun h => hne (congrArg Sum.inl (phi_inj hs ht h))
  have hnf : ∃ x, ¬ phi s x := by
    by_contra hc
    push Not at hc
    rcases hle with h | ⟨x, -, hnx, -⟩
    · exact hne' (funext fun x => propext (h x))
    · exact hnx (hc x)
  obtain ⟨T', hi⟩ := exists_wmIncr hLD hnf
  have hT' : phi (psi T') = T' := phi_psi T'
  have hsucc' := back hs (isP_psi T') (by rw [hT']; exact hi)
  rcases hDl.2.2.2 (phi t) T' with h | h
  · rcases hsucc'.2.2.2.2 (Sum.inl t) ht ((wtpLe_inl hlin hs ht).mpr hle)
      ((wtpLe_inl hlin ht (isP_psi T')).mpr (by rw [hT']; exact h)) with he | he
    · cases he; exact absurd rfl hne
    · rw [Sum.inl.injEq] at he; rw [he, hT']; exact hi
  · rcases hbet (Sum.inl (psi T')) (isP_psi T') hsucc'.2.2.1
      ((wtpLe_inl hlin (isP_psi T') ht).mpr (by rw [hT']; exact h)) with he | he
    · exact absurd he hsucc'.2.2.2.1.symm
    · rw [Sum.inl.injEq] at he; rw [← he, hT']; exact hi

theorem minPos_iff {s : A → Prop} (hs : IsP s) :
    MinPos wtpLe wtpPosn (Sum.inl s : WPoint A) ↔ ∀ x, ¬ s x := by
  have hDl := hD hlin
  have hLD := isLinOrd_LeD hlin
  constructor
  · rintro ⟨-, hmin⟩ x hx
    have h1 := (wtpLe_inl hlin hs (fun _ h => h.elim)).mp (hmin (Sum.inl fun _ => False)
      (fun _ h => h.elim))
    have h2 := wmSetLe_of_empty hLD (s := phi (fun _ : A => False)) (fun _ h => h) (phi s)
    have := hDl.2.2.1 _ _ h1 h2
    exact (congrFun this ⟨x, hs x hx⟩).mp hx
  · intro he
    refine ⟨hs, ?_⟩
    rintro (u | y) hu
    · rw [wtpLe_inl hlin hs hu]
      exact wmSetLe_of_empty hLD (fun x h => he x.1 h) _
    · exact hu.elim

theorem maxPos_iff {s : A → Prop} (hs : IsP s) :
    MaxPos wtpLe wtpPosn (Sum.inl s : WPoint A) ↔ ∀ x, s x ↔ WTDig x := by
  have hDl := hD hlin
  have hLD := isLinOrd_LeD hlin
  have hfull : IsP (WTDig (A := A)) := fun _ h => h
  constructor
  · rintro ⟨-, hmax⟩ x
    have h1 := (wtpLe_inl hlin hfull hs).mp (hmax (Sum.inl WTDig) hfull)
    have h2 := wmSetLe_of_full hLD (t := phi (WTDig (A := A))) (fun x => x.2) (phi s)
    have := hDl.2.2.1 _ _ h1 h2
    exact ⟨hs x, fun hx => (congrFun this ⟨x, hx⟩).mp hx⟩
  · intro he
    refine ⟨hs, ?_⟩
    rintro (u | y) hu
    · rw [wtpLe_inl hlin hu hs]
      exact wmSetLe_of_full hLD (fun x => (he x.1).mpr x.2) _
    · exact hu.elim

/-- **Induction along the positions.** -/
theorem pos_induction (P : (A → Prop) → Prop) (h0 : P fun _ => False)
    (hstep : ∀ s t, IsP s → IsP t → SuccPos wtpLe wtpPosn (Sum.inl s : WPoint A) (Sum.inl t) →
      P s → P t) :
    ∀ s, IsP s → P s := by
  intro s hs
  obtain ⟨n, mV, h0', hlast, hchain⟩ := exists_wmChainOf (isLinOrd_LeD hlin) (phi s)
  have key : ∀ k (hk : k ≤ n), P (psi (mV ⟨k, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : psi (mV ⟨0, by omega⟩) = fun _ => False := by
        rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, h0']
        funext a; apply propext; exact ⟨fun ⟨_, h⟩ => h, fun h => h.elim⟩
      rw [this]; exact h0
    | succ k ih =>
      intro hk
      have hi := hchain ⟨k, by omega⟩
      refine hstep _ _ (isP_psi _) (isP_psi _) ?_ (ih (by omega))
      rw [succ_iff hlin (isP_psi _) (isP_psi _), phi_psi, phi_psi]
      exact hi
  have := key n le_rfl
  rwa [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl, hlast, psi_phi hs] at this

/-- Below a successor: at or below the predecessor, or the successor itself. -/
theorem le_succ_iff {s t u : A → Prop} (hs : IsP s) (ht : IsP t) (hu : IsP u)
    (hst : SuccPos wtpLe wtpPosn (Sum.inl s : WPoint A) (Sum.inl t)) :
    wtpLe (Sum.inl u : WPoint A) (Sum.inl t) ↔ wtpLe (Sum.inl u : WPoint A) (Sum.inl s) ∨ u = t := by
  have hDl := hD hlin
  have hLD := isLinOrd_LeD hlin
  have hi := (succ_iff hlin hs ht).mp hst
  rw [wtpLe_inl hlin hu ht, wtpLe_inl hlin hu hs, ← wmSetLt_iff_of_wmIncr hLD hi]
  constructor
  · intro h
    rcases wmSetLe_lt_or_eq h with h | h
    · exact Or.inl h
    · exact Or.inr (phi_inj hu ht h)
  · rintro (h | rfl)
    · exact Or.inr h
    · exact hDl.1 _

theorem le_bot_iff {u : A → Prop} (hu : IsP u) :
    wtpLe (Sum.inl u : WPoint A) (Sum.inl fun _ => False) ↔ ∀ x, ¬ u x := by
  have := (minPos_iff hlin hu)
  constructor
  · intro h
    have h2 := ((minPos_iff hlin (fun _ h => h.elim)).mpr (fun _ h => h)).2 (Sum.inl u) hu
    rw [wtpLe_inl hlin hu (fun _ h => h.elim)] at h
    rw [wtpLe_inl hlin (fun _ h => h.elim) hu] at h2
    have := (hD hlin).2.2.1 _ _ h h2
    intro x hx
    exact (congrFun this ⟨x, hu x hx⟩).mp hx
  · intro h
    exact ((minPos_iff hlin hu).mpr h).2 _ (fun _ h => h.elim)

/-- Linearity of the order of the wide tiling. -/
theorem isLinOrd_wtpLe' : IsLinOrd (wtpLe (A := A)) := by
  have hs := isLinOrd_wmSetLe hlin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (s | x)
    · exact hs.1 s
    · exact hlin.1 x
  · rintro (s | x) (t | y) (u | z) h1 h2 <;>
      first
        | exact trivial
        | exact False.elim h1
        | exact False.elim h2
        | exact hs.2.1 _ _ _ h1 h2
        | exact hlin.2.1 _ _ _ h1 h2
  · rintro (s | x) (t | y) h1 h2 <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact congrArg Sum.inl (hs.2.2.1 _ _ h1 h2)
        | exact congrArg Sum.inr (hlin.2.2.1 _ _ h1 h2)
  · rintro (s | x) (t | y)
    · exact hs.2.2.2 s t
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact hlin.2.2.2 x y

end Gen
