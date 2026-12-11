import Proof.MemRead

/-!
# Membership: the kernel holds exactly on the complement
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] [Nonempty A] [Fintype A]

open Classical

attribute [local instance] xStr

section Helpers

variable (hw : WF A)
include hw

theorem sameV_iff {x y : A} : SameV x y ↔ valOf x = valOf y := (valOf_eq_iff hw x y).symm

theorem sameL_iff {r : Spec.L.Relations 2} (hr : ListWF A r) {x y : A} :
    SameL r x y ↔ (listOf r x).length = (listOf r y).length :=
  (length_listOf_eq_iff hw hr x y).symm

theorem entry_get {r : Spec.L.Relations 2} (hr : ListWF A r) {o x p : A}
    (h1 : RelMap r ![o, x]) (h2 : Idx o p) (h3 : Pt p) :
    (listOf r x)[rank p]? = some (valOf o) :=
  (getElem?_listOf hw hr x _ _).mpr ⟨o, h1, ⟨p, h3, h2, rfl⟩, rfl⟩

theorem entry_getD {r : Spec.L.Relations 2} (hr : ListWF A r) {o x p : A}
    (h1 : RelMap r ![o, x]) (h2 : Idx o p) (h3 : Pt p) :
    (listOf r x).getD (rank p) 0 = valOf o := by
  rw [List.getD_eq_getElem?_getD, entry_get hw hr h1 h2 h3]; rfl

theorem entry_lt {r : Spec.L.Relations 2} {o x p : A} (h1 : RelMap r ![o, x]) (h2 : Idx o p)
    (h3 : Pt p) : rank p < (listOf r x).length := by
  rw [length_listOf]; exact lt_lenOf h1 ⟨p, h3, h2, rfl⟩

theorem entry_exists {r : Spec.L.Relations 2} (hr : ListWF A r) {x : A} {i : ℕ}
    (hi : i < (listOf r x).length) : ∃ o p, RelMap r ![o, x] ∧ Idx o p ∧ Pt p ∧ rank p = i := by
  rw [length_listOf] at hi
  obtain ⟨o, ho, p, hp, hi, hr'⟩ := exists_atPos hw hr hi
  exact ⟨o, p, ho, hi, hp, hr'⟩

/-- The entry at a given position point, in every list of the same length. -/
theorem entry_at {r : Spec.L.Relations 2} (hr : ListWF A r) {x : A} {p : A} (hp : Pt p)
    (hi : rank p < (listOf r x).length) : ∃ o, RelMap r ![o, x] ∧ Idx o p := by
  obtain ⟨o, p', ho, hi', hp', hrk⟩ := entry_exists hw hr hi
  rw [rank_inj hw hp' hp hrk] at hi'
  exact ⟨o, ho, hi'⟩

end Helpers

/-- The values of a product element. -/
noncomputable def vals (f : XM A) : FB A → ℕ := fun b => valOf (fnOf f b)

/-- The facts of a product fact. -/
noncomputable def choiceOf (c : XM A) : FB A → Problem.Atom := fun b => atomOf (fnOf c b)

theorem vals_argOf (hw : WF A) {f c s : XM A} (h : RelMap rArgOf ![f, c, s]) :
    vals f = argOf (choiceOf c) (rank (elemOf s)) := by
  obtain ⟨-, hp, hb⟩ := (argOf_iff f c s).mp h
  funext b
  exact (entry_getD hw hw.2.2.2.2.1 (hb b).1 (hb b).2 hp).symm

theorem vals_tupOf (hw : WF A) {f s : XM A} (h : RelMap rTupOf ![f, s]) :
    vals f = tupOf GF (rank (elemOf s)) := by
  obtain ⟨-, hp, hb⟩ := (tupOf_iff f s).mp h
  funext b
  exact (entry_getD hw hw.2.2.2.2.2 (hb b).1 (hb b).2 hp).symm

theorem choice_ok (hw : WF A) {c : XM A} (hc : c.1.1 = .c) (b₀ : FB A) :
    IsChoice (GF (M := A)) (valOf (fnOf c b₀)) (listOf cgArg (fnOf c b₀)).length (choiceOf c) := by
  intro b
  obtain ⟨h1, h2⟩ := c_same hc b b₀
  refine ⟨exS_facts.mpr ⟨_, c_inb hc b, rfl⟩, (sameV_iff hw).mp h1, ?_⟩
  exact (sameL_iff hw hw.2.2.2.2.1).mp h2

theorem choice_back (hw : WF A) {R m : ℕ} {c' : FB A → Problem.Atom}
    (hch : IsChoice (GF (M := A)) R m c') : ∃ c : XM A, c.1.1 = .c ∧ choiceOf c = c' := by
  have hex : ∀ b : FB A, ∃ a, Inb a b.1 ∧ c' b = atomOf a := fun b => exS_facts.mp (hch b).1
  choose g hg hga using hex
  have hval : ∀ b, valOf (g b) = R := fun b => by
    have := (hch b).2.1; rw [hga b] at this; exact this
  have hlen : ∀ b, (listOf cgArg (g b)).length = m := fun b => by
    have := (hch b).2.2; rw [hga b] at this; exact this
  refine ⟨mkC g hg fun b b' => ⟨(sameV_iff hw).mpr ((hval b).trans (hval b').symm),
    (sameL_iff hw hw.2.2.2.2.1).mpr ((hlen b).trans (hlen b').symm)⟩, rfl, ?_⟩
  funext b
  simp only [choiceOf, fnOf_mkC]
  exact (hga b).symm

/-- A product element at a position of a product fact. -/
theorem vpoint_arg (hw : WF A) {c : XM A} (hc : c.1.1 = .c) (b₀ : FB A) {i : ℕ}
    (hi : i < (listOf cgArg (fnOf c b₀)).length) :
    ∃ f s : XM A, RelMap rArgOf ![f, c, s] ∧ rank (elemOf s) = i := by
  obtain ⟨o₀, p, -, -, hp, hrk⟩ := entry_exists hw hw.2.2.2.2.1 hi
  have hlen : ∀ b, rank p < (listOf cgArg (fnOf c b)).length := fun b => by
    rw [hrk, ← (sameL_iff hw hw.2.2.2.2.1).mp (c_same hc b₀ b).2]; exact hi
  have hex : ∀ b, ∃ o, RelMap cgArg ![o, fnOf c b] ∧ Idx o p := fun b =>
    entry_at hw hw.2.2.2.2.1 hp (hlen b)
  choose g hg using hex
  refine ⟨mkV g, mkS p, (argOf_iff _ _ _).mpr ⟨⟨rfl, hc, rfl⟩, ?_, fun b => ?_⟩, by simp [hrk]⟩
  · simpa using hp
  · rw [fnOf_mkV, elemOf_mkS]; exact hg b

/-- A product element at a position of the product tuple. -/
theorem vpoint_tup (hw : WF A) (hm : WFMs A) {qb : A} (hqb : Qry qb) {i : ℕ}
    (hi : i < (listOf cgTup qb).length) :
    ∃ f s : XM A, RelMap rTupOf ![f, s] ∧ rank (elemOf s) = i := by
  obtain ⟨o₀, p, -, -, hp, hrk⟩ := entry_exists hw hw.2.2.2.2.2 hi
  have hlen : ∀ b : FB A, rank p < (listOf cgTup b.1).length := fun b => by
    rcases b.2 with hb | hb
    · rw [qry_unique hw hb hqb, hrk]; exact hi
    · rw [hrk, (sameL_iff hw hw.2.2.2.2.2).mp (hm.2.2 qb b.1 hqb (Or.inl hb))]; exact hi
  have hex : ∀ b : FB A, ∃ o, RelMap cgTup ![o, b.1] ∧ Idx o p := fun b =>
    entry_at hw hw.2.2.2.2.2 hp (hlen b)
  choose g hg using hex
  refine ⟨mkV g, mkS p, (tupOf_iff _ _).mpr ⟨⟨rfl, rfl⟩, ?_, fun b => ?_⟩, by simp [hrk]⟩
  · simpa using hp
  · rw [fnOf_mkV, elemOf_mkS]; exact hg b

theorem eqv_of_vals {f f' : XM A} (hw : WF A) (hf : f.1.1 = .v) (hf' : f'.1.1 = .v)
    (h : vals f = vals f') : RelMap rEqv ![f, f'] :=
  (eqv_iff f f').mpr ⟨⟨hf, hf'⟩, fun b => (sameV_iff hw).mpr (congrFun h b)⟩

theorem vals_of_eqv {f f' : XM A} (hw : WF A) (h : RelMap rEqv ![f, f']) : vals f = vals f' :=
  funext fun b => (sameV_iff hw).mp (((eqv_iff f f').mp h).2 b)

end Proof
