import Proof.Occ

/-!
# Semantics of the monomials of the system

For a structure `D'` (a database over the compiled signature), we read the relations `U`, `T g`,
`Sel κ` and `R s` as predicates on environments `A → D'.Dom`, and describe the satisfying
assignments and the occurring variables of each monomial.
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

section Reading

variable {A : Type} (els : List A) (rn : Sym A → ℕ) (D : Str)

/-- `U(d, …, d)`. -/
def uD (d : D.Dom) : Prop := D.rel (rn .U) (els.map fun _ => d)

/-- `T g (v)`. -/
def tD (g : A) (v : A → D.Dom) : Prop := D.rel (rn (.T g)) (els.map v)

/-- `Sel (k, g, a, b) (v, d)`. -/
def sD (k : Kind) (g a b : A) (v : A → D.Dom) (d : D.Dom) : Prop :=
  D.rel (rn (.Sel k g a b)) (els.map v ++ [d])

/-- `R s (v)`. -/
def rD (s : A) (v : A → D.Dom) : Prop := D.rel (rn (.R s)) (els.map v)

end Reading

section Mono

variable {A : Type} [FirstOrder.Language.finsat.Structure A] (a0 : A) (els : List A) (rn : Sym A → ℕ)

/-- The monomial without its `U(z0)` factor. -/
def mono0 (t : MT) (ii : Fin 5 → A) : Set (AAtom (RK × A)) :=
  {α | ∃ ak b, aex a0 t ak ii b ∧ ak ≠ .gZ0 ∧ α = mkAtom a0 els rn t ak ii b}

theorem forall_AK (P : AK → Prop) :
    (∀ ak, P ak) ↔ P .gX ∧ P .gW ∧ P .gY ∧ P .gY2 ∧ P .gZ ∧ P .gZ0 ∧ P .mT ∧ P .mTc ∧
      P .mSel ∧ P .mSel2 ∧ P .mR :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _⟩,
    fun h ak => by cases ak <;> tauto⟩

theorem exists_AK (P : AK → Prop) :
    (∃ ak, P ak) ↔ P .gX ∨ P .gW ∨ P .gY ∨ P .gY2 ∨ P .gZ ∨ P .gZ0 ∨ P .mT ∨ P .mTc ∨
      P .mSel ∨ P .mSel2 ∨ P .mR :=
  ⟨fun ⟨ak, h⟩ => by cases ak <;> tauto, fun h => by
    rcases h with h | h | h | h | h | h | h | h | h | h | h <;> exact ⟨_, h⟩⟩

theorem holdsF_mkAtom (D : Str) (f : RK × A → D.Dom) (t : MT) (ak : AK) (ii : Fin 5 → A)
    (b : A) : (mkAtom a0 els rn t ak ii b).HoldsF D f ↔
      D.rel (rn (asym t ak ii))
        (els.map (fun p => f (aarg a0 t ak ii b p)) ++ ((aext a0 ak).map f).toList) := by
  unfold AAtom.HoldsF mkAtom
  simp only [List.map_append, List.map_map]
  constructor <;> intro h <;> convert h using 2 <;> cases aext a0 ak <;> rfl

/-- The guarded variables of a monomial (those with a `U`-guard atom). -/
def GV (t : MT) (ii : Fin 5 → A) (v : RK × A) : Prop :=
  match v with
  | (.X, b) => aex a0 t .gX ii b
  | (.W, b) => aex a0 t .gW ii b
  | (.Y, b) => aex a0 t .gY ii b
  | (.Y2, b) => aex a0 t .gY2 ii b
  | (.Z, b) => aex a0 t .gZ ii b
  | (.Z0, _) => False

/-- Every variable of a (non-`z0`) atom of an existing monomial is guarded. -/
theorem gv_of_arg (t : MT) (ii : Fin 5 → A) (hm : mex a0 t ii) (ak : AK) (b : A)
    (hak : aex a0 t ak ii b) (hz : ak ≠ .gZ0) :
    (∀ p, GV a0 t ii (aarg a0 t ak ii b p)) ∧ ∀ v, aext a0 ak = some v → GV a0 t ii v := by
  obtain ⟨hk, hc⟩ := hak
  cases ak <;> cases t <;> simp_all [aex, kinds, aarg, aext, GV] <;>
    (intro p; split_ifs <;> simp_all <;> tauto)

/-- A guard atom. -/
def isGuard : AK → Prop
  | .gX | .gW | .gY | .gY2 | .gZ | .gZ0 => True
  | _ => False

/-- The variable a guard atom guards. -/
def guardVar (ak : AK) (b : A) : RK × A :=
  match ak with
  | .gX => (.X, b)
  | .gW => (.W, b)
  | .gY => (.Y, b)
  | .gY2 => (.Y2, b)
  | .gZ => (.Z, b)
  | _ => (.Z0, b)

theorem aex_param {t : MT} {ak : AK} {ii : Fin 5 → A} {b : A} (h : aex a0 t ak ii b)
    (hak : ak ≠ .gX) (hak' : ak ≠ .gW) : b = a0 := by
  obtain ⟨-, h⟩ := h
  cases ak <;> first | exact absurd rfl hak | exact absurd rfl hak' | exact h

theorem occ_mono0 (hels : a0 ∈ els) (t : MT) (ii : Fin 5 → A) (hm : mex a0 t ii) (v : RK × A) :
    Occ (mono0 a0 els rn t ii) v ↔ GV a0 t ii v := by
  constructor
  · rintro ⟨_, ⟨ak, b, hak, hz, rfl⟩, hv⟩
    obtain ⟨h1, h2⟩ := gv_of_arg a0 t ii hm ak b hak hz
    simp only [mkAtom, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨p, -, hp⟩ | hv
    · cases hp; exact h1 p
    · rcases h : aext a0 ak with _ | w
      · simp [h] at hv
      · simp only [h, Option.map_some, Option.toList_some, List.mem_singleton,
          ATerm.var.injEq] at hv
        subst hv; exact h2 _ h
  · intro hv
    obtain ⟨r, b⟩ := v
    have key : ∀ ak, aex a0 t ak ii b → ak ≠ .gZ0 → (∀ p, aarg a0 t ak ii b p = (r, b)) →
        Occ (mono0 a0 els rn t ii) (r, b) := by
      intro ak hak hz harg
      refine ⟨_, ⟨ak, b, hak, hz, rfl⟩, ?_⟩
      simp only [mkAtom, List.mem_append, List.mem_map]
      exact Or.inl ⟨a0, hels, by rw [harg]⟩
    cases r with
    | X => exact key .gX hv (by decide) fun _ => rfl
    | W => exact key .gW hv (by decide) fun _ => rfl
    | Y =>
      have hb := aex_param a0 (ak := .gY) (ii := ii) hv (by decide) (by decide)
      exact key .gY hv (by decide) fun _ => by simp only [aarg, hb]
    | Y2 =>
      have hb := aex_param a0 (ak := .gY2) (ii := ii) hv (by decide) (by decide)
      exact key .gY2 hv (by decide) fun _ => by simp only [aarg, hb]
    | Z =>
      have hb := aex_param a0 (ak := .gZ) (ii := ii) hv (by decide) (by decide)
      exact key .gZ hv (by decide) fun _ => by simp only [aarg, hb]
    | Z0 => exact hv.elim

/-- The non-guard atom kinds. -/
def isMain : AK → Prop
  | .mT | .mTc | .mSel | .mSel2 | .mR => True
  | _ => False

theorem holds_guard (D : Str) (t : MT) (ii : Fin 5 → A) (f : RK × A → D.Dom) (ak : AK) (b : A)
    (hg : ak = .gX ∨ ak = .gW ∨ ak = .gY ∨ ak = .gY2 ∨ ak = .gZ) (hb : aex a0 t ak ii b) :
    (mkAtom a0 els rn t ak ii b).HoldsF D f ↔ uD els rn D (f (guardVar ak b)) := by
  rw [holdsF_mkAtom]
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · simp [asym, aarg, aext, guardVar, uD]
  · simp [asym, aarg, aext, guardVar, uD]
  · have := aex_param a0 hb (by decide) (by decide); subst this
    simp [asym, aarg, aext, guardVar, uD]
  · have := aex_param a0 hb (by decide) (by decide); subst this
    simp [asym, aarg, aext, guardVar, uD]
  · have := aex_param a0 hb (by decide) (by decide); subst this
    simp [asym, aarg, aext, guardVar, uD]

theorem holds_mono0 (D : Str) (t : MT) (ii : Fin 5 → A) (f : RK × A → D.Dom) :
    (∀ α ∈ mono0 a0 els rn t ii, α.HoldsF D f) ↔
      (∀ v, GV a0 t ii v → uD els rn D (f v)) ∧
      ∀ ak, isMain ak → ∀ b, aex a0 t ak ii b → (mkAtom a0 els rn t ak ii b).HoldsF D f := by
  have hguard : ∀ v, GV a0 t ii v ↔ ∃ ak b, (ak = .gX ∨ ak = .gW ∨ ak = .gY ∨ ak = .gY2 ∨
      ak = .gZ) ∧ aex a0 t ak ii b ∧ v = guardVar ak b := by
    rintro ⟨r, b⟩
    constructor
    · intro hv
      cases r with
      | X => exact ⟨.gX, b, by simp, hv, rfl⟩
      | W => exact ⟨.gW, b, by simp, hv, rfl⟩
      | Y => exact ⟨.gY, b, by simp, hv, rfl⟩
      | Y2 => exact ⟨.gY2, b, by simp, hv, rfl⟩
      | Z => exact ⟨.gZ, b, by simp, hv, rfl⟩
      | Z0 => exact hv.elim
    · rintro ⟨ak, b', hk, hb, he⟩
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> cases he <;> exact hb
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun ak hak b hb => h _ ⟨ak, b, hb, by rintro rfl; exact hak, rfl⟩⟩
    obtain ⟨ak, b, hk, hb, rfl⟩ := (hguard v).mp hv
    have := h _ ⟨ak, b, hb, by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide, rfl⟩
    exact (holds_guard a0 els rn D t ii f ak b hk hb).mp this
  · rintro ⟨hg, hmain⟩ _ ⟨ak, b, hb, hz, rfl⟩
    cases ak with
    | gZ0 => exact absurd rfl hz
    | mT => exact hmain .mT trivial b hb
    | mTc => exact hmain .mTc trivial b hb
    | mSel => exact hmain .mSel trivial b hb
    | mSel2 => exact hmain .mSel2 trivial b hb
    | mR => exact hmain .mR trivial b hb
    | _ =>
      refine (holds_guard a0 els rn D t ii f _ b (by simp) hb).mpr ?_
      exact hg _ ((hguard _).mpr ⟨_, b, by simp, hb, rfl⟩)

end Mono

end Proof
