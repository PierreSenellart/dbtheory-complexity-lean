import Proof.MemKSem

/-!
# Membership: the points of the expansion
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] [Nonempty A]

open Classical

theorem domHolds (p : XM A) :
    @Sentence.Realize _ A (xBlock.structure₁ (L := Spec.L.sum FirstOrder.Language.order) p.1.2)
      (domX p.1.1) := p.2

theorem dom_s {p : XM A} (h : p.1.1 = .s) : DomSP p.1.2 := by
  have := domHolds p; rw [h] at this; exact (realize_domS _).mp this

theorem dom_v {p : XM A} (h : p.1.1 = .v) : DomVP p.1.2 := by
  have := domHolds p; rw [h] at this; exact (realize_domV _).mp this

theorem dom_c {p : XM A} (h : p.1.1 = .c) : DomCP p.1.2 := by
  have := domHolds p; rw [h] at this; exact (realize_domC _).mp this

/-! ### Singletons -/

/-- The element of a singleton. -/
noncomputable def elemOf (p : XM A) : A :=
  Classical.epsilon fun u => ∀ x y, Rr p.1.2 x y ↔ (x = u ∧ y = u)

theorem rr_s {p : XM A} (h : p.1.1 = .s) (x y : A) :
    Rr p.1.2 x y ↔ (x = elemOf p ∧ y = elemOf p) :=
  Classical.epsilon_spec (dom_s h) x y

/-- The singleton of an element. -/
noncomputable def mkS (u : A) : XM A :=
  ⟨(.s, sgA u), (realize_domS (sgA u)).mpr ⟨u, rr_sgA u⟩⟩

@[simp] theorem mkS_tag (u : A) : (mkS u).1.1 = .s := rfl

@[simp] theorem elemOf_mkS (u : A) : elemOf (mkS u) = u :=
  (((rr_s (p := mkS u) rfl u u).mp ((rr_sgA u u u).mpr ⟨rfl, rfl⟩)).1).symm

/-! ### Product elements and facts -/

/-- The function of a product element or fact. -/
noncomputable def fnOf (p : XM A) (b : FB A) : A := Classical.epsilon fun o => Rr p.1.2 b.1 o

theorem rr_v {p : XM A} (h : p.1.1 = .v) (x o : A) :
    Rr p.1.2 x o ↔ ∃ hx : Factor x, o = fnOf p ⟨x, hx⟩ := by
  obtain ⟨h1, h2, h3⟩ := dom_v h
  constructor
  · intro hr
    have hx := h3 x o hr
    exact ⟨hx, h2 x o _ hr (Classical.epsilon_spec (h1 x hx))⟩
  · rintro ⟨hx, rfl⟩
    exact Classical.epsilon_spec (h1 x hx)

theorem rr_c {p : XM A} (h : p.1.1 = .c) (x o : A) :
    Rr p.1.2 x o ↔ ∃ hx : Factor x, o = fnOf p ⟨x, hx⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := dom_c h
  constructor
  · intro hr
    have hx := (h3 x o hr).1
    exact ⟨hx, h2 x o _ hr (Classical.epsilon_spec (h1 x hx))⟩
  · rintro ⟨hx, rfl⟩
    exact Classical.epsilon_spec (h1 x hx)

theorem c_inb {p : XM A} (h : p.1.1 = .c) (b : FB A) : Inb (fnOf p b) b.1 :=
  ((dom_c h).2.2.1 b.1 _ ((rr_c h _ _).mpr ⟨b.2, rfl⟩)).2

theorem c_same {p : XM A} (h : p.1.1 = .c) (b b' : FB A) :
    SameV (fnOf p b) (fnOf p b') ∧ SameL cgArg (fnOf p b) (fnOf p b') :=
  (dom_c h).2.2.2 b.1 b'.1 _ _ ((rr_c h _ _).mpr ⟨b.2, rfl⟩) ((rr_c h _ _).mpr ⟨b'.2, rfl⟩)

/-- The assignment of a function on factor blocks. -/
def fnA (g : FB A → A) : xBlock.Assignment A :=
  fun _ w => ∃ h : Factor ((show Fin 2 → A from w) 0),
    (show Fin 2 → A from w) 1 = g ⟨(show Fin 2 → A from w) 0, h⟩

theorem rr_fnA (g : FB A → A) (x o : A) : Rr (fnA g) x o ↔ ∃ h : Factor x, o = g ⟨x, h⟩ :=
  Iff.rfl

/-- The product element of a function. -/
noncomputable def mkV (g : FB A → A) : XM A :=
  ⟨(.v, fnA g), (realize_domV _).mpr
    ⟨fun b hb => ⟨_, (rr_fnA g b _).mpr ⟨hb, rfl⟩⟩,
     fun b o o' h1 h2 => by
       obtain ⟨hb, rfl⟩ := (rr_fnA g b o).mp h1
       obtain ⟨_, rfl⟩ := (rr_fnA g b o').mp h2
       rfl,
     fun b o h => ((rr_fnA g b o).mp h).1⟩⟩

@[simp] theorem mkV_tag (g : FB A → A) : (mkV g).1.1 = .v := rfl

theorem fnOf_mkV (g : FB A → A) : fnOf (mkV g) = g := by
  funext b
  obtain ⟨_, h⟩ := (rr_v (p := mkV g) rfl b.1 (g b)).mp ((rr_fnA g b.1 _).mpr ⟨b.2, rfl⟩)
  exact h.symm

/-- The product fact of a function. -/
noncomputable def mkC (g : FB A → A) (hg : ∀ b, Inb (g b) b.1)
    (hs : ∀ b b', SameV (g b) (g b') ∧ SameL cgArg (g b) (g b')) : XM A :=
  ⟨(.c, fnA g), (realize_domC _).mpr
    ⟨fun b hb => ⟨_, (rr_fnA g b _).mpr ⟨hb, rfl⟩⟩,
     fun b o o' h1 h2 => by
       obtain ⟨hb, rfl⟩ := (rr_fnA g b o).mp h1
       obtain ⟨_, rfl⟩ := (rr_fnA g b o').mp h2
       rfl,
     fun b o h => by
       obtain ⟨hb, rfl⟩ := (rr_fnA g b o).mp h
       exact ⟨hb, hg _⟩,
     fun b b' a a' h1 h2 => by
       obtain ⟨hb, rfl⟩ := (rr_fnA g b a).mp h1
       obtain ⟨hb', rfl⟩ := (rr_fnA g b' a').mp h2
       exact hs _ _⟩⟩

@[simp] theorem mkC_tag (g : FB A → A) (hg hs) : (mkC g hg hs).1.1 = .c := rfl

theorem fnOf_mkC (g : FB A → A) (hg hs) : fnOf (mkC g hg hs) = g := by
  funext b
  obtain ⟨_, h⟩ := (rr_c (p := mkC g hg hs) rfl b.1 (g b)).mp ((rr_fnA g b.1 _).mpr ⟨b.2, rfl⟩)
  exact h.symm

end Proof
