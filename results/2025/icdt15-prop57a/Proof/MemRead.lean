import Spec

/-!
# Reading facts off a well-formed structure

General lemmas on the instances read off a well-formed finite structure: every atom reads
a fact, and equalities between (images of) read facts are first-order conditions on the
atoms.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

namespace EDMem

variable {A : Type} [Language.editDist.Structure A]

/-- Same relation symbol. -/
def SymEq (a b : A) : Prop := ∀ s, EDSym a s ↔ EDSym b s

/-- Same positions used. -/
def PosEq (a b : A) : Prop := ∀ p, EDPos p → ((∃ y, EDArg a p y) ↔ (∃ z, EDArg b p z))

/-- Arguments at the same position are related by `G`. -/
def ArgRel (G : A → A → Prop) (a b : A) : Prop :=
  ∀ p y z, EDPos p → EDArg a p y → EDArg b p z → G y z

/-- The fact of `b` is the image under `G` of the fact of `a`. -/
def Match (G : A → A → Prop) (a b : A) : Prop := SymEq a b ∧ PosEq a b ∧ ArgRel G a b

theorem match_congr {G G' : A → A → Prop} (h : ∀ y z, G y z ↔ G' y z) {a b : A} :
    Match G a b ↔ Match G' a b := by
  unfold Match ArgRel
  simp only [h]

section ListReading

variable [Fintype A] (hW : WFProp A)
include hW

theorem lr_some {R : A → A → Prop} {ν : A → ℕ} {l : List ℕ} (h : ListRead R ν l) {p y : A}
    (hp : EDPos p) (hR : R p y) : l[posIdx p]? = some (ν y) :=
  (h _ _).mpr ⟨p, y, hp, rfl, hR, rfl⟩

theorem lr_exists_iff {R : A → A → Prop} {ν : A → ℕ} {l : List ℕ} (h : ListRead R ν l) {p : A}
    (hp : EDPos p) : (∃ y, R p y) ↔ posIdx p < l.length := by
  constructor
  · rintro ⟨y, hy⟩
    exact (List.getElem?_eq_some_iff.mp (lr_some hW h hp hy)).1
  · intro hk
    obtain ⟨p', y, hp', hk', hR, -⟩ := (h _ _).mp (List.getElem?_eq_getElem hk)
    rw [posIdx_inj hW hp' hp hk'] at hR
    exact ⟨y, hR⟩

theorem exists_listRead {R : A → A → Prop} (hfun : ∀ p u v, R p u → R p v → u = v)
    (hdown : ∀ p q v, EDPos p → EDPos q → EDLt q p → R p v → ∃ w, R q w) (ν : A → ℕ) :
    ∃ l, ListRead R ν l := by
  classical
  let U : Finset A := Finset.univ.filter fun p => EDPos p ∧ ∃ v, R p v
  have hU : ∀ p, p ∈ U ↔ EDPos p ∧ ∃ v, R p v := fun p => by simp [U]
  let ent : ℕ → ℕ := fun k =>
    if hk : ∃ v p, EDPos p ∧ posIdx p = k ∧ R p v then ν hk.choose else 0
  have hent : ∀ p v, EDPos p → R p v → ent (posIdx p) = ν v := by
    intro p v hp hv
    have hk : ∃ v' p', EDPos p' ∧ posIdx p' = posIdx p ∧ R p' v' := ⟨v, p, hp, rfl, hv⟩
    simp only [ent, dite_eq_left hk]
    obtain ⟨p', hp', hk', hR⟩ := hk.choose_spec
    have hpp := posIdx_inj hW hp' hp hk'
    subst hpp
    rw [hfun p' _ _ hR hv]
  refine ⟨(List.range U.card).map ent, fun k m => ?_⟩
  rw [List.getElem?_map]
  constructor
  · intro h
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp h
    have hlt := (List.getElem?_eq_some_iff.mp hk').1
    rw [List.length_range] at hlt
    have hkk : k' = k := by
      rw [List.getElem?_range hlt] at hk'
      exact (Option.some_injective _ hk').symm
    subst hkk
    obtain ⟨p, hpU, rfl⟩ := exists_posIdx_eq hW hdown hU hlt
    obtain ⟨hp, v, hv⟩ := (hU p).mp hpU
    exact ⟨p, v, hp, rfl, hv, (hent p v hp hv).symm⟩
  · rintro ⟨p, v, hp, rfl, hv, rfl⟩
    have hpU : p ∈ U := (hU p).mpr ⟨hp, v, hv⟩
    rw [List.getElem?_range (posIdx_lt_card hW hdown hU hpU), Option.map_some, hent p v hp hv]

/-- Every atom with a symbol reads some fact. -/
theorem exists_factRead (ν τ : A → ℕ) {a : A} (ha : ∃ s, EDSym a s) :
    ∃ f, FactRead ν τ a f := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨l, hl⟩ := exists_listRead hW (hW.2.2.2.2.2.1 a) (hW.2.2.2.2.2.2.2.2.1 a) ν
  exact ⟨(τ s, l), ⟨s, hs, rfl⟩, hl⟩

theorem factRead_unique {ν τ : A → ℕ} (hτ : Function.Injective τ) {a : A} {f g : Fact}
    (hf : FactRead ν τ a f) (hg : FactRead ν τ a g) : f = g := by
  obtain ⟨⟨s, hs, hsf⟩, hl⟩ := hf
  obtain ⟨⟨s', hs', hsg⟩, hl'⟩ := hg
  have := hW.2.2.2.2.2.2.2.2.2.2 a s s' hs hs'
  subst this
  exact Prod.ext (hsf.symm.trans hsg) (listRead_unique hl hl')

/-- **Images of read facts**: the image of the fact of `a` under `φ` is the fact of `b`
iff the atoms have the same symbol, use the same positions, and `φ` maps the names of
their arguments accordingly. -/
theorem map_eq_iff {ν ν' τ : A → ℕ} (hτ : Function.Injective τ) {a b : A} {f g : Fact}
    (hf : FactRead ν τ a f) (hg : FactRead ν' τ b g) (φ : ℕ → ℕ) :
    (f.1, f.2.map φ) = g ↔
      Match (fun y z => φ (ν y) = ν' z) a b := by
  obtain ⟨⟨s, hs, hsf⟩, hl⟩ := hf
  obtain ⟨⟨s', hs', hsg⟩, hl'⟩ := hg
  have hsym : ∀ {c : A} {t : A}, EDSym c t → ∀ u, EDSym c u ↔ u = t := fun {c t} ht u =>
    ⟨fun hu => hW.2.2.2.2.2.2.2.2.2.2 c u t hu ht, fun h => h ▸ ht⟩
  constructor
  · intro h
    have h1 : f.1 = g.1 := by rw [← h]
    have h2 : f.2.map φ = g.2 := by rw [← h]
    have hss : s = s' := hτ (hsf.trans (h1.trans hsg.symm))
    subst hss
    refine ⟨fun u => (hsym hs u).trans (hsym hs' u).symm, fun p hp => ?_, ?_⟩
    · rw [lr_exists_iff hW hl hp, lr_exists_iff hW hl' hp, ← h2, List.length_map]
    · intro p y z hp hy hz
      have e1 := lr_some hW hl hp hy
      have e2 := lr_some hW hl' hp hz
      rw [← h2, List.getElem?_map, e1, Option.map_some, Option.some_inj] at e2
      exact e2
  · rintro ⟨hse, hpe, harg⟩
    have hss : s = s' := (hsym hs' s).mp ((hse s).mp hs)
    subst hss
    refine Prod.ext (hsf.symm.trans hsg) ?_
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map]
    cases hk : f.2[k]? with
    | some m =>
      obtain ⟨p, y, hp, rfl, hy, rfl⟩ := (hl _ _).mp hk
      obtain ⟨z, hz⟩ := (hpe p hp).mp ⟨y, hy⟩
      rw [Option.map_some, lr_some hW hl' hp hz, harg p y z hp hy hz]
    | none =>
      rw [Option.map_none]
      symm
      by_contra hne
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨p, z, hp, rfl, hz, -⟩ := (hl' _ _).mp hm
      obtain ⟨y, hy⟩ := (hpe p hp).mpr ⟨z, hz⟩
      rw [lr_some hW hl hp hy] at hk
      cases hk

end ListReading

end EDMem
