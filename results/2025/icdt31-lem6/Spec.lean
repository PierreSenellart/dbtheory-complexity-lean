import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.LogSpace
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Interpretation

/-!
# The answering problem for `(π_M, G)` on finite structures

For a fixed 2-counter machine `M` (the fixed part `q : Problem.Param`), the input of the
answering problem (`Problem.Instance`: a temporal database `D` over `{T, U₁, U₂}`, an object
`d` and a timestamp `ℓ`) is encoded as a finite structure with four sorts:

* the **time points**, one per slice of `D`, linearly ordered by `tle`; the `k`-th time point in
  this order stands for the timestamp `l + k`;
* the **objects**, one per distinct object name occurring in `D` or equal to `d`;
* the **atom occurrences**, one per entry of the slice lists of `D`: an occurrence `f` of the
  atom `R(a, b)` in slice `D_{l+k}` has kind `R` (`kind R f`), lies at the `k`-th time point
  (`at f t`), and has first and second arguments `a` and `b` (`arg1 f a`, `arg2 f b`);
* the **bit positions**, linearly ordered by `ple`, as many as the bit length of the largest
  number of the instance.

Numbers are written in binary over the bit positions: the name of every object (`nameBit`), the
absolute values of `l` (`startBit`) and `ℓ` (`timeBit`), with the signs of `l` and `ℓ` as
nullary relations (`startNeg`, `timeNeg`). The queried object is marked by `qobj`.

The problem on structures (`Spec.problem`) evaluates `π_M` over the temporal database the
structure carries, with timestamps `l + k` read from the binary value `l` and the ranks `k` of
the time points.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ## The vocabulary -/

/-- The relation symbols, indexed by their arity. -/
inductive Rel : ℕ → Type
  /-- `time t`: `t` is a time point (one per slice). -/
  | time : Rel 1
  /-- `obj a`: `a` is an object. -/
  | obj : Rel 1
  /-- `occ f`: `f` is an atom occurrence (one per entry of a slice list). -/
  | occ : Rel 1
  /-- `pos p`: `p` is a bit position. -/
  | pos : Rel 1
  /-- `kind R f`: the occurrence `f` is an atom of the EDB relation `R`. -/
  | kind (R : EDB) : Rel 1
  /-- `qobj a`: `a` is the queried object. -/
  | qobj : Rel 1
  /-- `startBit p`: bit `p` of `|l|` is `1`, `l` the first timestamp of the database. -/
  | startBit : Rel 1
  /-- `timeBit p`: bit `p` of `|ℓ|` is `1`, `ℓ` the queried timestamp. -/
  | timeBit : Rel 1
  /-- `tle t t'`: the time point `t` is not after `t'` (a linear order on the time points). -/
  | tle : Rel 2
  /-- `ple p p'`: the bit position `p` is not above `p'` (a linear order on the positions, the
  least significant bit first). -/
  | ple : Rel 2
  /-- `at f t`: the occurrence `f` belongs to the slice of the time point `t`. -/
  | at : Rel 2
  /-- `arg1 f a`: the first argument of the occurrence `f` is the object `a`. -/
  | arg1 : Rel 2
  /-- `arg2 f a`: the second argument of the occurrence `f` is the object `a`. -/
  | arg2 : Rel 2
  /-- `nameBit a p`: bit `p` of the name of the object `a` is `1`. -/
  | nameBit : Rel 2
  /-- `startNeg`: the first timestamp `l` is negative. -/
  | startNeg : Rel 0
  /-- `timeNeg`: the queried timestamp `ℓ` is negative. -/
  | timeNeg : Rel 0
  deriving DecidableEq

/-- The relational vocabulary of encoded instances (it does not depend on the machine). -/
abbrev lang : Language := ⟨fun _ => Empty, Rel⟩

instance : lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The vocabulary for the machine `q` (the same for every machine). -/
abbrev L (_q : Param) : Language := lang

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ## The semantics of `π_M` over an abstract set of objects

The semantics of `Problem.lean` (`Body.Holds`, `IsModel`, `Entails`), with objects of an
arbitrary type `α` and the EDB atoms given by a predicate `F ℓ R a b` (“`R(a, b) ∈ D_ℓ`”). -/

section Generic

variable {α β : Type} {n : ℕ}

/-- `E, ℓ ⊨ φ(ν)`, for the EDB atoms `F` and the IDB atoms `I`. -/
def GHolds (F : ℤ → EDB → α → α → Prop) (I : IDB n → ℤ → α → Prop) (ν : Var → α) :
    Body n → ℤ → Prop
  | .edb R x y, ℓ => F ℓ R (ν x) (ν y)
  | .idb P x, ℓ => I P ℓ (ν x)
  | .and φ ψ, ℓ => GHolds F I ν φ ℓ ∧ GHolds F I ν ψ ℓ
  | .op .next φ, ℓ => GHolds F I ν φ (ℓ + 1)
  | .op .prev φ, ℓ => GHolds F I ν φ (ℓ - 1)
  | .op .dia φ, ℓ => ∃ ℓ' : ℤ, ℓ < ℓ' ∧ GHolds F I ν φ ℓ'
  | .op .diaPast φ, ℓ => ∃ ℓ' : ℤ, ℓ' < ℓ ∧ GHolds F I ν φ ℓ'

/-- The domain: the objects occurring in some EDB atom. -/
def GDom (F : ℤ → EDB → α → α → Prop) (a : α) : Prop :=
  ∃ ℓ R b, F ℓ R a b ∨ F ℓ R b a

/-- A model of the program `prog` over the EDB atoms `F`, given by its IDB atoms `I`. -/
def GIsModel (prog : List (Rule n)) (F : ℤ → EDB → α → α → Prop)
    (I : IDB n → ℤ → α → Prop) : Prop :=
  (∀ P ℓ d, I P ℓ d → GDom F d) ∧
  ∀ r ∈ prog, ∀ ν : Var → α, (∀ v, GDom F (ν v)) →
    ∀ ℓ : ℤ, GHolds F I ν r.body ℓ → I r.head ℓ (ν r.headVar)

/-- `P(d)` holds at `ℓ` in every model of `prog` over the EDB atoms `F`. -/
def GEntails (prog : List (Rule n)) (F : ℤ → EDB → α → α → Prop) (ℓ : ℤ) (P : IDB n)
    (d : α) : Prop :=
  ∀ I : IDB n → ℤ → α → Prop, GIsModel prog F I → I P ℓ d

/-- The EDB atoms of a concrete instance. -/
def factsOf (D : Instance) : ℤ → EDB → ℕ → ℕ → Prop :=
  fun ℓ R a b => D.HasFact ℓ ⟨R, a, b⟩

theorem holds_iff (D : Instance) (I : IDB n → ℤ → ℕ → Prop) (ν : Var → ℕ) (φ : Body n) :
    ∀ ℓ, φ.Holds D I ν ℓ ↔ GHolds (factsOf D) I ν φ ℓ := by
  induction φ with
  | edb R x y => intro ℓ; rfl
  | idb P x => intro ℓ; rfl
  | and φ ψ ih₁ ih₂ =>
    intro ℓ
    exact and_congr (ih₁ ℓ) (ih₂ ℓ)
  | op o φ ih =>
    intro ℓ
    cases o with
    | next => exact ih _
    | prev => exact ih _
    | dia => exact exists_congr fun ℓ' => and_congr Iff.rfl (ih ℓ')
    | diaPast => exact exists_congr fun ℓ' => and_congr Iff.rfl (ih ℓ')

theorem inDomain_iff (D : Instance) (d : ℕ) : D.InDomain d ↔ GDom (factsOf D) d := by
  constructor
  · rintro ⟨s, hs, ⟨R, a, b⟩, hf, hd⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hfact : D.HasFact (D.start + i) ⟨R, a, b⟩ :=
      ⟨i, rfl, D.slices[i], by simp [hi], hf⟩
    rcases hd with rfl | rfl
    · exact ⟨_, R, b, Or.inl hfact⟩
    · exact ⟨_, R, a, Or.inr hfact⟩
  · rintro ⟨ℓ, R, b, ⟨i, -, s, hs, hf⟩ | ⟨i, -, s, hs, hf⟩⟩
    · exact ⟨s, List.mem_of_getElem? hs, _, hf, Or.inl rfl⟩
    · exact ⟨s, List.mem_of_getElem? hs, _, hf, Or.inr rfl⟩

theorem entails_iff (D : Instance) (prog : List (Rule n)) (ℓ : ℤ) (P : IDB n) (d : ℕ) :
    Entails prog D ℓ P d ↔ GEntails prog (factsOf D) ℓ P d := by
  have hm : ∀ I, IsModel prog D I ↔ GIsModel prog (factsOf D) I := fun I => by
    unfold IsModel GIsModel
    refine and_congr (forall₃_congr fun _ _ _ => imp_congr_right fun _ => inDomain_iff D _) ?_
    refine forall₂_congr fun r _ => forall_congr' fun ν => ?_
    refine imp_congr (forall_congr' fun v => inDomain_iff D _) ?_
    exact forall_congr' fun ℓ => imp_congr (holds_iff D I ν r.body ℓ) Iff.rfl
  exact forall_congr' fun I => imp_congr (hm I) Iff.rfl

/-! ### Transfer along a map between the objects -/

section Transfer

variable {Fα : ℤ → EDB → α → α → Prop} {Fβ : ℤ → EDB → β → β → Prop} (g : α → β)

/-- A map from the objects of `Fα` to those of `Fβ`, injective on a set `S` of objects
containing the domain, that is a bijection between the two sets of EDB atoms. -/
structure FactMap (S : α → Prop) (Fα : ℤ → EDB → α → α → Prop) (Fβ : ℤ → EDB → β → β → Prop)
    (g : α → β) : Prop where
  fwd : ∀ ℓ R a b, Fα ℓ R a b → Fβ ℓ R (g a) (g b)
  bwd : ∀ ℓ R x y, Fβ ℓ R x y → ∃ a b, g a = x ∧ g b = y ∧ Fα ℓ R a b
  dom : ∀ a, GDom Fα a → S a
  inj : ∀ a a', S a → S a' → g a = g a' → a = a'

variable {g} {S : α → Prop}

theorem FactMap.dom_iff (h : FactMap S Fα Fβ g) (a : α) (ha : S a) :
    GDom Fβ (g a) ↔ GDom Fα a := by
  constructor
  · rintro ⟨ℓ, R, y, hf | hf⟩
    · obtain ⟨a', b', ha', -, hf'⟩ := h.bwd _ _ _ _ hf
      have hd : GDom Fα a' := ⟨ℓ, R, b', Or.inl hf'⟩
      rw [← h.inj a' a (h.dom _ hd) ha ha']
      exact hd
    · obtain ⟨a', b', -, hb', hf'⟩ := h.bwd _ _ _ _ hf
      have hd : GDom Fα b' := ⟨ℓ, R, a', Or.inr hf'⟩
      rw [← h.inj b' a (h.dom _ hd) ha hb']
      exact hd
  · rintro ⟨ℓ, R, b, hf | hf⟩
    · exact ⟨ℓ, R, g b, Or.inl (h.fwd _ _ _ _ hf)⟩
    · exact ⟨ℓ, R, g b, Or.inr (h.fwd _ _ _ _ hf)⟩

theorem FactMap.dom_inv (h : FactMap S Fα Fβ g) (y : β) (hy : GDom Fβ y) :
    ∃ a, g a = y ∧ GDom Fα a := by
  obtain ⟨ℓ, R, z, hf | hf⟩ := hy
  · obtain ⟨a, b, ha, -, hf'⟩ := h.bwd _ _ _ _ hf
    exact ⟨a, ha, ℓ, R, b, Or.inl hf'⟩
  · obtain ⟨a, b, -, hb, hf'⟩ := h.bwd _ _ _ _ hf
    exact ⟨b, hb, ℓ, R, a, Or.inr hf'⟩

theorem FactMap.holds_fwd (h : FactMap S Fα Fβ g) (Iα : IDB n → ℤ → α → Prop)
    (Iβ : IDB n → ℤ → β → Prop) (hI : ∀ P ℓ a, Iα P ℓ a → Iβ P ℓ (g a)) (ν : Var → α)
    (φ : Body n) : ∀ ℓ, GHolds Fα Iα ν φ ℓ → GHolds Fβ Iβ (g ∘ ν) φ ℓ := by
  induction φ with
  | edb R x y => intro ℓ hf; exact h.fwd _ _ _ _ hf
  | idb P x => intro ℓ hf; exact hI _ _ _ hf
  | and φ ψ ih₁ ih₂ => intro ℓ hf; exact ⟨ih₁ ℓ hf.1, ih₂ ℓ hf.2⟩
  | op o φ ih =>
    intro ℓ hf
    cases o with
    | next => exact ih _ hf
    | prev => exact ih _ hf
    | dia => obtain ⟨ℓ', h1, h2⟩ := hf; exact ⟨ℓ', h1, ih ℓ' h2⟩
    | diaPast => obtain ⟨ℓ', h1, h2⟩ := hf; exact ⟨ℓ', h1, ih ℓ' h2⟩

theorem FactMap.holds_bwd (h : FactMap S Fα Fβ g) (Iα : IDB n → ℤ → α → Prop)
    (Iβ : IDB n → ℤ → β → Prop) (ν : Var → α) (hν : ∀ v, S (ν v))
    (hI : ∀ P ℓ v, Iβ P ℓ (g (ν v)) → Iα P ℓ (ν v))
    (φ : Body n) : ∀ ℓ, GHolds Fβ Iβ (g ∘ ν) φ ℓ → GHolds Fα Iα ν φ ℓ := by
  induction φ with
  | edb R x y =>
    intro ℓ hf
    obtain ⟨a, b, ha, hb, hf'⟩ := h.bwd _ _ _ _ hf
    have hda : GDom Fα a := ⟨ℓ, R, b, Or.inl hf'⟩
    have hdb : GDom Fα b := ⟨ℓ, R, a, Or.inr hf'⟩
    show Fα ℓ R (ν x) (ν y)
    rw [← h.inj a (ν x) (h.dom _ hda) (hν x) ha, ← h.inj b (ν y) (h.dom _ hdb) (hν y) hb]
    exact hf'
  | idb P x => intro ℓ hf; exact hI _ _ _ hf
  | and φ ψ ih₁ ih₂ => intro ℓ hf; exact ⟨ih₁ ℓ hf.1, ih₂ ℓ hf.2⟩
  | op o φ ih =>
    intro ℓ hf
    cases o with
    | next => exact ih _ hf
    | prev => exact ih _ hf
    | dia => obtain ⟨ℓ', h1, h2⟩ := hf; exact ⟨ℓ', h1, ih ℓ' h2⟩
    | diaPast => obtain ⟨ℓ', h1, h2⟩ := hf; exact ⟨ℓ', h1, ih ℓ' h2⟩

/-- Entailment is preserved by a bijection between the EDB atoms. -/
theorem FactMap.entails_iff (h : FactMap S Fα Fβ g) (prog : List (Rule n)) (ℓ : ℤ) (P : IDB n)
    (a : α) (ha : S a) : GEntails prog Fβ ℓ P (g a) ↔ GEntails prog Fα ℓ P a := by
  constructor
  · intro hent Iα hIα
    let Iβ : IDB n → ℤ → β → Prop := fun P ℓ y => ∃ x, GDom Fα x ∧ g x = y ∧ Iα P ℓ x
    have hIβ : GIsModel prog Fβ Iβ := by
      refine ⟨fun P ℓ y ⟨x, hx, hxy, _⟩ => hxy ▸ (h.dom_iff x (h.dom _ hx)).mpr hx, ?_⟩
      intro r hr νβ hνβ ℓ hb
      choose νa hνa using fun v => h.dom_inv (νβ v) (hνβ v)
      have hcomp : g ∘ νa = νβ := funext fun v => (hνa v).1
      rw [← hcomp] at hb ⊢
      have hbody := h.holds_bwd Iα Iβ νa (fun v => h.dom _ (hνa v).2)
        (fun P ℓ v ⟨x, hx, hxg, hix⟩ => by
          rw [← h.inj x (νa v) (h.dom _ hx) (h.dom _ (hνa v).2) hxg]; exact hix) r.body ℓ hb
      exact ⟨νa r.headVar, (hνa _).2, rfl, hIα.2 r hr νa (fun v => (hνa v).2) ℓ hbody⟩
    obtain ⟨x, hx, hxg, hix⟩ := hent Iβ hIβ
    rw [← h.inj x a (h.dom _ hx) ha hxg]
    exact hix
  · intro hent Iβ hIβ
    let Iα : IDB n → ℤ → α → Prop := fun P ℓ x => GDom Fα x ∧ Iβ P ℓ (g x)
    have hIα : GIsModel prog Fα Iα := by
      refine ⟨fun P ℓ x hx => hx.1, ?_⟩
      intro r hr ν hν ℓ hb
      have hbody := h.holds_fwd Iα Iβ (fun P ℓ a hx => hx.2) ν r.body ℓ hb
      exact ⟨hν _, hIβ.2 r hr (g ∘ ν) (fun v => (h.dom_iff _ (h.dom _ (hν v))).mpr (hν v)) ℓ
        hbody⟩
    exact (hent Iα hIα).2

end Transfer

end Generic

/-! ## The problem on structures -/

section Structure

variable (A : Type) [lang.Structure A]

/-- A unary relation of the vocabulary. -/
def R1 (r : Rel 1) (a : A) : Prop := RelMap (L := lang) r ![a]

/-- A binary relation of the vocabulary. -/
def R2 (r : Rel 2) (a b : A) : Prop := RelMap (L := lang) r ![a, b]

/-- A nullary relation of the vocabulary. -/
def R0 (r : Rel 0) : Prop := RelMap (L := lang) (M := A) r ![]

/-- The number of time points, i.e., of slices. -/
noncomputable def nTime : ℕ := Set.ncard {t : A | R1 A .time t}

/-- The rank of a time point: the number of time points strictly before it. -/
noncomputable def tRank (t : A) : ℕ := bitRank (R2 A .tle) (R1 A .time) t

open Classical in
/-- An integer written in binary over the bit positions: the sign is given by the nullary
relation `neg`, the absolute value by the bits `bit`. -/
noncomputable def numVal (neg : Rel 0) (bit : Rel 1) : ℤ :=
  (if R0 A neg then -1 else 1) * (binNum (R2 A .ple) (R1 A .pos) (R1 A bit) : ℤ)

/-- The first timestamp `l` of the temporal database. -/
noncomputable def startV : ℤ := numVal A .startNeg .startBit

/-- The queried timestamp. -/
noncomputable def timeV : ℤ := numVal A .timeNeg .timeBit

/-- The EDB atoms of the temporal database carried by the structure: `R(a, b) ∈ D_ℓ` when some
occurrence of kind `R` with arguments `a` and `b` lies at a time point `t` with
`l + rank t = ℓ`. -/
def SFact (ℓ : ℤ) (R : EDB) (a b : A) : Prop :=
  ∃ f t, R1 A .occ f ∧ R1 A (.kind R) f ∧ R2 A .at f t ∧ R1 A .time t ∧
    startV A + (tRank A t : ℤ) = ℓ ∧ R2 A .arg1 f a ∧ R2 A .arg2 f b

/-- The answering problem on a structure: the database has at least two slices, the queried
timestamp lies in `tem(D) = [l, l + #slices - 1]`, and some queried object belongs to the
domain and is a certain answer: `D, π_M, ℓ ⊨ G(d)`. -/
def SHolds (M : TwoCounterMachine) : Prop :=
  2 ≤ nTime A ∧ startV A ≤ timeV A ∧ timeV A < startV A + (nTime A : ℤ) ∧
    ∃ o, R1 A .qobj o ∧ GDom (SFact A) o ∧ GEntails (piM M) (SFact A) (timeV A) .G o

section Iso

variable {A} {B : Type} [lang.Structure B] (e : A ≃[lang] B)
include e

theorem r1_iso (r : Rel 1) (a : A) : R1 A r a ↔ R1 B r (e a) :=
  relMap_equiv₁ e r a

theorem r2_iso (r : Rel 2) (a b : A) : R2 A r a b ↔ R2 B r (e a) (e b) :=
  relMap_equiv₂ e r a b

theorem r0_iso (r : Rel 0) : R0 A r ↔ R0 B r := by
  have h := StrongHomClass.map_rel e (r : lang.Relations 0) ![]
  have hv : (e ∘ ![] : Fin 0 → B) = ![] := Subsingleton.elim _ _
  rw [hv] at h
  exact h.symm

theorem nTime_iso : nTime A = nTime B :=
  ncard_setOf_equiv e.toEquiv fun t => r1_iso e .time t

theorem tRank_iso (t : A) : tRank A t = tRank B (e t) := by
  refine ncard_setOf_equiv e.toEquiv fun q => ?_
  change (R1 A .time q ∧ R2 A .tle q t ∧ q ≠ t) ↔
    (R1 B .time (e q) ∧ R2 B .tle (e q) (e t) ∧ e q ≠ e t)
  rw [r1_iso e, r2_iso e, e.injective.ne_iff]

theorem numVal_iso (neg : Rel 0) (bit : Rel 1) : numVal A neg bit = numVal B neg bit := by
  unfold numVal
  rw [binNum_equiv e.toEquiv (LeA := R2 B .ple) (PosnA := R1 B .pos) (bA := R1 B bit)
    (fun a b => r2_iso e .ple a b) (fun a => r1_iso e .pos a) (fun a => r1_iso e bit a)]
  have h0 := r0_iso e neg
  by_cases h : R0 A neg
  · simp [h, h0.mp h]
  · simp [h, mt h0.mpr h]

theorem sFact_iso (ℓ : ℤ) (R : EDB) (a b : A) : SFact A ℓ R a b ↔ SFact B ℓ R (e a) (e b) := by
  unfold SFact startV
  rw [numVal_iso e]
  constructor
  · rintro ⟨f, t, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨e f, e t, (r1_iso e _ _).mp h1, (r1_iso e _ _).mp h2, (r2_iso e _ _ _).mp h3,
      (r1_iso e _ _).mp h4, by rw [← tRank_iso e]; exact h5, (r2_iso e _ _ _).mp h6,
      (r2_iso e _ _ _).mp h7⟩
  · rintro ⟨f, t, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨f, rfl⟩ := e.surjective f
    obtain ⟨t, rfl⟩ := e.surjective t
    exact ⟨f, t, (r1_iso e _ _).mpr h1, (r1_iso e _ _).mpr h2, (r2_iso e _ _ _).mpr h3,
      (r1_iso e _ _).mpr h4, by rw [tRank_iso e]; exact h5, (r2_iso e _ _ _).mpr h6,
      (r2_iso e _ _ _).mpr h7⟩

theorem factMap_iso : FactMap (fun _ => True) (SFact A) (SFact B) e where
  fwd ℓ R a b h := (sFact_iso e ℓ R a b).mp h
  bwd ℓ R x y h := ⟨e.symm x, e.symm y, by simp, by simp,
    (sFact_iso e ℓ R _ _).mpr (by simpa using h)⟩
  dom _ _ := trivial
  inj a a' _ _ h := e.injective h

theorem sHolds_iso (M : TwoCounterMachine) : SHolds A M ↔ SHolds B M := by
  unfold SHolds timeV startV
  rw [nTime_iso e, numVal_iso e, numVal_iso e]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · rintro ⟨o, h1, h2, h3⟩
    exact ⟨e o, (r1_iso e _ _).mp h1, ((factMap_iso e).dom_iff o trivial).mpr h2,
      ((factMap_iso e).entails_iff _ _ _ o trivial).mpr h3⟩
  · rintro ⟨o, h1, h2, h3⟩
    obtain ⟨o, rfl⟩ := e.surjective o
    exact ⟨o, (r1_iso e _ _).mpr h1, ((factMap_iso e).dom_iff o trivial).mp h2,
      ((factMap_iso e).entails_iff _ _ _ o trivial).mp h3⟩

end Iso

end Structure

/-- The answering problem of `(π_M, G)` on finite structures of the vocabulary `L q`. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds := fun A _ => SHolds A q.1
  iso_invariant := fun e => sHolds_iso e q.1

/-! ## The encoding -/

/-- The atom occurrences of the slices `ss`, the first of which has index `i`: pairs of a slice
index and an atom, in the order of the slice lists (repetitions included). -/
def occsFrom : ℕ → List (List Fact) → List (ℕ × Fact)
  | _, [] => []
  | i, s :: ss => s.map (fun f => (i, f)) ++ occsFrom (i + 1) ss

/-- The atom occurrences of an instance: pairs of a slice index (`0` for the first slice) and
an atom of that slice. -/
def occs (D : Instance) : List (ℕ × Fact) := occsFrom 0 D.slices

/-- The object names of an instance: the queried object, then the arguments of the atom
occurrences, without repetitions. -/
def objs (D : Instance) : List ℕ :=
  (D.obj :: (occs D).flatMap fun p => [p.2.arg₁, p.2.arg₂]).dedup

/-- The largest number of an instance: the absolute values of `l` and `ℓ` and the object names. -/
def bigNum (D : Instance) : ℕ := (D.start.natAbs :: D.time.natAbs :: objs D).foldr max 0

/-- The number of bit positions: the bit length of the largest number of the instance. -/
def width (D : Instance) : ℕ := natBits (bigNum D)

/-- The universe of the encoding of an instance: time points, objects, atom occurrences and bit
positions. -/
abbrev Univ (D : Instance) : Type :=
  Fin D.slices.length ⊕ Fin (objs D).length ⊕ Fin (occs D).length ⊕ Fin (width D)

/-- The relations of the encoding of an instance. -/
def relBool (D : Instance) : ∀ {n}, Rel n → (Fin n → Univ D) → Bool
  | _, .time, x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .obj, x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .occ, x => match x 0 with
    | .inr (.inr (.inl _)) => true
    | _ => false
  | _, .pos, x => match x 0 with
    | .inr (.inr (.inr _)) => true
    | _ => false
  | _, .kind R, x => match x 0 with
    | .inr (.inr (.inl f)) => decide ((occs D)[f].2.rel = R)
    | _ => false
  | _, .qobj, x => match x 0 with
    | .inr (.inl o) => decide ((objs D)[o] = D.obj)
    | _ => false
  | _, .startBit, x => match x 0 with
    | .inr (.inr (.inr p)) => D.start.natAbs.testBit p
    | _ => false
  | _, .timeBit, x => match x 0 with
    | .inr (.inr (.inr p)) => D.time.natAbs.testBit p
    | _ => false
  | _, .tle, x => match x 0, x 1 with
    | .inl t, .inl t' => decide (t ≤ t')
    | _, _ => false
  | _, .ple, x => match x 0, x 1 with
    | .inr (.inr (.inr p)), .inr (.inr (.inr p')) => decide (p ≤ p')
    | _, _ => false
  | _, .at, x => match x 0, x 1 with
    | .inr (.inr (.inl f)), .inl t => decide ((occs D)[f].1 = t)
    | _, _ => false
  | _, .arg1, x => match x 0, x 1 with
    | .inr (.inr (.inl f)), .inr (.inl o) => decide ((objs D)[o] = (occs D)[f].2.arg₁)
    | _, _ => false
  | _, .arg2, x => match x 0, x 1 with
    | .inr (.inr (.inl f)), .inr (.inl o) => decide ((objs D)[o] = (occs D)[f].2.arg₂)
    | _, _ => false
  | _, .nameBit, x => match x 0, x 1 with
    | .inr (.inl o), .inr (.inr (.inr p)) => (objs D)[o].testBit p
    | _, _ => false
  | _, .startNeg, _ => decide (D.start < 0)
  | _, .timeNeg, _ => decide (D.time < 0)

/-! ### Size bounds -/

theorem length_occsFrom : ∀ (ss : List (List Fact)) (i : ℕ),
    (occsFrom i ss).length = (ss.map List.length).sum
  | [], _ => rfl
  | s :: ss, i => by simp [occsFrom, length_occsFrom ss (i + 1)]

theorem sum_occsFrom (w : Fact → ℕ) : ∀ (ss : List (List Fact)) (i : ℕ),
    ((occsFrom i ss).map fun p => w p.2).sum = (ss.map fun s => (s.map w).sum).sum
  | [], _ => rfl
  | s :: ss, i => by
    simp [occsFrom, sum_occsFrom w ss (i + 1), Function.comp_def]

theorem mem_occsFrom : ∀ (ss : List (List Fact)) (i j : ℕ) (f : Fact),
    (j, f) ∈ occsFrom i ss ↔ ∃ k, j = i + k ∧ ∃ s, ss[k]? = some s ∧ f ∈ s
  | [], i, j, f => by simp [occsFrom]
  | s :: ss, i, j, f => by
    simp only [occsFrom, List.mem_append, List.mem_map, Prod.mk.injEq, mem_occsFrom ss]
    constructor
    · rintro (⟨f', hf', rfl, rfl⟩ | ⟨k, rfl, s', hs', hf'⟩)
      · exact ⟨0, by simp, s, by simp, hf'⟩
      · exact ⟨k + 1, by omega, s', by simpa using hs', hf'⟩
    · rintro ⟨k, rfl, s', hs', hf'⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs'
        subst hs'
        exact Or.inl ⟨f, hf', by simp, rfl⟩
      | succ k => exact Or.inr ⟨k, by omega, s', by simpa using hs', hf'⟩

theorem mem_occs (D : Instance) (j : ℕ) (f : Fact) :
    (j, f) ∈ occs D ↔ ∃ s, D.slices[j]? = some s ∧ f ∈ s := by
  rw [occs, mem_occsFrom]
  simp

theorem le_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0
  | [], _, h => absurd h (by simp)
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max l x h) (le_max_right _ _)

theorem natBits_mono {a b : ℕ} (h : a ≤ b) : natBits a ≤ natBits b :=
  max_le_max le_rfl (Nat.size_le_size h)

theorem natBits_max (a b : ℕ) : natBits (max a b) ≤ natBits a + natBits b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem natBits_foldr_max : ∀ l : List ℕ, natBits (l.foldr max 0) ≤ (l.map natBits).sum + 1
  | [] => by simp [natBits]
  | a :: l => by
    have := natBits_foldr_max l
    have := natBits_max a (l.foldr max 0)
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    omega

theorem lt_two_pow_width {D : Instance} {w : ℕ} (h : w ≤ bigNum D) : w < 2 ^ width D :=
  lt_of_lt_of_le (Nat.lt_size_self w)
    (Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.size_le_size h) (le_max_right _ _)))

theorem mem_objs (D : Instance) (x : ℕ) :
    x ∈ objs D ↔ x = D.obj ∨ ∃ p ∈ occs D, p.2.arg₁ = x ∨ p.2.arg₂ = x := by
  simp only [objs, List.mem_dedup, List.mem_cons, List.mem_flatMap]
  refine or_congr Iff.rfl (exists_congr fun p => and_congr Iff.rfl ?_)
  simp [eq_comm]

/-- The total size of the atoms of the slices. -/
def atomSize (D : Instance) : ℕ := (D.slices.map fun s => (s.map factSize).sum).sum

theorem size_eq (D : Instance) :
    size D = intBits D.start + (D.slices.length + atomSize D) + natBits D.obj +
      intBits D.time := by
  unfold size atomSize
  congr 2
  induction D.slices with
  | nil => rfl
  | cons s ss ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem atomSize_eq (D : Instance) : atomSize D = ((occs D).map fun p => factSize p.2).sum :=
  (sum_occsFrom factSize D.slices 0).symm

theorem length_occs_le (D : Instance) : (occs D).length ≤ atomSize D := by
  rw [atomSize_eq]
  have : ∀ l : List (ℕ × Fact), l.length ≤ (l.map fun p => factSize p.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have : 1 ≤ factSize a.2 := by unfold factSize; omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact this _

theorem length_args (l : List (ℕ × Fact)) :
    (l.flatMap fun p => [p.2.arg₁, p.2.arg₂]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega

theorem sum_args_le (l : List (ℕ × Fact)) :
    ((l.flatMap fun p => [p.2.arg₁, p.2.arg₂]).map natBits).sum ≤
      (l.map fun p => factSize p.2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have : natBits a.2.arg₁ + natBits a.2.arg₂ ≤ factSize a.2 := by unfold factSize; omega
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil] at ih ⊢
    omega

theorem length_objs_le (D : Instance) : (objs D).length ≤ 1 + 2 * (occs D).length := by
  have h := (List.dedup_sublist (D.obj :: (occs D).flatMap fun p => [p.2.arg₁, p.2.arg₂])).length_le
  simp only [objs, List.length_cons, length_args] at h ⊢
  omega

theorem sum_objs_le (D : Instance) :
    ((objs D).map natBits).sum ≤ natBits D.obj + atomSize D := by
  have h := ((List.dedup_sublist (D.obj :: (occs D).flatMap fun p => [p.2.arg₁, p.2.arg₂])).map
    natBits).sum_le_sum (fun _ _ => Nat.zero_le _)
  refine le_trans h ?_
  rw [atomSize_eq, List.map_cons, List.sum_cons]
  exact Nat.add_le_add_left (sum_args_le _) _

theorem width_le_size (D : Instance) : width D ≤ size D := by
  have h1 := natBits_foldr_max (D.start.natAbs :: D.time.natAbs :: objs D)
  have h2 := sum_objs_le D
  rw [size_eq]
  simp only [List.map_cons, List.sum_cons] at h1
  unfold width bigNum intBits
  omega

theorem natBits_le_width {D : Instance} {w : ℕ} (h : w ≤ bigNum D) : natBits w ≤ width D :=
  natBits_mono h

theorem obj_le_bigNum (D : Instance) {x : ℕ} (hx : x ∈ objs D) : x ≤ bigNum D :=
  le_foldr_max _ _ (by simp [hx])

theorem sum_le_length_mul (l : List (ℕ × Fact)) (k : ℕ) (h : ∀ p ∈ l, factSize p.2 ≤ k) :
    (l.map fun p => factSize p.2).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun p hp => h p (by simp [hp])
    rw [Nat.succ_mul]
    omega

theorem atomSize_le (D : Instance) :
    atomSize D ≤ (occs D).length * (1 + 2 * width D) := by
  rw [atomSize_eq]
  refine sum_le_length_mul _ _ fun p hp => ?_
  have h1 : p.2.arg₁ ≤ bigNum D :=
    obj_le_bigNum D ((mem_objs D _).mpr (Or.inr ⟨p, hp, Or.inl rfl⟩))
  have h2 : p.2.arg₂ ≤ bigNum D :=
    obj_le_bigNum D ((mem_objs D _).mpr (Or.inr ⟨p, hp, Or.inr rfl⟩))
  have := natBits_le_width h1
  have := natBits_le_width h2
  unfold factSize
  omega

theorem size_arith (a b c w A s t o : ℕ) (hA : A ≤ c * (1 + 2 * w)) (hs : s ≤ w) (ht : t ≤ w)
    (ho : o ≤ w) : 1 + s + (a + A) + o + (1 + t) ≤ 5 * (a + b + c + w + 1) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = a + b + c + w + 1 := ⟨_, rfl⟩
  rw [← hN, sq]
  have hc : c * (1 + 2 * w) = c + 2 * (c * w) := by ring
  have hcw : c * w ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have hX : N ≤ N * N := Nat.le_mul_self _
  omega

theorem card_univ (D : Instance) :
    Nat.card (Univ D) = D.slices.length + (objs D).length + (occs D).length + width D := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum]
  omega

/-- The encoding of the instances of the answering problem. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun D {_} R => relBool D R
  card_le := Encoding.linear_bound (c := 5) fun D => by
    rw [card_univ]
    have h1 := length_occs_le D
    have h2 := length_objs_le D
    have h3 := width_le_size D
    have h4 := size_eq D
    omega
  le_card := ⟨5, 2, fun D => by
    rw [card_univ, size_eq]
    have hs : natBits D.start.natAbs ≤ width D := natBits_le_width (le_foldr_max _ _ (by simp))
    have ht : natBits D.time.natAbs ≤ width D := natBits_le_width (le_foldr_max _ _ (by simp))
    have ho : natBits D.obj ≤ width D :=
      natBits_le_width (obj_le_bigNum D ((mem_objs D _).mpr (Or.inl rfl)))
    exact size_arith _ _ _ _ _ _ _ _ (atomSize_le D) hs ht ho⟩

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ## Well-formedness -/

section WF

/-- A unary atom on a bound variable. -/
def fa1 {k : ℕ} (r : Rel 1) (x : Fin k) : lang.BoundedFormula Empty k :=
  Relations.boundedFormula₁ (r : lang.Relations 1) (&x)

/-- A binary atom on bound variables. -/
def fa2 {k : ℕ} (r : Rel 2) (x y : Fin k) : lang.BoundedFormula Empty k :=
  Relations.boundedFormula₂ (r : lang.Relations 2) (&x) (&y)

/-- A nullary atom. -/
def fa0 {k : ℕ} (r : Rel 0) : lang.BoundedFormula Empty k :=
  Relations.boundedFormula (r : lang.Relations 0) ![]

/-- Equality of bound variables. -/
def feq {k : ℕ} (x y : Fin k) : lang.BoundedFormula Empty k := Term.bdEqual (&x) (&y)

/-- The kinds `T`, `U₁`, `U₂`. -/
abbrev kT : Rel 1 := .kind .T
/-- The kind `U₁`. -/
abbrev kU1 : Rel 1 := .kind (.U .one)
/-- The kind `U₂`. -/
abbrev kU2 : Rel 1 := .kind (.U .two)

/-- Every element has exactly one sort. -/
noncomputable def wfSorts : lang.Sentence :=
  ∀' ((fa1 .time 0 ⊔ fa1 .obj 0 ⊔ fa1 .occ 0 ⊔ fa1 .pos 0) ⊓
    ∼(fa1 .time 0 ⊓ fa1 .obj 0) ⊓ ∼(fa1 .time 0 ⊓ fa1 .occ 0) ⊓ ∼(fa1 .time 0 ⊓ fa1 .pos 0) ⊓
    ∼(fa1 .obj 0 ⊓ fa1 .occ 0) ⊓ ∼(fa1 .obj 0 ⊓ fa1 .pos 0) ⊓ ∼(fa1 .occ 0 ⊓ fa1 .pos 0))

/-- The unary relations are typed: kinds on occurrences, `qobj` on objects, `startBit` and
`timeBit` on positions. -/
noncomputable def wfTyped1 : lang.Sentence :=
  ∀' (((fa1 kT 0 ⊔ fa1 kU1 0 ⊔ fa1 kU2 0) ⟹ fa1 .occ 0) ⊓ (fa1 .qobj 0 ⟹ fa1 .obj 0) ⊓
    ((fa1 .startBit 0 ⊔ fa1 .timeBit 0) ⟹ fa1 .pos 0))

/-- The binary relations are typed. -/
noncomputable def wfTyped2 : lang.Sentence :=
  ∀' ∀' ((fa2 .tle 0 1 ⟹ fa1 .time 0 ⊓ fa1 .time 1) ⊓ (fa2 .ple 0 1 ⟹ fa1 .pos 0 ⊓ fa1 .pos 1) ⊓
    (fa2 .at 0 1 ⟹ fa1 .occ 0 ⊓ fa1 .time 1) ⊓ (fa2 .arg1 0 1 ⟹ fa1 .occ 0 ⊓ fa1 .obj 1) ⊓
    (fa2 .arg2 0 1 ⟹ fa1 .occ 0 ⊓ fa1 .obj 1) ⊓ (fa2 .nameBit 0 1 ⟹ fa1 .obj 0 ⊓ fa1 .pos 1))

/-- `le` is a linear order on the elements of sort `srt`. -/
noncomputable def wfOrder (srt : Rel 1) (le : Rel 2) : lang.Sentence :=
  (∀' (fa1 srt 0 ⟹ fa2 le 0 0)) ⊓
  (∀' ∀' ∀' ((fa2 le 0 1 ⊓ fa2 le 1 2) ⟹ fa2 le 0 2)) ⊓
  (∀' ∀' ((fa2 le 0 1 ⊓ fa2 le 1 0) ⟹ feq 0 1)) ⊓
  (∀' ∀' ((fa1 srt 0 ⊓ fa1 srt 1) ⟹ (fa2 le 0 1 ⊔ fa2 le 1 0)))

/-- Every occurrence has exactly one `r`-successor (its time point, or an argument). -/
noncomputable def wfFun (r : Rel 2) : lang.Sentence :=
  ∀' (fa1 .occ 0 ⟹ ∃' (fa2 r 0 1 ⊓ ∀' (fa2 r 0 2 ⟹ feq 2 1)))

/-- Every occurrence has exactly one kind. -/
noncomputable def wfKind : lang.Sentence :=
  ∀' (fa1 .occ 0 ⟹ ((fa1 kT 0 ⊔ fa1 kU1 0 ⊔ fa1 kU2 0) ⊓ ∼(fa1 kT 0 ⊓ fa1 kU1 0) ⊓
    ∼(fa1 kT 0 ⊓ fa1 kU2 0) ⊓ ∼(fa1 kU1 0 ⊓ fa1 kU2 0)))

/-- Distinct objects have distinct names. -/
noncomputable def wfNames : lang.Sentence :=
  ∀' ∀' ((fa1 .obj 0 ⊓ fa1 .obj 1 ⊓ ∀' (fa1 .pos 2 ⟹ (fa2 .nameBit 0 2 ⇔ fa2 .nameBit 1 2)))
    ⟹ feq 0 1)

/-- Exactly one object is queried. -/
noncomputable def wfQuery : lang.Sentence :=
  ∃' (fa1 .qobj 0 ⊓ ∀' (fa1 .qobj 1 ⟹ feq 1 0))

/-- Every object is the queried object or an argument of an occurrence. -/
noncomputable def wfUsed : lang.Sentence :=
  ∀' (fa1 .obj 0 ⟹ (fa1 .qobj 0 ⊔ ∃' (fa2 .arg1 1 0 ⊔ fa2 .arg2 1 0)))

/-- A negative number has a nonzero absolute value. -/
noncomputable def wfSign (neg : Rel 0) (bit : Rel 1) : lang.Sentence :=
  fa0 neg ⟹ ∃' fa1 bit 0

/-- The well-formedness sentence: the conjunction of all the conditions above. -/
noncomputable def wfLang : lang.Sentence :=
  wfSorts ⊓ wfTyped1 ⊓ wfTyped2 ⊓ wfOrder .time .tle ⊓ wfOrder .pos .ple ⊓ wfFun .at ⊓
    wfFun .arg1 ⊓ wfFun .arg2 ⊓ wfKind ⊓ wfNames ⊓ wfQuery ⊓ wfUsed ⊓
    wfSign .startNeg .startBit ⊓ wfSign .timeNeg .timeBit

variable (A : Type) [lang.Structure A]

/-- The meaning of `wfSorts`. -/
def WSorts : Prop := ∀ x : A,
  (R1 A .time x ∨ R1 A .obj x ∨ R1 A .occ x ∨ R1 A .pos x) ∧ ¬(R1 A .time x ∧ R1 A .obj x) ∧
    ¬(R1 A .time x ∧ R1 A .occ x) ∧ ¬(R1 A .time x ∧ R1 A .pos x) ∧
    ¬(R1 A .obj x ∧ R1 A .occ x) ∧ ¬(R1 A .obj x ∧ R1 A .pos x) ∧ ¬(R1 A .occ x ∧ R1 A .pos x)

theorem realize_wfSorts : A ⊨ wfSorts ↔ WSorts A := by
  simp [wfSorts, WSorts, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, R1, or_assoc,
    and_assoc]

/-- The meaning of `wfTyped1`. -/
def WTyped1 : Prop := ∀ x : A,
  ((R1 A kT x ∨ R1 A kU1 x ∨ R1 A kU2 x) → R1 A .occ x) ∧ (R1 A .qobj x → R1 A .obj x) ∧
    ((R1 A .startBit x ∨ R1 A .timeBit x) → R1 A .pos x)

theorem realize_wfTyped1 : A ⊨ wfTyped1 ↔ WTyped1 A := by
  simp [wfTyped1, WTyped1, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, R1, or_assoc,
    and_assoc]

/-- The meaning of `wfTyped2`. -/
def WTyped2 : Prop := ∀ x y : A,
  (R2 A .tle x y → R1 A .time x ∧ R1 A .time y) ∧ (R2 A .ple x y → R1 A .pos x ∧ R1 A .pos y) ∧
    (R2 A .at x y → R1 A .occ x ∧ R1 A .time y) ∧ (R2 A .arg1 x y → R1 A .occ x ∧ R1 A .obj y) ∧
    (R2 A .arg2 x y → R1 A .occ x ∧ R1 A .obj y) ∧
    (R2 A .nameBit x y → R1 A .obj x ∧ R1 A .pos y)

theorem realize_wfTyped2 : A ⊨ wfTyped2 ↔ WTyped2 A := by
  simp [wfTyped2, WTyped2, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, fa2, R1, R2,
    and_assoc]

/-- The meaning of `wfOrder`. -/
def WOrder (srt : Rel 1) (le : Rel 2) : Prop :=
  (∀ x : A, R1 A srt x → R2 A le x x) ∧ (∀ x y z : A, R2 A le x y → R2 A le y z → R2 A le x z) ∧
    (∀ x y : A, R2 A le x y → R2 A le y x → x = y) ∧
    (∀ x y : A, R1 A srt x → R1 A srt y → R2 A le x y ∨ R2 A le y x)

theorem realize_wfOrder (srt : Rel 1) (le : Rel 2) :
    A ⊨ wfOrder srt le ↔ WOrder A srt le := by
  simp [wfOrder, WOrder, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, fa2, feq, R1, R2,
    and_assoc]

/-- The meaning of `wfFun`. -/
def WFun (r : Rel 2) : Prop :=
  ∀ f : A, R1 A .occ f → ∃ y, R2 A r f y ∧ ∀ y', R2 A r f y' → y' = y

theorem realize_wfFun (r : Rel 2) : A ⊨ wfFun r ↔ WFun A r := by
  simp [wfFun, WFun, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, fa2, feq, R1, R2]

/-- The meaning of `wfKind`. -/
def WKind : Prop := ∀ f : A, R1 A .occ f →
  (R1 A kT f ∨ R1 A kU1 f ∨ R1 A kU2 f) ∧ ¬(R1 A kT f ∧ R1 A kU1 f) ∧
    ¬(R1 A kT f ∧ R1 A kU2 f) ∧ ¬(R1 A kU1 f ∧ R1 A kU2 f)

theorem realize_wfKind : A ⊨ wfKind ↔ WKind A := by
  simp [wfKind, WKind, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, R1, or_assoc,
    and_assoc]

/-- The meaning of `wfNames`. -/
def WNames : Prop := ∀ x y : A, R1 A .obj x → R1 A .obj y →
  (∀ p, R1 A .pos p → (R2 A .nameBit x p ↔ R2 A .nameBit y p)) → x = y

theorem realize_wfNames : A ⊨ wfNames ↔ WNames A := by
  simp [wfNames, WNames, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, fa2, feq, R1, R2,
    and_imp]

/-- The meaning of `wfQuery`. -/
def WQuery : Prop := ∃ x : A, R1 A .qobj x ∧ ∀ y, R1 A .qobj y → y = x

theorem realize_wfQuery : A ⊨ wfQuery ↔ WQuery A := by
  simp [wfQuery, WQuery, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, feq, R1]

/-- The meaning of `wfUsed`. -/
def WUsed : Prop :=
  ∀ x : A, R1 A .obj x → R1 A .qobj x ∨ ∃ f, R2 A .arg1 f x ∨ R2 A .arg2 f x

theorem realize_wfUsed : A ⊨ wfUsed ↔ WUsed A := by
  simp [wfUsed, WUsed, Sentence.Realize, Formula.Realize, Fin.snoc, fa1, fa2, R1, R2]

/-- The meaning of `wfSign`. -/
def WSign (neg : Rel 0) (bit : Rel 1) : Prop := R0 A neg → ∃ p, R1 A bit p

theorem realize_wfSign (neg : Rel 0) (bit : Rel 1) : A ⊨ wfSign neg bit ↔ WSign A neg bit := by
  simp only [wfSign, WSign, Sentence.Realize, Formula.Realize, fa0, fa1, R0, R1,
    BoundedFormula.realize_imp, BoundedFormula.realize_rel, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel₁]
  have h : ∀ v : Fin 0 → A, (v : Fin 0 → A) = ![] := fun v => Subsingleton.elim _ _
  simp [h]

/-- The meaning of the well-formedness sentence. -/
structure WF : Prop where
  sorts : WSorts A
  typed1 : WTyped1 A
  typed2 : WTyped2 A
  tord : WOrder A .time .tle
  pord : WOrder A .pos .ple
  funAt : WFun A .at
  funArg1 : WFun A .arg1
  funArg2 : WFun A .arg2
  kind : WKind A
  names : WNames A
  query : WQuery A
  used : WUsed A
  startSign : WSign A .startNeg .startBit
  timeSign : WSign A .timeNeg .timeBit

theorem realize_wfLang : A ⊨ wfLang ↔ WF A := by
  simp only [wfLang, Sentence.realize_inf, realize_wfSorts, realize_wfTyped1, realize_wfTyped2,
    realize_wfOrder, realize_wfFun, realize_wfKind, realize_wfNames, realize_wfQuery,
    realize_wfUsed, realize_wfSign]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩

end WF

/-! ## Faithfulness -/

section Faithful

variable (D : Instance)

/-- The structure of the encoding of `D` (that of `Encoding.str`). -/
@[instance_reducible]
def encStr : lang.Structure (Univ D) where
  funMap f := isEmptyElim f
  RelMap R x := relBool D R x = true

attribute [local instance] encStr

theorem e_rel {n : ℕ} (R : Rel n) (x : Fin n → Univ D) :
    RelMap (L := lang) R x ↔ relBool D R x = true := Iff.rfl

/-- The time point of index `t`. -/
abbrev tE (t : Fin D.slices.length) : Univ D := .inl t
/-- The object of index `o`. -/
abbrev oE (o : Fin (objs D).length) : Univ D := .inr (.inl o)
/-- The occurrence of index `f`. -/
abbrev fE (f : Fin (occs D).length) : Univ D := .inr (.inr (.inl f))
/-- The bit position of index `p`. -/
abbrev pE (p : Fin (width D)) : Univ D := .inr (.inr (.inr p))

variable {D}

theorem e_time (x : Univ D) : R1 (Univ D) .time x ↔ ∃ t, x = tE D t := by
  rcases x with t | o | f | p <;> simp [R1, e_rel, relBool]

theorem e_obj (x : Univ D) : R1 (Univ D) .obj x ↔ ∃ o, x = oE D o := by
  rcases x with t | o | f | p <;> simp [R1, e_rel, relBool]

theorem e_occ (x : Univ D) : R1 (Univ D) .occ x ↔ ∃ f, x = fE D f := by
  rcases x with t | o | f | p <;> simp [R1, e_rel, relBool]

theorem e_pos (x : Univ D) : R1 (Univ D) .pos x ↔ ∃ p, x = pE D p := by
  rcases x with t | o | f | p <;> simp [R1, e_rel, relBool]

theorem e_kind (R : EDB) (x : Univ D) :
    R1 (Univ D) (.kind R) x ↔ ∃ f, x = fE D f ∧ (occs D)[f].2.rel = R := by
  rcases x with t | o | f | p <;> simp [R1, e_rel, relBool]

theorem e_qobj (x : Univ D) : R1 (Univ D) .qobj x ↔ ∃ o, x = oE D o ∧ (objs D)[o] = D.obj := by
  rcases x with t | o | f | p <;> simp [R1, e_rel, relBool]

theorem e_startBit (x : Univ D) :
    R1 (Univ D) .startBit x ↔ ∃ p, x = pE D p ∧ D.start.natAbs.testBit p := by
  rcases x with t | o | f | p <;> simp [R1, e_rel, relBool]

theorem e_timeBit (x : Univ D) :
    R1 (Univ D) .timeBit x ↔ ∃ p, x = pE D p ∧ D.time.natAbs.testBit p := by
  rcases x with t | o | f | p <;> simp [R1, e_rel, relBool]

theorem e_tle (x y : Univ D) :
    R2 (Univ D) .tle x y ↔ ∃ t t', x = tE D t ∧ y = tE D t' ∧ t ≤ t' := by
  rcases x with t | o | f | p <;> rcases y with t' | o' | f' | p' <;> simp [R2, e_rel, relBool]

theorem e_ple (x y : Univ D) :
    R2 (Univ D) .ple x y ↔ ∃ p p', x = pE D p ∧ y = pE D p' ∧ p ≤ p' := by
  rcases x with t | o | f | p <;> rcases y with t' | o' | f' | p' <;> simp [R2, e_rel, relBool]

theorem e_at (x y : Univ D) :
    R2 (Univ D) .at x y ↔ ∃ f t, x = fE D f ∧ y = tE D t ∧ (occs D)[f].1 = t := by
  rcases x with t | o | f | p <;> rcases y with t' | o' | f' | p' <;> simp [R2, e_rel, relBool]

theorem e_arg1 (x y : Univ D) :
    R2 (Univ D) .arg1 x y ↔ ∃ f o, x = fE D f ∧ y = oE D o ∧ (objs D)[o] = (occs D)[f].2.arg₁ := by
  rcases x with t | o | f | p <;> rcases y with t' | o' | f' | p' <;> simp [R2, e_rel, relBool]

theorem e_arg2 (x y : Univ D) :
    R2 (Univ D) .arg2 x y ↔ ∃ f o, x = fE D f ∧ y = oE D o ∧ (objs D)[o] = (occs D)[f].2.arg₂ := by
  rcases x with t | o | f | p <;> rcases y with t' | o' | f' | p' <;> simp [R2, e_rel, relBool]

theorem e_nameBit (x y : Univ D) :
    R2 (Univ D) .nameBit x y ↔ ∃ o p, x = oE D o ∧ y = pE D p ∧ (objs D)[o].testBit p := by
  rcases x with t | o | f | p <;> rcases y with t' | o' | f' | p' <;> simp [R2, e_rel, relBool]

theorem e_startNeg : R0 (Univ D) .startNeg ↔ D.start < 0 := by
  simp [R0, e_rel, relBool]

theorem e_timeNeg : R0 (Univ D) .timeNeg ↔ D.time < 0 := by
  simp [R0, e_rel, relBool]

/-! ### Index lemmas -/

theorem occ_mem (f : Fin (occs D).length) : (occs D)[f] ∈ occs D := List.getElem_mem _

theorem occ_time_lt (f : Fin (occs D).length) : (occs D)[f].1 < D.slices.length := by
  have h := (mem_occs D (occs D)[f].1 (occs D)[f].2).mp (occ_mem f)
  obtain ⟨s, hs, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hs).1

theorem objs_nodup (D : Instance) : (objs D).Nodup := List.nodup_dedup _

theorem obj_index {x : ℕ} (hx : x ∈ objs D) : ∃ o : Fin (objs D).length, (objs D)[o] = x := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hx
  exact ⟨⟨i, hi⟩, h⟩

theorem objs_inj {o o' : Fin (objs D).length} (h : (objs D)[o] = (objs D)[o']) : o = o' :=
  Fin.ext ((objs_nodup D).getElem_inj_iff.mp h)

theorem occ_index {p : ℕ × Fact} (hp : p ∈ occs D) : ∃ k : Fin (occs D).length, (occs D)[k] = p := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hp
  exact ⟨⟨i, hi⟩, h⟩

theorem arg1_mem (f : Fin (occs D).length) : (occs D)[f].2.arg₁ ∈ objs D :=
  (mem_objs D _).mpr (Or.inr ⟨_, occ_mem f, Or.inl rfl⟩)

theorem arg2_mem (f : Fin (occs D).length) : (occs D)[f].2.arg₂ ∈ objs D :=
  (mem_objs D _).mpr (Or.inr ⟨_, occ_mem f, Or.inr rfl⟩)

theorem obj_mem (D : Instance) : D.obj ∈ objs D := (mem_objs D _).mpr (Or.inl rfl)

theorem objs_lt (o : Fin (objs D).length) : (objs D)[o] < 2 ^ width D :=
  lt_two_pow_width (obj_le_bigNum D (List.getElem_mem _))

theorem start_lt (D : Instance) : D.start.natAbs < 2 ^ width D :=
  lt_two_pow_width (le_foldr_max _ _ (by simp))

theorem time_lt (D : Instance) : D.time.natAbs < 2 ^ width D :=
  lt_two_pow_width (le_foldr_max _ _ (by simp))

theorem exists_bit {w : ℕ} (hw : w < 2 ^ width D) (h0 : w ≠ 0) :
    ∃ p : Fin (width D), w.testBit p := by
  obtain ⟨i, hi, -⟩ := Nat.exists_most_significant_bit h0
  have hlt : i < width D := by
    by_contra hge
    have := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)))
    rw [hi] at this
    exact Bool.noConfusion this
  exact ⟨⟨i, hlt⟩, hi⟩

/-! ### Encoded structures are well-formed -/

theorem enc_wf : WF (Univ D) where
  sorts x := by rcases x with t | o | f | p <;> simp [e_time, e_obj, e_occ, e_pos]
  typed1 x := by
    rcases x with t | o | f | p <;> simp [e_kind, e_occ, e_qobj, e_obj, e_startBit, e_timeBit, e_pos]
  typed2 x y := by
    rcases x with t | o | f | p <;> rcases y with t' | o' | f' | p' <;>
      simp [e_tle, e_ple, e_at, e_arg1, e_arg2, e_nameBit, e_time, e_obj, e_occ, e_pos]
  tord := by
    refine ⟨fun x hx => ?_, fun x y z h1 h2 => ?_, fun x y h1 h2 => ?_, fun x y hx hy => ?_⟩
    · obtain ⟨t, rfl⟩ := (e_time x).mp hx
      exact (e_tle _ _).mpr ⟨t, t, rfl, rfl, le_rfl⟩
    · obtain ⟨a, b, rfl, rfl, hab⟩ := (e_tle _ _).mp h1
      obtain ⟨b', c, hb, rfl, hbc⟩ := (e_tle _ _).mp h2
      cases Sum.inl_injective hb
      exact (e_tle _ _).mpr ⟨a, c, rfl, rfl, le_trans hab hbc⟩
    · obtain ⟨a, b, rfl, rfl, hab⟩ := (e_tle _ _).mp h1
      obtain ⟨b', a', hb, ha, hba⟩ := (e_tle _ _).mp h2
      cases Sum.inl_injective hb
      cases Sum.inl_injective ha
      rw [le_antisymm hab hba]
    · obtain ⟨a, rfl⟩ := (e_time x).mp hx
      obtain ⟨b, rfl⟩ := (e_time y).mp hy
      rcases le_total a b with h | h
      · exact Or.inl ((e_tle _ _).mpr ⟨a, b, rfl, rfl, h⟩)
      · exact Or.inr ((e_tle _ _).mpr ⟨b, a, rfl, rfl, h⟩)
  pord := by
    refine ⟨fun x hx => ?_, fun x y z h1 h2 => ?_, fun x y h1 h2 => ?_, fun x y hx hy => ?_⟩
    · obtain ⟨t, rfl⟩ := (e_pos x).mp hx
      exact (e_ple _ _).mpr ⟨t, t, rfl, rfl, le_rfl⟩
    · obtain ⟨a, b, rfl, rfl, hab⟩ := (e_ple _ _).mp h1
      obtain ⟨b', c, hb, rfl, hbc⟩ := (e_ple _ _).mp h2
      simp only [Sum.inr.injEq] at hb
      cases hb
      exact (e_ple _ _).mpr ⟨a, c, rfl, rfl, le_trans hab hbc⟩
    · obtain ⟨a, b, rfl, rfl, hab⟩ := (e_ple _ _).mp h1
      obtain ⟨b', a', hb, ha, hba⟩ := (e_ple _ _).mp h2
      simp only [Sum.inr.injEq] at hb ha
      cases hb
      cases ha
      rw [le_antisymm hab hba]
    · obtain ⟨a, rfl⟩ := (e_pos x).mp hx
      obtain ⟨b, rfl⟩ := (e_pos y).mp hy
      rcases le_total a b with h | h
      · exact Or.inl ((e_ple _ _).mpr ⟨a, b, rfl, rfl, h⟩)
      · exact Or.inr ((e_ple _ _).mpr ⟨b, a, rfl, rfl, h⟩)
  funAt f hf := by
    obtain ⟨k, rfl⟩ := (e_occ f).mp hf
    refine ⟨tE D ⟨(occs D)[k].1, occ_time_lt k⟩, (e_at _ _).mpr ⟨k, _, rfl, rfl, rfl⟩,
      fun y hy => ?_⟩
    obtain ⟨k', t, hk, rfl, ht⟩ := (e_at _ _).mp hy
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hk
    subst hk
    simp only [Sum.inl.injEq]
    exact Fin.ext ht.symm
  funArg1 f hf := by
    obtain ⟨k, rfl⟩ := (e_occ f).mp hf
    obtain ⟨o, ho⟩ := obj_index (arg1_mem k)
    refine ⟨oE D o, (e_arg1 _ _).mpr ⟨k, o, rfl, rfl, ho⟩, fun y hy => ?_⟩
    obtain ⟨k', o', hk, rfl, ho'⟩ := (e_arg1 _ _).mp hy
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hk
    subst hk
    rw [objs_inj (ho'.trans ho.symm)]
  funArg2 f hf := by
    obtain ⟨k, rfl⟩ := (e_occ f).mp hf
    obtain ⟨o, ho⟩ := obj_index (arg2_mem k)
    refine ⟨oE D o, (e_arg2 _ _).mpr ⟨k, o, rfl, rfl, ho⟩, fun y hy => ?_⟩
    obtain ⟨k', o', hk, rfl, ho'⟩ := (e_arg2 _ _).mp hy
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hk
    subst hk
    rw [objs_inj (ho'.trans ho.symm)]
  kind f hf := by
    obtain ⟨k, rfl⟩ := (e_occ f).mp hf
    simp only [e_kind, Sum.inr.injEq, Sum.inl.injEq, exists_eq_left']
    rcases (occs D)[k].2.rel with _ | ⟨_ | _⟩ <;> simp
  names x y hx hy h := by
    obtain ⟨o, rfl⟩ := (e_obj x).mp hx
    obtain ⟨o', rfl⟩ := (e_obj y).mp hy
    have heq : (objs D)[o] = (objs D)[o'] := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      by_cases hi : i < width D
      · have := h (pE D ⟨i, hi⟩) ((e_pos _).mpr ⟨_, rfl⟩)
        simp only [e_nameBit, Sum.inr.injEq, Sum.inl.injEq] at this
        simp only [exists_and_left, exists_eq_left'] at this
        cases h1 : (objs D)[o].testBit i <;> cases h2 : (objs D)[o'].testBit i <;>
          simp_all
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (objs_lt o)
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (objs_lt o')
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))]
    rw [objs_inj heq]
  query := by
    obtain ⟨o, ho⟩ := obj_index (obj_mem D)
    refine ⟨oE D o, (e_qobj _).mpr ⟨o, rfl, ho⟩, fun y hy => ?_⟩
    obtain ⟨o', rfl, ho'⟩ := (e_qobj y).mp hy
    rw [objs_inj (ho'.trans ho.symm)]
  used x hx := by
    obtain ⟨o, rfl⟩ := (e_obj x).mp hx
    rcases (mem_objs D _).mp (List.getElem_mem (l := objs D) o.2) with h | ⟨p, hp, h⟩
    · exact Or.inl ((e_qobj _).mpr ⟨o, rfl, h⟩)
    · obtain ⟨k, rfl⟩ := occ_index hp
      rcases h with h | h
      · exact Or.inr ⟨fE D k, Or.inl ((e_arg1 _ _).mpr ⟨k, o, rfl, rfl, h.symm⟩)⟩
      · exact Or.inr ⟨fE D k, Or.inr ((e_arg2 _ _).mpr ⟨k, o, rfl, rfl, h.symm⟩)⟩
  startSign h := by
    obtain ⟨p, hp⟩ := exists_bit (start_lt D) (by have := e_startNeg.mp h; omega)
    exact ⟨pE D p, (e_startBit _).mpr ⟨p, rfl, hp⟩⟩
  timeSign h := by
    obtain ⟨p, hp⟩ := exists_bit (time_lt D) (by have := e_timeNeg.mp h; omega)
    exact ⟨pE D p, (e_timeBit _).mpr ⟨p, rfl, hp⟩⟩

/-! ### The encoded structure carries the instance -/

theorem enc_nTime : nTime (Univ D) = D.slices.length := by
  unfold nTime
  have : {t : Univ D | R1 (Univ D) .time t} = Set.range (tE D) := by
    ext x
    simp [e_time, eq_comm]
  rw [this, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem posEnum : BinEnum (R2 (Univ D) .ple) (R1 (Univ D) .pos) (pE D) where
  injective a b h := by simpa using h
  posn_iff q := e_pos q
  le_iff p p' := by simp [e_ple]

theorem timeEnum : BinEnum (R2 (Univ D) .tle) (R1 (Univ D) .time) (tE D) where
  injective a b h := by simpa using h
  posn_iff q := e_time q
  le_iff p p' := by simp [e_tle]

theorem enc_tRank (t : Fin D.slices.length) : tRank (Univ D) (tE D t) = t :=
  timeEnum.bitRank_eq t

theorem int_of_natAbs (z : ℤ) : (if z < 0 then -1 else 1) * (z.natAbs : ℤ) = z := by
  rw [Int.natCast_natAbs]
  by_cases h : z < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

theorem enc_startV : startV (Univ D) = D.start := by
  unfold startV numVal
  rw [posEnum.binNum_eq_of_testBit _ (start_lt D) _ (fun p => by simp [e_startBit])]
  have : R0 (Univ D) .startNeg ↔ D.start < 0 := e_startNeg
  simp only [this]
  exact int_of_natAbs _

theorem enc_timeV : timeV (Univ D) = D.time := by
  unfold timeV numVal
  rw [posEnum.binNum_eq_of_testBit _ (time_lt D) _ (fun p => by simp [e_timeBit])]
  have : R0 (Univ D) .timeNeg ↔ D.time < 0 := e_timeNeg
  simp only [this]
  exact int_of_natAbs _

variable (D) in
/-- The names of the objects of the encoding. -/
def encName : Univ D → ℕ
  | .inr (.inl o) => (objs D)[o]
  | _ => 0

theorem fact_eq {f : Fact} {R : EDB} {a b : ℕ} (h1 : f.rel = R) (h2 : a = f.arg₁)
    (h3 : b = f.arg₂) : (⟨R, a, b⟩ : Fact) = f := by
  cases f
  simp_all

theorem enc_factMap :
    FactMap (R1 (Univ D) .obj) (SFact (Univ D)) (factsOf D) (encName D) where
  fwd ℓ R a b := by
    rintro ⟨f, t, -, hk, hat, -, hℓ, h1, h2⟩
    obtain ⟨k, rfl, hkR⟩ := (e_kind _ _).mp hk
    obtain ⟨k', t0, hk', rfl, ht0⟩ := (e_at _ _).mp hat
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hk'
    subst hk'
    obtain ⟨k'', o, hk'', rfl, ho⟩ := (e_arg1 _ _).mp h1
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hk''
    subst hk''
    obtain ⟨k'', o', hk'', rfl, ho'⟩ := (e_arg2 _ _).mp h2
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hk''
    subst hk''
    rw [enc_startV, enc_tRank] at hℓ
    obtain ⟨s, hs, hfs⟩ := (mem_occs D _ _).mp (occ_mem k)
    refine ⟨(occs D)[k].1, by rw [ht0]; exact hℓ, s, hs, ?_⟩
    simp only [encName]
    rw [fact_eq hkR ho ho']
    exact hfs
  bwd ℓ R x y := by
    rintro ⟨i, hi, s, hs, hf⟩
    obtain ⟨k, hk⟩ := occ_index ((mem_occs D i _).mpr ⟨s, hs, hf⟩)
    obtain ⟨o, ho⟩ := obj_index (arg1_mem k)
    obtain ⟨o', ho'⟩ := obj_index (arg2_mem k)
    have hil : i < D.slices.length := (List.getElem?_eq_some_iff.mp hs).1
    refine ⟨oE D o, oE D o', by simp [encName, ho, hk], by simp [encName, ho', hk],
      fE D k, tE D ⟨i, hil⟩, (e_occ _).mpr ⟨k, rfl⟩, (e_kind _ _).mpr ⟨k, rfl, by rw [hk]⟩,
      (e_at _ _).mpr ⟨k, _, rfl, rfl, by rw [hk]⟩, (e_time _).mpr ⟨_, rfl⟩, ?_,
      (e_arg1 _ _).mpr ⟨k, o, rfl, rfl, ho⟩, (e_arg2 _ _).mpr ⟨k, o', rfl, rfl, ho'⟩⟩
    rw [enc_startV, enc_tRank]
    exact hi
  dom a := by
    rintro ⟨ℓ, R, b, ⟨f, t, -, -, -, -, -, h1, -⟩ | ⟨f, t, -, -, -, -, -, -, h2⟩⟩
    · obtain ⟨_, o, -, rfl, -⟩ := (e_arg1 _ _).mp h1
      exact (e_obj _).mpr ⟨o, rfl⟩
    · obtain ⟨_, o, -, rfl, -⟩ := (e_arg2 _ _).mp h2
      exact (e_obj _).mpr ⟨o, rfl⟩
  inj a a' ha ha' h := by
    obtain ⟨o, rfl⟩ := (e_obj a).mp ha
    obtain ⟨o', rfl⟩ := (e_obj a').mp ha'
    rw [objs_inj (D := D) h]

theorem enc_sHolds (M : TwoCounterMachine) :
    SHolds (Univ D) M ↔ 2 ≤ D.slices.length ∧ D.InTem D.time ∧ D.InDomain D.obj ∧
      Entails (piM M) D D.time .G D.obj := by
  unfold SHolds
  rw [enc_nTime, enc_startV, enc_timeV]
  simp only [Instance.InTem, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  obtain ⟨o, ho⟩ := obj_index (obj_mem D)
  have hS : R1 (Univ D) .obj (oE D o) := (e_obj _).mpr ⟨o, rfl⟩
  have hg : encName D (oE D o) = D.obj := ho
  rw [inDomain_iff, entails_iff, ← hg, enc_factMap.dom_iff _ hS,
    enc_factMap.entails_iff _ _ _ _ hS]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    obtain ⟨o', rfl, ho'⟩ := (e_qobj x).mp hx
    rw [objs_inj (ho'.trans ho.symm)] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨oE D o, (e_qobj _).mpr ⟨o, rfl, ho⟩, h1, h2⟩

end Faithful

/-! ## The statement -/

/-- The well-formedness sentence for the machine `q`. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence := wfLang

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

section
attribute [local instance] encStr

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of the problem on structures. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro D
  have hwf : @Sentence.Realize lang (Univ D) (encStr D) wfLang :=
    (realize_wfLang (Univ D)).mpr enc_wf
  have hP : SHolds (Univ D) q.1 ↔ Problem.IsYes q D := by
    rw [enc_sHolds]
    rfl
  exact ⟨fun h => ⟨hwf, hP.mpr h⟩, fun h => hP.mp h.2⟩

end

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation lang)

/-- A unary relation of a presented structure. -/
def b1 (r : Rel 1) (x : Fin S.card) : Bool := S.relBool r ![x]

/-- A binary relation of a presented structure. -/
def b2 (r : Rel 2) (x y : Fin S.card) : Bool := S.relBool r ![x, y]

/-- A nullary relation of a presented structure. -/
def b0 (r : Rel 0) : Bool := S.relBool r ![]

/-- The number of elements of sort `srt` strictly below `x` for `le`. -/
def rankC (srt : Rel 1) (le : Rel 2) (x : Fin S.card) : ℕ :=
  (Finset.univ.filter fun y => b1 S srt y = true ∧ b2 S le y x = true ∧ y ≠ x).card

/-- The integer written with sign `neg` and bits `bit`. -/
def valC (neg : Rel 0) (bit : Rel 1) : ℤ :=
  (if b0 S neg then -1 else 1) *
    ((∑ p ∈ Finset.univ.filter (fun p => b1 S .pos p = true ∧ b1 S bit p = true),
      2 ^ rankC S .pos .ple p : ℕ) : ℤ)

/-- The number of time points. -/
def nTimeC : ℕ := (Finset.univ.filter fun t => b1 S .time t = true).card

/-- The EDB relations. -/
def allEDB : List EDB := [.T, .U .one, .U .two]

theorem mem_allEDB (R : EDB) : R ∈ allEDB := by
  rcases R with _ | ⟨_ | _⟩ <;> simp [allEDB]

/-- The atoms of the slice of index `i`: one atom `R(a, b)` (objects named by their index) for
every occurrence of kind `R` with arguments `a` and `b` at a time point of rank `i`. -/
def sliceC (i : ℕ) : List Fact :=
  (List.finRange S.card).flatMap fun f => (List.finRange S.card).flatMap fun t =>
    (List.finRange S.card).flatMap fun a => (List.finRange S.card).flatMap fun b =>
      allEDB.filterMap fun R =>
        if b1 S .occ f && b1 S (.kind R) f && b2 S .at f t && b1 S .time t &&
            decide (rankC S .time .tle t = i) && b2 S .arg1 f a && b2 S .arg2 f b then
          some ⟨R, a, b⟩
        else none

/-- The queried objects. -/
def qobjs : List (Fin S.card) := (List.finRange S.card).filter fun x => b1 S .qobj x

/-- The instance read off a presented structure, given its queried object. -/
def decodeAt (o : Fin S.card) : Instance where
  start := valC S .startNeg .startBit
  slices := (List.range (nTimeC S)).map (sliceC S)
  obj := o
  time := valC S .timeNeg .timeBit

/-- The decoder: `none` unless exactly one object is queried. -/
def decode : Option Instance :=
  match qobjs S with
  | [o] => some (decodeAt S o)
  | _ => none

/-! ### Soundness -/

theorem p_rel {n : ℕ} (R : Rel n) (x : Fin n → Fin S.card) :
    RelMap (L := lang) R x ↔ S.relBool R x = true := Iff.rfl

theorem p_r1 (r : Rel 1) (x : Fin S.card) : R1 (Fin S.card) r x ↔ b1 S r x = true := Iff.rfl

theorem p_r2 (r : Rel 2) (x y : Fin S.card) : R2 (Fin S.card) r x y ↔ b2 S r x y = true :=
  Iff.rfl

theorem p_r0 (r : Rel 0) : R0 (Fin S.card) r ↔ b0 S r = true := Iff.rfl

theorem p_nTime : nTime (Fin S.card) = nTimeC S := by
  unfold nTime nTimeC
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [p_r1]

theorem p_bitRank (srt : Rel 1) (le : Rel 2) (x : Fin S.card) :
    bitRank (R2 (Fin S.card) le) (R1 (Fin S.card) srt) x = rankC S srt le x := by
  unfold bitRank rankC
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [p_r1, p_r2]

theorem p_tRank (t : Fin S.card) : tRank (Fin S.card) t = rankC S .time .tle t :=
  p_bitRank S .time .tle t

theorem p_numVal (neg : Rel 0) (bit : Rel 1) : numVal (Fin S.card) neg bit = valC S neg bit := by
  unfold numVal valC binNum
  have hset : {p : Fin S.card | R1 (Fin S.card) .pos p ∧ R1 (Fin S.card) bit p} =
      ↑(Finset.univ.filter fun p => b1 S .pos p = true ∧ b1 S bit p = true) := by
    ext p
    simp [p_r1]
  rw [hset, finsum_mem_coe_finset]
  have hr : ∀ p, bitRank (R2 (Fin S.card) .ple) (R1 (Fin S.card) .pos) p = rankC S .pos .ple p :=
    p_bitRank S .pos .ple
  simp only [hr]
  have h0 : R0 (Fin S.card) neg ↔ b0 S neg = true := p_r0 S neg
  by_cases h : b0 S neg = true
  · simp [h0, h]
  · simp [h0, h]

theorem rankC_lt (t : Fin S.card) (ht : b1 S .time t = true) : rankC S .time .tle t < nTimeC S := by
  unfold rankC nTimeC
  refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.1
  · have := hsub (by simp [ht] : t ∈ Finset.univ.filter fun t => b1 S .time t = true)
    simp at this

theorem mem_sliceC (i : ℕ) (fa : Fact) :
    fa ∈ sliceC S i ↔ ∃ f t a b, b1 S .occ f = true ∧ b1 S (.kind fa.rel) f = true ∧
      b2 S .at f t = true ∧ b1 S .time t = true ∧ rankC S .time .tle t = i ∧
      b2 S .arg1 f a = true ∧ b2 S .arg2 f b = true ∧ fa.arg₁ = a ∧ fa.arg₂ = b := by
  unfold sliceC
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨f, t, a, b, R, -, h⟩
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
      cases h
      exact ⟨f, t, a, b, h1, h2, h3, h4, h5, h6, h7, rfl, rfl⟩
    · exact absurd h (by simp)
  · rintro ⟨f, t, a, b, h1, h2, h3, h4, h5, h6, h7, ha, hb⟩
    refine ⟨f, t, a, b, fa.rel, mem_allEDB _, ?_⟩
    have hc : (b1 S .occ f && b1 S (.kind fa.rel) f && b2 S .at f t && b1 S .time t &&
        decide (rankC S .time .tle t = i) && b2 S .arg1 f a && b2 S .arg2 f b) = true := by
      simp [h1, h2, h3, h4, h5, h6, h7]
    simp only [hc, ↓reduceIte]
    cases fa
    simp_all

theorem p_factMap (o : Fin S.card) :
    FactMap (fun _ => True) (SFact (Fin S.card)) (factsOf (decodeAt S o)) Fin.val where
  fwd ℓ R a b := by
    rintro ⟨f, t, h1, h2, h3, h4, h5, h6, h7⟩
    rw [p_tRank] at h5
    refine ⟨rankC S .time .tle t, ?_, sliceC S (rankC S .time .tle t), ?_, ?_⟩
    · rw [← h5]
      unfold startV
      rw [p_numVal]
      rfl
    · simp [decodeAt, rankC_lt S t h4]
    · exact (mem_sliceC S _ _).mpr ⟨f, t, a, b, h1, h2, h3, h4, rfl, h6, h7, rfl, rfl⟩
  bwd ℓ R x y := by
    rintro ⟨j, hj, s, hs, hf⟩
    simp only [decodeAt, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff,
      List.getElem?_eq_some_iff, List.getElem_range, List.length_range] at hs
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := hs
    obtain ⟨f, t, a, b, h1, h2, h3, h4, h5, h6, h7, ha, hb⟩ := (mem_sliceC S _ _).mp hf
    refine ⟨a, b, ha.symm, hb.symm, f, t, h1, h2, h3, h4, ?_, h6, h7⟩
    rw [p_tRank, h5, ← hj]
    unfold startV
    rw [p_numVal]
    rfl
  dom _ _ := trivial
  inj _ _ _ _ h := Fin.ext h

theorem decode_sound (q : Param) (i : Instance) (hi : i ∈ decode S) :
    Problem.IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split at hi
  · next o ho =>
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    have hq : ∀ x, R1 (Fin S.card) .qobj x ↔ x = o := by
      intro x
      rw [p_r1]
      have : x ∈ qobjs S ↔ b1 S .qobj x = true := by simp [qobjs]
      rw [← this, ho]
      simp
    change _ ↔ SHolds (Fin S.card) q.1
    unfold SHolds Problem.IsYes
    have hlen : (decodeAt S o).slices.length = nTime (Fin S.card) := by
      simp [decodeAt, p_nTime]
    have hs : (decodeAt S o).start = startV (Fin S.card) := by
      unfold startV; rw [p_numVal]; rfl
    have ht : (decodeAt S o).time = timeV (Fin S.card) := by
      unfold timeV; rw [p_numVal]; rfl
    simp only [Instance.InTem, hlen, hs, ht, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    have hobj : (decodeAt S o).obj = (o : ℕ) := rfl
    rw [hobj, inDomain_iff, entails_iff, ← ht, (p_factMap S o).dom_iff o trivial,
      (p_factMap S o).entails_iff _ _ _ o trivial]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨o, (hq o).mpr rfl, h1, h2⟩
    · rintro ⟨x, hx, h1, h2⟩
      rw [(hq x).mp hx] at h1 h2
      exact ⟨h1, h2⟩
  · exact absurd hi (by simp)

theorem list_eq_singleton {α : Type} {l : List α} {x : α} (hn : l.Nodup) (hx : x ∈ l)
    (h : ∀ y ∈ l, y = x) : l = [x] := by
  match l, hn, hx, h with
  | [], _, hx, _ => exact absurd hx (by simp)
  | [a], _, _, h => rw [h a (by simp)]
  | a :: b :: t, hn, _, h =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hnot : a ∉ b :: t := (List.nodup_cons.mp hn).1
    exact absurd (by rw [ha, hb]; simp) hnot

theorem decode_total (q : Param) (_hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode S).isSome := by
  have hwf : WF (Fin S.card) := (realize_wfLang (Fin S.card)).mp hW
  obtain ⟨x, hx, hu⟩ := hwf.query
  have hl : qobjs S = [x] := by
    refine list_eq_singleton ((List.nodup_finRange _).filter _) ?_ ?_
    · simpa [qobjs] using (p_r1 S _ _).mp hx
    · intro y hy
      exact hu y ((p_r1 S _ _).mpr (by simpa [qobjs] using hy))
  unfold decode
  rw [hl]
  rfl

end Decoder

/-- The computable decoding of presented structures into instances. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound S i hi := decode_sound S q i hi
  total S hpos hW := decode_total S q hpos hW

end Spec

/-- Lemma 6, second sentence: for every 2-counter machine `M` that does not halt, answering the
query `(π_M, G)` is NL-hard for data complexity (on well-formed structures). -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q)
