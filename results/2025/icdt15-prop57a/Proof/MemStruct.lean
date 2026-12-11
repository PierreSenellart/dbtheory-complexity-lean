import Proof.MemRead

/-!
# A naming-free characterization of the yes-instances

On a well-formed finite structure, an instance read off it is a yes-instance iff a
condition stated with the elements of the structure only, and relations on them, holds:
the conditions of `Problem.WellFormed`, and the existence of a certificate (the atoms of the
two cores, the renaming, the two homomorphisms onto the cores, and an injection of the
symmetric difference into the bound) such that for all candidate endomorphisms of the
cores, they are surjective. This is the shape of a `Σ₂` sentence.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

namespace EDMem

variable {A : Type} [Language.editDist.Structure A]

/-! ### The conditions -/

/-- Functional relation. -/
def Func (G : A → A → Prop) : Prop := ∀ v w w', G v w → G v w' → w = w'

/-- Injective relation. -/
def InjR (G : A → A → Prop) : Prop := ∀ v v' w, G v w → G v' w → v = v'

/-- `G` is (the graph of) a homomorphism from the atoms `Atom` to the atoms `S`, fixing the
answer variables read off `Ans`. -/
def HomC (Atom : A → Prop) (Ans : A → A → Prop) (S : A → Prop) (G : A → A → Prop) : Prop :=
  Func G ∧ (∀ a, Atom a → ∃ b, S b ∧ Match G a b) ∧ (∀ p v, EDPos p → Ans p v → G v v)

/-- The active domain of the atoms `S`. -/
def Adom (S : A → Prop) (w : A) : Prop := ∃ a p, S a ∧ EDPos p ∧ EDArg a p w

/-- Every endomorphism `H` of the atoms `S` is surjective. -/
def CoreC (Ans : A → A → Prop) (S : A → Prop) (H : A → A → Prop) : Prop :=
  HomC S Ans S H → ∀ w, Adom S w → ∃ u, Adom S u ∧ H u w

/-- An atom of the first core whose fact is not the image of a fact of the second core. -/
def Unm1 (S1 S2 : A → Prop) (R : A → A → Prop) (a : A) : Prop :=
  S1 a ∧ ¬∃ b, S2 b ∧ Match R b a

/-- An atom of the second core whose image is not a fact of the first core. -/
def Unm2 (S1 S2 : A → Prop) (R : A → A → Prop) (b : A) : Prop :=
  S2 b ∧ ¬∃ a, S1 a ∧ Match R b a

/-- `W1`, `W2` inject the facts of the symmetric difference into the bound. -/
def CountC (S1 S2 : A → Prop) (R W1 W2 : A → A → Prop) : Prop :=
  (∀ a, Unm1 S1 S2 R a → ∃ e, EDBnd e ∧ W1 a e) ∧
  (∀ b, Unm2 S1 S2 R b → ∃ e, EDBnd e ∧ W2 b e) ∧
  (∀ a a' e, Unm1 S1 S2 R a → Unm1 S1 S2 R a' → W1 a e → W1 a' e → Match Eq a a') ∧
  (∀ b b' e, Unm2 S1 S2 R b → Unm2 S1 S2 R b' → W2 b e → W2 b' e → Match Eq b b') ∧
  (∀ a b e, Unm1 S1 S2 R a → Unm2 S1 S2 R b → W1 a e → W2 b e → False)

/-- The conditions of `Problem.WellFormed`. -/
def WFc (A : Type) [Language.editDist.Structure A] : Prop :=
  (∀ p v : A, EDPos p → EDAns1 p v → ∃ a p', EDAtom1 a ∧ EDPos p' ∧ EDArg a p' v) ∧
  (∀ p p' v : A, EDPos p → EDPos p' → EDAns1 p v → EDAns1 p' v → p = p') ∧
  (∀ p v : A, EDPos p → EDAns2 p v → ∃ a p', EDAtom2 a ∧ EDPos p' ∧ EDArg a p' v) ∧
  (∀ p p' v : A, EDPos p → EDPos p' → EDAns2 p v → EDAns2 p' v → p = p') ∧
  (∀ a b s : A, EDAtom1 a ∨ EDAtom2 a → EDAtom1 b ∨ EDAtom2 b → EDSym a s → EDSym b s →
    PosEq a b) ∧
  (∀ p : A, EDPos p → ((∃ v, EDAns1 p v) ↔ (∃ v, EDAns2 p v)))

/-- The certificate conditions. -/
def Cert (S1 S2 : A → Prop) (R G1 G2 W1 W2 : A → A → Prop) : Prop :=
  (∀ a, S1 a → EDAtom1 a) ∧ (∀ b, S2 b → EDAtom2 b) ∧
  HomC EDAtom1 EDAns1 S1 G1 ∧ HomC EDAtom2 EDAns2 S2 G2 ∧
  Func R ∧ InjR R ∧ (∀ p v w, EDPos p → EDAns2 p v → EDAns1 p w → R v w) ∧
  CountC S1 S2 R W1 W2

/-- The naming-free condition. -/
def StructYes (A : Type) [Language.editDist.Structure A] : Prop :=
  WFc A ∧ ∃ (S1 S2 : A → Prop) (R G1 G2 W1 W2 : A → A → Prop), Cert S1 S2 R G1 G2 W1 W2 ∧
    ∀ H1 H2 : A → A → Prop, CoreC EDAns1 S1 H1 ∧ CoreC EDAns2 S2 H2

/-! ### Lists read off positions -/

section Lists

variable [Fintype A] (hW : WFProp A)
include hW

theorem lr_length_eq {R R' : A → A → Prop} {ν ν' : A → ℕ} {l l' : List ℕ}
    (h : ListRead R ν l) (h' : ListRead R' ν' l') :
    l.length = l'.length ↔ ∀ p, EDPos p → ((∃ y, R p y) ↔ (∃ z, R' p z)) := by
  constructor
  · intro hl p hp
    rw [lr_exists_iff hW h hp, lr_exists_iff hW h' hp, hl]
  · intro hp
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, z, hq, hk, hz, -⟩ := (h' _ _).mp (List.getElem?_eq_getElem hlt)
      have := (lr_exists_iff hW h hq).mp ((hp q hq).mpr ⟨z, hz⟩)
      omega
    · obtain ⟨q, y, hq, hk, hy, -⟩ := (h _ _).mp (List.getElem?_eq_getElem hlt)
      have := (lr_exists_iff hW h' hq).mp ((hp q hq).mp ⟨y, hy⟩)
      omega

theorem lr_mem {R : A → A → Prop} {ν : A → ℕ} {l : List ℕ} (h : ListRead R ν l) {m : ℕ} :
    m ∈ l ↔ ∃ p y, EDPos p ∧ R p y ∧ ν y = m := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨p, y, hp, -, hy, rfl⟩ := (h _ _).mp hk
    exact ⟨p, y, hp, hy, rfl⟩
  · rintro ⟨p, y, hp, hy, rfl⟩
    exact ⟨_, lr_some hW h hp hy⟩

theorem lr_map_eq_self {R : A → A → Prop} {ν : A → ℕ} {l : List ℕ} (h : ListRead R ν l)
    (φ : ℕ → ℕ) : l.map φ = l ↔ ∀ p y, EDPos p → R p y → φ (ν y) = ν y := by
  constructor
  · intro hl p y hp hy
    have e := lr_some hW h hp hy
    have e' := e
    rw [← hl, List.getElem?_map, e, Option.map_some, Option.some_inj] at e'
    exact e'
  · intro H
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map]
    cases hk : l[k]? with
    | none => rfl
    | some m =>
      obtain ⟨p, y, hp, -, hy, rfl⟩ := (h _ _).mp hk
      rw [Option.map_some, H p y hp hy]

theorem lr_nodup {R : A → A → Prop} {ν : A → ℕ} (hν : Function.Injective ν) {l : List ℕ}
    (h : ListRead R ν l) (hfun : ∀ p u v, R p u → R p v → u = v) :
    l.Nodup ↔ ∀ p p' v, EDPos p → EDPos p' → R p v → R p' v → p = p' := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  constructor
  · intro H p p' v hp hp' hv hv'
    have e := lr_some hW h hp hv
    have e' := lr_some hW h hp' hv'
    have i1 := (List.getElem?_eq_some_iff.mp e).1
    have i2 := (List.getElem?_eq_some_iff.mp e').1
    have := H _ _ i1 i2 (by
      rw [List.getElem?_eq_getElem i1, Option.some_inj] at e
      rw [List.getElem?_eq_getElem i2, Option.some_inj] at e'
      rw [e, e'])
    exact posIdx_inj hW hp hp' this
  · intro H i j hi hj hij
    obtain ⟨p, v, hp, rfl, hv, hm⟩ := (h _ _).mp (List.getElem?_eq_getElem hi)
    obtain ⟨p', v', hp', rfl, hv', hm'⟩ := (h _ _).mp (List.getElem?_eq_getElem hj)
    have hvv : v = v' := hν (hm.trans (hij.trans hm'.symm))
    subst hvv
    rw [H p p' v hp hp' hv hv']

end Lists

/-! ### The read instance -/

section Reading

variable [Fintype A] (hW : WFProp A) {x : Instance} {ν₁ ν₂ τ : A → ℕ}
  (h1 : Function.Injective ν₁) (h2 : Function.Injective ν₂) (h3 : Function.Injective τ)
  (hq1 : CQRead EDAns1 EDAtom1 ν₁ τ x.q1) (hq2 : CQRead EDAns2 EDAtom2 ν₂ τ x.q2)

theorem atom_sym (hW : WFProp A) {a : A} (ha : EDAtom1 a ∨ EDAtom2 a) : ∃ s, EDSym a s :=
  hW.2.2.2.2.2.2.2.2.2.1 a ha

theorem mem_canonInst {Ans : A → A → Prop} {Atom : A → Prop} {ν τ : A → ℕ} {q : CQ}
    (hq : CQRead Ans Atom ν τ q) (f : Fact) :
    f ∈ canonInst q ↔ ∃ a, Atom a ∧ FactRead ν τ a f := by
  rw [canonInst, List.mem_toFinset]
  exact hq.2 f

include hW h1 h2 h3 hq1 hq2

/-- `WellFormed` is a naming-free condition. -/
theorem wellFormed_iff_WFc : WellFormed x ↔ WFc A := by
  have hsafe : ∀ {Ans : A → A → Prop} {Atom : A → Prop} {ν : A → ℕ} {q : CQ},
      Function.Injective ν → CQRead Ans Atom ν τ q → (∀ a, Atom a → ∃ s, EDSym a s) →
      (Safe q ↔ ∀ p v, EDPos p → Ans p v → ∃ a p', Atom a ∧ EDPos p' ∧ EDArg a p' v) := by
    intro Ans Atom ν q hν hq hsym
    constructor
    · intro hs p v hp hv
      obtain ⟨f, hf, hvf⟩ := hs _ ((lr_mem hW hq.1).mpr ⟨p, v, hp, hv, rfl⟩)
      obtain ⟨a, ha, hfa⟩ := (hq.2 f).mp hf
      obtain ⟨p', y, hp', hy, hyv⟩ := (lr_mem hW hfa.2).mp hvf
      rw [hν hyv] at hy
      exact ⟨a, p', ha, hp', hy⟩
    · intro hs m hm
      obtain ⟨p, v, hp, hv, rfl⟩ := (lr_mem hW hq.1).mp hm
      obtain ⟨a, p', ha, hp', hav⟩ := hs p v hp hv
      obtain ⟨f, hf⟩ := exists_factRead hW ν τ (hsym a ha)
      exact ⟨f, (hq.2 f).mpr ⟨a, ha, hf⟩, (lr_mem hW hf.2).mpr ⟨p', v, hp', hav, rfl⟩⟩
  have hs1 := hsafe h1 hq1 fun a ha => atom_sym hW (Or.inl ha)
  have hs2 := hsafe h2 hq2 fun a ha => atom_sym hW (Or.inr ha)
  have hn1 := lr_nodup hW h1 hq1.1 hW.2.2.2.1
  have hn2 := lr_nodup hW h2 hq2.1 hW.2.2.2.2.1
  have hlen := lr_length_eq hW hq1.1 hq2.1
  -- the facts of both bodies
  have hin : ∀ f, f ∈ x.q1.body ++ x.q2.body →
      ∃ a ν, (EDAtom1 a ∨ EDAtom2 a) ∧ FactRead ν τ a f := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨a, ha, hf⟩ := (hq1.2 f).mp hf
      exact ⟨a, ν₁, Or.inl ha, hf⟩
    · obtain ⟨a, ha, hf⟩ := (hq2.2 f).mp hf
      exact ⟨a, ν₂, Or.inr ha, hf⟩
  have hout : ∀ a, (EDAtom1 a ∨ EDAtom2 a) → ∃ ν f, FactRead ν τ a f ∧
      f ∈ x.q1.body ++ x.q2.body := by
    intro a ha
    rcases ha with ha | ha
    · obtain ⟨f, hf⟩ := exists_factRead hW ν₁ τ (atom_sym hW (Or.inl ha))
      exact ⟨ν₁, f, hf, List.mem_append_left _ ((hq1.2 f).mpr ⟨a, ha, hf⟩)⟩
    · obtain ⟨f, hf⟩ := exists_factRead hW ν₂ τ (atom_sym hW (Or.inr ha))
      exact ⟨ν₂, f, hf, List.mem_append_right _ ((hq2.2 f).mpr ⟨a, ha, hf⟩)⟩
  have hschema : CommonSchema x.q1 x.q2 ↔ ∀ a b s : A, EDAtom1 a ∨ EDAtom2 a →
      EDAtom1 b ∨ EDAtom2 b → EDSym a s → EDSym b s → PosEq a b := by
    constructor
    · intro H a b s ha hb hsa hsb
      obtain ⟨ν, f, hf, hfm⟩ := hout a ha
      obtain ⟨ν', g, hg, hgm⟩ := hout b hb
      have hl := H f hfm g hgm (by
        obtain ⟨⟨s', hs', e1⟩, -⟩ := hf
        obtain ⟨⟨s'', hs'', e2⟩, -⟩ := hg
        rw [← e1, ← e2, hW.2.2.2.2.2.2.2.2.2.2 a s' s hs' hsa,
          hW.2.2.2.2.2.2.2.2.2.2 b s'' s hs'' hsb])
      exact (lr_length_eq hW hf.2 hg.2).mp hl
    · intro H f hf g hg hfg
      obtain ⟨a, ν, ha, hfa⟩ := hin f hf
      obtain ⟨b, ν', hb, hgb⟩ := hin g hg
      obtain ⟨⟨s, hs, hsf⟩, hla⟩ := hfa
      obtain ⟨⟨s', hs', hsg⟩, hlb⟩ := hgb
      have hss : s = s' := h3 (hsf.trans (hfg.trans hsg.symm))
      subst hss
      exact (lr_length_eq hW hla hlb).mpr (H a b s ha hb hs hs')
  unfold WellFormed WellFormedCQ WFc
  rw [hs1, hs2, hn1, hn2, hschema, hlen]
  tauto

end Reading

end EDMem
