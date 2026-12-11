import Spec
import Proof.Repair

/-!
# The problem read directly on structures

For a well-formed finite structure `A` describing an instance `i`, we characterize
`IsYes i` by a condition stated with the relations of `A` only: well-formedness of the
instance (`StructWF`) and the absence of an obstruction to fitting (`NoFit`). The
obstruction is the classical one: either the product of the positive examples is unsafe,
or the most specific candidate built from it maps to some negative example.
-/

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Problem Spec

/-- The positive examples. -/
abbrev PosT (A : Type) [Spec.L.Structure A] : Type := {e : A // IsPos e}

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- An atom of the instance: an atom of the query, or a fact of an example. -/
def IsAtomEl (a : A) : Prop := IsQAtom a ∨ ∃ e, (IsPos e ∨ IsNeg e) ∧ Fact e a

/-- `l` has an entry at `k`. -/
def HasEntry (l k : A) : Prop := ∃ x, Entry l k x

/-- Same relation symbol. -/
def SameRel (a b : A) : Prop := ∀ r, Rel a r ↔ Rel b r

/-- Same positions. -/
def SameShape (a b : A) : Prop := ∀ k, HasEntry a k ↔ HasEntry b k

/-- `k` is a position of the head. -/
def HeadPos (k : A) : Prop := ∃ h x, IsHead h ∧ Entry h k x


/-- `(a0, F)` is a fact of the product of the positive examples: `F` picks in each positive
example a fact with the relation symbol and the positions of `a0`. -/
def ProdFact (a0 : A) (F : PosT A → A) : Prop :=
  IsAtomEl a0 ∧ ∀ e : PosT A, Fact e.1 (F e) ∧ SameRel (F e) a0 ∧ SameShape (F e) a0

/-- `p` is the product element at position `k` of the product fact chosen by `F`. -/
def ArgOf (F : PosT A → A) (k : A) (p : PosT A → A) : Prop := ∀ e, Entry (F e) k (p e)

/-- `p` is the product element at position `k` of the tuples of the positive examples. -/
def TupOf (k : A) (p : PosT A → A) : Prop := ∀ e : PosT A, Entry e.1 k (p e)

variable (A) in
/-- Some answer variable is not in the active domain of the product. -/
def Unsafe : Prop :=
  ∃ k : A, HeadPos k ∧ ∀ a0 F, ProdFact a0 F → ∀ k', HasEntry a0 k' →
    ∀ p, ArgOf F k' p → ¬ TupOf k p

/-- The value `v` is allowed at position `k` of the image of the product fact `F`. -/
def VCond (E : A) (g : (PosT A → A) → A) (F : PosT A → A) (k v : A) : Prop :=
  (∀ p, ArgOf F k p → v = g p) ∨ ∃ j, HeadPos j ∧ (∃ p, ArgOf F k p ∧ TupOf j p) ∧ Entry E j v

/-- `g` induces a homomorphism of the most specific candidate into the negative example
`E`. -/
def HomCond (E : A) (g : (PosT A → A) → A) : Prop :=
  ∀ a0 F, ProdFact a0 F → ∀ s : A → A, (∀ k, HasEntry a0 k → VCond E g F k (s k)) →
    ∃ b, Fact E b ∧ SameRel b a0 ∧ ∀ k x, Entry b k x ↔ (HasEntry a0 k ∧ x = s k)

variable (A) in
/-- No candidate fits. -/
def NoFit : Prop := Unsafe A ∨ ∃ E : A, IsNeg E ∧ ∃ g, HomCond E g

variable (A) in
/-- The input conventions, read on the structure. -/
def StructWF : Prop :=
  (∀ a b : A, IsAtomEl a → IsAtomEl b → (∃ r, Rel a r ∧ Rel b r) → SameShape a b) ∧
  (∀ h k k' x : A, IsHead h → Entry h k x → Entry h k' x → k = k') ∧
  (∀ h k x : A, IsHead h → Entry h k x → ∃ a k', IsQAtom a ∧ Entry a k' x) ∧
  (∀ e : A, (IsPos e ∨ IsNeg e) → ∀ h, IsHead h → SameShape e h)

end Defs

/-! ### Ranks of positions -/

section Rank

variable {A : Type} [Spec.L.Structure A] [Finite A] (hW : WF A)
include hW

theorem rank_lt_of_lt {k k' : A} (hk : IsIdx k) (h : Lt k k') : rank k < rank k' := by
  unfold rank
  change Set.ncard {x : A | IsIdx x ∧ Lt x k} < Set.ncard {x : A | IsIdx x ∧ Lt x k'}
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun x hx => ⟨hx.1, hW.2.2.1 x k k' ⟨hx.2, h⟩⟩, fun hsub => ?_⟩
  exact hW.2.1 k (hsub ⟨hk, h⟩).2

theorem rank_inj {k k' : A} (hk : IsIdx k) (hk' : IsIdx k') (h : rank k = rank k') : k = k' := by
  rcases hW.2.2.2.1 k k' ⟨hk, hk'⟩ with h1 | h1 | h1
  · exact h1
  · exact absurd h (rank_lt_of_lt hW hk h1).ne
  · exact absurd h.symm (rank_lt_of_lt hW hk' h1).ne

end Rank

/-! ### Lists carried by elements -/

section Lists

variable {A : Type} [Spec.L.Structure A]

theorem _root_.Spec.ListAt.hasEntry_iff {ν : ℕ → A} {l : A} {xs : List ℕ} (h : ListAt ν l xs) (k : A) :
    HasEntry l k ↔ IsIdx k ∧ rank k < xs.length := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2, -⟩ := (h.1 k x).mp hx
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, (h.1 k _).mpr ⟨h1, h2, rfl⟩⟩

theorem _root_.Spec.ListAt.entry_eq {ν : ℕ → A} {l : A} {xs : List ℕ} (h : ListAt ν l xs) {k x : A}
    (hx : Entry l k x) : ∃ hk : rank k < xs.length, x = ν xs[rank k] := ((h.1 k x).mp hx).2

theorem _root_.Spec.ListAt.entry {ν : ℕ → A} {l : A} {xs : List ℕ} (h : ListAt ν l xs) {k : A}
    (hk : IsIdx k) (hr : rank k < xs.length) : Entry l k (ν xs[rank k]) :=
  (h.1 k _).mpr ⟨hk, hr, rfl⟩

theorem _root_.Spec.ListAt.sameShape_iff {ν ν' : ℕ → A} {l l' : A} {xs ys : List ℕ} (h : ListAt ν l xs)
    (h' : ListAt ν' l' ys) : SameShape l l' ↔ xs.length = ys.length := by
  constructor
  · intro hs
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨k, hk, hkr⟩ := h'.2 _ hlt
      have := ((hs k).mpr ((h'.hasEntry_iff k).mpr ⟨hk, hkr ▸ hlt⟩))
      have := ((h.hasEntry_iff k).mp this).2
      omega
    · obtain ⟨k, hk, hkr⟩ := h.2 _ hlt
      have := ((hs k).mp ((h.hasEntry_iff k).mpr ⟨hk, hkr ▸ hlt⟩))
      have := ((h'.hasEntry_iff k).mp this).2
      omega
  · intro hl k
    rw [h.hasEntry_iff, h'.hasEntry_iff, hl]

theorem _root_.Spec.AtomAt.rel_iff {ν : ℕ → A} {a : A} {α : Atom} (h : AtomAt ν a α) (r : A) :
    Rel a r ↔ r = ν α.rel := h.1 r

end Lists

/-! ### The data of a description -/

/-- The data of `Represents A i`, bundled. -/
structure Rep (A : Type) [Spec.L.Structure A] (i : Instance) where
  ν : ℕ → A
  inj : Set.InjOn ν {n | n ∈ names i}
  h0 : A
  hh0 : IsHead h0
  head : ∀ h, IsHead h → ListAt ν h i.query.head
  b1 : ∀ α ∈ i.query.body, ∃ a, IsQAtom a ∧ AtomAt ν a α
  b2 : ∀ a, IsQAtom a → ∃ α ∈ i.query.body, AtomAt ν a α
  p1 : ∀ ex ∈ i.pos, ∃ e, IsPos e ∧ ExAt ν e ex
  p2 : ∀ e, IsPos e → ∃ ex ∈ i.pos, ExAt ν e ex
  n1 : ∀ ex ∈ i.neg, ∃ e, IsNeg e ∧ ExAt ν e ex
  n2 : ∀ e, IsNeg e → ∃ ex ∈ i.neg, ExAt ν e ex

theorem Represents.rep {A : Type} [Spec.L.Structure A] {i : Instance} (h : Represents A i) :
    Nonempty (Rep A i) := by
  obtain ⟨ν, hν, ⟨h0, hh0⟩, hhead, b1, b2, p1, p2, n1, n2⟩ := h
  exact ⟨⟨ν, hν, h0, hh0, hhead, b1, b2, p1, p2, n1, n2⟩⟩

/-- Every well-formed finite structure describes some instance. -/
theorem exists_represents (A : Type) [Spec.L.Structure A] [Finite A] (hW : WF A) :
    ∃ i, Represents A i := by
  let := Fintype.ofFinite A
  let g := DescriptiveComplexity.FinPresentation.equivOfStructure (L := Spec.L) A
  have hW' : WF (Fin (DescriptiveComplexity.FinPresentation.ofStructure (L := Spec.L) A).card) := by
    rw [← realize_wfSentence] at hW ⊢
    exact (StrongHomClass.realize_sentence g _).mp hW
  exact ⟨_, represents_iso g.symm (represents_instF hW')⟩

section RepLemmas

variable {A : Type} [Spec.L.Structure A] {i : Instance} (R : Rep A i)

theorem atoms_mem_iff {α : Atom} : α ∈ i.atoms ↔
    α ∈ i.query.body ∨ ∃ ex, (ex ∈ i.pos ∨ ex ∈ i.neg) ∧ α ∈ ex.facts := by
  simp only [Instance.atoms, List.mem_append, List.mem_flatMap]

theorem names_of_atoms {α : Atom} (hα : α ∈ i.atoms) {n : ℕ} (hn : n ∈ atomNames α) :
    n ∈ names i := by
  rcases atoms_mem_iff.mp hα with h | ⟨ex, hex, h⟩
  · exact names_of_body h hn
  · exact names_of_ex (List.mem_append.mpr hex)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨α, h, hn⟩))

theorem rel_mem_names {α : Atom} (hα : α ∈ i.atoms) : α.rel ∈ names i :=
  names_of_atoms hα (List.mem_cons_self ..)

theorem args_mem_names {α : Atom} (hα : α ∈ i.atoms) {n : ℕ} (hn : n ∈ α.args) :
    n ∈ names i :=
  names_of_atoms hα (List.mem_cons_of_mem _ hn)

theorem tuple_mem_names {ex : DataExample} (hex : ex ∈ i.pos ∨ ex ∈ i.neg) {n : ℕ}
    (hn : n ∈ ex.tuple) : n ∈ names i :=
  names_of_ex (List.mem_append.mpr hex) (List.mem_append_left _ hn)

include R

theorem Rep.atom_of_el {a : A} (ha : IsAtomEl a) : ∃ α ∈ i.atoms, AtomAt R.ν a α := by
  rcases ha with ha | ⟨e, he | he, hf⟩
  · obtain ⟨α, hα, h⟩ := R.b2 a ha
    exact ⟨α, atoms_mem_iff.mpr (Or.inl hα), h⟩
  · obtain ⟨ex, hex, h⟩ := R.p2 e he
    obtain ⟨α, hα, h'⟩ := h.2.2 a hf
    exact ⟨α, atoms_mem_iff.mpr (Or.inr ⟨ex, Or.inl hex, hα⟩), h'⟩
  · obtain ⟨ex, hex, h⟩ := R.n2 e he
    obtain ⟨α, hα, h'⟩ := h.2.2 a hf
    exact ⟨α, atoms_mem_iff.mpr (Or.inr ⟨ex, Or.inr hex, hα⟩), h'⟩

theorem Rep.el_of_atom {α : Atom} (hα : α ∈ i.atoms) : ∃ a, IsAtomEl a ∧ AtomAt R.ν a α := by
  rcases atoms_mem_iff.mp hα with h | ⟨ex, hex | hex, h⟩
  · obtain ⟨a, ha, h'⟩ := R.b1 α h
    exact ⟨a, Or.inl ha, h'⟩
  · obtain ⟨e, he, h'⟩ := R.p1 ex hex
    obtain ⟨a, ha, h''⟩ := h'.2.1 α h
    exact ⟨a, Or.inr ⟨e, Or.inl he, ha⟩, h''⟩
  · obtain ⟨e, he, h'⟩ := R.n1 ex hex
    obtain ⟨a, ha, h''⟩ := h'.2.1 α h
    exact ⟨a, Or.inr ⟨e, Or.inr he, ha⟩, h''⟩

theorem Rep.inj' {n m : ℕ} (hn : n ∈ names i) (hm : m ∈ names i) (h : R.ν n = R.ν m) :
    n = m := R.inj hn hm h

end RepLemmas

/-! ### Well-formedness -/

section WFEquiv

variable {A : Type} [Spec.L.Structure A] [Finite A] (hW : WF A) {i : Instance} (R : Rep A i)
include hW R

theorem structWF_iff : StructWF A ↔ i.WellFormed := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun α hα β hβ hrel => ?_, ⟨rfl, ?_, ?_, ?_⟩, fun ex hex => ?_⟩
    · obtain ⟨a, ha, haα⟩ := R.el_of_atom hα
      obtain ⟨b, hb, hbβ⟩ := R.el_of_atom hβ
      have := h1 a b ha hb ⟨R.ν α.rel, (haα.rel_iff _).mpr rfl, (hbβ.rel_iff _).mpr (by rw [hrel])⟩
      exact (haα.2.sameShape_iff hbβ.2).mp this
    · have hh := R.head R.h0 R.hh0
      refine List.nodup_iff_injective_get.mpr fun r r' hrr' => ?_
      obtain ⟨k, hk, hkr⟩ := hh.2 r r.2
      obtain ⟨k', hk', hkr'⟩ := hh.2 r' r'.2
      have e1 := hh.entry hk (hkr ▸ r.2)
      have e2 := hh.entry hk' (hkr' ▸ r'.2)
      simp only [List.get_eq_getElem] at hrr'
      have : k = k' := h2 _ _ _ _ R.hh0 e1 (by
        convert e2 using 1
        simp only [hkr, hkr', hrr'])
      subst this
      exact Fin.ext (hkr.symm.trans hkr')
    · intro x hx
      have hh := R.head R.h0 R.hh0
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨k, hk, rfl⟩ := hh.2 r hr
      obtain ⟨a, k', ha, he⟩ := h3 _ _ _ R.hh0 (hh.entry hk hr)
      obtain ⟨α, hα, haα⟩ := R.b2 a ha
      obtain ⟨hlt, heq⟩ := haα.2.entry_eq he
      refine ⟨α, hα, ?_⟩
      have := R.inj' (names_of_head (List.getElem_mem hr))
        (args_mem_names (atoms_mem_iff.mpr (Or.inl hα)) (List.getElem_mem hlt)) heq
      rw [this]; exact List.getElem_mem _
    · intro α hα
      exact ⟨α, atoms_mem_iff.mpr (Or.inl hα), rfl, rfl⟩
    · rcases List.mem_append.mp hex with hex | hex
      · obtain ⟨e, he, heq⟩ := R.p1 ex hex
        exact (heq.1.sameShape_iff (R.head R.h0 R.hh0)).mp (h4 e (Or.inl he) R.h0 R.hh0)
      · obtain ⟨e, he, heq⟩ := R.n1 ex hex
        exact (heq.1.sameShape_iff (R.head R.h0 R.hh0)).mp (h4 e (Or.inr he) R.h0 R.hh0)
  · rintro ⟨h1, ⟨-, h2, h3, -⟩, h4⟩
    refine ⟨fun a b ha hb ⟨r, hra, hrb⟩ => ?_, fun h k k' x hh he he' => ?_,
      fun h k x hh he => ?_, fun e he h hh => ?_⟩
    · obtain ⟨α, hα, haα⟩ := R.atom_of_el ha
      obtain ⟨β, hβ, hbβ⟩ := R.atom_of_el hb
      have e1 := (haα.rel_iff r).mp hra
      have e2 := (hbβ.rel_iff r).mp hrb
      have := R.inj' (rel_mem_names hα) (rel_mem_names hβ) (e1.symm.trans e2)
      exact (haα.2.sameShape_iff hbβ.2).mpr (h1 α hα β hβ this)
    · have hl := R.head h hh
      obtain ⟨hr, rfl⟩ := hl.entry_eq he
      obtain ⟨hr', heq⟩ := hl.entry_eq he'
      have := R.inj' (names_of_head (List.getElem_mem hr')) (names_of_head (List.getElem_mem hr))
        heq.symm
      have := (List.Nodup.getElem_inj_iff h2).mp this
      have hk := ((R.head h hh).1 k _).mp he
      have hk' := ((R.head h hh).1 k' _).mp he'
      exact (rank_inj hW hk.1 hk'.1 this.symm)
    · obtain ⟨hr, rfl⟩ := (R.head h hh).entry_eq he
      obtain ⟨α, hα, hmem⟩ := h3 _ (List.getElem_mem hr)
      obtain ⟨a, ha, haα⟩ := R.b1 α hα
      obtain ⟨r, hr', hreq⟩ := List.getElem_of_mem hmem
      obtain ⟨k', hk', hkr⟩ := haα.2.2 r hr'
      refine ⟨a, k', ha, ?_⟩
      have := haα.2.entry hk' (hkr ▸ hr')
      simp only [hkr, hreq] at this
      exact this
    · rcases he with he | he
      · obtain ⟨ex, hex, heq⟩ := R.p2 e he
        exact (heq.1.sameShape_iff (R.head h hh)).mpr (h4 ex (List.mem_append_left _ hex))
      · obtain ⟨ex, hex, heq⟩ := R.n2 e he
        exact (heq.1.sameShape_iff (R.head h hh)).mpr (h4 ex (List.mem_append_right _ hex))

end WFEquiv

end Proof
