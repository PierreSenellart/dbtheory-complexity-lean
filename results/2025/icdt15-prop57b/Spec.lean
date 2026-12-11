import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Testing `edit-dist(q₁, q₂) ≤ n` on finite structures

Statement of Proposition 5.7 (second sentence) of ten Cate, Kolaitis, Lutz, *Query
Repairs*, for the problem of `Problem.lean` under the promise that both queries are
cores (see `Spec.NOTES.md` for the encoding and its choices).

* `FirstOrder.Language.cqPair` (`Spec.L`): positions linearly ordered by `lt`; variables,
  relation symbols and body atoms as elements; `arg`, `head1`, `head2` placing variables
  at positions; `relOf` giving an atom its relation symbol; a marked set `bound`.
* `Spec.Reads A i`: the structure `A` represents the instance `i` (up to the names of
  variables and relation symbols, the order and the repetitions of body atoms, and the
  value of `n` beyond the number of body atoms).
* `Spec.problem`, `Spec.promise`: the structure represents an instance satisfying
  `Problem.IsYes`, resp. `Problem.Promise`.
* `Spec.wfSentence`, `Spec.wellFormed`: positions are strictly linearly ordered, the
  answer variables and the arguments of each atom form lists over the positions, and each
  atom has exactly one relation symbol.
* `Spec.encoding` (universe `Spec.Elt i`), `Spec.faithful`, `Spec.decoding`,
  `Spec.promise_faithful`, `Spec.promise_sound`.
* `MainStatement`.
-/

namespace FirstOrder.Language

/-- The vocabulary of inputs `(q₁, q₂, n)`: positions with their order, variables,
relation symbols, the body atoms of both queries with their relation symbol and their
arguments, the answer variables of both queries, and a marked set carrying `n`. -/
fo_language cqPair with cqp where
  /-- `isVar x`: `x` is a variable. -/
  isVar : 1
  /-- `isRel r`: `r` is a relation symbol. -/
  isRel : 1
  /-- `isPos p`: `p` is a position. -/
  isPos : 1
  /-- `lt p q`: position `p` comes before position `q`. -/
  lt : 2
  /-- `inQ1 a`: `a` is an atom of the body of `q₁`. -/
  inQ1 : 1
  /-- `inQ2 a`: `a` is an atom of the body of `q₂`. -/
  inQ2 : 1
  /-- `relOf a r`: the relation symbol of atom `a` is `r`. -/
  relOf : 2
  /-- `arg a p x`: the argument of atom `a` at position `p` is the variable `x`. -/
  arg : 3
  /-- `head1 p x`: the answer variable of `q₁` at position `p` is `x`. -/
  head1 : 2
  /-- `head2 p x`: the answer variable of `q₂` at position `p` is `x`. -/
  head2 : 2
  /-- `bound p`: `p` belongs to the marked set whose size is the (capped) bound. -/
  bound : 1

end FirstOrder.Language

namespace Spec
open Problem

section Renaming
variable (σ τ : Equiv.Perm ℕ)

/-- Renaming an atom: its variables by `σ`, its relation symbol by `τ`. -/
def rnAtom (a : Atom) : Atom := ⟨τ a.rel, a.args.map σ⟩
/-- Renaming a query: its variables by `σ`, its relation symbols by `τ`. -/
def rnCQ (q : CQ) : CQ := ⟨q.head.map σ, q.body.map (rnAtom σ τ)⟩
/-- Renaming both queries of an instance by the same `σ` and `τ`; `n` is unchanged. -/
def rnInst (i : Instance) : Instance := ⟨rnCQ σ τ i.q1, rnCQ σ τ i.q2, i.n⟩

theorem rnAtom_inv (a : Atom) : rnAtom σ⁻¹ τ⁻¹ (rnAtom σ τ a) = a := by
  obtain ⟨r, l⟩ := a
  simp [rnAtom, List.map_map, Function.comp_def]

theorem rnAtom_injective : Function.Injective (rnAtom σ τ) := fun a b h => by
  have := congrArg (rnAtom σ⁻¹ τ⁻¹) h
  rwa [rnAtom_inv, rnAtom_inv] at this

theorem rnCQ_inv (q : CQ) : rnCQ σ⁻¹ τ⁻¹ (rnCQ σ τ q) = q := by
  obtain ⟨h, b⟩ := q
  simp only [rnCQ, List.map_map]
  congr 1
  · simp [Function.comp_def]
  · conv_rhs => rw [← List.map_id b]
    exact List.map_congr_left fun a _ => rnAtom_inv σ τ a

theorem rnInst_inv (i : Instance) : rnInst σ⁻¹ τ⁻¹ (rnInst σ τ i) = i := by
  obtain ⟨q1, q2, n⟩ := i
  simp [rnInst, rnCQ_inv]

theorem rename_rnAtom (g : ℕ → ℕ) (a : Atom) :
    (rnAtom σ τ a).rename (σ ∘ g ∘ σ.symm) = rnAtom σ τ (a.rename g) := by
  obtain ⟨r, l⟩ := a
  simp [rnAtom, Atom.rename, List.map_map, Function.comp_def]

theorem conj_conj (h : ℕ → ℕ) : σ ∘ (σ.symm ∘ h ∘ σ) ∘ σ.symm = h := by
  funext x; simp

theorem isHom_rn {g : ℕ → ℕ} {I J : Finset Atom} {a b : List ℕ} (hg : IsHom g I a J b) :
    IsHom (σ ∘ g ∘ σ.symm) (I.image (rnAtom σ τ)) (a.map σ) (J.image (rnAtom σ τ)) (b.map σ) := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨fun α hα => ?_, ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    rw [rename_rnAtom]
    exact Finset.mem_image_of_mem _ (h1 β hβ)
  · rw [← h2, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => by simp

theorem isHom_of_rn {h : ℕ → ℕ} {I J : Finset Atom} {a b : List ℕ}
    (hh : IsHom h (I.image (rnAtom σ τ)) (a.map σ) (J.image (rnAtom σ τ)) (b.map σ)) :
    IsHom (σ.symm ∘ h ∘ σ) I a J b := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨fun β hβ => ?_, ?_⟩
  · have := h1 _ (Finset.mem_image_of_mem (rnAtom σ τ) hβ)
    rw [← conj_conj σ h, rename_rnAtom] at this
    obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp this
    rwa [← rnAtom_injective σ τ he]
  · have := congrArg (List.map σ.symm) h2
    simp only [List.map_map] at this
    rw [← List.map_id b]
    convert this using 1
    exact List.map_congr_left fun x _ => by simp

theorem mem_adom_image {I : Finset Atom} {v : ℕ} :
    v ∈ adom (I.image (rnAtom σ τ)) ↔ σ.symm v ∈ adom I := by
  simp only [adom, Set.mem_ofPred_eq, Finset.mem_image]
  constructor
  · rintro ⟨α, ⟨β, hβ, rfl⟩, hv⟩
    refine ⟨β, hβ, ?_⟩
    simp only [rnAtom, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    simpa using hw
  · rintro ⟨β, hβ, hv⟩
    refine ⟨_, ⟨β, hβ, rfl⟩, ?_⟩
    simp only [rnAtom, List.mem_map]
    exact ⟨_, hv, by simp⟩

theorem isCoreExample_rn {I : Finset Atom} {a : List ℕ} (hc : IsCoreExample I a) :
    IsCoreExample (I.image (rnAtom σ τ)) (a.map σ) := by
  intro h hh v hv
  have hg := isHom_of_rn σ τ hh
  obtain ⟨u, hu, hgu⟩ := hc _ hg _ ((mem_adom_image σ τ).mp hv)
  refine ⟨σ u, (mem_adom_image σ τ).mpr (by simpa using hu), ?_⟩
  have := congrArg σ hgu
  simpa using this

theorem isCoreOf_rn {C I : Finset Atom} {a : List ℕ} (hc : IsCoreOf C I a) :
    IsCoreOf (C.image (rnAtom σ τ)) (I.image (rnAtom σ τ)) (a.map σ) := by
  obtain ⟨hsub, hcore, h, hh⟩ := hc
  exact ⟨Finset.image_subset_image hsub, isCoreExample_rn σ τ hcore, _, isHom_rn σ τ hh⟩

theorem canonicalInstance_rnCQ (q : CQ) :
    (rnCQ σ τ q).canonicalInstance = q.canonicalInstance.image (rnAtom σ τ) := by
  ext α
  simp [CQ.canonicalInstance, rnCQ]

theorem symmDiffFacts_image (X Y : Finset Atom) :
    symmDiffFacts (X.image (rnAtom σ τ)) (Y.image (rnAtom σ τ)) =
      (symmDiffFacts X Y).image (rnAtom σ τ) := by
  simp only [symmDiffFacts, Finset.image_union,
    Finset.image_sdiff _ _ (rnAtom_injective σ τ)]

theorem editDistCandidates_rn_sub (q1 q2 : CQ) :
    editDistCandidates q1 q2 ⊆ editDistCandidates (rnCQ σ τ q1) (rnCQ σ τ q2) := by
  rintro d ⟨C1, C2, h1, h2, ρ, hρ, rfl⟩
  refine ⟨C1.image (rnAtom σ τ), C2.image (rnAtom σ τ), ?_, ?_, σ * ρ * σ⁻¹, ?_, ?_⟩
  · rw [canonicalInstance_rnCQ]; exact isCoreOf_rn σ τ h1
  · rw [canonicalInstance_rnCQ]; exact isCoreOf_rn σ τ h2
  · simp only [rnCQ, List.map_map, ← hρ]
    exact List.map_congr_left fun x _ => by simp
  · have hc : (C2.image (rnAtom σ τ)).image (Atom.rename ⇑(σ * ρ * σ⁻¹)) =
        (C2.image (Atom.rename ρ)).image (rnAtom σ τ) := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun α _ => ?_
      have : (⇑(σ * ρ * σ⁻¹) : ℕ → ℕ) = σ ∘ ρ ∘ σ.symm := by
        funext x; simp
      simp only [Function.comp_apply, this, rename_rnAtom]
    rw [hc, symmDiffFacts_image, Finset.card_image_of_injective _ (rnAtom_injective σ τ)]

theorem editDistCandidates_rn (q1 q2 : CQ) :
    editDistCandidates (rnCQ σ τ q1) (rnCQ σ τ q2) = editDistCandidates q1 q2 := by
  refine le_antisymm ?_ (editDistCandidates_rn_sub σ τ q1 q2)
  have := editDistCandidates_rn_sub σ⁻¹ τ⁻¹ (rnCQ σ τ q1) (rnCQ σ τ q2)
  rwa [rnCQ_inv, rnCQ_inv] at this

theorem editDist_rn (q1 q2 : CQ) :
    editDist (rnCQ σ τ q1) (rnCQ σ τ q2) = editDist q1 q2 := by
  simp only [editDist, editDistCandidates_rn]

theorem isCore_rn {q : CQ} (h : q.IsCore) : (rnCQ σ τ q).IsCore := by
  unfold CQ.IsCore at *
  rw [canonicalInstance_rnCQ]
  exact isCoreExample_rn σ τ h

theorem isCore_rn_iff (q : CQ) : (rnCQ σ τ q).IsCore ↔ q.IsCore := by
  refine ⟨fun h => ?_, isCore_rn σ τ⟩
  have := isCore_rn σ⁻¹ τ⁻¹ h
  rwa [rnCQ_inv] at this

theorem safe_rn {q : CQ} (h : q.Safe) : (rnCQ σ τ q).Safe := by
  intro x hx
  simp only [rnCQ, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨α, hα, hyα⟩ := h y hy
  exact ⟨rnAtom σ τ α, List.mem_map_of_mem hα, List.mem_map_of_mem hyα⟩

theorem wellFormed_rn {i : Instance} (h : WellFormed i) : WellFormed (rnInst σ τ i) := by
  obtain ⟨hl, hn1, hn2, hs1, hs2, har⟩ := h
  refine ⟨by simpa [rnInst, rnCQ] using hl, hn1.map σ.injective, hn2.map σ.injective,
    safe_rn σ τ hs1, safe_rn σ τ hs2, ?_⟩
  intro α hα β hβ hr
  simp only [rnInst, rnCQ, ← List.map_append, List.mem_map] at hα hβ
  obtain ⟨α', hα', rfl⟩ := hα
  obtain ⟨β', hβ', rfl⟩ := hβ
  simp only [rnAtom, List.length_map] at hr ⊢
  exact har α' hα' β' hβ' (τ.injective hr)

theorem wellFormed_rn_iff (i : Instance) : WellFormed (rnInst σ τ i) ↔ WellFormed i := by
  refine ⟨fun h => ?_, wellFormed_rn σ τ⟩
  have := wellFormed_rn σ⁻¹ τ⁻¹ h
  rwa [rnInst_inv] at this

theorem isYes_rn_iff (i : Instance) : IsYes (rnInst σ τ i) ↔ IsYes i := by
  simp only [IsYes, wellFormed_rn_iff]
  simp [rnInst, editDist_rn]

theorem promise_rn_iff (i : Instance) : Promise (rnInst σ τ i) ↔ Promise i := by
  simp only [Promise, rnInst, isCore_rn_iff]

end Renaming

section Content

/-- Two instances have the same content: the same answer-variable lists and the
same sets of body atoms. -/
def SameContent (i j : Instance) : Prop :=
  i.q1.head = j.q1.head ∧ i.q2.head = j.q2.head ∧
    (∀ α, α ∈ i.q1.body ↔ α ∈ j.q1.body) ∧ (∀ α, α ∈ i.q2.body ↔ α ∈ j.q2.body)

theorem canonicalInstance_eq {q q' : CQ} (h : ∀ α, α ∈ q.body ↔ α ∈ q'.body) :
    q.canonicalInstance = q'.canonicalInstance := by
  ext α; simp [CQ.canonicalInstance, h]

theorem safe_congr {q q' : CQ} (hh : q.head = q'.head) (h : ∀ α, α ∈ q.body ↔ α ∈ q'.body) :
    q.Safe ↔ q'.Safe := by
  simp only [CQ.Safe, hh, h]

theorem SameContent.wellFormed_iff {i j : Instance} (h : SameContent i j) :
    WellFormed i ↔ WellFormed j := by
  obtain ⟨h1, h2, b1, b2⟩ := h
  have hb : ∀ α, α ∈ i.q1.body ++ i.q2.body ↔ α ∈ j.q1.body ++ j.q2.body := by
    intro α; simp [b1, b2]
  simp only [WellFormed, h1, h2, safe_congr h1 b1, safe_congr h2 b2, hb]

theorem SameContent.editDist_eq {i j : Instance} (h : SameContent i j) :
    editDist i.q1 i.q2 = editDist j.q1 j.q2 := by
  obtain ⟨h1, h2, b1, b2⟩ := h
  simp only [editDist, editDistCandidates, canonicalInstance_eq b1, canonicalInstance_eq b2,
    h1, h2]

theorem SameContent.promise_iff {i j : Instance} (h : SameContent i j) :
    Promise i ↔ Promise j := by
  obtain ⟨h1, h2, b1, b2⟩ := h
  simp only [Promise, CQ.IsCore, canonicalInstance_eq b1, canonicalInstance_eq b2, h1, h2]

/-- The number of body atoms of an instance (with repetitions): the cap on the bound
`n` in the encoding. -/
def cap (i : Instance) : ℕ := i.q1.body.length + i.q2.body.length

theorem editDist_le (q1 q2 : CQ) : editDist q1 q2 ≤ q1.body.length + q2.body.length := by
  unfold editDist
  by_cases hne : (editDistCandidates q1 q2).Nonempty
  · obtain ⟨C1, C2, h1, h2, ρ, -, hd⟩ := Nat.sInf_mem hne
    rw [hd]
    have hc1 : C1.card ≤ q1.body.length :=
      (Finset.card_le_card h1.1).trans (List.toFinset_card_le _)
    have hc2 : C2.card ≤ q2.body.length :=
      (Finset.card_le_card h2.1).trans (List.toFinset_card_le _)
    have himg := Finset.card_image_le (s := C2) (f := Atom.rename ρ)
    unfold symmDiffFacts
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_le_card (Finset.sdiff_subset (s := C1) (t := C2.image (Atom.rename ρ)))
    have := Finset.card_le_card (Finset.sdiff_subset (s := C2.image (Atom.rename ρ)) (t := C1))
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
    exact Nat.zero_le _

theorem isYes_iff_of_rn {i j : Instance} {σ τ : Equiv.Perm ℕ} (h : SameContent (rnInst σ τ i) j)
    (m : ℕ) (hi : min m (cap i) = min i.n (cap i)) (hj : min m (cap j) = min j.n (cap j)) :
    (IsYes i ↔ IsYes j) ∧ (Promise i ↔ Promise j) := by
  refine ⟨?_, (promise_rn_iff σ τ i).symm.trans h.promise_iff⟩
  rw [← isYes_rn_iff σ τ i]
  have he := h.editDist_eq
  have hk : cap (rnInst σ τ i) = cap i := by simp [cap, rnInst, rnCQ]
  have e1 := editDist_le (rnInst σ τ i).q1 (rnInst σ τ i).q2
  have e2 := editDist_le j.q1 j.q2
  have hn : (rnInst σ τ i).n = i.n := rfl
  unfold IsYes
  rw [h.wellFormed_iff, he, hn]
  rw [he] at e1
  unfold cap at hi hj hk
  rw [hk] at e1
  constructor
  · rintro ⟨w, hw⟩; exact ⟨w, by omega⟩
  · rintro ⟨w, hw⟩; exact ⟨w, by omega⟩

end Content

section Structures

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the encoding: `FirstOrder.Language.cqPair`. -/
abbrev L : Language := Language.cqPair

variable {A : Type} [L.Structure A]

/-- `x` is a variable. -/
def IsVar (x : A) : Prop := RelMap cqpIsVar ![x]
/-- `r` is a relation symbol. -/
def IsRel (r : A) : Prop := RelMap cqpIsRel ![r]
/-- `p` is a position. -/
def IsPos (p : A) : Prop := RelMap cqpIsPos ![p]
/-- Position order. -/
def Lt (p q : A) : Prop := RelMap cqpLt ![p, q]
/-- `a` is an atom of the body of `q₁`. -/
def InQ1 (a : A) : Prop := RelMap cqpInQ1 ![a]
/-- `a` is an atom of the body of `q₂`. -/
def InQ2 (a : A) : Prop := RelMap cqpInQ2 ![a]
/-- The relation symbol of atom `a` is `r`. -/
def RelOf (a r : A) : Prop := RelMap cqpRelOf ![a, r]
/-- The argument of atom `a` at position `p` is `x`. -/
def Arg (a p x : A) : Prop := RelMap cqpArg ![a, p, x]
/-- The answer variable of `q₁` at position `p` is `x`. -/
def Head1 (p x : A) : Prop := RelMap cqpHead1 ![p, x]
/-- The answer variable of `q₂` at position `p` is `x`. -/
def Head2 (p x : A) : Prop := RelMap cqpHead2 ![p, x]
/-- `p` is in the marked set carrying the bound. -/
def Bound (p : A) : Prop := RelMap cqpBound ![p]

/-- The rank of a position: the number of positions before it. -/
noncomputable def rank (p : A) : ℕ := Nat.card {q : A // IsPos q ∧ Lt q p}

/-- The list `l` of variable names is read from the relation `H` (position, variable)
under the naming `ν`: `H p x` holds exactly when `p` is a position, `x` is a variable,
and the entry of `l` at the rank of `p` is the name of `x`; and every entry of `l` is
witnessed by some pair. -/
def ListReads (ν : A → ℕ) (H : A → A → Prop) (l : List ℕ) : Prop :=
  (∀ p x, H p x ↔ IsPos p ∧ IsVar x ∧ l[rank p]? = some (ν x)) ∧
    ∀ j < l.length, ∃ p x, H p x ∧ rank p = j

/-- The element `a` reads, under the naming `ν`, as the atom `α`: its relation
symbol is the one named `α.rel`, and its arguments read as `α.args`. -/
def AtomReads (ν : A → ℕ) (a : A) (α : Atom) : Prop :=
  (∀ r, RelOf a r ↔ IsRel r ∧ ν r = α.rel) ∧ (∃ r, RelOf a r) ∧ ListReads ν (Arg a) α.args

/-- The elements satisfying `P` read, under `ν`, as the atoms of the list `body`:
each reads as an atom of `body`, and each atom of `body` is read from one of them. -/
def BodyReads (ν : A → ℕ) (P : A → Prop) (body : List Atom) : Prop :=
  (∀ a, P a → ∃ α ∈ body, AtomReads ν a α) ∧ ∀ α ∈ body, ∃ a, P a ∧ AtomReads ν a α

/-- The structure reads as the instance `i` under the naming `ν` of its variables
and relation symbols by natural numbers. -/
structure ReadsWith (ν : A → ℕ) (i : Instance) : Prop where
  var_inj : ∀ x y, IsVar x → IsVar y → ν x = ν y → x = y
  rel_inj : ∀ r s, IsRel r → IsRel s → ν r = ν s → r = s
  head1 : ListReads ν Head1 i.q1.head
  head2 : ListReads ν Head2 i.q2.head
  body1 : BodyReads ν InQ1 i.q1.body
  body2 : BodyReads ν InQ2 i.q2.body
  bound : min (Nat.card {x : A // Bound x}) (cap i) = min i.n (cap i)

variable (A) in
/-- The structure `A` represents the instance `i`, for some naming of its variables
and relation symbols. -/
def Reads (i : Instance) : Prop := ∃ ν : A → ℕ, ReadsWith ν i

/-! ### Two readings of one structure differ by a renaming -/

theorem listReads_map {ν ν' : A → ℕ} {H : A → A → Prop} {l l' : List ℕ} {σ : Equiv.Perm ℕ}
    (hl : ListReads ν H l) (hl' : ListReads ν' H l') (hσ : ∀ x, IsVar x → σ (ν x) = ν' x) :
    l.map σ = l' := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_map]
  rcases h : l[n]? with _ | v
  · rcases h' : l'[n]? with _ | w
    · rfl
    · exfalso
      have hn : n < l'.length := (List.getElem?_eq_some_iff.mp h').1
      obtain ⟨p, x, hpx, hr⟩ := hl'.2 n hn
      have := ((hl.1 p x).mp hpx).2.2
      rw [hr, h] at this
      exact absurd this (by simp)
  · have hn : n < l.length := (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨p, x, hpx, hr⟩ := hl.2 n hn
    obtain ⟨-, hx, hv⟩ := (hl.1 p x).mp hpx
    obtain ⟨-, -, hv'⟩ := (hl'.1 p x).mp hpx
    rw [hr, h] at hv
    rw [hr] at hv'
    rw [hv', ← hσ x hx, ← Option.some.inj hv]
    rfl

theorem atomReads_rn {ν ν' : A → ℕ} {a : A} {α β : Atom} {σ τ : Equiv.Perm ℕ}
    (hα : AtomReads ν a α) (hβ : AtomReads ν' a β) (hσ : ∀ x, IsVar x → σ (ν x) = ν' x)
    (hτ : ∀ r, IsRel r → τ (ν r) = ν' r) : rnAtom σ τ α = β := by
  obtain ⟨r, hr⟩ := hα.2.1
  obtain ⟨hrel, hνr⟩ := (hα.1 r).mp hr
  obtain ⟨-, hνr'⟩ := (hβ.1 r).mp hr
  obtain ⟨β1, β2⟩ := β
  simp only [rnAtom, Atom.mk.injEq]
  exact ⟨by rw [← hνr, hτ r hrel, hνr'], listReads_map hα.2.2 hβ.2.2 hσ⟩

theorem bodyReads_rn {ν ν' : A → ℕ} {P : A → Prop} {b b' : List Atom} {σ τ : Equiv.Perm ℕ}
    (hb : BodyReads ν P b) (hb' : BodyReads ν' P b') (hσ : ∀ x, IsVar x → σ (ν x) = ν' x)
    (hτ : ∀ r, IsRel r → τ (ν r) = ν' r) (α : Atom) :
    α ∈ b.map (rnAtom σ τ) ↔ α ∈ b' := by
  rw [List.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨a, ha, hr⟩ := hb.2 β hβ
    obtain ⟨γ, hγ, hr'⟩ := hb'.1 a ha
    rwa [atomReads_rn hr hr' hσ hτ]
  · intro hα
    obtain ⟨a, ha, hr'⟩ := hb'.2 α hα
    obtain ⟨β, hβ, hr⟩ := hb.1 a ha
    exact ⟨β, hβ, atomReads_rn hr hr' hσ hτ⟩

theorem ReadsWith.sameContent [Finite A] {ν ν' : A → ℕ} {i j : Instance}
    (hi : ReadsWith ν i) (hj : ReadsWith ν' j) :
    ∃ σ τ : Equiv.Perm ℕ, SameContent (rnInst σ τ i) j := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : {x : A // IsVar x} => ν x.1)
    (fun x => ν' x.1) (fun x y h => Subtype.ext (hi.var_inj _ _ x.2 y.2 h))
    (fun x y h => Subtype.ext (hj.var_inj _ _ x.2 y.2 h))
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun x : {x : A // IsRel x} => ν x.1)
    (fun x => ν' x.1) (fun x y h => Subtype.ext (hi.rel_inj _ _ x.2 y.2 h))
    (fun x y h => Subtype.ext (hj.rel_inj _ _ x.2 y.2 h))
  have hσ' : ∀ x, IsVar x → σ (ν x) = ν' x := fun x hx => hσ ⟨x, hx⟩
  have hτ' : ∀ r, IsRel r → τ (ν r) = ν' r := fun r hr => hτ ⟨r, hr⟩
  exact ⟨σ, τ, listReads_map hi.head1 hj.head1 hσ', listReads_map hi.head2 hj.head2 hσ',
    bodyReads_rn hi.body1 hj.body1 hσ' hτ', bodyReads_rn hi.body2 hj.body2 hσ' hτ'⟩

theorem Reads.iff [Finite A] {i j : Instance} (hi : Reads A i) (hj : Reads A j) :
    (IsYes i ↔ IsYes j) ∧ (Promise i ↔ Promise j) := by
  obtain ⟨ν, hi⟩ := hi
  obtain ⟨ν', hj⟩ := hj
  obtain ⟨σ, τ, h⟩ := hi.sameContent hj
  exact isYes_iff_of_rn h _ hi.bound hj.bound

/-! ### Transport along isomorphisms -/

section Transport

variable {B : Type} [L.Structure B] (e : A ≃[L] B)

theorem relMap_equiv₃ (r : L.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j; fin_cases j <;> rfl
  rw [hv] at h
  exact h.symm

include e

theorem isVar_e (x : A) : IsVar (e x) ↔ IsVar x := (relMap_equiv₁ e _ x).symm
theorem isRel_e (x : A) : IsRel (e x) ↔ IsRel x := (relMap_equiv₁ e _ x).symm
theorem isPos_e (x : A) : IsPos (e x) ↔ IsPos x := (relMap_equiv₁ e _ x).symm
theorem inQ1_e (x : A) : InQ1 (e x) ↔ InQ1 x := (relMap_equiv₁ e _ x).symm
theorem inQ2_e (x : A) : InQ2 (e x) ↔ InQ2 x := (relMap_equiv₁ e _ x).symm
theorem bound_e (x : A) : Bound (e x) ↔ Bound x := (relMap_equiv₁ e _ x).symm
theorem lt_e (x y : A) : Lt (e x) (e y) ↔ Lt x y := (relMap_equiv₂ e _ x y).symm
theorem relOf_e (x y : A) : RelOf (e x) (e y) ↔ RelOf x y := (relMap_equiv₂ e _ x y).symm
theorem head1_e (x y : A) : Head1 (e x) (e y) ↔ Head1 x y := (relMap_equiv₂ e _ x y).symm
theorem head2_e (x y : A) : Head2 (e x) (e y) ↔ Head2 x y := (relMap_equiv₂ e _ x y).symm
theorem arg_e (x y z : A) : Arg (e x) (e y) (e z) ↔ Arg x y z :=
  (relMap_equiv₃ e _ x y z).symm

theorem rank_e (p : A) : rank (e p) = rank p := by
  unfold rank
  refine Nat.card_congr ((e.toEquiv.subtypeEquiv fun q => ?_).symm)
  change IsPos q ∧ Lt q p ↔ IsPos (e q) ∧ Lt (e q) (e p)
  rw [isPos_e e, lt_e e]

theorem listReads_e {ν : A → ℕ} {H : A → A → Prop} {H' : B → B → Prop} {l : List ℕ}
    (hH : ∀ p x, H' (e p) (e x) ↔ H p x) (h : ListReads ν H l) :
    ListReads (ν ∘ e.symm) H' l := by
  refine ⟨fun p' x' => ?_, fun j hj => ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective p'
    obtain ⟨x, rfl⟩ := e.surjective x'
    rw [hH, h.1, isPos_e e, isVar_e e, rank_e e]
    simp
  · obtain ⟨p, x, hpx, hr⟩ := h.2 j hj
    exact ⟨e p, e x, (hH p x).mpr hpx, by rw [rank_e e, hr]⟩

theorem atomReads_e {ν : A → ℕ} {a : A} {α : Atom} (h : AtomReads ν a α) :
    AtomReads (ν ∘ e.symm) (e a) α := by
  refine ⟨fun r' => ?_, ?_, listReads_e e (fun p x => arg_e e a p x) h.2.2⟩
  · obtain ⟨r, rfl⟩ := e.surjective r'
    rw [relOf_e e, h.1, isRel_e e]
    simp
  · obtain ⟨r, hr⟩ := h.2.1
    exact ⟨e r, (relOf_e e a r).mpr hr⟩

theorem bodyReads_e {ν : A → ℕ} {P : A → Prop} {P' : B → Prop} {b : List Atom}
    (hP : ∀ a, P' (e a) ↔ P a) (h : BodyReads ν P b) : BodyReads (ν ∘ e.symm) P' b := by
  refine ⟨fun a' ha' => ?_, fun α hα => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a'
    obtain ⟨α, hα, hr⟩ := h.1 a ((hP a).mp ha')
    exact ⟨α, hα, atomReads_e e hr⟩
  · obtain ⟨a, ha, hr⟩ := h.2 α hα
    exact ⟨e a, (hP a).mpr ha, atomReads_e e hr⟩

theorem ReadsWith.transport {ν : A → ℕ} {i : Instance} (h : ReadsWith ν i) :
    ReadsWith (ν ∘ e.symm) i where
  var_inj x' y' hx hy hxy := by
    obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    rw [h.var_inj x y ((isVar_e e x).mp hx) ((isVar_e e y).mp hy) (by simpa using hxy)]
  rel_inj x' y' hx hy hxy := by
    obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    rw [h.rel_inj x y ((isRel_e e x).mp hx) ((isRel_e e y).mp hy) (by simpa using hxy)]
  head1 := listReads_e e (head1_e e) h.head1
  head2 := listReads_e e (head2_e e) h.head2
  body1 := bodyReads_e e (inQ1_e e) h.body1
  body2 := bodyReads_e e (inQ2_e e) h.body2
  bound := by
    rw [← h.bound]
    congr 1
    refine Nat.card_congr ((e.toEquiv.subtypeEquiv fun q => ?_).symm)
    exact (bound_e e q).symm

theorem Reads.transport {i : Instance} (h : Reads A i) : Reads B i := by
  obtain ⟨ν, h⟩ := h
  exact ⟨_, h.transport e⟩

end Transport

end Structures

section Encoding

open FirstOrder Language Structure DescriptiveComplexity

/-! ### Size estimates -/

theorem one_le_binLen (m : ℕ) : 1 ≤ binLen m := le_max_left _ _

theorem length_le_sum_binLen (l : List ℕ) : l.length ≤ (l.map binLen).sum := by
  have := List.length_le_sum_of_one_le (l.map binLen) (by
    intro x hx
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
    exact one_le_binLen m)
  simpa using this

theorem atom_size_ge (α : Atom) : α.args.length + 2 ≤ α.size := by
  have h1 := one_le_binLen α.rel
  have h2 := length_le_sum_binLen α.args
  unfold Atom.size; omega

theorem body_size_ge (b : List Atom) :
    (b.flatMap Atom.args).length + 2 * b.length ≤ (b.map Atom.size).sum := by
  induction b with
  | nil => simp
  | cons α b ih =>
    have := atom_size_ge α
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons]
    omega

theorem args_le_flatMap {b : List Atom} {α : Atom} (h : α ∈ b) :
    α.args.length ≤ (b.flatMap Atom.args).length := by
  induction b with
  | nil => simp at h
  | cons β b ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem cq_size_ge (q : CQ) :
    q.head.length + (q.body.flatMap Atom.args).length + 2 * q.body.length + 1 ≤ q.size := by
  have h1 := length_le_sum_binLen q.head
  have h2 := body_size_ge q.body
  unfold CQ.size; omega

theorem size_ge (i : Instance) :
    i.q1.head.length + i.q2.head.length + (i.q1.body.flatMap Atom.args).length +
      (i.q2.body.flatMap Atom.args).length + 2 * (i.q1.body.length + i.q2.body.length) + 2
      ≤ size i := by
  have h1 := cq_size_ge i.q1
  have h2 := cq_size_ge i.q2
  have h3 := one_le_binLen i.n
  unfold size; omega

/-! ### The universe of an encoded instance -/

/-- The variables occurring in an instance, with repetitions. -/
def varList (i : Instance) : List ℕ :=
  i.q1.head ++ i.q2.head ++ (i.q1.body ++ i.q2.body).flatMap Atom.args

/-- The relation symbols occurring in an instance, with repetitions. -/
def relList (i : Instance) : List ℕ := (i.q1.body ++ i.q2.body).map Atom.rel

/-- The variables occurring in an instance. -/
def varSet (i : Instance) : Finset ℕ := (varList i).toFinset

/-- The relation symbols occurring in an instance. -/
def relSet (i : Instance) : Finset ℕ := (relList i).toFinset

/-- The elements of the structure encoding the instance `i`: `size i` positions, one
element per variable and per relation symbol occurring in `i`, and one element per
entry of the body of `q₁` and of `q₂`. -/
inductive Elt (i : Instance) : Type
  /-- The position of index `j`. -/
  | pos : Fin (size i) → Elt i
  /-- A variable. -/
  | var : {v // v ∈ varSet i} → Elt i
  /-- A relation symbol. -/
  | rel : {r // r ∈ relSet i} → Elt i
  /-- The atom at index `k` of the body of `q₁`. -/
  | atom1 : Fin i.q1.body.length → Elt i
  /-- The atom at index `k` of the body of `q₂`. -/
  | atom2 : Fin i.q2.body.length → Elt i
  deriving DecidableEq

/-- The elements of `Elt i`, as a sum type. -/
def Elt.equiv (i : Instance) : Elt i ≃
    Fin (size i) ⊕ {v // v ∈ varSet i} ⊕ {r // r ∈ relSet i} ⊕
      Fin i.q1.body.length ⊕ Fin i.q2.body.length where
  toFun
    | .pos j => .inl j
    | .var v => .inr (.inl v)
    | .rel r => .inr (.inr (.inl r))
    | .atom1 k => .inr (.inr (.inr (.inl k)))
    | .atom2 k => .inr (.inr (.inr (.inr k)))
  invFun
    | .inl j => .pos j
    | .inr (.inl v) => .var v
    | .inr (.inr (.inl r)) => .rel r
    | .inr (.inr (.inr (.inl k))) => .atom1 k
    | .inr (.inr (.inr (.inr k))) => .atom2 k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | x | x | x | x <;> rfl

instance (i : Instance) : Fintype (Elt i) := Fintype.ofEquiv _ (Elt.equiv i).symm

theorem card_elt (i : Instance) :
    Fintype.card (Elt i) = size i + (varSet i).card + (relSet i).card +
      i.q1.body.length + i.q2.body.length := by
  rw [Fintype.card_congr (Elt.equiv i)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  ring

/-- The atom an element stands for, if any. -/
def Elt.atom? {i : Instance} : Elt i → Option Atom
  | .atom1 k => some i.q1.body[k]
  | .atom2 k => some i.q2.body[k]
  | _ => none

/-- The name of a variable or relation-symbol element (`0` for other elements). -/
def Elt.nm {i : Instance} : Elt i → ℕ
  | .var v => v.1
  | .rel r => r.1
  | _ => 0

/-- The encoder: the relations of the structure encoding `i`. -/
def encRel (i : Instance) : ∀ {n}, L.Relations n → (Fin n → Elt i) → Bool
  | _, .isVar, x => match x 0 with
    | .var _ => true
    | _ => false
  | _, .isRel, x => match x 0 with
    | .rel _ => true
    | _ => false
  | _, .isPos, x => match x 0 with
    | .pos _ => true
    | _ => false
  | _, .lt, x => match x 0, x 1 with
    | .pos j, .pos k => decide (j < k)
    | _, _ => false
  | _, .inQ1, x => match x 0 with
    | .atom1 _ => true
    | _ => false
  | _, .inQ2, x => match x 0 with
    | .atom2 _ => true
    | _ => false
  | _, .relOf, x => match (x 0).atom?, x 1 with
    | some α, .rel r => decide (α.rel = r.1)
    | _, _ => false
  | _, .arg, x => match (x 0).atom?, x 1, x 2 with
    | some α, .pos j, .var v => decide (α.args[j.1]? = some v.1)
    | _, _, _ => false
  | _, .head1, x => match x 0, x 1 with
    | .pos j, .var v => decide (i.q1.head[j.1]? = some v.1)
    | _, _ => false
  | _, .head2, x => match x 0, x 1 with
    | .pos j, .var v => decide (i.q2.head[j.1]? = some v.1)
    | _, _ => false
  | _, .bound, x => match x 0 with
    | .pos j => decide (j.1 < min i.n (cap i))
    | _ => false

/-- The structure on `Elt i` given by the encoder. -/
instance eltStr (i : Instance) : L.Structure (Elt i) where
  funMap f := isEmptyElim f
  RelMap R x := encRel i R x = true

theorem varList_length (i : Instance) : (varList i).length ≤ size i := by
  have := size_ge i
  simp only [varList, List.flatMap_append, List.length_append] at *
  omega

theorem relList_length (i : Instance) : (relList i).length ≤ size i := by
  have := size_ge i
  simp only [relList, List.length_map, List.length_append] at *
  omega

theorem cap_le (i : Instance) : cap i ≤ size i := by
  have := size_ge i; unfold cap; omega

theorem head1_le (i : Instance) : i.q1.head.length ≤ size i := by
  have := size_ge i; omega

theorem head2_le (i : Instance) : i.q2.head.length ≤ size i := by
  have := size_ge i; omega

theorem args_le (i : Instance) {α : Atom} (h : α ∈ i.q1.body ++ i.q2.body) :
    α.args.length ≤ size i := by
  have := size_ge i
  rcases List.mem_append.mp h with h | h
  · have := args_le_flatMap h; omega
  · have := args_le_flatMap h; omega

theorem mem_varSet_head1 {i : Instance} {v : ℕ} (h : v ∈ i.q1.head) : v ∈ varSet i := by
  simp [varSet, varList, h]

theorem mem_varSet_head2 {i : Instance} {v : ℕ} (h : v ∈ i.q2.head) : v ∈ varSet i := by
  simp [varSet, varList, h]

theorem mem_varSet_args {i : Instance} {α : Atom} (hα : α ∈ i.q1.body ++ i.q2.body) {v : ℕ}
    (h : v ∈ α.args) : v ∈ varSet i := by
  simp only [varSet, varList, List.mem_toFinset, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨α, by simpa using hα, h⟩

theorem mem_relSet {i : Instance} {α : Atom} (hα : α ∈ i.q1.body ++ i.q2.body) :
    α.rel ∈ relSet i := by
  simp only [relSet, relList, List.mem_toFinset, List.mem_map]
  exact ⟨α, hα, rfl⟩

/-- The encoding of instances: universe `Elt i`, relations `encRel i`, declared size
`Problem.size`. -/
def encoding : Encoding L Instance where
  size := size
  Univ := Elt
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R => encRel i R
  card_le := Encoding.linear_bound (c := 5) fun i => by
    have h1 := (varSet i).card_le_card (s := varSet i) le_rfl
    have hv : (varSet i).card ≤ size i :=
      (List.toFinset_card_le _).trans (varList_length i)
    have hr : (relSet i).card ≤ size i :=
      (List.toFinset_card_le _).trans (relList_length i)
    have hc := cap_le i
    rw [Nat.card_eq_fintype_card, card_elt]
    unfold cap at hc
    omega
  le_card := Encoding.linear_bound (c := 1) fun i => by
    rw [Nat.card_eq_fintype_card, card_elt]
    omega

theorem encoding_size : encoding.size = size := rfl

/-! ### Encoded structures read as their instance -/

section EncodedReads

variable {i : Instance}

theorem relMap_elt {n} (R : L.Relations n) (x : Fin n → Elt i) :
    RelMap R x ↔ encRel i R x = true := Iff.rfl

theorem isPos_elt (p : Elt i) : IsPos p ↔ ∃ j, p = .pos j := by
  cases p <;> simp [IsPos, relMap_elt, encRel]

theorem isVar_elt (x : Elt i) : IsVar x ↔ ∃ v, x = .var v := by
  cases x <;> simp [IsVar, relMap_elt, encRel]

theorem isRel_elt (x : Elt i) : IsRel x ↔ ∃ r, x = .rel r := by
  cases x <;> simp [IsRel, relMap_elt, encRel]

theorem lt_elt (p q : Elt i) : Lt p q ↔ ∃ j k, p = .pos j ∧ q = .pos k ∧ j < k := by
  cases p <;> cases q <;> simp [Lt, relMap_elt, encRel]

theorem rank_pos (j : Fin (size i)) : rank (Elt.pos j) = j.1 := by
  classical
  unfold rank
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun q : Elt i => IsPos q ∧ Lt q (Elt.pos j)) =
      (Finset.univ.filter fun k : Fin (size i) => k.1 < j.1).map
        ⟨Elt.pos, fun a b h => by cases h; rfl⟩ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      isPos_elt, lt_elt]
    constructor
    · rintro ⟨-, j', k, rfl, hk, hjk⟩
      cases hk
      exact ⟨j', hjk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, k, j, rfl, rfl, hk⟩
  rw [this, Finset.card_map, Fin.card_filter_val_lt]
  exact min_eq_right j.2.le

theorem listReads_elt (l : List ℕ) (hl : l.length ≤ size i) (hv : ∀ v ∈ l, v ∈ varSet i)
    (H : Elt i → Elt i → Prop)
    (hH : ∀ p x, H p x ↔ ∃ j v, p = .pos j ∧ x = .var v ∧ l[j.1]? = some v.1) :
    ListReads Elt.nm H l := by
  refine ⟨fun p x => ?_, fun k hk => ?_⟩
  · rw [hH]
    cases p <;> cases x <;> simp [isPos_elt, isVar_elt, rank_pos, Elt.nm]
  · refine ⟨.pos ⟨k, lt_of_lt_of_le hk hl⟩, .var ⟨l[k], hv _ (List.getElem_mem hk)⟩,
      (hH _ _).mpr ⟨_, _, rfl, rfl, List.getElem?_eq_getElem hk⟩, rank_pos _⟩

theorem atomReads_elt (a : Elt i) (α : Atom) (ha : a.atom? = some α)
    (hα : α ∈ i.q1.body ++ i.q2.body) : AtomReads Elt.nm a α := by
  refine ⟨fun r => ?_, ⟨.rel ⟨α.rel, mem_relSet hα⟩, ?_⟩,
    listReads_elt α.args (args_le i hα) (fun v hv => mem_varSet_args hα hv) _ fun p x => ?_⟩
  · cases r <;> simp [RelOf, relMap_elt, encRel, ha, isRel_elt, Elt.nm, eq_comm]
  · simp [RelOf, relMap_elt, encRel, ha]
  · cases p <;> cases x <;> simp [Arg, relMap_elt, encRel, ha]

theorem bodyReads_elt1 : BodyReads (Elt.nm (i := i)) InQ1 i.q1.body := by
  refine ⟨fun a ha => ?_, fun α hα => ?_⟩
  · cases a <;> simp [InQ1, relMap_elt, encRel] at ha
    rename_i k
    exact ⟨_, List.getElem_mem k.2, atomReads_elt _ _ rfl
      (List.mem_append_left _ (List.getElem_mem k.2))⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hα
    exact ⟨.atom1 ⟨k, hk⟩, rfl, atomReads_elt _ _ rfl (List.mem_append_left _ hα)⟩

theorem bodyReads_elt2 : BodyReads (Elt.nm (i := i)) InQ2 i.q2.body := by
  refine ⟨fun a ha => ?_, fun α hα => ?_⟩
  · cases a <;> simp [InQ2, relMap_elt, encRel] at ha
    rename_i k
    exact ⟨_, List.getElem_mem k.2, atomReads_elt _ _ rfl
      (List.mem_append_right _ (List.getElem_mem k.2))⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hα
    exact ⟨.atom2 ⟨k, hk⟩, rfl, atomReads_elt _ _ rfl (List.mem_append_right _ hα)⟩

theorem card_bound_elt : Nat.card {x : Elt i // Bound x} = min i.n (cap i) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun q : Elt i => Bound q) =
      (Finset.univ.filter fun k : Fin (size i) => k.1 < min i.n (cap i)).map
        ⟨Elt.pos, fun a b h => by cases h; rfl⟩ := by
    ext q
    cases q <;> simp [Bound, relMap_elt, encRel]
    rename_i j
    exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, he⟩ => by cases he; exact hk⟩
  rw [this, Finset.card_map, Fin.card_filter_val_lt]
  have := cap_le i
  omega

theorem readsWith_elt : ReadsWith (Elt.nm (i := i)) i where
  var_inj x y hx hy h := by
    obtain ⟨v, rfl⟩ := (isVar_elt x).mp hx
    obtain ⟨w, rfl⟩ := (isVar_elt y).mp hy
    exact congrArg _ (Subtype.ext h)
  rel_inj x y hx hy h := by
    obtain ⟨v, rfl⟩ := (isRel_elt x).mp hx
    obtain ⟨w, rfl⟩ := (isRel_elt y).mp hy
    exact congrArg _ (Subtype.ext h)
  head1 := listReads_elt _ (head1_le i) (fun _ => mem_varSet_head1) _ fun p x => by
    cases p <;> cases x <;> simp [Head1, relMap_elt, encRel]
  head2 := listReads_elt _ (head2_le i) (fun _ => mem_varSet_head2) _ fun p x => by
    cases p <;> cases x <;> simp [Head2, relMap_elt, encRel]
  body1 := bodyReads_elt1
  body2 := bodyReads_elt2
  bound := by rw [card_bound_elt]; omega

theorem reads_elt : Reads (Elt i) i := ⟨_, readsWith_elt⟩

end EncodedReads

end Encoding

section WellFormed

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [L.Structure A]

/-- The relation `H` (position, variable) encodes a list: it relates positions to
variables, at most one variable per position, and the positions it uses are closed
downwards. -/
def ListOK (H : A → A → Prop) : Prop :=
  (∀ p x, H p x → IsPos p ∧ IsVar x) ∧ (∀ p x y, H p x → H p y → x = y) ∧
    ∀ p q x, H p x → Lt q p → ∃ y, H q y

variable (A) in
/-- Well-formedness of a structure: `lt` is a strict linear order on the positions,
the answer variables of each query and the arguments of each atom form lists, and
each atom has exactly one relation symbol. -/
def Clean : Prop :=
  (∀ p q : A, Lt p q → IsPos p ∧ IsPos q) ∧ (∀ p : A, ¬Lt p p) ∧
    (∀ p q r : A, Lt p q → Lt q r → Lt p r) ∧
    (∀ p q : A, IsPos p → IsPos q → p = q ∨ Lt p q ∨ Lt q p) ∧
    ListOK (Head1 (A := A)) ∧ ListOK (Head2 (A := A)) ∧
    (∀ a : A, InQ1 a ∨ InQ2 a → ∃ r, RelOf a r ∧ IsRel r ∧ ∀ s, RelOf a s → s = r) ∧
    ∀ a : A, ListOK (Arg a)

/-- `lt` only relates positions. -/
noncomputable def wfLtPos : L.Sentence := fo% ∀ p q, cqpLt(p, q) → cqpIsPos(p) ∧ cqpIsPos(q)
/-- `lt` is irreflexive. -/
noncomputable def wfLtIrrefl : L.Sentence := fo% ∀ p, ¬ cqpLt(p, p)
/-- `lt` is transitive. -/
noncomputable def wfLtTrans : L.Sentence :=
  fo% ∀ p q r, cqpLt(p, q) ∧ cqpLt(q, r) → cqpLt(p, r)
/-- `lt` is total on positions. -/
noncomputable def wfLtTotal : L.Sentence :=
  fo% ∀ p q, cqpIsPos(p) ∧ cqpIsPos(q) → p ≐ q ∨ cqpLt(p, q) ∨ cqpLt(q, p)
/-- The binary relation `h` relates positions to variables. -/
noncomputable def wfTyped (h : L.Relations 2) : L.Sentence :=
  fo% ∀ p x, (h)(p, x) → cqpIsPos(p) ∧ cqpIsVar(x)
/-- The binary relation `h` relates each position to at most one variable. -/
noncomputable def wfFun (h : L.Relations 2) : L.Sentence :=
  fo% ∀ p x y, (h)(p, x) ∧ (h)(p, y) → x ≐ y
/-- The positions used by the binary relation `h` are closed downwards. -/
noncomputable def wfDown (h : L.Relations 2) : L.Sentence :=
  fo% ∀ p q x, (h)(p, x) ∧ cqpLt(q, p) → ∃ y, (h)(q, y)
/-- Each atom has exactly one relation symbol. -/
noncomputable def wfRelOf : L.Sentence :=
  fo% ∀ a, cqpInQ1(a) ∨ cqpInQ2(a) →
    ∃ r, cqpRelOf(a, r) ∧ cqpIsRel(r) ∧ ∀ s, cqpRelOf(a, s) → s ≐ r
/-- `arg` relates positions to variables. -/
noncomputable def wfArgTyped : L.Sentence :=
  fo% ∀ a p x, cqpArg(a, p, x) → cqpIsPos(p) ∧ cqpIsVar(x)
/-- `arg` relates each atom and position to at most one variable. -/
noncomputable def wfArgFun : L.Sentence :=
  fo% ∀ a p x y, cqpArg(a, p, x) ∧ cqpArg(a, p, y) → x ≐ y
/-- The positions used by the arguments of an atom are closed downwards. -/
noncomputable def wfArgDown : L.Sentence :=
  fo% ∀ a p q x, cqpArg(a, p, x) ∧ cqpLt(q, p) → ∃ y, cqpArg(a, q, y)

theorem realize_vec3 {M α : Type} [L.Structure M] (v : α → M) (a b c : α) :
    (fun j => Term.realize v
      (![Term.var a, Term.var b, Term.var c] j : L.Term α) : Fin 3 → M) = ![v a, v b, v c] := by
  funext j; fin_cases j <;> rfl

theorem realize_wfLtPos : A ⊨ wfLtPos ↔ ∀ p q : A, Lt p q → IsPos p ∧ IsPos q := by
  simp only [wfLtPos, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr, Lt, IsPos]
  exact ⟨fun h p q => h ![p, q], fun h xs => h (xs 0) (xs 1)⟩

theorem realize_wfLtIrrefl : A ⊨ wfLtIrrefl ↔ ∀ p : A, ¬Lt p p := by
  simp only [wfLtIrrefl, Sentence.Realize, Formula.realize_iAlls, Formula.realize_not,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Lt]
  exact ⟨fun h p => h ![p], fun h xs => h (xs 0)⟩

theorem realize_wfLtTrans : A ⊨ wfLtTrans ↔ ∀ p q r : A, Lt p q → Lt q r → Lt p r := by
  simp only [wfLtTrans, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Lt]
  exact ⟨fun h p q r h1 h2 => h ![p, q, r] ⟨h1, h2⟩, fun h xs hx => h _ _ _ hx.1 hx.2⟩

theorem realize_wfLtTotal :
    A ⊨ wfLtTotal ↔ ∀ p q : A, IsPos p → IsPos q → p = q ∨ Lt p q ∨ Lt q p := by
  simp only [wfLtTotal, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Lt, IsPos]
  exact ⟨fun h p q h1 h2 => h ![p, q] ⟨h1, h2⟩, fun h xs hx => h _ _ hx.1 hx.2⟩

theorem realize_wfTyped (h : L.Relations 2) :
    A ⊨ wfTyped h ↔ ∀ p x : A, RelMap h ![p, x] → IsPos p ∧ IsVar x := by
  simp only [wfTyped, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr, IsVar, IsPos]
  exact ⟨fun h p q => h ![p, q], fun h xs => h (xs 0) (xs 1)⟩

theorem realize_wfFun (h : L.Relations 2) :
    A ⊨ wfFun h ↔ ∀ p x y : A, RelMap h ![p, x] → RelMap h ![p, y] → x = y := by
  simp only [wfFun, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h p x y h1 h2 => h ![p, x, y] ⟨h1, h2⟩, fun h xs hx => h _ _ _ hx.1 hx.2⟩

theorem realize_wfDown (h : L.Relations 2) :
    A ⊨ wfDown h ↔ ∀ p q x : A, RelMap h ![p, x] → Lt q p → ∃ y, RelMap h ![q, y] := by
  simp only [wfDown, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Lt]
  refine ⟨fun h p q x h1 h2 => ?_, fun h xs hx => ?_⟩
  · obtain ⟨ys, hy⟩ := h ![p, q, x] ⟨h1, h2⟩
    exact ⟨ys 0, hy⟩
  · obtain ⟨y, hy⟩ := h _ _ _ hx.1 hx.2
    exact ⟨![y], hy⟩

theorem realize_wfRelOf : A ⊨ wfRelOf ↔
    ∀ a : A, InQ1 a ∨ InQ2 a → ∃ r, RelOf a r ∧ IsRel r ∧ ∀ s, RelOf a s → s = r := by
  simp only [wfRelOf, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl, InQ1, InQ2, RelOf, IsRel]
  refine ⟨fun h a ha => ?_, fun h xs hx => ?_⟩
  · obtain ⟨ys, hy1, hy2, hy3⟩ := h ![a] ha
    exact ⟨ys 0, hy1, hy2, fun s hs => hy3 ![s] hs⟩
  · obtain ⟨r, h1, h2, h3⟩ := h _ hx
    exact ⟨![r], h1, h2, fun zs hz => h3 _ hz⟩

theorem realize_wfArgTyped :
    A ⊨ wfArgTyped ↔ ∀ a p x : A, Arg a p x → IsPos p ∧ IsVar x := by
  simp only [wfArgTyped, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel, realize_vec3,
    Term.realize_var, Sum.elim_inr, Arg, IsPos, IsVar]
  exact ⟨fun h a p x => h ![a, p, x], fun h xs => h (xs 0) (xs 1) (xs 2)⟩

theorem realize_wfArgFun :
    A ⊨ wfArgFun ↔ ∀ a p x y : A, Arg a p x → Arg a p y → x = y := by
  simp only [wfArgFun, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel, realize_vec3, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Arg]
  exact ⟨fun h a p x y h1 h2 => h ![a, p, x, y] ⟨h1, h2⟩, fun h xs hx => h _ _ _ _ hx.1 hx.2⟩

theorem realize_wfArgDown :
    A ⊨ wfArgDown ↔ ∀ a p q x : A, Arg a p x → Lt q p → ∃ y, Arg a q y := by
  simp only [wfArgDown, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_rel, realize_vec3,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Arg, Lt]
  refine ⟨fun h a p q x h1 h2 => ?_, fun h xs hx => ?_⟩
  · obtain ⟨ys, hy⟩ := h ![a, p, q, x] ⟨h1, h2⟩
    exact ⟨ys 0, hy⟩
  · obtain ⟨y, hy⟩ := h _ _ _ _ hx.1 hx.2
    exact ⟨![y], hy⟩

/-- The well-formedness sentence: the conjunction of the conditions above. -/
noncomputable def wfSentence : L.Sentence :=
  wfLtPos ⊓ wfLtIrrefl ⊓ wfLtTrans ⊓ wfLtTotal ⊓
    (wfTyped cqpHead1 ⊓ wfFun cqpHead1 ⊓ wfDown cqpHead1) ⊓
    (wfTyped cqpHead2 ⊓ wfFun cqpHead2 ⊓ wfDown cqpHead2) ⊓
    wfRelOf ⊓ (wfArgTyped ⊓ wfArgFun ⊓ wfArgDown)

theorem realize_wfSentence : A ⊨ wfSentence ↔ Clean A := by
  simp only [wfSentence, Sentence.realize_inf, realize_wfLtPos, realize_wfLtIrrefl,
    realize_wfLtTrans, realize_wfLtTotal, realize_wfRelOf, realize_wfArgTyped,
    realize_wfArgFun, realize_wfArgDown, realize_wfTyped, realize_wfFun, realize_wfDown]
  unfold Clean ListOK
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩, ⟨h8, h9⟩, h10⟩, h11⟩, ⟨h12, h13⟩, h14⟩
    exact ⟨h1, h2, h3, h4, ⟨h5, h6, h7⟩, ⟨h8, h9, h10⟩, h11, fun a => ⟨h12 a, h13 a, h14 a⟩⟩
  · rintro ⟨h1, h2, h3, h4, ⟨h5, h6, h7⟩, ⟨h8, h9, h10⟩, h11, h12⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩, ⟨h8, h9⟩, h10⟩, h11⟩,
      ⟨fun a => (h12 a).1, fun a => (h12 a).2.1⟩, fun a => (h12 a).2.2⟩

end WellFormed

section EncodedClean

open FirstOrder Language Structure DescriptiveComplexity

variable {i : Instance}

theorem atom?_mem {a : Elt i} {α : Atom} (h : a.atom? = some α) :
    α ∈ i.q1.body ++ i.q2.body := by
  cases a <;> simp [Elt.atom?] at h <;> rw [← h] <;> simp

theorem listOK_elt (l : List ℕ) (hv : ∀ v ∈ l, v ∈ varSet i) (H : Elt i → Elt i → Prop)
    (hH : ∀ p x, H p x ↔ ∃ j v, p = .pos j ∧ x = .var v ∧ l[j.1]? = some v.1) :
    ListOK H := by
  refine ⟨fun p x h => ?_, fun p x y hx hy => ?_, fun p q x h hq => ?_⟩
  · obtain ⟨j, v, rfl, rfl, -⟩ := (hH _ _).mp h
    exact ⟨(isPos_elt _).mpr ⟨j, rfl⟩, (isVar_elt _).mpr ⟨v, rfl⟩⟩
  · obtain ⟨j, v, rfl, rfl, hv1⟩ := (hH _ _).mp hx
    obtain ⟨j', w, hj, rfl, hw⟩ := (hH _ _).mp hy
    cases hj
    rw [hv1] at hw
    exact congrArg _ (Subtype.ext (Option.some.inj hw))
  · obtain ⟨j, v, rfl, rfl, hv1⟩ := (hH _ _).mp h
    obtain ⟨k, j', rfl, hj, hkj⟩ := (lt_elt _ _).mp hq
    cases hj
    have hj : j.1 < l.length := (List.getElem?_eq_some_iff.mp hv1).1
    have hk : k.1 < l.length := lt_trans hkj hj
    exact ⟨.var ⟨l[k.1], hv _ (List.getElem_mem hk)⟩,
      (hH _ _).mpr ⟨k, _, rfl, rfl, List.getElem?_eq_getElem hk⟩⟩

theorem clean_elt : Clean (Elt i) := by
  refine ⟨fun p q h => ?_, fun p h => ?_, fun p q r h1 h2 => ?_, fun p q hp hq => ?_,
    listOK_elt _ (fun _ => mem_varSet_head1) _ fun p x => ?_,
    listOK_elt _ (fun _ => mem_varSet_head2) _ fun p x => ?_, fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨j, k, rfl, rfl, -⟩ := (lt_elt _ _).mp h
    exact ⟨(isPos_elt _).mpr ⟨j, rfl⟩, (isPos_elt _).mpr ⟨k, rfl⟩⟩
  · obtain ⟨j, k, rfl, hk, hjk⟩ := (lt_elt _ _).mp h
    cases hk
    exact lt_irrefl _ hjk
  · obtain ⟨j, k, rfl, rfl, hjk⟩ := (lt_elt _ _).mp h1
    obtain ⟨k', l, hk, rfl, hkl⟩ := (lt_elt _ _).mp h2
    cases hk
    exact (lt_elt _ _).mpr ⟨j, l, rfl, rfl, hjk.trans hkl⟩
  · obtain ⟨j, rfl⟩ := (isPos_elt _).mp hp
    obtain ⟨k, rfl⟩ := (isPos_elt _).mp hq
    rcases lt_trichotomy j k with h | rfl | h
    · exact Or.inr (Or.inl ((lt_elt _ _).mpr ⟨j, k, rfl, rfl, h⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((lt_elt _ _).mpr ⟨k, j, rfl, rfl, h⟩))
  · cases p <;> cases x <;> simp [Head1, relMap_elt, encRel]
  · cases p <;> cases x <;> simp [Head2, relMap_elt, encRel]
  · have : ∃ α, a.atom? = some α := by
      cases a <;> simp [InQ1, InQ2, relMap_elt, encRel, Elt.atom?] at ha ⊢
    obtain ⟨α, hα⟩ := this
    refine ⟨.rel ⟨α.rel, mem_relSet (atom?_mem hα)⟩, ?_, (isRel_elt _).mpr ⟨_, rfl⟩,
      fun s hs => ?_⟩
    · simp [RelOf, relMap_elt, encRel, hα]
    · cases s <;> simp [RelOf, relMap_elt, encRel, hα] at hs
      rename_i s
      exact congrArg _ (Subtype.ext hs.symm)
  · rcases hα : a.atom? with _ | α
    · refine ⟨fun p x h => ?_, fun p x y h => ?_, fun p q x h => ?_⟩ <;>
        simp [Arg, relMap_elt, encRel, hα] at h
    · exact listOK_elt α.args (fun v hv => mem_varSet_args (atom?_mem hα) hv) _ fun p x => by
        cases p <;> cases x <;> simp [Arg, relMap_elt, encRel, hα]

end EncodedClean

section Decoder

open FirstOrder Language Structure DescriptiveComplexity

variable (S : FinPresentation L)

instance decRelMap {n} (R : L.Relations n) (x : Fin n → Fin S.card) : Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

instance : DecidablePred (IsVar (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (IsRel (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (IsPos (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (InQ1 (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (InQ2 (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidablePred (Bound (A := Fin S.card)) := fun _ => decRelMap S _ _
instance : DecidableRel (Lt (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance : DecidableRel (RelOf (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance : DecidableRel (Head1 (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance : DecidableRel (Head2 (A := Fin S.card)) := fun _ _ => decRelMap S _ _
instance (a : Fin S.card) : DecidableRel (Arg a) := fun _ _ => decRelMap S _ _

set_option synthInstance.maxSize 4096 in
instance : Decidable (Clean (Fin S.card)) := by
  unfold Clean ListOK; infer_instance

/-- The rank of a position of a presented structure: the number of positions before it. -/
def rankF (p : Fin S.card) : ℕ := (Finset.univ.filter fun q => IsPos q ∧ Lt q p).card

/-- The list read from a relation `H` (position, variable) of a presented structure: its
length is the number of positions used by `H`, and its entry `k` is the index of the
variable `H` relates to the position of rank `k`. -/
def readList (H : Fin S.card → Fin S.card → Prop) [DecidableRel H] : List ℕ :=
  List.ofFn (n := (Finset.univ.filter fun p => ∃ x, H p x).card) fun k =>
    ∑ px ∈ Finset.univ.filter
      (fun px : Fin S.card × Fin S.card => H px.1 px.2 ∧ rankF S px.1 = k.1), (px.2 : ℕ)

/-- The index of the relation symbol of an atom of a presented structure. -/
def relName (a : Fin S.card) : ℕ := ∑ r ∈ Finset.univ.filter (fun r => RelOf a r), (r : ℕ)

/-- The atom read from an element of a presented structure. -/
def readAtom (a : Fin S.card) : Atom := ⟨relName S a, readList S (Arg a)⟩

/-- The body read from the elements satisfying `P`, in the order of their indices. -/
def readBody (P : Fin S.card → Prop) [DecidablePred P] : List Atom :=
  ((List.finRange S.card).filter (fun a => decide (P a))).map (readAtom S)

/-- The instance read from a presented structure: variables and relation symbols are
named by their indices. -/
def build : Instance :=
  ⟨⟨readList S (Head1 (A := Fin S.card)), readBody S (InQ1 (A := Fin S.card))⟩,
    ⟨readList S (Head2 (A := Fin S.card)), readBody S (InQ2 (A := Fin S.card))⟩,
    (Finset.univ.filter fun x : Fin S.card => Bound x).card⟩

/-- The decoder: the instance read from a well-formed presented structure. -/
def dec : Option Instance := if Clean (Fin S.card) then some (build S) else none

variable {S}

theorem rank_eq (p : Fin S.card) : rank p = rankF S p := by
  unfold rank rankF
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

section Clean

variable (hc : Clean (Fin S.card))
include hc

theorem rankF_lt_of_lt {p q : Fin S.card} (hp : IsPos p) (hpq : Lt p q) :
    rankF S p < rankF S q := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, by simp [hp, hpq], by simp [hc.2.1 p]⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, hc.2.2.1 _ _ _ hr.2 hpq⟩

theorem rankF_inj {p q : Fin S.card} (hp : IsPos p) (hq : IsPos q)
    (h : rankF S p = rankF S q) : p = q := by
  rcases hc.2.2.2.1 p q hp hq with h' | h' | h'
  · exact h'
  · exact absurd h (rankF_lt_of_lt hc hp h').ne
  · exact absurd h.symm (rankF_lt_of_lt hc hq h').ne

theorem listReads_dec (H : Fin S.card → Fin S.card → Prop) [DecidableRel H] (hok : ListOK H) :
    ListReads Fin.val H (readList S H) := by
  obtain ⟨htyp, hfun, hdown⟩ := hok
  set D := Finset.univ.filter fun p => ∃ x, H p x with hD
  have hrank : ∀ p ∈ D, rankF S p < D.card := by
    intro p hp
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hp).2
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨p, hp, by simp [hc.2.1 p]⟩
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hD] at hq ⊢
      exact hdown p q x hx hq.2
  have hsurj : ∀ k < D.card, ∃ p ∈ D, rankF S p = k := by
    intro k hk
    obtain ⟨p, hp, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := D)
      (t := Finset.range D.card) (fun p _ => rankF S p)
      (fun p hp => Finset.mem_range.mpr (hrank p hp))
      (fun p q hp hq h => by
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hq).2
        exact rankF_inj hc (htyp _ _ hx).1 (htyp _ _ hy).1 h)
      (by simp) k (Finset.mem_range.mpr hk)
    exact ⟨p, hp, h.symm⟩
  have hentry : ∀ p x, H p x →
      ∑ px ∈ Finset.univ.filter
        (fun px : Fin S.card × Fin S.card => H px.1 px.2 ∧ rankF S px.1 = rankF S p),
        (px.2 : ℕ) = x.1 := by
    intro p x hx
    have : Finset.univ.filter
        (fun px : Fin S.card × Fin S.card => H px.1 px.2 ∧ rankF S px.1 = rankF S p) =
        {(p, x)} := by
      ext ⟨p', x'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have hp : p' = p := rankF_inj hc (htyp _ _ h1).1 (htyp _ _ hx).1 h2
        subst hp
        exact ⟨rfl, hfun _ _ _ h1 hx⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hx, rfl⟩
    rw [this, Finset.sum_singleton]
  have hget : ∀ p x, H p x → (readList S H)[rankF S p]? = some x.1 := by
    intro p x hx
    have hp : p ∈ D := by simp [hD]; exact ⟨x, hx⟩
    unfold readList
    rw [List.getElem?_ofFn, dite_eq_left (hrank p hp)]
    exact congrArg some (hentry p x hx)
  refine ⟨fun p x => ?_, fun j hj => ?_⟩
  · rw [rank_eq]
    constructor
    · intro hx
      exact ⟨(htyp _ _ hx).1, (htyp _ _ hx).2, hget p x hx⟩
    · rintro ⟨hp, -, he⟩
      have hlt : rankF S p < D.card := by
        have := (List.getElem?_eq_some_iff.mp he).1
        simpa [readList] using this
      obtain ⟨p', hp', hr⟩ := hsurj _ hlt
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hp').2
      have : p' = p := rankF_inj hc (htyp _ _ hy).1 hp hr
      subst this
      have := hget _ _ hy
      rw [he] at this
      have hxy : x = y := Fin.ext (Option.some.inj this)
      rwa [hxy]
  · have hj' : j < D.card := by simpa [readList] using hj
    obtain ⟨p, hp, hr⟩ := hsurj j hj'
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨p, x, hx, by rw [rank_eq, hr]⟩

theorem atomReads_dec {a : Fin S.card} (ha : InQ1 a ∨ InQ2 a) :
    AtomReads Fin.val a (readAtom S a) := by
  obtain ⟨r0, hr0, hrel, huniq⟩ := hc.2.2.2.2.2.2.1 a ha
  have hname : relName S a = r0.1 := by
    have : Finset.univ.filter (fun r => RelOf a r) = {r0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq r, fun h => h ▸ hr0⟩
    rw [relName, this, Finset.sum_singleton]
  refine ⟨fun r => ?_, ⟨r0, hr0⟩, listReads_dec hc _ (hc.2.2.2.2.2.2.2 a)⟩
  simp only [readAtom, hname]
  constructor
  · intro h
    rw [huniq r h]
    exact ⟨hrel, rfl⟩
  · rintro ⟨-, h⟩
    rw [Fin.ext h]
    exact hr0

theorem bodyReads_dec (P : Fin S.card → Prop) [DecidablePred P] (hP : ∀ a, P a → InQ1 a ∨ InQ2 a) :
    BodyReads Fin.val P (readBody S P) := by
  refine ⟨fun a ha => ⟨readAtom S a, ?_, atomReads_dec hc (hP a ha)⟩, fun α hα => ?_⟩
  · simp only [readBody, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨a, ha, rfl⟩
  · simp only [readBody, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hα
    obtain ⟨a, ha, rfl⟩ := hα
    exact ⟨a, ha, atomReads_dec hc (hP a ha)⟩

theorem readsWith_dec : ReadsWith (A := Fin S.card) Fin.val (build S) where
  var_inj _ _ _ _ h := Fin.ext h
  rel_inj _ _ _ _ h := Fin.ext h
  head1 := listReads_dec hc _ hc.2.2.2.2.1
  head2 := listReads_dec hc _ hc.2.2.2.2.2.1
  body1 := bodyReads_dec hc _ fun _ h => Or.inl h
  body2 := bodyReads_dec hc _ fun _ h => Or.inr h
  bound := by
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl

end Clean

theorem reads_of_mem_dec {i : Instance} (h : i ∈ dec S) : Reads (Fin S.card) i := by
  unfold dec at h
  split_ifs at h with hc
  · cases h
    exact ⟨_, readsWith_dec hc⟩
  · cases h

end Decoder

section Main

open FirstOrder Language Structure DescriptiveComplexity

/-- The problem on structures: the structure represents a yes-instance, that is, it
reads (`Reads`) as an instance `i` with `Problem.IsYes i`. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ i, Reads A i ∧ IsYes i
  iso_invariant e :=
    ⟨fun ⟨i, hr, hy⟩ => ⟨i, hr.transport e, hy⟩, fun ⟨i, hr, hy⟩ => ⟨i, hr.transport e.symm, hy⟩⟩

/-- The promise on structures: the structure represents an instance satisfying
`Problem.Promise`, that is, whose two queries are cores. -/
def promise : DecisionProblem L where
  Holds A _ := ∃ i, Reads A i ∧ Promise i
  iso_invariant e :=
    ⟨fun ⟨i, hr, hy⟩ => ⟨i, hr.transport e, hy⟩, fun ⟨i, hr, hy⟩ => ⟨i, hr.transport e.symm, hy⟩⟩

/-- Well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem wellFormed_elt (i : Instance) : wellFormed (encoding.Univ i) :=
  (realize_wfSentence (A := Elt i)).mpr clean_elt

theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro i
  change IsYes i ↔ wellFormed (Elt i) ∧ ∃ j, Reads (Elt i) j ∧ IsYes j
  exact ⟨fun h => ⟨wellFormed_elt i, i, reads_elt, h⟩,
    fun ⟨_, _, hj, h⟩ => ((reads_elt.iff hj).1).mpr h⟩

/-- The decoding of well-formed structures. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := dec
  sound S i hi := ⟨fun h => ⟨i, reads_of_mem_dec hi, h⟩,
    fun ⟨j, hj, h⟩ => ((reads_of_mem_dec hi).iff hj).1.mpr h⟩
  total S _ hW := by
    have hc : Clean (Fin S.card) := realize_wfSentence.mp hW
    simp [dec, hc]

theorem promise_faithful : encoding.Faithful Promise (wellFormed ⊓ promise) := by
  intro i
  change Promise i ↔ wellFormed (Elt i) ∧ ∃ j, Reads (Elt i) j ∧ Promise j
  exact ⟨fun h => ⟨wellFormed_elt i, i, reads_elt, h⟩,
    fun ⟨_, _, hj, h⟩ => ((reads_elt.iff hj).2).mpr h⟩

theorem promise_sound : ∀ (S : FinPresentation L) (i : Instance), i ∈ decoding.dec S →
    (Promise i ↔ promise (Fin S.card)) := fun _ i hi =>
  ⟨fun h => ⟨i, reads_of_mem_dec hi, h⟩,
    fun ⟨_, hj, h⟩ => ((reads_of_mem_dec hi).iff hj).2.mpr h⟩

end Main

end Spec

open DescriptiveComplexity

/-- Proposition 5.7 (second sentence) of ten Cate, Kolaitis, Lutz, *Query Repairs*:
testing `edit-dist(q₁, q₂) ≤ n` is NP-complete under the promise that both input
queries are cores. Some problem agreeing with `Spec.problem` on the well-formed
structures satisfying the promise is in NP, and every such problem is NP-hard. -/
def MainStatement : Prop :=
  (∃ P : DecisionProblem Spec.L, P ∈ DescriptiveComplexity.NP ∧
      Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem) ∧
  (∀ P : DecisionProblem Spec.L,
      Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem →
      DescriptiveComplexity.NP.Hard P)

/-! ### Tests of the encoder and the decoder -/

namespace Spec.Tests

open Problem Spec FirstOrder Language

/-- `q₁(x₀) :- R₅(x₀, x₁)`, `q₂(x₂) :- R₅(x₂, x₂), R₆(x₂)`, `n = 7`. -/
def ex : Instance :=
  ⟨⟨[0], [⟨5, [0, 1]⟩]⟩, ⟨[2], [⟨5, [2, 2]⟩, ⟨6, [2]⟩]⟩, 7⟩

set_option linter.hashCommand false

#guard size ex = 28
#guard encRel ex cqpArg ![.atom1 ⟨0, by decide⟩, .pos ⟨1, by decide⟩, .var ⟨1, by decide⟩]
#guard !encRel ex cqpArg ![.atom1 ⟨0, by decide⟩, .pos ⟨0, by decide⟩, .var ⟨1, by decide⟩]
#guard encRel ex cqpHead2 ![.pos ⟨0, by decide⟩, .var ⟨2, by decide⟩]
#guard encRel ex cqpRelOf ![.atom2 ⟨1, by decide⟩, .rel ⟨6, by decide⟩]
-- the bound `7` is capped at the number of body atoms, `3`
#guard encRel ex cqpBound ![.pos ⟨2, by decide⟩]
#guard !encRel ex cqpBound ![.pos ⟨3, by decide⟩]

/-- A presented structure: elements `0 < 1` are positions, `2`, `3` variables, `4` a
relation symbol, `5` an atom of `q₁` with arguments `(3, 2)`, `6` an atom of `q₂` with
argument `(2)`; the answer variables are `3` for `q₁` and `2` for `q₂`; `bound = {0, 1}`. -/
def pres : DescriptiveComplexity.FinPresentation L where
  card := 7
  relBool := fun {n} R =>
    match n, R with
    | _, .isVar => fun x => x 0 == 2 || x 0 == 3
    | _, .isRel => fun x => x 0 == 4
    | _, .isPos => fun x => x 0 == 0 || x 0 == 1
    | _, .lt => fun x => x 0 == 0 && x 1 == 1
    | _, .inQ1 => fun x => x 0 == 5
    | _, .inQ2 => fun x => x 0 == 6
    | _, .relOf => fun x => (x 0 == 5 || x 0 == 6) && x 1 == 4
    | _, .arg => fun x => (x 0 == 5 && x 1 == 0 && x 2 == 3) ||
        (x 0 == 5 && x 1 == 1 && x 2 == 2) || (x 0 == 6 && x 1 == 0 && x 2 == 2)
    | _, .head1 => fun x => x 0 == 0 && x 1 == 3
    | _, .head2 => fun x => x 0 == 0 && x 1 == 2
    | _, .bound => fun x => x 0 == 0 || x 0 == 1

#guard dec pres = some ⟨⟨[3], [⟨4, [3, 2]⟩]⟩, ⟨[2], [⟨4, [2]⟩]⟩, 2⟩

/-- The same structure without the order on positions: not well formed. -/
def presNoOrder : DescriptiveComplexity.FinPresentation L where
  card := 7
  relBool := fun {n} R x =>
    match n, R with
    | _, .lt => false
    | _, R => pres.relBool R x

#guard dec presNoOrder = none

end Spec.Tests
