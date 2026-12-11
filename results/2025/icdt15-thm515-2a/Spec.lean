import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Exponential.Classes

/-!
# `⪯^edit-dist`-repair-existence on finite structures

The statement of Theorem 5.15(2), first sentence, of ten Cate, Kolaitis, Lutz, *Query
Repairs* (ICDT 2025): `⪯^edit-dist`-repair-existence is coNExpTime-complete.

* `Spec.L`: the vocabulary. An annotated CQ is a structure whose elements are its numbers
  (relation symbols, variables, values: only their identity matters), its atoms, its
  examples, a head element, and positions ordered by `lt`; lists of numbers (arguments,
  tuples, answer variables) are read through the ternary `entry` relation.
* `Spec.Represents A i`: the structure `A` describes the instance `i` up to a renaming of
  its numbers and up to the order and multiplicity of its atoms and examples.
* `Spec.problem`: `A` describes some yes-instance. Any two instances a structure describes
  have the same answer (`Spec.isYes_of_represents`, through the invariance of
  `Problem.IsYes` under renamings, `Spec.isYes_ren_iff`, and under reorderings,
  `Spec.isYes_of_setEq`).
* `Spec.wfSentence`, `Spec.wellFormed`: the first-order well-formedness condition.
* `Spec.encoding`, `Spec.encoding_size`, `Spec.faithful`: the encoding, with the size of
  `Problem.size`.
* `Spec.decoding`: the computable decoding of well-formed structures.
* `MainStatement`: the result.
-/

namespace Spec
open Problem Equiv

/-! ### Renaming every number of an instance by a permutation -/

/-- Rename the relation symbol and the arguments of an atom. -/
def renAtom (π : Perm ℕ) (α : Atom) : Atom := ⟨π α.rel, α.args.map π⟩

/-- Rename every number of a CQ. -/
def renCQ (π : Perm ℕ) (q : CQ) : CQ := ⟨q.head.map π, q.body.map (renAtom π)⟩

/-- Rename every number of a data example. -/
def renEx (π : Perm ℕ) (e : DataExample) : DataExample :=
  ⟨e.facts.map (renAtom π), e.tuple.map π⟩

/-- Rename every number (relation symbol, variable, value) of an instance. -/
def renInst (π : Perm ℕ) (i : Instance) : Instance :=
  ⟨renCQ π i.query, i.pos.map (renEx π), i.neg.map (renEx π)⟩

section Ren

variable (π : Perm ℕ)

theorem renAtom_symm (α : Atom) : renAtom π.symm (renAtom π α) = α := by
  rcases α with ⟨r, as⟩
  simp [renAtom, List.map_map, Function.comp_def]

theorem renAtom_injective : Function.Injective (renAtom π) := fun a b h => by
  rw [← renAtom_symm π a, h, renAtom_symm]

theorem renAtom_map (h : ℕ → ℕ) (α : Atom) :
    renAtom π (α.map h) = (renAtom π α).map (fun x => π (h (π.symm x))) := by
  simp [Atom.map, renAtom, List.map_map, Function.comp_def]

theorem renCQ_symm (q : CQ) : renCQ π.symm (renCQ π q) = q := by
  rcases q with ⟨h, b⟩
  simp [renCQ, List.map_map, Function.comp_def, renAtom_symm]

theorem renEx_symm (e : DataExample) : renEx π.symm (renEx π e) = e := by
  rcases e with ⟨f, t⟩
  simp [renEx, List.map_map, Function.comp_def, renAtom_symm]

theorem renInst_symm (i : Instance) : renInst π.symm (renInst π i) = i := by
  rcases i with ⟨q, p, n⟩
  simp [renInst, renCQ_symm, List.map_map, Function.comp_def, renEx_symm]

theorem perm_symm_symm : π.symm.symm = π := rfl

/-! Homomorphisms and cores -/

theorem isHom_ren {h : ℕ → ℕ} {I : Finset Atom} {a : List ℕ} {J : Finset Atom} {b : List ℕ}
    (hh : IsHom h I a J b) :
    IsHom (fun x => π (h (π.symm x))) (I.image (renAtom π)) (a.map π)
      (J.image (renAtom π)) (b.map π) := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    rw [← renAtom_map]
    exact Finset.mem_image_of_mem _ (h1 g hg)
  · rw [← h2]; simp [List.map_map, Function.comp_def]

theorem image_ren_symm (I : Finset Atom) :
    (I.image (renAtom π)).image (renAtom π.symm) = I := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := I)]
  exact Finset.image_congr (fun x _ => renAtom_symm π x)

theorem map_symm (a : List ℕ) : (a.map π).map π.symm = a := by
  simp [List.map_map, Function.comp_def]

theorem homTo_ren {I : Finset Atom} {a : List ℕ} {J : Finset Atom} {b : List ℕ}
    (hh : HomTo I a J b) :
    HomTo (I.image (renAtom π)) (a.map π) (J.image (renAtom π)) (b.map π) := by
  obtain ⟨h, hh⟩ := hh
  exact ⟨_, isHom_ren π hh⟩

theorem adom_image (I : Finset Atom) :
    adom (I.image (renAtom π)) = π '' adom I := by
  ext v
  simp only [adom, Finset.mem_image, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨f, ⟨g, hg, rfl⟩, hv⟩
    simp only [renAtom, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, ⟨g, hg, hw⟩, rfl⟩
  · rintro ⟨w, ⟨g, hg, hw⟩, rfl⟩
    exact ⟨renAtom π g, ⟨g, hg, rfl⟩, by simp only [renAtom, List.mem_map]; exact ⟨w, hw, rfl⟩⟩

theorem isCore_ren {C : Finset Atom} {a : List ℕ} (hc : IsCore C a) :
    IsCore (C.image (renAtom π)) (a.map π) := by
  intro h' hh' v hv
  have hh := isHom_ren π.symm hh'
  rw [image_ren_symm, map_symm] at hh
  rw [adom_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨u, hu, hu'⟩ := hc _ hh w hw
  refine ⟨π u, by rw [adom_image]; exact ⟨u, hu, rfl⟩, ?_⟩
  simp only [perm_symm_symm] at hu'
  rw [← hu']; simp

theorem isCoreOf_ren {C I : Finset Atom} {a : List ℕ} (hc : IsCoreOf C I a) :
    IsCoreOf (C.image (renAtom π)) (I.image (renAtom π)) (a.map π) :=
  ⟨Finset.image_subset_image hc.1, isCore_ren π hc.2.1, homTo_ren π hc.2.2.1,
    homTo_ren π hc.2.2.2⟩

theorem canon_ren (q : CQ) : (renCQ π q).canon = q.canon.image (renAtom π) := by
  ext x; simp [CQ.canon, renCQ]

theorem editDistLE_ren {q₁ q₂ : CQ} {n : ℕ} (h : EditDistLE q₁ q₂ n) :
    EditDistLE (renCQ π q₁) (renCQ π q₂) n := by
  obtain ⟨C₁, C₂, ρ, h1, h2, h3, h4⟩ := h
  refine ⟨C₁.image (renAtom π), C₂.image (renAtom π), (π.symm.trans ρ).trans π,
    ?_, ?_, ?_, ?_⟩
  · rw [canon_ren]; exact isCoreOf_ren π h1
  · rw [canon_ren]; exact isCoreOf_ren π h2
  · simp only [renCQ, List.map_map]
    rw [← h3]
    simp [Function.comp_def]
  · have himg : (C₂.image (renAtom π)).image (Atom.map ((π.symm.trans ρ).trans π)) =
        (C₂.image (Atom.map ρ)).image (renAtom π) := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr (fun x _ => ?_)
      rcases x with ⟨r, as⟩
      simp [Atom.map, renAtom, List.map_map, Function.comp_def]
    rw [himg, ← Finset.image_sdiff _ _ (renAtom_injective π),
      ← Finset.image_sdiff _ _ (renAtom_injective π), ← Finset.image_union,
      Finset.card_image_of_injective _ (renAtom_injective π)]
    exact h4

theorem editDistLE_ren_iff {q₁ q₂ : CQ} {n : ℕ} :
    EditDistLE (renCQ π q₁) (renCQ π q₂) n ↔ EditDistLE q₁ q₂ n := by
  refine ⟨fun h => ?_, editDistLE_ren π⟩
  have := editDistLE_ren π.symm h
  rwa [renCQ_symm, renCQ_symm] at this

theorem proxLE_ren_iff {q q₁ q₂ : CQ} :
    ProxLE (renCQ π q) (renCQ π q₁) (renCQ π q₂) ↔ ProxLE q q₁ q₂ := by
  simp only [ProxLE, editDistLE_ren_iff]

theorem strictlyCloser_ren_iff {q q₁ q₂ : CQ} :
    StrictlyCloser (renCQ π q) (renCQ π q₁) (renCQ π q₂) ↔ StrictlyCloser q q₁ q₂ := by
  simp only [StrictlyCloser, proxLE_ren_iff]

end Ren
section Ren2

variable (π : Perm ℕ)

theorem answers_ren {q : CQ} {I : List Atom} {a : List ℕ} (h : q.Answers I a) :
    (renCQ π q).Answers (I.map (renAtom π)) (a.map π) := by
  obtain ⟨h, h1, h2⟩ := h
  refine ⟨fun x => π (h (π.symm x)), ?_, ?_⟩
  · intro α hα
    simp only [renCQ, List.mem_map] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    rw [← renAtom_map]
    exact List.mem_map_of_mem (h1 β hβ)
  · simp only [renCQ, List.map_map]; rw [← h2]; simp [Function.comp_def]

theorem map_map_symm (I : List Atom) : (I.map (renAtom π)).map (renAtom π.symm) = I := by
  simp [List.map_map, Function.comp_def, renAtom_symm]

theorem answers_ren_iff {q : CQ} {I : List Atom} {a : List ℕ} :
    (renCQ π q).Answers (I.map (renAtom π)) (a.map π) ↔ q.Answers I a := by
  refine ⟨fun h => ?_, answers_ren π⟩
  have := answers_ren π.symm h
  rwa [renCQ_symm, map_map_symm, map_symm] at this

theorem fits_ren_iff {q : CQ} {i : Instance} :
    (renCQ π q).Fits (renInst π i) ↔ q.Fits i := by
  simp only [CQ.Fits, renInst, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, renEx, answers_ren_iff]

theorem atoms_ren (i : Instance) : (renInst π i).atoms = i.atoms.map (renAtom π) := by
  simp [Instance.atoms, renInst, renCQ, renEx, List.map_flatMap, List.flatMap_map]

theorem hasSymbol_ren_iff {i : Instance} {R n : ℕ} :
    (renInst π i).HasSymbol (π R) n ↔ i.HasSymbol R n := by
  simp only [Instance.HasSymbol, atoms_ren, List.mem_map]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, h1, h2⟩
    exact ⟨α, hα, π.injective h1, by simpa [renAtom] using h2⟩
  · rintro ⟨α, hα, h1, h2⟩
    exact ⟨renAtom π α, ⟨α, hα, rfl⟩, by simp [renAtom, h1], by simpa [renAtom] using h2⟩

theorem isCandidate_ren_iff {i : Instance} {q : CQ} :
    (renInst π i).IsCandidate (renCQ π q) ↔ i.IsCandidate q := by
  have hs : ∀ α : Atom, (renInst π i).HasSymbol (π α.rel) α.args.length ↔
      i.HasSymbol α.rel α.args.length := fun α => hasSymbol_ren_iff π
  simp only [Instance.IsCandidate, renCQ, List.length_map,
    List.nodup_map_iff π.injective, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, renAtom, π.injective.eq_iff,
    exists_eq_right, hs]
  simp [renInst, renCQ]

theorem wellFormed_ren_iff {i : Instance} : (renInst π i).WellFormed ↔ i.WellFormed := by
  unfold Instance.WellFormed
  rw [show (renInst π i).query = renCQ π i.query from rfl, isCandidate_ren_iff, atoms_ren]
  apply and_congr ?_ (and_congr Iff.rfl ?_)
  · simp [List.mem_map, renAtom, π.injective.eq_iff]
  · simp [renInst, renEx, renCQ, or_imp, forall_and]

end Ren2
section Ren3

variable (π : Perm ℕ)

theorem renCQ_symm' (q : CQ) : renCQ π (renCQ π.symm q) = q := by
  simpa using renCQ_symm π.symm q

theorem isRepair_ren_iff {i : Instance} {q : CQ} :
    (renInst π i).IsRepair (renCQ π q) ↔ i.IsRepair q := by
  unfold Instance.IsRepair
  rw [isCandidate_ren_iff, fits_ren_iff]
  have hq : (renInst π i).query = renCQ π i.query := rfl
  refine and_congr Iff.rfl (and_congr Iff.rfl (not_congr ?_))
  constructor
  · rintro ⟨q'', h1, h2, h3⟩
    rw [← renCQ_symm' π q''] at h1 h2 h3
    rw [isCandidate_ren_iff] at h1
    rw [fits_ren_iff] at h2
    rw [hq, strictlyCloser_ren_iff] at h3
    exact ⟨_, h1, h2, h3⟩
  · rintro ⟨q'', h1, h2, h3⟩
    exact ⟨renCQ π q'', (isCandidate_ren_iff π).mpr h1, (fits_ren_iff π).mpr h2,
      by rw [hq, strictlyCloser_ren_iff]; exact h3⟩

theorem isYes_ren_iff {i : Instance} : IsYes (renInst π i) ↔ IsYes i := by
  unfold IsYes
  rw [wellFormed_ren_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    rw [← renCQ_symm' π q, isRepair_ren_iff] at hq
    exact ⟨_, hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨renCQ π q, (isRepair_ren_iff π).mpr hq⟩

end Ren3

/-! ### Instances with the same sets of atoms and examples -/

/-- Two data examples with the same tuple and the same set of facts. -/
def ExEq (e e' : DataExample) : Prop := e.tuple = e'.tuple ∧ ∀ α, α ∈ e.facts ↔ α ∈ e'.facts

/-- Two lists of data examples with the same examples, up to `ExEq`. -/
def ExListEq (l l' : List DataExample) : Prop :=
  (∀ e ∈ l, ∃ e' ∈ l', ExEq e e') ∧ (∀ e' ∈ l', ∃ e ∈ l, ExEq e e')

/-- Two instances that differ only in the order and multiplicity of the atoms of the query,
of the facts of the examples, and of the examples. -/
def SetEq (i j : Instance) : Prop :=
  i.query.head = j.query.head ∧ (∀ α, α ∈ i.query.body ↔ α ∈ j.query.body) ∧
    ExListEq i.pos j.pos ∧ ExListEq i.neg j.neg

theorem ExListEq.symm {l l' : List DataExample} (h : ExListEq l l') : ExListEq l' l :=
  ⟨fun e he => by
      obtain ⟨e', h1, h2, h3⟩ := h.2 e he
      exact ⟨e', h1, h2.symm, fun α => (h3 α).symm⟩,
    fun e he => by
      obtain ⟨e', h1, h2, h3⟩ := h.1 e he
      exact ⟨e', h1, h2.symm, fun α => (h3 α).symm⟩⟩

theorem SetEq.symm {i j : Instance} (h : SetEq i j) : SetEq j i :=
  ⟨h.1.symm, fun α => (h.2.1 α).symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem answers_congr {q : CQ} {I J : List Atom} (a : List ℕ) (h : ∀ α, α ∈ I ↔ α ∈ J) :
    q.Answers I a ↔ q.Answers J a := by
  simp only [CQ.Answers, h]

theorem fits_of_setEq {i j : Instance} (h : SetEq i j) {q : CQ} (hf : q.Fits i) : q.Fits j := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨e', h1, h2, h3⟩ := h.2.2.1.2 e he
    have := hf.1 e' h1
    rwa [answers_congr _ h3, h2] at this
  · obtain ⟨e', h1, h2, h3⟩ := h.2.2.2.2 e he
    have := hf.2 e' h1
    rwa [answers_congr _ h3, h2] at this

theorem mem_atoms_of_setEq {i j : Instance} (h : SetEq i j) {α : Atom} (hα : α ∈ i.atoms) :
    α ∈ j.atoms := by
  simp only [Instance.atoms, List.mem_append, List.mem_flatMap] at hα ⊢
  rcases hα with hα | ⟨e, he | he, hα⟩
  · exact Or.inl ((h.2.1 α).mp hα)
  · obtain ⟨e', h1, -, h3⟩ := h.2.2.1.1 e he
    exact Or.inr ⟨e', Or.inl h1, (h3 α).mp hα⟩
  · obtain ⟨e', h1, -, h3⟩ := h.2.2.2.1 e he
    exact Or.inr ⟨e', Or.inr h1, (h3 α).mp hα⟩

theorem isCandidate_of_setEq {i j : Instance} (h : SetEq i j) {q : CQ}
    (hc : i.IsCandidate q) : j.IsCandidate q := by
  refine ⟨h.1 ▸ hc.1, hc.2.1, hc.2.2.1, fun α hα => ?_⟩
  obtain ⟨β, hβ, h1, h2⟩ := hc.2.2.2 α hα
  exact ⟨β, mem_atoms_of_setEq h hβ, h1, h2⟩

theorem canon_of_setEq {i j : Instance} (h : SetEq i j) : i.query.canon = j.query.canon := by
  ext α; simp [CQ.canon, h.2.1 α]

theorem editDistLE_of_setEq {i j : Instance} (h : SetEq i j) (q : CQ) (n : ℕ) :
    EditDistLE i.query q n ↔ EditDistLE j.query q n := by
  simp only [EditDistLE, canon_of_setEq h, h.1]

theorem strictlyCloser_of_setEq {i j : Instance} (h : SetEq i j) (q₁ q₂ : CQ) :
    StrictlyCloser i.query q₁ q₂ ↔ StrictlyCloser j.query q₁ q₂ := by
  simp only [StrictlyCloser, ProxLE, editDistLE_of_setEq h]

theorem isYes_of_setEq {i j : Instance} (h : SetEq i j) (hy : IsYes i) : IsYes j := by
  obtain ⟨⟨w1, w2, w3⟩, q, r1, r2, r3⟩ := hy
  refine ⟨⟨fun α hα β hβ => w1 α (mem_atoms_of_setEq h.symm hα) β
      (mem_atoms_of_setEq h.symm hβ), ?_, ?_⟩, q, isCandidate_of_setEq h r1,
      fits_of_setEq h r2, ?_⟩
  · refine ⟨rfl, h.1 ▸ w2.2.1, fun x hx => ?_, fun α hα => ?_⟩
    · obtain ⟨β, hβ, hx⟩ := w2.2.2.1 x (h.1 ▸ hx)
      exact ⟨β, (h.2.1 β).mp hβ, hx⟩
    · obtain ⟨β, hβ, h1, h2⟩ := w2.2.2.2 α ((h.2.1 α).mpr hα)
      exact ⟨β, mem_atoms_of_setEq h hβ, h1, h2⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e', h1, h2, -⟩ := h.2.2.1.2 e he
      rw [← h2, ← h.1]; exact w3 e' (List.mem_append_left _ h1)
    · obtain ⟨e', h1, h2, -⟩ := h.2.2.2.2 e he
      rw [← h2, ← h.1]; exact w3 e' (List.mem_append_right _ h1)
  · rintro ⟨q'', c1, c2, c3⟩
    exact r3 ⟨q'', isCandidate_of_setEq h.symm c1, fits_of_setEq h.symm c2,
      (strictlyCloser_of_setEq h _ _).mpr c3⟩

/-! ### Instances related by a correspondence of their numbers -/

/-- All numbers of an atom. -/
def atomNames (α : Atom) : List ℕ := α.rel :: α.args

/-- All numbers of a data example. -/
def exNames (e : DataExample) : List ℕ := e.tuple ++ e.facts.flatMap atomNames

/-- All numbers (relation symbols, variables, values) occurring in an instance. -/
def names (i : Instance) : List ℕ :=
  i.query.head ++ i.query.body.flatMap atomNames ++ (i.pos ++ i.neg).flatMap exNames

/-- Two lists related elementwise in both directions. -/
def ListRel {X Y : Type} (S : X → Y → Prop) (l : List X) (l' : List Y) : Prop :=
  (∀ x ∈ l, ∃ y ∈ l', S x y) ∧ (∀ y ∈ l', ∃ x ∈ l, S x y)

/-- Two atoms whose numbers are related by `R`, position by position. -/
def AtomRel (R : ℕ → ℕ → Prop) (α β : Atom) : Prop :=
  R α.rel β.rel ∧ List.Forall₂ R α.args β.args

/-- Two data examples whose tuples are related by `R` and whose facts are related by
`AtomRel R`. -/
def ExRel (R : ℕ → ℕ → Prop) (e e' : DataExample) : Prop :=
  List.Forall₂ R e.tuple e'.tuple ∧ ListRel (AtomRel R) e.facts e'.facts

/-- Two instances related by `R`. -/
def Corr (R : ℕ → ℕ → Prop) (i j : Instance) : Prop :=
  List.Forall₂ R i.query.head j.query.head ∧ ListRel (AtomRel R) i.query.body j.query.body ∧
    ListRel (ExRel R) i.pos j.pos ∧ ListRel (ExRel R) i.neg j.neg

theorem forall₂_exists {R : ℕ → ℕ → Prop} {xs ys : List ℕ} (h : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, h⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem atomRel_exists {R : ℕ → ℕ → Prop} {α β : Atom} (h : AtomRel R α β) :
    ∀ x ∈ atomNames α, ∃ y ∈ atomNames β, R x y := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨_, List.mem_cons_self, h.1⟩
  · obtain ⟨y, hy, h⟩ := forall₂_exists h.2 x hx
    exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem exRel_exists {R : ℕ → ℕ → Prop} {e e' : DataExample} (h : ExRel R e e') :
    ∀ x ∈ exNames e, ∃ y ∈ exNames e', R x y := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, h⟩ := forall₂_exists h.1 x hx
    exact ⟨y, List.mem_append_left _ hy, h⟩
  · obtain ⟨α, hα, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨β, hβ, hr⟩ := h.2.1 α hα
    obtain ⟨y, hy, h⟩ := atomRel_exists hr x hx
    exact ⟨y, List.mem_append_right _ (List.mem_flatMap.mpr ⟨β, hβ, hy⟩), h⟩

theorem corr_exists {R : ℕ → ℕ → Prop} {i j : Instance} (h : Corr R i j) :
    ∀ x ∈ names i, ∃ y ∈ names j, R x y := by
  intro x hx
  simp only [names, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (hx | ⟨α, hα, hx⟩) | ⟨e, he | he, hx⟩
  · obtain ⟨y, hy, h⟩ := forall₂_exists h.1 x hx
    exact ⟨y, by simp only [names, List.mem_append]; exact Or.inl (Or.inl hy), h⟩
  · obtain ⟨β, hβ, hr⟩ := h.2.1.1 α hα
    obtain ⟨y, hy, h⟩ := atomRel_exists hr x hx
    exact ⟨y, by simp only [names, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨β, hβ, hy⟩), h⟩
  · obtain ⟨e', he', hr⟩ := h.2.2.1.1 e he
    obtain ⟨y, hy, h⟩ := exRel_exists hr x hx
    exact ⟨y, by simp only [names, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨e', Or.inl he', hy⟩,
      h⟩
  · obtain ⟨e', he', hr⟩ := h.2.2.2.1 e he
    obtain ⟨y, hy, h⟩ := exRel_exists hr x hx
    exact ⟨y, by simp only [names, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨e', Or.inr he', hy⟩,
      h⟩

/-- A function injective on a finite set of numbers agrees there with a permutation. -/
theorem exists_perm_extend (f : ℕ → ℕ) :
    ∀ s : Finset ℕ, Set.InjOn f s → ∃ π : Perm ℕ, ∀ n ∈ s, π n = f n := by
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨1, by simp⟩
  | insert a s has ih =>
    intro hinj
    obtain ⟨π, hπ⟩ := ih (hinj.mono (by simp))
    refine ⟨π.trans (Equiv.swap (π a) (f a)), fun n hn => ?_⟩
    rcases Finset.mem_insert.mp hn with rfl | hn
    · simp
    · have hne : n ≠ a := fun h => has (h ▸ hn)
      rw [Equiv.trans_apply, hπ n hn, Equiv.swap_apply_of_ne_of_ne]
      · rw [← hπ n hn]; exact π.injective.ne hne
      · exact fun h => hne (hinj (by simp [hn]) (by simp) h)

section CorrPerm

variable {R : ℕ → ℕ → Prop} {i j : Instance} {π : Perm ℕ}
  (hπ : ∀ n ∈ names i, ∀ m ∈ names j, R n m → π n = m)

include hπ

theorem forall₂_eq_map {xs ys : List ℕ} (h : List.Forall₂ R xs ys)
    (hx : ∀ x ∈ xs, x ∈ names i) (hy : ∀ y ∈ ys, y ∈ names j) : ys = xs.map π := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨(hπ _ (hx _ List.mem_cons_self) _ (hy _ List.mem_cons_self) hr).symm,
      ih (fun x h => hx x (List.mem_cons_of_mem _ h)) (fun x h => hy x (List.mem_cons_of_mem _ h))⟩

theorem atomRel_eq {α β : Atom} (h : AtomRel R α β)
    (hx : ∀ x ∈ atomNames α, x ∈ names i) (hy : ∀ y ∈ atomNames β, y ∈ names j) :
    β = renAtom π α := by
  rcases α with ⟨r, as⟩
  rcases β with ⟨r', as'⟩
  simp only [renAtom, Atom.mk.injEq]
  exact ⟨(hπ _ (hx _ List.mem_cons_self) _ (hy _ List.mem_cons_self) h.1).symm,
    forall₂_eq_map hπ h.2 (fun x h => hx x (List.mem_cons_of_mem _ h))
      (fun x h => hy x (List.mem_cons_of_mem _ h))⟩

theorem listRel_atom {l l' : List Atom} (h : ListRel (AtomRel R) l l')
    (hx : ∀ α ∈ l, ∀ x ∈ atomNames α, x ∈ names i)
    (hy : ∀ β ∈ l', ∀ y ∈ atomNames β, y ∈ names j) :
    ∀ α, α ∈ l.map (renAtom π) ↔ α ∈ l' := by
  intro α
  constructor
  · intro hα
    obtain ⟨α, hα', rfl⟩ := List.mem_map.mp hα
    obtain ⟨β, hβ, hr⟩ := h.1 α hα'
    rw [← atomRel_eq hπ hr (hx α hα') (hy β hβ)]; exact hβ
  · intro hβ
    obtain ⟨α', hα', hr⟩ := h.2 α hβ
    rw [atomRel_eq hπ hr (hx α' hα') (hy α hβ)]
    exact List.mem_map_of_mem hα'

theorem listRel_ex {l l' : List DataExample} (h : ListRel (ExRel R) l l')
    (hx : ∀ e ∈ l, ∀ x ∈ exNames e, x ∈ names i)
    (hy : ∀ e ∈ l', ∀ y ∈ exNames e, y ∈ names j) :
    ExListEq (l.map (renEx π)) l' := by
  have key : ∀ e ∈ l, ∀ e' ∈ l', ExRel R e e' → ExEq (renEx π e) e' := by
    intro e he e' he' hr
    refine ⟨(forall₂_eq_map hπ hr.1 (fun x h => hx e he x (List.mem_append_left _ h))
      (fun x h => hy e' he' x (List.mem_append_left _ h))).symm, ?_⟩
    exact listRel_atom hπ hr.2
      (fun α hα x h => hx e he x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨α, hα, h⟩)))
      (fun α hα x h => hy e' he' x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨α, hα, h⟩)))
  refine ⟨fun e he => ?_, fun e' he' => ?_⟩
  · obtain ⟨e, he1, rfl⟩ := List.mem_map.mp he
    obtain ⟨e', he', hr⟩ := h.1 e he1
    exact ⟨e', he', key e he1 e' he' hr⟩
  · obtain ⟨e, he, hr⟩ := h.2 e' he'
    exact ⟨renEx π e, List.mem_map_of_mem he, key e he e' he' hr⟩

theorem setEq_of_corr (h : Corr R i j) : SetEq (renInst π i) j := by
  have hb : ∀ (k : Instance), ∀ α ∈ k.query.body, ∀ x ∈ atomNames α, x ∈ names k :=
    fun k α hα x hx => by
      simp only [names, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨α, hα, hx⟩)
  have hp : ∀ (k : Instance), ∀ e ∈ k.pos, ∀ x ∈ exNames e, x ∈ names k :=
    fun k e he x hx => by
      simp only [names, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨e, Or.inl he, hx⟩
  have hn : ∀ (k : Instance), ∀ e ∈ k.neg, ∀ x ∈ exNames e, x ∈ names k :=
    fun k e he x hx => by
      simp only [names, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨e, Or.inr he, hx⟩
  refine ⟨?_, listRel_atom hπ h.2.1 (hb i) (hb j), listRel_ex hπ h.2.2.1 (hp i) (hp j),
    listRel_ex hπ h.2.2.2 (hn i) (hn j)⟩
  refine (forall₂_eq_map hπ h.1 (fun x hx => ?_) (fun x hx => ?_)).symm
  · simp only [names, List.mem_append]; exact Or.inl (Or.inl hx)
  · simp only [names, List.mem_append]; exact Or.inl (Or.inl hx)

end CorrPerm

/-- Two instances related by an injective correspondence of their numbers are
equivalent. -/
theorem isYes_of_corr {X : Type} {ν ν' : ℕ → X} {i j : Instance}
    (hν : Set.InjOn ν {n | n ∈ names i}) (hν' : Set.InjOn ν' {n | n ∈ names j})
    (h : Corr (fun n m => ν n = ν' m) i j) (hy : IsYes i) : IsYes j := by
  classical
  have hex := corr_exists h
  let f : ℕ → ℕ := fun n => if hn : ∃ m ∈ names j, ν n = ν' m then hn.choose else n
  have hf : ∀ n ∈ names i, f n ∈ names j ∧ ν n = ν' (f n) := fun n hn => by
    have he := hex n hn
    simp only [f, he, ↓reduceDIte]
    exact he.choose_spec
  have hinj : Set.InjOn f ((names i).toFinset : Set ℕ) := by
    intro n hn n' hn' hnn
    simp only [Finset.mem_coe, List.mem_toFinset] at hn hn'
    exact hν hn hn' (by rw [(hf n hn).2, (hf n' hn').2, hnn])
  obtain ⟨π, hπ⟩ := exists_perm_extend f _ hinj
  have hπ' : ∀ n ∈ names i, ∀ m ∈ names j, ν n = ν' m → π n = m := by
    intro n hn m hm hnm
    rw [hπ n (List.mem_toFinset.mpr hn)]
    exact hν' (hf n hn).1 hm (by rw [← (hf n hn).2, hnm])
  exact isYes_of_setEq (setEq_of_corr hπ' h) ((isYes_ren_iff π).mpr hy)


end Spec

/-! ## The vocabulary -/

namespace Spec

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Problem

/-- The relational vocabulary of annotated CQs. Lists of numbers are carried by elements
(the query's head element, atoms, examples) through the ternary `entry` relation, whose
middle argument is a position; positions are ordered by `lt`. The numbers themselves are
elements too, with no further structure: only their identity matters. -/
fo_language L with rp where
  /-- `isHead h`: the entries of `h` are the answer variables of the query. -/
  isHead : 1
  /-- `isQAtom a`: `a` is an atom of the body of the query. -/
  isQAtom : 1
  /-- `isPos e`: `e` is a positive example; its entries are its tuple. -/
  isPos : 1
  /-- `isNeg e`: `e` is a negative example; its entries are its tuple. -/
  isNeg : 1
  /-- `isIdx k`: `k` is a position (an index into lists). -/
  isIdx : 1
  /-- `lt k k'`: position `k` comes before position `k'`. -/
  lt : 2
  /-- `fact e a`: the atom `a` is a fact of the example `e`. -/
  fact : 2
  /-- `rel a r`: the relation symbol of the atom `a` is `r`. -/
  rel : 2
  /-- `entry l k x`: the entry at position `k` of the list carried by `l` is `x`
  (the arguments of an atom, the tuple of an example, or the answer variables). -/
  entry : 3

section Preds

variable {A : Type} [Spec.L.Structure A]

/-- `h` is the head element of the query. -/
def IsHead (h : A) : Prop := RelMap rpIsHead ![h]
/-- `a` is an atom of the body of the query. -/
def IsQAtom (a : A) : Prop := RelMap rpIsQAtom ![a]
/-- `e` is a positive example. -/
def IsPos (e : A) : Prop := RelMap rpIsPos ![e]
/-- `e` is a negative example. -/
def IsNeg (e : A) : Prop := RelMap rpIsNeg ![e]
/-- `k` is a position. -/
def IsIdx (k : A) : Prop := RelMap rpIsIdx ![k]
/-- Position `k` comes before position `k'`. -/
def Lt (k k' : A) : Prop := RelMap rpLt ![k, k']
/-- `a` is a fact of the example `e`. -/
def Fact (e a : A) : Prop := RelMap rpFact ![e, a]
/-- `r` is the relation symbol of the atom `a`. -/
def Rel (a r : A) : Prop := RelMap rpRel ![a, r]
/-- The entry of `l` at position `k` is `x`. -/
def Entry (l k x : A) : Prop := RelMap rpEntry ![l, k, x]

/-- The rank of a position: the number of positions before it. -/
noncomputable def rank (k : A) : ℕ := Nat.card {k' : A // IsIdx k' ∧ Lt k' k}

/-- `l` carries the list `xs`, the numbers being named by `ν`: the entries of `l` are
exactly the `ν xs[r]` at a position of rank `r`, and each rank below the length of `xs`
is the rank of some position. -/
def ListAt (ν : ℕ → A) (l : A) (xs : List ℕ) : Prop :=
  (∀ k x, Entry l k x ↔ IsIdx k ∧ ∃ h : rank k < xs.length, x = ν xs[rank k]) ∧
    ∀ r < xs.length, ∃ k : A, IsIdx k ∧ rank k = r

/-- The element `a` is the atom `α`, the numbers being named by `ν`. -/
def AtomAt (ν : ℕ → A) (a : A) (α : Atom) : Prop :=
  (∀ x, Rel a x ↔ x = ν α.rel) ∧ ListAt ν a α.args

/-- The element `e` is the data example `ex`, the numbers being named by `ν`: its entries
are the tuple, and its facts are the atoms of `ex`. -/
def ExAt (ν : ℕ → A) (e : A) (ex : DataExample) : Prop :=
  ListAt ν e ex.tuple ∧ (∀ α ∈ ex.facts, ∃ a, Fact e a ∧ AtomAt ν a α) ∧
    ∀ a, Fact e a → ∃ α ∈ ex.facts, AtomAt ν a α

variable (A) in
/-- The structure `A` describes the instance `i`: some naming `ν` of the numbers of `i`
by elements of `A`, injective on these numbers, makes the head element(s) carry the
answer variables, the query atoms be the atoms of the body, and the positive (negative)
examples be the positive (negative) data examples. Elements in no such role, and the
order and multiplicity of atoms and examples in the lists of `i`, are not seen. -/
def Represents (i : Instance) : Prop :=
  ∃ ν : ℕ → A, Set.InjOn ν {n | n ∈ names i} ∧
    (∃ h : A, IsHead h) ∧ (∀ h : A, IsHead h → ListAt ν h i.query.head) ∧
    (∀ α ∈ i.query.body, ∃ a, IsQAtom a ∧ AtomAt ν a α) ∧
    (∀ a, IsQAtom a → ∃ α ∈ i.query.body, AtomAt ν a α) ∧
    (∀ ex ∈ i.pos, ∃ e, IsPos e ∧ ExAt ν e ex) ∧ (∀ e, IsPos e → ∃ ex ∈ i.pos, ExAt ν e ex) ∧
    (∀ ex ∈ i.neg, ∃ e, IsNeg e ∧ ExAt ν e ex) ∧ (∀ e, IsNeg e → ∃ ex ∈ i.neg, ExAt ν e ex)

end Preds

/-! ### A structure describes its instances up to equivalence -/

section Unique

variable {A : Type} [Spec.L.Structure A]

theorem listAt_length_le {ν ν' : ℕ → A} {l : A} {xs ys : List ℕ} (h : ListAt ν l xs)
    (h' : ListAt ν' l ys) : ys.length ≤ xs.length := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨k, hk, hr⟩ := h'.2 xs.length hlt
  have he : Entry l k (ν' ys[rank k]) := (h'.1 _ _).mpr ⟨hk, by omega, rfl⟩
  obtain ⟨-, hlt', -⟩ := (h.1 _ _).mp he
  omega

theorem listAt_forall₂ {ν ν' : ℕ → A} {l : A} {xs ys : List ℕ} (h : ListAt ν l xs)
    (h' : ListAt ν' l ys) : List.Forall₂ (fun n m => ν n = ν' m) xs ys := by
  have hlen : xs.length = ys.length :=
    le_antisymm (listAt_length_le h' h) (listAt_length_le h h')
  refine List.forall₂_iff_get.mpr ⟨hlen, fun r h1 h2 => ?_⟩
  obtain ⟨k, hk, hr⟩ := h.2 r h1
  subst hr
  have he : Entry l k (ν xs[rank k]) := (h.1 _ _).mpr ⟨hk, h1, rfl⟩
  obtain ⟨-, h3, hx⟩ := (h'.1 _ _).mp he
  simpa using hx

theorem atomAt_rel {ν ν' : ℕ → A} {a : A} {α β : Atom} (h : AtomAt ν a α)
    (h' : AtomAt ν' a β) : AtomRel (fun n m => ν n = ν' m) α β :=
  ⟨(h'.1 _).mp ((h.1 _).mpr rfl), listAt_forall₂ h.2 h'.2⟩

theorem exAt_rel {ν ν' : ℕ → A} {e : A} {ex ex' : DataExample} (h : ExAt ν e ex)
    (h' : ExAt ν' e ex') : ExRel (fun n m => ν n = ν' m) ex ex' := by
  refine ⟨listAt_forall₂ h.1 h'.1, fun α hα => ?_, fun β hβ => ?_⟩
  · obtain ⟨a, ha, hat⟩ := h.2.1 α hα
    obtain ⟨β, hβ, hat'⟩ := h'.2.2 a ha
    exact ⟨β, hβ, atomAt_rel hat hat'⟩
  · obtain ⟨a, ha, hat'⟩ := h'.2.1 β hβ
    obtain ⟨α, hα, hat⟩ := h.2.2 a ha
    exact ⟨α, hα, atomAt_rel hat hat'⟩

/-- Two instances described by the same structure are equivalent. -/
theorem isYes_of_represents {i j : Instance} (hi : Represents A i) (hj : Represents A j)
    (hy : IsYes i) : IsYes j := by
  obtain ⟨ν, hν, ⟨h, hh⟩, hhead, b1, b2, p1, p2, n1, n2⟩ := hi
  obtain ⟨ν', hν', -, hhead', b1', b2', p1', p2', n1', n2'⟩ := hj
  refine isYes_of_corr hν hν' ⟨listAt_forall₂ (hhead h hh) (hhead' h hh), ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩ hy
  · intro α hα
    obtain ⟨a, ha, hat⟩ := b1 α hα
    obtain ⟨β, hβ, hat'⟩ := b2' a ha
    exact ⟨β, hβ, atomAt_rel hat hat'⟩
  · intro β hβ
    obtain ⟨a, ha, hat'⟩ := b1' β hβ
    obtain ⟨α, hα, hat⟩ := b2 a ha
    exact ⟨α, hα, atomAt_rel hat hat'⟩
  · intro ex hex
    obtain ⟨e, he, hat⟩ := p1 ex hex
    obtain ⟨ex', hex', hat'⟩ := p2' e he
    exact ⟨ex', hex', exAt_rel hat hat'⟩
  · intro ex' hex'
    obtain ⟨e, he, hat'⟩ := p1' ex' hex'
    obtain ⟨ex, hex, hat⟩ := p2 e he
    exact ⟨ex, hex, exAt_rel hat hat'⟩
  · intro ex hex
    obtain ⟨e, he, hat⟩ := n1 ex hex
    obtain ⟨ex', hex', hat'⟩ := n2' e he
    exact ⟨ex', hex', exAt_rel hat hat'⟩
  · intro ex' hex'
    obtain ⟨e, he, hat'⟩ := n1' ex' hex'
    obtain ⟨ex, hex, hat⟩ := n2 e he
    exact ⟨ex, hex, exAt_rel hat hat'⟩

end Unique

/-! ### Invariance under isomorphism -/

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B] (g : A ≃[Spec.L] B)

include g

theorem relMap_iso₁ (R : Spec.L.Relations 1) (a : A) : RelMap R ![g a] ↔ RelMap R ![a] := by
  have h := StrongHomClass.map_rel g R ![a]
  have hv : g ∘ ![a] = ![g a] := by funext j; fin_cases j; rfl
  rwa [hv] at h

theorem relMap_iso₂ (R : Spec.L.Relations 2) (a b : A) :
    RelMap R ![g a, g b] ↔ RelMap R ![a, b] := by
  have h := StrongHomClass.map_rel g R ![a, b]
  have hv : g ∘ ![a, b] = ![g a, g b] := by funext j; fin_cases j <;> rfl
  rwa [hv] at h

theorem relMap_iso₃ (R : Spec.L.Relations 3) (a b c : A) :
    RelMap R ![g a, g b, g c] ↔ RelMap R ![a, b, c] := by
  have h := StrongHomClass.map_rel g R ![a, b, c]
  have hv : g ∘ ![a, b, c] = ![g a, g b, g c] := by funext j; fin_cases j <;> rfl
  rwa [hv] at h

theorem rank_iso (k : A) : rank (g k) = rank k := by
  unfold rank
  refine Nat.card_congr (Equiv.subtypeEquiv g.toEquiv.symm fun k' => ?_)
  have : k' = g (g.toEquiv.symm k') := (g.toEquiv.apply_symm_apply k').symm
  conv_lhs => rw [this]
  exact and_congr (relMap_iso₁ g _ _) (relMap_iso₂ g _ _ _)

theorem listAt_iso {ν : ℕ → A} {l : A} {xs : List ℕ} (h : ListAt ν l xs) :
    ListAt (fun n => g (ν n)) (g l) xs := by
  refine ⟨fun k x => ?_, fun r hr => ?_⟩
  · have key : ∀ k x : A, (Entry (g l) (g k) (g x) ↔
        IsIdx (g k) ∧ ∃ h : rank (g k) < xs.length, g x = g (ν xs[rank (g k)])) := by
      intro k x
      simp only [Entry, IsIdx, relMap_iso₃, relMap_iso₁, g.injective.eq_iff, rank_iso]
      exact h.1 k x
    simpa using key (g.symm k) (g.symm x)
  · obtain ⟨k, hk, hr⟩ := h.2 r hr
    exact ⟨g k, (relMap_iso₁ g _ _).mpr hk, by rw [rank_iso]; exact hr⟩

theorem atomAt_iso {ν : ℕ → A} {a : A} {α : Atom} (h : AtomAt ν a α) :
    AtomAt (fun n => g (ν n)) (g a) α := by
  refine ⟨fun x => ?_, listAt_iso g h.2⟩
  obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
  change Rel (g a) (g x) ↔ g x = g _
  simp only [Rel, relMap_iso₂, g.injective.eq_iff]
  exact h.1 x

theorem exAt_iso {ν : ℕ → A} {e : A} {ex : DataExample} (h : ExAt ν e ex) :
    ExAt (fun n => g (ν n)) (g e) ex := by
  refine ⟨listAt_iso g h.1, fun α hα => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha, hat⟩ := h.2.1 α hα
    exact ⟨g a, (relMap_iso₂ g _ _ _).mpr ha, atomAt_iso g hat⟩
  · obtain ⟨a, rfl⟩ := g.toEquiv.surjective a
    obtain ⟨α, hα, hat⟩ := h.2.2 a ((relMap_iso₂ g _ _ _).mp ha)
    exact ⟨α, hα, atomAt_iso g hat⟩

theorem represents_iso {i : Instance} (h : Represents A i) : Represents B i := by
  obtain ⟨ν, hν, ⟨h0, hh0⟩, hhead, b1, b2, p1, p2, n1, n2⟩ := h
  refine ⟨fun n => g (ν n), fun x hx y hy hxy => hν hx hy (g.injective hxy),
    ⟨g h0, (relMap_iso₁ g _ _).mpr hh0⟩, fun h hh => ?_, fun α hα => ?_, fun a ha => ?_,
    fun ex hex => ?_, fun e he => ?_, fun ex hex => ?_, fun e he => ?_⟩
  · obtain ⟨h, rfl⟩ := g.toEquiv.surjective h
    exact listAt_iso g (hhead h ((relMap_iso₁ g _ _).mp hh))
  · obtain ⟨a, ha, hat⟩ := b1 α hα
    exact ⟨g a, (relMap_iso₁ g _ _).mpr ha, atomAt_iso g hat⟩
  · obtain ⟨a, rfl⟩ := g.toEquiv.surjective a
    obtain ⟨α, hα, hat⟩ := b2 a ((relMap_iso₁ g _ _).mp ha)
    exact ⟨α, hα, atomAt_iso g hat⟩
  · obtain ⟨e, he, hat⟩ := p1 ex hex
    exact ⟨g e, (relMap_iso₁ g _ _).mpr he, exAt_iso g hat⟩
  · obtain ⟨e, rfl⟩ := g.toEquiv.surjective e
    obtain ⟨ex, hex, hat⟩ := p2 e ((relMap_iso₁ g _ _).mp he)
    exact ⟨ex, hex, exAt_iso g hat⟩
  · obtain ⟨e, he, hat⟩ := n1 ex hex
    exact ⟨g e, (relMap_iso₁ g _ _).mpr he, exAt_iso g hat⟩
  · obtain ⟨e, rfl⟩ := g.toEquiv.surjective e
    obtain ⟨ex, hex, hat⟩ := n2 e ((relMap_iso₁ g _ _).mp he)
    exact ⟨ex, hex, exAt_iso g hat⟩

end Iso

/-! ### The problem -/

/-- The yes-instances of `⪯^edit-dist`-repair-existence among finite structures: the
structure describes (`Represents`) an instance that is a yes-instance. On a structure
that describes an instance, this is the answer to that instance (any two instances it
describes have the same answer); a structure describing no instance is a no-instance. -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => ∃ i, Represents A i ∧ IsYes i
  iso_invariant := fun g => ⟨fun ⟨i, hr, hy⟩ => ⟨i, represents_iso g hr, hy⟩,
    fun ⟨i, hr, hy⟩ => ⟨i, represents_iso g.symm hr, hy⟩⟩

theorem problem_iff_of_represents {A : Type} [Spec.L.Structure A] {i : Instance}
    (h : Represents A i) : problem A ↔ IsYes i :=
  ⟨fun ⟨_, hj, hy⟩ => isYes_of_represents hj h hy, fun hy => ⟨i, h, hy⟩⟩

/-! ## Well-formedness -/

section WF

variable (A : Type) [Spec.L.Structure A]

/-- The well-formedness condition, as a proposition: exactly one head element; `lt` is
irreflexive and transitive, and total on positions; entries sit at positions, are
functional, and occupy an initial segment of the positions; each atom of the query and
each fact has exactly one relation symbol. -/
def WF : Prop :=
  (∃ h : A, IsHead h ∧ ∀ h' : A, IsHead h' → h' = h) ∧
  (∀ k : A, ¬ Lt k k) ∧
  (∀ k k' k'' : A, Lt k k' ∧ Lt k' k'' → Lt k k'') ∧
  (∀ k k' : A, IsIdx k ∧ IsIdx k' → k = k' ∨ Lt k k' ∨ Lt k' k) ∧
  (∀ l k x : A, Entry l k x → IsIdx k) ∧
  (∀ l k x x' : A, Entry l k x ∧ Entry l k x' → x = x') ∧
  (∀ l k x k' : A, Entry l k x ∧ IsIdx k' ∧ Lt k' k → ∃ x' : A, Entry l k' x') ∧
  (∀ a r r' : A, Rel a r ∧ Rel a r' → r = r') ∧
  (∀ a : A, IsQAtom a → ∃ r : A, Rel a r) ∧
  (∀ e a : A, Fact e a → ∃ r : A, Rel a r)

end WF

/-- The well-formedness condition as a first-order sentence (`WF`, see
`realize_wfSentence`). -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∃ h, rpIsHead(h) ∧ ∀ h', rpIsHead(h') → h' ≐ h) ∧
    (∀ k, ¬ rpLt(k, k)) ∧
    (∀ k k' k'', rpLt(k, k') ∧ rpLt(k', k'') → rpLt(k, k'')) ∧
    (∀ k k', rpIsIdx(k) ∧ rpIsIdx(k') → k ≐ k' ∨ rpLt(k, k') ∨ rpLt(k', k)) ∧
    (∀ l k x, rpEntry(l, k, x) → rpIsIdx(k)) ∧
    (∀ l k x x', rpEntry(l, k, x) ∧ rpEntry(l, k, x') → x ≐ x') ∧
    (∀ l k x k', rpEntry(l, k, x) ∧ rpIsIdx(k') ∧ rpLt(k', k) → ∃ x', rpEntry(l, k', x')) ∧
    (∀ a r r', rpRel(a, r) ∧ rpRel(a, r') → r ≐ r') ∧
    (∀ a, rpIsQAtom(a) → ∃ r, rpRel(a, r)) ∧
    (∀ e a, rpFact(e, a) → ∃ r, rpRel(a, r))

/-- The structures satisfying the well-formedness sentence. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

theorem realize_vec3 {α A : Type} [Spec.L.Structure A] (v : α → A) (a b c : α) :
    (fun j => Term.realize v (![(Term.var a : Spec.L.Term α), Term.var b, Term.var c] j)) =
      ![v a, v b, v c] := by
  funext j; fin_cases j <;> rfl

theorem realize_wfSentence (A : Type) [Spec.L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi]
  exact Iff.rfl

theorem wellFormed_iff (A : Type) [Spec.L.Structure A] : wellFormed A ↔ WF A :=
  realize_wfSentence A

/-! ## The encoding -/

deriving instance DecidableEq for Problem.DataExample

/-- Decidable equality of atoms with their owners. -/
instance instDecEqOwnedAtom : DecidableEq (Option (Bool × DataExample) × Atom) := inferInstance

/-- The examples of an instance, each with its polarity (`true` for positive). -/
def exList (i : Instance) : List (Bool × DataExample) :=
  i.pos.map (fun e => (true, e)) ++ i.neg.map (fun e => (false, e))

/-- The atoms of an instance, each with its owner: `none` for the body of the query,
`some e` for a fact of the example `e`. -/
def atomList (i : Instance) : List (Option (Bool × DataExample) × Atom) :=
  i.query.body.map (fun α => (none, α)) ++ (exList i).flatMap (fun e => e.2.facts.map (fun α => (some e, α)))

/-- The distinct numbers of an instance. -/
def nameSet (i : Instance) : Finset ℕ := (names i).toFinset
/-- The distinct atoms of an instance, with their owners. -/
def atomSet (i : Instance) : Finset (Option (Bool × DataExample) × Atom) := (atomList i).toFinset
/-- The distinct examples of an instance, with their polarities. -/
def exSet (i : Instance) : Finset (Bool × DataExample) := (exList i).toFinset

/-- The universe of the encoding of an instance: its distinct numbers, its distinct atoms
(with their owners), its distinct examples (with their polarities), `size i` positions,
and the head element. -/
abbrev Univ (i : Instance) : Type :=
  nameSet i ⊕ atomSet i ⊕ exSet i ⊕ Fin (Problem.size i) ⊕ Unit

/-- Decidable equality on the universe of an encoding. -/
instance instDecEqUniv (i : Instance) : DecidableEq (Univ i) :=
  letI : DecidableEq (atomSet i) := inferInstance
  letI : DecidableEq (exSet i) := inferInstance
  inferInstanceAs (DecidableEq (nameSet i ⊕ atomSet i ⊕ exSet i ⊕ Fin (Problem.size i) ⊕ Unit))

/-- The list carried by an element of the encoding: the arguments of an atom, the tuple of
an example, the answer variables for the head element. -/
def listOf (i : Instance) : Univ i → Option (List ℕ)
  | .inr (.inl p) => some p.1.2.args
  | .inr (.inr (.inl e)) => some e.1.2.tuple
  | .inr (.inr (.inr (.inr _))) => some i.query.head
  | _ => none

/-- The encoder: the relations of the encoded structure, as computations. -/
def encRelBool (i : Instance) : ∀ {n}, Spec.L.Relations n → (Fin n → Univ i) → Bool
  | _, .isHead, x => match x 0 with
    | .inr (.inr (.inr (.inr _))) => true
    | _ => false
  | _, .isQAtom, x => match x 0 with
    | .inr (.inl p) => p.1.1.isNone
    | _ => false
  | _, .isPos, x => match x 0 with
    | .inr (.inr (.inl e)) => e.1.1
    | _ => false
  | _, .isNeg, x => match x 0 with
    | .inr (.inr (.inl e)) => !e.1.1
    | _ => false
  | _, .isIdx, x => match x 0 with
    | .inr (.inr (.inr (.inl _))) => true
    | _ => false
  | _, .lt, x => match x 0, x 1 with
    | .inr (.inr (.inr (.inl r))), .inr (.inr (.inr (.inl r'))) => decide (r < r')
    | _, _ => false
  | _, .fact, x => match x 0, x 1 with
    | .inr (.inr (.inl e)), .inr (.inl p) => decide (p.1.1 = some e.1)
    | _, _ => false
  | _, .rel, x => match x 0, x 1 with
    | .inr (.inl p), .inl n => decide (n.1 = p.1.2.rel)
    | _, _ => false
  | _, .entry, x => match listOf i (x 0), x 1, x 2 with
    | some xs, .inr (.inr (.inr (.inl r))), .inl n => decide (xs[r.1]? = some n.1)
    | _, _, _ => false

/-! ### Size bounds -/

theorem length_le_sum_bits (xs : List ℕ) : xs.length ≤ (xs.map bits).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.length_cons, List.map_cons, List.sum_cons, bits]; omega

theorem atomNames_length_le (α : Atom) : (atomNames α).length ≤ α.size := by
  have := length_le_sum_bits α.args
  simp only [atomNames, List.length_cons, Atom.size, bits]; omega

theorem sum_le_sum_of_le {X : Type} (l : List X) (f g : X → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

theorem length_flatMap_le {X Y : Type} (l : List X) (f : X → List Y) (g : X → ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ g x) : (l.flatMap f).length ≤ (l.map g).sum := by
  rw [List.length_flatMap]
  exact List.sum_le_sum h

theorem length_le_sum {X : Type} (l : List X) (g : X → ℕ) (h : ∀ x ∈ l, 1 ≤ g x) :
    l.length ≤ (l.map g).sum := by
  have := List.sum_le_sum (l := l) (f := fun _ => 1) (g := g) h
  simpa using this

theorem exNames_length_le (e : DataExample) : (exNames e).length ≤ e.size := by
  have h1 := length_le_sum_bits e.tuple
  have h2 := length_flatMap_le e.facts atomNames Atom.size (fun α _ => atomNames_length_le α)
  simp only [exNames, List.length_append, DataExample.size]; omega

theorem le_sum_of_mem {X : Type} {l : List X} {x : X} (hx : x ∈ l) (g : X → ℕ) :
    g x ≤ (l.map g).sum := List.le_sum_of_mem (List.mem_map_of_mem hx)

theorem atom_size_pos (α : Atom) : 1 ≤ α.size := by
  simp only [Atom.size, bits]; omega

theorem sizes (i : Instance) :
    1 + i.query.head.length + (i.query.body.map Atom.size).sum +
      ((i.pos ++ i.neg).map DataExample.size).sum ≤ Problem.size i := by
  have := length_le_sum_bits i.query.head
  simp only [Problem.size, CQ.size, List.map_append, List.sum_append]; omega

theorem names_length_le (i : Instance) : (names i).length ≤ Problem.size i := by
  have h1 := length_flatMap_le i.query.body atomNames Atom.size
    (fun α _ => atomNames_length_le α)
  have h2 := length_flatMap_le (i.pos ++ i.neg) exNames DataExample.size
    (fun e _ => exNames_length_le e)
  have := sizes i
  simp only [names, List.length_append]; omega

theorem exList_length_le (i : Instance) : (exList i).length ≤ Problem.size i := by
  have h := length_le_sum (i.pos ++ i.neg) DataExample.size
    (fun e _ => by simp only [DataExample.size]; omega)
  have := sizes i
  simp only [exList, List.length_append, List.length_map] at h ⊢; omega

theorem atomList_length_le (i : Instance) : (atomList i).length ≤ Problem.size i := by
  have h1 := length_le_sum i.query.body Atom.size (fun α _ => atom_size_pos α)
  have h2 : ((exList i).flatMap (fun e => e.2.facts.map (fun α => (some e, α)))).length ≤
      ((i.pos ++ i.neg).map DataExample.size).sum := by
    rw [List.length_flatMap]
    simp only [exList, List.map_append, List.map_map, List.sum_append]
    refine Nat.add_le_add (List.sum_le_sum fun e _ => ?_) (List.sum_le_sum fun e _ => ?_) <;>
    · have := length_le_sum e.facts Atom.size (fun α _ => atom_size_pos α)
      simp only [Function.comp_apply, List.length_map, DataExample.size]; omega
  have := sizes i
  simp only [atomList, List.length_append, List.length_map]; omega

theorem head_length_le (i : Instance) : i.query.head.length ≤ Problem.size i := by
  have := sizes i; omega

theorem args_length_le_of_body (i : Instance) {α : Atom} (hα : α ∈ i.query.body) :
    α.args.length ≤ Problem.size i := by
  have h1 := atomNames_length_le α
  have h2 := le_sum_of_mem hα Atom.size
  have := sizes i
  simp only [atomNames, List.length_cons] at h1; omega

theorem ex_size_le (i : Instance) {e : DataExample} (he : e ∈ i.pos ++ i.neg) :
    e.size ≤ Problem.size i := by
  have h2 := le_sum_of_mem he DataExample.size
  have := sizes i; omega

theorem tuple_length_le (i : Instance) {e : DataExample} (he : e ∈ i.pos ++ i.neg) :
    e.tuple.length ≤ Problem.size i := by
  have h1 := exNames_length_le e
  have := ex_size_le i he
  simp only [exNames, List.length_append] at h1; omega

theorem args_length_le_of_fact (i : Instance) {e : DataExample} (he : e ∈ i.pos ++ i.neg)
    {α : Atom} (hα : α ∈ e.facts) : α.args.length ≤ Problem.size i := by
  have h1 := atomNames_length_le α
  have h2 := le_sum_of_mem hα Atom.size
  have := ex_size_le i he
  simp only [atomNames, List.length_cons] at h1
  simp only [DataExample.size] at this; omega

theorem card_univ_le (i : Instance) : Nat.card (Univ i) ≤ 5 * (Problem.size i + 1) := by
  have h1 := (List.toFinset_card_le (names i)).trans (names_length_le i)
  have h2 := (List.toFinset_card_le (atomList i)).trans (atomList_length_le i)
  have h3 := (List.toFinset_card_le (exList i)).trans (exList_length_le i)
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_unit]
  simp only [nameSet, atomSet, exSet]
  omega

theorem size_le_card (i : Instance) : Problem.size i ≤ Nat.card (Univ i) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- The encoding of annotated CQs: universe `Univ i`, relations `encRelBool i`. -/
def encoding : Encoding Spec.L Instance where
  size := Problem.size
  Univ := Spec.Univ
  deceq := fun i => (inferInstance : DecidableEq (Spec.Univ i))
  fintype := fun i => (inferInstance : Fintype (Spec.Univ i))
  relBool := fun i {_} R x => encRelBool i R x
  card_le := Encoding.linear_bound card_univ_le
  le_card := ⟨1, 1, fun i => by have := size_le_card i; simp only [pow_one]; omega⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The encoded structure represents the instance -/

section Enc

variable (i : Instance)

/-- The encoded structure, on `Univ i` (the same as `encoding.str i`). -/
instance univStr : Spec.L.Structure (Univ i) where
  funMap f := isEmptyElim f
  RelMap R x := encRelBool i R x = true

/-- The head element. -/
def hd : Univ i := .inr (.inr (.inr (.inr ())))
/-- The element naming a number of `i` (the head element for other numbers). -/
def nm (n : ℕ) : Univ i := if h : n ∈ nameSet i then .inl ⟨n, h⟩ else hd i
/-- The position `r`. -/
def ix (r : Fin (Problem.size i)) : Univ i := .inr (.inr (.inr (.inl r)))

variable {i}

theorem mem_nameSet_iff {n : ℕ} : n ∈ nameSet i ↔ n ∈ names i := List.mem_toFinset

theorem relMap_enc {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Univ i) :
    RelMap R x ↔ encRelBool i R x = true := Iff.rfl

theorem isIdx_enc (x : Univ i) : IsIdx x ↔ ∃ r, x = ix i r := by
  rcases x with n | p | e | r | u <;>
    simp [IsIdx, relMap_enc, ix, encRelBool]

theorem lt_enc (r r' : Fin (Problem.size i)) : Lt (ix i r) (ix i r') ↔ r < r' := by
  simp [Lt, relMap_enc, ix, encRelBool]

theorem rank_enc (r : Fin (Problem.size i)) : rank (ix i r) = r.val := by
  unfold rank
  have hP : ∀ m : Fin r.val, IsIdx (ix i ⟨m, m.2.trans r.2⟩) ∧
      Lt (ix i ⟨m, m.2.trans r.2⟩) (ix i r) := fun m =>
    ⟨(isIdx_enc _).mpr ⟨_, rfl⟩, (lt_enc _ _).mpr (by simp [Fin.lt_def])⟩
  rw [← Nat.card_eq_of_bijective (fun m : Fin r.val => (⟨ix i ⟨m, m.2.trans r.2⟩, hP m⟩ :
    {k' : Univ i // IsIdx k' ∧ Lt k' (ix i r)})) ⟨?_, ?_⟩,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro m m' h
    simp only [Subtype.mk.injEq, ix, Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h
    exact Fin.ext h
  · rintro ⟨k, hk, hlt⟩
    obtain ⟨r', rfl⟩ := (isIdx_enc k).mp hk
    have := (lt_enc _ _).mp hlt
    exact ⟨⟨r'.val, this⟩, rfl⟩

theorem entry_enc (l k x : Univ i) :
    Entry l k x ↔ ∃ xs r n, listOf i l = some xs ∧ k = ix i r ∧ x = .inl n ∧
      xs[r.val]? = some n.val := by
  simp only [Entry, relMap_enc]
  rcases hl : listOf i l with _ | xs <;> rcases k with n | p | e | r | u <;>
    rcases x with n' | p' | e' | r' | u' <;> simp [ix, encRelBool, hl]

theorem nm_eq {n : ℕ} (hn : n ∈ names i) : nm i n = .inl ⟨n, mem_nameSet_iff.mpr hn⟩ := by
  simp [nm, mem_nameSet_iff.mpr hn]

theorem listAt_enc {l : Univ i} {xs : List ℕ} (hl : listOf i l = some xs)
    (hxs : ∀ n ∈ xs, n ∈ names i) (hlen : xs.length ≤ Problem.size i) :
    ListAt (nm i) l xs := by
  refine ⟨fun k x => ?_, fun r hr => ⟨ix i ⟨r, by omega⟩, (isIdx_enc _).mpr ⟨_, rfl⟩,
    rank_enc _⟩⟩
  rw [entry_enc, isIdx_enc]
  constructor
  · rintro ⟨xs', r, n, hl', rfl, rfl, hget⟩
    rw [hl] at hl'
    cases hl'
    obtain ⟨hr, hget⟩ := List.getElem?_eq_some_iff.mp hget
    refine ⟨⟨r, rfl⟩, ?_⟩
    simp only [rank_enc]
    refine ⟨hr, ?_⟩
    rw [nm_eq (hxs _ (List.getElem_mem hr))]
    simp [hget]
  · rintro ⟨⟨r, rfl⟩, hr, rfl⟩
    simp only [rank_enc] at hr ⊢
    refine ⟨xs, r, ⟨xs[r.val], mem_nameSet_iff.mpr (hxs _ (List.getElem_mem hr))⟩, hl, rfl,
      nm_eq (hxs _ (List.getElem_mem hr)), ?_⟩
    simp [hr]

end Enc

section Enc2

variable {i : Instance}

theorem mem_exList {b : Bool} {ex : DataExample} :
    (b, ex) ∈ exList i ↔ (b = true ∧ ex ∈ i.pos) ∨ (b = false ∧ ex ∈ i.neg) := by
  simp [exList, and_comm, eq_comm]

theorem mem_atomList {o : Option (Bool × DataExample)} {α : Atom} :
    (o, α) ∈ atomList i ↔ (o = none ∧ α ∈ i.query.body) ∨
      ∃ e, o = some e ∧ e ∈ exList i ∧ α ∈ e.2.facts := by
  simp only [atomList, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq]
  constructor
  · rintro (⟨β, hβ, rfl, rfl⟩ | ⟨e, he, β, hβ, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hβ⟩
    · exact Or.inr ⟨e, rfl, he, hβ⟩
  · rintro (⟨rfl, hα⟩ | ⟨e, rfl, he, hα⟩)
    · exact Or.inl ⟨α, hα, rfl, rfl⟩
    · exact Or.inr ⟨e, he, α, hα, rfl, rfl⟩

theorem ex_mem_of_exList {e : Bool × DataExample} (he : e ∈ exList i) : e.2 ∈ i.pos ++ i.neg := by
  rcases e with ⟨b, ex⟩
  rcases mem_exList.mp he with ⟨-, h⟩ | ⟨-, h⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem names_of_head {n : ℕ} (hn : n ∈ i.query.head) : n ∈ names i := by
  simp only [names, List.mem_append]; exact Or.inl (Or.inl hn)

theorem names_of_body {α : Atom} (hα : α ∈ i.query.body) {n : ℕ} (hn : n ∈ atomNames α) :
    n ∈ names i := by
  simp only [names, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨α, hα, hn⟩)

theorem names_of_ex {e : DataExample} (he : e ∈ i.pos ++ i.neg) {n : ℕ} (hn : n ∈ exNames e) :
    n ∈ names i := by
  simp only [names, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨e, List.mem_append.mp he, hn⟩

theorem atomSet_spec {p : Option (Bool × DataExample) × Atom} (hp : p ∈ atomSet i) :
    (∀ n ∈ atomNames p.2, n ∈ names i) ∧ p.2.args.length ≤ Problem.size i := by
  rcases p with ⟨o, α⟩
  rcases mem_atomList.mp (List.mem_toFinset.mp hp) with ⟨-, hα⟩ | ⟨e, -, he, hα⟩
  · exact ⟨fun n hn => names_of_body hα hn, args_length_le_of_body i hα⟩
  · have he' := ex_mem_of_exList he
    exact ⟨fun n hn => names_of_ex he' (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨α, hα, hn⟩)), args_length_le_of_fact i he' hα⟩

theorem exSet_spec {e : Bool × DataExample} (he : e ∈ exSet i) :
    (∀ n ∈ e.2.tuple, n ∈ names i) ∧ e.2.tuple.length ≤ Problem.size i ∧
      e.2 ∈ i.pos ++ i.neg := by
  have he' := ex_mem_of_exList (List.mem_toFinset.mp he)
  exact ⟨fun n hn => names_of_ex he' (List.mem_append_left _ hn), tuple_length_le i he', he'⟩

theorem listOf_spec {l : Univ i} {xs : List ℕ} (hl : listOf i l = some xs) :
    (∀ n ∈ xs, n ∈ names i) ∧ xs.length ≤ Problem.size i := by
  rcases l with n | ⟨p, hp⟩ | ⟨e, he⟩ | r | u <;> simp only [listOf, reduceCtorEq,
    Option.some.injEq] at hl <;> subst hl
  · exact ⟨fun n hn => (atomSet_spec hp).1 n (List.mem_cons_of_mem _ hn), (atomSet_spec hp).2⟩
  · exact ⟨(exSet_spec he).1, (exSet_spec he).2.1⟩
  · exact ⟨fun n hn => names_of_head hn, head_length_le i⟩

/-- An atom element. -/
def atEl (p : Option (Bool × DataExample) × Atom) (hp : p ∈ atomSet i) : Univ i :=
  .inr (.inl ⟨p, hp⟩)

/-- An example element. -/
def exEl (e : Bool × DataExample) (he : e ∈ exSet i) : Univ i := .inr (.inr (.inl ⟨e, he⟩))

theorem isHead_enc (x : Univ i) : IsHead x ↔ x = hd i := by
  rcases x with n | p | e | r | u <;> simp [IsHead, relMap_enc, hd, encRelBool]

theorem isQAtom_enc (x : Univ i) :
    IsQAtom x ↔ ∃ p hp, p.1 = none ∧ x = atEl p hp := by
  rcases x with n | ⟨⟨o, α⟩, hp⟩ | e | r | u <;>
    simp_all [IsQAtom, relMap_enc, atEl, encRelBool, Option.isNone_iff_eq_none]

theorem isPos_enc (x : Univ i) : IsPos x ↔ ∃ e he, e.1 = true ∧ x = exEl e he := by
  rcases x with n | p | ⟨⟨b, ex⟩, he⟩ | r | u <;> simp_all [IsPos, relMap_enc, exEl, encRelBool]

theorem isNeg_enc (x : Univ i) : IsNeg x ↔ ∃ e he, e.1 = false ∧ x = exEl e he := by
  rcases x with n | p | ⟨⟨b, ex⟩, he⟩ | r | u <;> simp_all [IsNeg, relMap_enc, exEl, encRelBool]

theorem fact_enc (x y : Univ i) :
    Fact x y ↔ ∃ e he p hp, x = exEl e he ∧ y = atEl p hp ∧ p.1 = some e := by
  rcases x with n | p | ⟨e, he⟩ | r | u <;> rcases y with n' | ⟨p', hp'⟩ | e' | r' | u' <;>
    simp_all [Fact, relMap_enc, exEl, atEl, encRelBool]

theorem rel_enc (x y : Univ i) :
    Rel x y ↔ ∃ p hp, ∃ n : nameSet i, x = atEl p hp ∧ y = .inl n ∧ n.val = p.2.rel := by
  rcases x with n | ⟨p, hp⟩ | e | r | u <;> rcases y with n' | p' | e' | r' | u' <;>
    simp_all [Rel, relMap_enc, atEl, encRelBool]

theorem lt_enc' (x y : Univ i) : Lt x y ↔ ∃ r r', x = ix i r ∧ y = ix i r' ∧ r < r' := by
  rcases x with n | p | e | r | u <;> rcases y with n' | p' | e' | r' | u' <;>
    simp [Lt, relMap_enc, ix, encRelBool]

theorem atomAt_enc {p : Option (Bool × DataExample) × Atom} (hp : p ∈ atomSet i) :
    AtomAt (nm i) (atEl p hp) p.2 := by
  refine ⟨fun x => ?_, listAt_enc rfl (fun n hn => (atomSet_spec hp).1 n
    (List.mem_cons_of_mem _ hn)) (atomSet_spec hp).2⟩
  rw [rel_enc, nm_eq ((atomSet_spec hp).1 _ List.mem_cons_self)]
  constructor
  · rintro ⟨p', hp', n, h1, rfl, h3⟩
    simp only [atEl, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h1
    subst h1
    congr 1; exact Subtype.ext h3
  · rintro rfl
    exact ⟨p, hp, _, rfl, rfl, rfl⟩

theorem exAt_enc {e : Bool × DataExample} (he : e ∈ exSet i) :
    ExAt (nm i) (exEl e he) e.2 := by
  refine ⟨listAt_enc rfl (exSet_spec he).1 (exSet_spec he).2.1, fun α hα => ?_, fun a ha => ?_⟩
  · have hp : (some e, α) ∈ atomSet i := List.mem_toFinset.mpr
      (mem_atomList.mpr (Or.inr ⟨e, rfl, List.mem_toFinset.mp he, hα⟩))
    exact ⟨atEl _ hp, (fact_enc _ _).mpr ⟨e, he, _, hp, rfl, rfl, rfl⟩, atomAt_enc hp⟩
  · obtain ⟨e', he', ⟨o, α⟩, hp, h1, rfl, h3⟩ := (fact_enc _ _).mp ha
    simp only [exEl, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h1
    subst h1
    simp only at h3
    subst h3
    refine ⟨α, ?_, atomAt_enc hp⟩
    rcases mem_atomList.mp (List.mem_toFinset.mp hp) with ⟨h, -⟩ | ⟨e'', h, -, hα⟩
    · cases h
    · cases h; exact hα

theorem represents_enc (i : Instance) : Represents (Univ i) i := by
  refine ⟨nm i, fun n hn n' hn' h => ?_, ⟨hd i, (isHead_enc _).mpr rfl⟩, fun h hh => ?_,
    fun α hα => ?_, fun a ha => ?_, fun ex hex => ?_, fun e he => ?_, fun ex hex => ?_,
    fun e he => ?_⟩
  · rw [nm_eq hn, nm_eq hn'] at h
    simpa using h
  · rw [(isHead_enc _).mp hh]
    exact listAt_enc rfl (fun n hn => names_of_head hn) (head_length_le i)
  · have hp : ((none : Option (Bool × DataExample)), α) ∈ atomSet i :=
      List.mem_toFinset.mpr (mem_atomList.mpr (Or.inl ⟨rfl, hα⟩))
    exact ⟨atEl _ hp, (isQAtom_enc _).mpr ⟨_, hp, rfl, rfl⟩, atomAt_enc hp⟩
  · obtain ⟨⟨o, α⟩, hp, h1, rfl⟩ := (isQAtom_enc _).mp ha
    simp only at h1
    subst h1
    refine ⟨α, ?_, atomAt_enc hp⟩
    rcases mem_atomList.mp (List.mem_toFinset.mp hp) with ⟨-, hα⟩ | ⟨e, h, -⟩
    · exact hα
    · cases h
  · have he : (true, ex) ∈ exSet i :=
      List.mem_toFinset.mpr (mem_exList.mpr (Or.inl ⟨rfl, hex⟩))
    exact ⟨exEl _ he, (isPos_enc _).mpr ⟨_, he, rfl, rfl⟩, exAt_enc he⟩
  · obtain ⟨⟨b, ex⟩, he', h1, rfl⟩ := (isPos_enc _).mp he
    simp only at h1
    subst h1
    refine ⟨ex, ?_, exAt_enc he'⟩
    rcases mem_exList.mp (List.mem_toFinset.mp he') with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · cases h
  · have he : (false, ex) ∈ exSet i :=
      List.mem_toFinset.mpr (mem_exList.mpr (Or.inr ⟨rfl, hex⟩))
    exact ⟨exEl _ he, (isNeg_enc _).mpr ⟨_, he, rfl, rfl⟩, exAt_enc he⟩
  · obtain ⟨⟨b, ex⟩, he', h1, rfl⟩ := (isNeg_enc _).mp he
    simp only at h1
    subst h1
    refine ⟨ex, ?_, exAt_enc he'⟩
    rcases mem_exList.mp (List.mem_toFinset.mp he') with ⟨h, -⟩ | ⟨-, h⟩
    · cases h
    · exact h

theorem wf_enc (i : Instance) : WF (Univ i) := by
  refine ⟨⟨hd i, (isHead_enc _).mpr rfl, fun h' hh => (isHead_enc _).mp hh⟩, fun k hk => ?_,
    fun k k' k'' ⟨h1, h2⟩ => ?_, fun k k' ⟨h1, h2⟩ => ?_, fun l k x h => ?_,
    fun l k x x' ⟨h1, h2⟩ => ?_, fun l k x k' ⟨h1, h2, h3⟩ => ?_, fun a r r' ⟨h1, h2⟩ => ?_,
    fun a ha => ?_, fun e a ha => ?_⟩
  · obtain ⟨r, r', h1, h2, h3⟩ := (lt_enc' _ _).mp hk
    rw [h1] at h2
    simp only [ix, Sum.inr.injEq, Sum.inl.injEq] at h2
    subst h2; exact lt_irrefl _ h3
  · obtain ⟨r, r', rfl, rfl, h⟩ := (lt_enc' _ _).mp h1
    obtain ⟨s, s', hs, rfl, h'⟩ := (lt_enc' _ _).mp h2
    simp only [ix, Sum.inr.injEq, Sum.inl.injEq] at hs
    subst hs
    exact (lt_enc _ _).mpr (h.trans h')
  · obtain ⟨r, rfl⟩ := (isIdx_enc _).mp h1
    obtain ⟨r', rfl⟩ := (isIdx_enc _).mp h2
    rcases lt_trichotomy r r' with h | rfl | h
    · exact Or.inr (Or.inl ((lt_enc _ _).mpr h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((lt_enc _ _).mpr h))
  · obtain ⟨xs, r, n, -, rfl, -, -⟩ := (entry_enc _ _ _).mp h
    exact (isIdx_enc _).mpr ⟨r, rfl⟩
  · obtain ⟨xs, r, n, hl, rfl, rfl, hg⟩ := (entry_enc _ _ _).mp h1
    obtain ⟨xs', r', n', hl', hr, rfl, hg'⟩ := (entry_enc _ _ _).mp h2
    rw [hl] at hl'; cases hl'
    simp only [ix, Sum.inr.injEq, Sum.inl.injEq] at hr
    subst hr
    rw [hg] at hg'
    congr 1; exact Subtype.ext (Option.some.inj hg')
  · obtain ⟨xs, r, n, hl, rfl, rfl, hg⟩ := (entry_enc _ _ _).mp h1
    obtain ⟨r', rfl⟩ := (isIdx_enc _).mp h2
    have hlt := (lt_enc _ _).mp h3
    obtain ⟨hr, -⟩ := List.getElem?_eq_some_iff.mp hg
    have hr' : r'.val < xs.length := lt_trans hlt hr
    refine ⟨.inl ⟨xs[r'.val], mem_nameSet_iff.mpr ((listOf_spec hl).1 _ (List.getElem_mem hr'))⟩,
      (entry_enc _ _ _).mpr ⟨xs, r', _, hl, rfl, rfl, by simp [hr']⟩⟩
  · obtain ⟨p, hp, n, rfl, rfl, hn⟩ := (rel_enc _ _).mp h1
    obtain ⟨p', hp', n', h, rfl, hn'⟩ := (rel_enc _ _).mp h2
    simp only [atEl, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h
    subst h
    congr 1; exact Subtype.ext (hn.trans hn'.symm)
  · obtain ⟨p, hp, -, rfl⟩ := (isQAtom_enc _).mp ha
    exact ⟨.inl ⟨p.2.rel, mem_nameSet_iff.mpr ((atomSet_spec hp).1 _ List.mem_cons_self)⟩,
      (rel_enc _ _).mpr ⟨p, hp, _, rfl, rfl, rfl⟩⟩
  · obtain ⟨-, -, p, hp, -, rfl, -⟩ := (fact_enc _ _).mp ha
    exact ⟨.inl ⟨p.2.rel, mem_nameSet_iff.mpr ((atomSet_spec hp).1 _ List.mem_cons_self)⟩,
      (rel_enc _ _).mpr ⟨p, hp, _, rfl, rfl, rfl⟩⟩

/-- **The encoding is faithful**: an instance is a yes-instance iff its encoded structure
is well-formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := fun i =>
  ⟨fun hy => ⟨(wellFormed_iff (Univ i)).mpr (wf_enc i),
      (problem_iff_of_represents (represents_enc i)).mpr hy⟩,
    fun h => (problem_iff_of_represents (represents_enc i)).mp h.2⟩

end Enc2

/-! ## The decoding -/

section Decode

variable (S : FinPresentation Spec.L)

/-- The relations of a presented structure are decidable. -/
instance decRelMapFin {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) := inferInstanceAs (Decidable (S.relBool R x = true))

instance (h : Fin S.card) : Decidable (IsHead h) := decRelMapFin S _ _
instance (h : Fin S.card) : Decidable (IsQAtom h) := decRelMapFin S _ _
instance (h : Fin S.card) : Decidable (IsPos h) := decRelMapFin S _ _
instance (h : Fin S.card) : Decidable (IsNeg h) := decRelMapFin S _ _
instance (h : Fin S.card) : Decidable (IsIdx h) := decRelMapFin S _ _
instance (h h' : Fin S.card) : Decidable (Lt h h') := decRelMapFin S _ _
instance (h h' : Fin S.card) : Decidable (Fact h h') := decRelMapFin S _ _
instance (h h' : Fin S.card) : Decidable (Rel h h') := decRelMapFin S _ _
instance (h h' h'' : Fin S.card) : Decidable (Entry h h' h'') := decRelMapFin S _ _

/-- Well-formedness of a presented structure is decidable. -/
instance decWF : Decidable (WF (Fin S.card)) := by unfold WF; infer_instance

/-- The rank of a position, computed. -/
def rankF (k : Fin S.card) : ℕ := (Finset.univ.filter (fun k' => IsIdx k' ∧ Lt k' k)).card

/-- A position of rank `r`, if any. -/
def posAt (r : ℕ) : Option (Fin S.card) :=
  (List.finRange S.card).find? (fun k => decide (IsIdx k ∧ rankF S k = r))

/-- The number named by the entry of `l` at the position of rank `r` (`0` if none). -/
def entryAt (l : Fin S.card) (r : ℕ) : ℕ :=
  match posAt S r with
  | some k => match (List.finRange S.card).find? (fun x => decide (Entry l k x)) with
    | some x => x.val
    | none => 0
  | none => 0

/-- The number of positions holding an entry of `l`. -/
def lenF (l : Fin S.card) : ℕ := (Finset.univ.filter (fun k => ∃ x, Entry l k x)).card

/-- The list carried by `l`; elements are named by their index. -/
def listF (l : Fin S.card) : List ℕ := (List.range (lenF S l)).map (entryAt S l)

/-- The relation symbol of `a` (`0` if none). -/
def relF (a : Fin S.card) : ℕ :=
  match (List.finRange S.card).find? (fun r => decide (Rel a r)) with
  | some r => r.val
  | none => 0

/-- The atom carried by `a`. -/
def atomF (a : Fin S.card) : Atom := ⟨relF S a, listF S a⟩

/-- The data example carried by `e`. -/
def exF (e : Fin S.card) : DataExample :=
  ⟨((List.finRange S.card).filter (fun a => decide (Fact e a))).map (atomF S), listF S e⟩

/-- The instance read off a presented structure. -/
def instF : Instance where
  query :=
    ⟨match (List.finRange S.card).find? (fun h => decide (IsHead h)) with
      | some h => listF S h
      | none => [],
     ((List.finRange S.card).filter (fun a => decide (IsQAtom a))).map (atomF S)⟩
  pos := ((List.finRange S.card).filter (fun e => decide (IsPos e))).map (exF S)
  neg := ((List.finRange S.card).filter (fun e => decide (IsNeg e))).map (exF S)

/-- The decoder: the instance read off a well-formed presentation, `none` otherwise. -/
def decode : Option Instance := if WF (Fin S.card) then some (instF S) else none

end Decode

section DecodeProof

variable {S : FinPresentation Spec.L}

theorem find?_of_mem {α : Type} {p : α → Bool} {l : List α} {a : α} (ha : a ∈ l)
    (hp : p a = true) : ∃ b, l.find? p = some b ∧ p b = true := by
  cases h : l.find? p with
  | none => exact absurd hp (by simpa using List.find?_eq_none.mp h a ha)
  | some b => exact ⟨b, rfl, List.find?_some h⟩

theorem rank_eq (k : Fin S.card) : rank k = rankF S k := by
  unfold rank rankF
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

variable (hW : WF (Fin S.card))
include hW

theorem rankF_lt {k k' : Fin S.card} (hk : IsIdx k) (hlt : Lt k k') :
    rankF S k < rankF S k' := by
  obtain ⟨-, hirr, htr, -⟩ := hW
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k'' hk'' => ?_).mpr
    ⟨k, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'' ⊢
    exact ⟨hk''.1, htr _ _ _ ⟨hk''.2, hlt⟩⟩
  · simp [hk, hlt]
  · simp [hirr k]

theorem rankF_inj {k k' : Fin S.card} (hk : IsIdx k) (hk' : IsIdx k')
    (h : rankF S k = rankF S k') : k = k' := by
  rcases hW.2.2.2.1 k k' ⟨hk, hk'⟩ with h' | h' | h'
  · exact h'
  · exact absurd h (rankF_lt hW hk h').ne
  · exact absurd h.symm (rankF_lt hW hk' h').ne

theorem mem_iff_rankF_lt (l : Fin S.card) {k : Fin S.card} (hk : IsIdx k) :
    (∃ x, Entry l k x) ↔ rankF S k < lenF S l := by
  obtain ⟨-, hirr, -, htot, hidx, -, hpre, -⟩ := hW
  constructor
  · rintro ⟨x, hx⟩
    have hsub : Finset.univ.filter (fun k' => IsIdx k' ∧ Lt k' k) ⊆
        (Finset.univ.filter (fun k => ∃ x, Entry l k x)).erase k := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk' ⊢
      exact ⟨fun h => hirr k (h ▸ hk'.2), hpre l k x k' ⟨hx, hk'.1, hk'.2⟩⟩
    have hmem : k ∈ Finset.univ.filter (fun k => ∃ x, Entry l k x) := by simp; exact ⟨x, hx⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem] at this
    unfold rankF lenF
    have hpos := Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  · intro h
    by_contra hne
    have hsub : Finset.univ.filter (fun k => ∃ x, Entry l k x) ⊆
        Finset.univ.filter (fun k' => IsIdx k' ∧ Lt k' k) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      obtain ⟨x, hx⟩ := hd
      have hd := hidx l d x hx
      refine ⟨hd, ?_⟩
      rcases htot d k ⟨hd, hk⟩ with rfl | h' | h'
      · exact absurd ⟨x, hx⟩ hne
      · exact h'
      · exact absurd (hpre l d x k ⟨hx, hk, h'⟩) hne
    have := Finset.card_le_card hsub
    unfold rankF lenF at h
    omega

theorem exists_rankF (l : Fin S.card) {r : ℕ} (hr : r < lenF S l) :
    ∃ k, IsIdx k ∧ (∃ x, Entry l k x) ∧ rankF S k = r := by
  set D := Finset.univ.filter (fun k => ∃ x, Entry l k x)
  have hidx : ∀ d ∈ D, IsIdx d := fun d hd => by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨x, hx⟩ := hd
    exact hW.2.2.2.2.1 l d x hx
  have himg : D.image (rankF S) = Finset.range (lenF S l) := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
      refine Finset.mem_range.mpr ((mem_iff_rankF_lt hW l (hidx d hd)).mp ?_)
      simpa [D] using hd
    · rw [Finset.card_range, Finset.card_image_of_injOn
        (fun d hd d' hd' h => rankF_inj hW (hidx d hd) (hidx d' hd') h)]
      rfl
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hr)
  exact ⟨d, hidx d hd, by simpa [D] using hd, rfl⟩

theorem entryAt_eq {l k x : Fin S.card} (hx : Entry l k x) :
    entryAt S l (rankF S k) = x.val := by
  have hk := hW.2.2.2.2.1 l k x hx
  obtain ⟨k', h1, h2⟩ := find?_of_mem (p := fun k' => decide (IsIdx k' ∧ rankF S k' = rankF S k))
    (List.mem_finRange k) (by simp [hk])
  simp only [decide_eq_true_eq] at h2
  have hkk : k' = k := rankF_inj hW h2.1 hk h2.2
  subst hkk
  obtain ⟨x', h3, h4⟩ := find?_of_mem (p := fun x' => decide (Entry l k' x'))
    (List.mem_finRange x) (by simp [hx])
  simp only [decide_eq_true_eq] at h4
  have hxx : x' = x := hW.2.2.2.2.2.1 l k' x' x ⟨h4, hx⟩
  subst hxx
  unfold entryAt posAt
  rw [h1]
  simp only
  rw [h3]

end DecodeProof

section DecodeProof2

variable {S : FinPresentation Spec.L} (hW : WF (Fin S.card))

/-- The naming of the numbers of a decoded instance: a number below the size names the
element of that index. -/
def nuF (h0 : Fin S.card) (t : ℕ) : Fin S.card := if h : t < S.card then ⟨t, h⟩ else h0

theorem nuF_val (h0 x : Fin S.card) : nuF h0 x.val = x := by simp [nuF]

include hW

theorem listAt_listF (h0 : Fin S.card) (l : Fin S.card) : ListAt (nuF h0) l (listF S l) := by
  have hlen : (listF S l).length = lenF S l := by simp [listF]
  refine ⟨fun k x => ?_, fun r hr => ?_⟩
  · simp only [rank_eq]
    constructor
    · intro hx
      have hk := hW.2.2.2.2.1 l k x hx
      have hlt := (mem_iff_rankF_lt hW l hk).mp ⟨x, hx⟩
      refine ⟨hk, by omega, ?_⟩
      simp [listF, entryAt_eq hW hx, nuF_val]
    · rintro ⟨hk, hlt, rfl⟩
      obtain ⟨x, hx⟩ := (mem_iff_rankF_lt hW l hk).mpr (by omega)
      simpa [listF, entryAt_eq hW hx, nuF_val] using hx
  · obtain ⟨k, hk, -, hr'⟩ := exists_rankF hW l (r := r) (by omega)
    exact ⟨k, hk, by rw [rank_eq]; exact hr'⟩

theorem relF_eq {a r : Fin S.card} (hr : Rel a r) : relF S a = r.val := by
  obtain ⟨r', h1, h2⟩ := find?_of_mem (p := fun r' => decide (Rel a r'))
    (List.mem_finRange r) (by simp [hr])
  simp only [decide_eq_true_eq] at h2
  have := hW.2.2.2.2.2.2.2.1 a r' r ⟨h2, hr⟩
  subst this
  unfold relF; rw [h1]

theorem atomAt_atomF (h0 : Fin S.card) {a : Fin S.card} (ha : ∃ r, Rel a r) :
    AtomAt (nuF h0) a (atomF S a) := by
  obtain ⟨r, hr⟩ := ha
  refine ⟨fun x => ?_, listAt_listF hW h0 a⟩
  simp only [atomF, relF_eq hW hr, nuF_val]
  exact ⟨fun hx => hW.2.2.2.2.2.2.2.1 a x r ⟨hx, hr⟩, fun h => h ▸ hr⟩

theorem exAt_exF (h0 : Fin S.card) (e : Fin S.card) : ExAt (nuF h0) e (exF S e) := by
  refine ⟨listAt_listF hW h0 e, fun α hα => ?_, fun a ha => ?_⟩
  · simp only [exF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hα
    obtain ⟨a, ha, rfl⟩ := hα
    exact ⟨a, ha, atomAt_atomF hW h0 (hW.2.2.2.2.2.2.2.2.2 e a ha)⟩
  · refine ⟨atomF S a, ?_, atomAt_atomF hW h0 (hW.2.2.2.2.2.2.2.2.2 e a ha)⟩
    simp only [exF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨a, ha, rfl⟩

omit hW in
theorem entryAt_lt (hpos : 0 < S.card) (l : Fin S.card) (r : ℕ) : entryAt S l r < S.card := by
  unfold entryAt
  split
  · split
    · exact Fin.isLt _
    · exact hpos
  · exact hpos

omit hW in
theorem relF_lt (hpos : 0 < S.card) (a : Fin S.card) : relF S a < S.card := by
  unfold relF
  split
  · exact Fin.isLt _
  · exact hpos

omit hW in
theorem listF_lt (hpos : 0 < S.card) (l : Fin S.card) : ∀ t ∈ listF S l, t < S.card := by
  intro t ht
  simp only [listF, List.mem_map] at ht
  obtain ⟨r, -, rfl⟩ := ht
  exact entryAt_lt hpos l r

omit hW in
theorem atomF_lt (hpos : 0 < S.card) (a : Fin S.card) : ∀ t ∈ atomNames (atomF S a),
    t < S.card := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact relF_lt hpos a
  · exact listF_lt hpos a t ht

omit hW in
theorem exF_lt (hpos : 0 < S.card) (e : Fin S.card) : ∀ t ∈ exNames (exF S e), t < S.card := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact listF_lt hpos e t ht
  · obtain ⟨α, hα, ht⟩ := List.mem_flatMap.mp ht
    simp only [exF, List.mem_map] at hα
    obtain ⟨a, -, rfl⟩ := hα
    exact atomF_lt hpos a t ht

omit hW in
theorem names_instF_lt (hpos : 0 < S.card) : ∀ t ∈ names (instF S), t < S.card := by
  intro t ht
  simp only [names, List.mem_append, List.mem_flatMap] at ht
  rcases ht with (ht | ⟨α, hα, ht⟩) | ⟨e, he, ht⟩
  · simp only [instF] at ht
    split at ht
    · exact listF_lt hpos _ t ht
    · simp at ht
  · simp only [instF, List.mem_map] at hα
    obtain ⟨a, -, rfl⟩ := hα
    exact atomF_lt hpos a t ht
  · simp only [instF, List.mem_map] at he
    rcases he with ⟨e', -, rfl⟩ | ⟨e', -, rfl⟩ <;> exact exF_lt hpos e' t ht

/-- A well-formed presented structure represents the instance read off it. -/
theorem represents_instF : Represents (Fin S.card) (instF S) := by
  obtain ⟨h0, hh0, hhu⟩ := hW.1
  have hpos : 0 < S.card := Fin.pos h0
  refine ⟨nuF h0, fun t ht t' ht' h => ?_, ⟨h0, hh0⟩, fun h hh => ?_, fun α hα => ?_,
    fun a ha => ?_, fun ex hex => ?_, fun e he => ?_, fun ex hex => ?_, fun e he => ?_⟩
  · have h1 := names_instF_lt hpos t ht
    have h2 := names_instF_lt hpos t' ht'
    simp only [nuF, h1, h2, dite_true, Fin.mk.injEq] at h
    exact h
  · obtain ⟨h', h1, h2⟩ := find?_of_mem (p := fun h => decide (IsHead h))
      (List.mem_finRange h) (by simp [hh])
    simp only [decide_eq_true_eq] at h2
    have : h' = h := (hhu h' h2).trans (hhu h hh).symm
    subst this
    simp only [instF, h1]
    exact listAt_listF hW h0 h'
  · simp only [instF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hα
    obtain ⟨a, ha, rfl⟩ := hα
    exact ⟨a, ha, atomAt_atomF hW h0 (hW.2.2.2.2.2.2.2.2.1 a ha)⟩
  · refine ⟨atomF S a, ?_, atomAt_atomF hW h0 (hW.2.2.2.2.2.2.2.2.1 a ha)⟩
    simp only [instF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨a, ha, rfl⟩
  · simp only [instF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hex
    obtain ⟨e, he, rfl⟩ := hex
    exact ⟨e, he, exAt_exF hW h0 e⟩
  · refine ⟨exF S e, ?_, exAt_exF hW h0 e⟩
    simp only [instF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨e, he, rfl⟩
  · simp only [instF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hex
    obtain ⟨e, he, rfl⟩ := hex
    exact ⟨e, he, exAt_exF hW h0 e⟩
  · refine ⟨exF S e, ?_, exAt_exF hW h0 e⟩
    simp only [instF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨e, he, rfl⟩

end DecodeProof2

/-- The decoding of well-formed structures into annotated CQs: `decode`, which reads an
instance off every well-formed presentation and returns `none` on the others. -/
def decoding : Decoding Spec.L wellFormed IsYes problem where
  dec := decode
  sound := by
    intro S i hi
    simp only [decode] at hi
    split_ifs at hi with hW
    · cases Option.mem_def.mp hi
      exact (problem_iff_of_represents (represents_instF hW)).symm
    · cases hi
  total := by
    intro S _ hW
    simp [decode, (wellFormed_iff _).mp hW]

/-! ### Running the encoder and the decoder -/

section Tests

set_option linter.hashCommand false

/-- The instance `q(x) :- R(x)` with the positive example `({R(a)}, (a))`, the numbers being
`x = 1`, `R = 2`, `a = 5`. -/
def exampleInst : Instance := ⟨⟨[1], [⟨2, [1]⟩]⟩, [⟨[⟨2, [5]⟩], [5]⟩], []⟩

theorem exampleInst_size : 2 ≤ Problem.size exampleInst := by
  have := sizes exampleInst
  simp only [exampleInst, List.length_cons, List.length_nil] at this ⊢
  omega

#guard encRelBool exampleInst rpIsHead ![hd exampleInst]
#guard encRelBool exampleInst rpEntry
  ![hd exampleInst, ix exampleInst ⟨0, by have := exampleInst_size; omega⟩, nm exampleInst 1]
#guard !encRelBool exampleInst rpEntry
  ![hd exampleInst, ix exampleInst ⟨1, by have := exampleInst_size; omega⟩, nm exampleInst 1]
#guard !encRelBool exampleInst rpEntry
  ![hd exampleInst, ix exampleInst ⟨0, by have := exampleInst_size; omega⟩, nm exampleInst 5]

/-- A presentation of the query `q(x) :- R(x)` with no example, on five elements: `0` the
head element, `1` the variable, `2` the relation symbol, `3` the atom, `4` a position. -/
def examplePres : FinPresentation Spec.L where
  card := 5
  relBool := fun {n} R x => match n, R with
    | _, .isHead => x 0 == 0
    | _, .isQAtom => x 0 == 3
    | _, .isIdx => x 0 == 4
    | _, .rel => x 0 == 3 && x 1 == 2
    | _, .entry => (x 0 == 0 || x 0 == 3) && x 1 == 4 && x 2 == 1
    | _, _ => false

#guard (decode examplePres).map (fun i =>
  (i.query.head, i.query.body.map (fun α => (α.rel, α.args)), i.pos.length, i.neg.length)) ==
  some ([1], [(2, [1])], 0, 0)

end Tests

end Spec

/-- **Theorem 5.15(2), first sentence**: `⪯^edit-dist`-repair-existence is
coNExpTime-complete, on the well-formed structures. -/
def MainStatement : Prop :=
  DescriptiveComplexity.coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
