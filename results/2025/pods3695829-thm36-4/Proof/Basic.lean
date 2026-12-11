import Spec

/-!
# Shared lemmas

* Reading a finite structure back as an instance, along any injective naming of its
  elements (`ProofDC.problem_iff_readG`).
* Membership in the database and the bag read from a structure.
* Basic facts on proof trees: isomorphism is reflexive, preserves labels, leaves and sizes.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC

/-! ## Reading a structure along an injective naming -/

open Classical in
/-- The relation table of a structure, as Booleans. -/
noncomputable def rbOf (q : Param) (B : Type) [(L q).Structure B] :
    ∀ {n}, (L q).Relations n → (Fin n → B) → Bool :=
  fun R x => decide (RelMap R x)

theorem rbOf_eq_true {q : Param} {B : Type} [(L q).Structure B] {n : ℕ}
    (R : (L q).Relations n) (x : Fin n → B) : rbOf q B R x = true ↔ RelMap R x := by
  simp [rbOf]

theorem readP_presOf {q : Param} (B : Type) [(L q).Structure B] [Fintype B] [DecidableEq B]
    {n : ℕ} (e : B ≃ Fin n) :
    readP (presOf q B e) = readG (rbOf q B) (Fin.val ∘ e) := by
  unfold readP
  exact readG_equiv e (rbOf q B) (fun {_} R x => (presOf q B e).relBool R x)
    (fun R x => by
      apply Bool.eq_iff_iff.mpr
      rw [presOf_relBool, rbOf_eq_true, ← Function.comp_assoc, Equiv.symm_comp_self,
        Function.id_comp])
    Fin.val

/-- The problem on a finite structure is decided by reading the structure back along any
injective naming of its elements. -/
theorem problem_iff_readG {q : Param} (B : Type) [(L q).Structure B] [Fintype B]
    [DecidableEq B] (ν : B → ℕ) (hν : Function.Injective ν) :
    problem q B ↔ IsYes q (readG (rbOf q B) ν) := by
  have key : ∀ {n : ℕ} (e : B ≃ Fin n),
      IsYes q (readG (rbOf q B) (Fin.val ∘ e)) ↔ IsYes q (readG (rbOf q B) ν) := by
    intro n e
    let f : ℕ → ℕ := fun k => if h : k < n then ν (e.symm ⟨k, h⟩) else 0
    have hf : ν = f ∘ (Fin.val ∘ e) := by
      funext b
      simp [f]
    let g : ℕ → ℕ := fun m => if h : ∃ b, ν b = m then (e (Classical.choose h) : ℕ) else 0
    rw [hf, readG_comp]
    refine (isYes_renameInst_iff (g := g) ?_).symm
    intro c hc
    obtain ⟨y, rfl⟩ := cset_readG _ _ c hc
    have h1 : f ((Fin.val ∘ e) y) = ν y := by simp [f]
    rw [h1]
    have hex : ∃ b, ν b = ν y := ⟨y, rfl⟩
    simp only [g, dif_pos hex]
    rw [hν (Classical.choose_spec hex)]
    rfl
  rw [problem_iff]
  constructor
  · rintro ⟨n, e, h⟩
    rw [readP_presOf] at h
    exact (key e).mp h
  · intro h
    refine ⟨_, Fintype.equivFin B, ?_⟩
    rw [readP_presOf]
    exact (key _).mpr h

/-! ## The database and the bag read from a structure -/

section ReadMem

variable {q : Param} {U : Type} [Fintype U] [DecidableEq U]
  (rb : ∀ {n}, (L q).Relations n → (Fin n → U) → Bool) (ν : U → ℕ)

theorem mem_dbR {α : Fact} :
    α ∈ dbR rb ν ↔ ∃ (P : ℕ) (hP : P ∈ edbF q.query.program)
      (x : Fin (q.query.program.arity P) → U),
      ConstTuple rb x ∧ rb (relFact q P hP) x = true ∧ factR ν P x = α := by
  simp only [dbR, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, Subtype.exists]
  constructor
  · rintro ⟨P, hP, x, ⟨h1, h2⟩, h3⟩
    exact ⟨P, hP, x, h1, h2, h3⟩
  · rintro ⟨P, hP, x, h1, h2, h3⟩
    exact ⟨P, hP, x, ⟨h1, h2⟩, h3⟩

theorem mem_bagR {α : Fact} {k : ℕ} :
    (α, k) ∈ bagR rb ν ↔ ∃ (P : ℕ) (hP : P ∈ edbF q.query.program)
      (x : Fin (q.query.program.arity P) → U),
      ConstTuple rb x ∧ multR rb P hP x ≠ 0 ∧ factR ν P x = α ∧ multR rb P hP x = k := by
  simp only [bagR, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, Subtype.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨P, hP, x, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨P, hP, x, h1, h2, h3, h4⟩
  · rintro ⟨P, hP, x, h1, h2, h3, h4⟩
    exact ⟨P, hP, x, ⟨h1, h2⟩, h3, h4⟩

theorem dbR_valid : ∀ f ∈ dbR rb ν, q.query.program.FactOverEdb f := by
  intro f hf
  obtain ⟨P, hP, x, -, -, rfl⟩ := (mem_dbR rb ν).mp hf
  exact ⟨mem_edbF.mp hP, by simp [factR]⟩

theorem bagR_pos : ∀ p ∈ bagR rb ν, 0 < p.2 := by
  rintro ⟨α, k⟩ hp
  obtain ⟨P, hP, x, -, hne, -, rfl⟩ := (mem_bagR rb ν).mp hp
  exact Nat.pos_of_ne_zero hne

end ReadMem

theorem factR_inj {U : Type} {ν : U → ℕ} (hν : Function.Injective ν) {P P' : ℕ} {a : ℕ}
    {x x' : Fin a → U} (h : factR ν P x = factR ν P' x') : P = P' ∧ x = x' := by
  simp only [factR, Fact.mk.injEq] at h
  refine ⟨h.1, ?_⟩
  funext j
  exact hν (List.ofFn_injective h.2 ▸ rfl : (fun j => ν (x j)) j = (fun j => ν (x' j)) j)

theorem bagR_fun {q : Param} {U : Type} [Fintype U] [DecidableEq U]
    (rb : ∀ {n}, (L q).Relations n → (Fin n → U) → Bool) {ν : U → ℕ}
    (hν : Function.Injective ν) :
    ∀ p ∈ bagR rb ν, ∀ p' ∈ bagR rb ν, p.1 = p'.1 → p.2 = p'.2 := by
  rintro ⟨α, k⟩ hp ⟨α', k'⟩ hp' he
  obtain ⟨P, hP, x, -, -, rfl, rfl⟩ := (mem_bagR rb ν).mp hp
  obtain ⟨P', hP', x', -, -, he', rfl⟩ := (mem_bagR rb ν).mp hp'
  simp only at he ⊢
  rw [← he'] at he
  have h1 := congrArg Fact.pred he
  simp only [factR] at h1
  subst h1
  obtain ⟨-, rfl⟩ := factR_inj hν he
  rfl

/-- The input restrictions of an instance read from a structure along an injective naming:
the database and the bag are always well-shaped. -/
theorem validInput_readG_iff {q : Param} {U : Type} [Fintype U] [DecidableEq U]
    (rb : ∀ {n}, (L q).Relations n → (Fin n → U) → Bool) {ν : U → ℕ}
    (hν : Function.Injective ν) :
    ValidInput q.query (readG rb ν) ↔
      (readG rb ν).tuple.length = q.query.program.arity q.query.answerPred ∧
      (∀ c ∈ (readG rb ν).tuple, c ∈ dom (readG rb ν).db) ∧
      (∀ p ∈ (readG rb ν).bag, p.1 ∈ (readG rb ν).db) := by
  constructor
  · rintro ⟨-, h2, h3, h4, -⟩
    exact ⟨h2, h3, fun p hp => (h4 p hp).1⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨dbR_valid rb ν, h2, h3, fun p hp => ⟨h4 p hp, bagR_pos rb ν p hp⟩,
      bagR_fun rb hν⟩

/-! ## Proof trees -/

namespace PTree

theorem iso_refl : ∀ T : PTree, PTree.Iso T T
  | .node a cs => .node a cs cs cs (List.Perm.refl _)
      (List.forall₂_same.mpr fun c _ => iso_refl c)
termination_by T => T
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ cs›
  simp_wf
  omega

theorem Iso.label_eq {S T : PTree} (h : PTree.Iso S T) : S.label = T.label := by
  cases h
  rfl

theorem leaves_node (a : Fact) (cs : List PTree) :
    (PTree.node a cs).leaves = if cs = [] then [a] else cs.flatMap PTree.leaves := by
  cases cs with
  | nil => rw [leaves_node_nil]; rfl
  | cons c cs => rw [leaves_node_cons]; simp

theorem forall₂_flatMap_perm {f : PTree → List Fact} :
    ∀ {l1 l2 : List PTree}, List.Forall₂ (fun a b => (f a).Perm (f b)) l1 l2 →
      (l1.flatMap f).Perm (l2.flatMap f)
  | [], [], .nil => List.Perm.refl _
  | _ :: _, _ :: _, .cons h hs => by
    simp only [List.flatMap_cons]
    exact h.append (forall₂_flatMap_perm hs)

theorem forall₂_mono_mem {R R' : PTree → PTree → Prop} :
    ∀ {l1 l2 : List PTree}, List.Forall₂ R l1 l2 →
      (∀ a ∈ l1, ∀ b, R a b → R' a b) → List.Forall₂ R' l1 l2
  | [], [], .nil, _ => .nil
  | a :: _, b :: _, .cons hab h, H =>
    .cons (H a List.mem_cons_self b hab)
      (forall₂_mono_mem h fun x hx y hxy => H x (List.mem_cons_of_mem _ hx) y hxy)

theorem Iso.leaves_perm : ∀ (S T : PTree), PTree.Iso S T → S.leaves.Perm T.leaves
  | .node a cs, _, .node _ _ ds ds' hp hf => by
    have hlen : cs.length = ds.length := hf.length_eq.trans hp.length_eq.symm
    rw [leaves_node, leaves_node]
    by_cases hcs : cs = []
    · subst hcs
      have : ds = [] := List.eq_nil_of_length_eq_zero hlen.symm
      simp [this]
    · have hds : ds ≠ [] := by
        intro h
        subst h
        exact hcs (List.eq_nil_of_length_eq_zero hlen)
      rw [if_neg hcs, if_neg hds]
      refine (forall₂_flatMap_perm (forall₂_mono_mem hf fun c _ d hcd =>
        Iso.leaves_perm c d hcd)).trans ?_
      exact (hp.flatMap_right _).symm
termination_by S => S
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ cs›
  simp_wf
  omega

theorem Iso.leafCount_eq {S T : PTree} (h : PTree.Iso S T) (α : Fact) :
    S.leafCount α = T.leafCount α :=
  (Iso.leaves_perm S T h).count_eq α

/-- The number of nodes of a tree. -/
def psize : PTree → ℕ
  | .node _ cs => 1 + (cs.attach.map fun ⟨c, _⟩ => psize c).sum

theorem psize_node (a : Fact) (cs : List PTree) :
    psize (.node a cs) = 1 + (cs.map psize).sum := by
  rw [psize]
  congr 2
  conv_rhs => rw [← List.attach_map_subtype_val cs, List.map_map]
  rfl

theorem psize_child {a : Fact} {cs : List PTree} {c : PTree} (hc : c ∈ cs) :
    psize c < psize (.node a cs) := by
  rw [psize_node]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := psize) hc)
  omega

theorem forall₂_sum_eq {f : PTree → ℕ} :
    ∀ {l1 l2 : List PTree}, List.Forall₂ (fun a b => f a = f b) l1 l2 →
      (l1.map f).sum = (l2.map f).sum
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    simp only [List.map_cons, List.sum_cons]
    rw [h, forall₂_sum_eq hs]

theorem Iso.psize_eq : ∀ (S T : PTree), PTree.Iso S T → psize S = psize T
  | .node a cs, _, .node _ _ ds ds' hp hf => by
    rw [psize_node, psize_node]
    rw [forall₂_sum_eq (forall₂_mono_mem hf fun c _ d hcd => Iso.psize_eq c d hcd),
      (hp.map psize).sum_eq]
termination_by S => S
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ cs›
  simp_wf
  omega

theorem isSubtree_trans {T S U : PTree} (h1 : PTree.IsSubtree T S) (h2 : PTree.IsSubtree S U) :
    PTree.IsSubtree T U := by
  induction h1 with
  | refl => exact h2
  | child a cs c t hc _ ih => exact .child a cs c U hc (ih h2)

end PTree

end ProofDC
