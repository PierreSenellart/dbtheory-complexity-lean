import Proof.Elem
import Proof.Sem

/-!
# Pattern matching, element-level (Lemma 9.3 of the paper)

For a graph view whose six relations are, on the structures satisfying `W`, given by
decided element-level relations, the matches of a pattern are decided.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {A : Type} [L0.Structure A]

/-- Element-level membership of a tuple of values in a set of lists. -/
def InSet {n : ℕ} (X : Set (List ℕ)) (a : Fin n → A) : Prop := AllVal a ∧ vals a ∈ X

/-- The graph views of the structures, with element-level representations of their
relations. -/
structure ViewRep (W : SPred L0) (k : ℕ) (G : ∀ (A : Type) [L0.Structure A], View) : Prop where
  wf : ∀ (A : Type) [L0.Structure A], W A → WfFacts A
  dN : DecW W (Fin k) (fun A _ _ v => InSet (G A).N v)
  dE : DecW W (Fin k) (fun A _ _ v => InSet (G A).E v)
  dsrc : DecW W (Fin (k + k)) (fun A _ _ v => InSet (G A).src v)
  dtgt : DecW W (Fin (k + k)) (fun A _ _ v => InSet (G A).tgt v)
  dlab : DecW W (Fin (k + 1)) (fun A _ _ v => InSet (G A).lab v)
  dprop : DecW W (Fin (k + 2)) (fun A _ _ v => InSet (G A).prop v)
  rN : ∀ (A : Type) [L0.Structure A] [Finite A], W A → ∀ l ∈ (G A).N,
    ∃ a : Fin k → A, AllVal a ∧ l = vals a
  rE : ∀ (A : Type) [L0.Structure A] [Finite A], W A → ∀ l ∈ (G A).E,
    ∃ a : Fin k → A, AllVal a ∧ l = vals a
  rsrc : ∀ (A : Type) [L0.Structure A] [Finite A], W A → ∀ l ∈ (G A).src,
    ∃ a : Fin (k + k) → A, AllVal a ∧ l = vals a
  rtgt : ∀ (A : Type) [L0.Structure A] [Finite A], W A → ∀ l ∈ (G A).tgt,
    ∃ a : Fin (k + k) → A, AllVal a ∧ l = vals a
  rlab : ∀ (A : Type) [L0.Structure A] [Finite A], W A → ∀ l ∈ (G A).lab,
    ∃ a : Fin (k + 1) → A, AllVal a ∧ l = vals a
  rprop : ∀ (A : Type) [L0.Structure A] [Finite A], W A → ∀ l ∈ (G A).prop,
    ∃ a : Fin (k + 2) → A, AllVal a ∧ l = vals a

/-- The parameters of the relation of a pattern: source, target, and the free variables. -/
abbrev PV (k : ℕ) (ψ : Pattern) : Type := (Fin k ⊕ Fin k) ⊕ (ψ.fv × Fin k)

/-- `μ` binds exactly the free variables of `ψ`, to the values of `m`. -/
def Match (ψ : Pattern) (μ : Assignment) (m : ψ.fv → Fin k → A) : Prop :=
  ∀ x, μ x = if h : x ∈ ψ.fv then some (vals (m ⟨x, h⟩)) else none

/-- The source of a parameter tuple. -/
def sv {k : ℕ} {ψ : Pattern} (w : PV k ψ → A) : Fin k → A := w ∘ Sum.inl ∘ Sum.inl
/-- The target of a parameter tuple. -/
def tv {k : ℕ} {ψ : Pattern} (w : PV k ψ → A) : Fin k → A := w ∘ Sum.inl ∘ Sum.inr
/-- The variables of a parameter tuple. -/
def mv {k : ℕ} {ψ : Pattern} (w : PV k ψ → A) : ψ.fv → Fin k → A := fun x i => w (Sum.inr (x, i))

variable (G : ∀ (A : Type) [L0.Structure A], View)

/-- The element-level relation of a pattern. -/
def PatRel (k : ℕ) (ψ : Pattern) : SRel L0 (PV k ψ) := fun A _ _ w =>
  AllVal w ∧ ∃ μ, (vals (sv w), vals (tv w), μ) ∈ ψ.sem (G A) ∧ Match ψ μ (mv w)

section Cases

variable {G} {W : SPred L0} {k : ℕ} (hR : ViewRep W k G)

theorem allVal_sum {α β : Type} {f : α ⊕ β → A} : AllVal f ↔ AllVal (f ∘ Sum.inl) ∧ AllVal (f ∘ Sum.inr) :=
  ⟨fun h => ⟨fun i => h _, fun i => h _⟩, fun ⟨h1, h2⟩ i => by cases i with
    | inl i => exact h1 i
    | inr i => exact h2 i⟩

theorem vals_eq_iff (hF : WfFacts A) [Finite A] {n : ℕ} {a b : Fin n → A} (ha : AllVal a)
    (hb : AllVal b) : vals a = vals b ↔ a = b :=
  ⟨vals_inj hF ha hb, fun h => h ▸ rfl⟩

include hR

theorem pat_node (x : Option ℕ) : DecW W (PV k (.node x)) (PatRel G k (.node x)) := by
  cases x with
  | none =>
    refine ((Dec.allVal id).and' ((hR.dN.relabel (Sum.inl ∘ Sum.inl)).and'
      (DecW.eqs (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)))).congr ?_
    intro A _ _ _ _ hW w
    have hF := hR.wf A hW
    change (AllVal w ∧ InSet (G A).N (sv w) ∧ ∀ i, sv w i = tv w i) ↔ PatRel G k _ A w
    simp only [PatRel, Pattern.sem, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, hN, he⟩
      have e1 : sv w = tv w := funext he
      refine ⟨hv, Assignment.empty, ⟨_, hN.2, rfl, by rw [e1], rfl⟩,
        fun y => by simp [Assignment.empty, Pattern.fv]⟩
    · rintro ⟨hv, μ, ⟨n, hn, h1, h2, -⟩, -⟩
      have hs : AllVal (sv w) := fun i => hv _
      have ht : AllVal (tv w) := fun i => hv _
      refine ⟨hv, ⟨hs, h1 ▸ hn⟩, fun i => ?_⟩
      exact congrFun ((vals_eq_iff hF hs ht).mp (h1.trans h2.symm)) i
  | some y =>
    have hy : y ∈ (Pattern.node (some y)).fv := by simp [Pattern.fv]
    refine ((Dec.allVal id).and' ((hR.dN.relabel (Sum.inl ∘ Sum.inl)).and'
      ((DecW.eqs (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)).and'
        (DecW.eqs (fun i => Sum.inr (⟨y, hy⟩, i)) (Sum.inl ∘ Sum.inl))))).congr ?_
    intro A _ _ _ _ hW w
    have hF := hR.wf A hW
    change (AllVal w ∧ InSet (G A).N (sv w) ∧ (∀ i, sv w i = tv w i) ∧
      ∀ i, mv w ⟨y, hy⟩ i = sv w i) ↔ PatRel G k _ A w
    simp only [PatRel, Pattern.sem, Set.mem_ofPred_eq, Prod.mk.injEq]
    have hs : AllVal w → AllVal (sv w) := fun hv i => hv _
    have ht : AllVal w → AllVal (tv w) := fun hv i => hv _
    have hm : AllVal w → AllVal (mv w ⟨y, hy⟩) := fun hv i => hv _
    constructor
    · rintro ⟨hv, hN, he, hme⟩
      have e1 : sv w = tv w := funext he
      have e2 : mv w ⟨y, hy⟩ = sv w := funext hme
      refine ⟨hv, Assignment.bindOpt (some y) (vals (sv w)), ⟨_, hN.2, rfl, by rw [e1], rfl⟩,
        fun z => ?_⟩
      by_cases hz : z = y
      · subst hz; simp [Assignment.bindOpt, e2, hy]
      · simp [Assignment.bindOpt, hz, Pattern.fv]
    · rintro ⟨hv, μ, ⟨n, hn, h1, h2, h3⟩, hM⟩
      refine ⟨hv, ⟨hs hv, h1 ▸ hn⟩, fun i => ?_, fun i => ?_⟩
      · exact congrFun ((vals_eq_iff hF (hs hv) (ht hv)).mp (h1.trans h2.symm)) i
      · have := hM y
        rw [h3] at this
        simp only [Assignment.bindOpt, ite_true, dif_pos hy, Option.some.injEq] at this
        exact congrFun ((vals_eq_iff hF (hm hv) (hs hv)).mp (this.symm.trans h1.symm)) i

omit hR [L0.Structure A] in
theorem comp_append {β : Type} {n m : ℕ} (v : β → A) (f : Fin n → β) (g : Fin m → β) :
    Fin.append (v ∘ f) (v ∘ g) = v ∘ Fin.append f g := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

omit hR in
theorem allVal_append {n m : ℕ} {a : Fin n → A} {b : Fin m → A} (ha : AllVal a) (hb : AllVal b) :
    AllVal (Fin.append a b) := fun i => by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa using ha i
  · simpa using hb i

/-- Element-level edge from `s` to `t` with identifier `e`. -/
def EdgeEl (X : View) (s t e : Fin k → A) : Prop :=
  InSet X.E e ∧ InSet X.N s ∧ InSet X.src (Fin.append e s) ∧ InSet X.N t ∧
    InSet X.tgt (Fin.append e t)

theorem dec_edge {β : Type} [Finite β] (fs ft fe : Fin k → β) :
    DecW W β (fun A _ _ v => EdgeEl (G A) (v ∘ fs) (v ∘ ft) (v ∘ fe)) := by
  refine ((hR.dE.relabel fe).and' ((hR.dN.relabel fs).and' ((hR.dsrc.relabel (Fin.append fe fs)).and'
    ((hR.dN.relabel ft).and' (hR.dtgt.relabel (Fin.append fe ft)))))).congr ?_
  intro A _ _ _ _ hW v
  simp only [EdgeEl, comp_append]

omit hR in
theorem edgeEl_iff (X : View) {s t e : Fin k → A} (hs : AllVal s) (ht : AllVal t)
    (he : AllVal e) :
    (vals e ∈ X.E ∧ X.Src (vals e) (vals s) ∧ X.Tgt (vals e) (vals t)) ↔ EdgeEl X s t e := by
  simp only [EdgeEl, InSet, View.Src, View.Tgt, vals_append]
  constructor
  · rintro ⟨h1, ⟨-, h2, h3⟩, ⟨-, h4, h5⟩⟩
    exact ⟨⟨he, h1⟩, ⟨hs, h2⟩, ⟨allVal_append he hs, h3⟩, ⟨ht, h4⟩, ⟨allVal_append he ht, h5⟩⟩
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩, ⟨-, h5⟩⟩
    exact ⟨h1, ⟨h1, h2, h3⟩, ⟨h1, h4, h5⟩⟩

theorem pat_fwd (x : Option ℕ) : DecW W (PV k (.fwd x)) (PatRel G k (.fwd x)) := by
  cases x with
  | none =>
    refine ((Dec.allVal id).and' (DecW.ex (κ := Fin k) ((Dec.allVal Sum.inr).and'
      (dec_edge hR (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl ∘ Sum.inr) Sum.inr)))).congr ?_
    intro A _ _ _ _ hW w
    have hF := hR.wf A hW
    change (AllVal w ∧ ∃ e : Fin k → A, AllVal e ∧ EdgeEl (G A) (sv w) (tv w) e) ↔
      PatRel G k _ A w
    simp only [PatRel, Pattern.sem, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, e, he, hE⟩
      have hs : AllVal (sv w) := fun i => hv _
      have ht : AllVal (tv w) := fun i => hv _
      obtain ⟨h1, h2, h3⟩ := (edgeEl_iff (G A) hs ht he).mpr hE
      exact ⟨hv, Assignment.empty, ⟨vals e, _, _, h1, h2, h3, rfl, rfl, rfl⟩,
        fun y => by simp [Assignment.empty, Pattern.fv]⟩
    · rintro ⟨hv, μ, ⟨e, n₁, n₂, he, h1, h2, rfl, rfl, -⟩, -⟩
      have hs : AllVal (sv w) := fun i => hv _
      have ht : AllVal (tv w) := fun i => hv _
      obtain ⟨eb, heb, rfl⟩ := hR.rE A hW e he
      exact ⟨hv, eb, heb, (edgeEl_iff (G A) hs ht heb).mp ⟨he, h1, h2⟩⟩
  | some y =>
    have hy : y ∈ (Pattern.fwd (some y)).fv := by simp [Pattern.fv]
    refine ((Dec.allVal id).and' (dec_edge hR (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)
      (fun i => Sum.inr (⟨y, hy⟩, i)))).congr ?_
    intro A _ _ _ _ hW w
    have hF := hR.wf A hW
    change (AllVal w ∧ EdgeEl (G A) (sv w) (tv w) (mv w ⟨y, hy⟩)) ↔ PatRel G k _ A w
    simp only [PatRel, Pattern.sem, Set.mem_ofPred_eq, Prod.mk.injEq]
    have hs : AllVal w → AllVal (sv w) := fun hv i => hv _
    have ht : AllVal w → AllVal (tv w) := fun hv i => hv _
    have hm : AllVal w → AllVal (mv w ⟨y, hy⟩) := fun hv i => hv _
    constructor
    · rintro ⟨hv, hE⟩
      obtain ⟨h1, h2, h3⟩ := (edgeEl_iff (G A) (hs hv) (ht hv) (hm hv)).mpr hE
      refine ⟨hv, Assignment.bindOpt (some y) (vals (mv w ⟨y, hy⟩)),
        ⟨_, _, _, h1, h2, h3, rfl, rfl, rfl⟩, fun z => ?_⟩
      by_cases hz : z = y
      · subst hz; simp [Assignment.bindOpt, hy]
      · simp [Assignment.bindOpt, hz, Pattern.fv]
    · rintro ⟨hv, μ, ⟨e, n₁, n₂, he, h1, h2, rfl, rfl, h3⟩, hM⟩
      have := hM y
      rw [h3] at this
      simp only [Assignment.bindOpt, ite_true, dif_pos hy, Option.some.injEq] at this
      subst this
      exact ⟨hv, (edgeEl_iff (G A) (hs hv) (ht hv) (hm hv)).mp ⟨he, h1, h2⟩⟩

theorem pat_bwd (x : Option ℕ) : DecW W (PV k (.bwd x)) (PatRel G k (.bwd x)) := by
  cases x with
  | none =>
    refine ((Dec.allVal id).and' (DecW.ex (κ := Fin k) ((Dec.allVal Sum.inr).and'
      (dec_edge hR (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)))).congr ?_
    intro A _ _ _ _ hW w
    have hF := hR.wf A hW
    change (AllVal w ∧ ∃ e : Fin k → A, AllVal e ∧ EdgeEl (G A) (tv w) (sv w) e) ↔
      PatRel G k _ A w
    simp only [PatRel, Pattern.sem, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, e, he, hE⟩
      have hs : AllVal (sv w) := fun i => hv _
      have ht : AllVal (tv w) := fun i => hv _
      obtain ⟨h1, h2, h3⟩ := (edgeEl_iff (G A) ht hs he).mpr hE
      exact ⟨hv, Assignment.empty, ⟨vals e, _, _, h1, h2, h3, rfl, rfl, rfl⟩,
        fun y => by simp [Assignment.empty, Pattern.fv]⟩
    · rintro ⟨hv, μ, ⟨e, n₁, n₂, he, h1, h2, rfl, rfl, -⟩, -⟩
      have hs : AllVal (sv w) := fun i => hv _
      have ht : AllVal (tv w) := fun i => hv _
      obtain ⟨eb, heb, rfl⟩ := hR.rE A hW e he
      exact ⟨hv, eb, heb, (edgeEl_iff (G A) ht hs heb).mp ⟨he, h1, h2⟩⟩
  | some y =>
    have hy : y ∈ (Pattern.bwd (some y)).fv := by simp [Pattern.fv]
    refine ((Dec.allVal id).and' (dec_edge hR (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl)
      (fun i => Sum.inr (⟨y, hy⟩, i)))).congr ?_
    intro A _ _ _ _ hW w
    have hF := hR.wf A hW
    change (AllVal w ∧ EdgeEl (G A) (tv w) (sv w) (mv w ⟨y, hy⟩)) ↔ PatRel G k _ A w
    simp only [PatRel, Pattern.sem, Set.mem_ofPred_eq, Prod.mk.injEq]
    have hs : AllVal w → AllVal (sv w) := fun hv i => hv _
    have ht : AllVal w → AllVal (tv w) := fun hv i => hv _
    have hm : AllVal w → AllVal (mv w ⟨y, hy⟩) := fun hv i => hv _
    constructor
    · rintro ⟨hv, hE⟩
      obtain ⟨h1, h2, h3⟩ := (edgeEl_iff (G A) (ht hv) (hs hv) (hm hv)).mpr hE
      refine ⟨hv, Assignment.bindOpt (some y) (vals (mv w ⟨y, hy⟩)),
        ⟨_, _, _, h1, h2, h3, rfl, rfl, rfl⟩, fun z => ?_⟩
      by_cases hz : z = y
      · subst hz; simp [Assignment.bindOpt, hy]
      · simp [Assignment.bindOpt, hz, Pattern.fv]
    · rintro ⟨hv, μ, ⟨e, n₁, n₂, he, h1, h2, rfl, rfl, h3⟩, hM⟩
      have := hM y
      rw [h3] at this
      simp only [Assignment.bindOpt, ite_true, dif_pos hy, Option.some.injEq] at this
      subst this
      exact ⟨hv, (edgeEl_iff (G A) (ht hv) (hs hv) (hm hv)).mp ⟨he, h1, h2⟩⟩

/-- Parameters of the left factor of a concatenation. -/
def concatL (a b : Pattern) : PV k a → PV k (.concat a b) ⊕ Fin k
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (Sum.inl i))
  | Sum.inl (Sum.inr i) => Sum.inr i
  | Sum.inr (x, i) => Sum.inl (Sum.inr (⟨x.1, Finset.mem_union_left _ x.2⟩, i))

/-- Parameters of the right factor of a concatenation. -/
def concatR (a b : Pattern) : PV k b → PV k (.concat a b) ⊕ Fin k
  | Sum.inl (Sum.inl i) => Sum.inr i
  | Sum.inl (Sum.inr i) => Sum.inl (Sum.inl (Sum.inr i))
  | Sum.inr (x, i) => Sum.inl (Sum.inr (⟨x.1, Finset.mem_union_right _ x.2⟩, i))

theorem pat_concat (a b : Pattern) (hwf : (Pattern.concat a b).WF)
    (iha : DecW W (PV k a) (PatRel G k a)) (ihb : DecW W (PV k b) (PatRel G k b)) :
    DecW W (PV k (.concat a b)) (PatRel G k (.concat a b)) := by
  refine ((Dec.allVal id).and' (DecW.ex (κ := Fin k)
    ((iha.relabel (concatL a b)).and' (ihb.relabel (concatR a b))))).congr ?_
  intro A _ _ _ _ hW w
  have hF := hR.wf A hW
  change (AllVal w ∧ ∃ u : Fin k → A, PatRel G k a A (Sum.elim w u ∘ concatL a b) ∧
    PatRel G k b A (Sum.elim w u ∘ concatR a b)) ↔ PatRel G k _ A w
  have hsa : ∀ u : Fin k → A, sv (Sum.elim w u ∘ concatL a b) = sv w := fun u => rfl
  have hta : ∀ u : Fin k → A, tv (Sum.elim w u ∘ concatL a b) = u := fun u => rfl
  have hma : ∀ (u : Fin k → A) x, mv (Sum.elim w u ∘ concatL a b) x =
      mv w ⟨x.1, Finset.mem_union_left _ x.2⟩ := fun u x => rfl
  have hsb : ∀ u : Fin k → A, sv (Sum.elim w u ∘ concatR a b) = u := fun u => rfl
  have htb : ∀ u : Fin k → A, tv (Sum.elim w u ∘ concatR a b) = tv w := fun u => rfl
  have hmb : ∀ (u : Fin k → A) x, mv (Sum.elim w u ∘ concatR a b) x =
      mv w ⟨x.1, Finset.mem_union_right _ x.2⟩ := fun u x => rfl
  simp only [PatRel, hsa, hta, hma, hsb, htb, hmb]
  constructor
  · rintro ⟨hv, u, ⟨hva, μ₁, h1, M1⟩, ⟨hvb, μ₂, h2, M2⟩⟩
    simp only [Match, hma, hmb] at M1 M2
    refine ⟨hv, Assignment.join μ₁ μ₂, ⟨_, _, _, μ₁, μ₂, h1, h2, ?_, rfl⟩, fun x => ?_⟩
    · intro x l₁ l₂ e1 e2
      rw [M1 x] at e1
      rw [M2 x] at e2
      split_ifs at e1 e2 with hx1 hx2
      simp only [Option.some.injEq] at e1 e2
      rw [← e1, ← e2]
    · simp only [Assignment.join]
      rw [M1 x, M2 x]
      by_cases hx1 : x ∈ a.fv
      · have hx : x ∈ (Pattern.concat a b).fv := Finset.mem_union_left _ hx1
        simp [hx1, hx]
      · by_cases hx2 : x ∈ b.fv
        · have hx : x ∈ (Pattern.concat a b).fv := Finset.mem_union_right _ hx2
          simp [hx1, hx2, hx]
        · have hx : x ∉ (Pattern.concat a b).fv := by
            simp [Pattern.fv, hx1, hx2]
          simp [hx1, hx2, hx]
  · rintro ⟨hv, μ, ⟨s₁, n, t₂, μ₁, μ₂, h1, h2, hc, he⟩, M⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨u, hu, rfl⟩ := hR.rN A hW n (sem_props _ a h1).1.2
    have hvu : ∀ f : PV k a → PV k (.concat a b) ⊕ Fin k, AllVal (Sum.elim w u ∘ f) := by
      intro f i
      rcases h : f i with j | j
      · simp only [Function.comp_apply, h, Sum.elim_inl]; exact hv j
      · simp only [Function.comp_apply, h, Sum.elim_inr]; exact hu j
    have hvu' : ∀ f : PV k b → PV k (.concat a b) ⊕ Fin k, AllVal (Sum.elim w u ∘ f) := by
      intro f i
      rcases h : f i with j | j
      · simp only [Function.comp_apply, h, Sum.elim_inl]; exact hv j
      · simp only [Function.comp_apply, h, Sum.elim_inr]; exact hu j
    have hd1 := sem_dom _ a hwf.1 h1
    have hd2 := sem_dom _ b hwf.2 h2
    refine ⟨hv, u, ⟨hvu _, μ₁, h1, fun x => ?_⟩, ⟨hvu' _, μ₂, h2, fun x => ?_⟩⟩
    all_goals simp only [hma, hmb]
    · have hMx := M x
      simp only [Assignment.join] at hMx
      by_cases hx : x ∈ a.fv
      · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hd1 x).mpr hx)
        rw [hl] at hMx
        have hx' : x ∈ (Pattern.concat a b).fv := Finset.mem_union_left _ hx
        simp only [hx', dite_true] at hMx
        simp [hx, hl, hMx]
      · have : μ₁ x = none := by
          rw [← Option.not_isSome_iff_eq_none, hd1 x]; exact hx
        simp [hx, this]
    · have hMx := M x
      simp only [Assignment.join] at hMx
      by_cases hx : x ∈ b.fv
      · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hd2 x).mpr hx)
        have hx' : x ∈ (Pattern.concat a b).fv := Finset.mem_union_right _ hx
        simp only [hx', dite_true] at hMx
        rcases h1x : μ₁ x with _ | l₁
        · rw [h1x, hl] at hMx
          simp [hx, hl, hMx]
        · rw [h1x] at hMx
          have := hc x l₁ l h1x hl
          subst this
          simp [hx, hl, hMx]
      · have : μ₂ x = none := by
          rw [← Option.not_isSome_iff_eq_none, hd2 x]; exact hx
        simp [hx, this]

theorem pat_alt (a b : Pattern) (hwf : (Pattern.alt a b).WF)
    (iha : DecW W (PV k a) (PatRel G k a)) (ihb : DecW W (PV k b) (PatRel G k b)) :
    DecW W (PV k (.alt a b)) (PatRel G k (.alt a b)) := by
  have hab : b.fv = a.fv := hwf.2.2.symm
  let f : PV k b → PV k (.alt a b) := Sum.map id fun p => (⟨p.1.1, hab ▸ p.1.2⟩, p.2)
  refine (iha.or' (ihb.relabel f)).congr ?_
  intro A _ _ _ _ hW w
  change (PatRel G k a A w ∨ PatRel G k b A (w ∘ f)) ↔ PatRel G k (.alt a b) A w
  have hvf : AllVal w → AllVal (w ∘ f) := fun hv i => hv _
  have hsf : sv (w ∘ f) = sv w := rfl
  have htf : tv (w ∘ f) = tv w := rfl
  have hmf : ∀ x, mv (w ∘ f) x = mv w ⟨x.1, hab ▸ x.2⟩ := fun x => rfl
  simp only [PatRel, hsf, htf, hmf, Match, Pattern.sem, Set.mem_union]
  have hfv : ∀ x, x ∈ b.fv ↔ x ∈ (Pattern.alt a b).fv := fun x => by
    rw [hab]; rfl
  constructor
  · rintro (⟨hv, μ, h, M⟩ | ⟨hv, μ, h, M⟩)
    · exact ⟨hv, μ, Or.inl h, M⟩
    · refine ⟨fun i => ?_, μ, Or.inr h, fun x => ?_⟩
      · rcases i with i | ⟨x, i⟩
        · exact hv (Sum.inl i)
        · exact hv (Sum.inr (⟨x.1, (hfv x.1).mpr x.2⟩, i))
      · rw [M x]
        by_cases hx : x ∈ b.fv
        · simp [hx, (hfv x).mp hx] <;> rfl
        · simp [hx, mt (hfv x).mpr hx]
  · rintro ⟨hv, μ, h | h, M⟩
    · exact Or.inl ⟨hv, μ, h, M⟩
    · refine Or.inr ⟨hvf hv, μ, h, fun x => ?_⟩
      rw [M x]
      by_cases hx : x ∈ b.fv
      · simp [hx, (hfv x).mp hx] <;> rfl
      · simp [hx, mt (hfv x).mpr hx]

omit hR in
variable (G) in
/-- The element-level translation of a condition (`θ^FO` in the paper). -/
def CondEl (k : ℕ) (ψ : Pattern) : Cond → SRel L0 (PV k ψ)
  | .propEq x c x' c' => fun A _ _ w =>
      if h : x ∈ ψ.fv ∧ x' ∈ ψ.fv then
        ∃ u : Fin 3 → A, ValIs c (u 0) ∧ ValIs c' (u 1) ∧ IsVal (u 2) ∧
          InSet (G A).prop (Fin.append (mv w ⟨x, h.1⟩) ![u 0, u 2]) ∧
          InSet (G A).prop (Fin.append (mv w ⟨x', h.2⟩) ![u 1, u 2])
      else False
  | .label l x => fun A _ _ w =>
      if h : x ∈ ψ.fv then
        ∃ u : Unit → A, ValIs l (u ()) ∧ InSet (G A).lab (Fin.append (mv w ⟨x, h⟩) ![u ()])
      else False
  | .or θ θ' => fun A i o w => CondEl k ψ θ A w ∨ CondEl k ψ θ' A w
  | .and θ θ' => fun A i o w => CondEl k ψ θ A w ∧ CondEl k ψ θ' A w
  | .not θ => fun A i o w => ¬ CondEl k ψ θ A w

omit hR [L0.Structure A] in
theorem comp_vec2 {β : Type} (f : β → A) (a b : β) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

omit hR [L0.Structure A] in
theorem comp_vec1 {β : Type} (f : β → A) (a : β) : f ∘ ![a] = ![f a] := by
  funext i; fin_cases i; rfl

omit hR in
theorem vals_cons2 {n : ℕ} (a : Fin n → A) (x y : A) :
    vals (Fin.append a ![x, y]) = vals a ++ [vlA x, vlA y] := by
  rw [vals_append]; simp [vals]

omit hR in
theorem vals_cons1 {n : ℕ} (a : Fin n → A) (x : A) :
    vals (Fin.append a ![x]) = vals a ++ [vlA x] := by
  rw [vals_append]; simp [vals]

omit hR in
theorem split_vals2 {n : ℕ} {l : List ℕ} {c v : ℕ} {b : Fin (n + 2) → A} (hb : AllVal b)
    (hl : l.length = n) (h : l ++ [c, v] = vals b) :
    ∃ u0 u2 : A, IsVal u0 ∧ IsVal u2 ∧ vlA u0 = c ∧ vlA u2 = v := by
  have h0 := congrArg (fun l => l[n]?) h
  have h1 := congrArg (fun l => l[n + 1]?) h
  simp only [List.getElem?_append_right (by omega : l.length ≤ n),
    List.getElem?_append_right (by omega : l.length ≤ n + 1), hl, Nat.sub_self,
    Nat.add_sub_cancel_left, vals, List.getElem?_ofFn] at h0 h1
  simp only [List.getElem?_cons_zero, show n < n + 2 by omega, dite_true, Option.some.injEq] at h0
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, show n + 1 < n + 2 by omega,
    dite_true, Option.some.injEq] at h1
  exact ⟨_, _, hb _, hb _, h0.symm, h1.symm⟩

omit hR in
theorem split_vals1 {n : ℕ} {l : List ℕ} {c : ℕ} {b : Fin (n + 1) → A} (hb : AllVal b)
    (hl : l.length = n) (h : l ++ [c] = vals b) : ∃ u0 : A, IsVal u0 ∧ vlA u0 = c := by
  have h0 := congrArg (fun l => l[n]?) h
  simp only [List.getElem?_append_right (by omega : l.length ≤ n), hl, Nat.sub_self,
    vals, List.getElem?_ofFn] at h0
  simp only [List.getElem?_cons_zero, show n < n + 1 by omega, dite_true, Option.some.injEq] at h0
  exact ⟨_, hb _, h0.symm⟩

theorem cond_iff (ψ : Pattern) {A : Type} [L0.Structure A] [LinearOrder A] [Finite A]
    (hW : W A) {w : PV k ψ → A} (hv : AllVal w) {μ : Assignment} (M : Match ψ μ (mv w)) :
    ∀ θ : Cond, θ.Sat (G A) μ ↔ CondEl G k ψ θ A w
  | .propEq x c x' c' => by
    have hF := hR.wf A hW
    simp only [Cond.Sat, CondEl, View.Prop]
    split_ifs with h
    · have hmx : AllVal (mv w ⟨x, h.1⟩) := fun i => hv _
      have hmx' : AllVal (mv w ⟨x', h.2⟩) := fun i => hv _
      rw [M x, M x', dif_pos h.1, dif_pos h.2]
      constructor
      · rintro ⟨a, a', v, ha, ha', hp, hp'⟩
        simp only [Option.some.injEq] at ha ha'
        subst ha ha'
        obtain ⟨b, hb, hbe⟩ := hR.rprop A hW _ hp
        obtain ⟨b', hb', hbe'⟩ := hR.rprop A hW _ hp'
        obtain ⟨u0, u2, h0, h2, e0, e2⟩ := split_vals2 hb (by simp) hbe
        obtain ⟨u1, u2', h1, h2', e1, e2'⟩ := split_vals2 hb' (by simp) hbe'
        have : u2' = u2 := vlA_inj hF h2' h2 (e2'.trans e2.symm)
        subst this
        refine ⟨![u0, u1, u2'], ⟨h0, e0⟩, ⟨h1, e1⟩, h2, ⟨allVal_append hmx ?_, ?_⟩,
          ⟨allVal_append hmx' ?_, ?_⟩⟩
        · intro i; fin_cases i <;> simp [h0, h2]
        · change vals (Fin.append (mv w ⟨x, h.1⟩) ![u0, u2']) ∈ _
          rw [vals_cons2, e0, e2]; exact hp
        · intro i; fin_cases i <;> simp [h1, h2]
        · change vals (Fin.append (mv w ⟨x', h.2⟩) ![u1, u2']) ∈ _
          rw [vals_cons2, e1, e2']; exact hp'
      · rintro ⟨u, ⟨h0, e0⟩, ⟨h1, e1⟩, h2, ⟨-, hp⟩, ⟨-, hp'⟩⟩
        rw [vals_cons2, e0] at hp
        rw [vals_cons2, e1] at hp'
        exact ⟨_, _, vlA (u 2), rfl, rfl, hp, hp'⟩
    · constructor
      · rintro ⟨a, a', v, ha, ha', -⟩
        apply h
        rw [M x] at ha
        rw [M x'] at ha'
        constructor
        · by_contra hx; simp [hx] at ha
        · by_contra hx; simp [hx] at ha'
      · exact False.elim
  | .label l x => by
    have hF := hR.wf A hW
    simp only [Cond.Sat, CondEl, View.Lab]
    split_ifs with h
    · have hmx : AllVal (mv w ⟨x, h⟩) := fun i => hv _
      rw [M x, dif_pos h]
      constructor
      · rintro ⟨a, ha, hl⟩
        simp only [Option.some.injEq] at ha
        subst ha
        obtain ⟨b, hb, hbe⟩ := hR.rlab A hW _ hl
        obtain ⟨u0, h0, e0⟩ := split_vals1 hb (by simp) hbe
        refine ⟨fun _ => u0, ⟨h0, e0⟩, allVal_append hmx ?_, ?_⟩
        · intro i; fin_cases i; simp [h0]
        · rw [vals_cons1, e0]; exact hl
      · rintro ⟨u, ⟨h0, e0⟩, -, hl⟩
        rw [vals_cons1, e0] at hl
        exact ⟨_, rfl, hl⟩
    · constructor
      · rintro ⟨a, ha, -⟩
        rw [M x] at ha
        simp [h] at ha
      · exact False.elim
  | .or θ θ' => by
    simp only [Cond.Sat, CondEl]
    rw [cond_iff ψ hW hv M θ, cond_iff ψ hW hv M θ']
  | .and θ θ' => by
    simp only [Cond.Sat, CondEl]
    rw [cond_iff ψ hW hv M θ, cond_iff ψ hW hv M θ']
  | .not θ => by
    simp only [Cond.Sat, CondEl]
    rw [cond_iff ψ hW hv M θ]

theorem dec_cond (ψ : Pattern) : ∀ θ : Cond, DecW W (PV k ψ) (CondEl G k ψ θ)
  | .propEq x c x' c' => by
    by_cases h : x ∈ ψ.fv ∧ x' ∈ ψ.fv
    · have hWF : ∀ (A : Type) [L0.Structure A], W A → WF A := fun A _ hW => hR.wf A hW
      refine (DecW.ex (κ := Fin 3) (((Dec.valIs c (Sum.inr 0)).mono hWF).and'
        (((Dec.valIs c' (Sum.inr 1)).mono hWF).and' ((Dec.isVal (Sum.inr 2)).and'
        ((hR.dprop.relabel (Fin.append (fun i => Sum.inl (Sum.inr (⟨x, h.1⟩, i)))
            ![Sum.inr 0, Sum.inr 2])).and'
          (hR.dprop.relabel (Fin.append (fun i => Sum.inl (Sum.inr (⟨x', h.2⟩, i)))
            ![Sum.inr 1, Sum.inr 2]))))))).congr ?_
      intro A _ _ _ _ hW w
      simp only [CondEl, dif_pos h, ← comp_append, comp_vec2]
      rfl
    · refine (DecW.const False).congr ?_
      intro A _ _ _ _ hW w
      simp only [CondEl, dif_neg h]
  | .label l x => by
    by_cases h : x ∈ ψ.fv
    · have hWF : ∀ (A : Type) [L0.Structure A], W A → WF A := fun A _ hW => hR.wf A hW
      refine (DecW.ex (κ := Unit) (((Dec.valIs l (Sum.inr ())).mono hWF).and'
        (hR.dlab.relabel (Fin.append (fun i => Sum.inl (Sum.inr (⟨x, h⟩, i)))
            ![Sum.inr ()])))).congr ?_
      intro A _ _ _ _ hW w
      simp only [CondEl, dif_pos h, ← comp_append, comp_vec1]
      rfl
    · refine (DecW.const False).congr ?_
      intro A _ _ _ _ hW w
      simp only [CondEl, dif_neg h]
  | .or θ θ' => ((dec_cond ψ θ).or' (dec_cond ψ θ')).congr fun _ _ _ _ _ _ _ => Iff.rfl
  | .and θ θ' => ((dec_cond ψ θ).and' (dec_cond ψ θ')).congr fun _ _ _ _ _ _ _ => Iff.rfl
  | .not θ => (dec_cond ψ θ).not'.congr fun _ _ _ _ _ _ _ => Iff.rfl

theorem pat_filter (ψ : Pattern) (θ : Cond) (ih : DecW W (PV k ψ) (PatRel G k ψ)) :
    DecW W (PV k (.filter ψ θ)) (PatRel G k (.filter ψ θ)) := by
  refine (ih.and' (dec_cond hR ψ θ)).congr ?_
  intro A _ _ _ _ hW w
  change (PatRel G k ψ A w ∧ CondEl G k ψ θ A w) ↔ PatRel G k (.filter ψ θ) A w
  simp only [PatRel, Pattern.sem, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hv, μ, h, M⟩, hc⟩
    exact ⟨hv, μ, ⟨h, (cond_iff hR ψ hW hv M θ).mpr hc⟩, M⟩
  · rintro ⟨hv, μ, ⟨h, hs⟩, M⟩
    exact ⟨⟨hv, μ, h, M⟩, (cond_iff hR ψ hW hv M θ).mp hs⟩

/-! #### Repetition -/

/-- A chain of `i + 1` steps. -/
def chainR {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => R x y
  | i + 1, x, y => ∃ u, R x u ∧ chainR R i u y

omit hR [L0.Structure A] in
theorem chain_iff (S : Set (List ℕ × List ℕ × Assignment)) :
    ∀ i s t, Chain S i s t ↔ chainR (fun s t => ∃ μ, (s, t, μ) ∈ S) i s t
  | 0, s, t => Iff.rfl
  | i + 1, s, t => by
    simp only [Chain, chainR]
    constructor
    · rintro ⟨u, μ, h, hc⟩; exact ⟨u, ⟨μ, h⟩, (chain_iff S i u t).mp hc⟩
    · rintro ⟨u, ⟨μ, h⟩, hc⟩; exact ⟨u, μ, h, (chain_iff S i u t).mpr hc⟩

omit hR [L0.Structure A] in
theorem chainR_snoc {X : Type} {R : X → X → Prop} :
    ∀ {i x y z}, chainR R i x y → R y z → chainR R (i + 1) x z
  | 0, x, y, z, h, h' => ⟨y, h, h'⟩
  | i + 1, x, y, z, ⟨u, h1, h2⟩, h' => ⟨u, h1, chainR_snoc h2 h'⟩

omit hR [L0.Structure A] in
theorem chainR_rtg {X : Type} {R : X → X → Prop} :
    ∀ {i x y}, chainR R i x y → Relation.ReflTransGen R x y
  | 0, x, y, h => Relation.ReflTransGen.single h
  | i + 1, x, y, ⟨u, h1, h2⟩ => Relation.ReflTransGen.head h1 (chainR_rtg h2)

omit hR [L0.Structure A] in
theorem chainR_ge_iff {X : Type} (R : X → X → Prop) (j : ℕ) (x y : X) :
    (∃ i, j ≤ i ∧ chainR R i x y) ↔ ∃ u, chainR R j x u ∧ Relation.ReflTransGen R u y := by
  constructor
  · rintro ⟨i, hi, h⟩
    induction j generalizing i x with
    | zero =>
      cases i with
      | zero => exact ⟨y, h, Relation.ReflTransGen.refl⟩
      | succ i =>
        obtain ⟨u, h1, h2⟩ := h
        exact ⟨u, h1, chainR_rtg h2⟩
    | succ j ih =>
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨u, h1, h2⟩ := h
        obtain ⟨u', h3, h4⟩ := ih (x := u) i (by omega) h2
        exact ⟨u', ⟨u, h1, h3⟩, h4⟩
  · rintro ⟨u, h1, h2⟩
    induction h2 with
    | refl => exact ⟨j, le_rfl, h1⟩
    | tail _ hbc ih =>
      obtain ⟨i, hi, h⟩ := ih
      exact ⟨i + 1, by omega, chainR_snoc h hbc⟩

omit hR in
variable (G) in
/-- The element-level step of a repetition: some match of the body. -/
def StepEl (ψ : Pattern) (A : Type) [L0.Structure A] [LinearOrder A] (x y : Fin k → A) : Prop :=
  ∃ m : ψ.fv × Fin k → A, PatRel G k ψ A (Sum.elim (Sum.elim x y) m)

theorem step_iff (ψ : Pattern) (hwf : ψ.WF) {A : Type} [L0.Structure A] [LinearOrder A]
    [Finite A] (hW : W A) {x y : Fin k → A} (hx : AllVal x) (hy : AllVal y) :
    (∃ μ, (vals x, vals y, μ) ∈ ψ.sem (G A)) ↔ StepEl G ψ A x y := by
  constructor
  · rintro ⟨μ, h⟩
    have hd := sem_dom _ ψ hwf h
    have hv : ∀ z : ψ.fv, ∃ a : Fin k → A, AllVal a ∧ μ z = some (vals a) := by
      intro z
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hd z).mpr z.2)
      rcases (sem_props _ ψ h).2 z l hl with h' | h'
      · obtain ⟨a, ha, rfl⟩ := hR.rN A hW l h'; exact ⟨a, ha, hl⟩
      · obtain ⟨a, ha, rfl⟩ := hR.rE A hW l h'; exact ⟨a, ha, hl⟩
    choose m hm hme using hv
    refine ⟨fun p => m p.1 p.2, ?_, μ, h, fun z => ?_⟩
    · rintro ((i | i) | ⟨z, i⟩)
      · exact hx i
      · exact hy i
      · exact hm z i
    · by_cases hz : z ∈ ψ.fv
      · rw [dif_pos hz, hme ⟨z, hz⟩]; rfl
      · rw [dif_neg hz]
        rw [← Option.not_isSome_iff_eq_none, hd z]; exact hz
  · rintro ⟨m, -, μ, h, -⟩
    exact ⟨μ, h⟩

theorem chain_el_iff (ψ : Pattern) (hwf : ψ.WF) {A : Type} [L0.Structure A] [LinearOrder A]
    [Finite A] (hW : W A) : ∀ (i : ℕ) {x y : Fin k → A}, AllVal x → AllVal y →
    (chainR (fun s t => ∃ μ, (s, t, μ) ∈ ψ.sem (G A)) i (vals x) (vals y) ↔
      chainR (StepEl G ψ A) i x y)
  | 0, x, y, hx, hy => step_iff hR ψ hwf hW hx hy
  | i + 1, x, y, hx, hy => by
    simp only [chainR]
    constructor
    · rintro ⟨u, ⟨μ, h⟩, hc⟩
      obtain ⟨ub, hub, rfl⟩ := hR.rN A hW u (sem_props _ ψ h).1.2
      exact ⟨ub, (step_iff hR ψ hwf hW hx hub).mp ⟨μ, h⟩,
        (chain_el_iff ψ hwf hW i hub hy).mp hc⟩
    · rintro ⟨ub, hs, hc⟩
      have hub : AllVal ub := fun j => hs.choose_spec.1 (Sum.inl (Sum.inr j))
      exact ⟨vals ub, (step_iff hR ψ hwf hW hx hub).mpr hs, (chain_el_iff ψ hwf hW i hub hy).mpr hc⟩

omit hR in
variable (G) in
/-- The element-level `i`-th power. -/
def PowEl (ψ : Pattern) (A : Type) [L0.Structure A] [LinearOrder A] : ℕ → (Fin k → A) →
    (Fin k → A) → Prop
  | 0, x, y => InSet (G A).N x ∧ x = y
  | i + 1, x, y => chainR (StepEl G ψ A) i x y

theorem pow_el_iff (ψ : Pattern) (hwf : ψ.WF) {A : Type} [L0.Structure A] [LinearOrder A]
    [Finite A] (hW : W A) (i : ℕ) {x y : Fin k → A} (hx : AllVal x) (hy : AllVal y)
    (μ : Assignment) :
    (vals x, vals y, μ) ∈ power (G A).N (ψ.sem (G A)) i ↔
      μ = Assignment.empty ∧ PowEl G ψ A i x y := by
  have hF := hR.wf A hW
  cases i with
  | zero =>
    simp only [power, Set.mem_ofPred_eq, Prod.mk.injEq, PowEl]
    constructor
    · rintro ⟨n, hn, h1, h2, rfl⟩
      exact ⟨rfl, ⟨hx, h1 ▸ hn⟩, (vals_eq_iff hF hx hy).mp (h1.trans h2.symm)⟩
    · rintro ⟨rfl, ⟨-, hn⟩, rfl⟩
      exact ⟨_, hn, rfl, rfl, rfl⟩
  | succ i =>
    simp only [power, Set.mem_ofPred_eq, Prod.mk.injEq, PowEl, chain_iff]
    constructor
    · rintro ⟨s, t, hc, rfl, rfl, rfl⟩
      exact ⟨rfl, (chain_el_iff hR ψ hwf hW i hx hy).mp hc⟩
    · rintro ⟨rfl, hc⟩
      exact ⟨_, _, (chain_el_iff hR ψ hwf hW i hx hy).mpr hc, rfl, rfl, rfl⟩

theorem dec_chain (ψ : Pattern) (ih : DecW W (PV k ψ) (PatRel G k ψ)) :
    ∀ (i : ℕ) {β : Type} [Finite β] (f g : Fin k → β),
      DecW W β (fun A _ _ v => chainR (StepEl G ψ A) i (v ∘ f) (v ∘ g))
  | 0, β, _, f, g => (DecW.ex (κ := ψ.fv × Fin k) ih).relabel (Sum.elim f g) |>.congr
      fun A _ _ _ _ _ v => by
        simp only [chainR, StepEl]
        refine exists_congr fun m => iff_of_eq (congrArg _ (funext fun p => ?_))
        rcases p with (p | p) | p <;> rfl
  | i + 1, β, _, f, g => by
    have h1 := (DecW.ex (κ := ψ.fv × Fin k) ih).relabel (Sum.elim (Sum.inl ∘ f) Sum.inr :
      Fin k ⊕ Fin k → β ⊕ Fin k)
    have h2 := dec_chain ψ ih i (β := β ⊕ Fin k) Sum.inr (Sum.inl ∘ g)
    refine (DecW.ex (κ := Fin k) (h1.and' h2)).congr ?_
    intro A _ _ _ _ _ v
    simp only [chainR, StepEl]
    refine exists_congr fun u => and_congr (exists_congr fun m => iff_of_eq
      (congrArg _ (funext fun p => ?_))) Iff.rfl
    rcases p with (p | p) | p <;> rfl

theorem dec_pow (ψ : Pattern) (ih : DecW W (PV k ψ) (PatRel G k ψ)) (i : ℕ) {β : Type}
    [Finite β] (f g : Fin k → β) :
    DecW W β (fun A _ _ v => PowEl G ψ A i (v ∘ f) (v ∘ g)) := by
  cases i with
  | zero =>
    refine ((hR.dN.relabel f).and' (DecW.eqs f g)).congr ?_
    intro A _ _ _ _ _ v
    simp only [PowEl, funext_iff, Function.comp_apply]
  | succ i => exact dec_chain hR ψ ih i f g

theorem dec_rtg (ψ : Pattern) (ih : DecW W (PV k ψ) (PatRel G k ψ)) {β : Type} [Finite β]
    (f g : Fin k → β) :
    DecW W β (fun A _ _ v => Relation.ReflTransGen (StepEl G ψ A) (v ∘ f) (v ∘ g)) := by
  have h1 : DecW W ((Fin k ⊕ Fin k) ⊕ Empty) (fun A _ _ v =>
      StepEl G ψ A (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) :=
    ((DecW.ex (κ := ψ.fv × Fin k) ih).relabel Sum.inl).congr fun A _ _ _ _ _ v => by
      simp only [StepEl]
      refine exists_congr fun m => iff_of_eq (congrArg _ (funext fun p => ?_))
      rcases p with (p | p) | p <;> rfl
  refine ((DecW.reach h1).relabel (Sum.elim (Sum.elim f g) Empty.elim)).congr ?_
  intro A _ _ _ _ _ v
  rfl

theorem pat_rep (ψ : Pattern) (n : ℕ) (m : Option ℕ) (hwf : (Pattern.rep ψ n m).WF)
    (ih : DecW W (PV k ψ) (PatRel G k ψ)) :
    DecW W (PV k (.rep ψ n m)) (PatRel G k (.rep ψ n m)) := by
  have hwf' : ψ.WF := hwf.1
  have key : ∀ (A : Type) [L0.Structure A] [LinearOrder A] [Finite A], W A →
      ∀ w : PV k (.rep ψ n m) → A, PatRel G k (.rep ψ n m) A w ↔
        AllVal w ∧ ∃ i, n ≤ i ∧ (∀ m', m = some m' → i ≤ m') ∧ PowEl G ψ A i (sv w) (tv w) := by
    intro A _ _ _ hW w
    simp only [PatRel, Pattern.sem, Set.mem_ofPred_eq]
    refine and_congr_right fun hv => ?_
    have hs : AllVal (sv w) := fun i => hv _
    have ht : AllVal (tv w) := fun i => hv _
    constructor
    · rintro ⟨μ, ⟨i, h1, h2, h⟩, -⟩
      exact ⟨i, h1, h2, ((pow_el_iff hR ψ hwf' hW i hs ht μ).mp h).2⟩
    · rintro ⟨i, h1, h2, h⟩
      refine ⟨Assignment.empty, ⟨i, h1, h2, (pow_el_iff hR ψ hwf' hW i hs ht _).mpr ⟨rfl, h⟩⟩,
        fun x => ?_⟩
      simp [Assignment.empty, Pattern.fv]
  cases m with
  | some m' =>
    refine ((Dec.allVal id).and' (DecW.listAny (List.range' n (m' + 1 - n)) fun i _ =>
      dec_pow hR ψ ih i (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr))).congr ?_
    intro A _ _ _ _ hW w
    rw [key A hW w]
    refine and_congr Iff.rfl ⟨fun ⟨i, hi, h⟩ => ?_, fun ⟨i, h1, h2, h⟩ => ?_⟩
    · rw [List.mem_range'_1] at hi
      exact ⟨i, hi.1, fun m'' hm => by cases hm; omega, h⟩
    · exact ⟨i, List.mem_range'_1.mpr ⟨h1, by have := h2 m' rfl; omega⟩, h⟩
  | none =>
    have hc : DecW W (PV k (.rep ψ n none)) (fun A _ _ w => ∃ u : Fin k → A,
        chainR (StepEl G ψ A) (n - 1) (sv w) u ∧ Relation.ReflTransGen (StepEl G ψ A) u (tv w)) :=
      DecW.ex (κ := Fin k) ((dec_chain hR ψ ih (n - 1) (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr).and'
        (dec_rtg hR ψ ih Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)))
    refine ((Dec.allVal id).and' (((DecW.const (n = 0)).and'
      (dec_pow hR ψ ih 0 (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr))).or' hc)).congr ?_
    intro A _ _ _ _ hW w
    rw [key A hW w]
    refine and_congr Iff.rfl ?_
    change ((n = 0 ∧ PowEl G ψ A 0 (sv w) (tv w)) ∨ ∃ u, chainR (StepEl G ψ A) (n - 1) (sv w) u ∧
      Relation.ReflTransGen (StepEl G ψ A) u (tv w)) ↔ _
    rw [← chainR_ge_iff]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨0, le_rfl, by simp, h⟩
      · exact ⟨i + 1, by omega, by simp, h⟩
    · rintro ⟨i, hi, -, h⟩
      cases i with
      | zero => exact Or.inl ⟨by omega, h⟩
      | succ i => exact Or.inr ⟨i, by omega, h⟩

/-- **Lemma 9.3**: the matches of a well-formed pattern are decided. -/
theorem pat_dec : ∀ ψ : Pattern, ψ.WF → DecW W (PV k ψ) (PatRel G k ψ)
  | .node x, _ => pat_node hR x
  | .fwd x, _ => pat_fwd hR x
  | .bwd x, _ => pat_bwd hR x
  | .concat a b, h => pat_concat hR a b h (pat_dec a h.1) (pat_dec b h.2)
  | .alt a b, h => pat_alt hR a b h (pat_dec a h.1) (pat_dec b h.2.1)
  | .filter ψ θ, h => pat_filter hR ψ θ (pat_dec ψ h)
  | .rep ψ n m, h => pat_rep hR ψ n m h (pat_dec ψ h.1)

/-! #### Output -/

omit hR in
variable (G) in
/-- The element-level output items. -/
def ItemsEl (ψ : Pattern) (A : Type) [L0.Structure A] [LinearOrder A] :
    (Ω : List OutItem) → (ψ.fv → Fin k → A) → (Fin (wsum k Ω) → A) → Prop
  | [], _, _ => True
  | .var x :: Ω, m, u =>
      (if h : x ∈ ψ.fv then ∀ i : Fin k, u (Fin.castAdd (wsum k Ω) i) = m ⟨x, h⟩ i else False) ∧
        ItemsEl ψ A Ω m (fun j => u (Fin.natAdd k j))
  | .prop x c :: Ω, m, u =>
      (if h : x ∈ ψ.fv then ∃ c₀ : A, ValIs c c₀ ∧
          InSet (G A).prop (Fin.append (m ⟨x, h⟩) ![c₀, u (Fin.castAdd (wsum k Ω) (0 : Fin 1))])
        else False) ∧
        ItemsEl ψ A Ω m (fun j => u (Fin.natAdd 1 j))

omit hR in
theorem vals_split {n m : ℕ} (u : Fin (n + m) → A) :
    vals u = vals (fun i => u (Fin.castAdd m i)) ++ vals (fun j => u (Fin.natAdd n j)) := by
  rw [← vals_append]
  congr 1
  exact (Fin.append_castAdd_natAdd).symm

theorem items_iff (ψ : Pattern) {A : Type} [L0.Structure A] [LinearOrder A] [Finite A]
    (hW : W A) {μ : Assignment} {m : ψ.fv → Fin k → A} (hm : ∀ x, AllVal (m x))
    (M : Match ψ μ m) : ∀ (Ω : List OutItem) (u : Fin (wsum k Ω) → A), AllVal u →
    ((∃ vs, List.Forall₂ (OutItem.Val (G A) μ) Ω vs ∧ vals u = vs.flatten) ↔
      ItemsEl G ψ A Ω m u)
  | [], u, hu => by
    simp only [ItemsEl, iff_true]
    exact ⟨[], List.Forall₂.nil, by simp [vals, wsum]⟩
  | .var x :: Ω, u, hu => by
    have hF := hR.wf A hW
    have hu1 : AllVal (fun i => u (Fin.castAdd (wsum k Ω) i)) := fun i => hu _
    have hu2 : AllVal (fun j => u (Fin.natAdd k j)) := fun i => hu _
    have ih := items_iff ψ hW hm M Ω _ hu2
    have hsplit : vals u = vals (fun i => u (Fin.castAdd (wsum k Ω) i)) ++
        vals (fun j => u (Fin.natAdd k j)) := vals_split (n := k) u
    simp only [ItemsEl]
    constructor
    · rintro ⟨_ | ⟨l, vs⟩, h, he⟩
      · exact absurd h (by simp)
      rw [List.forall₂_cons] at h
      obtain ⟨hl, hvs⟩ := h
      simp only [OutItem.Val] at hl
      rw [M x] at hl
      split_ifs at hl ⊢ with hx
      · simp only [Option.some.injEq] at hl
        subst hl
        have he' := hsplit.symm.trans he
        rw [List.flatten_cons] at he'
        have := List.append_inj he' (by simp [OutItem.width])
        refine ⟨fun i => congrFun ((vals_eq_iff hF hu1 (hm _)).mp this.1) i,
          ih.mp ⟨vs, hvs, this.2⟩⟩
    · rintro ⟨h1, h2⟩
      split_ifs at h1 with hx
      obtain ⟨vs, hvs, he⟩ := ih.mpr h2
      refine ⟨vals (m ⟨x, hx⟩) :: vs, List.Forall₂.cons (by
        simp only [OutItem.Val]; rw [M x, dif_pos hx]) hvs, ?_⟩
      refine hsplit.trans ?_
      rw [he, List.flatten_cons]
      congr 2
      exact funext h1
  | .prop x c :: Ω, u, hu => by
    have hF := hR.wf A hW
    have hu2 : AllVal (fun j => u (Fin.natAdd 1 j)) := fun i => hu _
    have ih := items_iff ψ hW hm M Ω _ hu2
    have hsplit : vals u = vals (fun i => u (Fin.castAdd (wsum k Ω) i)) ++
        vals (fun j => u (Fin.natAdd 1 j)) := vals_split (n := 1) u
    have hu0 : vals (fun i => u (Fin.castAdd (wsum k Ω) i)) =
        [vlA (u (Fin.castAdd (wsum k Ω) (0 : Fin 1)))] := by
      change List.ofFn (n := 1) (fun i => vlA (u (Fin.castAdd (wsum k Ω) i))) = _
      simp [List.ofFn_succ]
    rw [hu0] at hsplit
    simp only [ItemsEl]
    constructor
    · rintro ⟨_ | ⟨l, vs⟩, h, he⟩
      · exact absurd h (by simp)
      rw [List.forall₂_cons] at h
      obtain ⟨⟨a, v, ha, hp, rfl⟩, hvs⟩ := h
      rw [M x] at ha
      split_ifs at ha ⊢ with hx
      · simp only [Option.some.injEq] at ha
        subst ha
        have he' := hsplit.symm.trans he
        simp only [List.flatten_cons, List.singleton_append, List.cons.injEq] at he'
        obtain ⟨b, hb, hbe⟩ := hR.rprop A hW _ hp
        obtain ⟨c₀, -, hc₀, -, e0, -⟩ := split_vals2 hb (by simp) hbe
        refine ⟨⟨c₀, ⟨hc₀, e0⟩, allVal_append (hm _) ?_, ?_⟩, ih.mp ⟨vs, hvs, he'.2⟩⟩
        · intro i
          fin_cases i
          · exact hc₀
          · exact hu _
        · rw [vals_cons2, e0, he'.1]; exact hp
    · rintro ⟨h1, h2⟩
      split_ifs at h1 with hx
      obtain ⟨c₀, ⟨-, e0⟩, -, hp⟩ := h1
      obtain ⟨vs, hvs, he⟩ := ih.mpr h2
      rw [vals_cons2, e0] at hp
      refine ⟨[vlA (u (Fin.castAdd (wsum k Ω) (0 : Fin 1)))] :: vs,
        List.Forall₂.cons ⟨vals (m ⟨x, hx⟩), _, by rw [M x, dif_pos hx], hp, rfl⟩ hvs, ?_⟩
      refine hsplit.trans ?_
      rw [he]
      rfl

theorem dec_items (ψ : Pattern) : ∀ Ω : List OutItem,
    DecW W (Fin (wsum k Ω) ⊕ (ψ.fv × Fin k))
      (fun A _ _ v => ItemsEl G ψ A Ω (fun x i => v (Sum.inr (x, i))) (v ∘ Sum.inl))
  | [] => (DecW.const True).congr fun _ _ _ _ _ _ _ => by simp [ItemsEl]
  | .var x :: Ω => by
    have ih := (dec_items ψ Ω).relabel (Sum.map (Fin.natAdd k) id :
      Fin (wsum k Ω) ⊕ (ψ.fv × Fin k) → Fin (wsum k (.var x :: Ω)) ⊕ (ψ.fv × Fin k))
    by_cases hx : x ∈ ψ.fv
    · refine ((DecW.eqs (fun i => Sum.inl (Fin.castAdd (wsum k Ω) i))
        (fun i => Sum.inr (⟨x, hx⟩, i))).and' ih).congr ?_
      intro A _ _ _ _ _ v
      simp only [ItemsEl, dif_pos hx]
      rfl
    · refine ((DecW.const False).and' ih).congr ?_
      intro A _ _ _ _ _ v
      simp only [ItemsEl, dif_neg hx]
      rfl
  | .prop x c :: Ω => by
    have ih := (dec_items ψ Ω).relabel (Sum.map (Fin.natAdd 1) id :
      Fin (wsum k Ω) ⊕ (ψ.fv × Fin k) → Fin (wsum k (.prop x c :: Ω)) ⊕ (ψ.fv × Fin k))
    by_cases hx : x ∈ ψ.fv
    · have hWF : ∀ (A : Type) [L0.Structure A], W A → WF A := fun A _ hW => hR.wf A hW
      refine ((DecW.ex (κ := Unit) (((Dec.valIs c (Sum.inr ())).mono hWF).and'
        (hR.dprop.relabel (Fin.append (fun i => Sum.inl (Sum.inr (⟨x, hx⟩, i)))
          ![Sum.inr (), Sum.inl (Sum.inl (Fin.castAdd (wsum k Ω) (0 : Fin 1)))])))).and' ih).congr ?_
      intro A _ _ _ _ _ v
      simp only [ItemsEl, dif_pos hx, ← comp_append, comp_vec2]
      constructor
      · rintro ⟨⟨u, h1, h2⟩, h3⟩; exact ⟨⟨u (), h1, h2⟩, h3⟩
      · rintro ⟨⟨c₀, h1, h2⟩, h3⟩; exact ⟨⟨fun _ => c₀, h1, h2⟩, h3⟩
    · refine ((DecW.const False).and' ih).congr ?_
      intro A _ _ _ _ _ v
      simp only [ItemsEl, dif_neg hx]
      rfl

theorem out_iff (ψ : Pattern) (hwf : ψ.WF) {A : Type} [L0.Structure A] [LinearOrder A]
    [Finite A] (hW : W A) (Ω : List OutItem) (u : Fin (wsum k Ω) → A) (hu : AllVal u) :
    vals u ∈ outSem (G A) ψ Ω ↔ ∃ w : PV k ψ → A, PatRel G k ψ A w ∧ ItemsEl G ψ A Ω (mv w) u := by
  constructor
  · rintro ⟨s, t, μ, h, vs, hvs, he⟩
    obtain ⟨⟨hs, ht⟩, hv⟩ := sem_props _ ψ h
    obtain ⟨sb, hsb, rfl⟩ := hR.rN A hW s hs
    obtain ⟨tb, htb, rfl⟩ := hR.rN A hW t ht
    have hd := sem_dom _ ψ hwf h
    have hvx : ∀ z : ψ.fv, ∃ a : Fin k → A, AllVal a ∧ μ z = some (vals a) := by
      intro z
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hd z).mpr z.2)
      rcases hv z l hl with h' | h'
      · obtain ⟨a, ha, rfl⟩ := hR.rN A hW l h'; exact ⟨a, ha, hl⟩
      · obtain ⟨a, ha, rfl⟩ := hR.rE A hW l h'; exact ⟨a, ha, hl⟩
    choose m hm hme using hvx
    have M : Match ψ μ m := fun z => by
      by_cases hz : z ∈ ψ.fv
      · rw [dif_pos hz, hme ⟨z, hz⟩]
      · rw [dif_neg hz, ← Option.not_isSome_iff_eq_none, hd z]; exact hz
    refine ⟨Sum.elim (Sum.elim sb tb) (fun p => m p.1 p.2), ⟨?_, μ, h, M⟩,
      (items_iff hR ψ hW hm M Ω u hu).mp ⟨vs, hvs, he⟩⟩
    rintro ((i | i) | ⟨z, i⟩)
    · exact hsb i
    · exact htb i
    · exact hm z i
  · rintro ⟨w, ⟨hv, μ, h, M⟩, hi⟩
    obtain ⟨vs, hvs, he⟩ := (items_iff hR ψ hW (fun x i => hv _) M Ω u hu).mpr hi
    exact ⟨_, _, μ, h, vs, hvs, he⟩

theorem dec_out (ψ : Pattern) (hwf : ψ.WF) (Ω : List OutItem) :
    DecW W (Fin (wsum k Ω)) (fun A _ _ u => AllVal u ∧ vals u ∈ outSem (G A) ψ Ω) := by
  have h1 := (pat_dec hR ψ hwf).relabel (Sum.inr : PV k ψ → Fin (wsum k Ω) ⊕ PV k ψ)
  have h2 := (dec_items hR ψ Ω).relabel (Sum.map id (fun p => Sum.inr p) :
    Fin (wsum k Ω) ⊕ (ψ.fv × Fin k) → Fin (wsum k Ω) ⊕ PV k ψ)
  refine ((Dec.allVal id).and' (DecW.ex (κ := PV k ψ) (h1.and' h2))).congr ?_
  intro A _ _ _ _ hW u
  change (AllVal u ∧ ∃ w : PV k ψ → A, PatRel G k ψ A w ∧ ItemsEl G ψ A Ω (mv w) u) ↔ _
  exact and_congr_right fun hu => (out_iff hR ψ hwf hW Ω u hu).symm

end Cases

end PGQ
