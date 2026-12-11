import DescriptiveComplexity.TransitiveClosureDecideFormula
import DescriptiveComplexity.TransitiveClosureFlatten
import DescriptiveComplexity.TransitiveClosureDecideReach
import DescriptiveComplexity.TransitiveClosureSentenceDecide
import DescriptiveComplexity.ImmermanSzelepcsenyi

/-!
# Relations decided by walks

A shallow embedding of FO(TC) with nesting: a relation (given semantically, for every
structure) is `DecR` when some `Decider` decides it on all finite nonempty ordered
structures. We prove closure under the connectives, quantifiers over finite tuples, and
reflexive-transitive closure, using only the public interface of the library.
-/

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity

variable {L : Language.{0, 0}}

/-- A relation on every ordered structure, with parameters `β`. -/
abbrev SRel (L : Language.{0, 0}) (β : Type) : Type 1 :=
  ∀ (A : Type) [L.Structure A] [LinearOrder A], (β → A) → Prop

/-- The relation is decided by a decider. -/
def DecR (β : Type) (P : SRel L β) : Prop :=
  ∃ D : Decider L β, ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
    (v : β → A), D.Decides v (P A v)

/-! ### Re-proofs of private lemmas of the library -/

section Relabel

variable {β γ : Type} (D : Decider L β) (f : β → γ) {A : Type} [L.Structure A] [LinearOrder A]
  (v : γ → A)

theorem stepAt_relabelPar' (a b : D.Node A) :
    (D.relabelPar f).StepAt v a b ↔ D.StepAt (v ∘ f) a b := by
  change ((D.step a.1 b.1).relabel (Sum.map id f)).Realize (Sum.elim (Sum.elim a.2 b.2) v) ↔
    (D.step a.1 b.1).Realize (Sum.elim (Sum.elim a.2 b.2) (v ∘ f))
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg (D.step a.1 b.1).Realize (funext fun i => ?_))
  rcases i with (i | i) | i <;> rfl

theorem exitAt_relabelPar' (a : D.Node A) (o : Bool) :
    (D.relabelPar f).ExitAt v a o ↔ D.ExitAt (v ∘ f) a o := by
  change ((D.exit a.1 o).relabel (Sum.map id f)).Realize (Sum.elim a.2 v) ↔
    (D.exit a.1 o).Realize (Sum.elim a.2 (v ∘ f))
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg (D.exit a.1 o).Realize (funext fun i => ?_))
  rcases i with i | i <;> rfl

theorem reachAt_relabelPar' (a b : D.Node A) :
    (D.relabelPar f).ReachAt v a b ↔ D.ReachAt (v ∘ f) a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih => exact ih.tail ((stepAt_relabelPar' D f v c d).mp hcd)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih => exact ih.tail ((stepAt_relabelPar' D f v c d).mpr hcd)

theorem out_relabelPar' (t : D.Coord → A) (o : Bool) :
    (D.relabelPar f).Out v t o ↔ D.Out (v ∘ f) t o :=
  exists_congr fun a => and_congr (reachAt_relabelPar' D f v _ a) (exitAt_relabelPar' D f v a o)

theorem decides_relabelPar' {P : Prop} (h : D.Decides (v ∘ f) P) :
    (D.relabelPar f).Decides v P :=
  fun t => ⟨(out_relabelPar' D f v t true).trans (h t).1,
    (out_relabelPar' D f v t false).trans (h t).2⟩

end Relabel

/-! ### Basic closure -/

namespace DecR

variable {β γ : Type}

theorem congr {P Q : SRel L β} (h : DecR β P)
    (hPQ : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (v : β → A),
      P A v ↔ Q A v) : DecR β Q := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, fun A _ _ _ _ v => (hD A v).congr (hPQ A v)⟩

theorem relabel {P : SRel L β} (h : DecR β P) (f : β → γ) :
    DecR γ (fun A i o v => @P A i o (v ∘ f)) := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D.relabelPar f, fun A _ _ _ _ v => decides_relabelPar' D f v (hD A (v ∘ f))⟩

variable [L.IsRelational]

/-- **Formulas over decided relations are decided.** -/
theorem ofBlock {B : SOBlock} (ρ : (A : Type) → [L.Structure A] → [LinearOrder A] → B.Assignment A)
    (hρ : ∀ q : B.ι, DecR (L := L) (Fin (B.arity q)) (fun A i o w => @ρ A i o q w))
    (φ : ((L.sum Language.order).sum B.lang).Formula β) :
    DecR (L := L) β (fun A _ _ v =>
      @Formula.Realize _ A (B.structure₁ (L := L.sum Language.order) (ρ A)) _ φ v) := by
  choose Dq hDq using hρ
  obtain ⟨D, hdec, -⟩ := Decider.exists_of_formula ρ Dq (fun A _ _ _ _ q w => hDq q A w) φ
  refine ⟨D.relabelPar (Sum.elim id finZeroElim), fun A _ _ _ _ v => ?_⟩
  refine decides_relabelPar' _ _ _ ((hdec A v finZeroElim).congr_val (funext fun i => ?_))
  rcases i with i | i
  · rfl
  · exact i.elim0

/-- The block of a family of relations with the same parameters. -/
noncomputable def famBlock (ι β : Type) [Finite ι] : SOBlock where
  ι := ι
  arity := fun _ => Nat.card β

/-- The atom of a block relation variable. -/
noncomputable def batom {B : SOBlock} (q : B.ι) {γ : Type} (ts : Fin (B.arity q) → γ) :
    ((L.sum Language.order).sum B.lang).Formula γ :=
  Relations.formula (Sum.inr ⟨q, rfl⟩) (fun i => Term.var (ts i))

omit [L.IsRelational] in
theorem realize_batom {B : SOBlock} {A : Type} [L.Structure A] [LinearOrder A]
    (ρ : B.Assignment A) (q : B.ι) {γ : Type} (ts : Fin (B.arity q) → γ) (v : γ → A) :
    @Formula.Realize _ A (B.structure₁ (L := L.sum Language.order) ρ) _ (batom q ts) v ↔
      ρ q (v ∘ ts) := Iff.rfl

/-- The atom of a member of a family, at a tuple of terms. -/
noncomputable def fatom {ι β : Type} [Finite ι] [Finite β] (i : ι) {γ : Type} (ts : β → γ) :
    ((L.sum Language.order).sum (famBlock ι β).lang).Formula γ :=
  batom (B := famBlock ι β) i (ts ∘ (Finite.equivFin β).symm)

/-- The assignment of a family. -/
def famAssign {ι β : Type} [Finite ι] [Finite β] (Ps : ι → SRel L β) (A : Type) [L.Structure A]
    [LinearOrder A] : (famBlock ι β).Assignment A :=
  fun q w => Ps q A (w ∘ Finite.equivFin β)

omit [L.IsRelational] in
theorem realize_fatom {ι β : Type} [Finite ι] [Finite β] (Ps : ι → SRel L β) {A : Type}
    [L.Structure A] [LinearOrder A] (i : ι) {γ : Type} (ts : β → γ) (v : γ → A) :
    @Formula.Realize _ A ((famBlock ι β).structure₁ (L := L.sum Language.order)
      (famAssign Ps A)) _ (fatom i ts) v ↔ Ps i A (v ∘ ts) := by
  refine (realize_batom (B := famBlock ι β) (famAssign Ps A) i _ v).trans ?_
  simp only [famAssign]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  change v (ts ((Finite.equivFin β).symm (Finite.equivFin β j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **A formula over a decided family is decided.** -/
theorem ofFam {ι β : Type} [Finite ι] [Finite β] (Ps : ι → SRel L β) (hPs : ∀ i, DecR β (Ps i))
    {γ : Type} (φ : ((L.sum Language.order).sum (famBlock ι β).lang).Formula γ) :
    DecR (L := L) γ (fun A _ _ v =>
      @Formula.Realize _ A ((famBlock ι β).structure₁ (L := L.sum Language.order)
        (famAssign Ps A)) _ φ v) :=
  ofBlock (fun A _ _ => famAssign Ps A)
    (fun q => (hPs q).relabel (Finite.equivFin β)) φ

theorem not' {P : SRel L β} [Finite β] (h : DecR β P) :
    DecR β (fun A i o v => ¬ @P A i o v) := by
  refine (ofFam (ι := Unit) (fun _ => P) (fun _ => h) (∼ (fatom () id))).congr ?_
  intro A _ _ _ _ v
  let := (famBlock Unit β).structure₁ (L := L.sum Language.order) (famAssign (fun _ => P) A)
  rw [Formula.realize_not, realize_fatom]
  rfl

theorem and' {P Q : SRel L β} [Finite β] (hP : DecR β P) (hQ : DecR β Q) :
    DecR β (fun A i o v => @P A i o v ∧ @Q A i o v) := by
  refine (ofFam (ι := Bool) (fun b => if b then P else Q) (fun b => by cases b <;> simpa)
    (fatom true id ⊓ fatom false id)).congr ?_
  intro A _ _ _ _ v
  let := (famBlock Bool β).structure₁ (L := L.sum Language.order)
    (famAssign (fun b => if b then P else Q) A)
  rw [Formula.realize_inf, realize_fatom, realize_fatom]
  simp

theorem or' {P Q : SRel L β} [Finite β] (hP : DecR β P) (hQ : DecR β Q) :
    DecR β (fun A i o v => @P A i o v ∨ @Q A i o v) := by
  refine (ofFam (ι := Bool) (fun b => if b then P else Q) (fun b => by cases b <;> simpa)
    (fatom true id ⊔ fatom false id)).congr ?_
  intro A _ _ _ _ v
  let := (famBlock Bool β).structure₁ (L := L.sum Language.order)
    (famAssign (fun b => if b then P else Q) A)
  rw [Formula.realize_sup, realize_fatom, realize_fatom]
  simp

theorem ex {κ : Type} [Finite β] [Finite κ] {P : SRel L (β ⊕ κ)} (h : DecR (β ⊕ κ) P) :
    DecR β (fun A i o v => ∃ u : κ → A, @P A i o (Sum.elim v u)) := by
  refine (ofFam (ι := Unit) (fun _ => P) (fun _ => h) (Formula.iExs κ (fatom () id))).congr ?_
  intro A _ _ _ _ v
  let := (famBlock Unit (β ⊕ κ)).structure₁ (L := L.sum Language.order) (famAssign (fun _ => P) A)
  rw [Formula.realize_iExs]
  simp only [realize_fatom]
  rfl

theorem all {κ : Type} [Finite β] [Finite κ] {P : SRel L (β ⊕ κ)} (h : DecR (β ⊕ κ) P) :
    DecR β (fun A i o v => ∀ u : κ → A, @P A i o (Sum.elim v u)) := by
  refine (ofFam (ι := Unit) (fun _ => P) (fun _ => h) (Formula.iAlls κ (fatom () id))).congr ?_
  intro A _ _ _ _ v
  let := (famBlock Unit (β ⊕ κ)).structure₁ (L := L.sum Language.order) (famAssign (fun _ => P) A)
  rw [Formula.realize_iAlls]
  simp only [realize_fatom]
  rfl

/-- A base relation, at a tuple of parameters. -/
theorem rel {n : ℕ} (R : L.Relations n) (ts : Fin n → β) :
    DecR β (fun A i _ v => @RelMap L A i _ R (v ∘ ts)) := by
  refine (ofFam (ι := Empty) (β := Empty) (fun e => e.elim) (fun e => e.elim)
    (Relations.formula (Sum.inl (Sum.inl R)) (fun i => Term.var (ts i)))).congr ?_
  intro A _ _ _ _ v
  rfl

/-- Equality of two parameters. -/
theorem eq (a b : β) : DecR (L := L) β (fun _ _ _ v => v a = v b) := by
  refine (ofFam (ι := Empty) (β := Empty) (fun e => e.elim) (fun e => e.elim)
    (Term.equal (Term.var a) (Term.var b))).congr ?_
  intro A _ _ _ _ v
  rfl

/-- A constant proposition. -/
theorem const (c : Prop) : DecR (L := L) β (fun _ _ _ _ => c) := by
  by_cases hc : c
  · refine (ofFam (ι := Empty) (β := Empty) (fun e => e.elim) (fun e => e.elim) ⊤).congr ?_
    intro A _ _ _ _ v
    simp [hc]
  · refine (ofFam (ι := Empty) (β := Empty) (fun e => e.elim) (fun e => e.elim) ⊥).congr ?_
    intro A _ _ _ _ v
    simp [hc]

end DecR

/-! ### Transitive closure -/

section Reach

theorem reachAt_toParam' (C : CoordWalk L) {A : Type} [L.Structure A] (z : Fin C.par → A)
    (a b : C.toParam.Node A) :
    C.toParam.ReachAt z a b ↔
      C.ReachAt z (a.1, a.2 ∘ C.coordEquiv) (b.1, b.2 ∘ C.coordEquiv) := by
  have hs : ∀ a b : C.toParam.Node A, C.toParam.StepAt z a b ↔
      C.StepAt z (a.1, a.2 ∘ C.coordEquiv) (b.1, b.2 ∘ C.coordEquiv) := by
    intro a b
    change ((C.step a.1 b.1).relabel _).Realize (Sum.elim (Sum.elim a.2 b.2) z) ↔ _
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg (Formula.Realize (M := A) (C.step a.1 b.1)) (funext fun i => ?_))
    rcases i with (i | i) | i <;> rfl
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih => exact ih.tail ((hs c d).mp hcd)
  · intro h
    have key : ∀ c d : C.Node A, C.ReachAt z c d →
        C.toParam.ReachAt z (c.1, c.2 ∘ C.coordEquiv.symm) (d.1, d.2 ∘ C.coordEquiv.symm) := by
      intro c d hcd
      refine Relation.ReflTransGen.lift (fun e : C.Node A => (e.1, e.2 ∘ C.coordEquiv.symm))
        (fun e e' hee' => ?_) _ _ hcd
      refine (hs _ _).mpr ?_
      simpa [Function.comp_def] using hee'
    have := key _ _ h
    simpa [Function.comp_def] using this

/-- Reflexive-transitive closure transported along a bijection. -/
theorem reflTransGen_equiv {X Y : Type} (e : X ≃ Y) {R : X → X → Prop} {R' : Y → Y → Prop}
    (h : ∀ x y, R x y ↔ R' (e x) (e y)) (a b : X) :
    Relation.ReflTransGen R a b ↔ Relation.ReflTransGen R' (e a) (e b) := by
  constructor
  · intro hab
    exact Relation.ReflTransGen.lift e (fun x y hxy => (h x y).mp hxy) _ _ hab
  · intro hab
    have := Relation.ReflTransGen.lift e.symm (r := R') (p := R)
      (fun x y hxy => (h _ _).mpr (by simpa using hxy)) _ _ hab
    simpa [Function.onFun] using this

variable [L.IsRelational]

/-- The equivalence packing the two tuples and the parameters. -/
def packEquiv (k par : ℕ) : (Fin k ⊕ Fin k) ⊕ Fin par ≃ Fin (k + k + par) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- The block of one step relation. -/
def stepBlock (k par : ℕ) : SOBlock where
  ι := Unit
  arity := fun _ => k + k + par

/-- The outer walk: one mode, the step relation as an atom. -/
noncomputable def stepSpec (k par : ℕ) :
    ParamTCSpec ((L.sum Language.order).sum (stepBlock k par).lang) where
  Mode := Unit
  k := k
  par := par
  step _ _ := DecR.batom (B := stepBlock k par) () (packEquiv k par).symm

theorem DecR.reachFin {k par : ℕ} {P : SRel L ((Fin k ⊕ Fin k) ⊕ Fin par)}
    (h : DecR _ P) :
    DecR ((Fin k ⊕ Fin k) ⊕ Fin par) (fun A i o v =>
      Relation.ReflTransGen (fun x y : Fin k → A => @P A i o (Sum.elim (Sum.elim x y) (v ∘ Sum.inr)))
        (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) := by
  obtain ⟨Dp, hDp⟩ := h
  let S : ParamTCSpec ((L.sum Language.order).sum (stepBlock k par).lang) := stepSpec k par
  let ρ0 : (A : Type) → [L.Structure A] → [LinearOrder A] → (stepBlock k par).Assignment A :=
    fun A _ _ _ w => P A (w ∘ packEquiv k par)
  let D : S.Mode → S.Mode → Decider L ((Fin S.k ⊕ Fin S.k) ⊕ Fin S.par) := fun _ _ => Dp
  let C := S.flat D false
  let F : TCFamily (L.sum Language.order) := ⟨Unit, fun _ => C.toParam⟩
  let q : F.block.ι := ⟨(), (Sum.inl (), Sum.inl ())⟩
  let K := Nat.card C.Coord
  -- variables of the formula
  let γ := ((Fin k ⊕ Fin k) ⊕ Fin par) ⊕ (Fin K ⊕ Fin K)
  let xv : Fin S.k → γ := fun i => Sum.inl (Sum.inl (Sum.inl i))
  let yv : Fin S.k → γ := fun i => Sum.inl (Sum.inl (Sum.inr i))
  let zv : Fin S.par → γ := fun j => Sum.inl (Sum.inr j)
  let w₁ : Fin K → γ := fun j => Sum.inr (Sum.inl j)
  let w₂ : Fin K → γ := fun j => Sum.inr (Sum.inr j)
  let φ : ((L.sum Language.order).sum F.block.lang).Formula ((Fin k ⊕ Fin k) ⊕ Fin par) :=
    Formula.iExs (Fin K ⊕ Fin K)
      (LHom.sumInl.onFormula (S.encF D (det := false) xv w₁) ⊓
        LHom.sumInl.onFormula (S.encF D (det := false) yv w₂) ⊓
        DecR.batom (B := F.block) q (ParamTCSpec.pack (s := C.toParam) w₁ w₂ zv))
  have hρ : ∀ q' : F.block.ι, DecR (L := L) (Fin (F.block.arity q'))
      (fun A _ _ w => F.reachAssign A q' w) :=
    fun q' => ⟨F.reachDeciders q', fun A _ _ _ _ w => F.decides_reachDeciders A q' w⟩
  refine (DecR.ofBlock (fun A _ _ => F.reachAssign A) hρ φ).congr ?_
  intro A _ _ _ _ v
  obtain ⟨a₀, hbot⟩ : ∃ a₀ : A, ∀ a, a₀ ≤ a := by
    obtain ⟨a₀, -, h⟩ := (Finite.to_wellFoundedLT (α := A)).has_min Set.univ
      ⟨Classical.arbitrary A, Set.mem_univ _⟩
    exact ⟨a₀, fun a => not_lt.mp (h a (Set.mem_univ a))⟩
  let instE := (stepBlock k par).structure₁ (L := L.sum Language.order) (ρ0 A)
  have hstep : ∀ (z : Fin par → A) (x y : Fin k → A),
      S.StepAt z ((), x) ((), y) ↔ P A (Sum.elim (Sum.elim x y) z) := by
    intro z x y
    refine (DecR.realize_batom (B := stepBlock k par) (ρ0 A) () _ _).trans ?_
    change P A ((Sum.elim (Sum.elim x y) z ∘ (packEquiv k par).symm) ∘ packEquiv k par) ↔ _
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    simp
  have hD : S.DecidesSteps D (v ∘ Sum.inr) := by
    intro p x y
    exact (hDp A _).congr (hstep _ x y).symm
  have hflat := S.reachAt_flat_iff D hD hbot ((), v ∘ Sum.inl ∘ Sum.inl) ((), v ∘ Sum.inl ∘ Sum.inr)
  have hS : S.ReachAt (v ∘ Sum.inr) ((), v ∘ Sum.inl ∘ Sum.inl) ((), v ∘ Sum.inl ∘ Sum.inr) ↔
      Relation.ReflTransGen (fun x y : Fin k → A => P A (Sum.elim (Sum.elim x y) (v ∘ Sum.inr)))
        (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr) := by
    refine (reflTransGen_equiv (Equiv.punitProd (Fin k → A)).symm
      (R := fun x y : Fin k → A => P A (Sum.elim (Sum.elim x y) (v ∘ Sum.inr)))
      (R' := S.StepAt (v ∘ Sum.inr)) (fun x y => (hstep _ x y).symm) _ _).symm
  rw [← hS, ← hflat]
  let := (F.block).structure₁ (L := L.sum Language.order) (F.reachAssign A)
  change φ.Realize v ↔ _
  simp only [φ, Formula.realize_iExs, Formula.realize_inf, LHom.realize_onFormula]
  have hb : ∀ i : Fin K ⊕ Fin K → A,
      (DecR.batom (L := L) (B := F.block) q (ParamTCSpec.pack (s := C.toParam) w₁ w₂ zv)).Realize
        (Sum.elim v i) ↔ C.ReachAt (v ∘ Sum.inr)
          (Sum.inl (), (fun t => Sum.elim v i (w₁ t)) ∘ C.coordEquiv)
          (Sum.inl (), (fun t => Sum.elim v i (w₂ t)) ∘ C.coordEquiv) := by
    intro i
    refine (DecR.realize_batom (F.reachAssign A) q _ _).trans ?_
    have e1 : (fun t => (Sum.elim v i ∘ ParamTCSpec.pack (s := C.toParam) w₁ w₂ zv)
        (C.toParam.leftIx t)) = fun t => Sum.elim v i (w₁ t) :=
      funext fun t => by simp only [Function.comp_apply, ParamTCSpec.pack_left]
    have e2 : (fun t => (Sum.elim v i ∘ ParamTCSpec.pack (s := C.toParam) w₁ w₂ zv)
        (C.toParam.rightIx t)) = fun t => Sum.elim v i (w₂ t) :=
      funext fun t => by simp only [Function.comp_apply, ParamTCSpec.pack_right]
    have e3 : (fun t => (Sum.elim v i ∘ ParamTCSpec.pack (s := C.toParam) w₁ w₂ zv)
        (C.toParam.parIx t)) = v ∘ Sum.inr :=
      funext fun t => by simp only [Function.comp_apply, ParamTCSpec.pack_par]; rfl
    change C.toParam.ReachAt
      (fun t => (Sum.elim v i ∘ ParamTCSpec.pack (s := C.toParam) w₁ w₂ zv) (C.toParam.parIx t))
      (Sum.inl (), fun t => (Sum.elim v i ∘ ParamTCSpec.pack (s := C.toParam) w₁ w₂ zv)
        (C.toParam.leftIx t))
      (Sum.inl (), fun t => (Sum.elim v i ∘ ParamTCSpec.pack (s := C.toParam) w₁ w₂ zv)
        (C.toParam.rightIx t)) ↔ _
    rw [e1, e2, e3]
    exact reachAt_toParam' C _ _ _
  simp only [ParamTCSpec.realize_encF S D false hbot, hb]
  have hcomp : ∀ (i : Fin K ⊕ Fin K → A) (w : Fin K → Fin K ⊕ Fin K)
      (e : Fin K → γ) (he : ∀ j, e j = Sum.inr (w j)),
      (Sum.elim v i ∘ e) = i ∘ w := fun i w e he => funext fun j => by simp [he]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, h3⟩
    rw [hcomp i Sum.inl w₁ (fun _ => rfl)] at h1
    rw [hcomp i Sum.inr w₂ (fun _ => rfl)] at h2
    have h3' : C.ReachAt (v ∘ Sum.inr) (Sum.inl (), (i ∘ Sum.inl) ∘ C.coordEquiv)
        (Sum.inl (), (i ∘ Sum.inr) ∘ C.coordEquiv) := h3
    rw [h1, h2] at h3'
    exact h3'
  · intro h
    let e₁ : C.Coord → A := Sum.elim (Sum.elim (v ∘ Sum.inl ∘ Sum.inl) fun _ => a₀) fun _ => a₀
    let e₂ : C.Coord → A := Sum.elim (Sum.elim (v ∘ Sum.inl ∘ Sum.inr) fun _ => a₀) fun _ => a₀
    refine ⟨Sum.elim (e₁ ∘ C.coordEquiv.symm) (e₂ ∘ C.coordEquiv.symm), ⟨?_, ?_⟩, ?_⟩
    · rw [hcomp _ Sum.inl w₁ (fun _ => rfl)]
      funext c
      rw [show (Function.comp _ (S.flat D false).coordEquiv) c = _ from rfl]
      simp only [Function.comp_apply, Sum.elim_inl]
      rw [show (S.flat D false).coordEquiv c = C.coordEquiv c from rfl, Equiv.symm_apply_apply]
      rcases c with (c | c) | c <;> rfl
    · rw [hcomp _ Sum.inr w₂ (fun _ => rfl)]
      funext c
      rw [show (Function.comp _ (S.flat D false).coordEquiv) c = _ from rfl]
      simp only [Function.comp_apply, Sum.elim_inr]
      rw [show (S.flat D false).coordEquiv c = C.coordEquiv c from rfl, Equiv.symm_apply_apply]
      rcases c with (c | c) | c <;> rfl
    · change C.ReachAt (v ∘ Sum.inr)
        (Sum.inl (), ((Sum.elim (e₁ ∘ C.coordEquiv.symm) (e₂ ∘ C.coordEquiv.symm)) ∘ Sum.inl) ∘
          C.coordEquiv)
        (Sum.inl (), ((Sum.elim (e₁ ∘ C.coordEquiv.symm) (e₂ ∘ C.coordEquiv.symm)) ∘ Sum.inr) ∘
          C.coordEquiv)
      have q1 : ((Sum.elim (e₁ ∘ C.coordEquiv.symm) (e₂ ∘ C.coordEquiv.symm)) ∘ Sum.inl) ∘
          C.coordEquiv = e₁ := funext fun c => by simp
      have q2 : ((Sum.elim (e₁ ∘ C.coordEquiv.symm) (e₂ ∘ C.coordEquiv.symm)) ∘ Sum.inr) ∘
          C.coordEquiv = e₂ := funext fun c => by simp
      rw [q1, q2]
      exact h

theorem DecR.reach {κ β : Type} [Finite κ] [Finite β] {P : SRel L ((κ ⊕ κ) ⊕ β)}
    (h : DecR _ P) :
    DecR ((κ ⊕ κ) ⊕ β) (fun A i o v =>
      Relation.ReflTransGen (fun x y : κ → A => @P A i o (Sum.elim (Sum.elim x y) (v ∘ Sum.inr)))
        (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) := by
  let e := Finite.equivFin κ
  let e' := Finite.equivFin β
  let g : (κ ⊕ κ) ⊕ β → (Fin (Nat.card κ) ⊕ Fin (Nat.card κ)) ⊕ Fin (Nat.card β) :=
    Sum.map (Sum.map e e) e'
  let ginv : (Fin (Nat.card κ) ⊕ Fin (Nat.card κ)) ⊕ Fin (Nat.card β) → (κ ⊕ κ) ⊕ β :=
    Sum.map (Sum.map e.symm e.symm) e'.symm
  have h1 := (DecR.reachFin (h.relabel g)).relabel ginv
  refine h1.congr ?_
  intro A _ _ _ _ v
  have key : ∀ (x y : Fin (Nat.card κ) → A),
      P A (Sum.elim (Sum.elim x y) ((v ∘ ginv) ∘ Sum.inr) ∘ g) ↔
        P A (Sum.elim (Sum.elim (x ∘ e) (y ∘ e)) (v ∘ Sum.inr)) := by
    intro x y
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    rcases j with (j | j) | j <;> simp [g, ginv]
  let E : (Fin (Nat.card κ) → A) ≃ (κ → A) :=
    ⟨fun x => x ∘ e, fun x => x ∘ e.symm, fun x => by funext j; simp,
      fun x => by funext j; simp⟩
  refine (reflTransGen_equiv E (R' := fun x y : κ → A => P A (Sum.elim (Sum.elim x y) (v ∘ Sum.inr)))
    (fun x y => key x y) _ _).trans ?_
  have q1 : E ((v ∘ ginv) ∘ Sum.inl ∘ Sum.inl) = v ∘ Sum.inl ∘ Sum.inl := by
    funext j; simp [E, ginv]
  have q2 : E ((v ∘ ginv) ∘ Sum.inl ∘ Sum.inr) = v ∘ Sum.inl ∘ Sum.inr := by
    funext j; simp [E, ginv]
  rw [q1, q2]

end Reach

/-! ### From a decider to FO(TC) -/

section ToSpec

variable (D : Decider L Empty) {A : Type} [L.Structure A] [LinearOrder A]

theorem step_toSpec_inl_inl' (m n : D.Mode) (x x' : Fin (Nat.card D.Coord) → A) :
    D.toSpec.Step (Sum.inl m, x) (Sum.inl n, x') ↔
      D.StepAt (Decider.noPar A) (m, x ∘ D.coordEquiv) (n, x' ∘ D.coordEquiv) := by
  change Formula.Realize (M := A) ((D.step m n).relabel D.specVar) (Sum.elim x x') ↔ _
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg (Formula.Realize (M := A) (D.step m n)) (funext fun i => ?_))
  rcases i with (i | i) | i
  · rfl
  · rfl
  · exact i.elim

theorem step_toSpec_inl_inr' (m : D.Mode) (o : Bool) (x x' : Fin (Nat.card D.Coord) → A) :
    D.toSpec.Step (Sum.inl m, x) (Sum.inr o, x') ↔
      D.ExitAt (Decider.noPar A) (m, x ∘ D.coordEquiv) o ∧ x' = x := by
  change Formula.Realize (M := A) ((D.exit m o).relabel D.specExitVar ⊓
    copyF (fun i : Fin (Nat.card D.Coord) => Sum.inl i) Sum.inr) (Sum.elim x x') ↔ _
  rw [Formula.realize_inf, Formula.realize_relabel, realize_copyF]
  refine and_congr (iff_of_eq (congrArg (Formula.Realize (M := A) (D.exit m o))
    (funext fun i => ?_)))
    ⟨fun h => funext fun i => congrFun h i, fun h => funext fun i => congrFun h i⟩
  rcases i with i | i
  · rfl
  · exact i.elim

theorem toSpec_invariant' (x : Fin (Nat.card D.Coord) → A) {c : D.toSpec.Node A}
    (h : D.toSpec.Reach (Sum.inl D.start, x) c) :
    (∃ (m : D.Mode) (x' : Fin (Nat.card D.Coord) → A), c = (Sum.inl m, x') ∧
        D.ReachAt (Decider.noPar A) (D.start, x ∘ D.coordEquiv) (m, x' ∘ D.coordEquiv)) ∨
      (∃ (o : Bool) (x' : Fin (Nat.card D.Coord) → A), c = (Sum.inr o, x') ∧
        D.Out (Decider.noPar A) (x ∘ D.coordEquiv) o) := by
  induction h with
  | refl => exact Or.inl ⟨D.start, x, rfl, Relation.ReflTransGen.refl⟩
  | @tail b c' _ hab ih =>
    obtain ⟨mb, xb⟩ := c'
    rcases ih with ⟨m, x', rfl, hr⟩ | ⟨o, x', rfl, -⟩
    · rcases mb with mb | ob
      · exact Or.inl ⟨mb, xb, rfl, hr.tail ((step_toSpec_inl_inl' D m mb x' xb).mp hab)⟩
      · obtain ⟨he, -⟩ := (step_toSpec_inl_inr' D m ob x' xb).mp hab
        exact Or.inr ⟨ob, xb, rfl, _, hr, he⟩
    · exact absurd hab (fun h => h)

theorem accepts_toSpec' [Nonempty A] {P : Prop} (h : D.Decides (Decider.noPar A) P) :
    D.toSpec.Accepts A ↔ P := by
  classical
  constructor
  · rintro ⟨⟨mu, xu⟩, w, hu, hw, huw⟩
    rcases mu with mu | ou
    · have hst : mu = D.start := by
        change (if mu = D.start then (⊤ : (L.sum Language.order).Formula _) else ⊥).Realize xu at hu
        split_ifs at hu with hh
        · exact hh
        · exact hu.elim
      subst hst
      rcases toSpec_invariant' D xu huw with ⟨m, x', rfl, -⟩ | ⟨o, x', rfl, ho⟩
      · exact hw.elim
      · rcases o with _ | _
        · exact hw.elim
        · exact ((h _).1).mp ho
    · exact hu.elim
  · intro hP
    obtain ⟨t⟩ : Nonempty (D.Coord → A) := inferInstance
    obtain ⟨a, ha, he⟩ := ((h t).1).mpr hP
    refine ⟨(Sum.inl D.start, t ∘ D.coordEquiv.symm), (Sum.inr true, a.2 ∘ D.coordEquiv.symm),
      ?_, ?_, ?_⟩
    · change (if D.start = D.start then (⊤ : (L.sum Language.order).Formula _) else ⊥).Realize _
      simp
    · change (⊤ : (L.sum Language.order).Formula _).Realize _
      simp
    · have hr : D.toSpec.Reach (Sum.inl D.start, t ∘ D.coordEquiv.symm)
          (Sum.inl a.1, a.2 ∘ D.coordEquiv.symm) := by
        refine Relation.ReflTransGen.lift
          (fun c : D.Node A => (Sum.inl c.1, c.2 ∘ D.coordEquiv.symm)) (fun c d hcd => ?_) _ _ ha
        refine (step_toSpec_inl_inl' D c.1 d.1 _ _).mpr ?_
        simpa [Function.comp_def] using hcd
      refine hr.tail ?_
      refine (step_toSpec_inl_inr' D a.1 true _ _).mpr ⟨?_, rfl⟩
      simpa [Function.comp_def] using he

end ToSpec

/-- A problem decided by a decider (on finite nonempty structures) is in NL. -/
theorem mem_NL_of_decR [L.IsRelational] (Q : DecisionProblem L) {P : SRel L Empty}
    (hP : DecR Empty P)
    (hQ : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      Q A ↔ P A (Decider.noPar A)) : Q ∈ NL := by
  obtain ⟨D, hD⟩ := hP
  refine (tcDefinable_iff_mem_NL Q).mp ⟨D.toSpec, fun A _ _ _ _ => ?_⟩
  exact (hQ A).trans (accepts_toSpec' D (hD A _)).symm

end PGQ
