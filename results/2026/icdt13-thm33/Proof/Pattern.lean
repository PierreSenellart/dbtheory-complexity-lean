import Proof.Read
import Proof.Sem

/-!
# Path patterns in FO(TC)

The translation of path patterns and conditions into FO(TC) formulas over the
encoding (the paper's Lemma 1 of Appendix B.1), and its correctness: on a
well-formed structure, a formula holds of a start node, an end node and an
object per variable exactly when some match of the pattern in the instance read
off the structure connects them with that assignment.
-/

namespace GQLProof

open FirstOrder Language Structure DescriptiveComplexity Spec Problem Fml

/-! ### Variables below a bound -/

/-- All the variables of a pattern (including those inside repetitions and
conditions) are below `N`. -/
def VarsLt (N : ℕ) : PathPattern → Prop
  | .node x => ∀ y, x = some y → y < N
  | .fwd x => ∀ y, x = some y → y < N
  | .bwd x => ∀ y, x = some y → y < N
  | .concat π₁ π₂ => VarsLt N π₁ ∧ VarsLt N π₂
  | .disj π₁ π₂ => VarsLt N π₁ ∧ VarsLt N π₂
  | .rep π _ _ => VarsLt N π
  | .filter π θ => VarsLt N π ∧ ∀ x ∈ θ.fv, x < N

/-- A bound on the variables of a pattern. -/
def varBound : PathPattern → ℕ
  | .node x => match x with | some y => y + 1 | none => 0
  | .fwd x => match x with | some y => y + 1 | none => 0
  | .bwd x => match x with | some y => y + 1 | none => 0
  | .concat π₁ π₂ => max (varBound π₁) (varBound π₂)
  | .disj π₁ π₂ => max (varBound π₁) (varBound π₂)
  | .rep π _ _ => varBound π
  | .filter π θ => max (varBound π) (θ.fv.sup (· + 1))

theorem varsLt_mono {N N' : ℕ} (h : N ≤ N') : ∀ π, VarsLt N π → VarsLt N' π
  | .node _, hv => fun y hy => lt_of_lt_of_le (hv y hy) h
  | .fwd _, hv => fun y hy => lt_of_lt_of_le (hv y hy) h
  | .bwd _, hv => fun y hy => lt_of_lt_of_le (hv y hy) h
  | .concat π₁ π₂, hv => ⟨varsLt_mono h π₁ hv.1, varsLt_mono h π₂ hv.2⟩
  | .disj π₁ π₂, hv => ⟨varsLt_mono h π₁ hv.1, varsLt_mono h π₂ hv.2⟩
  | .rep π _ _, hv => varsLt_mono h π hv
  | .filter π _, hv => ⟨varsLt_mono h π hv.1, fun x hx => lt_of_lt_of_le (hv.2 x hx) h⟩

theorem varsLt_varBound : ∀ π, VarsLt (varBound π) π
  | .node x => by rcases x with _ | y <;> simp [VarsLt, varBound]
  | .fwd x => by rcases x with _ | y <;> simp [VarsLt, varBound]
  | .bwd x => by rcases x with _ | y <;> simp [VarsLt, varBound]
  | .concat π₁ π₂ => ⟨varsLt_mono (le_max_left _ _) π₁ (varsLt_varBound π₁),
      varsLt_mono (le_max_right _ _) π₂ (varsLt_varBound π₂)⟩
  | .disj π₁ π₂ => ⟨varsLt_mono (le_max_left _ _) π₁ (varsLt_varBound π₁),
      varsLt_mono (le_max_right _ _) π₂ (varsLt_varBound π₂)⟩
  | .rep π _ _ => varsLt_varBound π
  | .filter π θ => ⟨varsLt_mono (le_max_left _ _) π (varsLt_varBound π), fun x hx =>
      lt_of_lt_of_le (Nat.lt_succ_self x)
        (le_trans (Finset.le_sup (f := (· + 1)) hx) (le_max_right _ _))⟩

theorem varsLt_fv {N : ℕ} : ∀ π, VarsLt N π → ∀ x ∈ π.fv, x < N
  | .node x, hv => by rcases x with _ | y <;> simp [PathPattern.fv] <;> exact hv _ rfl
  | .fwd x, hv => by rcases x with _ | y <;> simp [PathPattern.fv] <;> exact hv _ rfl
  | .bwd x, hv => by rcases x with _ | y <;> simp [PathPattern.fv] <;> exact hv _ rfl
  | .concat π₁ π₂, hv => by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact varsLt_fv π₁ hv.1 x h
      · exact varsLt_fv π₂ hv.2 x h
  | .disj π₁ _, hv => fun x hx => varsLt_fv π₁ hv.1 x hx
  | .rep _ _ _, _ => by simp [PathPattern.fv]
  | .filter π _, hv => fun x hx => varsLt_fv π hv.1 x hx

/-! ### Matches with given endpoints and objects -/

/-- Some match of `π` goes from `s` to `t`, its assignment giving `o x` to each
free variable `x`. -/
def PatSem (G : Graph) (N : ℕ) (π : PathPattern) (s t : ℕ) (o : Fin N → Obj) : Prop :=
  ∃ p μ, (p, μ) ∈ π.sem G ∧ p.src = s ∧ p.tgt = t ∧
    ∀ x (hx : x < N), x ∈ π.fv → μ x = some (o ⟨x, hx⟩)

/-- The assignment given by objects for the variables below `N`. -/
def omap {N : ℕ} (o : Fin N → Obj) : Mapping := fun x => if h : x < N then some (o ⟨x, h⟩) else none

section PatSem

variable {G : Graph} (hG : G.WellFormed) {N : ℕ} {o : Fin N → Obj}

include hG in
theorem patSem_ends {π : PathPattern} {s t : ℕ} (h : PatSem G N π s t o) :
    s ∈ G.nodes ∧ t ∈ G.nodes := by
  obtain ⟨p, μ, hp, rfl, rfl, -⟩ := h
  exact sem_ends hG π p μ hp

omit hG in
theorem patSem_node_none (s t : ℕ) : PatSem G N (.node none) s t o ↔ s ∈ G.nodes ∧ s = t := by
  constructor
  · rintro ⟨p, μ, ⟨n, hn, h⟩, rfl, rfl, -⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨hn, rfl⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨⟨s, []⟩, _, ⟨s, hs, rfl⟩, rfl, rfl, by simp [PathPattern.fv]⟩

omit hG in
theorem patSem_node_some (y : ℕ) (hy : y < N) (s t : ℕ) :
    PatSem G N (.node (some y)) s t o ↔ s ∈ G.nodes ∧ s = t ∧ o ⟨y, hy⟩ = .node s := by
  constructor
  · rintro ⟨p, μ, ⟨n, hn, h⟩, rfl, rfl, hμ⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have := hμ y hy (by simp [PathPattern.fv])
    simp [Mapping.bind] at this
    exact ⟨hn, rfl, this.symm⟩
  · rintro ⟨hs, rfl, ho⟩
    refine ⟨⟨s, []⟩, _, ⟨s, hs, rfl⟩, rfl, rfl, fun x hx hfv => ?_⟩
    simp [PathPattern.fv] at hfv
    subst hfv
    simp [Mapping.bind, ho]

omit hG in
theorem patSem_fwd_none (s t : ℕ) :
    PatSem G N (.fwd none) s t o ↔ ∃ e, (e, s, t) ∈ G.edges := by
  constructor
  · rintro ⟨p, μ, ⟨e, s', t', he, h⟩, rfl, rfl, -⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨s, [(e, t)]⟩, _, ⟨e, s, t, he, rfl⟩, rfl, rfl, by simp [PathPattern.fv]⟩

omit hG in
theorem patSem_fwd_some (y : ℕ) (hy : y < N) (s t : ℕ) :
    PatSem G N (.fwd (some y)) s t o ↔ ∃ e, (e, s, t) ∈ G.edges ∧ o ⟨y, hy⟩ = .edge e := by
  constructor
  · rintro ⟨p, μ, ⟨e, s', t', he, h⟩, rfl, rfl, hμ⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have := hμ y hy (by simp [PathPattern.fv])
    simp [Mapping.bind] at this
    exact ⟨e, he, this.symm⟩
  · rintro ⟨e, he, ho⟩
    refine ⟨⟨s, [(e, t)]⟩, _, ⟨e, s, t, he, rfl⟩, rfl, rfl, fun x hx hfv => ?_⟩
    simp [PathPattern.fv] at hfv
    subst hfv
    simp [Mapping.bind, ho]

omit hG in
theorem patSem_bwd_none (s t : ℕ) :
    PatSem G N (.bwd none) s t o ↔ ∃ e, (e, t, s) ∈ G.edges := by
  constructor
  · rintro ⟨p, μ, ⟨e, s', t', he, h⟩, rfl, rfl, -⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨s, [(e, t)]⟩, _, ⟨e, t, s, he, rfl⟩, rfl, rfl, by simp [PathPattern.fv]⟩

omit hG in
theorem patSem_bwd_some (y : ℕ) (hy : y < N) (s t : ℕ) :
    PatSem G N (.bwd (some y)) s t o ↔ ∃ e, (e, t, s) ∈ G.edges ∧ o ⟨y, hy⟩ = .edge e := by
  constructor
  · rintro ⟨p, μ, ⟨e, s', t', he, h⟩, rfl, rfl, hμ⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have := hμ y hy (by simp [PathPattern.fv])
    simp [Mapping.bind] at this
    exact ⟨e, he, this.symm⟩
  · rintro ⟨e, he, ho⟩
    refine ⟨⟨s, [(e, t)]⟩, _, ⟨e, t, s, he, rfl⟩, rfl, rfl, fun x hx hfv => ?_⟩
    simp [PathPattern.fv] at hfv
    subst hfv
    simp [Mapping.bind, ho]

omit hG in
theorem patSem_concat (π₁ π₂ : PathPattern) (hw₁ : π₁.WellFormed) (hw₂ : π₂.WellFormed)
    (hV₁ : VarsLt N π₁) (s t : ℕ) :
    PatSem G N (.concat π₁ π₂) s t o ↔ ∃ m, PatSem G N π₁ s m o ∧ PatSem G N π₂ m t o := by
  constructor
  · rintro ⟨p, μ, ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, hm, hc, h⟩, rfl, rfl, hμ⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨p₁.tgt, ⟨p₁, μ₁, h₁, rfl, rfl, fun x hx hfv => ?_⟩,
      ⟨p₂, μ₂, h₂, hm.symm, (Path.tgt_append hm).symm, fun x hx hfv => ?_⟩⟩
    · have := hμ x hx (Finset.mem_union_left _ hfv)
      obtain ⟨o₁, ho₁⟩ := Option.isSome_iff_exists.mp ((sem_dom π₁ hw₁ p₁ μ₁ h₁ x).mpr hfv)
      simp only [Mapping.join, ho₁] at this
      rw [ho₁, this]
    · have := hμ x hx (Finset.mem_union_right _ hfv)
      obtain ⟨o₂, ho₂⟩ := Option.isSome_iff_exists.mp ((sem_dom π₂ hw₂ p₂ μ₂ h₂ x).mpr hfv)
      simp only [Mapping.join] at this
      rcases ho₁ : μ₁ x with _ | o₁
      · rw [ho₁] at this; exact this
      · rw [ho₁] at this
        rw [ho₂, ← hc x o₁ o₂ ho₁ ho₂]
        exact this
  · rintro ⟨m, ⟨p₁, μ₁, h₁, rfl, rfl, hμ₁⟩, ⟨p₂, μ₂, h₂, hm, rfl, hμ₂⟩⟩
    refine ⟨p₁.append p₂, Mapping.join μ₁ μ₂, ⟨p₁, μ₁, p₂, μ₂, h₁, h₂, hm.symm, ?_, rfl⟩, rfl,
      Path.tgt_append hm.symm, fun x hx hfv => ?_⟩
    · intro x o₁ o₂ e₁ e₂
      have hx₁ := (sem_dom π₁ hw₁ p₁ μ₁ h₁ x).mp (by simp [e₁])
      have hx₂ := (sem_dom π₂ hw₂ p₂ μ₂ h₂ x).mp (by simp [e₂])
      have hxN := varsLt_fv π₁ hV₁ x hx₁
      rw [hμ₁ x hxN hx₁] at e₁
      rw [hμ₂ x hxN hx₂] at e₂
      exact (Option.some.inj e₁).symm.trans (Option.some.inj e₂)
    · simp only [Mapping.join]
      rcases Finset.mem_union.mp hfv with h | h
      · rw [hμ₁ x hx h]
      · rcases ho₁ : μ₁ x with _ | o₁
        · exact hμ₂ x hx h
        · have hx₁ := (sem_dom π₁ hw₁ p₁ μ₁ h₁ x).mp (by simp [ho₁])
          rw [hμ₁ x hx hx₁] at ho₁
          rw [ho₁]

omit hG in
theorem patSem_disj (π₁ π₂ : PathPattern) (hfv : π₁.fv = π₂.fv) (s t : ℕ) :
    PatSem G N (.disj π₁ π₂) s t o ↔ PatSem G N π₁ s t o ∨ PatSem G N π₂ s t o := by
  constructor
  · rintro ⟨p, μ, h | h, hs, ht, hμ⟩
    · exact Or.inl ⟨p, μ, h, hs, ht, hμ⟩
    · exact Or.inr ⟨p, μ, h, hs, ht, fun x hx hf => hμ x hx (by simpa [PathPattern.fv, hfv] using hf)⟩
  · rintro (⟨p, μ, h, hs, ht, hμ⟩ | ⟨p, μ, h, hs, ht, hμ⟩)
    · exact ⟨p, μ, Or.inl h, hs, ht, hμ⟩
    · exact ⟨p, μ, Or.inr h, hs, ht, fun x hx hf => hμ x hx (by simpa [PathPattern.fv, hfv] using hf)⟩

omit hG in
theorem patSem_filter (π : PathPattern) (θ : Cond) (hθ : θ.fv ⊆ π.fv) (hV : ∀ x ∈ π.fv, x < N)
    (s t : ℕ) :
    PatSem G N (.filter π θ) s t o ↔ PatSem G N π s t o ∧ θ.eval G (omap o) := by
  constructor
  · rintro ⟨p, μ, ⟨h, hθe⟩, hs, ht, hμ⟩
    refine ⟨⟨p, μ, h, hs, ht, hμ⟩, (Cond.eval_congr θ fun x hx => ?_).mp hθe⟩
    have hxN := hV x (hθ hx)
    show μ x = omap o x
    rw [hμ x hxN (hθ hx)]
    simp [omap, hxN]
  · rintro ⟨⟨p, μ, h, hs, ht, hμ⟩, hθe⟩
    refine ⟨p, μ, ⟨h, (Cond.eval_congr θ fun x hx => ?_).mpr hθe⟩, hs, ht, hμ⟩
    have hxN := hV x (hθ hx)
    show μ x = omap o x
    rw [hμ x hxN (hθ hx)]
    simp [omap, hxN]

include hG in
theorem patSem_rep (π : PathPattern) (n : ℕ) (m : Option ℕ) (s t : ℕ) :
    PatSem G N (.rep π n m) s t o ↔
      ∃ i, n ≤ i ∧ (∀ m', m = some m' → i ≤ m') ∧ NChain G (π.sem G) i s t := by
  have hS := fun q μ (h : (q, μ) ∈ π.sem G) => sem_ends hG π q μ h
  constructor
  · rintro ⟨p, μ, ⟨i, hi, hm, hp, -⟩, rfl, rfl, -⟩
    exact ⟨i, hi, hm, (powPaths_iff hS i _ _).mp ⟨p, hp, rfl, rfl⟩⟩
  · rintro ⟨i, hi, hm, h⟩
    obtain ⟨p, hp, rfl, rfl⟩ := (powPaths_iff hS i _ _).mpr h
    exact ⟨p, Mapping.empty, ⟨i, hi, hm, hp, rfl⟩, rfl, rfl, by simp [PathPattern.fv]⟩

end PatSem

/-! ### The formulas -/

namespace Fml

/-- “The entry `r` is about the object that `e` stands for.” -/
noncomputable def objMatchF {β : Type} (r e : β) : Fml PG β :=
  and (iff (rel1 pgIsEdge r) (rel1 pgEdge e)) (numEqF pgBitA r pgBitA e)

/-- “`x` stands for the node whose identifier is the first number of `e`.” -/
noncomputable def isNodeObjF {β : Type} (e x : β) : Fml PG β :=
  and (not (rel1 pgEdge x)) (numEqF pgBitA x pgBitA e)

/-- “`x` stands for the edge whose identifier is the first number of `r`.” -/
noncomputable def isEdgeObjF {β : Type} (r x : β) : Fml PG β :=
  and (rel1 pgEdge x) (numEqF pgBitA x pgBitA r)

/-- The translation of a condition, its variables read as objects. -/
noncomputable def condF (N : ℕ) : Cond → Fml PG (Fin N)
  | .propEq x k x' k' =>
      if h : x < N ∧ x' < N then
        ex1 (ex1 (andL
          [rel1 pgProp (Sum.inl (Sum.inr ())),
           objMatchF (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl ⟨x, h.1⟩)),
           numConstF pgBitB (Sum.inl (Sum.inr ())) k,
           rel1 pgProp (Sum.inr ()),
           objMatchF (Sum.inr ()) (Sum.inl (Sum.inl ⟨x', h.2⟩)),
           numConstF pgBitB (Sum.inr ()) k',
           numEqF pgBitC (Sum.inl (Sum.inr ())) pgBitC (Sum.inr ())]))
      else fls
  | .hasLabel lab x =>
      if h : x < N then
        ex1 (andL
          [rel1 pgLabel (Sum.inr ()),
           objMatchF (Sum.inr ()) (Sum.inl ⟨x, h⟩),
           numConstF pgBitB (Sum.inr ()) lab])
      else fls
  | .or θ₁ θ₂ => or (condF N θ₁) (condF N θ₂)
  | .and θ₁ θ₂ => and (condF N θ₁) (condF N θ₂)
  | .not θ => not (condF N θ)

/-- The start variable of a pattern formula. -/
abbrev vS {N : ℕ} : Fin N ⊕ Fin 2 := Sum.inr 0
/-- The end variable of a pattern formula. -/
abbrev vT {N : ℕ} : Fin N ⊕ Fin 2 := Sum.inr 1

/-- A step of the repetition: some match of the body from the first to the
second variable. -/
noncomputable def exF {N : ℕ} (φ : Fml PG (Fin N ⊕ Fin 2)) : Fml PG (Fin 2) :=
  ex N (sub φ (Sum.elim Sum.inr Sum.inl))

/-- A chain of `i` steps. -/
noncomputable def chainF (e : Fml PG (Fin 2)) : ℕ → Fml PG (Fin 2)
  | 0 => ex1 (andL [rel1 pgNode (Sum.inr ()), numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl 0),
      numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl 1)])
  | i + 1 => ex1 (and (sub e ![Sum.inl 0, Sum.inr ()]) (sub (chainF e i) ![Sum.inr (), Sum.inl 1]))

/-- A repetition, from its step. -/
noncomputable def repF (e : Fml PG (Fin 2)) (n : ℕ) : Option ℕ → Fml PG (Fin 2)
  | some m => orF (m + 1 - n) fun j => chainF e (n + j)
  | none => ex1 (and (sub (chainF e n) ![Sum.inl 0, Sum.inr ()])
      (ex1 (and (tc 1 (sub e ![Sum.inl 0, Sum.inr 0]) (fun _ => Sum.inl (Sum.inr ()))
          (fun _ => Sum.inr ()))
        (numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl (Sum.inl 1))))))

/-- The translation of a path pattern: start node, end node, and one object
per variable below `N`. -/
noncomputable def patF (N : ℕ) : PathPattern → Fml PG (Fin N ⊕ Fin 2)
  | .node none => ex1 (andL [rel1 pgNode (Sum.inr ()),
      numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl vS), numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl vT)])
  | .node (some y) =>
      if h : y < N then
        ex1 (andL [rel1 pgNode (Sum.inr ()),
          numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl vS),
          numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl vT),
          isNodeObjF (Sum.inr ()) (Sum.inl (Sum.inl ⟨y, h⟩))])
      else fls
  | .fwd none => ex1 (andL [rel1 pgEdge (Sum.inr ()),
      numEqF pgBitB (Sum.inr ()) pgBitA (Sum.inl vS), numEqF pgBitC (Sum.inr ()) pgBitA (Sum.inl vT)])
  | .fwd (some y) =>
      if h : y < N then
        ex1 (andL [rel1 pgEdge (Sum.inr ()),
          numEqF pgBitB (Sum.inr ()) pgBitA (Sum.inl vS),
          numEqF pgBitC (Sum.inr ()) pgBitA (Sum.inl vT),
          isEdgeObjF (Sum.inr ()) (Sum.inl (Sum.inl ⟨y, h⟩))])
      else fls
  | .bwd none => ex1 (andL [rel1 pgEdge (Sum.inr ()),
      numEqF pgBitC (Sum.inr ()) pgBitA (Sum.inl vS), numEqF pgBitB (Sum.inr ()) pgBitA (Sum.inl vT)])
  | .bwd (some y) =>
      if h : y < N then
        ex1 (andL [rel1 pgEdge (Sum.inr ()),
          numEqF pgBitC (Sum.inr ()) pgBitA (Sum.inl vS),
          numEqF pgBitB (Sum.inr ()) pgBitA (Sum.inl vT),
          isEdgeObjF (Sum.inr ()) (Sum.inl (Sum.inl ⟨y, h⟩))])
      else fls
  | .concat π₁ π₂ =>
      ex1 (and (sub (patF N π₁) (Sum.elim (fun x => Sum.inl (Sum.inl x)) ![Sum.inl vS, Sum.inr ()]))
        (sub (patF N π₂) (Sum.elim (fun x => Sum.inl (Sum.inl x)) ![Sum.inr (), Sum.inl vT])))
  | .disj π₁ π₂ => or (patF N π₁) (patF N π₂)
  | .rep π n m => sub (repF (exF (patF N π)) n m) Sum.inr
  | .filter π θ => and (patF N π) (sub (condF N θ) Sum.inl)

end Fml

/-! ### Correctness -/

section Correct

variable {A : Type} [PG.Structure A] {l : List A} (hl : IsListing A l) (hwf : Spec.WF A)
  (hG : (inst l).graph.WellFormed)

include hl in
theorem eval_objMatchF {β : Type} (v : β → A) (r e : β) :
    (objMatchF r e).eval v ↔ entryObj l (v r) = objOf l (v e) := by
  rw [entryObj_eq_objOf]
  simp [objMatchF, eval_numEqF hl, PGIsEdge, PGEdge]

theorem objOf_node_iff (x : A) (n : ℕ) : objOf l x = .node n ↔ ¬ PGEdge x ∧ num l pgBitA x = n := by
  classical
  unfold objOf
  by_cases h : PGEdge x <;> simp [h]

theorem objOf_edge_iff (x : A) (n : ℕ) : objOf l x = .edge n ↔ PGEdge x ∧ num l pgBitA x = n := by
  classical
  unfold objOf
  by_cases h : PGEdge x <;> simp [h]

include hl in
theorem eval_isNodeObjF {β : Type} (v : β → A) (e x : β) :
    (isNodeObjF e x).eval v ↔ objOf l (v x) = .node (num l pgBitA (v e)) := by
  rw [objOf_node_iff]
  simp [isNodeObjF, eval_numEqF hl, PGEdge]

include hl in
theorem eval_isEdgeObjF {β : Type} (v : β → A) (r x : β) :
    (isEdgeObjF r x).eval v ↔ objOf l (v x) = .edge (num l pgBitA (v r)) := by
  rw [objOf_edge_iff]
  simp [isEdgeObjF, eval_numEqF hl, PGEdge]

include hl hwf in
/-- Every object of the graph is the object of some element. -/
theorem exists_objOf {o : Obj} (h : (inst l).graph.IsObj o) : ∃ x, objOf l x = o := by
  rcases o with n | e
  · obtain ⟨x, hx, rfl⟩ := (mem_nodes hl n).mp h
    refine ⟨x, (objOf_node_iff x _).mpr ⟨fun he => ?_, rfl⟩⟩
    exact ((hwf.2.2.1 x).1 hx).1 he
  · obtain ⟨s, t, h⟩ := h
    obtain ⟨x, hx, rfl, -, -⟩ := (mem_edges hl _ s t).mp h
    exact ⟨x, (objOf_edge_iff x _).mpr ⟨hx, rfl⟩⟩

include hl hwf hG in
theorem eval_condF (N : ℕ) (θ : Cond) (hV : ∀ x ∈ θ.fv, x < N) (v : Fin N → A) :
    (condF N θ).eval v ↔ θ.eval (inst l).graph (omap (objOf l ∘ v)) := by
  induction θ with
  | propEq x k x' k' =>
    have hx : x < N := hV x (by simp [Cond.fv])
    have hx' : x' < N := hV x' (by simp [Cond.fv])
    simp only [condF, hx, hx', and_self, eval_ex1, eval_andL, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, eval_rel1, eval_objMatchF hl,
      eval_numConstF hl _ hwf.1, eval_numEqF hl, Sum.elim_inl, Sum.elim_inr, Cond.eval, omap,
      ↓reduceDIte, Option.some.injEq, exists_and_left, exists_eq_left',
      Function.comp_apply, propOf_eq_some_iff hG, mem_props hl]
    constructor
    · rintro ⟨r, hr, hro, hrk, r', hr', hro', hrk', hc⟩
      exact ⟨_, ⟨r, hr, hro, hrk, rfl⟩, r', hr', hro', hrk', hc.symm⟩
    · rintro ⟨val, ⟨r, hr, hro, hrk, rfl⟩, r', hr', hro', hrk', hc⟩
      exact ⟨r, hr, hro, hrk, r', hr', hro', hrk', hc.symm⟩
  | hasLabel lab x =>
    have hx : x < N := hV x (by simp [Cond.fv])
    simp only [condF, hx, eval_ex1, eval_andL, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, eval_rel1, eval_objMatchF hl,
      eval_numConstF hl _ hwf.1, Sum.elim_inl, Sum.elim_inr, Cond.eval, omap,
      ↓reduceDIte, Option.some.injEq, exists_eq_left', Function.comp_apply, mem_labels hl]
    rfl
  | or θ₁ θ₂ ih₁ ih₂ =>
    simp only [Cond.fv, Finset.mem_union] at hV
    simp only [condF, eval_or, Cond.eval, ih₁ fun x hx => hV x (Or.inl hx),
      ih₂ fun x hx => hV x (Or.inr hx)]
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [Cond.fv, Finset.mem_union] at hV
    simp only [condF, eval_and, Cond.eval, ih₁ fun x hx => hV x (Or.inl hx),
      ih₂ fun x hx => hV x (Or.inr hx)]
  | not θ ih =>
    simp only [condF, eval_not, Cond.eval, ih hV]

/-! #### Repetitions -/

variable {S : Set (Path × Mapping)}

omit [PG.Structure A] in
theorem tc_lift (R : ℕ → ℕ → Prop) (f : A → ℕ) (hrep : ∀ a b, R a b → ∃ x, f x = b) (w : A)
    (t : ℕ) :
    (∃ w', Relation.ReflTransGen (fun a b : Fin 1 → A => R (f (a 0)) (f (b 0)))
      (fun _ => w) (fun _ => w') ∧ f w' = t) ↔ Relation.ReflTransGen R (f w) t := by
  constructor
  · rintro ⟨w', h, rfl⟩
    exact Relation.ReflTransGen.lift (fun a : Fin 1 → A => f (a 0)) (fun a b h => h) _ _ h
  · intro h
    induction h with
    | refl => exact ⟨w, Relation.ReflTransGen.refl, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨w'', h'', hf⟩ := ih
      obtain ⟨x, rfl⟩ := hrep _ _ hbc
      refine ⟨x, h''.tail ?_, rfl⟩
      simp only
      rw [hf]
      exact hbc

include hl in
theorem eval_chainF (hS : ∀ q μ, (q, μ) ∈ S → q.src ∈ (inst l).graph.nodes ∧ q.tgt ∈ (inst l).graph.nodes)
    (e : Fml PG (Fin 2))
    (he : ∀ w : Fin 2 → A, e.eval w ↔ Step1 S (num l pgBitA (w 0)) (num l pgBitA (w 1))) :
    ∀ i (w : Fin 2 → A), (chainF e i).eval w ↔
      NChain (inst l).graph S i (num l pgBitA (w 0)) (num l pgBitA (w 1))
  | 0, w => by
    simp only [chainF, eval_ex1, eval_andL, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, eval_rel1, eval_numEqF hl, Sum.elim_inl, Sum.elim_inr, NChain,
      mem_nodes hl]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨⟨a, ha, h1⟩, h1.symm.trans h2⟩
    · rintro ⟨⟨a, ha, h1⟩, h2⟩
      exact ⟨a, ha, h1, h1.trans h2⟩
  | i + 1, w => by
    simp only [chainF, eval_ex1, eval_and, eval_sub, NChain]
    constructor
    · rintro ⟨a, h1, h2⟩
      rw [he] at h1
      rw [eval_chainF hS e he i] at h2
      exact ⟨_, h1, h2⟩
    · rintro ⟨m, h1, h2⟩
      obtain ⟨q, μ, hq, hsrc, rfl⟩ := h1
      obtain ⟨a, -, ha⟩ := (mem_nodes hl _).mp (hS q μ hq).2
      refine ⟨a, ?_, ?_⟩
      · rw [he]
        change Step1 S _ (num l pgBitA a)
        rw [ha]
        exact ⟨q, μ, hq, hsrc, rfl⟩
      · rw [eval_chainF hS e he i]
        change NChain _ S i (num l pgBitA a) _
        rw [ha]
        exact h2

include hl in
theorem eval_repF (hS : ∀ q μ, (q, μ) ∈ S → q.src ∈ (inst l).graph.nodes ∧ q.tgt ∈ (inst l).graph.nodes)
    (e : Fml PG (Fin 2))
    (he : ∀ w : Fin 2 → A, e.eval w ↔ Step1 S (num l pgBitA (w 0)) (num l pgBitA (w 1)))
    (n : ℕ) (m : Option ℕ) (w : Fin 2 → A) :
    (repF e n m).eval w ↔ ∃ i, n ≤ i ∧ (∀ m', m = some m' → i ≤ m') ∧
      NChain (inst l).graph S i (num l pgBitA (w 0)) (num l pgBitA (w 1)) := by
  rcases m with _ | m
  · simp only [repF, eval_ex1, eval_and, eval_sub, eval_tc, eval_numEqF hl, reduceCtorEq,
      false_imp_iff, implies_true, true_and]
    have hrel : (fun a b : Fin 1 → A =>
        e.eval ((Sum.elim a b) ∘ ![Sum.inl 0, Sum.inr 0])) =
        fun a b => Step1 S (num l pgBitA (a 0)) (num l pgBitA (b 0)) := by
      funext a b
      exact propext (he _)
    rw [hrel, exists_ge_nchain_iff hS]
    constructor
    · rintro ⟨a, h1, a', h2, h3⟩
      rw [eval_chainF hl hS e he] at h1
      refine ⟨num l pgBitA a, h1, ?_⟩
      exact (tc_lift (Step1 S) (num l pgBitA) (fun _ _ h => by
        obtain ⟨q, μ, hq, -, rfl⟩ := h
        obtain ⟨x, -, hx⟩ := (mem_nodes hl _).mp (hS q μ hq).2
        exact ⟨x, hx⟩) a _).mp ⟨a', h2, h3⟩
    · rintro ⟨u, h1, h2⟩
      have hu := nchain_tgt n _ u h1
      obtain ⟨a, -, rfl⟩ := (mem_nodes hl _).mp hu
      obtain ⟨a', h3, h4⟩ := (tc_lift (Step1 S) (num l pgBitA) (fun _ _ h => by
        obtain ⟨q, μ, hq, -, rfl⟩ := h
        obtain ⟨x, -, hx⟩ := (mem_nodes hl _).mp (hS q μ hq).2
        exact ⟨x, hx⟩) a _).mpr h2
      exact ⟨a, (eval_chainF hl hS e he n _).mpr h1, a', h3, h4⟩
  · simp only [repF, eval_orF, eval_chainF hl hS e he, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨j, h⟩
      exact ⟨n + j, by omega, by omega, h⟩
    · rintro ⟨i, h1, h2, h⟩
      refine ⟨⟨i - n, by omega⟩, ?_⟩
      simp only
      rw [Nat.add_sub_cancel' h1]
      exact h

include hl hwf hG in
theorem eval_patF (N : ℕ) : ∀ (π : PathPattern), π.WellFormed → VarsLt N π →
    ∀ v : Fin N ⊕ Fin 2 → A, (patF N π).eval v ↔
      PatSem (inst l).graph N π (num l pgBitA (v vS)) (num l pgBitA (v vT)) (objOf l ∘ v ∘ Sum.inl)
  | .node none, _, _, v => by
    rw [patSem_node_none]
    simp only [patF, eval_ex1, eval_andL, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, eval_rel1, eval_numEqF hl, Sum.elim_inl, Sum.elim_inr,
      mem_nodes hl]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨⟨a, ha, h1⟩, h1.symm.trans h2⟩
    · rintro ⟨⟨a, ha, h1⟩, h2⟩
      exact ⟨a, ha, h1, h1.trans h2⟩
  | .node (some y), _, hV, v => by
    have hy : y < N := hV y rfl
    rw [patSem_node_some y hy]
    simp only [patF, hy, ↓reduceDIte, eval_ex1, eval_andL, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, eval_rel1, eval_numEqF hl, Sum.elim_inl,
      Sum.elim_inr, mem_nodes hl, eval_isNodeObjF hl, Function.comp_apply]
    constructor
    · rintro ⟨a, ha, h1, h2, h3⟩
      exact ⟨⟨a, ha, h1⟩, h1.symm.trans h2, by rw [h3, h1]⟩
    · rintro ⟨⟨a, ha, h1⟩, h2, h3⟩
      exact ⟨a, ha, h1, h1.trans h2, by rw [h3, h1]⟩
  | .fwd none, _, _, v => by
    rw [patSem_fwd_none]
    simp only [patF, eval_ex1, eval_andL, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, eval_rel1, eval_numEqF hl, Sum.elim_inl, Sum.elim_inr,
      mem_edges hl]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨_, a, ha, rfl, h1, h2⟩
    · rintro ⟨e, a, ha, -, h1, h2⟩
      exact ⟨a, ha, h1, h2⟩
  | .fwd (some y), _, hV, v => by
    have hy : y < N := hV y rfl
    rw [patSem_fwd_some y hy]
    simp only [patF, hy, ↓reduceDIte, eval_ex1, eval_andL, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, eval_rel1, eval_numEqF hl, Sum.elim_inl,
      Sum.elim_inr, mem_edges hl, eval_isEdgeObjF hl, Function.comp_apply]
    constructor
    · rintro ⟨a, ha, h1, h2, h3⟩
      exact ⟨_, ⟨a, ha, rfl, h1, h2⟩, h3⟩
    · rintro ⟨e, ⟨a, ha, rfl, h1, h2⟩, h3⟩
      exact ⟨a, ha, h1, h2, h3⟩
  | .bwd none, _, _, v => by
    rw [patSem_bwd_none]
    simp only [patF, eval_ex1, eval_andL, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, eval_rel1, eval_numEqF hl, Sum.elim_inl, Sum.elim_inr,
      mem_edges hl]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨_, a, ha, rfl, h2, h1⟩
    · rintro ⟨e, a, ha, -, h1, h2⟩
      exact ⟨a, ha, h2, h1⟩
  | .bwd (some y), _, hV, v => by
    have hy : y < N := hV y rfl
    rw [patSem_bwd_some y hy]
    simp only [patF, hy, ↓reduceDIte, eval_ex1, eval_andL, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, eval_rel1, eval_numEqF hl, Sum.elim_inl,
      Sum.elim_inr, mem_edges hl, eval_isEdgeObjF hl, Function.comp_apply]
    constructor
    · rintro ⟨a, ha, h1, h2, h3⟩
      exact ⟨_, ⟨a, ha, rfl, h2, h1⟩, h3⟩
    · rintro ⟨e, ⟨a, ha, rfl, h1, h2⟩, h3⟩
      exact ⟨a, ha, h2, h1, h3⟩
  | .concat π₁ π₂, ⟨hw₁, hw₂⟩, ⟨hV₁, hV₂⟩, v => by
    rw [patSem_concat π₁ π₂ hw₁ hw₂ hV₁]
    simp only [patF, eval_ex1, eval_and, eval_sub]
    constructor
    · rintro ⟨a, h₁, h₂⟩
      rw [eval_patF N π₁ hw₁ hV₁] at h₁
      rw [eval_patF N π₂ hw₂ hV₂] at h₂
      exact ⟨num l pgBitA a, h₁, h₂⟩
    · rintro ⟨m, h₁, h₂⟩
      obtain ⟨a, -, rfl⟩ := (mem_nodes hl m).mp (patSem_ends hG h₁).2
      exact ⟨a, (eval_patF N π₁ hw₁ hV₁ _).mpr h₁, (eval_patF N π₂ hw₂ hV₂ _).mpr h₂⟩
  | .disj π₁ π₂, ⟨hfv, hw₁, hw₂⟩, ⟨hV₁, hV₂⟩, v => by
    rw [patSem_disj π₁ π₂ hfv]
    simp only [patF, eval_or, eval_patF N π₁ hw₁ hV₁, eval_patF N π₂ hw₂ hV₂]
  | .filter π θ, ⟨hθ, hw⟩, ⟨hV, hVθ⟩, v => by
    rw [patSem_filter π θ hθ (varsLt_fv π hV)]
    simp only [patF, eval_and, eval_sub, eval_patF N π hw hV, eval_condF hl hwf hG N θ hVθ]
  | .rep π n m, ⟨_, hw⟩, hV, v => by
    rw [patSem_rep hG]
    have hS := fun q μ (h : (q, μ) ∈ π.sem (inst l).graph) => sem_ends hG π q μ h
    simp only [patF, eval_sub]
    refine eval_repF hl hS _ ?_ n m _
    intro w
    simp only [exF, eval_ex, eval_sub]
    constructor
    · rintro ⟨ξ, h⟩
      rw [eval_patF N π hw hV] at h
      obtain ⟨p, μ, hp, hs, ht, -⟩ := h
      exact ⟨p, μ, hp, hs, ht⟩
    · rintro ⟨q, μ, hq, hs, ht⟩
      classical
      let ξ : Fin N → A := fun x =>
        if h : (μ x).isSome then
          Classical.choose (exists_objOf hl hwf (sem_obj π q μ hq x _ (Option.some_get h).symm))
        else w 0
      refine ⟨ξ, (eval_patF N π hw hV _).mpr ⟨q, μ, hq, hs, ht, fun x hx hfv => ?_⟩⟩
      have hsome := (sem_dom π hw q μ hq x).mpr hfv
      change μ x = some (objOf l (ξ ⟨x, hx⟩))
      simp only [ξ, hsome, ↓reduceDIte]
      rw [Classical.choose_spec (exists_objOf hl hwf (sem_obj π q μ hq x _
        (Option.some_get hsome).symm)), Option.some_get]

end Correct

end GQLProof
