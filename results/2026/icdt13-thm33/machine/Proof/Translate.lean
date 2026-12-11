import Proof.FORun
import Proof.GQLSem

/-!
# Translation of restrictor-free GQL into FO(TC) (Lemma 1 of the paper)

The translation is stated over an abstract representation of a property graph in a word
structure: a partial map `val` from elements to values, and formulas for equality of values,
nodes, edges, properties and labels.
-/

namespace Proof

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator Problem

/-- The formulas used by the translation. -/
structure GFm : Type 1 where
  same : {α : Type} → α → α → Fm α
  isNode : {α : Type} → α → Fm α
  edge : {α : Type} → α → α → α → Fm α
  prop : Key → {α : Type} → α → α → Fm α
  label : Label → {α : Type} → α → Fm α

/-- A representation of the property graph `G` in the structure `M`. -/
structure GRep (M : Ordered.Structure wordLang) (G : Graph) : Type 1 extends GFm where
  val : Fin M.size → Option Value
  same_spec : ∀ {α : Type} (v : α → Fin M.size) (x y : α),
    Rl M (same x y) v ↔ ∃ a, val (v x) = some a ∧ val (v y) = some a
  isNode_spec : ∀ {α : Type} (v : α → Fin M.size) (x : α),
    Rl M (isNode x) v ↔ ∃ n ∈ G.nodes, val (v x) = some (.node n)
  edge_spec : ∀ {α : Type} (v : α → Fin M.size) (x y z : α),
    Rl M (edge x y z) v ↔ ∃ e s t, (e, s, t) ∈ G.edges ∧ val (v x) = some (.edge e) ∧
      val (v y) = some (.node s) ∧ val (v z) = some (.node t)
  prop_spec : ∀ (k : Key) {α : Type} (v : α → Fin M.size) (x y : α),
    Rl M (prop k x y) v ↔ ∃ o d, (o, k, d) ∈ G.props ∧ val (v x) = some o.toValue ∧
      val (v y) = some (.data d)
  label_spec : ∀ (l : Label) {α : Type} (v : α → Fin M.size) (x : α),
    Rl M (label l x) v ↔ ∃ o, (o, l) ∈ G.labels ∧ val (v x) = some o.toValue
  surj : ∀ a, ValIn G a → ∃ x, val x = some a

/-! ### Relabeling helpers -/

/-- Bind the variable `n`. -/
def updN (n : ℕ) : ℕ → Option ℕ := fun k => if k = n then none else some k

theorem elim_comp_updN {A : Type} (v : ℕ → A) (a : A) (n : ℕ) :
    (fun o => Option.elim o a v) ∘ updN n = Function.update v n a := by
  funext k
  simp only [Function.comp_apply, updN, Function.update]
  split <;> simp_all

theorem rl_ex_updN (M : Ordered.Structure wordLang) (φ : Fm (Option ℕ)) (v : ℕ → Fin M.size) :
    Rl M (fEx φ) v ↔ ∃ a, Rl M φ (fun o => Option.elim o a v) := rl_ex M v φ

theorem Obj.toValue_injective : Function.Injective Obj.toValue := by
  intro a b h; cases a <;> cases b <;> simp_all [Obj.toValue]

/-- A bound on the variables of a pattern. -/
def vbound (π : PathPattern) : ℕ := π.fv.sup id + 1

theorem lt_vbound {π : PathPattern} {x : Var} (hx : x ∈ π.fv) : x < vbound π := by
  have : id x ≤ π.fv.sup id := Finset.le_sup (f := id) hx
  exact Nat.lt_succ_of_le this

/-- Embedding the variables of a pattern into `ℕ ⊕ Fin B`: the endpoints stay, the pattern
variables are quantified. -/
def stepMap (B : ℕ) (k : ℕ) : ℕ ⊕ Fin (B + 1) :=
  if k < 2 then .inl k else .inr ⟨min (k - 2) B, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

variable {M : Ordered.Structure wordLang} {G : Graph} (F : GFm)

/-! ### The translation -/

section Defs

/-- Conditions: the variable `x` is `x + 2`. -/
def trC : Cond → Fm ℕ
  | .propEq x k x' k' => fEx (fEx (fAnd (F.prop k (some (some (x + 2))) (some none))
      (fAnd (F.prop k' (some (some (x' + 2))) none) (F.same (some none) none))))
  | .hasLabel l x => F.label l (x + 2)
  | .or θ₁ θ₂ => fOr (trC θ₁) (trC θ₂)
  | .and θ₁ θ₂ => fAnd (trC θ₁) (trC θ₂)
  | .not θ => fNot (trC θ)

/-- One step of a repetition, from `0` to `1`, forgetting the pattern variables. -/
def stepF (φ : Fm ℕ) (B : ℕ) : Fm ℕ := exFin (B + 1) (φ.relabel (stepMap B))

/-- `R^(i+1)` from `0` to `1`. -/
def posF (σ : Fm ℕ) : ℕ → Fm ℕ
  | 0 => σ
  | i + 1 => fEx (fAnd (σ.relabel (updN 1)) ((posF σ i).relabel (updN 0)))

/-- `R^i` from `0` to `1`. -/
def powF (σ : Fm ℕ) : ℕ → Fm ℕ
  | 0 => fAnd (F.isNode 0) (F.same 0 1)
  | i + 1 => posF σ i

/-- The tuple index of `Fin (2 * 1)`. -/
def tcMap {β : Type} (k : ℕ) : β ⊕ Fin (2 * 1) :=
  if k = 0 then .inr ⟨0, by decide⟩ else .inr ⟨1, by decide⟩

/-- The transitive closure of `σ` from `0` to `1`. -/
def plusF (σ : Fm ℕ) : Fm ℕ :=
  fEx (fAnd (σ.relabel (updN 1)) (TC.tc (k := 1) (σ.relabel tcMap)
    (TC.pair ![Term.var none] ![Term.var (some 1)])))

/-- Repetitions. -/
def repF (σ : Fm ℕ) (n : ℕ) : Option ℕ → Fm ℕ
  | some m => fBigOr (List.range' n (m + 1 - n)) (powF F σ)
  | none => fEx (fAnd ((powF F σ n).relabel (updN 1))
      (fOr ((F.same 0 1).relabel (updN 0)) ((plusF σ).relabel (updN 0))))

/-- Path patterns: `0` is the source, `1` the target, `x + 2` the variable `x`. -/
def tr : PathPattern → Fm ℕ
  | .node none => fAnd (F.isNode 0) (F.same 0 1)
  | .node (some x) => fAnd (F.isNode 0) (fAnd (F.same 0 1) (F.same 0 (x + 2)))
  | .fwd none => fEx (F.edge none (some 0) (some 1))
  | .fwd (some x) => F.edge (x + 2) 0 1
  | .bwd none => fEx (F.edge none (some 1) (some 0))
  | .bwd (some x) => F.edge (x + 2) 1 0
  | .concat π₁ π₂ => fEx (fAnd ((tr π₁).relabel (updN 1)) ((tr π₂).relabel (updN 0)))
  | .disj π₁ π₂ => fOr (tr π₁) (tr π₂)
  | .rep π n m => repF F (stepF (tr π) (vbound π)) n m
  | .filter π θ => fAnd (tr π) (trC F θ)

end Defs

/-! ### Correctness -/

section Correct

variable {R : GRep M G}

theorem rl_relabel_updN (φ : Fm ℕ) (n : ℕ) (v : ℕ → Fin M.size) (a : Fin M.size) :
    Rl M (φ.relabel (updN n)) (fun o => Option.elim o a v) ↔ Rl M φ (Function.update v n a) := by
  rw [rl_relabel, elim_comp_updN]

theorem val_toValue_inj {o o' : Obj} {x : Fin M.size} (h : R.val x = some o.toValue)
    (h' : R.val x = some o'.toValue) : o = o' :=
  Obj.toValue_injective (Option.some_inj.mp (h.symm.trans h'))

theorem rl_trC (hG : G.WellFormed) : ∀ (θ : Cond) (μ : Mapping) (v : ℕ → Fin M.size),
    (∀ x ∈ θ.fv, ∃ o, μ x = some o ∧ R.val (v (x + 2)) = some o.toValue) →
    (Rl M (trC R.toGFm θ) v ↔ θ.eval G μ)
  | .propEq x k x' k', μ, v, hμ => by
    obtain ⟨ox, hx, hvx⟩ := hμ x (by simp [Cond.fv])
    obtain ⟨ox', hx', hvx'⟩ := hμ x' (by simp [Cond.fv])
    simp only [trC, rl_ex, rl_and, R.prop_spec, R.same_spec, Option.elim, Cond.eval]
    constructor
    · rintro ⟨a, b, ⟨o, d, hd, ho, ha⟩, ⟨o', d', hd', ho', hb⟩, c, hac, hbc⟩
      have e1 := val_toValue_inj hvx ho
      have e2 := val_toValue_inj hvx' ho'
      subst e1 e2
      have e1 := Option.some_inj.mp (ha.symm.trans hac)
      have e2 := Option.some_inj.mp (hb.symm.trans hbc)
      have : d = d' := Value.data.inj (e1.trans e2.symm)
      subst this
      exact ⟨ox, ox', d, hx, hx', (propOf_eq_some_iff hG _ _ _).mpr hd,
        (propOf_eq_some_iff hG _ _ _).mpr hd'⟩
    · rintro ⟨o, o', d, h1, h2, h3, h4⟩
      rw [hx] at h1; cases h1
      rw [hx'] at h2; cases h2
      have hd := (propOf_eq_some_iff hG _ _ _).mp h3
      have hd' := (propOf_eq_some_iff hG _ _ _).mp h4
      obtain ⟨p, hp⟩ := R.surj (.data d) ⟨_, _, hd⟩
      exact ⟨p, p, ⟨_, d, hd, hvx, hp⟩, ⟨_, d, hd', hvx', hp⟩, _, hp, hp⟩
  | .hasLabel l x, μ, v, hμ => by
    obtain ⟨ox, hx, hvx⟩ := hμ x (by simp [Cond.fv])
    simp only [trC, R.label_spec, Cond.eval]
    constructor
    · rintro ⟨o, ho, hv⟩
      have := val_toValue_inj hvx hv; subst this
      exact ⟨ox, hx, ho⟩
    · rintro ⟨o, ho, hl⟩
      rw [hx] at ho; cases ho
      exact ⟨ox, hl, hvx⟩
  | .or θ₁ θ₂, μ, v, hμ => by
    simp only [trC, rl_or, Cond.eval]
    rw [rl_trC hG θ₁ μ v (fun x hx => hμ x (by simp [Cond.fv, hx])),
      rl_trC hG θ₂ μ v (fun x hx => hμ x (by simp [Cond.fv, hx]))]
  | .and θ₁ θ₂, μ, v, hμ => by
    simp only [trC, rl_and, Cond.eval]
    rw [rl_trC hG θ₁ μ v (fun x hx => hμ x (by simp [Cond.fv, hx])),
      rl_trC hG θ₂ μ v (fun x hx => hμ x (by simp [Cond.fv, hx]))]
  | .not θ, μ, v, hμ => by
    simp only [trC, rl_not, Cond.eval]
    rw [rl_trC hG θ μ v (fun x hx => hμ x (by simp [Cond.fv, hx]))]

/-- The specification of a step formula from `0` to `1` for the relation `Rel`. -/
abbrev StepSpec (R : GRep M G) (σ : Fm ℕ) (Rel : ℕ → ℕ → Prop) : Prop :=
  ∀ v : ℕ → Fin M.size, Rl M σ v ↔
    ∃ s t, Rel s t ∧ R.val (v 0) = some (.node s) ∧ R.val (v 1) = some (.node t)

theorem node_pos (n : ℕ) (hn : n ∈ G.nodes) : ∃ x, R.val x = some (.node n) := R.surj _ hn

theorem rl_posF {σ : Fm ℕ} {Rel : ℕ → ℕ → Prop} (hσ : StepSpec R σ Rel)
    (hRel : ∀ s t, Rel s t → s ∈ G.nodes ∧ t ∈ G.nodes) :
    ∀ i, StepSpec R (posF σ i) (RelPos Rel i) := by
  intro i
  induction i with
  | zero => exact hσ
  | succ i ih =>
    intro v
    unfold StepSpec at hσ ih
    simp only [posF, rl_ex, rl_and, rl_relabel_updN, hσ, ih]
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
      Function.update_of_ne, zero_ne_one]
    constructor
    · rintro ⟨m, ⟨s, mid, h1, hs, hm⟩, ⟨mid', t, h2, hm', ht⟩⟩
      rw [hm] at hm'; cases hm'
      exact ⟨s, t, ⟨mid, h1, h2⟩, hs, ht⟩
    · rintro ⟨s, t, ⟨mid, h1, h2⟩, hs, ht⟩
      obtain ⟨m, hm⟩ := node_pos (R := R) mid (hRel _ _ h1).2
      exact ⟨m, ⟨s, mid, h1, hs, hm⟩, ⟨mid, t, h2, hm, ht⟩⟩

theorem relPos_nodes {Rel : ℕ → ℕ → Prop} (hRel : ∀ s t, Rel s t → s ∈ G.nodes ∧ t ∈ G.nodes) :
    ∀ i s t, RelPos Rel i s t → s ∈ G.nodes ∧ t ∈ G.nodes
  | 0, s, t, h => hRel s t h
  | i + 1, s, t, ⟨mid, h1, h2⟩ => ⟨(hRel _ _ h1).1, (relPos_nodes hRel i mid t h2).2⟩

theorem rl_powF {σ : Fm ℕ} {Rel : ℕ → ℕ → Prop} (hσ : StepSpec R σ Rel)
    (hRel : ∀ s t, Rel s t → s ∈ G.nodes ∧ t ∈ G.nodes) :
    ∀ i, StepSpec R (powF R.toGFm σ i) (RelPow G Rel i) := by
  intro i
  cases i with
  | zero =>
    intro v
    simp only [powF, rl_and, R.isNode_spec, R.same_spec, RelPow]
    constructor
    · rintro ⟨⟨n, hn, h0⟩, a, ha, hb⟩
      rw [h0] at ha; cases ha
      exact ⟨n, n, ⟨hn, rfl⟩, h0, hb⟩
    · rintro ⟨s, t, ⟨hs, ht⟩, h0, h1⟩
      rw [ht] at h1
      exact ⟨⟨s, hs, h0⟩, _, h0, h1⟩
  | succ i => exact rl_posF hσ hRel i

theorem rl_plusF {σ : Fm ℕ} {Rel : ℕ → ℕ → Prop} (hσ : StepSpec R σ Rel)
    (hRel : ∀ s t, Rel s t → s ∈ G.nodes ∧ t ∈ G.nodes) :
    StepSpec R (plusF σ) (Relation.TransGen Rel) := by
  intro v
  unfold StepSpec at hσ
  simp only [plusF, rl_ex, rl_and, rl_relabel_updN, hσ, rl_tc]
  simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
  -- the closure relation on singletons
  have hstep : ∀ (v' : Option ℕ → Fin M.size) (us vs : Fin 1 → Fin M.size),
      Rl M (σ.relabel tcMap) (Sum.elim v' (TC.pair us vs)) ↔
        ∃ s t, Rel s t ∧ R.val (us 0) = some (.node s) ∧ R.val (vs 0) = some (.node t) := by
    intro v' us vs
    rw [rl_relabel, hσ]
    rfl
  simp only [hstep]
  constructor
  · rintro ⟨m, ⟨s, mid, h1, hs, hm⟩, hr⟩
    -- every tuple reached has a node value reachable from `mid`
    have key : ∀ b : Fin 1 → Fin M.size, Relation.ReflTransGen (fun us vs : Fin 1 → Fin M.size =>
        ∃ s t, Rel s t ∧ R.val (us 0) = some (.node s) ∧ R.val (vs 0) = some (.node t))
        (fun i => (![(Term.var none : Lw.Term (Option ℕ))] i).realize
          (fun o => Option.elim o m v)) b →
        ∃ t, Relation.ReflTransGen Rel mid t ∧ R.val (b 0) = some (.node t) := by
      intro b hb
      induction hb with
      | refl => exact ⟨mid, .refl, by simpa using hm⟩
      | tail _ hst ih =>
        obtain ⟨t', h1', h2'⟩ := ih
        obtain ⟨a, b', hab, ha, hb'⟩ := hst
        rw [h2'] at ha; cases ha
        exact ⟨b', h1'.tail hab, hb'⟩
    obtain ⟨t, ht, hv⟩ := key _ hr
    exact ⟨s, t, Relation.TransGen.head' h1 ht, hs, by simpa using hv⟩
  · rintro ⟨s, t, hst, hs, ht⟩
    have key : ∀ t, Relation.TransGen Rel s t → ∀ q : Fin M.size, R.val q = some (.node t) →
        ∃ m, (∃ s' mid, Rel s' mid ∧ R.val (v 0) = some (.node s') ∧
          R.val m = some (.node mid)) ∧
        Relation.ReflTransGen (fun us vs : Fin 1 → Fin M.size =>
          ∃ s t, Rel s t ∧ R.val (us 0) = some (.node s) ∧ R.val (vs 0) = some (.node t))
          ![m] ![q] := by
      intro t hst
      induction hst with
      | single h => intro q hq; exact ⟨q, ⟨s, _, h, hs, hq⟩, .refl⟩
      | tail _ hyt ih =>
        intro q hq
        obtain ⟨qy, hqy⟩ := node_pos (R := R) _ (hRel _ _ hyt).1
        obtain ⟨m, hm, hr⟩ := ih qy hqy
        exact ⟨m, hm, hr.tail ⟨_, _, hyt, hqy, hq⟩⟩
    obtain ⟨m, hm, hr⟩ := key t hst (v 1) ht
    refine ⟨m, hm, ?_⟩
    convert hr using 1
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i; rfl

/-- The specification of the translation of a pattern. -/
abbrev TrOK (R : GRep M G) (π : PathPattern) (φ : Fm ℕ) : Prop :=
  ∀ v : ℕ → Fin M.size, Rl M φ v ↔ ∃ s t μ, (s, t, μ) ∈ PS G π ∧
    R.val (v 0) = some (.node s) ∧ R.val (v 1) = some (.node t) ∧
    ∀ x ∈ π.fv, ∃ o, μ x = some o ∧ R.val (v (x + 2)) = some o.toValue

theorem R1_nodes (hG : G.WellFormed) (π : PathPattern) :
    ∀ s t, R1 G π s t → s ∈ G.nodes ∧ t ∈ G.nodes := by
  rintro s t ⟨μ, h⟩; exact PS_endpoints hG h

theorem stepMap_var {B : ℕ} {x : ℕ} (hx : x < B + 1) :
    stepMap B (x + 2) = .inr ⟨x, hx⟩ := by
  simp only [stepMap, show ¬ (x + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel]
  congr 2
  exact Nat.min_eq_left (Nat.le_of_lt_succ hx)

theorem rl_stepF {π : PathPattern} (hπ : π.WellFormed) {φ : Fm ℕ} (hφ : TrOK R π φ) :
    StepSpec R (stepF φ (vbound π)) (R1 G π) := by
  intro v
  unfold stepF
  rw [rl_exFin]
  simp only [rl_relabel]
  have e0 : ∀ u : Fin (vbound π + 1) → Fin M.size,
      (Sum.elim v u ∘ stepMap (vbound π)) 0 = v 0 := fun u => rfl
  have e1 : ∀ u : Fin (vbound π + 1) → Fin M.size,
      (Sum.elim v u ∘ stepMap (vbound π)) 1 = v 1 := fun u => rfl
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨s, t, μ, hPS, h0, h1, -⟩ := (hφ _).mp h
    exact ⟨s, t, ⟨μ, hPS⟩, by rwa [e0] at h0, by rwa [e1] at h1⟩
  · rintro ⟨s, t, ⟨μ, hPS⟩, h0, h1⟩
    have hpos : ∀ x : Var, ∃ p : Fin M.size, ∀ o, μ x = some o → R.val p = some o.toValue := by
      intro x
      cases hx : μ x with
      | none => exact ⟨v 0, fun o h => by simp at h⟩
      | some o =>
        obtain ⟨p, hp⟩ := R.surj _ (PS_objIn hPS x o hx).valIn
        exact ⟨p, fun o' h => by cases h; exact hp⟩
    choose f hf using hpos
    refine ⟨fun j => f j.val, (hφ _).mpr ⟨s, t, μ, hPS, by rw [e0]; exact h0, by rw [e1]; exact h1,
      fun x hx => ?_⟩⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ((PS_dom hπ hPS x).mpr hx)
    have hxB : x < vbound π + 1 := Nat.lt_succ_of_lt (lt_vbound hx)
    refine ⟨o, ho, ?_⟩
    simp only [Function.comp_apply, stepMap_var hxB, Sum.elim_inr]
    exact hf x o ho

theorem relPow_nodes {Rel : ℕ → ℕ → Prop} (hRel : ∀ s t, Rel s t → s ∈ G.nodes ∧ t ∈ G.nodes) :
    ∀ i s t, RelPow G Rel i s t → s ∈ G.nodes ∧ t ∈ G.nodes
  | 0, s, t, ⟨hs, ht⟩ => ⟨hs, ht ▸ hs⟩
  | i + 1, s, t, h => relPos_nodes hRel i s t h

theorem relPow_tail {Rel : ℕ → ℕ → Prop} (hRel : ∀ s t, Rel s t → s ∈ G.nodes ∧ t ∈ G.nodes)
    (n s t : ℕ) : (∃ i, n ≤ i ∧ RelPow G Rel i s t) ↔
      ∃ mid, RelPow G Rel n s mid ∧ (mid = t ∨ Relation.TransGen Rel mid t) := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨t, h, Or.inl rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      cases n with
      | zero =>
        have hs := (relPow_nodes hRel _ _ _ h).1
        simp only [Nat.zero_add] at h
        exact ⟨s, ⟨hs, rfl⟩, Or.inr ((relPos_iff_transGen Rel s t).mpr ⟨j, h⟩)⟩
      | succ n' =>
        change RelPos Rel (n' + 1 + j) s t at h
        rw [show n' + 1 + j = n' + j + 1 by omega] at h
        obtain ⟨mid, h1, h2⟩ := (relPos_comp Rel n' j s t).mpr h
        exact ⟨mid, h1, Or.inr ((relPos_iff_transGen Rel mid t).mpr ⟨j, h2⟩)⟩
  · rintro ⟨mid, h1, rfl | h2⟩
    · exact ⟨n, le_rfl, h1⟩
    · obtain ⟨j, hj⟩ := (relPos_iff_transGen Rel mid t).mp h2
      cases n with
      | zero =>
        obtain ⟨_, rfl⟩ := h1
        exact ⟨j + 1, Nat.zero_le _, hj⟩
      | succ n' =>
        exact ⟨n' + j + 2, by omega, (relPos_comp Rel n' j s t).mp ⟨mid, h1, hj⟩⟩

theorem rl_repF {σ : Fm ℕ} {Rel : ℕ → ℕ → Prop} (hσ : StepSpec R σ Rel)
    (hRel : ∀ s t, Rel s t → s ∈ G.nodes ∧ t ∈ G.nodes) (n : ℕ) (m : Option ℕ) :
    StepSpec R (repF R.toGFm σ n m)
      (fun s t => ∃ i, n ≤ i ∧ (∀ m', m = some m' → i ≤ m') ∧ RelPow G Rel i s t) := by
  have hpow := rl_powF hσ hRel
  intro v
  cases m with
  | some m =>
    simp only [repF, rl_bigOr, List.mem_range', hpow]
    constructor
    · rintro ⟨i, ⟨j, hj, rfl⟩, s, t, h, h0, h1⟩
      exact ⟨s, t, ⟨n + 1 * j, by omega, fun m' hm => by cases hm; omega, h⟩, h0, h1⟩
    · rintro ⟨s, t, ⟨i, hi, hm, h⟩, h0, h1⟩
      have := hm m rfl
      exact ⟨i, ⟨i - n, by omega, by omega⟩, s, t, h, h0, h1⟩
  | none =>
    simp only [repF, rl_ex, rl_and, rl_or, rl_relabel_updN, hpow, R.same_spec, rl_plusF hσ hRel]
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
      Function.update_of_ne, zero_ne_one, reduceCtorEq, false_imp_iff, implies_true, true_and]
    constructor
    · rintro ⟨a, ⟨s, mid, hp, hs, ha⟩, h⟩
      refine ⟨s, ?_⟩
      rcases h with ⟨c, hc1, hc2⟩ | ⟨mid', t, ht, hm', h1⟩
      · rw [ha] at hc1; cases hc1
        exact ⟨mid, (relPow_tail hRel n s mid).mpr ⟨mid, hp, Or.inl rfl⟩, hs, hc2⟩
      · rw [ha] at hm'; cases hm'
        exact ⟨t, (relPow_tail hRel n s t).mpr ⟨mid, hp, Or.inr ht⟩, hs, h1⟩
    · rintro ⟨s, t, hi, hs, ht⟩
      obtain ⟨mid, hp, hmid⟩ := (relPow_tail hRel n s t).mp hi
      obtain ⟨a, ha⟩ := node_pos (R := R) mid (relPow_nodes hRel n s mid hp).2
      refine ⟨a, ⟨s, mid, hp, hs, ha⟩, ?_⟩
      rcases hmid with rfl | h2
      · exact Or.inl ⟨_, ha, ht⟩
      · exact Or.inr ⟨mid, t, h2, ha, ht⟩

theorem update_ne' {A : Type} (v : ℕ → A) {n k : ℕ} (a : A) (h : k ≠ n) :
    Function.update v n a k = v k := Function.update_of_ne h a v

theorem tr_ok (hG : G.WellFormed) : ∀ π : PathPattern, π.WellFormed → TrOK R π (tr R.toGFm π)
  | .node none, _ => by
    intro v
    simp only [tr, rl_and, R.isNode_spec, R.same_spec, mem_PS_node, fv_node, optFv,
      Finset.notMem_empty, false_imp_iff, implies_true, and_true]
    constructor
    · rintro ⟨⟨n, hn, h0⟩, c, hc0, hc1⟩
      rw [h0] at hc0; cases hc0
      exact ⟨n, n, _, ⟨hn, rfl, rfl⟩, h0, hc1⟩
    · rintro ⟨s, t, μ, ⟨hs, ht, -⟩, h0, h1⟩
      rw [ht] at h1
      exact ⟨⟨s, hs, h0⟩, _, h0, h1⟩
  | .node (some x), _ => by
    intro v
    simp only [tr, rl_and, R.isNode_spec, R.same_spec, mem_PS_node, fv_node, optFv,
      Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨⟨n, hn, h0⟩, ⟨c, hc0, hc1⟩, ⟨c', hc0', hc1'⟩⟩
      rw [h0] at hc0 hc0'; cases hc0; cases hc0'
      exact ⟨n, n, _, ⟨hn, rfl, rfl⟩, h0, hc1, .node n, by simp [Mapping.bind], hc1'⟩
    · rintro ⟨s, t, μ, ⟨hs, ht, hμ⟩, h0, h1, o, ho, hx⟩
      rw [ht] at h1; rw [hμ] at ho
      simp [Mapping.bind] at ho; subst ho
      exact ⟨⟨s, hs, h0⟩, ⟨_, h0, h1⟩, ⟨_, h0, hx⟩⟩
  | .fwd none, _ => by
    intro v
    simp only [tr, rl_ex, R.edge_spec, mem_PS_fwd, fv_fwd, optFv, Finset.notMem_empty,
      false_imp_iff, implies_true, and_true, Option.elim]
    constructor
    · rintro ⟨a, e, s, t, he, -, h0, h1⟩
      exact ⟨s, t, _, ⟨e, he, rfl⟩, h0, h1⟩
    · rintro ⟨s, t, μ, ⟨e, he, -⟩, h0, h1⟩
      obtain ⟨a, ha⟩ := R.surj (.edge e) ⟨s, t, he⟩
      exact ⟨a, e, s, t, he, ha, h0, h1⟩
  | .fwd (some x), _ => by
    intro v
    simp only [tr, R.edge_spec, mem_PS_fwd, fv_fwd, optFv, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨e, s, t, he, hx, h0, h1⟩
      exact ⟨s, t, _, ⟨e, he, rfl⟩, h0, h1, .edge e, by simp [Mapping.bind], hx⟩
    · rintro ⟨s, t, μ, ⟨e, he, rfl⟩, h0, h1, o, ho, hx⟩
      simp [Mapping.bind] at ho; subst ho
      exact ⟨e, s, t, he, hx, h0, h1⟩
  | .bwd none, _ => by
    intro v
    simp only [tr, rl_ex, R.edge_spec, mem_PS_bwd, fv_bwd, optFv, Finset.notMem_empty,
      false_imp_iff, implies_true, and_true, Option.elim]
    constructor
    · rintro ⟨a, e, s, t, he, -, h1, h0⟩
      exact ⟨t, s, _, ⟨e, he, rfl⟩, h0, h1⟩
    · rintro ⟨s, t, μ, ⟨e, he, -⟩, h0, h1⟩
      obtain ⟨a, ha⟩ := R.surj (.edge e) ⟨t, s, he⟩
      exact ⟨a, e, t, s, he, ha, h1, h0⟩
  | .bwd (some x), _ => by
    intro v
    simp only [tr, R.edge_spec, mem_PS_bwd, fv_bwd, optFv, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨e, s, t, he, hx, h1, h0⟩
      exact ⟨t, s, _, ⟨e, he, rfl⟩, h0, h1, .edge e, by simp [Mapping.bind], hx⟩
    · rintro ⟨s, t, μ, ⟨e, he, rfl⟩, h0, h1, o, ho, hx⟩
      simp [Mapping.bind] at ho; subst ho
      exact ⟨e, t, s, he, hx, h1, h0⟩
  | .concat π₁ π₂, hw => by
    intro v
    have ih₁ := tr_ok hG π₁ hw.1
    have ih₂ := tr_ok hG π₂ hw.2
    simp only [tr, rl_ex, rl_and, rl_relabel_updN, ih₁, ih₂, mem_PS_concat]
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
      Function.update_of_ne, zero_ne_one, show ∀ x : ℕ, x + 2 ≠ 1 from fun x => by omega,
      show ∀ x : ℕ, x + 2 ≠ 0 from fun x => by omega]
    constructor
    · rintro ⟨a, ⟨s, m, μ₁, h₁, h0, hm, hx₁⟩, ⟨m', t, μ₂, h₂, hm', h1, hx₂⟩⟩
      rw [hm] at hm'; cases hm'
      have hc : Mapping.Compat μ₁ μ₂ := by
        intro x o₁ o₂ e₁ e₂
        have hx1 := (PS_dom hw.1 h₁ x).mp (by simp [e₁])
        have hx2 := (PS_dom hw.2 h₂ x).mp (by simp [e₂])
        obtain ⟨o, eo, ho⟩ := hx₁ x hx1
        obtain ⟨o', eo', ho'⟩ := hx₂ x hx2
        rw [e₁] at eo; cases eo; rw [e₂] at eo'; cases eo'
        exact val_toValue_inj ho ho'
      refine ⟨s, t, _, ⟨m, μ₁, μ₂, h₁, h₂, hc, rfl⟩, h0, h1, fun x hx => ?_⟩
      simp only [PathPattern.fv, Finset.mem_union] at hx
      rw [Mapping.join_apply]
      rcases hx with hx | hx
      · obtain ⟨o, eo, ho⟩ := hx₁ x hx
        exact ⟨o, by simp [eo], ho⟩
      · obtain ⟨o, eo, ho⟩ := hx₂ x hx
        cases e : μ₁ x with
        | none => exact ⟨o, by simp [eo], ho⟩
        | some o' =>
          have := hc x o' o e eo
          subst this
          exact ⟨o', by simp, ho⟩
    · rintro ⟨s, t, μ, ⟨m, μ₁, μ₂, h₁, h₂, hc, rfl⟩, h0, h1, hx⟩
      obtain ⟨a, ha⟩ := node_pos (R := R) m (PS_endpoints hG h₁).2
      refine ⟨a, ⟨s, m, μ₁, h₁, h0, ha, fun x hx1 => ?_⟩, ⟨m, t, μ₂, h₂, ha, h1, fun x hx2 => ?_⟩⟩
      · obtain ⟨o, eo⟩ := Option.isSome_iff_exists.mp ((PS_dom hw.1 h₁ x).mpr hx1)
        obtain ⟨o', eo', ho'⟩ := hx x (by simp [PathPattern.fv, hx1])
        rw [Mapping.join_apply, eo] at eo'
        simp at eo'; subst eo'
        exact ⟨o, eo, ho'⟩
      · obtain ⟨o, eo⟩ := Option.isSome_iff_exists.mp ((PS_dom hw.2 h₂ x).mpr hx2)
        obtain ⟨o', eo', ho'⟩ := hx x (by simp [PathPattern.fv, hx2])
        rw [Mapping.join_apply] at eo'
        cases e : μ₁ x with
        | none => rw [e, eo] at eo'; simp at eo'; subst eo'; exact ⟨o, eo, ho'⟩
        | some o₁ =>
          rw [e] at eo'; simp at eo'; subst eo'
          have := hc x _ o e eo; subst this
          exact ⟨_, eo, ho'⟩
  | .disj π₁ π₂, hw => by
    intro v
    have ih₁ := tr_ok hG π₁ hw.2.1
    have ih₂ := tr_ok hG π₂ hw.2.2
    simp only [tr, rl_or, ih₁, ih₂, mem_PS_disj, PathPattern.fv]
    rw [← hw.1]
    constructor
    · rintro (⟨s, t, μ, h, rest⟩ | ⟨s, t, μ, h, rest⟩)
      · exact ⟨s, t, μ, Or.inl h, rest⟩
      · exact ⟨s, t, μ, Or.inr h, rest⟩
    · rintro ⟨s, t, μ, h | h, rest⟩
      · exact Or.inl ⟨s, t, μ, h, rest⟩
      · exact Or.inr ⟨s, t, μ, h, rest⟩
  | .rep π n m, hw => by
    intro v
    have ih := tr_ok hG π hw.2
    have hspec := rl_repF (rl_stepF (R := R) hw.2 ih) (R1_nodes hG π) n m
    simp only [tr]
    rw [hspec v]
    simp only [mem_PS_rep, PathPattern.fv, Finset.notMem_empty, false_imp_iff, implies_true,
      and_true]
    constructor
    · rintro ⟨s, t, hi, h0, h1⟩
      exact ⟨s, t, _, ⟨rfl, hi⟩, h0, h1⟩
    · rintro ⟨s, t, μ, ⟨-, hi⟩, h0, h1⟩
      exact ⟨s, t, hi, h0, h1⟩
  | .filter π θ, hw => by
    intro v
    have ih := tr_ok hG π hw.2
    simp only [tr, rl_and, ih, mem_PS_filter, PathPattern.fv]
    constructor
    · rintro ⟨⟨s, t, μ, h, h0, h1, hx⟩, hθ⟩
      refine ⟨s, t, μ, ⟨h, ?_⟩, h0, h1, hx⟩
      exact (rl_trC hG θ μ v (fun x hx' => hx x (hw.1 hx'))).mp hθ
    · rintro ⟨s, t, μ, ⟨h, hθ⟩, h0, h1, hx⟩
      exact ⟨⟨s, t, μ, h, h0, h1, hx⟩,
        (rl_trC hG θ μ v (fun x hx' => hx x (hw.1 hx'))).mpr hθ⟩

end Correct

/-! ### Queries -/

section Queries

/-- The pattern variables of an output pattern, below `B + 2`. -/
def pmap (B : ℕ) (k : ℕ) : Attr ⊕ Fin (B + 2) := .inr ⟨min k (B + 1), by omega⟩

/-- The constraint of an attribute of an output pattern. -/
def attrF (π : PathPattern) : Attr → Fm (Attr ⊕ Fin (vbound π + 2))
  | .var x => if hx : x ∈ π.fv then
      F.same (.inl (.var x)) (.inr ⟨x + 2, Nat.add_lt_add_right (lt_vbound hx) 2⟩) else fFalse
  | .prop x k => if hx : x ∈ π.fv then
      F.prop k (.inr ⟨x + 2, Nat.add_lt_add_right (lt_vbound hx) 2⟩) (.inl (.prop x k)) else fFalse

/-- Output patterns. -/
def trP (π : PathPattern) (Ω : List Attr) : Fm Attr :=
  exFin (vbound π + 2) (fAnd ((tr F π).relabel (pmap (vbound π))) (fBigAnd Ω (attrF F π)))

/-- Selection conditions. -/
def trS : SelCond → Fm Attr
  | .eq a b => F.same a b
  | .or θ₁ θ₂ => fOr (trS θ₁) (trS θ₂)
  | .and θ₁ θ₂ => fAnd (trS θ₁) (trS θ₂)
  | .not θ => fNot (trS θ)

/-- The variables of a projection: kept attributes stay, the others are quantified. -/
def projMap (xs S : List Attr) (a : Attr) : Attr ⊕ Fin (S.length + 1) :=
  if a ∈ xs then .inl a else .inr ⟨min (S.idxOf a) S.length, by omega⟩

/-- Queries. -/
def trQ : Query → Fm Attr
  | .pat π Ω => trP F π Ω
  | .union Q₁ Q₂ => fOr (trQ Q₁) (trQ Q₂)
  | .prod Q₁ Q₂ => fAnd (trQ Q₁) (trQ Q₂)
  | .diff Q₁ Q₂ => fAnd (trQ Q₁) (fNot (trQ Q₂))
  | .proj xs Q => exFin (Q.sch.length + 1) ((trQ Q).relabel (projMap xs Q.sch))
  | .sel θ Q => fAnd (trQ Q) (trS F θ)


end Queries

section QCorrect

variable {R : GRep M G}

/-- The tuple of values of an assignment on a schema. -/
def tv (R : GRep M G) (ν : Attr → Fin M.size) (S : List Attr) : Tuple :=
  fun a => if a ∈ S then R.val (ν a) else none

theorem rl_attrF_var (π : PathPattern) (x : Var) (u : Fin (vbound π + 2) → Fin M.size)
    (ν : Attr → Fin M.size) :
    Rl M (attrF R.toGFm π (.var x)) (Sum.elim ν u) ↔ ∃ hx : x ∈ π.fv, ∃ c,
      R.val (ν (.var x)) = some c ∧
        R.val (u ⟨x + 2, Nat.add_lt_add_right (lt_vbound hx) 2⟩) = some c := by
  simp only [attrF]
  split_ifs with hx
  · rw [R.same_spec]; exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [rl_false, false_iff]; exact fun ⟨h, _⟩ => hx h

theorem rl_attrF_prop (π : PathPattern) (x : Var) (k : Key) (u : Fin (vbound π + 2) → Fin M.size)
    (ν : Attr → Fin M.size) :
    Rl M (attrF R.toGFm π (.prop x k)) (Sum.elim ν u) ↔ ∃ hx : x ∈ π.fv, ∃ o d, (o, k, d) ∈ G.props ∧
      R.val (u ⟨x + 2, Nat.add_lt_add_right (lt_vbound hx) 2⟩) = some o.toValue ∧
      R.val (ν (.prop x k)) = some (.data d) := by
  simp only [attrF]
  split_ifs with hx
  · rw [R.prop_spec]; exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [rl_false, false_iff]; exact fun ⟨h, _⟩ => hx h

theorem pmap_var {B x : ℕ} (hx : x < B + 2) : pmap B x = .inr ⟨x, hx⟩ := by
  simp only [pmap]; congr 2; omega

theorem rl_trP (hG : G.WellFormed) {π : PathPattern} (hπ : π.WellFormed) (Ω : List Attr)
    (ν : Attr → Fin M.size) :
    Rl M (trP R.toGFm π Ω) ν ↔ ∃ p μ, (p, μ) ∈ π.sem G ∧ Compatible G μ Ω ∧
      tv R ν Ω.dedup = projectOmega G μ Ω := by
  unfold trP
  rw [rl_exFin]
  simp only [rl_and, rl_relabel, rl_bigAnd, tr_ok (R := R) hG π hπ _]
  have hw : ∀ (u : Fin (vbound π + 2) → Fin M.size) (k : ℕ) (hk : k < vbound π + 2),
      (Sum.elim ν u ∘ pmap (vbound π)) k = u ⟨k, hk⟩ := by
    intro u k hk; simp only [Function.comp_apply, pmap_var hk, Sum.elim_inr]
  constructor
  · rintro ⟨u, ⟨s, t, μ, ⟨p, hp, -, -⟩, -, -, hx⟩, hattr⟩
    refine ⟨p, μ, hp, fun a ha => ?_, funext fun a => ?_⟩
    · have h := hattr a ha
      cases a with
      | var x =>
        obtain ⟨hxf, -⟩ := (rl_attrF_var π x u ν).mp h
        obtain ⟨o, ho, -⟩ := hx x hxf
        exact ⟨o, ho⟩
      | prop x k =>
        obtain ⟨hxf, o, d, hd, hou, -⟩ := (rl_attrF_prop π x k u ν).mp h
        obtain ⟨o', ho', hv⟩ := hx x hxf
        rw [hw u _ (Nat.add_lt_add_right (lt_vbound hxf) 2)] at hv
        have := val_toValue_inj hou hv; subst this
        exact ⟨o, d, ho', (propOf_eq_some_iff hG _ _ _).mpr hd⟩
    · by_cases ha : a ∈ Ω
      · have h := hattr a ha
        cases a with
        | var x =>
          simp only [tv, List.mem_dedup, projectOmega_apply, ha, ↓reduceIte]
          obtain ⟨hxf, c, hc, hcu⟩ := (rl_attrF_var π x u ν).mp h
          obtain ⟨o, ho, hv⟩ := hx x hxf
          rw [hw u _ (Nat.add_lt_add_right (lt_vbound hxf) 2), hcu] at hv
          rw [hc, ho, hv]; rfl
        | prop x k =>
          simp only [tv, List.mem_dedup, projectOmega_apply, ha, ↓reduceIte]
          obtain ⟨hxf, o, d, hd, hou, hvd⟩ := (rl_attrF_prop π x k u ν).mp h
          obtain ⟨o', ho', hv⟩ := hx x hxf
          rw [hw u _ (Nat.add_lt_add_right (lt_vbound hxf) 2)] at hv
          have := val_toValue_inj hou hv; subst this
          rw [hvd, ho']
          simp [(propOf_eq_some_iff hG _ _ _).mpr hd]
      · simp [tv, projectOmega_apply, ha]
  · rintro ⟨p, μ, hp, hc, heq⟩
    obtain ⟨hs, ht⟩ := sem_endpoints hG hp
    obtain ⟨ps, hps⟩ := node_pos (R := R) _ hs
    obtain ⟨pt, hpt⟩ := node_pos (R := R) _ ht
    have hpos : ∀ x : Var, ∃ q : Fin M.size, ∀ o, μ x = some o → R.val q = some o.toValue := by
      intro x
      cases hx : μ x with
      | none => exact ⟨ps, fun o h => by simp at h⟩
      | some o =>
        obtain ⟨q, hq⟩ := R.surj _ (sem_objIn hp x o hx).valIn
        exact ⟨q, fun o' h => by cases h; exact hq⟩
    choose f hf using hpos
    let u : Fin (vbound π + 2) → Fin M.size := fun j =>
      if j.val = 0 then ps else if j.val = 1 then pt else f (j.val - 2)
    have hu : ∀ x (hx : x + 2 < vbound π + 2), u ⟨x + 2, hx⟩ = f x := by
      intro x hx; simp [u]
    have htv : ∀ a ∈ Ω, R.val (ν a) = projectOmega G μ Ω a := by
      intro a ha
      have := congrFun heq a
      simp only [tv, List.mem_dedup, ha, ↓reduceIte] at this
      exact this
    refine ⟨u, ⟨p.src, p.tgt, μ, ⟨p, hp, rfl, rfl⟩, ?_, ?_, fun x hx => ?_⟩, fun a ha => ?_⟩
    · rw [hw u 0 (by omega)]; exact hps
    · rw [hw u 1 (by omega)]; exact hpt
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ((sem_dom hπ hp x).mpr hx)
      refine ⟨o, ho, ?_⟩
      rw [hw u _ (Nat.add_lt_add_right (lt_vbound hx) 2), hu]
      exact hf x o ho
    · have hva := htv a ha
      have hca := hc a ha
      cases a with
      | var x =>
        obtain ⟨o, ho⟩ := hca
        have hxf := (sem_dom hπ hp x).mp (by simp [ho])
        refine (rl_attrF_var π x u ν).mpr ⟨hxf, o.toValue, ?_, ?_⟩
        · rw [hva, projectOmega_apply]; simp [ha, ho]
        · rw [hu]; exact hf x o ho
      | prop x k =>
        obtain ⟨o, d, ho, hd⟩ := hca
        have hxf := (sem_dom hπ hp x).mp (by simp [ho])
        refine (rl_attrF_prop π x k u ν).mpr ⟨hxf, o, d, (propOf_eq_some_iff hG _ _ _).mp hd,
          ?_, ?_⟩
        · rw [hu]; exact hf x o ho
        · rw [hva, projectOmega_apply]; simp [ha, ho, hd]

theorem rl_trS (ν : Attr → Fin M.size) (S : List Attr) (hdef : ∀ a ∈ S, (R.val (ν a)).isSome) :
    ∀ θ : SelCond, (∀ a ∈ θ.attrs, a ∈ S) → (Rl M (trS R.toGFm θ) ν ↔ θ.eval (tv R ν S))
  | .eq a b, hθ => by
    have ha := hθ a (by simp [SelCond.attrs])
    have hb := hθ b (by simp [SelCond.attrs])
    simp only [trS, R.same_spec, SelCond.eval, tv, ha, hb, ↓reduceIte]
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hdef a ha)
    rw [hc]
    constructor
    · rintro ⟨c', h1, h2⟩; rw [h1, h2]
    · intro h; exact ⟨c, rfl, h.symm⟩
  | .or θ₁ θ₂, hθ => by
    simp only [trS, rl_or, SelCond.eval]
    rw [rl_trS ν S hdef θ₁ (fun a ha => hθ a (by simp [SelCond.attrs, ha])),
      rl_trS ν S hdef θ₂ (fun a ha => hθ a (by simp [SelCond.attrs, ha]))]
  | .and θ₁ θ₂, hθ => by
    simp only [trS, rl_and, SelCond.eval]
    rw [rl_trS ν S hdef θ₁ (fun a ha => hθ a (by simp [SelCond.attrs, ha])),
      rl_trS ν S hdef θ₂ (fun a ha => hθ a (by simp [SelCond.attrs, ha]))]
  | .not θ, hθ => by
    simp only [trS, rl_not, SelCond.eval]
    rw [rl_trS ν S hdef θ (fun a ha => hθ a (by simp [SelCond.attrs, ha]))]

theorem tv_congr (ν : Attr → Fin M.size) {S S' : List Attr} (h : ∀ a, a ∈ S ↔ a ∈ S') :
    tv R ν S = tv R ν S' := by
  funext a; simp only [tv, h a]

theorem rl_trQ (hG : G.WellFormed) : ∀ Q : Query, Q.WellFormed → ∀ ν : Attr → Fin M.size,
    (Rl M (trQ R.toGFm Q) ν ↔ tv R ν Q.sch ∈ Q.eval G)
  | .pat π Ω, hw, ν => by
    simp only [trQ, rl_trP hG hw, Query.sch, Query.eval, Set.mem_setOf_eq]
  | .union Q₁ Q₂, hw, ν => by
    simp only [trQ, rl_or, rl_trQ hG Q₁ hw.1 ν, rl_trQ hG Q₂ hw.2.1 ν, Query.sch, Query.eval,
      Set.mem_union]
    rw [tv_congr ν hw.2.2]
  | .diff Q₁ Q₂, hw, ν => by
    simp only [trQ, rl_and, rl_not, rl_trQ hG Q₁ hw.1 ν, rl_trQ hG Q₂ hw.2.1 ν, Query.sch,
      Query.eval, Set.mem_diff]
    rw [tv_congr ν hw.2.2]
  | .prod Q₁ Q₂, hw, ν => by
    simp only [trQ, rl_and, rl_trQ hG Q₁ hw.1 ν, rl_trQ hG Q₂ hw.2.1 ν, Query.sch, Query.eval,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨_, h₁, _, h₂, funext fun a => ?_⟩
      simp only [tv, List.mem_append]
      by_cases ha₁ : a ∈ Q₁.sch
      · simp only [ha₁, true_or, ↓reduceIte]
        cases R.val (ν a) <;> simp [hw.2.2 a ha₁]
      · simp [ha₁]
    · rintro ⟨t₁, h₁, t₂, h₂, ht⟩
      have hd₁ := eval_dom hw.1 h₁
      have hd₂ := eval_dom hw.2.1 h₂
      have e₁ : t₁ = tv R ν Q₁.sch := by
        funext a
        have := congrFun ht a
        simp only [tv, List.mem_append] at this ⊢
        by_cases ha : a ∈ Q₁.sch
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((hd₁ a).mpr ha)
          simp only [ha, true_or, ↓reduceIte, hc] at this ⊢
          exact this.symm
        · have : t₁ a = none := by
            cases h : t₁ a
            · rfl
            · exact absurd ((hd₁ a).mp (by simp [h])) ha
          simp [ha, this]
      have e₂ : t₂ = tv R ν Q₂.sch := by
        funext a
        have := congrFun ht a
        simp only [tv, List.mem_append] at this ⊢
        by_cases ha : a ∈ Q₂.sch
        · have ha₁ : a ∉ Q₁.sch := fun h => hw.2.2 a h ha
          have h1 : t₁ a = none := by
            cases h : t₁ a
            · rfl
            · exact absurd ((hd₁ a).mp (by simp [h])) ha₁
          simp only [ha, or_true, ↓reduceIte, h1] at this ⊢
          exact this.symm
        · have : t₂ a = none := by
            cases h : t₂ a
            · rfl
            · exact absurd ((hd₂ a).mp (by simp [h])) ha
          simp [ha, this]
      exact ⟨e₁ ▸ h₁, e₂ ▸ h₂⟩
  | .proj xs Q, hw, ν => by
    simp only [trQ, rl_exFin, rl_relabel, rl_trQ hG Q hw.1, Query.sch, Query.eval,
      Set.mem_setOf_eq]
    have hpm : ∀ (u : Fin (Q.sch.length + 1) → Fin M.size) a, a ∈ xs →
        (Sum.elim ν u ∘ projMap xs Q.sch) a = ν a := by
      intro u a ha; simp [projMap, ha]
    constructor
    · rintro ⟨u, h⟩
      refine ⟨_, h, funext fun a => ?_⟩
      simp only [tv, List.mem_dedup]
      by_cases ha : a ∈ xs
      · simp [ha, hw.2 a ha, projMap]
      · simp [ha]
    · rintro ⟨t', h', ht⟩
      have hd := eval_dom hw.1 h'
      have hpos : ∀ a, ∃ q : Fin M.size, ∀ c, t' a = some c → R.val q = some c := by
        intro a
        cases h : t' a with
        | none => exact ⟨⟨0, by have := M.size_ge_two; omega⟩, fun c hc => by simp at hc⟩
        | some c =>
          obtain ⟨q, hq⟩ := R.surj c (eval_adom h' a c h)
          exact ⟨q, fun c' hc => by cases hc; exact hq⟩
      choose f hf using hpos
      refine ⟨fun j => f (Q.sch[j.val]?.getD (.var 0)), ?_⟩
      convert h' using 1
      funext a
      simp only [tv]
      by_cases haS : a ∈ Q.sch
      · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((hd a).mpr haS)
        simp only [haS, ↓reduceIte, hc]
        by_cases ha : a ∈ xs
        · rw [hpm _ a ha]
          have := congrFun ht a
          simp only [tv, List.mem_dedup, ha, ↓reduceIte] at this
          rw [this, hc]
        · simp only [Function.comp_apply, projMap, ha, ↓reduceIte, Sum.elim_inr]
          have hlt : Q.sch.idxOf a < Q.sch.length := List.idxOf_lt_length_iff.mpr haS
          rw [Nat.min_eq_left hlt.le, List.getElem?_eq_getElem hlt, Option.getD_some,
            List.getElem_idxOf]
          exact hf a c hc
      · simp only [haS, ↓reduceIte]
        cases h : t' a
        · rfl
        · exact absurd ((hd a).mp (by simp [h])) haS
  | .sel θ Q, hw, ν => by
    simp only [trQ, rl_and, rl_trQ hG Q hw.1 ν, Query.sch, Query.eval, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h, hθ⟩
      refine ⟨h, (rl_trS ν Q.sch (fun a ha => ?_) θ hw.2).mp hθ⟩
      have := (eval_dom hw.1 h a).mpr ha
      simpa [tv, ha] using this
    · rintro ⟨h, hθ⟩
      refine ⟨h, (rl_trS ν Q.sch (fun a ha => ?_) θ hw.2).mpr hθ⟩
      have := (eval_dom hw.1 h a).mpr ha
      simpa [tv, ha] using this

end QCorrect

end Proof
