import Proof.Iface

/-!
# Pattern matching is definable over the interface
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Problem

namespace PGQ

variable {L : FirstOrder.Language.{0, 0}} {ι : Type} {M : ι → Ordered.Structure L}
  {C : ι → Prop} {S : List ℕ} (I : Iface M C S)

/-! ### Tuples of elements -/

namespace Iface

theorem tv_comp_cast (i : ι) {n m : ℕ} (h : m = n) (x : Fin n → Fin (M i).size) :
    I.tv i (x ∘ Fin.cast h) = I.tv i x := by
  subst h; rfl

theorem tv_append (i : ι) {a b : ℕ} (x : Fin a → Fin (M i).size) (y : Fin b → Fin (M i).size) :
    I.tv i (Fin.append x y) = I.tv i x ++ I.tv i y := by
  simp only [tv]
  rw [← List.ofFn_fin_append]
  congr 1; funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

theorem tv_comp (i : ι) {α : Type} {n : ℕ} (v : α → Fin (M i).size) (xs : Fin n → α) :
    I.tv i (v ∘ xs) = I.tv i (fun j => v (xs j)) := rfl

theorem tv_vec2 (i : ι) (a b : Fin (M i).size) : I.tv i ![a, b] = [I.val i a, I.val i b] := by
  simp [tv, List.ofFn_succ]

theorem tv_vec1 (i : ι) (a : Fin (M i).size) : I.tv i ![a] = [I.val i a] := by
  simp [tv]

end Iface

theorem forall_append {U : Type} {a b : ℕ} (x : Fin a → U) (y : Fin b → U) (P : U → Prop) :
    (∀ j, P (Fin.append x y j)) ↔ (∀ j, P (x j)) ∧ (∀ j, P (y j)) := by
  constructor
  · intro h; exact ⟨fun j => by simpa using h (Fin.castAdd b j),
      fun j => by simpa using h (Fin.natAdd a j)⟩
  · rintro ⟨h1, h2⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [h1, h2]

theorem forall_cast {U : Type} {n m : ℕ} (h : m = n) (x : Fin n → U) (P : U → Prop) :
    (∀ j, P ((x ∘ Fin.cast h) j)) ↔ ∀ j, P (x j) := by
  subst h; rfl

/-- A definable tuple predicate on the values, instantiated at the concatenation of two tuples of
variables. -/
theorem Def.tupleAppend {α : Type} {a b m : ℕ} (hm : m = a + b) {T : ∀ i, Set (List ℕ)}
    (h : Def M C (fun i (x : Fin m → Fin (M i).size) => (∀ j, I.num i (x j)) ∧ I.tv i x ∈ T i))
    (xs : Fin a → α) (ys : Fin b → α) :
    Def M C (fun i (v : α → Fin (M i).size) => (∀ j, I.num i (v (xs j))) ∧
      (∀ j, I.num i (v (ys j))) ∧ I.tv i (fun j => v (xs j)) ++ I.tv i (fun j => v (ys j)) ∈ T i) :=
  (h.relabel (Fin.append xs ys ∘ Fin.cast hm)).congr fun i _ v => by
    have e1 : v ∘ (Fin.append xs ys ∘ Fin.cast hm) =
        (Fin.append (fun j => v (xs j)) (fun j => v (ys j))) ∘ Fin.cast hm := by
      funext j; simp only [Function.comp]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast hm j) <;> simp
    rw [e1, I.tv_comp_cast, I.tv_append, forall_cast hm _ (I.num i), forall_append]
    tauto

/-! ### Variables of pattern formulas -/

/-- The free variables of a pattern formula over `k`-ary identifiers, with pattern variables
below `B`: source and target identifiers, and the identifier of each pattern variable. -/
abbrev PV (k B : ℕ) := (Fin k ⊕ Fin k) ⊕ (Fin B × Fin k)

end PGQ

namespace Problem.Pattern

/-- All node and edge variables occurring in a pattern. -/
def vars : Pattern → Finset ℕ
  | .node x | .fwd x | .bwd x => match x with | some v => {v} | none => ∅
  | .concat a b => a.vars ∪ b.vars
  | .rep ψ _ _ => ψ.vars
  | .filter ψ _ => ψ.vars
  | .alt a b => a.vars ∪ b.vars

theorem fv_subset_vars : ∀ ψ : Pattern, ψ.fv ⊆ ψ.vars
  | .node x | .fwd x | .bwd x => by cases x <;> simp [Pattern.fv, vars]
  | .concat a b => Finset.union_subset_union (fv_subset_vars a) (fv_subset_vars b)
  | .rep ψ _ _ => by simp [Pattern.fv]
  | .filter ψ _ => by simpa [Pattern.fv, vars] using fv_subset_vars ψ
  | .alt a b => (fv_subset_vars a).trans (by simp [vars])

end Problem.Pattern

namespace PGQ

variable {L : FirstOrder.Language.{0, 0}} {ι : Type} {M : ι → Ordered.Structure L}
  {C : ι → Prop} {S : List ℕ} (I : Iface M C S)

variable {k B : ℕ}

/-- The assignment of pattern variables read off a valuation of the formula variables. -/
noncomputable def Iface.mu (i : ι) (F : Finset ℕ) (v : PV k B → Fin (M i).size) : Assignment :=
  fun x => if h : x < B ∧ x ∈ F then some (I.tv i (fun j => v (.inr (⟨x, h.1⟩, j)))) else none

/-- The source identifier of a valuation. -/
abbrev srcOf {i : ι} (v : PV k B → Fin (M i).size) : Fin k → Fin (M i).size := fun j => v (.inl (.inl j))
/-- The target identifier of a valuation. -/
abbrev tgtOf {i : ι} (v : PV k B → Fin (M i).size) : Fin k → Fin (M i).size := fun j => v (.inl (.inr j))
/-- The identifier of a pattern variable in a valuation. -/
abbrev varOf {i : ι} (v : PV k B → Fin (M i).size) (x : Fin B) : Fin k → Fin (M i).size :=
  fun j => v (.inr (x, j))

/-- The guard of a pattern relation: all relevant formula variables stand for values. -/
def Iface.Guard (F : Finset ℕ) (i : ι) (v : PV k B → Fin (M i).size) : Prop :=
  (∀ j, I.num i (srcOf v j)) ∧ (∀ j, I.num i (tgtOf v j)) ∧
    ∀ (x : Fin B) j, x.1 ∈ F → I.num i (varOf v x j)

variable (G : ι → View)

/-- The relation defined by a pattern. -/
def Iface.PatRel (ψ : Pattern) (i : ι) (v : PV k B → Fin (M i).size) : Prop :=
  I.Guard ψ.fv i v ∧ (I.tv i (srcOf v), I.tv i (tgtOf v), I.mu i ψ.fv v) ∈ ψ.sem (G i)

theorem Iface.defGuard (F : Finset ℕ) : Def M C (I.Guard (k := k) (B := B) F) :=
  ((I.defAllNum (fun j : Fin k => (.inl (.inl j) : PV k B))).and
    ((I.defAllNum (fun j : Fin k => (.inl (.inr j) : PV k B))).and
    (Def.fintypeAll (β := Fin B × Fin k) fun p =>
      (Def.ofProp (p.1.1 ∈ F)).imp (I.defNumAt (.inr p))))).congr fun i _ v => by
    simp only [Iface.Guard, Prod.forall]

/-- Hypotheses on a family of views: membership is definable and the identifiers have the right
lengths and values in the active domain. -/
structure ViewDef (k : ℕ) where
  dN : Def M C (fun i (x : Fin k → Fin (M i).size) => (∀ j, I.num i (x j)) ∧ I.tv i x ∈ (G i).N)
  dE : Def M C (fun i (x : Fin k → Fin (M i).size) => (∀ j, I.num i (x j)) ∧ I.tv i x ∈ (G i).E)
  dSrc : Def M C (fun i (x : Fin (2 * k) → Fin (M i).size) =>
    (∀ j, I.num i (x j)) ∧ I.tv i x ∈ (G i).src)
  dTgt : Def M C (fun i (x : Fin (2 * k) → Fin (M i).size) =>
    (∀ j, I.num i (x j)) ∧ I.tv i x ∈ (G i).tgt)
  dLab : Def M C (fun i (x : Fin (k + 1) → Fin (M i).size) =>
    (∀ j, I.num i (x j)) ∧ I.tv i x ∈ (G i).lab)
  dProp : Def M C (fun i (x : Fin (k + 2) → Fin (M i).size) =>
    (∀ j, I.num i (x j)) ∧ I.tv i x ∈ (G i).prop)
  arN : ∀ i, C i → ∀ t ∈ (G i).N, t.length = k ∧ ∀ c ∈ t, c ∈ (I.D i).adom
  arE : ∀ i, C i → ∀ t ∈ (G i).E, t.length = k ∧ ∀ c ∈ t, c ∈ (I.D i).adom
  arSrc : ∀ i, C i → ∀ t ∈ (G i).src, t.length = 2 * k ∧ ∀ c ∈ t, c ∈ (I.D i).adom
  arTgt : ∀ i, C i → ∀ t ∈ (G i).tgt, t.length = 2 * k ∧ ∀ c ∈ t, c ∈ (I.D i).adom
  arLab : ∀ i, C i → ∀ t ∈ (G i).lab, t.length = k + 1 ∧ ∀ c ∈ t, c ∈ (I.D i).adom
  arProp : ∀ i, C i → ∀ t ∈ (G i).prop, t.length = k + 2 ∧ ∀ c ∈ t, c ∈ (I.D i).adom

namespace Iface

variable {I G}

theorem mu_isSome {i : ι} {F : Finset ℕ} {v : PV k B → Fin (M i).size} {x : ℕ} :
    (I.mu i F v x).isSome ↔ x < B ∧ x ∈ F := by
  unfold mu; split_ifs with h <;> simp [h]

theorem mu_of_mem {i : ι} {F : Finset ℕ} {v : PV k B → Fin (M i).size} {x : ℕ} (hx : x < B)
    (hF : x ∈ F) : I.mu i F v x = some (I.tv i (varOf v ⟨x, hx⟩)) := by
  unfold mu; rw [dif_pos ⟨hx, hF⟩]

theorem mu_of_not_mem {i : ι} {F : Finset ℕ} {v : PV k B → Fin (M i).size} {x : ℕ}
    (hF : x ∉ F) : I.mu i F v x = none := by
  unfold mu; rw [dif_neg (fun h => hF h.2)]

theorem mu_empty {i : ι} {v : PV k B → Fin (M i).size} : I.mu i ∅ v = Assignment.empty := by
  funext x; exact mu_of_not_mem (Finset.notMem_empty x)

/-- The assignment only depends on the pattern-variable part of the valuation. -/
theorem mu_congr {i : ι} {F : Finset ℕ} {v v' : PV k B → Fin (M i).size}
    (h : ∀ q, v (.inr q) = v' (.inr q)) : I.mu i F v = I.mu i F v' := by
  funext x; unfold mu; split_ifs <;> simp [h]

theorem mu_eq_iff {i : ι} {F : Finset ℕ} (hF : ∀ x ∈ F, x < B) {v : PV k B → Fin (M i).size}
    {μ : Assignment} :
    I.mu i F v = μ ↔ (∀ x, (μ x).isSome ↔ x ∈ F) ∧
      ∀ (x : Fin B), x.1 ∈ F → μ x = some (I.tv i (varOf v x)) := by
  constructor
  · rintro rfl
    refine ⟨fun x => ?_, fun x hx => mu_of_mem x.2 hx⟩
    rw [mu_isSome]; exact ⟨fun h => h.2, fun h => ⟨hF x h, h⟩⟩
  · rintro ⟨h1, h2⟩
    funext x
    by_cases hx : x ∈ F
    · rw [mu_of_mem (hF x hx) hx, h2 ⟨x, hF x hx⟩ hx]
    · rw [mu_of_not_mem hx]
      have := (h1 x).not.mpr hx
      simp only [Option.not_isSome_iff_eq_none] at this
      exact this.symm

end Iface

/-- Valuations realizing an assignment whose values are represented. -/
theorem Iface.exists_vars {i : ι} (hi : C i) {F : Finset ℕ} (hF : ∀ x ∈ F, x < B)
    {μ : Assignment} (hdom : ∀ x, (μ x).isSome ↔ x ∈ F)
    (hval : ∀ x l, μ x = some l → l.length = k ∧ ∀ c ∈ l, c ∈ (I.D i).adom)
    (a b : Fin k → Fin (M i).size) :
    ∃ y : Fin B × Fin k → Fin (M i).size, (∀ (x : Fin B) j, x.1 ∈ F → I.num i (y (x, j))) ∧
      I.mu i F (Sum.elim (Sum.elim a b) y) = μ := by
  have h : ∀ x : Fin B, ∃ z : Fin k → Fin (M i).size, x.1 ∈ F →
      (∀ j, I.num i (z j)) ∧ μ x = some (I.tv i z) := by
    intro x
    by_cases hx : x.1 ∈ F
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hdom x).mpr hx)
      obtain ⟨hlk, hla⟩ := hval x l hl
      obtain ⟨z, hz, hzl⟩ := I.exists_rep' hi hlk hla
      exact ⟨z, fun _ => ⟨hz, by rw [hl, hzl]⟩⟩
    · exact ⟨a, fun h => absurd h hx⟩
  choose z hz using h
  refine ⟨fun p => z p.1 p.2, fun x j hx => (hz x hx).1 j, ?_⟩
  rw [Iface.mu_eq_iff hF]
  exact ⟨hdom, fun x hx => (hz x hx).2⟩

theorem Iface.guard_iff {i : ι} {F : Finset ℕ} {v : PV k B → Fin (M i).size} :
    I.Guard F i v ↔ (∀ j, I.num i (srcOf v j)) ∧ (∀ j, I.num i (tgtOf v j)) ∧
      ∀ (x : Fin B) j, x.1 ∈ F → I.num i (varOf v x j) := Iff.rfl

/-! ### Node and edge patterns -/

/-- The free variables of a node or edge pattern. -/
def optFv : Option ℕ → Finset ℕ
  | some v => {v}
  | none => ∅

theorem fv_node (x : Option ℕ) : (Pattern.node x).fv = optFv x := by cases x <;> rfl
theorem fv_fwd (x : Option ℕ) : (Pattern.fwd x).fv = optFv x := by cases x <;> rfl
theorem fv_bwd (x : Option ℕ) : (Pattern.bwd x).fv = optFv x := by cases x <;> rfl

theorem Iface.mu_bindOpt {i : ι} {v : PV k B → Fin (M i).size} {x : Option ℕ}
    (hx : ∀ y, x = some y → y < B) {l : List ℕ} :
    I.mu i (optFv x) v = Assignment.bindOpt x l ↔
      ∀ y (hy : y < B), x = some y → I.tv i (varOf v ⟨y, hy⟩) = l := by
  cases x with
  | none => simp only [optFv, Iface.mu_empty, Assignment.bindOpt]; simp
  | some y =>
    have hy := hx y rfl
    rw [Iface.mu_eq_iff (by simpa [optFv] using hy)]
    simp only [optFv, Assignment.bindOpt, Finset.mem_singleton, Option.some.injEq]
    constructor
    · rintro ⟨-, h⟩ y' hy' rfl
      have := h ⟨y, hy⟩ rfl
      simp at this; exact this.symm
    · intro h
      refine ⟨fun x' => by split_ifs <;> simp_all, fun x' hx' => ?_⟩
      have : x' = ⟨y, hy⟩ := Fin.ext hx'
      subst this
      simp [h y hy rfl]

/-- The guard of a pattern without free variables. -/
theorem Iface.guard_empty {i : ι} {v : PV k B → Fin (M i).size} :
    I.Guard ∅ i v ↔ (∀ j, I.num i (srcOf v j)) ∧ (∀ j, I.num i (tgtOf v j)) := by
  simp [Iface.Guard]

theorem Iface.guard_opt {i : ι} {v : PV k B → Fin (M i).size} {x : Option ℕ}
    (hx : ∀ y, x = some y → y < B) :
    I.Guard (optFv x) i v ↔
      (∀ j, I.num i (srcOf v j)) ∧ (∀ j, I.num i (tgtOf v j)) ∧
        ∀ y (hy : y < B), x = some y → ∀ j, I.num i (varOf v ⟨y, hy⟩ j) := by
  cases x with
  | none => simp [Iface.Guard, optFv]
  | some y =>
    simp only [Iface.Guard, optFv, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun y' hy' e j => by cases e; exact h3 _ j rfl⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun x' j hx' => ?_⟩
      have := h3 y (hx y rfl) rfl j
      have e : x' = ⟨y, hx y rfl⟩ := Fin.ext hx'
      rw [e]; exact this

/-- The variable part of the guard of a node or edge pattern, and its tuple equality. -/
theorem Iface.defOptVar {α : Type} (x : Option ℕ) (hx : ∀ y, x = some y → y < B)
    (src : Fin k → α) (var : Fin B → Fin k → α) :
    Def M C (fun i (v : α → Fin (M i).size) => (∀ j, I.num i (v (src j))) ∧
      ∀ y (hy : y < B), x = some y → (∀ j, I.num i (v (var ⟨y, hy⟩ j))) ∧
        I.tv i (fun j => v (var ⟨y, hy⟩ j)) = I.tv i (fun j => v (src j))) := by
  cases x with
  | none => exact (I.defAllNum src).congr fun _ _ _ => by simp
  | some y =>
    refine (I.defTvEq (var ⟨y, hx y rfl⟩) src).congr fun i _ v => ?_
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, fun y' hy' e => by cases e; exact ⟨h1, h3⟩⟩
    · rintro ⟨h2, h⟩
      obtain ⟨h1, h3⟩ := h y (hx y rfl) rfl
      exact ⟨h1, h2, h3⟩

variable {G}

theorem Iface.defNode (VD : ViewDef I G k) (x : Option ℕ) (hx : ∀ y, x = some y → y < B) :
    Def M C (I.PatRel (k := k) (B := B) G (.node x)) := by
  have h := (I.defAllNum (fun j : Fin k => (.inl (.inr j) : PV k B))).and
    ((VD.dN.relabel (fun j : Fin k => (.inl (.inl j) : PV k B))).and
    ((I.defTvEq (fun j : Fin k => (.inl (.inl j) : PV k B))
      (fun j : Fin k => (.inl (.inr j) : PV k B))).and
    (I.defOptVar x hx (fun j : Fin k => (.inl (.inl j) : PV k B)) (fun y j => .inr (y, j)))))
  refine h.congr fun i hi v => ?_
  simp only [Iface.PatRel, fv_node, Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq,
    Iface.guard_opt I hx, Function.comp_def]
  constructor
  · rintro ⟨ht, ⟨hs, hN⟩, ⟨-, -, hst⟩, -, hy⟩
    refine ⟨⟨hs, ht, fun y hy' e j => (hy y hy' e).1 j⟩, _, hN, rfl, hst.symm, ?_⟩
    rw [Iface.mu_bindOpt I hx]
    exact fun y hy' e => (hy y hy' e).2
  · rintro ⟨⟨hs, ht, hy⟩, n, hN, rfl, hst, hmu⟩
    rw [Iface.mu_bindOpt I hx] at hmu
    exact ⟨ht, ⟨hs, hN⟩, ⟨hs, ht, hst.symm⟩, hs, fun y hy' e => ⟨hy y hy' e, hmu y hy' e⟩⟩

theorem Iface.defFwd (VD : ViewDef I G k) (x : Option ℕ) (hx : ∀ y, x = some y → y < B) :
    Def M C (I.PatRel (k := k) (B := B) G (.fwd x)) := by
  let srcV : Fin k → PV k B ⊕ Fin k := fun j => .inl (.inl (.inl j))
  let tgtV : Fin k → PV k B ⊕ Fin k := fun j => .inl (.inl (.inr j))
  let eV : Fin k → PV k B ⊕ Fin k := fun j => .inr j
  have h := (I.defAllNum srcV).and ((I.defAllNum tgtV).and ((VD.dE.relabel eV).and
    ((VD.dN.relabel srcV).and ((VD.dN.relabel tgtV).and
    ((Def.tupleAppend I (two_mul k) VD.dSrc eV srcV).and
    ((Def.tupleAppend I (two_mul k) VD.dTgt eV tgtV).and
    (I.defOptVar x hx eV (fun y j => .inl (.inr (y, j))))))))))
  refine h.exFin.congr fun i hi v => ?_
  simp only [Iface.PatRel, fv_fwd, Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq,
    Iface.guard_opt I hx, Function.comp_def, View.Src,
    View.Tgt, Sum.elim_inl, Sum.elim_inr, srcV, tgtV, eV]
  constructor
  · rintro ⟨w, hs, ht, ⟨-, hE⟩, ⟨-, hN1⟩, ⟨-, hN2⟩, ⟨-, -, h1⟩, ⟨-, -, h2⟩, hwn, hy⟩
    refine ⟨⟨hs, ht, fun y hy' e j => (hy y hy' e).1 j⟩, _, _, _, hE, ⟨hE, ?_, h1⟩, ⟨hE, ?_, h2⟩,
      rfl, rfl, ?_⟩
    · exact hN1
    · exact hN2
    · rw [Iface.mu_bindOpt I hx]; exact fun y hy' e => (hy y hy' e).2
  · rintro ⟨⟨hs, ht, hy⟩, e, n₁, n₂, hE, ⟨-, hN1, hS⟩, ⟨-, hN2, hT⟩, rfl, rfl, hmu⟩
    obtain ⟨hlen, had⟩ := VD.arE i hi e hE
    obtain ⟨w, hw, rfl⟩ := I.exists_rep' hi hlen had
    rw [Iface.mu_bindOpt I hx] at hmu
    exact ⟨w, hs, ht, ⟨hw, hE⟩, ⟨hs, hN1⟩, ⟨ht, hN2⟩, ⟨hw, hs, hS⟩, ⟨hw, ht, hT⟩, hw, fun y hy' e => ⟨hy y hy' e, hmu y hy' e⟩⟩

theorem Iface.defBwd (VD : ViewDef I G k) (x : Option ℕ) (hx : ∀ y, x = some y → y < B) :
    Def M C (I.PatRel (k := k) (B := B) G (.bwd x)) := by
  let srcV : Fin k → PV k B ⊕ Fin k := fun j => .inl (.inl (.inl j))
  let tgtV : Fin k → PV k B ⊕ Fin k := fun j => .inl (.inl (.inr j))
  let eV : Fin k → PV k B ⊕ Fin k := fun j => .inr j
  have h := (I.defAllNum srcV).and ((I.defAllNum tgtV).and ((VD.dE.relabel eV).and
    ((VD.dN.relabel srcV).and ((VD.dN.relabel tgtV).and
    ((Def.tupleAppend I (two_mul k) VD.dSrc eV tgtV).and
    ((Def.tupleAppend I (two_mul k) VD.dTgt eV srcV).and
    (I.defOptVar x hx eV (fun y j => .inl (.inr (y, j))))))))))
  refine h.exFin.congr fun i hi v => ?_
  simp only [Iface.PatRel, fv_bwd, Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq,
    Iface.guard_opt I hx, Function.comp_def, View.Src,
    View.Tgt, Sum.elim_inl, Sum.elim_inr, srcV, tgtV, eV]
  constructor
  · rintro ⟨w, hs, ht, ⟨-, hE⟩, ⟨-, hN1⟩, ⟨-, hN2⟩, ⟨-, -, h1⟩, ⟨-, -, h2⟩, hwn, hy⟩
    refine ⟨⟨hs, ht, fun y hy' e j => (hy y hy' e).1 j⟩, _, _, _, hE, ⟨hE, ?_, h1⟩, ⟨hE, ?_, h2⟩,
      rfl, rfl, ?_⟩
    · exact hN2
    · exact hN1
    · rw [Iface.mu_bindOpt I hx]; exact fun y hy' e => (hy y hy' e).2
  · rintro ⟨⟨hs, ht, hy⟩, e, n₁, n₂, hE, ⟨-, hN1, hS⟩, ⟨-, hN2, hT⟩, rfl, rfl, hmu⟩
    obtain ⟨hlen, had⟩ := VD.arE i hi e hE
    obtain ⟨w, hw, rfl⟩ := I.exists_rep' hi hlen had
    rw [Iface.mu_bindOpt I hx] at hmu
    exact ⟨w, hs, ht, ⟨hw, hE⟩, ⟨hs, hN2⟩, ⟨ht, hN1⟩, ⟨hw, ht, hS⟩, ⟨hw, hs, hT⟩, hw, fun y hy' e => ⟨hy y hy' e, hmu y hy' e⟩⟩

/-! ### Concatenation, disjunction and filtering -/

theorem Iface.join_mu {i : ι} {F F' : Finset ℕ} {v : PV k B → Fin (M i).size} :
    Assignment.join (I.mu i F v) (I.mu i F' v) = I.mu i (F ∪ F') v := by
  funext x
  by_cases h1 : x < B ∧ x ∈ F
  · rw [Assignment.join, Iface.mu_of_mem h1.1 h1.2,
      Iface.mu_of_mem h1.1 (Finset.mem_union_left _ h1.2)]
  · by_cases h2 : x < B ∧ x ∈ F'
    · have : I.mu i F v x = none := by unfold Iface.mu; rw [dif_neg h1]
      rw [Assignment.join, this, Iface.mu_of_mem h2.1 h2.2,
        Iface.mu_of_mem h2.1 (Finset.mem_union_right _ h2.2)]
    · have : I.mu i F v x = none := by unfold Iface.mu; rw [dif_neg h1]
      have h' : I.mu i F' v x = none := by unfold Iface.mu; rw [dif_neg h2]
      have h'' : I.mu i (F ∪ F') v x = none := by
        unfold Iface.mu; rw [dif_neg]; simp only [Finset.mem_union]; tauto
      rw [Assignment.join, this, h', h'']

theorem Iface.compatible_mu {i : ι} {F F' : Finset ℕ} {v : PV k B → Fin (M i).size} :
    Assignment.Compatible (I.mu i F v) (I.mu i F' v) := by
  intro x a b ha hb
  simp only [Iface.mu] at ha hb
  split_ifs at ha hb
  cases ha; cases hb; rfl

theorem Iface.defConcat (VD : ViewDef I G k) {a b : Pattern} (hwa : a.WF) (hwb : b.WF)
    (hBa : ∀ x ∈ a.fv, x < B) (hBb : ∀ x ∈ b.fv, x < B)
    (ha : Def M C (I.PatRel (k := k) (B := B) G a))
    (hb : Def M C (I.PatRel (k := k) (B := B) G b)) :
    Def M C (I.PatRel (k := k) (B := B) G (.concat a b)) := by
  let fA : PV k B → PV k B ⊕ Fin k :=
    Sum.elim (Sum.elim (fun j => .inl (.inl (.inl j))) (fun j => .inr j)) (fun q => .inl (.inr q))
  let fB : PV k B → PV k B ⊕ Fin k :=
    Sum.elim (Sum.elim (fun j => .inr j) (fun j => .inl (.inl (.inr j)))) (fun q => .inl (.inr q))
  refine ((ha.relabel fA).and (hb.relabel fB)).exFin.congr fun i hi v => ?_
  have hmuA : ∀ (w : Fin k → Fin (M i).size) F, I.mu i F (Sum.elim v w ∘ fA) = I.mu i F v :=
    fun w F => Iface.mu_congr fun q => rfl
  have hmuB : ∀ (w : Fin k → Fin (M i).size) F, I.mu i F (Sum.elim v w ∘ fB) = I.mu i F v :=
    fun w F => Iface.mu_congr fun q => rfl
  simp only [Iface.PatRel, hmuA, hmuB, Iface.guard_iff, Pattern.fv, Pattern.sem,
    Set.mem_setOf_eq, Prod.mk.injEq, Finset.mem_union]
  -- unfold the composite valuations
  change (∃ w : Fin k → Fin (M i).size,
      (((∀ j, I.num i (srcOf v j)) ∧ (∀ j, I.num i (w j)) ∧
        ∀ (x : Fin B) j, x.1 ∈ a.fv → I.num i (varOf v x j)) ∧
        (I.tv i (srcOf v), I.tv i w, I.mu i a.fv v) ∈ a.sem (G i)) ∧
      (((∀ j, I.num i (w j)) ∧ (∀ j, I.num i (tgtOf v j)) ∧
        ∀ (x : Fin B) j, x.1 ∈ b.fv → I.num i (varOf v x j)) ∧
        (I.tv i w, I.tv i (tgtOf v), I.mu i b.fv v) ∈ b.sem (G i))) ↔ _
  constructor
  · rintro ⟨w, ⟨⟨hs, hw, hva⟩, hA⟩, ⟨⟨-, ht, hvb⟩, hB'⟩⟩
    refine ⟨⟨hs, ht, fun x j hx => hx.elim (hva x j) (hvb x j)⟩, _, _, _, _, _, hA, hB',
      Iface.compatible_mu I, rfl, rfl, ?_⟩
    rw [Iface.join_mu]
  · rintro ⟨⟨hs, ht, hv⟩, s₁, n, t₂, μ₁, μ₂, hA, hB', hc, rfl, rfl, hmu⟩
    obtain ⟨-, hnN, hdomA, -⟩ := Pattern.mem_sem hwa hA
    obtain ⟨-, -, hdomB, -⟩ := Pattern.mem_sem hwb hB'
    obtain ⟨hlen, had⟩ := VD.arN i hi n hnN
    obtain ⟨w, hw, rfl⟩ := I.exists_rep' hi hlen had
    have hjoin : ∀ x : Fin B, x.1 ∈ a.fv ∨ x.1 ∈ b.fv →
        Assignment.join μ₁ μ₂ x = some (I.tv i (varOf v x)) := by
      intro x hx; rw [← hmu]; exact Iface.mu_of_mem x.2 (Finset.mem_union.mpr hx)
    have e1 : μ₁ = I.mu i a.fv v := by
      symm; rw [Iface.mu_eq_iff hBa]
      refine ⟨hdomA, fun x hx => ?_⟩
      have := hjoin x (Or.inl hx)
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hdomA x).mpr hx)
      simp only [Assignment.join, hl] at this
      rw [hl, this]
    have e2 : μ₂ = I.mu i b.fv v := by
      symm; rw [Iface.mu_eq_iff hBb]
      refine ⟨hdomB, fun x hx => ?_⟩
      have := hjoin x (Or.inr hx)
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hdomB x).mpr hx)
      rw [hl]
      simp only [Assignment.join] at this
      cases h1 : μ₁ x with
      | none => rw [h1, hl] at this; exact this
      | some l₁ =>
        rw [h1] at this
        simp only at this
        rw [← this, hc x l₁ l h1 hl]
    subst e1 e2
    exact ⟨w, ⟨⟨hs, hw, fun x j hx => hv x j (Or.inl hx)⟩, hA⟩,
      ⟨⟨hw, ht, fun x j hx => hv x j (Or.inr hx)⟩, hB'⟩⟩

theorem Iface.defAlt {a b : Pattern} (hfv : a.fv = b.fv)
    (ha : Def M C (I.PatRel (k := k) (B := B) G a))
    (hb : Def M C (I.PatRel (k := k) (B := B) G b)) :
    Def M C (I.PatRel (k := k) (B := B) G (.alt a b)) := by
  refine (ha.or hb).congr fun i hi v => ?_
  simp only [Iface.PatRel, Pattern.fv, Pattern.sem, Set.mem_union, ← hfv]
  tauto

theorem Iface.tv_fin2 (i : ι) {α : Type} (v : α → Fin (M i).size) (p q : α) :
    I.tv i (fun j : Fin 2 => v (![p, q] j)) = [I.val i (v p), I.val i (v q)] := by
  simp [Iface.tv, List.ofFn_succ]

theorem Iface.tv_fin1 (i : ι) {α : Type} (v : α → Fin (M i).size) (p : α) :
    I.tv i (fun j : Fin 1 => v (![p] j)) = [I.val i (v p)] := by
  simp [Iface.tv]

/-- Conditions are definable, relative to the guard. -/
theorem Iface.defCond (VD : ViewDef I G k) {F : Finset ℕ} (hF : ∀ x ∈ F, x < B) :
    ∀ θ : Cond, ∃ R : ∀ i, (PV k B → Fin (M i).size) → Prop, Def M C R ∧
      ∀ i, C i → ∀ v, I.Guard F i v → (R i v ↔ θ.Sat (G i) (I.mu i F v))
  | .propEq x key x' key' => by
    by_cases hx : x < B ∧ x ∈ F
    · by_cases hx' : x' < B ∧ x' ∈ F
      · let α := PV k B ⊕ Fin 3
        let cV : α := .inr 0
        let c'V : α := .inr 1
        let wV : α := .inr 2
        let var : Fin B → Fin k → α := fun y j => .inl (.inr (y, j))
        have h := ((I.defConstAt key cV).and ((I.defConstAt key' c'V).and
          ((Def.tupleAppend I (a := k) (b := 2) rfl VD.dProp (var ⟨x, hx.1⟩) ![cV, wV]).and
          (Def.tupleAppend I (a := k) (b := 2) rfl VD.dProp (var ⟨x', hx'.1⟩) ![c'V, wV])))).exFin
        refine ⟨_, h, fun i hi v hg => ?_⟩
        simp only [Cond.Sat, Iface.mu_of_mem hx.1 hx.2, Iface.mu_of_mem hx'.1 hx'.2,
          Option.some.injEq, View.Prop, Iface.tv_fin2]
        constructor
        · rintro ⟨w, ⟨-, hc⟩, ⟨-, hc'⟩, ⟨-, -, h1⟩, ⟨-, -, h2⟩⟩
          simp only [Sum.elim_inr, cV, c'V, wV, var, Sum.elim_inl] at hc hc' h1 h2
          exact ⟨_, _, _, rfl, rfl, by rw [← hc]; exact h1, by rw [← hc']; exact h2⟩
        · rintro ⟨a, a', val, rfl, rfl, h1, h2⟩
          have had := (VD.arProp i hi _ h1).2
          have had' := (VD.arProp i hi _ h2).2
          obtain ⟨c, hc, hcv⟩ := I.adom_rep i hi key (had key (by simp))
          obtain ⟨c', hc', hcv'⟩ := I.adom_rep i hi key' (had' key' (by simp))
          obtain ⟨w, hw, hwv⟩ := I.adom_rep i hi val (had val (by simp))
          refine ⟨![c, c', w], ⟨hc, hcv⟩, ⟨hc', hcv'⟩, ⟨fun j => hg.2.2 _ j hx.2, ?_, ?_⟩,
            ⟨fun j => hg.2.2 _ j hx'.2, ?_, ?_⟩⟩
          · intro j; fin_cases j <;> simp [cV, wV, hc, hw]
          · simpa [cV, wV, var, hcv, hwv] using h1
          · intro j; fin_cases j <;> simp [c'V, wV, hc', hw]
          · simpa [c'V, wV, var, hcv', hwv] using h2
      · refine ⟨_, Def.bot, fun i hi v hg => ?_⟩
        simp only [Cond.Sat, false_iff, not_exists, not_and]
        intro a a' val _ h
        have : (I.mu i F v x').isSome := by rw [h]; rfl
        exact absurd (Iface.mu_isSome.mp this) hx'
    · refine ⟨_, Def.bot, fun i hi v hg => ?_⟩
      simp only [Cond.Sat, false_iff, not_exists, not_and]
      intro a a' val h
      have : (I.mu i F v x).isSome := by rw [h]; rfl
      exact absurd (Iface.mu_isSome.mp this) hx
  | .label l x => by
    by_cases hx : x < B ∧ x ∈ F
    · let α := PV k B ⊕ Fin 1
      let cV : α := .inr 0
      let var : Fin B → Fin k → α := fun y j => .inl (.inr (y, j))
      have h := ((I.defConstAt l cV).and
          (Def.tupleAppend I (a := k) (b := 1) rfl VD.dLab (var ⟨x, hx.1⟩) ![cV])).exFin
      refine ⟨_, h, fun i hi v hg => ?_⟩
      simp only [Cond.Sat, Iface.mu_of_mem hx.1 hx.2, Option.some.injEq, View.Lab,
        Iface.tv_fin1]
      constructor
      · rintro ⟨w, ⟨-, hc⟩, ⟨-, -, h1⟩⟩
        simp only [Sum.elim_inr, cV, var, Sum.elim_inl] at hc h1
        exact ⟨_, rfl, by rw [← hc]; exact h1⟩
      · rintro ⟨a, rfl, h1⟩
        have had := (VD.arLab i hi _ h1).2
        obtain ⟨c, hc, hcv⟩ := I.adom_rep i hi l (had l (by simp))
        refine ⟨![c], ⟨hc, hcv⟩, ⟨fun j => hg.2.2 _ j hx.2, ?_, ?_⟩⟩
        · intro j; fin_cases j; simpa [cV] using hc
        · simpa [cV, var, hcv] using h1
    · refine ⟨_, Def.bot, fun i hi v hg => ?_⟩
      simp only [Cond.Sat, false_iff, not_exists, not_and]
      intro a h
      have : (I.mu i F v x).isSome := by rw [h]; rfl
      exact absurd (Iface.mu_isSome.mp this) hx
  | .or θ θ' => by
    obtain ⟨R, hR, hRs⟩ := Iface.defCond VD hF θ
    obtain ⟨R', hR', hRs'⟩ := Iface.defCond VD hF θ'
    exact ⟨_, hR.or hR', fun i hi v hg => by
      simp only [Cond.Sat, hRs i hi v hg, hRs' i hi v hg]⟩
  | .and θ θ' => by
    obtain ⟨R, hR, hRs⟩ := Iface.defCond VD hF θ
    obtain ⟨R', hR', hRs'⟩ := Iface.defCond VD hF θ'
    exact ⟨_, hR.and hR', fun i hi v hg => by
      simp only [Cond.Sat, hRs i hi v hg, hRs' i hi v hg]⟩
  | .not θ => by
    obtain ⟨R, hR, hRs⟩ := Iface.defCond VD hF θ
    exact ⟨_, hR.not, fun i hi v hg => by simp only [Cond.Sat, hRs i hi v hg]⟩

theorem Iface.defFilter (VD : ViewDef I G k) {ψ : Pattern} (θ : Cond)
    (hB : ∀ x ∈ ψ.fv, x < B) (h : Def M C (I.PatRel (k := k) (B := B) G ψ)) :
    Def M C (I.PatRel (k := k) (B := B) G (.filter ψ θ)) := by
  obtain ⟨R, hR, hRs⟩ := Iface.defCond I VD hB θ
  refine (h.and hR).congr fun i hi v => ?_
  simp only [Iface.PatRel, Pattern.fv, Pattern.sem, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hg, hm⟩, hr⟩; exact ⟨hg, hm, (hRs i hi v hg).mp hr⟩
  · rintro ⟨hg, hm, hs⟩; exact ⟨⟨hg, hm⟩, (hRs i hi v hg).mpr hs⟩

end PGQ
