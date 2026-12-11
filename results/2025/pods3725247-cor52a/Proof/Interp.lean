import Proof.Lift
import Proof.Gadget
import DescriptiveComplexity.Problems.ReachabilityDet
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Relativized
import Spec

/-!
# The first-order interpretation

From an ordered graph with marked sources and targets, the interpretation builds (the encoding
of) the database of `Problem.core`:

* a fact element `⟨fact j ka kb, (xa, xb)⟩` for the atom `j` under the valuation of the pair of
  gadget nodes `(ka xa, kb xb)` (with `top` written on the least element);
* bit positions `⟨node k, (y₁, y₂)⟩`, `⟨pair k₁ k₂, (y₁, y₂)⟩`, `⟨pad i, (y₁, y₂)⟩`: a gadget node
  is written with the single bit `⟨node k, (x, x)⟩`, a pair of nodes with the single bit
  `⟨pair k₁ k₂, (x₁, x₂)⟩`, the constant of `F⁺ ∩ G⁺` is `0`, and every annotation has all
  bits set.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The kinds of gadget nodes. -/
inductive Kind
  | vtx
  | esc
  | top
  deriving DecidableEq

instance : Fintype Kind := ⟨{.vtx, .esc, .top}, fun k => by cases k <;> decide⟩

/-- The gadget node of a kind and a coordinate (the coordinate of `top` is ignored). -/
def Kind.toNode {A : Type} : Kind → A → Gadget.Node A
  | .vtx, x => .vtx x
  | .esc, x => .esc x
  | .top, _ => .top

/-- The tags of the interpretation. -/
inductive OTag (n c : ℕ)
  | fact (j : Fin n) (ka kb : Kind)
  | node (k : Kind)
  | pair (k₁ k₂ : Kind)
  | pad (i : Fin c)
  deriving DecidableEq, Fintype

namespace OTag

variable {n c : ℕ}

/-- `0` for the fact tags, `1` for the bit positions. -/
def isPos : OTag n c → ℕ
  | fact _ _ _ => 0
  | _ => 1

/-- The atom of a fact tag. -/
def atomIdx : OTag n c → Option (Fin n)
  | fact j _ _ => some j
  | _ => none

/-- A rank of the tags, the fact tags first. -/
noncomputable def rk (t : OTag n c) : ℕ :=
  t.isPos * Fintype.card (OTag n c) + (Fintype.equivFin (OTag n c) t : ℕ)

theorem isPos_le (t : OTag n c) : t.isPos ≤ 1 := by cases t <;> simp [isPos]

theorem rk_inj {t t' : OTag n c} (h : t.rk = t'.rk) : t = t' := by
  unfold rk at h
  have h1 := (Fintype.equivFin (OTag n c) t).isLt
  have h2 := (Fintype.equivFin (OTag n c) t').isLt
  have hp := isPos_le t
  have hp' := isPos_le t'
  have : (Fintype.equivFin (OTag n c) t : ℕ) = Fintype.equivFin (OTag n c) t' := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h0 | h0 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp' with h0' | h0' <;>
    rw [h0, h0'] at h <;> omega
  exact (Fintype.equivFin (OTag n c)).injective (Fin.ext this)

theorem rk_lt {t t' : OTag n c} (h : t.isPos = 0) (h' : t'.isPos = 1) : t.rk < t'.rk := by
  unfold rk
  rw [h, h']
  have := (Fintype.equivFin (OTag n c) t).isLt
  omega

end OTag

/-- The ordered expansion of the vocabulary of graphs with marked sources and targets. -/
abbrev L0 : Language := Language.stGraph.sum Language.order

/-! ### Formulas on the input -/

section Formulas

variable {α : Type}

noncomputable def edgeF (x y : α) : L0.Formula α :=
  Relations.formula₂ sgEdgeO (Term.var x) (Term.var y)
noncomputable def srcF (x : α) : L0.Formula α :=
  Relations.formula₁ sgSourceO (Term.var x)
noncomputable def tgtF (x : α) : L0.Formula α :=
  Relations.formula₁ sgTargetO (Term.var x)
noncomputable def deF (x y : α) : L0.Formula α :=
  fo%[x, y] edgeF⟨x, y⟩ ∧ ∀ c, edgeF⟨x, c⟩ → c ≐ y
noncomputable def fsF (x y : α) : L0.Formula α :=
  fo%[x, y] ¬ tgtF⟨x⟩ ∧ deF⟨x, y⟩ ∧ ¬ (x ≐ y)
noncomputable def hasFsF (x : α) : L0.Formula α :=
  fo%[x] ∃ w, fsF⟨x, w⟩

/-- The `R`-facts of the gadget between nodes of the given kinds. -/
noncomputable def r0F : Kind → Kind → α → α → L0.Formula α
  | .vtx, .vtx, x, y => fo%[x, y] x ≐ y ∨ fsF⟨y, x⟩
  | .top, .vtx, _, y => tgtF y
  | .vtx, .esc, x, y => fo%[x, y] x ≐ y ∧ srcF⟨x⟩
  | .top, .top, _, _ => ⊤
  | _, _, _, _ => ⊥

/-- The `S`-facts of the gadget between nodes of the given kinds. -/
noncomputable def s0F : Kind → Kind → α → α → L0.Formula α
  | .vtx, .vtx, x, y => fo%[x, y] x ≐ y ∨ fsF⟨y, x⟩
  | .top, .vtx, _, y => tgtF y
  | .esc, .vtx, x, y => fo%[x, y] x ≐ y ∧ ¬ tgtF⟨y⟩ ∧ ¬ hasFsF⟨y⟩
  | .top, .top, _, _ => ⊤
  | _, _, _, _ => ⊥

/-- A coordinate of kind `top` holds the least element. -/
noncomputable def canonF (k : Kind) (x : α) : L0.Formula α :=
  if k = .top then minF x else ⊤

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] (v : α → A)

abbrev GR0 := Gadget.R0 (A := A) SGEdge SGSource SGTarget
abbrev GS0 := Gadget.S0 (A := A) SGEdge SGTarget
abbrev GFs := Gadget.Fs (A := A) SGEdge SGTarget

@[simp] theorem realize_edgeF (x y : α) : (edgeF x y).Realize v ↔ SGEdge (v x) (v y) := by
  rw [edgeF, Formula.realize_rel₂]; simp [SGEdge]
@[simp] theorem realize_srcF (x : α) : (srcF x).Realize v ↔ SGSource (v x) := by
  rw [srcF, Formula.realize_rel₁]; simp [SGSource]
@[simp] theorem realize_tgtF (x : α) : (tgtF x).Realize v ↔ SGTarget (v x) := by
  rw [tgtF, Formula.realize_rel₁]; simp [SGTarget]
@[simp] theorem realize_deF (x y : α) :
    (deF x y).Realize v ↔ Gadget.DE SGEdge (v x) (v y) := by
  rw [deF]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, realize_edgeF,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  unfold Gadget.DE
  exact and_congr Iff.rfl ⟨fun h c => h (fun _ => c), fun h i => h (i 0)⟩
@[simp] theorem realize_fsF (x y : α) : (fsF x y).Realize v ↔ GFs (v x) (v y) := by
  rw [fsF]
  simp only [Formula.realize_inf, Formula.realize_not, realize_tgtF, realize_deF,
    Formula.realize_equal, Term.realize_var]
  rfl
@[simp] theorem realize_hasFsF (x : α) : (hasFsF x).Realize v ↔ ∃ w, GFs (v x) w := by
  rw [hasFsF]
  simp only [Formula.realize_iExs, realize_fsF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨w, h⟩ => ⟨fun _ => w, h⟩⟩

/-- The `R`-facts of the gadget between nodes of the given kinds, on the input. -/
def R0Sem : Kind → Kind → A → A → Prop
  | .vtx, .vtx, a, b => a = b ∨ GFs b a
  | .top, .vtx, _, b => SGTarget b
  | .vtx, .esc, a, b => a = b ∧ SGSource a
  | .top, .top, _, _ => True
  | _, _, _, _ => False

/-- The `S`-facts of the gadget between nodes of the given kinds, on the input. -/
def S0Sem : Kind → Kind → A → A → Prop
  | .vtx, .vtx, a, b => a = b ∨ GFs b a
  | .top, .vtx, _, b => SGTarget b
  | .esc, .vtx, a, b => a = b ∧ ¬ SGTarget b ∧ ¬ ∃ w, GFs b w
  | .top, .top, _, _ => True
  | _, _, _, _ => False

omit [LinearOrder A] in
theorem R0_iff (k₁ k₂ : Kind) (a b : A) :
    GR0 (k₁.toNode a) (k₂.toNode b) ↔ R0Sem k₁ k₂ a b := by
  cases k₁ <;> cases k₂ <;> simp only [Kind.toNode, R0Sem] <;> constructor <;> intro h
  · cases h with
    | diag => exact .inl rfl
    | step _ _ h => exact .inr h
  · rcases h with rfl | h
    · exact Gadget.R0.diag _
    · exact Gadget.R0.step _ _ h
  · cases h with
    | esc _ h => exact ⟨rfl, h⟩
  · obtain ⟨rfl, h⟩ := h; exact Gadget.R0.esc _ h
  all_goals first
    | (cases h; done)
    | exact h.elim
    | skip
  · cases h with
    | tgt _ h => exact h
  · exact Gadget.R0.tgt _ h
  · trivial
  · exact Gadget.R0.top

omit [LinearOrder A] in
theorem S0_iff (k₁ k₂ : Kind) (a b : A) :
    GS0 (k₁.toNode a) (k₂.toNode b) ↔ S0Sem k₁ k₂ a b := by
  cases k₁ <;> cases k₂ <;> simp only [Kind.toNode, S0Sem] <;> constructor <;> intro h
  · cases h with
    | diag => exact .inl rfl
    | step _ _ h => exact .inr h
  · rcases h with rfl | h
    · exact Gadget.S0.diag _
    · exact Gadget.S0.step _ _ h
  all_goals first
    | (cases h; done)
    | exact h.elim
    | skip
  · cases h with
    | esc _ h1 h2 => exact ⟨rfl, h1, fun ⟨w, hw⟩ => h2 w hw⟩
  · obtain ⟨rfl, h1, h2⟩ := h
    exact Gadget.S0.esc _ h1 (fun w hw => h2 ⟨w, hw⟩)
  · cases h with
    | tgt _ h => exact h
  · exact Gadget.S0.tgt _ h
  · trivial
  · exact Gadget.S0.top

theorem realize_r0F (k₁ k₂ : Kind) (x y : α) :
    (r0F k₁ k₂ x y).Realize v ↔ GR0 (k₁.toNode (v x)) (k₂.toNode (v y)) := by
  rw [R0_iff]
  cases k₁ <;> cases k₂ <;>
    simp only [r0F, R0Sem, Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var, realize_fsF, realize_srcF, realize_tgtF, Formula.realize_top,
      Formula.realize_bot]

theorem realize_s0F (k₁ k₂ : Kind) (x y : α) :
    (s0F k₁ k₂ x y).Realize v ↔ GS0 (k₁.toNode (v x)) (k₂.toNode (v y)) := by
  rw [S0_iff]
  cases k₁ <;> cases k₂ <;>
    simp only [s0F, S0Sem, Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var, realize_fsF, realize_hasFsF, realize_tgtF, Formula.realize_not,
      Formula.realize_top, Formula.realize_bot]

theorem realize_canonF (k : Kind) (x : α) :
    (canonF k x).Realize v ↔ (k = .top → ∀ a : A, v x ≤ a) := by
  unfold canonF
  split_ifs with h
  · simp [h]
  · simp [h]

end Formulas

/-! ### The interpretation -/

variable (P : Problem.Param) (tc : Problem.TwoCycle P.q) (c : ℕ)

/-- The tags. -/
abbrev Tag := OTag P.q.length c

/-- The atom `j` has a variable outside `G⁺`: its facts depend on the first node. -/
def depA (j : Fin P.q.length) : Prop := ∃ z ∈ (P.q.atom j).vars, ¬ tc.Gp z
/-- The atom `j` has a variable outside `F⁺`: its facts depend on the second node. -/
def depB (j : Fin P.q.length) : Prop := ∃ z ∈ (P.q.atom j).vars, ¬ tc.Fp z

theorem length_vars (j : Fin P.q.length) : (P.q.atom j).vars.length = (P.q.atom j).arity := by
  simp [Problem.Atom.vars, Problem.Atom.arity]

/-- The variable at the attribute `t` of the atom `j`. -/
def varAt (j : Fin P.q.length) (t : Fin (P.q.atom j).arity) : ℕ :=
  (P.q.atom j).vars[t.val]'(by rw [length_vars]; exact t.isLt)

open Classical in
/-- The domain formula of the fact tags: the coordinates of `top` are the least element, a
coordinate that the facts of the atom do not depend on is `top`, and the facts of `F` (of `G`)
are those of the `R`-edges (of the `S`-edges). -/
noncomputable def domF : Tag P c → L0.Formula (Fin 2)
  | .fact j ka kb =>
    canonF ka 0 ⊓ canonF kb 1 ⊓
      (if (depA P tc j ∨ ka = .top) ∧ (depB P tc j ∨ kb = .top) then ⊤ else ⊥) ⊓
      (if j = tc.F then r0F ka kb 0 1 else if j = tc.G then s0F ka kb 0 1 else ⊤)
  | _ => ⊤

open Classical in
/-- The bits of the argument `t` of the facts of the atom `j`. -/
noncomputable def argF (j : Fin P.q.length) (t : Fin (P.q.atom j).arity) :
    Tag P c → Tag P c → L0.Formula (Fin 2 × Fin 2)
  | .fact j' ka kb, t₁ =>
    if j' = j then
      (if tc.Fp (varAt P j t) then
        (if tc.Gp (varAt P j t) then ⊥
         else if t₁ = .node ka then fo%⟨u, v⟩ v ≐ u ∧ v[1] ≐ u else ⊥)
       else if tc.Gp (varAt P j t) then
         (if t₁ = .node kb then fo%⟨u, v⟩ v ≐ u[1] ∧ v[1] ≐ u[1] else ⊥)
       else if t₁ = .pair ka kb then fo%⟨u, v⟩ v ≐ u ∧ v[1] ≐ u[1] else ⊥)
    else ⊥
  | _, _ => ⊥

open Classical in
/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation L0 (Spec.L P) (Tag P c) 2 where
  relFormula := fun {m} R ts => match m, R with
    | _, .le => if (ts 0).rk < (ts 1).rk then ⊤
        else if ts 0 = ts 1 then fo%⟨u, v⟩ ltF⟨u, v⟩ ∨ (u ≐ v ∧ leF⟨u[1], v[1]⟩) else ⊥
    | _, .fact => if (ts 0).isPos = 0 then ⊤ else ⊥
    | _, .atom j => if (ts 0).atomIdx = some j then ⊤ else ⊥
    | _, .arg j t => argF P tc c j t (ts 0) (ts 1)
    | _, .ann => if (ts 0).isPos = 0 ∧ (ts 1).isPos = 1 then ⊤ else ⊥
  domFormula := domF P tc c

end Proof
