import Proof.Walk

/-!
# The gadget database built from a graph

For stable legs `α, β, γ, δ` with body `x`, and a graph on `A` (edge predicate `Ed`,
symmetric and irreflexive in our use), the database has

* for each vertex `u`, an `α`-path `π_u` from `(vtx 0, (u,u))` to `t_u = (vtx |α|, (u,u))`;
* for each ordered pair `z = (u, v)` with `Ed u v`, a copy of the gadget, made of tails
  `p₂ = tl 0`, `p₄ = tl 1`, heads `q₁ = hd 0`, `q₃ = hd 1`, `q₅ = hd 2`, `q₆ = hd 3`,
  in-legs `A₂ = il 0`, `C₂ = il 1` (ending at `p₂`), `A₄ = il 2`, `C₄ = il 3` (ending at `p₄`),
  out-legs `B₁ = ol 0`, `D₁ = ol 1` (from `q₁`), `D₃ = ol 2` (from `q₃`), `B₅ = ol 3`,
  `D₅ = ol 4` (from `q₅`), `B₆ = ol 5` (from `q₆`), and the `x`-facts
  `t_u → q₁`, `p₂ → q₁`, `p₂ → q₃`, `p₄ → q₃`, `p₄ → q₅`, `p₄ → q₆`, `t_v → q₆`.
-/

namespace Proof

open Problem Spec

/-- Tags of the nodes. Indices beyond the leg lengths are junk (they occur in no fact). -/
inductive Tag (M : ℕ)
  | vtx (i : Fin M)
  | tl (p : Fin 2)
  | hd (h : Fin 4)
  | il (l : Fin 4) (i : Fin M)
  | ol (l : Fin 6) (j : Fin M)
  deriving DecidableEq, Fintype

/-- Tags without their position indices. -/
inductive Shape
  | vtx
  | tl (p : Fin 2)
  | hd (h : Fin 4)
  | il (l : Fin 4)
  | ol (l : Fin 6)
  deriving DecidableEq, Fintype

def Tag.shape {M : ℕ} : Tag M → Shape
  | .vtx _ => .vtx
  | .tl p => .tl p
  | .hd h => .hd h
  | .il l _ => .il l
  | .ol l _ => .ol l

/-- Kind of an in-leg: `true` for `α` (`A₂`, `A₄`), `false` for `γ` (`C₂`, `C₄`). -/
def inKind (l : Fin 4) : Bool := l.val % 2 == 0

/-- The tail an in-leg ends at. -/
def inTail (l : Fin 4) : Fin 2 := ⟨l.val / 2, by omega⟩

/-- Kind of an out-leg: `true` for `β`, `false` for `δ`. -/
def outKind : Fin 6 → Bool := ![true, false, false, true, false, true]

/-- The head an out-leg starts from. -/
def outHead : Fin 6 → Fin 4 := ![0, 0, 1, 2, 2, 3]

/-- The `x`-facts between tails and heads. -/
def XE (p : Fin 2) (h : Fin 4) : Prop := (p.val = 0 ∧ h.val ≤ 1) ∨ (p.val = 1 ∧ 1 ≤ h.val)

instance (p : Fin 2) (h : Fin 4) : Decidable (XE p h) := by unfold XE; infer_instance

variable {n : ℕ} {L : Set (List (Fin n))} (lg : Legs L)

/-- The size bound on indices. -/
def Mx : ℕ := lg.α.length + lg.β.length + lg.γ.length + lg.δ.length + 1

/-- The template facts between tags. -/
def TF {M : ℕ} : Tag M → Fin n → Tag M → Prop
  | .vtx i, a, .vtx i' => i'.val = i.val + 1 ∧ lg.α[i.val]? = some a
  | .vtx i, a, .hd h => i.val = lg.α.length ∧ (h = 0 ∨ h = 3) ∧ a = lg.x
  | .il l i, a, .il l' i' =>
      l' = l ∧ i'.val = i.val + 1 ∧ i'.val < (inW lg (inKind l)).length ∧
        (inW lg (inKind l))[i.val]? = some a
  | .il l i, a, .tl p =>
      inTail l = p ∧ i.val + 1 = (inW lg (inKind l)).length ∧
        (inW lg (inKind l))[i.val]? = some a
  | .tl p, a, .hd h => XE p h ∧ a = lg.x
  | .hd h, a, .ol l j => outHead l = h ∧ j.val = 0 ∧ (outW lg (outKind l))[0]? = some a
  | .ol l j, a, .ol l' j' =>
      l' = l ∧ j'.val = j.val + 1 ∧ (outW lg (outKind l))[j'.val]? = some a
  | _, _, _ => False

/-- The map from tags to the cross template. -/
def ρt {M : ℕ} : Tag M → TN
  | .vtx i => if i.val < lg.α.length then .pre true i.val else .P
  | .tl _ => .P
  | .hd _ => .Q
  | .il l i => .pre (inKind l) i.val
  | .ol l j => .post (outKind l) j.val

theorem TF_hom {M : ℕ} (t : Tag M) (a : Fin n) (t' : Tag M) (h : TF lg t a t') :
    TStep lg (ρt lg t) a (ρt lg t') := by
  cases t <;> cases t' <;> simp only [TF] at h <;> try exact h.elim
  · -- vtx → vtx
    rename_i i i'
    obtain ⟨h1, h2⟩ := h
    have hi : i.val < lg.α.length := (List.getElem?_eq_some_iff.mp h2).1
    simp only [ρt, hi, ↓reduceIte]
    by_cases hi' : i'.val < lg.α.length
    · simp only [hi', ↓reduceIte, TStep, inW, ↓reduceIte]
      exact ⟨trivial, h1, by omega, h2⟩
    · simp only [hi', ↓reduceIte, TStep, inW, ↓reduceIte]
      exact ⟨by omega, h2⟩
  · -- vtx → hd
    rename_i i hh
    obtain ⟨h1, -, h3⟩ := h
    simp only [ρt, h1, lt_irrefl, ↓reduceIte, TStep]
    exact h3
  · -- tl → hd
    exact h.2
  · -- hd → ol
    rename_i hh l j
    obtain ⟨-, h2, h3⟩ := h
    simp only [ρt, TStep]
    exact ⟨h2, h3⟩
  · -- il → tl
    rename_i l i p
    obtain ⟨-, h2, h3⟩ := h
    simp only [ρt, TStep]
    exact ⟨h2, h3⟩
  · -- il → il
    rename_i l i l' i'
    obtain ⟨rfl, h2, h3, h4⟩ := h
    simp only [ρt, TStep]
    exact ⟨trivial, h2, by omega, h4⟩
  · -- ol → ol
    rename_i l j l' j'
    obtain ⟨rfl, h2, h3⟩ := h
    simp only [ρt, TStep]
    exact ⟨trivial, h2, h2 ▸ h3⟩

/-! ## The database -/

section DB

variable {A : Type} (Ed : A → A → Prop)

/-- The tuple condition of a fact, according to the tags of its endpoints: vertex facts
stay on a diagonal tuple `(u, u)`; the `x`-fact from `t_u` to `q₁` of gadget `(u, v)`, and
from `t_v` to `q₆` of gadget `(u, v)`; all other facts stay inside a gadget tuple `z` with
`Ed (z 0) (z 1)`. -/
def ConnP {M : ℕ} : Tag M → Tag M → (Fin 2 → A) → (Fin 2 → A) → Prop
  | .vtx _, .vtx _, z, z' => z' 0 = z 0 ∧ z' 1 = z 1 ∧ z 0 = z 1
  | .vtx _, .hd h, z, z' =>
      z 0 = z 1 ∧ (if h = 0 then z' 0 = z 0 else z' 1 = z 0) ∧ Ed (z' 0) (z' 1)
  | _, _, z, z' => z' 0 = z 0 ∧ z' 1 = z 1 ∧ Ed (z 0) (z 1)

/-- Nodes of the database. -/
abbrev Nd (A : Type) := Tag (Mx lg) × (Fin 2 → A)

/-- Facts. -/
abbrev Fct (A : Type) := Nd lg A × Fin n × Nd lg A

/-- The facts of the database. -/
def GE (u : Nd lg A) (a : Fin n) (v : Nd lg A) : Prop :=
  TF lg u.1 a v.1 ∧ ConnP Ed u.1 v.1 u.2 v.2

/-- The marked elements: `(vtx 0, (u, u))` for marked `u`, and the four heads of each
gadget. -/
def GM (Mk : A → Prop) (u : Nd lg A) : Prop :=
  (u.1 = .vtx ⟨0, by unfold Mx; omega⟩ ∧ u.2 0 = u.2 1 ∧ Mk (u.2 0)) ∨
    (∃ h, u.1 = .hd h ∧ Ed (u.2 0) (u.2 1))

/-- The owner of a fact: the vertex `u` for the facts of `π_u`, the gadget tuple `z`
otherwise. -/
def owner (f : Fct lg A) : A ⊕ (Fin 2 → A) :=
  match f.2.2.1 with
  | .vtx _ => .inl (f.2.2.2 0)
  | _ => .inr f.2.2.2

/-- The key of a fact: the shapes of its endpoints. -/
def key (f : Fct lg A) : Shape × Shape := (f.1.1.shape, f.2.2.1.shape)

theorem ρ_hom (u : Nd lg A) (a : Fin n) (v : Nd lg A) (h : GE lg Ed u a v) :
    TStep lg (ρt lg u.1) a (ρt lg v.1) :=
  TF_hom lg _ _ _ h.1

end DB

end Proof
