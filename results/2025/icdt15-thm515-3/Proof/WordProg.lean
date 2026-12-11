import Spec

/-!
# Word programs: first-order interpretations that output words

A *word program* describes a word over `Spec.Tok` built from an ordered input
structure by concatenation, first-order guards, and loops over the elements of
the input in increasing order. It compiles to a relativized first-order
interpretation (over the ordered expansion of the input vocabulary) whose
output is a word structure for `Spec.L` (`Spec.IsWord`), whose word, read along
its order, is the denotation of the program.

The positions of the output are the *leaves* (token nodes) of the program,
tagged by their index, with one coordinate per loop variable; coordinate `0` is
never bound by a loop and is the minimum of the input, and so are the
coordinates not bound on the path to a leaf. The order of the positions is the
lexicographic order of their paths in the program tree, the loop items being
compared by the values of their variables.
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace PF

namespace WP

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}

/-- The items of a path in a program tree. -/
inductive Item (D : ℕ) | l | r | g | lp (k : Fin (D + 1))
  deriving DecidableEq

/-- Word programs over the ordered expansion of `L`, with loop variables
among the coordinates `Fin (D + 1)`. -/
inductive Prog (L : FirstOrder.Language.{0, 0}) (D : ℕ) where
  | nil : Prog L D
  | tok (t : Spec.Tok) : Prog L D
  | cat (p q : Prog L D) : Prog L D
  | guard (g : (L.sum Language.order).Formula (Fin (D + 1))) (p : Prog L D) : Prog L D
  | loop (k : Fin (D + 1)) (p : Prog L D) : Prog L D

/-- A leaf of a program: its path, its token, the coordinates bound on its
path, and the guards on its path (relabeled so that unbound coordinates read
coordinate `0`). -/
structure Leaf (L : FirstOrder.Language.{0, 0}) (D : ℕ) where
  path : List (Item D)
  tok : Spec.Tok
  inner : Finset (Fin (D + 1))
  guards : List ((L.sum Language.order).Formula (Fin (D + 1)))

/-- Reading unbound coordinates as coordinate `0`. -/
def mask (B : Finset (Fin (D + 1))) (i : Fin (D + 1)) : Fin (D + 1) := if i ∈ B then i else 0

/-- The leaves of a program, in the context of the bound coordinates `B`. -/
def leaves : Finset (Fin (D + 1)) → Prog L D → List (Leaf L D)
  | _, .nil => []
  | _, .tok t => [⟨[], t, ∅, []⟩]
  | B, .cat p q => (leaves B p).map (fun ℓ => { ℓ with path := .l :: ℓ.path }) ++
      (leaves B q).map (fun ℓ => { ℓ with path := .r :: ℓ.path })
  | B, .guard g p => (leaves B p).map (fun ℓ =>
      { ℓ with path := .g :: ℓ.path, guards := g.relabel (mask B) :: ℓ.guards })
  | B, .loop k p => (leaves (insert k B) p).map (fun ℓ =>
      { ℓ with path := .lp k :: ℓ.path, inner := insert k ℓ.inner })

/-- Well-formedness: a loop never binds an already bound coordinate. -/
def WF : Finset (Fin (D + 1)) → Prog L D → Prop
  | _, .nil => True
  | _, .tok _ => True
  | B, .cat p q => WF B p ∧ WF B q
  | B, .guard _ p => WF B p
  | B, .loop k p => k ∉ B ∧ WF (insert k B) p

/-! ### Formulas -/

/-- `x < y` over the ordered expansion. -/
def ltF {α : Type} (x y : α) : (L.sum Language.order).Formula α :=
  Relations.formula₂ (leSymb : (L.sum Language.order).Relations 2) (Term.var x) (Term.var y) ⊓ ∼(Term.equal (Term.var x) (Term.var y))

/-- `x = y`. -/
def eqF {α : Type} (x y : α) : (L.sum Language.order).Formula α :=
  Term.equal (Term.var x) (Term.var y)

/-- The lexicographic comparison of two paths. -/
def lexF : List (Item D) → List (Item D) → (L.sum Language.order).Formula (Fin 2 × Fin (D + 1))
  | .l :: r₁, .l :: r₂ => lexF r₁ r₂
  | .l :: _, .r :: _ => ⊤
  | .r :: r₁, .r :: r₂ => lexF r₁ r₂
  | .g :: r₁, .g :: r₂ => lexF r₁ r₂
  | .lp k :: r₁, .lp k' :: r₂ => ltF (0, k) (1, k') ⊔ (eqF (0, k) (1, k') ⊓ lexF r₁ r₂)
  | _, _ => ⊥

/-- `x` is the minimum. -/
noncomputable def minF {α : Type} (x : α) : (L.sum Language.order).Formula α :=
  Formula.iAlls (Fin 1)
    (Relations.formula₂ (leSymb : (L.sum Language.order).Relations 2) (Term.var (Sum.inl x)) (Term.var (Sum.inr 0)))

/-- The conjunction of a list of formulas. -/
def conjF {α : Type} : List ((L.sum Language.order).Formula α) → (L.sum Language.order).Formula α
  | [] => ⊤
  | φ :: φs => φ ⊓ conjF φs

/-- The domain formula of a leaf. -/
noncomputable def domF (ℓ : Leaf L D) : (L.sum Language.order).Formula (Fin (D + 1)) :=
  minF 0 ⊓ Formula.iInf (fun i : Fin (D + 1) => if i ∈ ℓ.inner ∨ i = 0 then ⊤ else eqF i 0) ⊓
    conjF ℓ.guards

/-- The tags of the interpretation of a program: its leaves. -/
abbrev Tag (p : Prog L D) : Type := Fin (leaves {0} p).length

/-- The leaf of a tag. -/
def leafOf (p : Prog L D) (t : Tag p) : Leaf L D := (leaves {0} p)[t]

/-- The relation formulas of the interpretation of a program. -/
def relF (p : Prog L D) : ∀ {n}, Spec.L.Relations n → (Fin n → Tag p) →
    (L.sum Language.order).Formula (Fin n × Fin (D + 1))
  | _, .lt, ts => lexF (leafOf p (ts 0)).path (leafOf p (ts 1)).path
  | _, .digit0, ts => if (leafOf p (ts 0)).tok = .digit0 then ⊤ else ⊥
  | _, .digit1, ts => if (leafOf p (ts 0)).tok = .digit1 then ⊤ else ⊥
  | _, .endNum, ts => if (leafOf p (ts 0)).tok = .endNum then ⊤ else ⊥
  | _, .endList, ts => if (leafOf p (ts 0)).tok = .endList then ⊤ else ⊥
  | _, .endItem, ts => if (leafOf p (ts 0)).tok = .endItem then ⊤ else ⊥
  | _, .endGroup, ts => if (leafOf p (ts 0)).tok = .endGroup then ⊤ else ⊥

/-- **The interpretation of a program.** -/
noncomputable def interp (p : Prog L D) :
    RelFOInterpretation (L.sum Language.order) Spec.L (Tag p) (D + 1) where
  relFormula := relF p
  domFormula t := domF (leafOf p t)

/-! ### Semantics -/

section Sem

variable {A : Type} [L.Structure A] [LinearOrder A]

open Classical in
/-- The denotation of a program, the loops running along `sorted`. -/
noncomputable def den (sorted : List A) : Prog L D → (Fin (D + 1) → A) → List Spec.Tok
  | .nil, _ => []
  | .tok t, _ => [t]
  | .cat p q, e => den sorted p e ++ den sorted q e
  | .guard g p, e => if g.Realize e then den sorted p e else []
  | .loop k p, e => sorted.flatMap fun a => den sorted p (Function.update e k a)

open Classical in
/-- The positions of a program: leaf index and coordinates. -/
noncomputable def enum (sorted : List A) : Prog L D → (Fin (D + 1) → A) →
    List (ℕ × (Fin (D + 1) → A))
  | .nil, _ => []
  | .tok _, e => [(0, e)]
  | .cat p q, e => enum sorted p e ++
      (enum sorted q e).map fun x => (x.1 + (leaves ∅ p).length, x.2)
  | .guard g p, e => if g.Realize e then enum sorted p e else []
  | .loop k p, e => sorted.flatMap fun a => enum sorted p (Function.update e k a)

/-- The lexicographic order of paths. -/
def PLt : List (Item D) → (Fin (D + 1) → A) → List (Item D) → (Fin (D + 1) → A) → Prop
  | .l :: r₁, w₁, .l :: r₂, w₂ => PLt r₁ w₁ r₂ w₂
  | .l :: _, _, .r :: _, _ => True
  | .r :: r₁, w₁, .r :: r₂, w₂ => PLt r₁ w₁ r₂ w₂
  | .g :: r₁, w₁, .g :: r₂, w₂ => PLt r₁ w₁ r₂ w₂
  | .lp k :: r₁, w₁, .lp k' :: r₂, w₂ => w₁ k < w₂ k' ∨ (w₁ k = w₂ k' ∧ PLt r₁ w₁ r₂ w₂)
  | _, _, _, _ => False

/-! ### Formulas, semantically -/

theorem realize_eqF {α : Type} (x y : α) (v : α → A) :
    (eqF (L := L) x y).Realize v ↔ v x = v y := by
  simp [eqF]

theorem realize_ltF {α : Type} (x y : α) (v : α → A) :
    (ltF (L := L) x y).Realize v ↔ v x < v y := by
  simp only [ltF, Formula.realize_inf, Formula.realize_rel₂, Formula.realize_not,
    Formula.realize_equal, Term.realize_var]
  rw [relMap_leSymb]
  simp [lt_iff_le_and_ne]

theorem realize_minF {α : Type} (x : α) (v : α → A) :
    (minF (L := L) x).Realize v ↔ ∀ a, v x ≤ a := by
  simp only [minF, Formula.realize_iAlls, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr]
  rw [forall_congr' fun _ => relMap_leSymb (L := L.sum Language.order) _]
  constructor
  · intro h a; simpa using h ![a]
  · intro h i; simpa using h (i 0)

theorem realize_conjF {α : Type} (l : List ((L.sum Language.order).Formula α)) (v : α → A) :
    (conjF l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [conjF]
  | cons φ l ih => simp [conjF, ih]

theorem realize_lexF (r₁ r₂ : List (Item D)) (v : Fin 2 × Fin (D + 1) → A) :
    (lexF (L := L) r₁ r₂).Realize v ↔ PLt r₁ (fun j => v (0, j)) r₂ (fun j => v (1, j)) := by
  induction r₁ generalizing r₂ with
  | nil => cases r₂ <;> simp [lexF, PLt]
  | cons a r₁ ih =>
    cases r₂ with
    | nil => cases a <;> simp [lexF, PLt]
    | cons b r₂ =>
      cases a <;> cases b <;> simp [lexF, PLt, ih, realize_ltF, realize_eqF]

theorem PLt_irrefl (r : List (Item D)) (w : Fin (D + 1) → A) : ¬ PLt r w r w := by
  induction r with
  | nil => simp [PLt]
  | cons a r ih => cases a <;> simp [PLt, ih]

theorem PLt_asymm (r₁ r₂ : List (Item D)) (w₁ w₂ : Fin (D + 1) → A) :
    PLt r₁ w₁ r₂ w₂ → ¬ PLt r₂ w₂ r₁ w₁ := by
  induction r₁ generalizing r₂ with
  | nil => cases r₂ <;> simp [PLt]
  | cons a r₁ ih =>
    cases r₂ with
    | nil => cases a <;> simp [PLt]
    | cons b r₂ =>
      cases a <;> cases b <;> simp only [PLt]
      all_goals first
        | exact ih r₂
        | (simp; done)
        | (rintro (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
           · exact lt_asymm h h'
           · exact absurd h (h1' ▸ lt_irrefl _)
           · exact absurd h' (h1 ▸ lt_irrefl _)
           · exact ih r₂ h2 h2')

/-! ### Leaves -/

/-- The shape of a leaf: what does not depend on the context. -/
def Leaf.shape (ℓ : Leaf L D) : List (Item D) × Spec.Tok × Finset (Fin (D + 1)) :=
  (ℓ.path, ℓ.tok, ℓ.inner)

theorem leaves_shape (p : Prog L D) (B B' : Finset (Fin (D + 1))) :
    (leaves B p).map Leaf.shape = (leaves B' p).map Leaf.shape := by
  induction p generalizing B B' with
  | nil => rfl
  | tok t => rfl
  | cat p q ihp ihq =>
    simp only [leaves, List.map_append, List.map_map]
    have h1 := congrArg (List.map fun x : List (Item D) × Spec.Tok × Finset (Fin (D + 1)) =>
      (Item.l :: x.1, x.2)) (ihp B B')
    have h2 := congrArg (List.map fun x : List (Item D) × Spec.Tok × Finset (Fin (D + 1)) =>
      (Item.r :: x.1, x.2)) (ihq B B')
    simp only [List.map_map] at h1 h2
    exact congrArg₂ (· ++ ·) h1 h2
  | guard g p ih =>
    simp only [leaves, List.map_map]
    have h1 := congrArg (List.map fun x : List (Item D) × Spec.Tok × Finset (Fin (D + 1)) =>
      (Item.g :: x.1, x.2)) (ih B B')
    simp only [List.map_map] at h1
    exact h1
  | loop k p ih =>
    simp only [leaves, List.map_map]
    have h1 := congrArg (List.map fun x : List (Item D) × Spec.Tok × Finset (Fin (D + 1)) =>
      (Item.lp k :: x.1, x.2.1, insert k x.2.2)) (ih (insert k B) (insert k B'))
    simp only [List.map_map] at h1
    exact h1

theorem length_leaves (p : Prog L D) (B B' : Finset (Fin (D + 1))) :
    (leaves B p).length = (leaves B' p).length := by
  have := congrArg List.length (leaves_shape p B B')
  simpa using this

theorem leaves_getElem?_shape (p : Prog L D) (B B' : Finset (Fin (D + 1))) (t : ℕ) :
    ((leaves B p)[t]?).map Leaf.shape = ((leaves B' p)[t]?).map Leaf.shape := by
  rw [← List.getElem?_map, ← List.getElem?_map, leaves_shape p B B']

/-- Coordinates bound inside a well-formed program are not bound outside. -/
theorem inner_disjoint : ∀ (p : Prog L D) (B : Finset (Fin (D + 1))), WF B p →
    ∀ ℓ ∈ leaves B p, ∀ i ∈ ℓ.inner, i ∉ B := by
  intro p
  induction p with
  | nil => intro B _ ℓ h; simp [leaves] at h
  | tok t => intro B _ ℓ h; simp [leaves] at h; subst h; simp
  | cat p q ihp ihq =>
    intro B hwf ℓ h
    simp only [leaves, List.mem_append, List.mem_map] at h
    rcases h with ⟨ℓ', h', rfl⟩ | ⟨ℓ', h', rfl⟩
    · exact ihp B hwf.1 ℓ' h'
    · exact ihq B hwf.2 ℓ' h'
  | guard g p ih =>
    intro B hwf ℓ h
    simp only [leaves, List.mem_map] at h
    obtain ⟨ℓ', h', rfl⟩ := h
    exact ih B hwf ℓ' h'
  | loop k p ih =>
    intro B hwf ℓ h
    simp only [leaves, List.mem_map] at h
    obtain ⟨ℓ', h', rfl⟩ := h
    intro i hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact hwf.1
    · exact fun hB => ih (insert k B) hwf.2 ℓ' h' i hi (Finset.mem_insert_of_mem hB)

/-! ### The positions -/

section Enum

variable (sorted : List A)

theorem mem_enum (hall : ∀ a, a ∈ sorted) : ∀ (p : Prog L D) (B : Finset (Fin (D + 1)))
    (e : Fin (D + 1) → A), WF B p → (0 : Fin (D + 1)) ∈ B → (∀ i ∉ B, e i = e 0) →
    ∀ (t : ℕ) (w : Fin (D + 1) → A), (t, w) ∈ enum sorted p e ↔
      ∃ ℓ, (leaves B p)[t]? = some ℓ ∧ (∀ i ∉ ℓ.inner, w i = e i) ∧ ∀ g ∈ ℓ.guards, g.Realize w := by
  intro p
  induction p with
  | nil => intro B e _ _ _ t w; simp [enum, leaves]
  | tok tk =>
    intro B e _ _ _ t w
    simp only [enum, List.mem_singleton, Prod.mk.injEq, leaves]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨_, rfl, by simp, by simp⟩
    · rintro ⟨ℓ, hℓ, hw, -⟩
      cases t with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hℓ
        subst hℓ
        exact ⟨rfl, funext fun i => hw i (by simp)⟩
      | succ t => simp at hℓ
  | cat p q ihp ihq =>
    intro B e hwf h0 hpad t w
    have hn : (leaves ∅ p).length = (leaves B p).length := length_leaves p ∅ B
    simp only [enum, List.mem_append, List.mem_map, leaves]
    constructor
    · rintro (h | ⟨⟨t', w'⟩, h, he⟩)
      · obtain ⟨ℓ, hℓ, hw, hg⟩ := (ihp B e hwf.1 h0 hpad t w).mp h
        have ht : t < (leaves B p).length := by
          by_contra hh; rw [List.getElem?_eq_none (by omega)] at hℓ; simp at hℓ
        refine ⟨{ ℓ with path := .l :: ℓ.path }, ?_, hw, hg⟩
        rw [List.getElem?_append_left (by simpa using ht), List.getElem?_map, hℓ]; rfl
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨ℓ, hℓ, hw, hg⟩ := (ihq B e hwf.2 h0 hpad t' w').mp h
        refine ⟨{ ℓ with path := .r :: ℓ.path }, ?_, hw, hg⟩
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_map]
        simp [hn, hℓ]
    · rintro ⟨ℓ, hℓ, hw, hg⟩
      by_cases ht : t < (leaves B p).length
      · rw [List.getElem?_append_left (by simpa using ht), List.getElem?_map] at hℓ
        obtain ⟨ℓ', hℓ', rfl⟩ := Option.map_eq_some_iff.mp hℓ
        exact Or.inl ((ihp B e hwf.1 h0 hpad t w).mpr ⟨ℓ', hℓ', hw, hg⟩)
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hℓ
        obtain ⟨ℓ', hℓ', rfl⟩ := Option.map_eq_some_iff.mp hℓ
        refine Or.inr ⟨(t - (leaves B p).length, w), ?_, ?_⟩
        · exact (ihq B e hwf.2 h0 hpad _ w).mpr ⟨ℓ', by simpa using hℓ', hw, hg⟩
        · simp only [Prod.mk.injEq, and_true]; omega
  | guard g p ih =>
    intro B e hwf h0 hpad t w
    simp only [enum, leaves, List.getElem?_map]
    split_ifs with hg
    · rw [ih B e hwf h0 hpad t w]
      constructor
      · rintro ⟨ℓ, hℓ, hw, hgs⟩
        refine ⟨{ ℓ with path := .g :: ℓ.path, guards := g.relabel (mask B) :: ℓ.guards },
          by rw [hℓ]; rfl, hw, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        refine ⟨?_, hgs⟩
        rw [Formula.realize_relabel]
        convert hg using 1
        funext i
        simp only [Function.comp, mask]
        split_ifs with hi
        · exact hw i (fun hin => inner_disjoint p B hwf ℓ
            (List.mem_of_getElem? hℓ) i hin hi)
        · rw [hpad i hi]
          exact hw 0 (fun hin => inner_disjoint p B hwf ℓ (List.mem_of_getElem? hℓ) 0 hin h0)
      · rintro ⟨ℓ, hℓ, hw, hgs⟩
        obtain ⟨ℓ', hℓ', rfl⟩ := Option.map_eq_some_iff.mp hℓ
        exact ⟨ℓ', hℓ', hw, fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')⟩
    · simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro ℓ hℓ hw hgs
      obtain ⟨ℓ', hℓ', rfl⟩ := Option.map_eq_some_iff.mp hℓ
      apply hg
      have := hgs _ List.mem_cons_self
      rw [Formula.realize_relabel] at this
      convert this using 1
      funext i
      simp only [Function.comp, mask]
      split_ifs with hi
      · exact (hw i (fun hin => inner_disjoint p B hwf ℓ'
          (List.mem_of_getElem? hℓ') i hin hi)).symm
      · rw [hpad i hi]
        exact (hw 0 (fun hin => inner_disjoint p B hwf ℓ' (List.mem_of_getElem? hℓ') 0 hin h0)).symm
  | loop k p ih =>
    intro B e hwf h0 hpad t w
    have hk0 : k ≠ 0 := fun h => hwf.1 (h ▸ h0)
    have hpad' : ∀ a, ∀ i ∉ insert k B, Function.update e k a i = Function.update e k a 0 := by
      intro a i hi
      simp only [Finset.mem_insert, not_or] at hi
      rw [Function.update_of_ne hi.1, Function.update_of_ne (Ne.symm hk0), hpad i hi.2]
    simp only [enum, List.mem_flatMap, leaves, List.getElem?_map]
    constructor
    · rintro ⟨a, -, h⟩
      obtain ⟨ℓ, hℓ, hw, hg⟩ := (ih (insert k B) _ hwf.2 (Finset.mem_insert_of_mem h0)
        (hpad' a) t w).mp h
      refine ⟨{ ℓ with path := .lp k :: ℓ.path, inner := insert k ℓ.inner },
        by rw [hℓ]; rfl, fun i hi => ?_, hg⟩
      simp only [Finset.mem_insert, not_or] at hi
      rw [hw i hi.2, Function.update_of_ne hi.1]
    · rintro ⟨ℓ, hℓ, hw, hg⟩
      obtain ⟨ℓ', hℓ', rfl⟩ := Option.map_eq_some_iff.mp hℓ
      refine ⟨w k, hall _, (ih (insert k B) _ hwf.2 (Finset.mem_insert_of_mem h0)
        (hpad' (w k)) t w).mpr ⟨ℓ', hℓ', fun i hi => ?_, hg⟩⟩
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik]
        exact hw i (by simp [hik, hi])

/-- The path of a leaf index. -/
def pathAt (p : Prog L D) (t : ℕ) : List (Item D) := (((leaves ∅ p)[t]?).map Leaf.path).getD []

/-- The token of a leaf index. -/
def tokAtI (p : Prog L D) (t : ℕ) : Spec.Tok := (((leaves ∅ p)[t]?).map Leaf.tok).getD .digit0

theorem enum_lt : ∀ (p : Prog L D) (e : Fin (D + 1) → A) (t : ℕ) (w : Fin (D + 1) → A),
    (t, w) ∈ enum sorted p e → t < (leaves ∅ p).length := by
  intro p
  induction p with
  | nil => intro e t w h; simp [enum] at h
  | tok tk => intro e t w h; simp [enum] at h; simp [leaves, h.1]
  | cat p q ihp ihq =>
    intro e t w h
    simp only [enum, List.mem_append, List.mem_map] at h
    simp only [leaves, List.length_append, List.length_map]
    rcases h with h | ⟨⟨t', w'⟩, h, he⟩
    · have := ihp e t w h; omega
    · simp only [Prod.mk.injEq] at he
      have := ihq e t' w' h; omega
  | guard g p ih =>
    intro e t w h
    simp only [enum] at h
    split_ifs at h
    · simpa [leaves] using ih e t w h
    · simp at h
  | loop k p ih =>
    intro e t w h
    simp only [enum, List.mem_flatMap] at h
    obtain ⟨a, -, h⟩ := h
    have := ih _ t w h
    simp only [leaves, List.length_map]
    rwa [length_leaves p (insert k ∅) ∅]

theorem pathAt_cat_left {p q : Prog L D} {t : ℕ} (ht : t < (leaves ∅ p).length) :
    pathAt (.cat p q) t = .l :: pathAt p t := by
  simp only [pathAt, leaves]
  rw [List.getElem?_append_left (by simpa using ht), List.getElem?_map]
  rw [List.getElem?_eq_getElem ht]; rfl

theorem pathAt_cat_right {p q : Prog L D} {t : ℕ} (ht : t < (leaves ∅ q).length) :
    pathAt (.cat p q) (t + (leaves ∅ p).length) = .r :: pathAt q t := by
  simp only [pathAt, leaves]
  rw [List.getElem?_append_right (by simp), List.getElem?_map]
  simp only [List.length_map, Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem ht]; rfl

theorem pathAt_guard {g : (L.sum Language.order).Formula (Fin (D + 1))} {p : Prog L D}
    {t : ℕ} (ht : t < (leaves ∅ p).length) :
    pathAt (.guard g p) t = .g :: pathAt p t := by
  simp only [pathAt, leaves, List.getElem?_map]
  rw [List.getElem?_eq_getElem ht]; rfl

theorem pathAt_loop {k : Fin (D + 1)} {p : Prog L D} {t : ℕ} (ht : t < (leaves ∅ p).length) :
    pathAt (.loop k p) t = .lp k :: pathAt p t := by
  simp only [pathAt, leaves, List.getElem?_map]
  rw [length_leaves p ∅ (insert k ∅)] at ht
  rw [List.getElem?_eq_getElem ht]
  have := leaves_getElem?_shape p (insert k ∅) ∅ t
  rw [List.getElem?_eq_getElem ht] at this
  rcases h : (leaves ∅ p)[t]? with _ | ℓ
  · rw [h] at this; simp at this
  · rw [h] at this
    simp only [Option.map_some, Option.some.injEq, Leaf.shape, Prod.mk.injEq] at this
    simpa using this.1

theorem coord_of_mem_enum {p : Prog L D} {B : Finset (Fin (D + 1))} {e : Fin (D + 1) → A}
    (hall : ∀ a, a ∈ sorted) (hwf : WF B p) (h0 : (0 : Fin (D + 1)) ∈ B)
    (hpad : ∀ i ∉ B, e i = e 0) {t : ℕ} {w : Fin (D + 1) → A} (h : (t, w) ∈ enum sorted p e)
    {i : Fin (D + 1)} (hi : i ∈ B) : w i = e i := by
  obtain ⟨ℓ, hℓ, hw, -⟩ := (mem_enum sorted hall p B e hwf h0 hpad t w).mp h
  exact hw i fun hin => inner_disjoint p B hwf ℓ (List.mem_of_getElem? hℓ) i hin hi

theorem pairwise_enum (hall : ∀ a, a ∈ sorted) (hs : sorted.Pairwise (· < ·)) :
    ∀ (p : Prog L D) (B : Finset (Fin (D + 1))) (e : Fin (D + 1) → A), WF B p →
    (0 : Fin (D + 1)) ∈ B → (∀ i ∉ B, e i = e 0) →
    (enum sorted p e).Pairwise (fun x y => PLt (pathAt p x.1) x.2 (pathAt p y.1) y.2) := by
  intro p
  induction p with
  | nil => intro B e _ _ _; simp [enum]
  | tok tk => intro B e _ _ _; simp [enum]
  | cat p q ihp ihq =>
    intro B e hwf h0 hpad
    simp only [enum]
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨?_, ?_, ?_⟩
    · refine (ihp B e hwf.1 h0 hpad).imp_of_mem fun hx hy h => ?_
      rw [pathAt_cat_left (enum_lt sorted p e _ _ hx), pathAt_cat_left (enum_lt sorted p e _ _ hy)]
      exact h
    · refine (ihq B e hwf.2 h0 hpad).imp_of_mem fun hx hy h => ?_
      rw [pathAt_cat_right (enum_lt sorted q e _ _ hx), pathAt_cat_right (enum_lt sorted q e _ _ hy)]
      exact h
    · intro x hx y hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      rw [pathAt_cat_left (enum_lt sorted p e _ _ hx), pathAt_cat_right (enum_lt sorted q e _ _ hy')]
      simp [PLt]
  | guard g p ih =>
    intro B e hwf h0 hpad
    simp only [enum]
    split_ifs
    · refine (ih B e hwf h0 hpad).imp_of_mem fun hx hy h => ?_
      rw [pathAt_guard (enum_lt sorted p e _ _ hx), pathAt_guard (enum_lt sorted p e _ _ hy)]
      exact h
    · simp
  | loop k p ih =>
    intro B e hwf h0 hpad
    have hk0 : k ≠ 0 := fun h => hwf.1 (h ▸ h0)
    have hpad' : ∀ a, ∀ i ∉ insert k B, Function.update e k a i = Function.update e k a 0 := by
      intro a i hi
      simp only [Finset.mem_insert, not_or] at hi
      rw [Function.update_of_ne hi.1, Function.update_of_ne (Ne.symm hk0), hpad i hi.2]
    have h0' : (0 : Fin (D + 1)) ∈ insert k B := Finset.mem_insert_of_mem h0
    have hcoord : ∀ a x, x ∈ enum sorted p (Function.update e k a) → x.2 k = a := by
      intro a x hx
      rw [coord_of_mem_enum sorted hall hwf.2 h0' (hpad' a) hx (Finset.mem_insert_self k B)]
      simp
    simp only [enum]
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · refine (ih (insert k B) _ hwf.2 h0' (hpad' a)).imp_of_mem fun hx hy h => ?_
      rw [pathAt_loop (enum_lt sorted p _ _ _ hx), pathAt_loop (enum_lt sorted p _ _ _ hy)]
      simp only [PLt]
      exact Or.inr ⟨(hcoord a _ hx).trans (hcoord a _ hy).symm, h⟩
    · refine hs.imp_of_mem fun {a₁ a₂} _ _ hlt x hx y hy => ?_
      rw [pathAt_loop (enum_lt sorted p _ _ _ hx), pathAt_loop (enum_lt sorted p _ _ _ hy)]
      simp only [PLt]
      left
      rw [hcoord a₁ x hx, hcoord a₂ y hy]
      exact hlt

theorem tokAtI_cat_left {p q : Prog L D} {t : ℕ} (ht : t < (leaves ∅ p).length) :
    tokAtI (.cat p q) t = tokAtI p t := by
  simp only [tokAtI, leaves]
  rw [List.getElem?_append_left (by simpa using ht), List.getElem?_map]
  rw [List.getElem?_eq_getElem ht]; rfl

theorem tokAtI_cat_right {p q : Prog L D} {t : ℕ} :
    tokAtI (.cat p q) (t + (leaves ∅ p).length) = tokAtI q t := by
  simp only [tokAtI, leaves]
  rw [List.getElem?_append_right (by simp), List.getElem?_map]
  simp only [List.length_map, Nat.add_sub_cancel]
  rcases (leaves ∅ q)[t]? with _ | ℓ <;> rfl

theorem tokAtI_guard {g : (L.sum Language.order).Formula (Fin (D + 1))} {p : Prog L D} {t : ℕ} :
    tokAtI (.guard g p) t = tokAtI p t := by
  simp only [tokAtI, leaves, List.getElem?_map]
  rcases (leaves ∅ p)[t]? with _ | ℓ <;> rfl

theorem tokAtI_loop {k : Fin (D + 1)} {p : Prog L D} {t : ℕ} :
    tokAtI (.loop k p) t = tokAtI p t := by
  simp only [tokAtI, leaves, List.getElem?_map]
  have := leaves_getElem?_shape p (insert k ∅) ∅ t
  rcases h : (leaves ∅ p)[t]? with _ | ℓ <;> rcases h' : (leaves (insert k ∅) p)[t]? with _ | ℓ' <;>
    rw [h, h'] at this <;> simp_all [Leaf.shape]

theorem den_eq_map : ∀ (p : Prog L D) (e : Fin (D + 1) → A),
    den sorted p e = (enum sorted p e).map fun x => tokAtI p x.1 := by
  intro p
  induction p with
  | nil => intro e; rfl
  | tok tk => intro e; simp [den, enum, tokAtI, leaves]
  | cat p q ihp ihq =>
    intro e
    simp only [den, enum, List.map_append, List.map_map, ihp, ihq]
    congr 1
    · exact List.map_congr_left fun x hx => (tokAtI_cat_left (enum_lt sorted p e _ _ hx)).symm
    · exact List.map_congr_left fun x _ => tokAtI_cat_right.symm
  | guard g p ih =>
    intro e
    simp only [den, enum]
    split_ifs
    · rw [ih]; exact List.map_congr_left fun x _ => tokAtI_guard.symm
    · rfl
  | loop k p ih =>
    intro e
    simp only [den, enum, List.flatMap_def, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp, ih]
    exact List.map_congr_left fun x _ => tokAtI_loop.symm

end Enum

end Sem

/-! ### Lists and orders -/

theorem trans_total_of_list {α : Type} {R : α → α → Prop} (l : List α) (hall : ∀ a, a ∈ l)
    (hp : l.Pairwise R) (hirr : ∀ a, ¬ R a a) (hasymm : ∀ a b, R a b → ¬ R b a) :
    (∀ a b c, R a b → R b c → R a c) ∧ (∀ a b, a = b ∨ R a b ∨ R b a) := by
  classical
  have hget : ∀ a, ∃ i, ∃ h : i < l.length, l[i] = a := fun a => List.getElem_of_mem (hall a)
  rw [List.pairwise_iff_getElem] at hp
  have key : ∀ a b (i j : ℕ) (hi : i < l.length) (hj : j < l.length), l[i] = a → l[j] = b →
      R a b → i < j := by
    intro a b i j hi hj ha hb hab
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst h; rw [← ha, ← hb] at hab; exact absurd hab (hirr _)
    · have := hp j i hj hi h; rw [ha, hb] at this; exact absurd this (hasymm _ _ hab)
  refine ⟨fun a b c hab hbc => ?_, fun a b => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hget a
    obtain ⟨j, hj, rfl⟩ := hget b
    obtain ⟨k, hk, rfl⟩ := hget c
    exact hp i k hi hk ((key _ _ i j hi hj rfl rfl hab).trans (key _ _ j k hj hk rfl rfl hbc))
  · obtain ⟨i, hi, rfl⟩ := hget a
    obtain ⟨j, hj, rfl⟩ := hget b
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl (hp i j hi hj h))
    · subst h; exact Or.inl rfl
    · exact Or.inr (Or.inr (hp j i hj hi h))

/-! ### The output of a program -/

section Output

variable [L.IsRelational] (p : Prog L D) (A : Type) [L.Structure A] [LinearOrder A]

theorem leafOf_path (t : Tag p) : (leafOf p t).path = pathAt p t := by
  have := leaves_getElem?_shape p {0} ∅ t
  rw [List.getElem?_eq_getElem t.2] at this
  simp only [pathAt]
  rcases h : (leaves ∅ p)[(t : ℕ)]? with _ | ℓ
  · rw [h] at this; simp at this
  · rw [h] at this
    simp only [Option.map_some, Option.some.injEq, Leaf.shape, Prod.mk.injEq] at this
    simpa [leafOf] using this.1

theorem leafOf_tok (t : Tag p) : (leafOf p t).tok = tokAtI p t := by
  have := leaves_getElem?_shape p {0} ∅ t
  rw [List.getElem?_eq_getElem t.2] at this
  simp only [tokAtI]
  rcases h : (leaves ∅ p)[(t : ℕ)]? with _ | ℓ
  · rw [h] at this; simp at this
  · rw [h] at this
    simp only [Option.map_some, Option.some.injEq, Leaf.shape, Prod.mk.injEq] at this
    simpa [leafOf] using this.2.1

theorem out_lt (a b : (interp p).MapRel A) :
    Spec.Lt a b ↔ PLt (pathAt p a.1.1) a.1.2 (pathAt p b.1.1) b.1.2 := by
  show ((relF p (n := 2) .lt (fun i => (![a, b] i).1.1)).Realize (M := A)
    (fun x => (![a, b] x.1).1.2 x.2)) ↔ _
  simp only [relF, realize_lexF, leafOf_path]
  rfl

theorem out_hasTok (a : (interp p).MapRel A) (tk : Spec.Tok) :
    Spec.HasTok a tk ↔ tokAtI p a.1.1 = tk := by
  show ((relF p (n := 1) (Spec.tokRel tk) (fun i => (![a] i).1.1)).Realize (M := A)
    (fun x => (![a] x.1).1.2 x.2)) ↔ _
  rw [← leafOf_tok]
  cases tk <;> simp only [Spec.tokRel, relF] <;> split_ifs with h <;> simp_all

theorem out_tokAt (a : (interp p).MapRel A) : Spec.tokAt a = tokAtI p a.1.1 := by
  unfold Spec.tokAt
  conv_rhs => rw [← Spec.chooseTok_eq (tokAtI p a.1.1)]
  congr 1
  funext t
  exact decide_eq_decide.mpr (out_hasTok p A a t)

/-- The domain formula, semantically. -/
theorem out_dom (hwf : WF {0} p) (sorted : List A) (hall : ∀ a, a ∈ sorted) (m : A)
    (hm : ∀ a, m ≤ a) (t : Tag p) (w : Fin (D + 1) → A) :
    (domF (leafOf p t)).Realize w ↔ ((t : ℕ), w) ∈ enum sorted p (fun _ => m) := by
  rw [mem_enum sorted hall p {0} _ hwf (Finset.mem_singleton_self 0) (fun _ _ => rfl)]
  have hℓ : (leaves {0} p)[(t : ℕ)]? = some (leafOf p t) := List.getElem?_eq_getElem t.2
  have h0 : (0 : Fin (D + 1)) ∉ (leafOf p t).inner := fun h =>
    inner_disjoint p {0} hwf _ (List.mem_of_getElem? hℓ) 0 h (Finset.mem_singleton_self 0)
  simp only [domF, Formula.realize_inf, realize_minF, Formula.realize_iInf, realize_conjF]
  constructor
  · rintro ⟨⟨hmin, hpad⟩, hg⟩
    have hw0 : w 0 = m := le_antisymm (hmin m) (hm _)
    refine ⟨_, hℓ, fun i hi => ?_, hg⟩
    by_cases hi0 : i = 0
    · subst hi0; exact hw0
    · have := hpad i
      split_ifs at this with hc
      · exact absurd hc (by simp [hi, hi0])
      · rw [realize_eqF] at this
        rw [this, hw0]
  · rintro ⟨ℓ, hℓ', hw, hg⟩
    rw [hℓ] at hℓ'; cases hℓ'
    have hw0 : w 0 = m := hw 0 h0
    refine ⟨⟨fun a => hw0 ▸ hm a, fun i => ?_⟩, hg⟩
    split_ifs with hi
    · exact Formula.realize_top.mpr trivial
    · rw [realize_eqF, hw i (by tauto), hw0]

/-- **The output of a program is a word, read as its denotation.** -/
theorem out_spec (hwf : WF {0} p) [Finite A] [Nonempty A] :
    ∃ (sorted : List A) (m : A), (∀ a, a ∈ sorted) ∧ Spec.IsWord ((interp p).MapRel A) ∧
      (Spec.Accepts ((interp p).MapRel A) ↔
        Problem.IsYes (Spec.parse (den sorted p (fun _ => m)))) := by
  classical
  have := Fintype.ofFinite A
  let sorted : List A := (Finset.univ : Finset A).sort (· ≤ ·)
  have hall : ∀ a, a ∈ sorted := fun a => by simp [sorted]
  have hs : sorted.Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise
  obtain ⟨m, hm⟩ : ∃ m : A, ∀ a, m ≤ a := by
    obtain ⟨m, -, hm⟩ := (Finset.univ : Finset A).exists_min_image id Finset.univ_nonempty
    exact ⟨m, fun a => hm a (Finset.mem_univ a)⟩
  refine ⟨sorted, m, hall, ?_⟩
  let e0 : Fin (D + 1) → A := fun _ => m
  have hlt : ∀ x ∈ enum sorted p e0, x.1 < (leaves {0} p).length := fun x hx => by
    rw [length_leaves p {0} ∅]; exact enum_lt sorted p e0 x.1 x.2 hx
  let f : ∀ x ∈ enum sorted p e0, (interp p).MapRel A := fun x hx =>
    ⟨(⟨x.1, hlt x hx⟩, x.2), (out_dom p A hwf sorted hall m hm _ x.2).mpr hx⟩
  let l := (enum sorted p e0).pmap f fun _ h => h
  have hl_all : ∀ a, a ∈ l := by
    intro a
    rw [List.mem_pmap]
    refine ⟨((a.1.1 : ℕ), a.1.2), (out_dom p A hwf sorted hall m hm _ _).mp a.2, ?_⟩
    rfl
  have hl_pw : l.Pairwise Spec.Lt := by
    rw [List.pairwise_pmap]
    refine (pairwise_enum sorted hall hs p {0} e0 hwf (Finset.mem_singleton_self 0)
      (fun _ _ => rfl)).imp fun h _ _ => ?_
    rw [out_lt]; exact h
  have hirr : ∀ a : (interp p).MapRel A, ¬ Spec.Lt a a := fun a h => by
    rw [out_lt] at h; exact PLt_irrefl _ _ h
  have hasymm : ∀ a b : (interp p).MapRel A, Spec.Lt a b → ¬ Spec.Lt b a := fun a b h h' => by
    rw [out_lt] at h h'; exact PLt_asymm _ _ _ _ h h'
  obtain ⟨htr, htot⟩ := trans_total_of_list l hl_all hl_pw hirr hasymm
  have hword : Spec.IsWord ((interp p).MapRel A) := by
    refine ⟨hirr, htr, htot, fun a => ⟨tokAtI p a.1.1, (out_hasTok p A a _).mpr rfl, ?_⟩⟩
    intro t' ht' h
    exact ht' ((out_hasTok p A a t').mp h).symm
  refine ⟨hword, ?_⟩
  rw [Spec.accepts_iff hirr htr l hl_all hl_pw]
  have : l.map Spec.tokAt = den sorted p e0 := by
    rw [List.map_pmap, den_eq_map]
    simp only [out_tokAt]
    show List.pmap (fun a _ => tokAtI p a.1) (enum sorted p e0) _ = _
    exact List.pmap_eq_map _
  rw [this]

end Output

end WP

end PF
