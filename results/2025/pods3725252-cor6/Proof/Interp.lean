import Spec
import Proof.Hyper
import DescriptiveComplexity.Problems.CliqueFamily.CountingAll

/-!
# The interpretation of the strings `S(H(G))` in a graph `G`

The output word lists, for each pair `(u, v)` of vertices and each kind
`k ∈ {0, 1, 2}`, one string: `(01)^m` (kind `0`), `S({none})` (kind `1`) and
`S(e(u, v))` (kind `2`), where `m = 2|A| + 1` and the hypergraph is that of
`Proof.Hyper`. An element is a tagged triple `((k, c, n), (u, v, w))`: `c = 0` is
the delimiter of the string `(u, v, k)`, `c = 1` the slot `n` of the hypergraph
vertices `(w, n / 3)` (slot `n % 3`: the optional extra `0`, then `0`, then
`1`), and `c = 2` the slot `n` of the vertex `none`. The order is
lexicographic on `((u, v, k), (c, w, n))`.
-/

namespace MCSProof

open FirstOrder Language Structure DescriptiveComplexity

/-- The source vocabulary: graphs with a linear order. -/
abbrev GLg : Language := Language.graph.sum Language.order

/-- The tags. -/
abbrev Tg : Type := Fin 3 × Fin 3 × Fin 6

/-- The adjacency symbol of the source vocabulary. -/
abbrev adjSym : GLg.Relations 2 := Sum.inl Language.adj

/-- The order symbol of the source vocabulary. -/
abbrev leSym : GLg.Relations 2 := Sum.inr leSymb

section Formulas

variable {α : Type}

/-- `a = b`. -/
noncomputable def fEq (a b : α) : GLg.Formula α := (Term.var a).equal (Term.var b)

/-- `a ≤ b` in the order of the input. -/
noncomputable def fLe (a b : α) : GLg.Formula α :=
  Relations.formula₂ leSym (Term.var a) (Term.var b)

/-- `a < b`. -/
noncomputable def fLt (a b : α) : GLg.Formula α := fLe a b ⊓ ∼(fEq a b)

/-- `a` is adjacent to `b`. -/
noncomputable def fAdj (a b : α) : GLg.Formula α :=
  Relations.formula₂ adjSym (Term.var a) (Term.var b)

/-- A truth value, as a formula. -/
noncomputable def fB (b : Prop) [Decidable b] : GLg.Formula α := if b then ⊤ else ⊥

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_fEq {a b : α} : (fEq a b).Realize v ↔ v a = v b := by
  simp [fEq]

@[simp] theorem realize_fLe {a b : α} : (fLe a b).Realize v ↔ v a ≤ v b := by
  simp [fLe, Formula.realize_rel₂]
  rfl

@[simp] theorem realize_fLt {a b : α} : (fLt a b).Realize v ↔ v a < v b := by
  simp [fLt, lt_iff_le_and_ne]

@[simp] theorem realize_fAdj {a b : α} :
    (fAdj a b).Realize v ↔ RelMap Language.adj ![v a, v b] := by
  simp [fAdj, Formula.realize_rel₂]

@[simp] theorem realize_fB {b : Prop} [Decidable b] : (fB b : GLg.Formula α).Realize v ↔ b := by
  unfold fB; split_ifs with h <;> simp [h]

end Formulas

/-- The domain formula of a tag. -/
noncomputable def domF : Tg → GLg.Formula (Fin 3)
  | (k, c, n) =>
    if c = 0 then fB (n = 0) ⊓ fEq 2 0
    else if c = 1 then
      (if n.val % 3 ≠ 0 then ⊤
       else if k = 2 then
         (if n.val / 3 = 0 then fEq 2 0 ⊔ fEq 2 1 else fEq 2 0 ⊓ (fEq 0 1 ⊔ ∼(fAdj 0 1)))
       else ⊥)
    else fB (n.val < 3) ⊓ fEq 2 0 ⊓ fB ((k = 0 ∧ n ≠ 0) ∨ (k = 1 ∧ n = 0))

/-- The order on the triples `(u, v, k)` identifying a string. -/
noncomputable def sLtF (k k' : Fin 3) : GLg.Formula (Fin 2 × Fin 3) :=
  fLt (0, 0) (1, 0) ⊔ (fEq (0, 0) (1, 0) ⊓ (fLt (0, 1) (1, 1) ⊔ (fEq (0, 1) (1, 1) ⊓ fB (k < k'))))

/-- Equality of the strings. -/
noncomputable def sEqF (k k' : Fin 3) : GLg.Formula (Fin 2 × Fin 3) :=
  fEq (0, 0) (1, 0) ⊓ fEq (0, 1) (1, 1) ⊓ fB (k = k')

/-- The order on the positions within a string. -/
noncomputable def pLeF (c c' : Fin 3) (n n' : Fin 6) : GLg.Formula (Fin 2 × Fin 3) :=
  fB (c < c') ⊔ (fB (c = c') ⊓ (fLt (0, 2) (1, 2) ⊔ (fEq (0, 2) (1, 2) ⊓ fB (n ≤ n'))))

/-- The order of the word. -/
noncomputable def leF (t t' : Tg) : GLg.Formula (Fin 2 × Fin 3) :=
  sLtF t.1 t'.1 ⊔ (sEqF t.1 t'.1 ⊓ pLeF t.2.1 t'.2.1 t.2.2 t'.2.2)

/-- The tags of the positions carrying `1`. -/
def isOneT (t : Tg) : Bool :=
  (t.2.1 = 1 && t.2.2.val % 3 == 2) || (t.2.1 = 2 && t.2.2 == 2)

/-- **The interpretation.** -/
noncomputable def mcsInterp : RelFOInterpretation GLg Spec.L Tg 3 where
  relFormula {n} R :=
    match n, R with
    | _, .le => fun t => leF (t 0) (t 1)
    | _, .delim => fun t => fB ((t 0).2.1 = 0)
    | _, .one => fun t => fB (isOneT (t 0) = true)
  domFormula := domF

section Semantics

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- Adjacency in the graph. -/
def GAdj (x y : A) : Prop := RelMap Language.adj ![x, y]

/-- The meaning of the domain formula. -/
def domP (t : Tg) (x : Fin 3 → A) : Prop :=
  if t.2.1 = 0 then t.2.2 = 0 ∧ x 2 = x 0
  else if t.2.1 = 1 then
    (t.2.2.val % 3 ≠ 0 ∨ (t.1 = 2 ∧ (if t.2.2.val / 3 = 0 then x 2 = x 0 ∨ x 2 = x 1
      else x 2 = x 0 ∧ (x 0 = x 1 ∨ ¬ GAdj (x 0) (x 1)))))
  else t.2.2.val < 3 ∧ x 2 = x 0 ∧ ((t.1 = 0 ∧ t.2.2 ≠ 0) ∨ (t.1 = 1 ∧ t.2.2 = 0))

theorem realize_domF (t : Tg) (x : Fin 3 → A) : (domF t).Realize x ↔ domP t x := by
  obtain ⟨k, c, n⟩ := t
  simp only [domF, domP]
  split_ifs <;> simp_all [GAdj, and_assoc]

/-- The key of a tagged triple: the string, then the position. -/
def key (t : Tg) (x : Fin 3 → A) : Lex (Lex (A × Lex (A × Fin 3)) × Lex (Fin 3 × Lex (A × Fin 6))) :=
  toLex (toLex (x 0, toLex (x 1, t.1)), toLex (t.2.1, toLex (x 2, t.2.2)))

theorem key_injective {t t' : Tg} {x x' : Fin 3 → A} (h : key t x = key t' x') :
    t = t' ∧ x = x' := by
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1, hk⟩, hc, h2, hn⟩ := h
  refine ⟨Prod.ext hk (Prod.ext hc hn), funext fun j => ?_⟩
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem realize_leF (t t' : Tg) (v : Fin 2 × Fin 3 → A) :
    (leF t t').Realize v ↔ key t (fun j => v (0, j)) ≤ key t' (fun j => v (1, j)) := by
  simp only [leF, sLtF, sEqF, pLeF, key, Formula.realize_sup, Formula.realize_inf,
    realize_fLt, realize_fEq, realize_fB, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex,
    Prod.mk.injEq, toLex_inj]
  constructor
  · rintro (h | ⟨⟨⟨h0, h1⟩, hk⟩, h⟩)
    · left; exact h
    · right
      refine ⟨⟨h0, h1, hk⟩, ?_⟩
      rcases h with h | ⟨hc, h⟩
      · left; exact h
      · right; exact ⟨hc, h⟩
  · rintro (h | ⟨⟨h0, h1, hk⟩, h⟩)
    · left; exact h
    · right
      refine ⟨⟨⟨h0, h1⟩, hk⟩, ?_⟩
      rcases h with h | ⟨hc, h⟩
      · left; exact h
      · right; exact ⟨hc, h⟩

/-- The interpreted word. -/
abbrev Word (A : Type) [Language.graph.Structure A] [LinearOrder A] : Type := mcsInterp.MapRel A

/-- The key of an element of the word. -/
def pkey (p : Word A) := key p.1.1 p.1.2

theorem le_iff (p q : Word A) : Spec.Le p q ↔ pkey p ≤ pkey q := by
  show (leF _ _).Realize _ ↔ _
  rw [realize_leF]
  rfl

theorem pkey_injective : Function.Injective (pkey (A := A)) := by
  intro p q h
  obtain ⟨h1, h2⟩ := key_injective h
  exact Subtype.ext (Prod.ext h1 h2)

theorem lt_iff (p q : Word A) : Spec.Lt p q ↔ pkey p < pkey q := by
  rw [Spec.Lt, le_iff, lt_iff_le_and_ne]
  exact and_congr Iff.rfl ⟨fun h e => h (pkey_injective e), fun h e => h (congrArg pkey e)⟩

theorem delim_iff (p : Word A) : Spec.Delim p ↔ p.1.1.2.1 = 0 := by
  show (fB _).Realize _ ↔ _
  rw [realize_fB]
  rfl

theorem one_iff (p : Word A) : Spec.One p ↔ isOneT p.1.1 = true := by
  show (fB _).Realize _ ↔ _
  rw [realize_fB]
  rfl

theorem word_isLinOrd : IsLinOrd (Spec.Le : Word A → Word A → Prop) := by
  refine ⟨fun a => ?_, fun a b c h1 h2 => ?_, fun a b h1 h2 => ?_, fun a b => ?_⟩
  · rw [le_iff]
  · rw [le_iff] at *; exact h1.trans h2
  · rw [le_iff] at *; exact pkey_injective (le_antisymm h1 h2)
  · rw [le_iff, le_iff]; exact le_total _ _

theorem mem_dom_dlm (u v : A) (k : Fin 3) : (domF (k, 0, 0)).Realize ![u, v, u] := by
  rw [realize_domF]; simp [domP]

/-- The delimiter of the string `(u, v, k)`. -/
def dlm (u v : A) (k : Fin 3) : Word A := ⟨((k, 0, 0), ![u, v, u]), mem_dom_dlm u v k⟩

/-- The string of an element. -/
def sid (p : Word A) : A × A × Fin 3 := (p.1.2 0, p.1.2 1, p.1.1.1)

theorem delim_dlm (u v : A) (k : Fin 3) : Spec.Delim (dlm u v k) := by
  rw [delim_iff]; rfl

theorem eq_dlm {p : Word A} (h : Spec.Delim p) : p = dlm (p.1.2 0) (p.1.2 1) p.1.1.1 := by
  rw [delim_iff] at h
  obtain ⟨⟨⟨k, c, n⟩, x⟩, hx⟩ := p
  simp only at h
  subst h
  have hx' := (realize_domF (A := A) (k, 0, n) x).mp hx
  simp only [domP, ↓reduceIte] at hx'
  obtain ⟨rfl, h2⟩ := hx'
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  fin_cases j <;> simp [dlm, h2]

theorem pkey_dlm (u v : A) (k : Fin 3) :
    pkey (dlm u v k) = toLex (toLex (u, toLex (v, k)), toLex ((0 : Fin 3), toLex (u, (0 : Fin 6)))) :=
  rfl

theorem pkey_eq (p : Word A) : pkey p = toLex (toLex (p.1.2 0, toLex (p.1.2 1, p.1.1.1)),
    toLex (p.1.1.2.1, toLex (p.1.2 2, p.1.1.2.2))) := rfl

theorem inBlock_dlm_iff (u v : A) (k : Fin 3) (p : Word A) :
    Spec.InBlock (dlm u v k) p ↔ sid p = (u, v, k) ∧ ¬ Spec.Delim p := by
  have hsid : ∀ q : Word A, sid q = (u, v, k) ↔
      (ofLex (pkey q)).1 = toLex (u, toLex (v, k)) := by
    intro q
    simp [sid, pkey_eq, Prod.ext_iff]
  constructor
  · rintro ⟨_, hlt, hbtw⟩
    have hnd : ¬ Spec.Delim p := fun hd => hbtw p hlt ((word_isLinOrd).1 p) hd
    refine ⟨?_, hnd⟩
    rw [lt_iff, pkey_dlm, pkey_eq, Prod.Lex.toLex_lt_toLex] at hlt
    rcases hlt with hlt | ⟨heq, _⟩
    · exfalso
      refine hbtw (dlm (p.1.2 0) (p.1.2 1) p.1.1.1) ?_ ?_ (delim_dlm _ _ _)
      · rw [lt_iff, pkey_dlm, pkey_dlm, Prod.Lex.toLex_lt_toLex]
        exact Or.inl hlt
      · rw [le_iff, pkey_dlm, pkey_eq, Prod.Lex.toLex_le_toLex]
        refine Or.inr ⟨rfl, ?_⟩
        rw [Prod.Lex.toLex_le_toLex]
        left
        rw [delim_iff] at hnd
        exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hnd)
    · simp only [toLex_inj, Prod.mk.injEq] at heq
      simp [sid, heq]
  · rintro ⟨hs, hnd⟩
    simp only [sid, Prod.mk.injEq] at hs
    obtain ⟨h0, h1, hk⟩ := hs
    have hc : (0 : Fin 3) < p.1.1.2.1 := by
      rw [delim_iff] at hnd
      exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hnd)
    refine ⟨delim_dlm u v k, ?_, fun q hsq hqp hq => ?_⟩
    · rw [lt_iff, pkey_dlm, pkey_eq, h0, h1, hk, Prod.Lex.toLex_lt_toLex]
      refine Or.inr ⟨rfl, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl hc
    · rw [eq_dlm hq] at hsq hqp
      rw [lt_iff, pkey_dlm, pkey_dlm, Prod.Lex.toLex_lt_toLex] at hsq
      rw [le_iff, pkey_dlm, pkey_eq, h0, h1, hk, Prod.Lex.toLex_le_toLex] at hqp
      rcases hsq with hsq | ⟨heq, hsq⟩
      · rcases hqp with hqp | ⟨heq', _⟩
        · exact lt_asymm hsq hqp
        · rw [heq'] at hsq; exact lt_irrefl _ hsq
      · rw [Prod.Lex.toLex_lt_toLex] at hsq
        simp only [toLex_inj, Prod.mk.injEq] at heq
        rcases hsq with h | ⟨_, h⟩
        · exact lt_irrefl _ h
        · rw [Prod.Lex.toLex_lt_toLex] at h
          rcases h with h | ⟨_, h⟩
          · rw [heq.1] at h; exact lt_irrefl _ h
          · exact absurd h (Fin.not_lt_zero _)

theorem word_isWF : Spec.IsWF (Word A) := by
  refine ⟨word_isLinOrd, fun x hx => ⟨dlm (x.1.2 0) (x.1.2 1) x.1.1.1, delim_dlm _ _ _, ?_⟩,
    fun x hx => ?_⟩
  · exact ((inBlock_dlm_iff _ _ _ x).mpr ⟨rfl, hx⟩).2.1.1
  · rw [delim_iff] at hx
    simp [one_iff, isOneT, hx]

end Semantics

/-! ### The strings of the word -/

section Blocks

open Classical

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] (as : List A)

/-- The candidate positions of the string `(u, v, k)`, in order. -/
def cand (u v : A) (k : Fin 3) : List (Tg × (Fin 3 → A)) :=
  as.flatMap (fun w => (List.finRange 6).map fun n => ((k, 1, n), ![u, v, w])) ++
    (List.finRange 6).map fun n => ((k, 2, n), ![u, v, u])

/-- A candidate, if it is in the domain. -/
noncomputable def toWord (y : Tg × (Fin 3 → A)) : Option (Word A) :=
  if h : (mcsInterp.domFormula y.1).Realize y.2 then some ⟨y, h⟩ else none

/-- The positions of the string `(u, v, k)`, in order. -/
noncomputable def ps (u v : A) (k : Fin 3) : List (Word A) := (cand as u v k).filterMap toWord

theorem toWord_eq_some {y : Tg × (Fin 3 → A)} {p : Word A} : toWord y = some p ↔ p.1 = y := by
  unfold toWord
  split_ifs with h
  · constructor
    · intro e
      rw [← Option.some.inj e]
    · intro e
      exact congrArg some (Subtype.ext e.symm)
  · constructor
    · intro e
      exact absurd e (by simp)
    · intro e
      have := p.2
      rw [e] at this
      exact absurd this h

theorem key_lt_same (u v : A) (k c c' : Fin 3) (n n' : Fin 6) (w w' : A) :
    key (k, c, n) ![u, v, w] < key (k, c', n') ![u, v, w'] ↔
      toLex (c, toLex (w, n)) < toLex (c', toLex (w', n')) := by
  simp [key, Prod.Lex.toLex_lt_toLex]

theorem cand_pairwise (has : as.Pairwise (· < ·)) (u v : A) (k : Fin 3) :
    (cand as u v k).Pairwise fun y y' => key y.1 y.2 < key y'.1 y'.2 := by
  have hfr := List.pairwise_lt_finRange 6
  unfold cand
  rw [List.pairwise_append, List.pairwise_flatMap]
  refine ⟨⟨fun w _ => ?_, ?_⟩, ?_, fun y hy y' hy' => ?_⟩
  · rw [List.pairwise_map]
    refine hfr.imp fun h => ?_
    rw [key_lt_same, Prod.Lex.toLex_lt_toLex]
    right; refine ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    right; exact ⟨rfl, h⟩
  · refine has.imp fun h => ?_
    intro y hy y' hy'
    simp only [List.mem_map, List.mem_finRange, true_and] at hy hy'
    obtain ⟨n, rfl⟩ := hy
    obtain ⟨n', rfl⟩ := hy'
    rw [key_lt_same, Prod.Lex.toLex_lt_toLex]
    right; refine ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    left; exact h
  · rw [List.pairwise_map]
    refine hfr.imp fun h => ?_
    rw [key_lt_same, Prod.Lex.toLex_lt_toLex]
    right; refine ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    right; exact ⟨rfl, h⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hy hy'
    obtain ⟨w, _, n, rfl⟩ := hy
    obtain ⟨n', rfl⟩ := hy'
    rw [key_lt_same, Prod.Lex.toLex_lt_toLex]
    left; show (1 : Fin 3) < 2; decide

theorem ps_pairwise (has : as.Pairwise (· < ·)) (u v : A) (k : Fin 3) :
    (ps as u v k).Pairwise Spec.Lt := by
  unfold ps
  rw [List.pairwise_filterMap]
  refine (cand_pairwise as has u v k).imp fun {y y'} h p hp p' hp' => ?_
  rw [toWord_eq_some] at hp hp'
  rw [lt_iff, pkey, pkey, hp, hp']
  exact h

theorem mem_ps (has : ∀ x, x ∈ as) (u v : A) (k : Fin 3) (p : Word A) :
    p ∈ ps as u v k ↔ sid p = (u, v, k) ∧ ¬ Spec.Delim p := by
  unfold ps
  rw [List.mem_filterMap, delim_iff]
  simp only [toWord_eq_some]
  rw [show (∃ a ∈ cand as u v k, p.1 = a) ↔ p.1 ∈ cand as u v k from
    ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun h => ⟨_, h, rfl⟩⟩]
  unfold sid
  obtain ⟨⟨⟨k', c, n⟩, x⟩, hx⟩ := p
  have hx' := (realize_domF (A := A) (k', c, n) x).mp hx
  simp only [cand, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    Prod.mk.injEq]
  constructor
  · rintro (⟨w, _, n', ⟨rfl, rfl, rfl⟩, rfl⟩ | ⟨n', ⟨rfl, rfl, rfl⟩, rfl⟩)
    · simp
    · simp
  · rintro ⟨⟨h0, h1, rfl⟩, hc⟩
    have hx0 : x = ![u, v, x 2] := funext fun j => by
      fin_cases j
      · exact h0
      · exact h1
      · rfl
    by_cases hc1 : c = 1
    · subst hc1
      exact Or.inl ⟨x 2, has _, n, ⟨rfl, rfl, rfl⟩, hx0.symm⟩
    · have hc2 : c = 2 := by omega
      subst hc2
      simp only [domP] at hx'
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hx'
      refine Or.inr ⟨n, ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [hx0, hx'.2.1, h0]

/-- The letter of a position. -/
def ltrW (p : Word A) : Bool := isOneT p.1.1

/-- The letters of a candidate in the domain. -/
noncomputable def letterF (y : Tg × (Fin 3 → A)) : Option Bool :=
  if domP y.1 y.2 then some (isOneT y.1) else none

theorem map_ps (u v : A) (k : Fin 3) :
    (ps as u v k).map ltrW = (cand as u v k).filterMap letterF := by
  unfold ps
  rw [List.map_filterMap]
  congr 1
  funext y
  unfold toWord letterF
  by_cases h : domP y.1 y.2
  · rw [dif_pos (show (mcsInterp.domFormula y.1).Realize y.2 from (realize_domF _ _).mpr h),
      if_pos h]
    rfl
  · rw [dif_neg (show ¬ (mcsInterp.domFormula y.1).Realize y.2 from
      fun h' => h ((realize_domF _ _).mp h')), if_neg h]
    rfl

/-- The first extra `0` of the vertex `w`. -/
noncomputable def e0 (k : Fin 3) (u v w : A) : Bool := decide (k = 2 ∧ (w = u ∨ w = v))

/-- The second extra `0` of the vertex `w`. -/
noncomputable def e1 (k : Fin 3) (u v w : A) : Bool :=
  decide (k = 2 ∧ (w = u ∧ (u = v ∨ ¬ GAdj u v)))

/-- The letters of the vertex `none`. -/
def zblk (k : Fin 3) : List Bool :=
  (if k = 1 then [false] else []) ++ (if k = 0 then [false, true] else [])

/-- The string `(u, v, k)`. -/
noncomputable def word (u v : A) (k : Fin 3) : List Bool :=
  as.flatMap (fun w => zo (e0 k u v w) ++ [false, true] ++ zo (e1 k u v w) ++ [false, true]) ++
    zblk k

theorem filterMap_V (u v w : A) (k : Fin 3) :
    (List.map (fun n => ((k, 1, n), ![u, v, w])) (List.finRange 6)).filterMap letterF =
      zo (e0 k u v w) ++ [false, true] ++ zo (e1 k u v w) ++ [false, true] := by
  rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] by rfl]
  simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil]
  simp [letterF, domP, isOneT, e0, e1, zo]
  split_ifs <;> rfl

theorem filterMap_Z (u v : A) (k : Fin 3) :
    (List.map (fun n => ((k, 2, n), ![u, v, u])) (List.finRange 6)).filterMap letterF =
      zblk k := by
  rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] by rfl]
  simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil]
  simp only [letterF, domP, isOneT, zblk]
  fin_cases k <;> simp

theorem map_ps_eq_word (u v : A) (k : Fin 3) : (ps as u v k).map ltrW = word as u v k := by
  rw [map_ps, cand, List.filterMap_append, List.filterMap_flatMap, filterMap_Z, word]
  congr 1
  exact List.flatMap_congr fun w _ => filterMap_V u v w k

theorem subseqOf_dlm (has : as.Pairwise (· < ·)) (hall : ∀ x, x ∈ as) (u v : A) (k : Fin 3)
    (X : List Bool) : Spec.SubseqOf X (dlm u v k) ↔ X.Sublist (word as u v k) := by
  have := Spec.subseqOf_iff (word_isLinOrd (A := A)).2.2.1 (ps_pairwise as has u v k)
    (fun p => (mem_ps as hall u v k p).trans (inBlock_dlm_iff u v k p).symm) ltrW
    (fun p => one_iff p) X
  rwa [map_ps_eq_word] at this

end Blocks

end MCSProof
