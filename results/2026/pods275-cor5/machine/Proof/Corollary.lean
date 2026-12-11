import Spec

/-!
# Corollary 5 from Theorem 3 (ε = 1)

This file formalizes the paper's proof of Corollary 5 *relative to* Theorem 3 of the paper for
`ε = 1`:

  Theorem 3 (ε = 1). The following problem is undecidable: given Boolean CQs `βs`, `βb`
  (without inequalities), does `2 · βs ≤nt∀ βb` hold, i.e. `2 · (βs ➋ D) ≤ βb ➋ D` for every
  non-trivial structure `D` (one with `♂ ≠ ♀`)?

The constants `♂` and `♀` are the constants named `0` and `1`. Theorem 3 itself is *not* proved
here: its proof in the paper (Section 10 and Appendices D–G) starts from Hilbert's tenth
problem (Fact 46 of the paper), which is not available in Mathlib nor in cslib-frontier.
See `REPORT.md`.

What is proved (`Proof.main_of_theorem3`): if the problem of Theorem 3 (ε = 1) is not
computable, then `MainStatement` holds. The reduction is the paper's:
`γs = βs ∧ αs`, `γb = βb ∧ αb` with
`αs = ♂ ≠ ♀ ∧ P(♂) ∧ P(♀) ∧ P(z) ∧ P(z')`, `αb = P(z) ∧ P(z') ∧ z ≠ z'`,
for a fresh unary relation symbol `P` and fresh variables `z`, `z'`.
-/

namespace Proof

open Problem

/-! ### Fresh names -/

/-- The name (number) of a term. -/
def tname : Term → ℕ
  | .var x => x
  | .const c => c

/-- An upper bound on the names in an atom. -/
def abound (a : Atom) : ℕ := a.rel + (a.args.map tname).sum

/-- An upper bound on the relation symbols and variables of a query. -/
def qbound (q : CQ) : ℕ :=
  (q.atoms.map abound).sum + (q.ineqs.map fun p => tname p.1 + tname p.2).sum

/-! ### The gadget queries -/

/-- `♂` -/
def mars : Term := .const 0
/-- `♀` -/
def venus : Term := .const 1

/-- The unary atom `P(t)`. -/
def pAtom (P : ℕ) (t : Term) : Atom := ⟨P, [t]⟩

/-- `αs = ♂ ≠ ♀ ∧ P(♂) ∧ P(♀) ∧ P(z) ∧ P(z')` with `P = N`, `z = N`, `z' = N + 1`. -/
def alphaS (N : ℕ) : CQ :=
  ⟨[pAtom N mars, pAtom N venus, pAtom N (.var N), pAtom N (.var (N + 1))], [(mars, venus)]⟩

/-- `αb = P(z) ∧ P(z') ∧ z ≠ z'` with `P = N`, `z = N`, `z' = N + 1`. -/
def alphaB (N : ℕ) : CQ :=
  ⟨[pAtom N (.var N), pAtom N (.var (N + 1))], [(.var N, .var (N + 1))]⟩

/-- Conjunction of two queries. -/
def conj (q₁ q₂ : CQ) : CQ := ⟨q₁.atoms ++ q₂.atoms, q₁.ineqs ++ q₂.ineqs⟩

/-- A name fresh for both queries. -/
def fresh (p : CQ × CQ) : ℕ := qbound p.1 + qbound p.2 + 1

/-- The reduction of the proof of Corollary 5. -/
def reduce (p : CQ × CQ) : Instance :=
  ⟨conj p.1 (alphaS (fresh p)), conj p.2 (alphaB (fresh p))⟩

/-! ### The problem of Theorem 3 for ε = 1 -/

/-- Non-trivial structures: `♂ ≠ ♀`. -/
def NonTrivial (D : Struct) : Prop := D.const 0 ≠ D.const 1

/-- Yes-instances of the problem of Theorem 3 for `ε = 1`: two Boolean CQs without
inequalities, over a common schema, with `2 · βs ≤nt∀ βb`. -/
def Thm3Yes (p : CQ × CQ) : Prop :=
  p.1.ineqs = [] ∧ p.2.ineqs = [] ∧ (Instance.mk p.1 p.2).WellFormed ∧
  ∀ D : Struct, NonTrivial D → 2 * p.1.count D ≤ p.2.count D

/-- Theorem 3 of the paper, for `ε = 1` (not proved here). -/
def Theorem3Eps1 : Prop := ¬ ComputablePred Thm3Yes

/-! ### Variables -/

theorem mem_term_vars (t : Term) (x : ℕ) : x ∈ t.vars ↔ t = .var x := by
  cases t <;> simp [Term.vars, eq_comm]

theorem mem_args_foldr (l : List Term) (s : Finset ℕ) (x : ℕ) :
    x ∈ l.foldr (fun t s' => t.vars ∪ s') s ↔ Term.var x ∈ l ∨ x ∈ s := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldr_cons, Finset.mem_union, mem_term_vars, ih, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

theorem mem_atoms_foldr (l : List Atom) (x : ℕ) :
    x ∈ l.foldr (fun a s => a.args.foldr (fun t s' => t.vars ∪ s') s) ∅ ↔
      ∃ a ∈ l, Term.var x ∈ a.args := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, mem_args_foldr, ih]
    simp

theorem mem_ineqs_foldr (l : List (Term × Term)) (x : ℕ) :
    x ∈ l.foldr (fun p s => p.1.vars ∪ p.2.vars ∪ s) ∅ ↔
      ∃ p ∈ l, p.1 = .var x ∨ p.2 = .var x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, Finset.mem_union, mem_term_vars, ih, or_assoc]
    simp [or_assoc]

theorem mem_vars (q : CQ) (x : ℕ) : x ∈ q.vars ↔
    (∃ a ∈ q.atoms, Term.var x ∈ a.args) ∨ (∃ p ∈ q.ineqs, p.1 = .var x ∨ p.2 = .var x) := by
  unfold CQ.vars
  rw [Finset.mem_union, mem_atoms_foldr, mem_ineqs_foldr]

theorem vars_conj (q₁ q₂ : CQ) : (conj q₁ q₂).vars = q₁.vars ∪ q₂.vars := by
  ext x
  simp only [Finset.mem_union, mem_vars, conj, List.mem_append]
  constructor
  · rintro (⟨a, ha | ha, h⟩ | ⟨p, hp | hp, h⟩)
    · exact Or.inl (Or.inl ⟨a, ha, h⟩)
    · exact Or.inr (Or.inl ⟨a, ha, h⟩)
    · exact Or.inl (Or.inr ⟨p, hp, h⟩)
    · exact Or.inr (Or.inr ⟨p, hp, h⟩)
  · rintro ((⟨a, ha, h⟩ | ⟨p, hp, h⟩) | (⟨a, ha, h⟩ | ⟨p, hp, h⟩))
    · exact Or.inl ⟨a, Or.inl ha, h⟩
    · exact Or.inr ⟨p, Or.inl hp, h⟩
    · exact Or.inl ⟨a, Or.inr ha, h⟩
    · exact Or.inr ⟨p, Or.inr hp, h⟩

theorem vars_alphaS (N : ℕ) : (alphaS N).vars = {N, N + 1} := by
  ext x
  simp only [mem_vars, alphaS, pAtom, mars, venus, List.mem_cons,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨p, hp, h⟩)
    · rcases ha with rfl | rfl | rfl | rfl | ha
      all_goals simp_all [eq_comm]
    · simp_all
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩

theorem vars_alphaB (N : ℕ) : (alphaB N).vars = {N, N + 1} := by
  ext x
  simp only [mem_vars, alphaB, pAtom, List.mem_cons,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨p, hp, h⟩)
    · rcases ha with rfl | rfl | ha
      all_goals simp_all [eq_comm]
    · rcases hp with rfl | hp
      · simp_all [eq_comm]
      · simp_all
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, Or.inl rfl, by simp⟩
    · exact Or.inl ⟨_, Or.inr (Or.inl rfl), by simp⟩

/-! ### Satisfaction -/

theorem extend_of_mem {q : CQ} {D : Struct} {h : q.vars → D.dom} {x : ℕ} (hx : x ∈ q.vars) :
    extend q D h x = h ⟨x, hx⟩ := dite_eq_left hx

theorem sat_congr (q : CQ) (D : Struct) {g g' : ℕ → ℕ} (h : ∀ x ∈ q.vars, g x = g' x) :
    q.Sat D g ↔ q.Sat D g' := by
  have ht : ∀ t : Term, (∀ x, t = .var x → x ∈ q.vars) → t.eval D g = t.eval D g' := by
    intro t ht
    cases t with
    | var x => exact h x (ht x rfl)
    | const c => rfl
  have hatom : ∀ a ∈ q.atoms, a.args.map (Term.eval D g) = a.args.map (Term.eval D g') := by
    intro a ha
    apply List.map_congr_left
    intro t htm
    apply ht
    rintro x rfl
    exact (mem_vars q x).2 (Or.inl ⟨a, ha, htm⟩)
  have hineq : ∀ p ∈ q.ineqs, p.1.eval D g = p.1.eval D g' ∧ p.2.eval D g = p.2.eval D g' := by
    intro p hp
    refine ⟨ht _ ?_, ht _ ?_⟩
    · intro x hx; exact (mem_vars q x).2 (Or.inr ⟨p, hp, Or.inl hx⟩)
    · intro x hx; exact (mem_vars q x).2 (Or.inr ⟨p, hp, Or.inr hx⟩)
  unfold CQ.Sat
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha => hatom a ha ▸ h1 a ha, fun p hp => ?_⟩
    rw [← (hineq p hp).1, ← (hineq p hp).2]; exact h2 p hp
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha => (hatom a ha).symm ▸ h1 a ha, fun p hp => ?_⟩
    rw [(hineq p hp).1, (hineq p hp).2]; exact h2 p hp

theorem sat_conj (q₁ q₂ : CQ) (D : Struct) (g : ℕ → ℕ) :
    (conj q₁ q₂).Sat D g ↔ q₁.Sat D g ∧ q₂.Sat D g := by
  simp only [CQ.Sat, conj, List.mem_append, or_imp, forall_and]
  tauto

/-! ### Observation 6: counts multiply over variable-disjoint conjunctions -/

theorem count_conj (q₁ q₂ : CQ) (D : Struct) (hd : Disjoint q₁.vars q₂.vars) :
    (conj q₁ q₂).count D = q₁.count D * q₂.count D := by
  unfold CQ.count
  rw [← Nat.card_prod]
  have hV := vars_conj q₁ q₂
  have m1 : ∀ x ∈ q₁.vars, x ∈ (conj q₁ q₂).vars := fun x hx => by
    rw [hV]; exact Finset.mem_union_left _ hx
  have m2 : ∀ x ∈ q₂.vars, x ∈ (conj q₁ q₂).vars := fun x hx => by
    rw [hV]; exact Finset.mem_union_right _ hx
  have m3 : ∀ x ∈ (conj q₁ q₂).vars, x ∉ q₁.vars → x ∈ q₂.vars := fun x hx h1 => by
    rw [hV, Finset.mem_union] at hx; exact hx.resolve_left h1
  apply Nat.card_congr
  exact
  { toFun := fun h =>
      (⟨fun x => h.1 ⟨x.1, m1 _ x.2⟩, by
        have := ((sat_conj q₁ q₂ D _).1 h.2).1
        refine (sat_congr q₁ D ?_).1 this
        intro x hx
        rw [extend_of_mem hx, extend_of_mem (m1 x hx)]⟩,
       ⟨fun x => h.1 ⟨x.1, m2 _ x.2⟩, by
        have := ((sat_conj q₁ q₂ D _).1 h.2).2
        refine (sat_congr q₂ D ?_).1 this
        intro x hx
        rw [extend_of_mem hx, extend_of_mem (m2 x hx)]⟩)
    invFun := fun h =>
      ⟨fun x => if hx : x.1 ∈ q₁.vars then h.1.1 ⟨x.1, hx⟩ else h.2.1 ⟨x.1, m3 _ x.2 hx⟩, by
        rw [sat_conj]
        constructor
        · refine (sat_congr q₁ D ?_).1 h.1.2
          intro x hx
          rw [extend_of_mem hx, extend_of_mem (m1 x hx)]
          simp [hx]
        · refine (sat_congr q₂ D ?_).1 h.2.2
          intro x hx
          have hx1 : x ∉ q₁.vars := fun h1 => Finset.disjoint_left.1 hd h1 hx
          rw [extend_of_mem hx, extend_of_mem (m2 x hx)]
          simp [hx1]⟩
    left_inv := by
      rintro ⟨h, hs⟩
      apply Subtype.ext
      funext x
      by_cases hx : x.1 ∈ q₁.vars <;> simp [hx]
    right_inv := by
      rintro ⟨⟨h1, s1⟩, ⟨h2, s2⟩⟩
      ext x
      · simp [x.2]
      · have hx1 : x.1 ∉ q₁.vars := fun h => Finset.disjoint_left.1 hd h x.2
        simp [hx1] }

/-! ### Counting queries with two variables -/

theorem count_two (q : CQ) (D : Struct) (N : ℕ) (hv : q.vars = {N, N + 1})
    (R : ℕ → ℕ → Prop) [DecidableRel R] (hR : ∀ g, q.Sat D g ↔ R (g N) (g (N + 1))) :
    q.count D = ((D.dom ×ˢ D.dom).filter (fun p => R p.1 p.2)).card := by
  have hN : N ∈ q.vars := by rw [hv]; simp
  have hN1 : N + 1 ∈ q.vars := by rw [hv]; simp
  unfold CQ.count
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact
  { toFun := fun h => ⟨((h.1 ⟨N, hN⟩ : ℕ), (h.1 ⟨N + 1, hN1⟩ : ℕ)), by
      have := (hR _).1 h.2
      rw [extend_of_mem hN, extend_of_mem hN1] at this
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(h.1 _).2, (h.1 _).2⟩, this⟩⟩
    invFun := fun p => ⟨fun x => if x.1 = N then ⟨p.1.1, (Finset.mem_product.1
        (Finset.mem_filter.1 p.2).1).1⟩ else ⟨p.1.2, (Finset.mem_product.1
        (Finset.mem_filter.1 p.2).1).2⟩, by
      rw [hR, extend_of_mem hN, extend_of_mem hN1]
      simpa using (Finset.mem_filter.1 p.2).2⟩
    left_inv := by
      rintro ⟨h, hs⟩
      apply Subtype.ext
      funext ⟨x, hx⟩
      have hx' := hx
      rw [hv] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · simp
      · simp
    right_inv := by
      rintro ⟨⟨a, b⟩, hp⟩
      simp }

/-- The elements of `D` satisfying `P = N`. -/
def pSet (D : Struct) (N : ℕ) : Finset ℕ := D.dom.filter (fun e => (N, [e]) ∈ D.facts)

theorem count_alphaB (D : Struct) (N : ℕ) :
    (alphaB N).count D = (pSet D N).card * (pSet D N).card - (pSet D N).card := by
  rw [count_two (alphaB N) D N (vars_alphaB N)
    (fun a b => (N, [a]) ∈ D.facts ∧ (N, [b]) ∈ D.facts ∧ a ≠ b)]
  · rw [← Finset.offDiag_card]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, pSet]
    tauto
  · intro g
    simp [CQ.Sat, alphaB, pAtom, Term.eval, and_assoc]

theorem count_alphaS (D : Struct) (N : ℕ) :
    (alphaS N).count D =
      if D.const 0 ≠ D.const 1 ∧ (N, [D.const 0]) ∈ D.facts ∧ (N, [D.const 1]) ∈ D.facts
      then (pSet D N).card * (pSet D N).card else 0 := by
  rw [count_two (alphaS N) D N (vars_alphaS N)
    (fun a b => (D.const 0 ≠ D.const 1 ∧ (N, [D.const 0]) ∈ D.facts ∧
      (N, [D.const 1]) ∈ D.facts) ∧ (N, [a]) ∈ D.facts ∧ (N, [b]) ∈ D.facts)]
  · split_ifs with hC
    · rw [← Finset.card_product]
      congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, pSet]
      tauto
    · rw [Finset.card_eq_zero]
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      tauto
  · intro g
    simp only [CQ.Sat, alphaS, pAtom, mars, venus, Term.eval, List.mem_cons,
      forall_eq_or_imp, List.map_cons, List.map_nil, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    tauto

/-! ### Freshness -/

theorem le_qbound_of_atom {q : CQ} {a : Atom} (ha : a ∈ q.atoms) : abound a ≤ qbound q :=
  (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans (Nat.le_add_right _ _)

theorem rel_le_qbound {q : CQ} {a : Atom} (ha : a ∈ q.atoms) : a.rel ≤ qbound q :=
  (Nat.le_add_right _ _).trans (le_qbound_of_atom ha)

theorem var_le_qbound {q : CQ} {x : ℕ} (hx : x ∈ q.vars) : x ≤ qbound q := by
  rcases (mem_vars q x).1 hx with ⟨a, ha, h⟩ | ⟨p, hp, h⟩
  · have h1 : tname (.var x) ≤ (a.args.map tname).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem h)
    have h2 := le_qbound_of_atom ha
    unfold abound at h2
    simp only [tname] at h1
    omega
  · have h1 : tname p.1 + tname p.2 ≤ (q.ineqs.map fun p => tname p.1 + tname p.2).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : Term × Term => tname p.1 + tname p.2)
        hp)
    have h2 : (q.ineqs.map fun p => tname p.1 + tname p.2).sum ≤ qbound q :=
      Nat.le_add_left _ _
    rcases h with h | h
    · have : tname p.1 = x := by rw [h]; rfl
      omega
    · have : tname p.2 = x := by rw [h]; rfl
      omega

theorem disjoint_alpha {q : CQ} {N : ℕ} (hN : qbound q < N) :
    Disjoint q.vars {N, N + 1} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have := var_le_qbound hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  omega

/-! ### Structures with modified facts -/

/-- `D` with its facts replaced by `F`. -/
def withFacts (D : Struct) (F : Finset (ℕ × List ℕ)) (hF : ∀ f ∈ F, ∀ e ∈ f.2, e ∈ D.dom) :
    Struct :=
  { D with facts := F, facts_dom := hF }

theorem count_withFacts (q : CQ) (D : Struct) (F : Finset (ℕ × List ℕ))
    (hF : ∀ f ∈ F, ∀ e ∈ f.2, e ∈ D.dom)
    (h : ∀ a ∈ q.atoms, ∀ l, (a.rel, l) ∈ F ↔ (a.rel, l) ∈ D.facts) :
    q.count (withFacts D F hF) = q.count D := by
  unfold CQ.count
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun g => ?_)
  unfold CQ.Sat
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => (h a ha _).1 (h1 a ha), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => (h a ha _).2 (h1 a ha), h2⟩

/-! ### The key equivalence -/

theorem bagContained_reduce_iff (p : CQ × CQ) :
    BagContained (reduce p).small (reduce p).big ↔
      ∀ D : Struct, NonTrivial D → 2 * p.1.count D ≤ p.2.count D := by
  set N := fresh p with hNdef
  have hs : qbound p.1 < N := by simp only [hNdef, fresh]; omega
  have hb : qbound p.2 < N := by simp only [hNdef, fresh]; omega
  have cs : ∀ D, (reduce p).small.count D = p.1.count D * (alphaS N).count D := fun D =>
    count_conj _ _ D (by rw [vars_alphaS]; exact disjoint_alpha hs)
  have cb : ∀ D, (reduce p).big.count D = p.2.count D * (alphaB N).count D := fun D =>
    count_conj _ _ D (by rw [vars_alphaB]; exact disjoint_alpha hb)
  constructor
  · intro hc D hD
    -- the structure `D'`: `D` where the only `P`-facts are `P(♂)` and `P(♀)`
    let F : Finset (ℕ × List ℕ) :=
      D.facts.filter (fun f => f.1 ≠ N) ∪ {(N, [D.const 0]), (N, [D.const 1])}
    have hF : ∀ f ∈ F, ∀ e ∈ f.2, e ∈ D.dom := by
      intro f hf e he
      simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hf
      rcases hf with ⟨hf, -⟩ | rfl | rfl
      · exact D.facts_dom f hf e he
      · simp only [List.mem_singleton] at he; rw [he]; exact D.const_dom 0
      · simp only [List.mem_singleton] at he; rw [he]; exact D.const_dom 1
    let D' := withFacts D F hF
    have hrel : ∀ q : CQ, qbound q < N →
        ∀ a ∈ q.atoms, ∀ l, (a.rel, l) ∈ F ↔ (a.rel, l) ∈ D.facts := by
      intro q hq a ha l
      have : a.rel ≠ N := by have := rel_le_qbound ha; omega
      simp [F, this]
    have e1 : p.1.count D' = p.1.count D := count_withFacts _ _ _ _ (hrel _ hs)
    have e2 : p.2.count D' = p.2.count D := count_withFacts _ _ _ _ (hrel _ hb)
    have hP : pSet D' N = {D.const 0, D.const 1} := by
      ext e
      simp only [pSet, D', withFacts, F, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, List.cons.injEq, and_true, true_and]
      constructor
      · rintro ⟨-, (⟨-, h⟩ | h | h)⟩
        · exact absurd rfl h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨D.const_dom 0, Or.inr (Or.inl rfl)⟩
        · exact ⟨D.const_dom 1, Or.inr (Or.inr rfl)⟩
    have hcard : (pSet D' N).card = 2 := by rw [hP]; exact Finset.card_pair hD
    have a1 : (alphaS N).count D' = 4 := by
      rw [count_alphaS, hcard, ite_eq_left]
      refine ⟨hD, ?_, ?_⟩ <;> simp [D', withFacts, F]
    have a2 : (alphaB N).count D' = 2 := by
      rw [count_alphaB, hcard]
    have := hc D'
    rw [cs, cb, e1, e2, a1, a2] at this
    omega
  · intro h D
    rw [cs, cb, count_alphaS, count_alphaB]
    split_ifs with hC
    · obtain ⟨h01, h0, h1⟩ := hC
      set n := (pSet D N).card
      have hn : 2 ≤ n := by
        have : ({D.const 0, D.const 1} : Finset ℕ) ⊆ pSet D N := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.2 ⟨D.const_dom 0, h0⟩
          · exact Finset.mem_filter.2 ⟨D.const_dom 1, h1⟩
        have := Finset.card_le_card this
        rwa [Finset.card_pair h01] at this
      have h2 := h D h01
      obtain ⟨m, hm⟩ : ∃ m, n * n = m + n := ⟨n * n - n, by
        have : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
        omega⟩
      have hmn : n ≤ m := by nlinarith
      rw [hm, Nat.add_sub_cancel]
      calc p.1.count D * (m + n) ≤ p.1.count D * (2 * m) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * p.1.count D) * m := by ring
        _ ≤ p.2.count D * m := Nat.mul_le_mul_right _ h2
    · simp

/-! ### Input restrictions -/

theorem atoms_alphaS_rel {N : ℕ} {a : Atom} (ha : a ∈ (alphaS N).atoms) :
    a.rel = N ∧ a.args.length = 1 := by
  simp only [alphaS, pAtom, List.mem_cons, List.not_mem_nil] at ha
  rcases ha with rfl | rfl | rfl | rfl | h <;> simp_all

theorem atoms_alphaB_rel {N : ℕ} {a : Atom} (ha : a ∈ (alphaB N).atoms) :
    a.rel = N ∧ a.args.length = 1 := by
  simp only [alphaB, pAtom, List.mem_cons, List.not_mem_nil] at ha
  rcases ha with rfl | rfl | h <;> simp_all

theorem wellFormed_reduce_iff (p : CQ × CQ) :
    (reduce p).WellFormed ↔ (Instance.mk p.1 p.2).WellFormed := by
  set N := fresh p with hNdef
  have hs : qbound p.1 < N := by simp only [hNdef, fresh]; omega
  have hb : qbound p.2 < N := by simp only [hNdef, fresh]; omega
  have hsub : ∀ a ∈ (Instance.mk p.1 p.2).atoms, a ∈ (reduce p).atoms := by
    intro a ha
    simp only [Instance.atoms, reduce, conj, List.mem_append] at ha ⊢
    tauto
  have hlt : ∀ a ∈ (Instance.mk p.1 p.2).atoms, a.rel < N := by
    intro a ha
    simp only [Instance.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · have := rel_le_qbound ha; omega
    · have := rel_le_qbound ha; omega
  have hcase : ∀ a ∈ (reduce p).atoms,
      a ∈ (Instance.mk p.1 p.2).atoms ∨ (a.rel = N ∧ a.args.length = 1) := by
    intro a ha
    simp only [Instance.atoms, reduce, conj, List.mem_append] at ha ⊢
    rcases ha with (ha | ha) | (ha | ha)
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (atoms_alphaS_rel ha)
    · exact Or.inl (Or.inr ha)
    · exact Or.inr (atoms_alphaB_rel ha)
  constructor
  · intro hw a ha b hb' hab
    exact hw a (hsub a ha) b (hsub b hb') hab
  · intro hw a ha b hb' hab
    rcases hcase a ha with ha' | ha' <;> rcases hcase b hb' with hb'' | hb''
    · exact hw a ha' b hb'' hab
    · have := hlt a ha'; omega
    · have := hlt b hb''; omega
    · rw [ha'.2, hb''.2]

theorem isYes_reduce_iff (p : CQ × CQ) : IsYes (reduce p) ↔ Thm3Yes p := by
  unfold IsYes Thm3Yes
  rw [wellFormed_reduce_iff, bagContained_reduce_iff]
  have e1 : (reduce p).small.ineqs.length ≤ 1 ↔ p.1.ineqs = [] := by
    simp [reduce, conj, alphaS]
  have e2 : (reduce p).big.ineqs.length ≤ 1 ↔ p.2.ineqs = [] := by
    simp [reduce, conj, alphaB]
  rw [e1, e2]

/-! ### Computability of the reduction -/

attribute [local instance] Spec.primcodable

theorem primrec_tname : Primrec tname :=
  (Primrec.sumCasesOn (Primrec.of_equiv (e := Spec.termEquiv)) (Primrec.snd.to₂)
    (Primrec.snd.to₂)).of_eq (fun t => by cases t <;> rfl)

theorem primrec_abound : Primrec abound :=
  Primrec.nat_add.comp Spec.primrec_atom_rel
    (Primrec.list_sum (Primrec.list_map Spec.primrec_atom_args (primrec_tname.comp Primrec.snd).to₂))

theorem primrec_qbound : Primrec qbound :=
  Primrec.nat_add.comp
    (Primrec.list_sum (Primrec.list_map Spec.primrec_cq_atoms (primrec_abound.comp Primrec.snd).to₂))
    (Primrec.list_sum (Primrec.list_map Spec.primrec_cq_ineqs
      (Primrec.nat_add.comp (primrec_tname.comp (Primrec.fst.comp Primrec.snd))
        (primrec_tname.comp (Primrec.snd.comp Primrec.snd))).to₂))

theorem primrec_fresh : Primrec fresh :=
  Primrec.succ.comp (Primrec.nat_add.comp (primrec_qbound.comp Primrec.fst)
    (primrec_qbound.comp Primrec.snd))

theorem primrec_pAtom : Primrec₂ pAtom :=
  Spec.primrec₂_atom_mk.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const []))

theorem primrec_conj : Primrec₂ conj :=
  Spec.primrec₂_cq_mk.comp
    (Primrec.list_append.comp (Spec.primrec_cq_atoms.comp Primrec.fst)
      (Spec.primrec_cq_atoms.comp Primrec.snd))
    (Primrec.list_append.comp (Spec.primrec_cq_ineqs.comp Primrec.fst)
      (Spec.primrec_cq_ineqs.comp Primrec.snd))

theorem primrec_alphaS : Primrec alphaS := by
  have hv : Primrec fun N : ℕ => Term.var N := Spec.primrec_var
  have hv1 : Primrec fun N : ℕ => Term.var (N + 1) := Spec.primrec_var.comp Primrec.succ
  have hl : Primrec fun N : ℕ =>
      [pAtom N mars, pAtom N venus, pAtom N (.var N), pAtom N (.var (N + 1))] :=
    Primrec.list_cons.comp (primrec_pAtom.comp Primrec.id (Primrec.const _))
      (Primrec.list_cons.comp (primrec_pAtom.comp Primrec.id (Primrec.const _))
        (Primrec.list_cons.comp (primrec_pAtom.comp Primrec.id hv)
          (Primrec.list_cons.comp (primrec_pAtom.comp Primrec.id hv1) (Primrec.const []))))
  exact Spec.primrec₂_cq_mk.comp hl (Primrec.const _)

theorem primrec_alphaB : Primrec alphaB := by
  have hv : Primrec fun N : ℕ => Term.var N := Spec.primrec_var
  have hv1 : Primrec fun N : ℕ => Term.var (N + 1) := Spec.primrec_var.comp Primrec.succ
  have hl : Primrec fun N : ℕ => [pAtom N (.var N), pAtom N (.var (N + 1))] :=
    Primrec.list_cons.comp (primrec_pAtom.comp Primrec.id hv)
      (Primrec.list_cons.comp (primrec_pAtom.comp Primrec.id hv1) (Primrec.const []))
  have hi : Primrec fun N : ℕ => [((Term.var N), (Term.var (N + 1)))] :=
    Primrec.list_cons.comp (Primrec.pair hv hv1) (Primrec.const [])
  exact Spec.primrec₂_cq_mk.comp hl hi

theorem primrec_reduce : Primrec reduce :=
  Spec.primrec₂_instance_mk.comp
    (primrec_conj.comp Primrec.fst (primrec_alphaS.comp primrec_fresh))
    (primrec_conj.comp Primrec.snd (primrec_alphaB.comp primrec_fresh))

/-! ### Conclusion -/

/-- **Corollary 5 from Theorem 3 (ε = 1)**, following the paper's proof. -/
theorem main_of_theorem3 (h3 : Theorem3Eps1) : MainStatement := by
  intro hc
  apply h3
  have hred : ManyOneReducible Thm3Yes IsYes :=
    ⟨reduce, primrec_reduce.to_comp, fun p => (isYes_reduce_iff p).symm⟩
  exact ComputablePred.computable_of_manyOneReducible hred hc

end Proof
