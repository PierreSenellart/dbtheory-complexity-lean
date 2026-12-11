import Proof.Trans

/-!
# Constant tables, well-typedness, and the semantic equivalence

The holes of the template are filled by constant tables: the hole of an atom `R` of
arity `k` becomes the union, over all `dim`-tuples `ā` of the instance, of the one-row
query `{(v, κ(a₀), …, κ(a_{k-1}))}`, where `v` is `yes` when `R(a₀, …, a_{k-1})` holds and
`no` otherwise. The main result of this file is `MAProof.sem`: the filled template has a
database making it true exactly when the kernel has a model with invented values.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MAProof

open FirstOrder Language Structure Problem DescriptiveComplexity

/-! ### The constant tables -/

/-- One row, as a product of constant singletons. -/
def itemQ : List ℕ → RAExpr
  | [] => .const 0
  | [c] => .const c
  | c :: d :: cs => .prod (.const c) (itemQ (d :: cs))

/-- A union chain; the last query is united with itself. -/
def chainQ : List RAExpr → RAExpr
  | [] => .const 0
  | [q] => .union q q
  | q :: r :: qs => .union q (chainQ (r :: qs))

section Tables

variable (D : Database)

theorem mem_itemQ : ∀ (vs : List ℕ), vs ≠ [] → ∀ s, s ∈ RAExpr.eval D (itemQ vs) ↔ s = vs
  | [], h, _ => absurd rfl h
  | [c], _, s => by simp [itemQ, mem_eval_const]
  | c :: d :: cs, _, s => by
    simp only [itemQ, mem_eval_prod, mem_eval_const, mem_itemQ (d :: cs) (by simp)]
    constructor
    · rintro ⟨a, b, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, _, rfl, rfl, rfl⟩

theorem mem_chainQ : ∀ (qs : List RAExpr), qs ≠ [] → ∀ s,
    s ∈ RAExpr.eval D (chainQ qs) ↔ ∃ q ∈ qs, s ∈ RAExpr.eval D q
  | [], h, _ => absurd rfl h
  | [q], _, s => by simp [chainQ, mem_eval_union]
  | q :: r :: qs, _, s => by
    simp only [chainQ, mem_eval_union, mem_chainQ (r :: qs) (by simp), List.mem_cons]
    constructor
    · rintro (h | ⟨q', hq', h⟩)
      · exact ⟨q, Or.inl rfl, h⟩
      · exact ⟨q', Or.inr hq', h⟩
    · rintro ⟨q', hq' | hq', h⟩
      · subst hq'; exact Or.inl h
      · exact Or.inr ⟨q', hq', h⟩

variable (S : Schema)

theorem wt_itemQ : ∀ (vs : List ℕ), vs ≠ [] →
    RAExpr.WellTyped S (itemQ vs) ∧ RAExpr.arity S (itemQ vs) = vs.length
  | [], h => absurd rfl h
  | [c], _ => by simp [itemQ, RAExpr.WellTyped, RAExpr.arity]
  | c :: d :: cs, _ => by
    have ih := wt_itemQ (d :: cs) (by simp)
    simp only [itemQ, RAExpr.WellTyped, RAExpr.arity, ih.1, ih.2, true_and, and_true,
      List.length_cons]
    omega

theorem wt_chainQ (m : ℕ) : ∀ (qs : List RAExpr), qs ≠ [] →
    (∀ q ∈ qs, RAExpr.WellTyped S q ∧ RAExpr.arity S q = m) →
    RAExpr.WellTyped S (chainQ qs) ∧ RAExpr.arity S (chainQ qs) = m
  | [], h, _ => absurd rfl h
  | [q], _, h => by
    have := h q (by simp)
    simp [chainQ, RAExpr.WellTyped, RAExpr.arity, this.1, this.2]
  | q :: r :: qs, _, h => by
    have hq := h q (by simp)
    have ih := wt_chainQ m (r :: qs) (by simp) (fun q' hq' => h q' (by simp [hq']))
    simp only [chainQ, RAExpr.WellTyped, RAExpr.arity, hq.1, hq.2, ih.1, ih.2, true_and]

end Tables

variable {L : FirstOrder.Language.{0, 0}}

section Holes

variable {A : Type} [L.Structure A] {dim : ℕ}

/-- The condition of a hole on a tuple: the atom holds of its first `k` entries. -/
def psi : HD L → (Fin dim → A) → Prop
  | ⟨k, Sum.inl R⟩, a => ∃ hk : k ≤ dim, RelMap R (fun j => a (Fin.castLE hk j))
  | ⟨_, Sum.inr _⟩, _ => True

open Classical in
/-- The row of a hole for a tuple. -/
noncomputable def vals (yes no : ℕ) (κ : A → ℕ) (h : HD L) (a : Fin dim → A) : List ℕ :=
  (if psi h a then yes else no) :: ((List.ofFn a).take h.1).map κ

/-- The table filling a hole. -/
noncomputable def hqT (yes no : ℕ) (κ : A → ℕ) (l : List (Fin dim → A)) (h : HD L) : RAExpr :=
  chainQ (l.map fun a => itemQ (vals yes no κ h a))

theorem mem_hqT (yes no : ℕ) (κ : A → ℕ) (l : List (Fin dim → A)) (hl : l ≠ []) (h : HD L)
    (D : Database) (s : List ℕ) :
    s ∈ RAExpr.eval D (hqT yes no κ l h) ↔ ∃ a ∈ l, s = vals yes no κ h a := by
  rw [hqT, mem_chainQ D _ (by simpa using hl)]
  simp only [List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun a => and_congr Iff.rfl ?_
  exact mem_itemQ D _ (by simp [vals]) s

theorem take_ofFn {k : ℕ} (a : Fin dim → A) (hk : k ≤ dim) :
    (List.ofFn a).take k = List.ofFn (fun j : Fin k => a (Fin.castLE hk j)) := by
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  simp

theorem length_vals (yes no : ℕ) (κ : A → ℕ) {k : ℕ} (r) (hk : k ≤ dim) (a : Fin dim → A) :
    (vals yes no κ (⟨k, r⟩ : HD L) a).length = k + 1 := by
  simp [vals]; omega

end Holes

/-! ### Well-typedness of the translation -/

section WellTyped

variable (B : SOBlock) (enc : B.ι → ℕ) (yes : ℕ) (hq : HD L → RAExpr) (S : Schema) (dim : ℕ)

theorem arity_selEqs (l : List (ℕ × ℕ)) (t : Tm (HD L)) :
    RAExpr.arity S ((Tm.selEqs l t).toRA yes hq) = RAExpr.arity S (t.toRA yes hq) := by
  induction l with
  | nil => rfl
  | cons p l ih => exact ih

theorem wt_selEqs (l : List (ℕ × ℕ)) (t : Tm (HD L)) :
    RAExpr.WellTyped S ((Tm.selEqs l t).toRA yes hq) ↔
      RAExpr.WellTyped S (t.toRA yes hq) ∧
        ∀ p ∈ l, p.1 < RAExpr.arity S (t.toRA yes hq) ∧ p.2 < RAExpr.arity S (t.toRA yes hq) := by
  induction l with
  | nil => simp [Tm.selEqs]
  | cons p l ih =>
    have e1 : Tm.selEqs (p :: l) t = Tm.selEq p.1 p.2 (Tm.selEqs l t) := rfl
    rw [e1]
    simp only [Tm.toRA, RAExpr.WellTyped, ih, arity_selEqs, List.mem_cons, forall_eq_or_imp]
    tauto

theorem getElem_zero_S (h0 : 0 < S.length ∧ S.getD 0 0 = 1) : S[0]'h0.1 = 1 := by
  have := h0.2
  rw [List.getD_eq_getElem _ _ h0.1] at this
  exact this

theorem wt_un (h0 : 0 < S.length ∧ S.getD 0 0 = 1) :
    ∀ n, RAExpr.WellTyped S ((Tm.un n : Tm (HD L)).toRA yes hq) ∧
      RAExpr.arity S ((Tm.un n : Tm (HD L)).toRA yes hq) = n
  | 0 => by simp [Tm.un, Tm.toRA, RAExpr.WellTyped, RAExpr.arity]
  | n + 1 => by
    have ih := wt_un h0 n
    simp [Tm.un, Tm.toRA, RAExpr.WellTyped, RAExpr.arity, ih.1, ih.2, h0.1, h0.2,
      getElem_zero_S S h0]

variable [L.IsRelational]

theorem wt_tr (h0 : 0 < S.length ∧ S.getD 0 0 = 1)
    (hX : ∀ i, 1 + enc i < S.length ∧ S.getD (1 + enc i) 0 = B.arity i)
    (hH : ∀ {k} (r : L.Relations k ⊕ Language.oldMark.Relations k), k ≤ dim →
      RAExpr.WellTyped S (hq ⟨k, r⟩) ∧ RAExpr.arity S (hq ⟨k, r⟩) = k + 1) :
    ∀ {n : ℕ} (φ : (Lk L B).BoundedFormula Empty n), maxAr B φ ≤ dim →
      RAExpr.WellTyped S ((tr B enc φ).toRA yes hq) ∧
        RAExpr.arity S ((tr B enc φ).toRA yes hq) = n := by
  have hun := wt_un yes hq S h0
  intro n φ
  induction φ with
  | falsum => intro _; simp [tr, Tm.toRA, RAExpr.WellTyped, RAExpr.arity, (hun _).1, (hun _).2]
  | equal t₁ t₂ =>
    intro _
    obtain ⟨i, rfl⟩ := term_eq B t₁
    obtain ⟨j, rfl⟩ := term_eq B t₂
    simp [tr, Tm.toRA, RAExpr.WellTyped, RAExpr.arity, (hun _).1, (hun _).2, tIdx]
  | @rel n k R ts =>
    intro hmax
    simp only [maxAr] at hmax
    choose g hg using fun j => term_eq B (ts j)
    have htIdx : ∀ j, tIdx B (ts j) = g j := fun j => by rw [hg j]; rfl
    rcases R with r | X
    · have hh := hH r hmax
      simp only [tr, Tm.toRA, RAExpr.WellTyped, RAExpr.arity, List.length_range, and_true]
      rw [arity_selEqs, wt_selEqs]
      simp only [Tm.toRA, RAExpr.WellTyped, RAExpr.arity, (hun n).1, (hun n).2, hh.1, hh.2,
        true_and, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, htIdx,
        List.mem_range]
      refine ⟨⟨fun j => ⟨by omega, by omega⟩, by omega⟩, fun i hi => by omega⟩
    · obtain ⟨i, rfl⟩ := X
      have hx := hX i
      simp only [tr, Tm.toRA, RAExpr.WellTyped, RAExpr.arity, List.length_range, and_true]
      rw [arity_selEqs, wt_selEqs]
      simp only [Tm.toRA, RAExpr.WellTyped, RAExpr.arity, (hun n).1, (hun n).2, hx.1, hx.2,
        true_and, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, htIdx,
        List.mem_range]
      exact ⟨fun j => ⟨by omega, by omega⟩, fun i hi => by omega⟩
  | imp φ ψ ihφ ihψ =>
    intro hmax
    simp only [maxAr, max_le_iff] at hmax
    have h1 := ihφ hmax.1
    have h2 := ihψ hmax.2
    simp [tr, Tm.toRA, RAExpr.WellTyped, RAExpr.arity, (hun _).1, (hun _).2, h1.1, h1.2, h2.1,
      h2.2]
  | @all n φ ih =>
    intro hmax
    simp only [maxAr] at hmax
    have h1 := ih hmax
    simp only [tr, Tm.toRA, RAExpr.WellTyped, RAExpr.arity, (hun _).1, (hun _).2, h1.1, h1.2,
      List.length_range, List.mem_range, true_and, and_true]
    omega

theorem wt_final (h0 : 0 < S.length ∧ S.getD 0 0 = 1)
    (hX : ∀ i, 1 + enc i < S.length ∧ S.getD (1 + enc i) 0 = B.arity i)
    (hH : ∀ {k} (r : L.Relations k ⊕ Language.oldMark.Relations k), k ≤ dim →
      RAExpr.WellTyped S (hq ⟨k, r⟩) ∧ RAExpr.arity S (hq ⟨k, r⟩) = k + 1)
    (hd : 1 ≤ dim) (φ : (Lk L B).Sentence) (hφ : maxAr B φ ≤ dim) :
    RAExpr.WellTyped S ((final B enc φ).toRA yes hq) ∧
      RAExpr.arity S ((final B enc φ).toRA yes hq) = 0 := by
  have h1 := wt_tr B enc yes hq S dim h0 hX hH φ hφ
  have hun := wt_un yes hq S h0
  have hh := hH (Sum.inr Language.oldRel.old) hd
  simp [final, oldT, Tm.toRA, RAExpr.WellTyped, RAExpr.arity, h1.1, h1.2, (hun 0).1,
    (hun 0).2, hh.1, hh.2, h0.1, h0.2, getElem_zero_S S h0]

end WellTyped

end MAProof
