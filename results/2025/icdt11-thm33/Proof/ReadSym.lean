import Proof.ReadBase

/-!
# Reading the interpreted structure: the signature
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

section Syms

variable {mn : A} (hmn : IsMin mn)
include hmn

/-- The symbol element of kind `t` (with coordinate `a` for the unary symbols). -/
def symE (t : SK) (a : A) : B A :=
  mk (.sym t) ![if t = .u then a else mn, mn, mn] (by
    refine ⟨?_, hmn, hmn⟩
    by_cases h : t = .u <;> simp [h, hmn])

theorem tg_symE (t : SK) (a : A) : tg (symE hmn t a) = .sym t := rfl

theorem symE_of_tg {x : B A} {t : SK} (h : tg x = .sym t) : x = symE hmn t (co x 0) := by
  have hd := dom_of x
  rw [h] at hd
  obtain ⟨h0, h1, h2⟩ := hd
  refine ext' h ?_
  funext j
  fin_cases j
  · by_cases ht : t = .u
    · simp [symE, ht]
    · simp only [ht, ite_false] at h0
      simp [symE, ht, isMin_eq h0 hmn]
  · show co x 1 = mn
    exact isMin_eq h1 hmn
  · show co x 2 = mn
    exact isMin_eq h2 hmn

theorem symE_eq_iff {t t' : SK} {a a' : A} :
    symE hmn t a = symE hmn t' a' ↔ t = t' ∧ (t = .u → a = a') := by
  constructor
  · intro h
    have ht : t = t' := by
      have := congrArg tg h
      simpa [tg_symE] using this
    subst ht
    refine ⟨rfl, fun hu => ?_⟩
    have := congrArg (fun x => co x 0) h
    simpa [symE, hu] using this
  · rintro ⟨rfl, h⟩
    by_cases hu : t = .u
    · rw [h hu]
    · simp [symE, hu]

variable (hG : Global A)
include hG

theorem lt_symE {t t' : SK} {a a' : A} :
    Lt (symE hmn t a) (symE hmn t' a') ↔
      (t.rank : ℕ) < t'.rank ∨ (t = t' ∧ t = .u ∧ a < a') := by
  unfold Lt
  rw [le_iff hG, tg_symE, tg_symE, ne_eq, symE_eq_iff]
  have c0 : ∀ t a, co (symE hmn t a) 0 = if t = .u then a else mn := fun _ _ => rfl
  have c1 : ∀ t a, co (symE hmn t a) 1 = mn := fun _ _ => rfl
  have c2 : ∀ t a, co (symE hmn t a) 2 = mn := fun _ _ => rfl
  simp only [Tag.rank, Tag.sym.injEq, Lex, c0, c1, c2]
  by_cases htt : t = t'
  · subst htt
    by_cases hu : t = .u
    · subst hu
      simp only [ite_true, lt_irrefl, false_or, true_and, forall_const, true_implies]
      constructor
      · rintro ⟨h | ⟨h, _⟩, hne⟩
        · exact h
        · exact absurd h hne
      · intro h
        exact ⟨Or.inl h, ne_of_lt h⟩
    · simp [hu]
  · have : (t.rank : ℕ) ≠ t'.rank := fun h => htt (SK.rank_inj h)
    simp only [htt, false_and, or_false, not_false_eq_true, and_true]

end Syms

/-- The symbols, in the order of the enumeration. -/
def symList (l : List (B A)) : List (B A) := l.filter fun s => relOf (B A) trwSym ![s]

/-- The index of a symbol element. -/
def idx (l : List (B A)) (x : B A) : ℕ := (symList l).idxOf x

/-- The arity of a kind of symbol. -/
def SK.arity : SK → ℕ
  | .eps => 0 | .goal => 0 | .k => 2 | .r => 2 | .u => 1

section Sig

variable {mn : A} (hmn : IsMin mn) (hG : Global A) {l : List (B A)} (hl : Spec.Enumerates l)
include hmn hG hl

theorem mem_symList {x : B A} : x ∈ symList l ↔ TRWSym x := by
  simp [symList, mem_l hG hl x, relOf_iff, TRWSym]

theorem symList_pairwise : (symList l).Pairwise Lt := (pairwise_lt hG hl).filter _

theorem symE_sym (t : SK) (a : A) : TRWSym (symE hmn t a) := (rel_sym _).mpr rfl

theorem sym_cases {x : B A} (h : TRWSym x) : x = symE hmn (match tg x with
    | .sym t => t
    | _ => .eps) (co x 0) := by
  rw [rel_sym] at h
  obtain ⟨t, ht⟩ : ∃ t, tg x = .sym t := by
    cases e : tg x <;> rw [e] at h <;> simp_all [Tag.symB]
  have := symE_of_tg hmn ht
  rw [ht]
  exact this

theorem idx_lt {x : B A} (h : TRWSym x) : idx l x < (symList l).length :=
  List.idxOf_lt_length_of_mem ((mem_symList hmn hG hl).mpr h)

theorem getElem_idx {x : B A} (h : TRWSym x) :
    (symList l)[idx l x]'(idx_lt hmn hG hl h) = x :=
  List.getElem_idxOf (idx_lt hmn hG hl h)

theorem sig_get {x : B A} (h : TRWSym x) :
    (readInstance (relOf (B A)) l).sig[idx l x]? = some (valueOf (relOf (B A)) l x) := by
  change ((symList l).map (valueOf (relOf (B A)) l))[idx l x]? = _
  rw [List.getElem?_map, List.getElem?_eq_getElem (idx_lt hmn hG hl h), getElem_idx hmn hG hl h]
  rfl

theorem sig_length : (readInstance (relOf (B A)) l).sig.length = (symList l).length := by
  change ((symList l).map _).length = _
  simp

theorem idx_inj {x y : B A} (hx : TRWSym x) (hy : TRWSym y) (h : idx l x = idx l y) : x = y := by
  rw [← getElem_idx hmn hG hl hx, ← getElem_idx hmn hG hl hy]
  simp only [h]

theorem idx_cover {f : ℕ} (hf : f < (readInstance (relOf (B A)) l).sig.length) :
    ∃ x, TRWSym x ∧ f = idx l x := by
  rw [sig_length hmn hG hl] at hf
  refine ⟨(symList l)[f], (mem_symList hmn hG hl).mp (List.getElem_mem hf), ?_⟩
  have hnd : (symList l).Nodup := hl.1.filter _
  exact (hnd.idxOf_getElem f hf).symm

theorem idx_eq_count {x : B A} (h : TRWSym x) :
    idx l x = (l.filter fun y => decide (TRWSym y ∧ Lt y x)).length := by
  unfold idx
  rw [idxOf_eq_count hG hl (symList_pairwise hmn hG hl) ((mem_symList hmn hG hl).mpr h)]
  unfold symList
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro y _
  rw [Bool.eq_iff_iff]
  simp [relOf_iff, TRWSym, and_comm]

/-- An arity digit. -/
def abE (t : SK) (j : Bool) (hj : j = false ∨ t = .k ∨ t = .r) (a : A) : B A :=
  mk (.abit t j) ![if t = .u then a else mn, mn, mn] (by
    refine ⟨hj, ?_, hmn, hmn⟩
    by_cases h : t = .u <;> simp [h, hmn])

theorem bitOf_symE_iff {b : B A} {t : SK} {a : A} :
    TRWBitOf b (symE hmn t a) ↔ ∃ j hj, b = abE hmn t j hj a := by
  rw [rel_bitOf, tg_symE]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := bitOfB_sym h1
    have hd := dom_of b
    rw [hj] at hd
    exact ⟨j, hd.1, ext' hj h2⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, rfl⟩
    show bitOfB (.abit t j) (.sym t) = true
    simp [bitOfB]

theorem valueOf_symE (t : SK) (a : A) :
    valueOf (relOf (B A)) l (symE hmn t a) = t.arity := by
  unfold valueOf digitsOf
  have one_iff : ∀ j hj, relOf (B A) trwOne ![abE hmn t j hj a] = (Tag.abit t j).oneB := by
    intro j hj
    have := relOf_iff (A := A) trwOne ![abE hmn t j hj a]
    rw [Bool.eq_iff_iff, this]
    exact (rel_one _).trans Iff.rfl
  have hfilter : ∀ b, relOf (B A) trwBitOf ![b, symE hmn t a] = true ↔
      ∃ j hj, b = abE hmn t j hj a := by
    intro b
    rw [relOf_iff]
    exact bitOf_symE_iff hmn hG hl
  by_cases hkr : t = .k ∨ t = .r
  · rw [filter_pair hG hl _ (abE hmn t false (Or.inl rfl) a) (abE hmn t true (Or.inr hkr) a)
      (lt_of_rank hG (by show (Tag.abit t false).rank < (Tag.abit t true).rank
                         simp [Tag.rank, bidx]))]
    · simp only [List.map_cons, List.map_nil, one_iff]
      rcases hkr with rfl | rfl <;> simp [Tag.oneB, numOf, SK.arity]
    · intro b
      rw [hfilter]
      constructor
      · rintro ⟨j, hj, rfl⟩
        cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
  · rw [filter_single hG hl _ (abE hmn t false (Or.inl rfl) a)]
    · simp only [List.map_cons, List.map_nil, one_iff]
      cases t <;> simp_all [Tag.oneB, numOf, SK.arity]
    · intro b
      rw [hfilter]
      constructor
      · rintro ⟨j, hj, rfl⟩
        cases j
        · rfl
        · rcases hj with hj | hj
          · exact absurd hj (by decide)
          · exact absurd hj hkr
      · rintro rfl
        exact ⟨_, _, rfl⟩

end Sig

end Red

end
