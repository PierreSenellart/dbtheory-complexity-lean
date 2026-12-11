import Proof.HardTok

/-!
# Hardness, part 3: the formula gadget

For a token list `T` (of a quantifier-free matrix), the gadget has, for the node at position `k`,
an atom with the relation name `4k + 4` over the element `2k + 3` of the node and the elements of
its arguments (`2v + 2` for a variable `v`, `2c + 3` for a child node `c`), and an atom
`(0, [3])` marking the root. The negative example `n0` interprets each node relation by the truth
table of its connective over the truth values `0` and `1`. Homomorphisms of the gadget into `n0`
are exactly the evaluations of the formula.
-/

namespace Problem.Hard

open Cslib.Logic.PL Cslib.Complexity

def kArgs (T : List Tok) (k v : ℕ) : QBF.Kind → List ℕ
  | .var => [2 * v + 2]
  | .not => [2 * k + 5]
  | .and => [2 * k + 5, 2 * (k + 1 + subLen T (k + 1)) + 3]
  | .or => [2 * k + 5, 2 * (k + 1 + subLen T (k + 1)) + 3]
  | _ => []

def gAtom (T : List Tok) (t : Tok × ℕ) : RA :=
  (4 * t.2 + 4, (2 * t.2 + 3) :: kArgs T t.2 t.1.2 t.1.1)

def topAtom : RA := (0, [3])

def gadget (T : List Tok) : List RA := T.zipIdx.map (gAtom T) ++ [topAtom]

def table : QBF.Kind → List (List ℕ)
  | .var => [[0, 0], [1, 1]]
  | .top => [[1]]
  | .bot => [[0]]
  | .not => [[1, 0], [0, 1]]
  | .and => [[1, 1, 1], [0, 1, 0], [0, 0, 1], [0, 0, 0]]
  | .or => [[1, 1, 1], [1, 1, 0], [1, 0, 1], [0, 0, 0]]
  | _ => []

def tAtom (x : ℕ) : RA := (4 * x + 1, [2 * x + 2])
def fAtom (x : ℕ) : RA := (4 * x + 2, [2 * x + 2])

def n0Gates (T : List Tok) : List RA :=
  T.zipIdx.flatMap fun t => (table t.1.1).map fun l => (4 * t.2 + 4, l)

def n0 (T : List Tok) (Xc : List ℕ) : List RA :=
  n0Gates T ++ [(0, [1])] ++ Xc.map (fun x => (4 * x + 1, [1])) ++
    Xc.map (fun x => (4 * x + 2, [0]))

/-! ### Membership in `n0` -/

lemma mem_n0Gates {T : List Tok} {k : ℕ} {l : List ℕ} :
    (4 * k + 4, l) ∈ n0Gates T ↔ ∃ t, T[k]? = some t ∧ l ∈ table t.1 := by
  simp only [n0Gates, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t, i⟩, hti, l', hl', hk, rfl⟩
    have hik : i = k := by omega
    subst hik
    rw [List.mem_zipIdx_iff_getElem?] at hti
    exact ⟨t, by simpa using hti, hl'⟩
  · rintro ⟨t, ht, hl⟩
    exact ⟨(t, k), by rw [List.mem_zipIdx_iff_getElem?]; simpa using ht, l, hl, rfl, rfl⟩

lemma n0Gates_rel {T : List Tok} {a : RA} (ha : a ∈ n0Gates T) : a.1 % 4 = 0 ∧ 4 ≤ a.1 := by
  simp only [n0Gates, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨_, _, _, _, rfl⟩ := ha
  simp only; omega

lemma mem_n0 {T : List Tok} {Xc : List ℕ} {r : ℕ} {l : List ℕ} :
    (r, l) ∈ n0 T Xc ↔ (r, l) ∈ n0Gates T ∨ (r = 0 ∧ l = [1]) ∨
      (∃ x ∈ Xc, r = 4 * x + 1 ∧ l = [1]) ∨ (∃ x ∈ Xc, r = 4 * x + 2 ∧ l = [0]) := by
  simp only [n0, List.mem_append, List.mem_singleton, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (((h | h) | ⟨x, hx, e1, e2⟩) | ⟨x, hx, e1, e2⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨x, hx, e1.symm, e2.symm⟩))
    · exact .inr (.inr (.inr ⟨x, hx, e1.symm, e2.symm⟩))
  · rintro (h | h | ⟨x, hx, e1, e2⟩ | ⟨x, hx, e1, e2⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr ⟨x, hx, e1.symm, e2.symm⟩)
    · exact .inr ⟨x, hx, e1.symm, e2.symm⟩

lemma mem_n0_gate {T : List Tok} {Xc : List ℕ} {k : ℕ} {l : List ℕ} :
    (4 * k + 4, l) ∈ n0 T Xc ↔ ∃ t, T[k]? = some t ∧ l ∈ table t.1 := by
  rw [← mem_n0Gates, mem_n0]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨x, -, h, -⟩ | ⟨x, -, h, -⟩)
    · exact h
    all_goals omega
  · exact fun h => .inl h

lemma mem_n0_top {T : List Tok} {Xc : List ℕ} {l : List ℕ} :
    (0, l) ∈ n0 T Xc ↔ l = [1] := by
  rw [mem_n0]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨x, -, h, -⟩ | ⟨x, -, h, -⟩)
    · have := n0Gates_rel h; simp at this
    · exact h
    all_goals omega
  · intro h; exact .inr (.inl ⟨rfl, h⟩)

lemma mem_n0_t {T : List Tok} {Xc : List ℕ} {x : ℕ} {l : List ℕ} (hx : x ∈ Xc) :
    (4 * x + 1, l) ∈ n0 T Xc ↔ l = [1] := by
  rw [mem_n0]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨y, -, -, h⟩ | ⟨y, -, h, -⟩)
    · have := n0Gates_rel h; simp at this
    · omega
    · exact h
    · omega
  · intro h; exact .inr (.inr (.inl ⟨x, hx, rfl, h⟩))

lemma mem_n0_f {T : List Tok} {Xc : List ℕ} {x : ℕ} {l : List ℕ} (hx : x ∈ Xc) :
    (4 * x + 2, l) ∈ n0 T Xc ↔ l = [0] := by
  rw [mem_n0]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨y, -, h, -⟩ | ⟨y, -, -, h⟩)
    · have := n0Gates_rel h; simp at this
    · omega
    · omega
    · exact h
  · intro h; exact .inr (.inr (.inr ⟨x, hx, rfl, h⟩))

/-! ### Evaluations from homomorphisms, and homomorphisms from evaluations -/

/-- The gadget atom at position `k` is mapped by `h` into the truth table of its node. -/
def Good (T : List Tok) (h : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ t, T[k]? = some t → (h (2 * k + 3) :: (kArgs T k t.2 t.1).map h) ∈ table t.1

lemma table_var {a b : ℕ} : [a, b] ∈ table .var ↔ a = b ∧ a ≤ 1 := by
  simp [table]; omega

lemma table_not {a b : ℕ} : [a, b] ∈ table .not ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  simp [table]

/-- If `h` maps all gadget atoms of a subformula into their truth tables, it computes the value
of the subformula at its node, for the assignment read off the variable elements. -/
theorem good_val {T : List Tok} {h : ℕ → ℕ} :
    ∀ (ψ : QBF ℕ) (o : ℕ) (rest : List Tok), T.drop o = ψ.tokens ++ rest → ψ.QuantifierFree →
      (∀ k, o ≤ k → k < o + ψ.tokens.length → Good T h k) →
      h (2 * o + 3) = (ψ.eval fun v => decide (h (2 * v + 2) = 1)).toNat
  | .var v, o, rest, hT, _, hg => by
    have := hg o le_rfl (by simp [QBF.tokens]) (.var, v)
      (getElem?_of_drop (by simpa [QBF.tokens] using hT))
    simp only [kArgs, List.map_cons, List.map_nil, table_var] at this
    simp only [QBF.eval_var]
    obtain ⟨e, hle⟩ := this
    rw [e] at hle ⊢
    generalize h (2 * v + 2) = b at *
    interval_cases b <;> simp
  | .top, o, rest, hT, _, hg => by
    have := hg o le_rfl (by simp [QBF.tokens]) (.top, 0)
      (getElem?_of_drop (by simpa [QBF.tokens] using hT))
    simpa [kArgs, table] using this
  | .bot, o, rest, hT, _, hg => by
    have := hg o le_rfl (by simp [QBF.tokens]) (.bot, 0)
      (getElem?_of_drop (by simpa [QBF.tokens] using hT))
    simpa [kArgs, table] using this
  | .not ψ, o, rest, hT, hq, hg => by
    have hT' : T.drop o = (QBF.Kind.not, 0) :: (ψ.tokens ++ rest) := by simpa [QBF.tokens] using hT
    have ih := good_val ψ (o + 1) rest (drop_succ_of_drop hT') hq (fun k hk hk' =>
      hg k (by omega) (by simp [QBF.tokens]; omega))
    have := hg o le_rfl (by simp [QBF.tokens]) (.not, 0) (getElem?_of_drop hT')
    simp only [kArgs, List.map_cons, List.map_nil, table_not] at this
    rw [show 2 * o + 5 = 2 * (o + 1) + 3 by ring] at this
    rw [ih] at this
    simp only [QBF.eval_not]
    generalize ψ.eval (fun v => decide (h (2 * v + 2) = 1)) = b at *
    cases b <;> simp_all
  | .and ψ χ, o, rest, hT, hq, hg => by
    have hT' : T.drop o = (QBF.Kind.and, 0) :: (ψ.tokens ++ (χ.tokens ++ rest)) := by
      simpa [QBF.tokens] using hT
    have hT1 := drop_succ_of_drop hT'
    have hT2 : T.drop (o + 1 + ψ.tokens.length) = χ.tokens ++ rest := by
      rw [← List.drop_drop, hT1, List.drop_left]
    have ih₁ := good_val ψ (o + 1) _ hT1 hq.1 (fun k hk hk' =>
      hg k (by omega) (by simp [QBF.tokens]; omega))
    have ih₂ := good_val χ _ rest hT2 hq.2 (fun k hk hk' =>
      hg k (by omega) (by simp [QBF.tokens]; omega))
    have := hg o le_rfl (by simp [QBF.tokens]) (.and, 0) (getElem?_of_drop hT')
    simp only [kArgs, List.map_cons, List.map_nil, subLen_eq hT1] at this
    rw [show 2 * o + 5 = 2 * (o + 1) + 3 by ring, ih₁, ih₂] at this
    simp only [QBF.eval_and]
    generalize ψ.eval (fun v => decide (h (2 * v + 2) = 1)) = b at *
    generalize χ.eval (fun v => decide (h (2 * v + 2) = 1)) = c at *
    cases b <;> cases c <;> simp_all [table]
  | .or ψ χ, o, rest, hT, hq, hg => by
    have hT' : T.drop o = (QBF.Kind.or, 0) :: (ψ.tokens ++ (χ.tokens ++ rest)) := by
      simpa [QBF.tokens] using hT
    have hT1 := drop_succ_of_drop hT'
    have hT2 : T.drop (o + 1 + ψ.tokens.length) = χ.tokens ++ rest := by
      rw [← List.drop_drop, hT1, List.drop_left]
    have ih₁ := good_val ψ (o + 1) _ hT1 hq.1 (fun k hk hk' =>
      hg k (by omega) (by simp [QBF.tokens]; omega))
    have ih₂ := good_val χ _ rest hT2 hq.2 (fun k hk hk' =>
      hg k (by omega) (by simp [QBF.tokens]; omega))
    have := hg o le_rfl (by simp [QBF.tokens]) (.or, 0) (getElem?_of_drop hT')
    simp only [kArgs, List.map_cons, List.map_nil, subLen_eq hT1] at this
    rw [show 2 * o + 5 = 2 * (o + 1) + 3 by ring, ih₁, ih₂] at this
    simp only [QBF.eval_or]
    generalize ψ.eval (fun v => decide (h (2 * v + 2) = 1)) = b at *
    generalize χ.eval (fun v => decide (h (2 * v + 2) = 1)) = c at *
    cases b <;> cases c <;> simp_all [table]
  | .ex _ _, _, _, _, hq, _ => absurd hq (QBF.not_quantifierFree_ex _ _)
  | .all _ _, _, _, _, hq, _ => absurd hq (QBF.not_quantifierFree_all _ _)

/-- The homomorphism of the gadget defined by an assignment. -/
def evalHom (σ : ℕ → Bool) (T : List Tok) (n : ℕ) : ℕ :=
  if n % 2 = 0 then (σ ((n - 2) / 2)).toNat else (subVal σ T ((n - 3) / 2)).toNat

lemma evalHom_var (σ : ℕ → Bool) (T : List Tok) (v : ℕ) :
    evalHom σ T (2 * v + 2) = (σ v).toNat := by
  simp only [evalHom]
  rw [ite_cond_eq_true _ _ (by simp), show (2 * v + 2 - 2) / 2 = v by omega]

lemma evalHom_node (σ : ℕ → Bool) (T : List Tok) (k : ℕ) :
    evalHom σ T (2 * k + 3) = (subVal σ T k).toNat := by
  simp only [evalHom]
  rw [ite_eq_right_of_eq_false _ _ (by simp), show (2 * k + 3 - 3) / 2 = k by omega]

/-- The homomorphism defined by an assignment maps every gadget atom into its truth table. -/
theorem evalHom_good {σ : ℕ → Bool} {T : List Tok} :
    ∀ (ψ : QBF ℕ) (o : ℕ) (rest : List Tok), T.drop o = ψ.tokens ++ rest → ψ.QuantifierFree →
      ∀ k, o ≤ k → k < o + ψ.tokens.length → Good T (evalHom σ T) k
  | .var v, o, rest, hT, _, k, hk, hk' => by
    have hko : k = o := by simp [QBF.tokens] at hk'; omega
    subst hko
    intro t ht
    rw [getElem?_of_drop (by simpa [QBF.tokens] using hT)] at ht
    cases ht
    simp only [kArgs, List.map_cons, List.map_nil, evalHom_var, evalHom_node,
      subVal_eq (ψ := .var v) hT trivial, QBF.eval_var, table_var]
    cases σ v <;> simp
  | .top, o, rest, hT, _, k, hk, hk' => by
    have hko : k = o := by simp [QBF.tokens] at hk'; omega
    subst hko
    intro t ht
    rw [getElem?_of_drop (by simpa [QBF.tokens] using hT)] at ht
    cases ht
    simp [kArgs, evalHom_node, subVal_eq (ψ := .top) hT trivial, table]
  | .bot, o, rest, hT, _, k, hk, hk' => by
    have hko : k = o := by simp [QBF.tokens] at hk'; omega
    subst hko
    intro t ht
    rw [getElem?_of_drop (by simpa [QBF.tokens] using hT)] at ht
    cases ht
    simp [kArgs, evalHom_node, subVal_eq (ψ := .bot) hT trivial, table]
  | .not ψ, o, rest, hT, hq, k, hk, hk' => by
    have hT' : T.drop o = (QBF.Kind.not, 0) :: (ψ.tokens ++ rest) := by simpa [QBF.tokens] using hT
    have hT1 := drop_succ_of_drop hT'
    by_cases hko : k = o
    · subst hko
      intro t ht
      rw [getElem?_of_drop hT'] at ht
      cases ht
      simp only [kArgs, List.map_cons, List.map_nil, evalHom_node,
        show 2 * k + 5 = 2 * (k + 1) + 3 by ring, subVal_eq hT1 hq,
        subVal_eq (ψ := ψ.not) hT hq, QBF.eval_not, table_not]
      cases ψ.eval σ <;> simp
    · exact evalHom_good ψ (o + 1) rest hT1 hq k (by omega) (by simp [QBF.tokens] at hk'; omega)
  | .and ψ χ, o, rest, hT, hq, k, hk, hk' => by
    have hT' : T.drop o = (QBF.Kind.and, 0) :: (ψ.tokens ++ (χ.tokens ++ rest)) := by
      simpa [QBF.tokens] using hT
    have hT1 := drop_succ_of_drop hT'
    have hT2 : T.drop (o + 1 + ψ.tokens.length) = χ.tokens ++ rest := by
      rw [← List.drop_drop, hT1, List.drop_left]
    by_cases hko : k = o
    · subst hko
      intro t ht
      rw [getElem?_of_drop hT'] at ht
      cases ht
      simp only [kArgs, List.map_cons, List.map_nil, evalHom_node, subLen_eq hT1,
        show 2 * k + 5 = 2 * (k + 1) + 3 by ring, subVal_eq hT1 hq.1, subVal_eq hT2 hq.2,
        subVal_eq (ψ := ψ.and χ) hT hq, QBF.eval_and]
      cases ψ.eval σ <;> cases χ.eval σ <;> simp [table]
    · by_cases hk1 : k < o + 1 + ψ.tokens.length
      · exact evalHom_good ψ (o + 1) _ hT1 hq.1 k (by omega) hk1
      · exact evalHom_good χ _ rest hT2 hq.2 k (by omega) (by simp [QBF.tokens] at hk'; omega)
  | .or ψ χ, o, rest, hT, hq, k, hk, hk' => by
    have hT' : T.drop o = (QBF.Kind.or, 0) :: (ψ.tokens ++ (χ.tokens ++ rest)) := by
      simpa [QBF.tokens] using hT
    have hT1 := drop_succ_of_drop hT'
    have hT2 : T.drop (o + 1 + ψ.tokens.length) = χ.tokens ++ rest := by
      rw [← List.drop_drop, hT1, List.drop_left]
    by_cases hko : k = o
    · subst hko
      intro t ht
      rw [getElem?_of_drop hT'] at ht
      cases ht
      simp only [kArgs, List.map_cons, List.map_nil, evalHom_node, subLen_eq hT1,
        show 2 * k + 5 = 2 * (k + 1) + 3 by ring, subVal_eq hT1 hq.1, subVal_eq hT2 hq.2,
        subVal_eq (ψ := ψ.or χ) hT hq, QBF.eval_or]
      cases ψ.eval σ <;> cases χ.eval σ <;> simp [table]
    · by_cases hk1 : k < o + 1 + ψ.tokens.length
      · exact evalHom_good ψ (o + 1) _ hT1 hq.1 k (by omega) hk1
      · exact evalHom_good χ _ rest hT2 hq.2 k (by omega) (by simp [QBF.tokens] at hk'; omega)
  | .ex _ _, _, _, _, hq, _, _, _ => absurd hq (QBF.not_quantifierFree_ex _ _)
  | .all _ _, _, _, _, hq, _, _, _ => absurd hq (QBF.not_quantifierFree_all _ _)

end Problem.Hard
