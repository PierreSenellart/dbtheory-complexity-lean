import Proof.Hard.Sound

/-!
# The hardness reduction: completeness

For a true formula, the canonical proof tree: a verifying tree of the formula, with a check chain
below each of its branches.
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

variable (x : List (ℕ × ℕ) × CNF ℕ)

/-! ### Facts of the database -/

theorem mem_db_of_pairs {f : Fact} {c : ℕ} (h : (f, c) ∈ pairs x) : f ∈ (red x).db :=
  (mem_db x).2 (List.mem_map.2 ⟨_, h, rfl⟩)

theorem pair_q {k : ℕ} (hk : k ≤ 2 * x.1.length) : qPair k ∈ pairs x := by
  simp only [pairs, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨k, by omega, rfl⟩)))

theorem pair_n {k : ℕ} (hk : k < 2 * x.1.length) : nPair k ∈ pairs x := by
  simp only [pairs, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩)))

theorem pair_ls : (fLs (qc (2 * x.1.length)) (cc 0), 2 ^ x.1.length) ∈ pairs x := by
  simp [pairs]

theorem pair_fn : (fFn (cc (items x.2).length), 2 ^ x.1.length) ∈ pairs x := by
  simp [pairs]

theorem pair_chain {t : ℕ} {it : Option (Literal ℕ)} {p : Fact × ℕ}
    (ht : (items x.2)[t]? = some it) (hp : chainPair x.1 (it, t) = some p) : p ∈ pairs x := by
  simp only [pairs, List.mem_append, List.mem_filterMap]
  exact Or.inl (Or.inr ⟨(it, t), List.mem_zipIdx_iff_getElem?.2 ht, hp⟩)

theorem mem_ex {k : ℕ} (hk : k ≤ 2 * x.1.length) (h2 : k % 2 = 0) : fEx (qc k) ∈ (red x).db := by
  have := mem_db_of_pairs x (c := 2 ^ (k / 2)) (by have := pair_q x hk; simpa [qPair, h2] using this)
  exact this

theorem mem_un {k : ℕ} (hk : k ≤ 2 * x.1.length) (h2 : k % 2 = 1) : fUn (qc k) ∈ (red x).db := by
  have := mem_db_of_pairs x (c := 2 ^ (k / 2))
    (by have := pair_q x hk; simpa [qPair, show k % 2 ≠ 0 by omega] using this)
  exact this

theorem mem_nx {k : ℕ} (hk : k < 2 * x.1.length) : fNx (qc k) (qc (k + 1)) ∈ (red x).db :=
  mem_db_of_pairs x (pair_n x hk)

theorem mem_ls : fLs (qc (2 * x.1.length)) (cc 0) ∈ (red x).db := mem_db_of_pairs x (pair_ls x)

theorem mem_fn : fFn (cc (items x.2).length) ∈ (red x).db := mem_db_of_pairs x (pair_fn x)

theorem mem_lt {t k : ℕ} {l : Literal ℕ} (ht : (items x.2)[t]? = some (some l))
    (hk : lastIdx (qs x.1) l.1 = some k) :
    fLt (cc t) (qc k) (cc (t + 1)) (bitc !l.2) (bitc l.2) ∈ (red x).db :=
  mem_db_of_pairs x (c := 2 ^ (x.1.length + 1)) (pair_chain x ht (by simp [chainPair, hk]))

theorem mem_en {t : ℕ} (ht : (items x.2)[t]? = some none) :
    fEn (cc t) (cc (t + 1)) ∈ (red x).db :=
  mem_db_of_pairs x (c := 2 ^ x.1.length) (pair_chain x ht (by simp [chainPair]))

/-! ### `InBase` -/

theorem hasArity_of {σ : Rule} (hσ : σ ∈ rules) {a : RAtom} (ha : a ∈ σ.atoms) :
    HasArity query a.pred a.vars.length := ⟨σ, mem_prog.2 hσ, a, ha, rfl, rfl⟩

theorem inDom_of {f : Fact} (hf : f ∈ (red x).db) {c : ℕ} (hc : c ∈ f.args) :
    InDom (red x).db c := ⟨f, hf, hc⟩

theorem dom_zero : InDom (red x).db 0 := inDom_of x (mem_ex x (k := 0) (by omega) rfl) (by simp [fEx])
theorem dom_one : InDom (red x).db 1 := inDom_of x (mem_ex x (k := 0) (by omega) rfl) (by simp [fEx])

theorem dom_qc {k : ℕ} (hk : k ≤ 2 * x.1.length) : InDom (red x).db (qc k) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact inDom_of x (mem_ex x hk h) (by simp [fEx])
  · exact inDom_of x (mem_un x hk h) (by simp [fUn])

theorem dom_cc {t : ℕ} (ht : t ≤ (items x.2).length) (hb : AllBound x) :
    InDom (red x).db (cc t) := by
  rcases Nat.lt_or_eq_of_le ht with ht | rfl
  · obtain ⟨it, hit⟩ : ∃ it, (items x.2)[t]? = some it := ⟨_, List.getElem?_eq_getElem ht⟩
    rcases it with _ | l
    · exact inDom_of x (mem_en x hit) (by simp [fEn])
    · have hl : l ∈ (items x.2).filterMap id := by
        rw [List.mem_filterMap]; exact ⟨some l, List.mem_of_getElem? hit, rfl⟩
      have hl' : l.1 ∈ qs x.1 := by
        simp only [items, List.filterMap_flatMap, List.mem_flatMap, List.filterMap_append,
          List.filterMap_map, Function.comp_def, id, List.filterMap_some, List.filterMap_cons,
          List.filterMap_nil, List.append_nil] at hl
        obtain ⟨c, hc, hlc⟩ := hl
        exact hb c hc l hlc
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((lastIdx_isSome_iff).2 hl')
      exact inDom_of x (mem_lt x hit hk) (by simp [fLt])
  · exact inDom_of x (mem_fn x) (by simp [fFn])

theorem dom_bit (b : Bool) : InDom (red x).db (bitc b) := by
  cases b
  · exact dom_zero x
  · exact dom_one x

theorem inBase_of_db {f : Fact} (hf : f ∈ (red x).db) : InBase query (red x).db f := by
  refine ⟨?_, fun c hc => inDom_of x hf hc⟩
  rcases decode x hf with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl
  · exact hasArity_of (σ := r1) (by simp [rules]) (a := ⟨3, [0, 1, 2]⟩) (by simp [Rule.atoms, r1])
  · exact hasArity_of (σ := r3) (by simp [rules]) (a := ⟨4, [0, 1, 2]⟩) (by simp [Rule.atoms, r3])
  · exact hasArity_of (σ := r4) (by simp [rules]) (a := ⟨5, [3, 0, 1, 2]⟩)
      (by simp [Rule.atoms, r4])
  · exact hasArity_of (σ := r6) (by simp [rules]) (a := ⟨6, [3, 4, 1, 2]⟩)
      (by simp [Rule.atoms, r6])
  · exact hasArity_of (σ := r8) (by simp [rules]) (a := litAtom) (by simp [Rule.atoms, r8])
  · exact hasArity_of (σ := r14) (by simp [rules]) (a := ⟨8, [4, 5, 1, 2]⟩)
      (by simp [Rule.atoms, r14])
  · exact hasArity_of (σ := r15) (by simp [rules]) (a := ⟨9, [4, 1, 2]⟩)
      (by simp [Rule.atoms, r15])

theorem inBase_Q {i : ℕ} (hi : i ≤ 2 * x.1.length) : InBase query (red x).db (fQ (qc i)) :=
  ⟨hasArity_of (σ := r1) (by simp [rules]) (a := ⟨0, [0]⟩) (by simp [Rule.atoms, r1]),
    by simp only [fQ, List.mem_singleton, forall_eq]; exact dom_qc x hi⟩

theorem inBase_A {i : ℕ} (hi : i ≤ 2 * x.1.length) (b : Bool) :
    InBase query (red x).db (fA (qc i) (bitc b)) :=
  ⟨hasArity_of (σ := r4) (by simp [rules]) (a := ⟨1, [3, 1]⟩) (by simp [Rule.atoms, r4]),
    by
      simp only [fA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dom_qc x hi, dom_bit x b⟩⟩

theorem inBase_K (hb : AllBound x) {t : ℕ} (ht : t ≤ (items x.2).length) (b : Bool) :
    InBase query (red x).db (fK (cc t) (bitc b)) :=
  ⟨hasArity_of (σ := r10) (by simp [rules]) (a := ⟨2, [4, 1]⟩) (by simp [Rule.atoms, r10]),
    by
      simp only [fK, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dom_cc x ht hb, dom_bit x b⟩⟩

theorem valid_leaf {a : Fact} (hD : a ∈ (red x).db) : Valid x (.node a []) :=
  IsProofTree.leaf a (inBase_of_db x hD) hD

theorem valid_step {a : Fact} {cs : List PTree} {σ : Rule} (hσ : σ ∈ rules) (g : ℕ → ℕ)
    (hb : InBase query (red x).db a) (ha : a = σ.head.inst g)
    (hcs : cs.map PTree.label = σ.body.map (RAtom.inst g)) (hc : ∀ c ∈ cs, Valid x c)
    (hne : cs ≠ []) : Valid x (.node a cs) :=
  IsProofTree.step a cs σ g hb hne (mem_prog.2 hσ) ha hcs hc

/-! ### The canonical trees -/

/-- A substitution given by the list of its values on the variables `0, 1, …`. -/
def gOf (l : List ℕ) : ℕ → ℕ := fun v => l.getD v 0

/-- The position of the variable of a literal. -/
def kOf (l : Literal ℕ) : ℕ := (lastIdx (qs x.1) l.1).getD 0

/-- The value of a literal on a branch. -/
def vOf (α : ℕ → Bool) (l : Literal ℕ) : Bool := α (kOf x l) == l.2

/-- The `Lit` fact of a literal at chain position `t`. -/
def litF (l : Literal ℕ) (t : ℕ) : Fact :=
  fLt (cc t) (qc (kOf x l)) (cc (t + 1)) (bitc !l.2) (bitc l.2)

/-- The check chain from position `t` with flag `f`, the remaining items being `L`. -/
def chainTree (α : ℕ → Bool) : List (Option (Literal ℕ)) → ℕ → Bool → PTree
  | [], t, f => .node (fK (cc t) (bitc f)) [.node (fFn (cc t)) []]
  | some l :: rest, t, f =>
    .node (fK (cc t) (bitc f))
      [.node (litF x l t) [],
       .node (fA (qc (kOf x l)) (if vOf x α l then bitc !l.2 else bitc l.2)) [.node (litF x l t) []],
       chainTree α rest (t + 1) (f || vOf x α l)]
  | none :: rest, t, f =>
    .node (fK (cc t) (bitc f)) [.node (fEn (cc t) (cc (t + 1))) [], chainTree α rest (t + 1) false]

theorem label_chainTree (α : ℕ → Bool) (L : List (Option (Literal ℕ))) (t : ℕ) (f : Bool) :
    (chainTree x α L t f).label = fK (cc t) (bitc f) := by
  rcases L with _ | ⟨_ | _, _⟩ <;> rfl

/-- The node `A(qc i, b)` above the subtree `sub`. -/
def aNode (sub : PTree) (i : ℕ) (b : Bool) : PTree :=
  .node (fA (qc i) (bitc b)) [.node (fNx (qc i) (qc (i + 1))) [], sub]

open Classical in
/-- The verifying tree below `Q(qc i)`, with `d` positions before the dummy position. -/
noncomputable def gameTree : ℕ → ℕ → (ℕ → Bool) → PTree
  | 0, i, α => .node (fQ (qc i)) [.node (fEx (qc i)) [],
      .node (fA (qc i) (bitc false)) [.node (fLs (qc i) (cc 0)) [],
        chainTree x (Function.update α i false) (items x.2) 0 false]]
  | d + 1, i, α =>
    if i % 2 = 0 then
      .node (fQ (qc i)) [.node (fEx (qc i)) [],
        aNode (gameTree d (i + 1) (Function.update α i (decide (sv x d (i + 1)
          (Function.update α i true))))) i (decide (sv x d (i + 1) (Function.update α i true)))]
    else
      .node (fQ (qc i)) [.node (fUn (qc i)) [],
        aNode (gameTree d (i + 1) (Function.update α i false)) i false,
        aNode (gameTree d (i + 1) (Function.update α i true)) i true]

/-! ### Validity -/

theorem getElem?_of_drop {α : Type} {L : List α} {t : ℕ} {a : α} {rest : List α}
    (h : L.drop t = a :: rest) : L[t]? = some a ∧ L.drop (t + 1) = rest := by
  constructor
  · have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this
  · rw [← List.drop_drop, h]; rfl

theorem chain_valid (hb : AllBound x) (α : ℕ → Bool) :
    ∀ (L : List (Option (Literal ℕ))) (t : ℕ) (f : Bool), (items x.2).drop t = L →
      t ≤ (items x.2).length → chainSem x α L f → Valid x (chainTree x α L t f)
  | [], t, f, hL, ht, hs => by
    simp only [chainSem] at hs
    subst hs
    have ht' : t = (items x.2).length := by
      have := List.drop_eq_nil_iff.1 hL; omega
    subst ht'
    refine valid_step x (σ := r15) (by simp [rules]) (gOf [0, 0, 1, 0, cc (items x.2).length])
      (inBase_K x hb ht false) rfl rfl ?_ (by simp)
    simp only [List.mem_singleton, forall_eq]
    exact valid_leaf x (mem_fn x)
  | some l :: rest, t, f, hL, ht, hs => by
    obtain ⟨hit, hrest⟩ := getElem?_of_drop hL
    have htlt := lt_of_getElem? hit
    obtain ⟨b, hb', hs'⟩ := hs
    obtain ⟨k, hk, rfl⟩ : ∃ k, lastIdx (qs x.1) l.1 = some k ∧ (α k == l.2) = b := by
      simp only [litVal, Option.map_eq_some_iff] at hb'
      exact hb'
    have hkOf : kOf x l = k := by simp [kOf, hk]
    have hklt : k < 2 * x.1.length := by
      have := lastIdx_lt hk; rwa [show (qs x.1).length = 2 * x.1.length from
        QBF.length_roundVars _] at this
    have hv : vOf x α l = (α k == l.2) := by simp [vOf, hkOf]
    have hlit : litF x l t ∈ (red x).db := by rw [litF, hkOf]; exact mem_lt x hit hk
    have hrec := chain_valid hb α rest (t + 1) (f || (α k == l.2)) hrest (by omega) hs'
    have hprobe : Valid x (.node (fA (qc (kOf x l)) (if vOf x α l then bitc !l.2 else bitc l.2))
        [.node (litF x l t) []]) := by
      rw [hkOf, hv]
      by_cases hvv : (α k == l.2) = true
      · rw [if_pos hvv]
        refine valid_step x (σ := r8) (by simp [rules])
          (gOf [0, 0, 1, qc k, cc t, cc (t + 1), bitc !l.2, bitc l.2])
          (inBase_A x (by omega) _) rfl ?_ ?_ (by simp)
        · simp [litF, hkOf, r8, litAtom, RAtom.inst, gOf, fLt]
        · simp only [List.mem_singleton, forall_eq]; exact valid_leaf x hlit
      · rw [if_neg hvv]
        refine valid_step x (σ := r9) (by simp [rules])
          (gOf [0, 0, 1, qc k, cc t, cc (t + 1), bitc !l.2, bitc l.2])
          (inBase_A x (by omega) _) rfl ?_ ?_ (by simp)
        · simp [litF, hkOf, r9, litAtom, RAtom.inst, gOf, fLt]
        · simp only [List.mem_singleton, forall_eq]; exact valid_leaf x hlit
    have hchildren : ∀ c ∈ [PTree.node (litF x l t) [],
        .node (fA (qc (kOf x l)) (if vOf x α l then bitc !l.2 else bitc l.2))
          [.node (litF x l t) []],
        chainTree x α rest (t + 1) (f || vOf x α l)], Valid x c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨valid_leaf x hlit, hprobe, hv ▸ hrec⟩
    simp only [chainTree]
    refine valid_step x (g := gOf [0, 0, 1, qc k, cc t, cc (t + 1), bitc !l.2, bitc l.2])
      (σ := if (α k == l.2) then (if f then r11 else r10) else (if f then r13 else r12))
      (by split_ifs <;> simp [rules]) (inBase_K x hb (by omega) f) ?_ ?_ hchildren (by simp)
    · split_ifs with h1 h2 h2 <;> simp [h2, r10, r11, r12, r13, RAtom.inst, gOf, fK, bitc]
    · rw [hv] at *
      simp only [List.map_cons, List.map_nil, PTree.label_node, label_chainTree]
      by_cases h1 : (α k == l.2) = true <;> cases f <;>
        simp [h1, r10, r11, r12, r13, litAtom, RAtom.inst, gOf, fK, fA, litF, hkOf, fLt, bitc]
  | none :: rest, t, f, hL, ht, hs => by
    obtain ⟨hit, hrest⟩ := getElem?_of_drop hL
    have htlt := lt_of_getElem? hit
    obtain ⟨rfl, hs'⟩ := hs
    have hrec := chain_valid hb α rest (t + 1) false hrest (by omega) hs'
    simp only [chainTree]
    refine valid_step x (σ := r14) (by simp [rules]) (gOf [0, 0, 1, 0, cc t, cc (t + 1)])
      (inBase_K x hb (by omega) true) rfl ?_ ?_ (by simp)
    · simp [label_chainTree, r14, RAtom.inst, gOf, fK, fEn]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨valid_leaf x (mem_en x hit), hrec⟩

theorem label_gameTree (d i : ℕ) (α : ℕ → Bool) : (gameTree x d i α).label = fQ (qc i) := by
  cases d with
  | zero => rfl
  | succ d => simp only [gameTree]; split_ifs <;> rfl

theorem aNode_valid {sub : PTree} {i : ℕ} (hi : i < 2 * x.1.length) (b : Bool)
    (hsub : Valid x sub) (hl : sub.label = fQ (qc (i + 1))) : Valid x (aNode sub i b) := by
  refine valid_step x (σ := if b then r5 else r4) (by split_ifs <;> simp [rules])
    (gOf [qc (i + 1), 0, 1, qc i]) (inBase_A x (by omega) b) ?_ ?_ ?_ (by simp)
  · cases b <;> simp [r4, r5, RAtom.inst, gOf, fA, bitc]
  · cases b <;> simp [hl, r4, r5, RAtom.inst, gOf, fNx, fQ]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨valid_leaf x (mem_nx x hi), hsub⟩

open Classical in
theorem game_valid (hb : AllBound x) : ∀ d i (α : ℕ → Bool), i + d = 2 * x.1.length →
    sv x d i α → Valid x (gameTree x d i α)
  | 0, i, α, hid, hs => by
    obtain rfl : i = 2 * x.1.length := by omega
    obtain ⟨b, hs⟩ := hs
    rw [chainSem_update_n2] at hs
    have hch := chain_valid x hb (Function.update α (2 * x.1.length) false) (items x.2) 0 false
      rfl (by omega) ((chainSem_update_n2 x α false).2 hs)
    simp only [gameTree]
    refine valid_step x (σ := r1) (by simp [rules]) (gOf [qc (2 * x.1.length), 0, 1])
      (inBase_Q x le_rfl) rfl ?_ ?_ (by simp)
    · simp [r1, RAtom.inst, gOf, fEx, fA]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨valid_leaf x (mem_ex x le_rfl (by omega)), ?_⟩
      refine valid_step x (σ := r6) (by simp [rules]) (gOf [0, 0, 1, qc (2 * x.1.length), cc 0])
        (inBase_A x le_rfl false) rfl ?_ ?_ (by simp)
      · simp [label_chainTree, r6, RAtom.inst, gOf, fLs, fK]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨valid_leaf x (mem_ls x), hch⟩
  | d + 1, i, α, hid, hs => by
    rw [sv_succ] at hs
    simp only [gameTree]
    split_ifs with hi
    · rw [if_pos hi] at hs
      have hb' : sv x d (i + 1) (Function.update α i (decide (sv x d (i + 1)
          (Function.update α i true)))) := by
        by_cases ht : sv x d (i + 1) (Function.update α i true)
        · rw [decide_eq_true ht]; exact ht
        · obtain ⟨b, hb⟩ := hs
          cases b
          · rw [decide_eq_false ht]; exact hb
          · exact absurd hb ht
      have hsub := game_valid hb d (i + 1) _ (by omega) hb'
      refine valid_step x (σ := if decide (sv x d (i + 1) (Function.update α i true)) then r2
        else r1) (by split_ifs <;> simp [rules]) (gOf [qc i, 0, 1]) (inBase_Q x (by omega))
        (by split_ifs <;> rfl) ?_ ?_ (by simp)
      · simp only [aNode, List.map_cons, List.map_nil, PTree.label_node]
        split_ifs with h <;> simp [h, r1, r2, RAtom.inst, gOf, fEx, fA, bitc]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨valid_leaf x (mem_ex x (by omega) hi),
          aNode_valid x (by omega) _ hsub (label_gameTree x _ _ _)⟩
    · rw [if_neg hi] at hs
      have hsub0 := game_valid hb d (i + 1) _ (by omega) (hs false)
      have hsub1 := game_valid hb d (i + 1) _ (by omega) (hs true)
      refine valid_step x (σ := r3) (by simp [rules]) (gOf [qc i, 0, 1]) (inBase_Q x (by omega))
        rfl ?_ ?_ (by simp)
      · simp [aNode, r3, RAtom.inst, gOf, fUn, fA]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨valid_leaf x (mem_un x (by omega) (by omega)),
          aNode_valid x (by omega) _ hsub0 (label_gameTree x _ _ _),
          aNode_valid x (by omega) _ hsub1 (label_gameTree x _ _ _)⟩

/-! ### Non-recursiveness -/

theorem avoid_leaf {P : List Fact} {a : Fact} (ha : a ∉ P) : Avoid P (.node a []) :=
  Avoid.of_children ha (by simp)

theorem probe_ne (a c : Bool) : (if (a == c) = true then bitc !c else bitc c) ≠ bitc a := by
  cases a <;> cases c <;> decide

theorem chain_avoid (α : ℕ → Bool) : ∀ (L : List (Option (Literal ℕ))) (t : ℕ) (f : Bool)
    (P : List Fact), (∀ q ∈ P, q.pred = 0 ∨ (∃ j, q = fA (qc j) (bitc (α j))) ∨
      ∃ s < t, ∃ c, q = fK (cc s) c) → Avoid P (chainTree x α L t f) := by
  have hpred : ∀ (P : List Fact) (t : ℕ) (a : Fact), (∀ q ∈ P, q.pred = 0 ∨
      (∃ j, q = fA (qc j) (bitc (α j))) ∨ ∃ s < t, ∃ c, q = fK (cc s) c) →
      3 ≤ a.pred → a ∉ P := by
    intro P t a hP ha hmem
    rcases hP a hmem with h | ⟨j, rfl⟩ | ⟨s, -, c, rfl⟩ <;> simp_all [fA, fK]
  have hK : ∀ (P : List Fact) (t : ℕ) (f : Bool), (∀ q ∈ P, q.pred = 0 ∨
      (∃ j, q = fA (qc j) (bitc (α j))) ∨ ∃ s < t, ∃ c, q = fK (cc s) c) →
      fK (cc t) (bitc f) ∉ P := by
    intro P t f hP hmem
    rcases hP _ hmem with h | ⟨j, hj⟩ | ⟨s, hs, c, hc⟩
    · simp [fK] at h
    · simp [fK, fA] at hj
    · simp only [fK, Fact.mk.injEq, List.cons.injEq, cc_inj] at hc; omega
  have hext : ∀ (P : List Fact) (t : ℕ) (f : Bool), (∀ q ∈ P, q.pred = 0 ∨
      (∃ j, q = fA (qc j) (bitc (α j))) ∨ ∃ s < t, ∃ c, q = fK (cc s) c) →
      ∀ q ∈ fK (cc t) (bitc f) :: P, q.pred = 0 ∨ (∃ j, q = fA (qc j) (bitc (α j))) ∨
        ∃ s < t + 1, ∃ c, q = fK (cc s) c := by
    intro P t f hP q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inr (Or.inr ⟨t, by omega, _, rfl⟩)
    · rcases hP q hq with h | h | ⟨s, hs, c, hc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨s, by omega, c, hc⟩)
  intro L
  induction L with
  | nil =>
    intro t f P hP
    refine Avoid.of_children (hK P t f hP) ?_
    simp only [List.mem_singleton, forall_eq]
    exact avoid_leaf (hpred _ (t + 1) _ (hext P t f hP) (by simp [fFn]))
  | cons e rest ih =>
    intro t f P hP
    rcases e with _ | l
    · refine Avoid.of_children (hK P t f hP) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨avoid_leaf (hpred _ (t + 1) _ (hext P t f hP) (by simp [fEn])),
        ih (t + 1) false _ (hext P t f hP)⟩
    · refine Avoid.of_children (hK P t f hP) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨avoid_leaf (hpred _ (t + 1) _ (hext P t f hP) (by simp [litF, fLt])), ?_,
        ih (t + 1) _ _ (hext P t f hP)⟩
      have hprobe : fA (qc (kOf x l)) (if vOf x α l then bitc !l.2 else bitc l.2) ∉
          fK (cc t) (bitc f) :: P := by
        intro hmem
        rcases hext P t f hP _ hmem with h | ⟨j, hj⟩ | ⟨s, -, c, hc⟩
        · simp [fA] at h
        · obtain ⟨h1, h2⟩ : kOf x l = j ∧
              (if vOf x α l then bitc !l.2 else bitc l.2) = bitc (α j) := by
            simpa only [fA, Fact.mk.injEq, List.cons.injEq, qc_inj, and_true, true_and] using hj
          subst h1
          exact probe_ne _ _ h2
        · simp [fA, fK] at hc
      refine Avoid.of_children hprobe ?_
      simp only [List.mem_singleton, forall_eq]
      apply avoid_leaf
      intro hmem
      rcases List.mem_cons.1 hmem with h | hmem
      · simp [litF, fLt, fA] at h
      · exact hpred _ (t + 1) _ (hext P t f hP) (by simp [litF, fLt]) hmem

theorem game_avoid : ∀ (d i : ℕ) (α : ℕ → Bool) (P : List Fact),
    (∀ q ∈ P, (∃ j < i, q = fQ (qc j)) ∨ (∃ j < i, q = fA (qc j) (bitc (α j)))) →
    Avoid P (gameTree x d i α) := by
  have hQ : ∀ (i : ℕ) (α : ℕ → Bool) (P : List Fact),
      (∀ q ∈ P, (∃ j < i, q = fQ (qc j)) ∨ (∃ j < i, q = fA (qc j) (bitc (α j)))) →
      fQ (qc i) ∉ P := by
    intro i α P hP hmem
    rcases hP _ hmem with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
    · simp only [fQ, Fact.mk.injEq, List.cons.injEq, qc_inj] at he; omega
    · simp [fQ, fA] at he
  have hother : ∀ (i : ℕ) (α : ℕ → Bool) (P : List Fact),
      (∀ q ∈ P, (∃ j < i, q = fQ (qc j)) ∨ (∃ j < i, q = fA (qc j) (bitc (α j)))) →
      ∀ a : Fact, 3 ≤ a.pred → a ∉ P := by
    intro i α P hP a ha hmem
    rcases hP _ hmem with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp [fQ, fA] at ha
  -- the A-node and its context
  have hA : ∀ (i : ℕ) (α : ℕ → Bool) (P : List Fact) (b : Bool),
      (∀ q ∈ P, (∃ j < i, q = fQ (qc j)) ∨ (∃ j < i, q = fA (qc j) (bitc (α j)))) →
      fA (qc i) (bitc b) ∉ fQ (qc i) :: P ∧
      ∀ q ∈ fA (qc i) (bitc b) :: fQ (qc i) :: P, (∃ j < i + 1, q = fQ (qc j)) ∨
        (∃ j < i + 1, q = fA (qc j) (bitc (Function.update α i b j))) := by
    intro i α P b hP
    constructor
    · intro hmem
      rcases List.mem_cons.1 hmem with h | hmem
      · simp [fQ, fA] at h
      · rcases hP _ hmem with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
        · simp [fQ, fA] at he
        · simp only [fA, Fact.mk.injEq, List.cons.injEq, qc_inj] at he; omega
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inr ⟨i, by omega, by simp⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl ⟨i, by omega, rfl⟩
      rcases hP q hq with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
      · exact Or.inl ⟨j, by omega, he⟩
      · exact Or.inr ⟨j, by omega, by rw [Function.update_of_ne (by omega)]; exact he⟩
  intro d
  induction d with
  | zero =>
    intro i α P hP
    simp only [gameTree]
    refine Avoid.of_children (hQ i α P hP) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨avoid_leaf ?_, ?_⟩
    · intro hmem
      rcases List.mem_cons.1 hmem with h | hmem
      · simp [fQ, fEx] at h
      · exact hother i α P hP _ (by simp [fEx]) hmem
    obtain ⟨hA1, hA2⟩ := hA i α P false hP
    refine Avoid.of_children hA1 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨avoid_leaf ?_, ?_⟩
    · intro hmem
      rcases hA2 _ hmem with ⟨j, -, he⟩ | ⟨j, -, he⟩ <;> simp [fQ, fA, fLs] at he
    · apply chain_avoid
      intro q hq
      rcases hA2 q hq with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
  | succ d ih =>
    intro i α P hP
    simp only [gameTree]
    have hsub : ∀ b, Avoid (fQ (qc i) :: P) (aNode (gameTree x d (i + 1)
        (Function.update α i b)) i b) := by
      intro b
      obtain ⟨hA1, hA2⟩ := hA i α P b hP
      refine Avoid.of_children hA1 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨avoid_leaf ?_, ih (i + 1) _ _ hA2⟩
      intro hmem
      rcases hA2 _ hmem with ⟨j, -, he⟩ | ⟨j, -, he⟩ <;> simp [fQ, fA, fNx] at he
    have hleaf : ∀ a : Fact, 3 ≤ a.pred → a ∉ fQ (qc i) :: P := by
      intro a ha hmem
      rcases List.mem_cons.1 hmem with rfl | hmem
      · simp [fQ] at ha
      · exact hother i α P hP a ha hmem
    split_ifs
    · refine Avoid.of_children (hQ i α P hP) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨avoid_leaf (hleaf _ (by simp [fEx])), hsub _⟩
    · refine Avoid.of_children (hQ i α P hP) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨avoid_leaf (hleaf _ (by simp [fUn])), hsub _, hsub _⟩

/-! ### Counting leaves -/

/-- The leaves of a check chain. -/
def chainLeaves : List (Option (Literal ℕ)) → ℕ → List Fact
  | [], t => [fFn (cc t)]
  | some l :: rest, t => litF x l t :: litF x l t :: chainLeaves rest (t + 1)
  | none :: rest, t => fEn (cc t) (cc (t + 1)) :: chainLeaves rest (t + 1)

theorem leaves_chainTree (α : ℕ → Bool) : ∀ (L : List (Option (Literal ℕ))) (t : ℕ) (f : Bool),
    (chainTree x α L t f).leaves = chainLeaves x L t
  | [], t, f => by simp [chainTree, chainLeaves, PTree.leaves_cons, PTree.leavesList]
  | some l :: rest, t, f => by
    simp [chainTree, chainLeaves, PTree.leaves_cons, PTree.leavesList,
      leaves_chainTree α rest (t + 1)]
  | none :: rest, t, f => by
    simp [chainTree, chainLeaves, PTree.leaves_cons, PTree.leavesList,
      leaves_chainTree α rest (t + 1)]

theorem head_of_mem_chainLeaves : ∀ (L : List (Option (Literal ℕ))) (t : ℕ) (F : Fact),
    F ∈ chainLeaves x L t → 7 ≤ F.pred ∧ ∃ t', t ≤ t' ∧ F.args.head? = some (cc t')
  | [], t, F, h => by
    simp only [chainLeaves, List.mem_singleton] at h; subst h
    exact ⟨by simp [fFn], t, le_rfl, rfl⟩
  | some l :: rest, t, F, h => by
    simp only [chainLeaves, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨by simp [litF, fLt], t, le_rfl, rfl⟩
    · exact ⟨by simp [litF, fLt], t, le_rfl, rfl⟩
    · obtain ⟨h1, t', ht', h2⟩ := head_of_mem_chainLeaves rest (t + 1) F h
      exact ⟨h1, t', by omega, h2⟩
  | none :: rest, t, F, h => by
    simp only [chainLeaves, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨by simp [fEn], t, le_rfl, rfl⟩
    · obtain ⟨h1, t', ht', h2⟩ := head_of_mem_chainLeaves rest (t + 1) F h
      exact ⟨h1, t', by omega, h2⟩

theorem count_chainLeaves_skip : ∀ (L : List (Option (Literal ℕ))) (t s : ℕ) (F : Fact),
    F.args.head? = some (cc s) → t ≤ s → s - t ≤ L.length →
    (chainLeaves x L t).count F = (chainLeaves x (L.drop (s - t)) s).count F
  | [], t, s, F, hF, hts, hL => by
    obtain rfl : t = s := by simp at hL; omega
    simp
  | e :: rest, t, s, F, hF, hts, hL => by
    rcases Nat.lt_or_eq_of_le hts with hlt | rfl
    · have ih := count_chainLeaves_skip rest (t + 1) s F hF (by omega) (by simp at hL; omega)
      rw [show s - t = (s - (t + 1)) + 1 by omega, List.drop_succ_cons, ← ih]
      have hne : ∀ G : Fact, G.args.head? = some (cc t) → G ≠ F := by
        intro G hG hGF; subst hGF; rw [hF] at hG; simp [cc_inj] at hG; omega
      rcases e with _ | l <;> simp only [chainLeaves, List.count_cons, beq_iff_eq]
      · rw [if_neg (hne _ rfl)]; simp
      · rw [if_neg (hne _ rfl)]; simp
    · simp

theorem count_chainLeaves_zero (L : List (Option (Literal ℕ))) (t : ℕ) (F : Fact) (s : ℕ)
    (hF : F.args.head? = some (cc s)) (hs : s < t) : (chainLeaves x L t).count F = 0 := by
  apply List.count_eq_zero.2
  intro h
  obtain ⟨-, t', ht', h2⟩ := head_of_mem_chainLeaves x L t F h
  rw [hF] at h2; simp [cc_inj] at h2; omega

theorem count_chainLeaves_pred (L : List (Option (Literal ℕ))) (t : ℕ) (F : Fact)
    (hF : F.pred < 7) : (chainLeaves x L t).count F = 0 := by
  apply List.count_eq_zero.2
  intro h
  have := (head_of_mem_chainLeaves x L t F h).1
  omega

theorem count_lit {t k : ℕ} {l : Literal ℕ} (ht : (items x.2)[t]? = some (some l))
    (hk : lastIdx (qs x.1) l.1 = some k) :
    (chainLeaves x (items x.2) 0).count (fLt (cc t) (qc k) (cc (t + 1)) (bitc !l.2) (bitc l.2))
      = 2 := by
  have htl := lt_of_getElem? ht
  rw [count_chainLeaves_skip x _ 0 t _ rfl (by omega) (by omega), Nat.sub_zero,
    drop_of_getElem? ht]
  have hkOf : kOf x l = k := by simp [kOf, hk]
  simp only [chainLeaves, litF, hkOf, List.count_cons_self]
  rw [count_chainLeaves_zero x _ (t + 1) _ t rfl (by omega)]

theorem count_en {t : ℕ} (ht : (items x.2)[t]? = some none) :
    (chainLeaves x (items x.2) 0).count (fEn (cc t) (cc (t + 1))) = 1 := by
  have htl := lt_of_getElem? ht
  rw [count_chainLeaves_skip x _ 0 t _ rfl (by omega) (by omega), Nat.sub_zero,
    drop_of_getElem? ht]
  simp only [chainLeaves, List.count_cons_self]
  rw [count_chainLeaves_zero x _ (t + 1) _ t rfl (by omega)]

theorem count_fn : (chainLeaves x (items x.2) 0).count (fFn (cc (items x.2).length)) = 1 := by
  rw [count_chainLeaves_skip x _ 0 _ _ rfl (by omega) (by omega), Nat.sub_zero,
    List.drop_length]
  simp [chainLeaves]

/-- The number of leaves labeled `F` in a verifying tree. -/
def Gc : ℕ → ℕ → Fact → ℕ
  | 0, i, F => [fEx (qc i)].count F + [fLs (qc i) (cc 0)].count F +
      (chainLeaves x (items x.2) 0).count F
  | d + 1, i, F =>
    if i % 2 = 0 then [fEx (qc i)].count F + ([fNx (qc i) (qc (i + 1))].count F + Gc d (i + 1) F)
    else [fUn (qc i)].count F + 2 * ([fNx (qc i) (qc (i + 1))].count F + Gc d (i + 1) F)

theorem count_single (G F : Fact) : [G].count F = if G = F then 1 else 0 := by
  simp [List.count_singleton']

theorem count_gameTree : ∀ (d i : ℕ) (α : ℕ → Bool) (F : Fact),
    (gameTree x d i α).leaves.count F = Gc x d i F
  | 0, i, α, F => by
    simp only [gameTree, Gc, PTree.leaves_cons, PTree.leaves_nil, PTree.leavesList_cons,
      PTree.leavesList_nil, leaves_chainTree, List.append_nil, List.count_append]
    omega
  | d + 1, i, α, F => by
    simp only [gameTree, Gc]
    split_ifs
    · simp only [aNode, PTree.leaves_cons, PTree.leaves_nil, PTree.leavesList_cons,
        PTree.leavesList_nil, List.append_nil, List.count_append, count_gameTree d (i + 1)]
    · simp only [aNode, PTree.leaves_cons, PTree.leaves_nil, PTree.leavesList_cons,
        PTree.leavesList_nil, List.append_nil, List.count_append, count_gameTree d (i + 1)]
      omega

/-- The fact `ExV` or `UnV` of position `j`. -/
def qF (j : ℕ) : Fact := if j % 2 = 0 then fEx (qc j) else fUn (qc j)

theorem Gc_q : ∀ (d i j : ℕ), i + d = 2 * x.1.length → j ≤ 2 * x.1.length →
    Gc x d i (qF j) = if j < i then 0 else 2 ^ (j / 2 - i / 2)
  | 0, i, j, hid, hj => by
    have hLs : (fLs (qc i) (cc 0) = qF j) = False := by
      unfold qF; split_ifs <;> simp [fLs, fEx, fUn]
    have hEx : (fEx (qc i) = qF j) ↔ j = i := by
      unfold qF; split_ifs with h <;> simp [fEx, fUn, qc_inj, eq_comm] <;> omega
    simp only [Gc, count_single, hLs, if_false, Nat.add_zero,
      count_chainLeaves_pred x _ _ (qF j) (by unfold qF; split_ifs <;> simp [fEx, fUn])]
    rcases lt_or_eq_of_le (show j ≤ i by omega) with h | rfl
    · rw [if_neg (by rw [hEx]; omega), if_pos h]
    · rw [if_pos (hEx.2 rfl), if_neg (by omega)]; simp
  | d + 1, i, j, hid, hj => by
    have ih := Gc_q d (i + 1) j (by omega) hj
    have hNx : (fNx (qc i) (qc (i + 1)) = qF j) = False := by
      unfold qF; split_ifs <;> simp [fNx, fEx, fUn]
    simp only [Gc, count_single, ih, hNx, if_false, Nat.zero_add]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have hEx : (fEx (qc i) = qF j) ↔ j = i := by
        unfold qF; split_ifs with h <;> simp [fEx, fUn, qc_inj, eq_comm] <;> omega
      rw [if_pos hi]
      rcases lt_trichotomy j i with h | rfl | h
      · rw [if_neg (by rw [hEx]; omega), if_pos (by omega), if_pos h]
      · rw [if_pos (hEx.2 rfl), if_pos (by omega), if_neg (by omega)]; simp
      · rw [if_neg (by rw [hEx]; omega), if_neg (by omega), if_neg (by omega),
          show (i + 1) / 2 = i / 2 by omega]
        simp
    · have hUn : (fUn (qc i) = qF j) ↔ j = i := by
        unfold qF; split_ifs with h <;> simp [fEx, fUn, qc_inj, eq_comm] <;> omega
      rw [if_neg (by omega)]
      rcases lt_trichotomy j i with h | rfl | h
      · rw [if_neg (by rw [hUn]; omega), if_pos (by omega), if_pos h]
      · rw [if_pos (hUn.2 rfl), if_pos (by omega), if_neg (by omega)]; simp
      · rw [if_neg (by rw [hUn]; omega), if_neg (by omega), if_neg (by omega),
          show j / 2 - i / 2 = (j / 2 - (i + 1) / 2) + 1 by omega, pow_succ]
        ring

theorem Gc_n : ∀ (d i j : ℕ), i + d = 2 * x.1.length → j < 2 * x.1.length →
    Gc x d i (fNx (qc j) (qc (j + 1))) = if j < i then 0 else 2 ^ ((j + 1) / 2 - i / 2)
  | 0, i, j, hid, hj => by
    simp only [Gc, count_single, count_chainLeaves_pred x _ _ _ (by simp [fNx] : (fNx (qc j)
      (qc (j + 1))).pred < 7)]
    rw [if_neg (by simp [fEx, fNx]), if_neg (by simp [fLs, fNx]), if_pos (by omega)]
  | d + 1, i, j, hid, hj => by
    have ih := Gc_n d (i + 1) j (by omega) hj
    have hNx : (fNx (qc i) (qc (i + 1)) = fNx (qc j) (qc (j + 1))) ↔ j = i := by
      simp [fNx, qc_inj, eq_comm]
    have hE : (fEx (qc i) = fNx (qc j) (qc (j + 1))) = False := by simp [fEx, fNx]
    have hU : (fUn (qc i) = fNx (qc j) (qc (j + 1))) = False := by simp [fUn, fNx]
    simp only [Gc, count_single, ih, hE, hU, if_false, Nat.zero_add]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · rw [if_pos hi]
      rcases lt_trichotomy j i with h | rfl | h
      · rw [if_neg (by rw [hNx]; omega), if_pos (by omega), if_pos h]
      · rw [if_pos (hNx.2 rfl), if_pos (by omega), if_neg (by omega),
          show (j + 1) / 2 - j / 2 = 0 by omega]
        simp
      · rw [if_neg (by rw [hNx]; omega), if_neg (by omega), if_neg (by omega),
          show (i + 1) / 2 = i / 2 by omega]
        simp
    · rw [if_neg (by omega)]
      rcases lt_trichotomy j i with h | rfl | h
      · rw [if_neg (by rw [hNx]; omega), if_pos (by omega), if_pos h]
      · rw [if_pos (hNx.2 rfl), if_pos (by omega), if_neg (by omega),
          show (j + 1) / 2 - j / 2 = 1 by omega]
        simp
      · rw [if_neg (by rw [hNx]; omega), if_neg (by omega), if_neg (by omega),
          show (j + 1) / 2 - i / 2 = ((j + 1) / 2 - (i + 1) / 2) + 1 by omega, pow_succ]
        ring

theorem Gc_chain (F : Fact) (hF : 6 ≤ F.pred) : ∀ (d i : ℕ), i + d = 2 * x.1.length →
    Gc x d i F = 2 ^ (x.1.length - i / 2) *
      ((if F = fLs (qc (2 * x.1.length)) (cc 0) then 1 else 0) +
        (chainLeaves x (items x.2) 0).count F)
  | 0, i, hid => by
    obtain rfl : i = 2 * x.1.length := by omega
    have h1 : (fEx (qc (2 * x.1.length)) = F) = False :=
      eq_false (by intro h; subst h; simp [fEx] at hF)
    simp only [Gc, count_single, h1, if_false, Nat.zero_add]
    rw [show x.1.length - 2 * x.1.length / 2 = 0 by omega, pow_zero, one_mul]
    by_cases h : F = fLs (qc (2 * x.1.length)) (cc 0)
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  | d + 1, i, hid => by
    have ih := Gc_chain F hF d (i + 1) (by omega)
    have h1 : (fEx (qc i) = F) = False := eq_false (by intro h; subst h; simp [fEx] at hF)
    have h2 : (fUn (qc i) = F) = False := eq_false (by intro h; subst h; simp [fUn] at hF)
    have h3 : (fNx (qc i) (qc (i + 1)) = F) = False :=
      eq_false (by intro h; subst h; simp [fNx] at hF)
    simp only [Gc, count_single, ih, h1, h2, h3, if_false, Nat.zero_add]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · rw [if_pos hi, show (i + 1) / 2 = i / 2 by omega]
    · rw [if_neg (by omega), show x.1.length - i / 2 = (x.1.length - (i + 1) / 2) + 1 by omega,
        pow_succ]
      ring

theorem pos_of_pairs {p : Fact × ℕ} (h : p ∈ pairs x) : 0 < p.2 := by
  simp only [pairs, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    List.mem_filterMap] at h
  rcases h with ((((⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) | rfl) | ⟨⟨it, t⟩, -, hch⟩) | rfl)
  · simp [qPair]
  · simp [nPair]
  · simp
  · simp only [chainPair] at hch
    rcases it with _ | l
    · simp only [Option.some.injEq] at hch; subst hch; simp
    · rcases hk : lastIdx (qs x.1) l.1 with _ | k
      · simp [hk] at hch
      · simp only [hk, Option.map_some, Option.some.injEq] at hch; subst hch; simp
  · simp

theorem count_pairs (α : ℕ → Bool) {p : Fact × ℕ} (h : p ∈ pairs x) :
    (gameTree x (2 * x.1.length) 0 α).leaves.count p.1 = p.2 := by
  rw [count_gameTree]
  simp only [pairs, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    List.mem_filterMap] at h
  rcases h with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl) | ⟨⟨it, t⟩, hmem, hch⟩) | rfl)
  · have := Gc_q x (2 * x.1.length) 0 k (by omega) (by omega)
    simp only [qPair]
    unfold qF at this
    rw [this]; simp
  · have := Gc_n x (2 * x.1.length) 0 k (by omega) hk
    simp only [nPair]
    rw [this]; simp
  · rw [Gc_chain x _ (by simp [fLs]) _ 0 (by omega), if_pos rfl,
      count_chainLeaves_pred x _ _ _ (by simp [fLs])]
    simp
  · rw [List.mem_zipIdx_iff_getElem?] at hmem
    simp only [chainPair] at hch
    rcases it with _ | l
    · simp only [Option.some.injEq] at hch; subst hch
      rw [Gc_chain x _ (by simp [fEn]) _ 0 (by omega), if_neg (by simp [fEn, fLs]),
        count_en x hmem]
      simp
    · rcases hk : lastIdx (qs x.1) l.1 with _ | k
      · simp [hk] at hch
      · simp only [hk, Option.map_some, Option.some.injEq] at hch; subst hch
        rw [Gc_chain x _ (by simp [fLt]) _ 0 (by omega), if_neg (by simp [fLt, fLs]),
          count_lit x hmem hk]
        simp [pow_succ]
  · rw [Gc_chain x _ (by simp [fFn]) _ 0 (by omega), if_neg (by simp [fFn, fLs]), count_fn]
    simp

/-- **Completeness of the reduction.** -/
theorem complete (h : x ∈ TQBFCNF) : IsYes query (red x) := by
  have hsv := (mem_TQBFCNF_iff_sv x (fun _ => false)).1 h
  have hb : AllBound x := by
    have := (sv_iff x x.1.length 0 (by omega) (fun _ => false)).1 (by simpa using hsv)
    exact this.1
  set T := gameTree x (2 * x.1.length) 0 (fun _ => false) with hTdef
  have hT : Valid x T := game_valid x hb _ 0 _ (by omega) hsv
  have hcount : ∀ p ∈ pairs x, T.leaves.count p.1 = p.2 := fun p hp => count_pairs x _ hp
  have hbag : ∀ p, p ∈ (red x).bag ↔ p ∈ pairs x := by simp [red]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, T, hT, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hbase := inBase_of_db x hf
    refine ⟨⟨⟨_, hbase.1⟩, ?_⟩, hbase.1⟩
    rintro ⟨σ, hσ, hpred⟩
    have := db_pred x hf
    rcases rule_cases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15] at hpred <;> omega
  · exact hasArity_of (σ := r1) (by simp [rules]) (a := ⟨0, [0]⟩) (by simp [Rule.atoms, r1])
  · intro c hc
    simp only [red, List.mem_singleton] at hc
    subst hc
    exact dom_qc x (by omega)
  · intro p hp
    rw [hbag] at hp
    exact ⟨mem_db_of_pairs x (c := p.2) hp, pos_of_pairs x hp⟩
  · intro p hp q hq hpq
    rw [hbag] at hp hq
    rw [← hcount p hp, ← hcount q hq, hpq]
  · rw [hTdef, label_gameTree]; rfl
  · exact avoid_nil_iff.1 (game_avoid x _ 0 _ [] (by simp))
  · intro f
    constructor
    · intro hf
      have hD := hT.leaves_mem f hf
      rw [mem_db] at hD
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hD
      exact ⟨p.2, (hbag _).2 hp⟩
    · rintro ⟨k, hk⟩
      rw [hbag] at hk
      have h1 := hcount _ hk
      have h2 := pos_of_pairs x hk
      simp only at h1 h2
      exact List.count_pos_iff.1 (by omega)
  · intro p hp
    rw [hbag] at hp
    exact hcount p hp

end Hard
