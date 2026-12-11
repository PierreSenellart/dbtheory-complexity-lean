import Problem

/-!
# Strong minimality of the query `δ` of Proposition 3.3 / 3.10

For NFAs `K` and `L₀, …, L_{p-1}`, the Boolean CRPQ
`δ() = x' —K→ y' ∧ ⋀ⱼ x —Lⱼ→ y` (variables `x' = 0`, `y' = 1`, `x = 2`, `y = 3`)
is strongly minimal iff some word of `K` has no factor lying in every `Lⱼ`,
provided that the words of `K` are of the form `# u #` (with no `#` and no `@ᵢ` inside `u`),
no `Lⱼ` contains the empty word, and `[@ᵢ] ∈ Lⱼ ↔ i = j`.
This is the argument of the proof of Proposition 3.10 of the paper.
-/

open Problem

namespace Proof

/-- The default NFA (empty language). -/
def nfa0 : NFAData := ⟨[], [], []⟩

/-- The `j`-th NFA of a list, with a default. -/
def LsAt (Ls : List NFAData) (j : ℕ) : NFAData := Ls.getD j nfa0

/-- The query `δ`. -/
def deltaQ (K : NFAData) (Ls : List NFAData) : CRPQData :=
  ⟨[], ⟨0, K, 1⟩ :: Ls.map (fun L => ⟨2, L, 3⟩)⟩

def srcOf (j : ℕ) : ℕ := if j = 0 then 0 else 2
def tgtOf (j : ℕ) : ℕ := if j = 0 then 1 else 3

/-- The hypotheses on the languages. -/
structure Hyps (K : NFAData) (Ls : List NFAData) (hash : ℕ) (atL : ℕ → ℕ) : Prop where
  ne : Ls ≠ []
  kshape : ∀ w ∈ K.lang, ∃ u, w = hash :: (u ++ [hash]) ∧ ∀ a ∈ u, a ≠ hash ∧ ∀ i, a ≠ atL i
  hat : ∀ i, hash ≠ atL i
  lne : ∀ j < Ls.length, [] ∉ (LsAt Ls j).lang
  latt : ∀ i j, j < Ls.length → ([atL i] ∈ (LsAt Ls j).lang ↔ i = j)

section Basic

variable {K : NFAData} {Ls : List NFAData}

@[simp] lemma deltaQ_length : (deltaQ K Ls).atoms.length = Ls.length + 1 := by
  simp [deltaQ]

lemma deltaQ_get (j : Fin (deltaQ K Ls).atoms.length) :
    (deltaQ K Ls).atoms.get j =
      ⟨srcOf j.val, if j.val = 0 then K else LsAt Ls (j.val - 1), tgtOf j.val⟩ := by
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero => simp [deltaQ, srcOf, tgtOf]
  | succ j =>
    simp only [deltaQ_length] at hj
    simp [deltaQ, srcOf, tgtOf, LsAt, List.getElem?_eq_getElem (by omega : j < Ls.length)]

lemma mem_vars_deltaQ (hne : Ls ≠ []) (v : ℕ) : v ∈ (deltaQ K Ls).vars ↔ v ≤ 3 := by
  obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil Ls hne
  simp only [CRPQData.vars, deltaQ, List.not_mem_nil, List.mem_cons, List.mem_map,
    Set.mem_ofPred_eq, false_or]
  constructor
  · rintro ⟨e, he, h⟩
    rcases he with rfl | ⟨L', _, rfl⟩ <;> simp at h <;> omega
  · intro hv
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl
    · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨_, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨_, Or.inr ⟨L, hL, rfl⟩, Or.inl rfl⟩
    · exact ⟨_, Or.inr ⟨L, hL, rfl⟩, Or.inr rfl⟩

lemma numAtoms_deltaQ : (⟨[deltaQ K Ls]⟩ : UCRPQData).numAtoms = Ls.length + 1 := by
  simp [UCRPQData.numAtoms, CRPQData.numAtoms]

/-- `EqvGen` of a relation with no instances is equality. -/
lemma eqvGen_empty {α : Type*} {r : α → α → Prop} (hr : ∀ a b, ¬ r a b) {a b : α}
    (h : Relation.EqvGen r a b) : a = b := by
  induction h with
  | rel x y hxy => exact absurd hxy (hr x y)
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- A set closed under a relation (in both directions) is closed under its `EqvGen`. -/
lemma eqvGen_closed {α : Type*} {r : α → α → Prop} (S : Set α)
    (hS : ∀ a b, r a b → (a ∈ S ↔ b ∈ S)) {a b : α} (h : Relation.EqvGen r a b) :
    a ∈ S ↔ b ∈ S := by
  induction h with
  | rel x y hxy => exact hS x y hxy
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end Basic

/-! ## Decoded expansions -/

/-- The data of an expansion of `δ`, indexed by natural numbers. -/
structure ExpD (K : NFAData) (Ls : List NFAData) (ξ : CQ) (W : ℕ → List ℕ) (g : ℕ → ℕ)
    (P : ℕ → ℕ → ℕ) : Prop where
  wlang0 : W 0 ∈ K.lang
  wlang : ∀ j < Ls.length, W (j + 1) ∈ (LsAt Ls j).lang
  p0 : ∀ j ≤ Ls.length, P j 0 = g (srcOf j)
  pend : ∀ j ≤ Ls.length, P j (W j).length = g (tgtOf j)
  inter : ∀ j ≤ Ls.length, ∀ i, 0 < i → i < (W j).length → ∀ v ≤ 3, P j i ≠ g v
  inj : ∀ j i j' i', j ≤ Ls.length → j' ≤ Ls.length → 0 < i → i < (W j).length → 0 < i' →
    i' < (W j').length → P j i = P j' i' → j = j' ∧ i = i'
  ginj : ∀ u ≤ 3, ∀ v ≤ 3, g u = g v → u = v
  out : ξ.out = []
  atoms : ∀ e, e ∈ ξ.atoms ↔ ∃ j ≤ Ls.length, ∃ i < (W j).length, e = (P j i, (W j).getD i 0, P j (i + 1))

section Decode

variable {K : NFAData} {Ls : List NFAData} {hash : ℕ} {atL : ℕ → ℕ}

lemma K_ne_nil (h : Hyps K Ls hash atL) {w : List ℕ} (hw : w ∈ K.lang) : w ≠ [] := by
  obtain ⟨u, rfl, _⟩ := h.kshape w hw
  simp

lemma exists_expD (h : Hyps K Ls hash atL) {ξ : CQ} (hξ : IsExpansionOfCRPQ (deltaQ K Ls) ξ) :
    ∃ W g P, ExpD K Ls ξ W g P := by
  obtain ⟨w, g, p, hw, hp, hint, hinj, hg, hout, hat⟩ := hξ
  have hN : (deltaQ K Ls).atoms.length = Ls.length + 1 := deltaQ_length
  let W : ℕ → List ℕ := fun j => if hj : j < (deltaQ K Ls).atoms.length then w ⟨j, hj⟩ else []
  let P : ℕ → ℕ → ℕ := fun j => if hj : j < (deltaQ K Ls).atoms.length then p ⟨j, hj⟩ else fun _ => 0
  have hW : ∀ j : Fin (deltaQ K Ls).atoms.length, W j.val = w j := fun j => by
    simp only [W, j.isLt, ↓reduceDIte]
  have hP : ∀ j : Fin (deltaQ K Ls).atoms.length, P j.val = p j := fun j => by
    simp only [P, j.isLt, ↓reduceDIte]
  have hlang : ∀ j : Fin (deltaQ K Ls).atoms.length,
      w j ∈ (if j.val = 0 then K else LsAt Ls (j.val - 1)).lang := fun j => by
    have := hw j; rw [deltaQ_get] at this; exact this
  -- all words are nonempty
  have hne : ∀ j : Fin (deltaQ K Ls).atoms.length, w j ≠ [] := fun j => by
    have hl := hlang j
    split_ifs at hl with h0
    · exact K_ne_nil h hl
    · intro he; rw [he] at hl
      exact h.lne (j.val - 1) (by have := j.isLt; simp only [deltaQ_length] at this; omega) hl
  have hvars := mem_vars_deltaQ (K := K) h.ne
  have hW' : ∀ j (hj : j < (deltaQ K Ls).atoms.length), W j = w ⟨j, hj⟩ := fun j hj => hW ⟨j, hj⟩
  have hP' : ∀ j (hj : j < (deltaQ K Ls).atoms.length), P j = p ⟨j, hj⟩ := fun j hj => hP ⟨j, hj⟩
  have hlt : ∀ j ≤ Ls.length, j < (deltaQ K Ls).atoms.length := fun j hj => by
    rw [deltaQ_length]; omega
  refine ⟨W, g, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hlang ⟨0, hlt 0 (Nat.zero_le _)⟩
    rw [hW' 0 (hlt 0 (Nat.zero_le _))]; simpa using this
  · intro j hj
    have := hlang ⟨j + 1, hlt (j + 1) hj⟩
    rw [hW' _ (hlt (j + 1) hj)]; simpa using this
  · intro j hj
    have := (hp ⟨j, hlt j hj⟩).1
    rw [deltaQ_get] at this
    rw [hP' _ (hlt j hj)]; simpa using this
  · intro j hj
    have := (hp ⟨j, hlt j hj⟩).2
    rw [deltaQ_get] at this
    rw [hP' _ (hlt j hj), hW' _ (hlt j hj)]; simpa using this
  · intro j hj i hi0 hi v hv
    rw [hW' _ (hlt j hj)] at hi
    have := hint ⟨j, hlt j hj⟩ i hi0 hi v ((hvars v).mpr hv)
    rw [hP' _ (hlt j hj)]; exact this
  · intro j i j' i' hj hj' hi0 hi hi0' hi' heq
    rw [hW' _ (hlt j hj)] at hi
    rw [hW' _ (hlt j' hj')] at hi'
    rw [hP' _ (hlt j hj), hP' _ (hlt j' hj')] at heq
    have := hinj ⟨j, hlt j hj⟩ i ⟨j', hlt j' hj'⟩ i' hi0 hi hi0' hi' heq
    simpa using this
  · intro u hu v hv huv
    have := ((hg u ((hvars u).mpr hu) v ((hvars v).mpr hv)).mp huv)
    exact eqvGen_empty (fun a b ⟨j, hj, _⟩ => hne j hj) this
  · simp [hout, deltaQ]
  · intro e
    have : e ∈ (ξ.atoms : Set (ℕ × ℕ × ℕ)) ↔ _ := Iff.of_eq (congrArg (e ∈ ·) hat)
    rw [Finset.mem_coe] at this
    rw [this]
    constructor
    · rintro ⟨j, i, hi, rfl⟩
      refine ⟨j.val, by have := j.isLt; simp only [deltaQ_length] at this; omega, i,
        by rw [hW]; exact hi, ?_⟩
      rw [hP, hW, List.getD_eq_getElem _ _ hi]
    · rintro ⟨j, hj, i, hi, rfl⟩
      rw [hW' _ (hlt j hj)] at hi ⊢
      refine ⟨⟨j, hlt j hj⟩, i, hi, ?_⟩
      rw [hP' _ (hlt j hj), List.getD_eq_getElem _ _ hi]

lemma ExpD.ne_nil (h : Hyps K Ls hash atL) {ξ W g P} (hd : ExpD K Ls ξ W g P) :
    ∀ j ≤ Ls.length, W j ≠ [] := by
  intro j hj
  cases j with
  | zero => exact K_ne_nil h hd.wlang0
  | succ j => intro he; have := hd.wlang j (by omega); rw [he] at this; exact h.lne j (by omega) this

lemma ExpD.mem (hd : ExpD K Ls ξ W g P) {j i : ℕ} (hj : j ≤ Ls.length) (hi : i < (W j).length) :
    (P j i, (W j)[i], P j (i + 1)) ∈ ξ.atoms := by
  rw [hd.atoms]
  exact ⟨j, hj, i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩

end Decode

/-! ## Walks -/

/-- `n` is a walk in `c` labelled by `v`. -/
def IsWalk (c : CQ) (n : ℕ → ℕ) (v : List ℕ) : Prop :=
  ∀ i (h : i < v.length), (n i, v[i], n (i + 1)) ∈ c.atoms

lemma IsWalk.hom {f : ℕ → ℕ} {c d : CQ} {n : ℕ → ℕ} {v : List ℕ} (hf : IsHom f c d)
    (hw : IsWalk c n v) : IsWalk d (f ∘ n) v :=
  fun i h => hf.1 _ (hw i h)

section Rank

variable {K : NFAData} {Ls : List NFAData} {hash : ℕ} {atL : ℕ → ℕ}

lemma ExpD.walk {ξ W g P} (hd : ExpD K Ls ξ W g P) {j : ℕ} (hj : j ≤ Ls.length) :
    IsWalk ξ (P j) (W j) := fun _ h => hd.mem hj h

/-- In an expansion of `δ`, a rank increases along every atom; hence walks visit distinct nodes. -/
lemma ExpD.exists_rank {ξ W g P} (hd : ExpD K Ls ξ W g P) :
    ∃ r : ℕ → ℕ, ∀ a l b, (a, l, b) ∈ ξ.atoms → r a < r b := by
  classical
  let B := (Finset.range (Ls.length + 1)).sup (fun j => (W j).length) + 1
  have hB : ∀ j ≤ Ls.length, (W j).length < B := fun j hj => by
    have := Finset.le_sup (f := fun j => (W j).length) (Finset.mem_range.mpr (by omega : j < Ls.length + 1))
    omega
  let r : ℕ → ℕ := fun x => if x = g 1 ∨ x = g 3 then B else
    if h : ∃ i, ∃ j ≤ Ls.length, 0 < i ∧ i < (W j).length ∧ P j i = x then Nat.find h else 0
  have rint : ∀ j ≤ Ls.length, ∀ i, 0 < i → i < (W j).length → r (P j i) = i := by
    intro j hj i hi0 hi
    have h1 : ¬ (P j i = g 1 ∨ P j i = g 3) := by
      rintro (h | h)
      · exact hd.inter j hj i hi0 hi 1 (by omega) h
      · exact hd.inter j hj i hi0 hi 3 (by omega) h
    have hex : ∃ i', ∃ j' ≤ Ls.length, 0 < i' ∧ i' < (W j').length ∧ P j' i' = P j i :=
      ⟨i, j, hj, hi0, hi, rfl⟩
    simp only [r, h1, ite_false, hex, dite_true]
    obtain ⟨j', hj', h0', hl', he'⟩ := Nat.find_spec hex
    exact (hd.inj _ _ _ _ hj' hj h0' hl' hi0 hi he').2
  have rvar : ∀ v, v = 0 ∨ v = 2 → r (g v) = 0 := by
    intro v hv
    have hv3 : v ≤ 3 := by omega
    have h1 : ¬ (g v = g 1 ∨ g v = g 3) := by
      rintro (h | h)
      · have := hd.ginj v hv3 1 (by omega) h; omega
      · have := hd.ginj v hv3 3 (by omega) h; omega
    have hex : ¬ ∃ i, ∃ j ≤ Ls.length, 0 < i ∧ i < (W j).length ∧ P j i = g v := by
      rintro ⟨i, j, hj, hi0, hi, he⟩
      exact hd.inter j hj i hi0 hi v hv3 he
    simp only [r, h1, ite_false, hex, dite_false]
  have rend : ∀ v, v = 1 ∨ v = 3 → r (g v) = B := by
    intro v hv
    simp only [r]
    rw [if_pos (by rcases hv with rfl | rfl <;> simp)]
  refine ⟨r, fun a l b hab => ?_⟩
  obtain ⟨j, hj, i, hi, he⟩ := (hd.atoms _).mp hab
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  have ha : r (P j i) ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hd.p0 j hj, rvar _ (by unfold srcOf; split_ifs <;> simp)]
    · rw [rint j hj i hi0 hi]
  have hb : i < r (P j (i + 1)) := by
    rcases Nat.lt_or_ge (i + 1) (W j).length with h1 | h1
    · rw [rint j hj (i + 1) (by omega) h1]; omega
    · have : i + 1 = (W j).length := by omega
      rw [this, hd.pend j hj, rend _ (by unfold tgtOf; split_ifs <;> simp)]
      have := hB j hj; omega
  omega

lemma walk_rank_inj {c : CQ} {r : ℕ → ℕ} (hr : ∀ a l b, (a, l, b) ∈ c.atoms → r a < r b)
    {n : ℕ → ℕ} {v : List ℕ} (hw : IsWalk c n v) :
    ∀ i i', i ≤ v.length → i' ≤ v.length → n i = n i' → i = i' := by
  have mono : ∀ i i', i < i' → i' ≤ v.length → r (n i) < r (n i') := by
    intro i i' hii' hi'
    induction i' with
    | zero => omega
    | succ i' ih =>
      have hstep := hr _ _ _ (hw i' (by omega))
      rcases Nat.lt_or_ge i i' with h | h
      · have := ih h (by omega); omega
      · have : i = i' := by omega
        subst this; exact hstep
  intro i i' hi hi' he
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := mono i i' h hi'; rw [he] at this; omega
  · have := mono i' i h hi; rw [he] at this; omega

end Rank

/-! ## Segments of a simple path -/

section Segments

/-- The `i`-th atom of a walk. -/
def edgeOf (n : ℕ → ℕ) (v : List ℕ) (i : ℕ) : ℕ × ℕ × ℕ := (n i, v.getD i 0, n (i + 1))

/-- Interior nodes of a path in `c`, whose other atoms avoid them, are internal; consecutive atoms of
the path are in the same segment. -/
lemma path_chain (c : CQ) (hout : c.out = []) (n : ℕ → ℕ) (v : List ℕ)
    (hinj : ∀ i i', i ≤ v.length → i' ≤ v.length → n i = n i' → i = i')
    (hE : ∀ i < v.length, edgeOf n v i ∈ c.atoms)
    (hother : ∀ e ∈ c.atoms, (∃ i < v.length, e = edgeOf n v i) ∨
      (∀ k, 0 < k → k < v.length → e.1 ≠ n k ∧ e.2.2 ≠ n k)) :
    (∀ k, 0 < k → k < v.length → c.Internal (n k)) ∧
    ∀ i < v.length, Relation.EqvGen c.Consecutive (edgeOf n v 0) (edgeOf n v i) := by
  classical
  have hint : ∀ k, 0 < k → k < v.length → c.Internal (n k) := by
    intro k hk0 hk
    refine ⟨by simp [hout], ?_, ?_⟩
    · rw [CQ.inDeg, Finset.card_eq_one]
      refine ⟨edgeOf n v (k - 1), ?_⟩
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, he2⟩
        rcases hother e he with ⟨i, hi, rfl⟩ | h
        · simp only [edgeOf] at he2
          have := hinj _ _ (by omega) (by omega) he2
          subst this; simp
        · exact absurd he2 (h k hk0 hk).2
      · rintro rfl
        exact ⟨hE _ (by omega), by simp [edgeOf]; congr 1; omega⟩
    · rw [CQ.outDeg, Finset.card_eq_one]
      refine ⟨edgeOf n v k, ?_⟩
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, he2⟩
        rcases hother e he with ⟨i, hi, rfl⟩ | h
        · simp only [edgeOf] at he2
          have := hinj _ _ (by omega) (by omega) he2
          subst this; rfl
        · exact absurd he2 (h k hk0 hk).1
      · rintro rfl
        exact ⟨hE _ hk, rfl⟩
  refine ⟨hint, fun i hi => ?_⟩
  induction i with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih =>
    refine Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ ?_)
    exact ⟨hE _ (by omega), hE _ hi, rfl, hint _ (by omega) hi⟩

/-- A CQ whose atoms form a simple path has a single segment. -/
lemma numSegments_path (c : CQ) (hout : c.out = []) (n : ℕ → ℕ) (v : List ℕ) (hv : v ≠ [])
    (hinj : ∀ i i', i ≤ v.length → i' ≤ v.length → n i = n i' → i = i')
    (hatoms : ∀ e, e ∈ c.atoms ↔ ∃ i < v.length, e = edgeOf n v i) :
    c.numSegments = 1 := by
  have hlen : 0 < v.length := List.length_pos_iff.mpr hv
  obtain ⟨-, hchain⟩ := path_chain c hout n v hinj (fun i hi => (hatoms _).mpr ⟨i, hi, rfl⟩)
    (fun e he => Or.inl ((hatoms e).mp he))
  rw [CQ.numSegments, Set.ncard_eq_one]
  refine ⟨c.segmentOf (edgeOf n v 0), ?_⟩
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (hatoms e).mp he
    ext e'
    simp only [CQ.segmentOf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Relation.EqvGen.trans _ _ _ (hchain i hi) h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hchain i hi)) h2⟩
  · rintro rfl
    exact ⟨_, (hatoms _).mpr ⟨0, hlen, rfl⟩, rfl⟩

end Segments

/-! ## Canonical expansions -/

section Canonical

/-- Node names of the canonical expansion with words `ws`. -/
def canNode (ws : ℕ → List ℕ) (j i : ℕ) : ℕ :=
  if i = 0 then srcOf j else if i = (ws j).length then tgtOf j else 4 + Nat.pair j i

/-- The canonical expansion with words `ws` (for `N` atoms). -/
def canQ (N : ℕ) (ws : ℕ → List ℕ) : CQ where
  out := []
  atoms := (Finset.range N).biUnion fun j => (Finset.range (ws j).length).image
    fun i => (canNode ws j i, (ws j).getD i 0, canNode ws j (i + 1))

lemma mem_canQ {N : ℕ} {ws : ℕ → List ℕ} {e : ℕ × ℕ × ℕ} :
    e ∈ (canQ N ws).atoms ↔ ∃ j < N, ∃ i < (ws j).length,
      e = (canNode ws j i, (ws j).getD i 0, canNode ws j (i + 1)) := by
  simp only [canQ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩; exact ⟨j, hj, i, hi, rfl⟩
  · rintro ⟨j, hj, i, hi, rfl⟩; exact ⟨j, hj, i, hi, rfl⟩

lemma canNode_zero (ws : ℕ → List ℕ) (j : ℕ) : canNode ws j 0 = srcOf j := by simp [canNode]

lemma canNode_len (ws : ℕ → List ℕ) (j : ℕ) (h : ws j ≠ []) :
    canNode ws j (ws j).length = tgtOf j := by
  have : (ws j).length ≠ 0 := by simpa using h
  simp [canNode, this]

lemma canNode_mid (ws : ℕ → List ℕ) (j i : ℕ) (h0 : 0 < i) (h : i < (ws j).length) :
    canNode ws j i = 4 + Nat.pair j i := by
  simp [canNode, show i ≠ 0 by omega, show i ≠ (ws j).length by omega]

variable {K : NFAData} {Ls : List NFAData} {hash : ℕ} {atL : ℕ → ℕ}

lemma canQ_isExp (h : Hyps K Ls hash atL) (ws : ℕ → List ℕ) (h0 : ws 0 ∈ K.lang)
    (hl : ∀ j < Ls.length, ws (j + 1) ∈ (LsAt Ls j).lang) :
    IsExpansionOfCRPQ (deltaQ K Ls) (canQ (Ls.length + 1) ws) := by
  have hne : ∀ j ≤ Ls.length, ws j ≠ [] := by
    intro j hj
    cases j with
    | zero => exact K_ne_nil h h0
    | succ j => intro he; have := hl j (by omega); rw [he] at this; exact h.lne j (by omega) this
  have hjlt : ∀ j : Fin (deltaQ K Ls).atoms.length, j.val ≤ Ls.length := fun j => by
    have := j.isLt; simp only [deltaQ_length] at this; omega
  have hvars := mem_vars_deltaQ (K := K) h.ne
  refine ⟨fun j => ws j.val, id, fun j => canNode ws j.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [deltaQ_get]
    split_ifs with hj
    · simp only [hj]; exact h0
    · have := hl (j.val - 1) (by have := hjlt j; omega)
      rwa [show j.val - 1 + 1 = j.val by omega] at this
  · intro j
    rw [deltaQ_get]
    exact ⟨canNode_zero _ _, canNode_len _ _ (hne _ (hjlt j))⟩
  · intro j i hi0 hi v hv
    simp only at hi ⊢
    rw [canNode_mid _ _ _ hi0 hi]
    have := (hvars v).mp hv
    simp only [id]; omega
  · intro j i j' i' hi0 hi hi0' hi' he
    simp only at hi hi' he
    rw [canNode_mid _ _ _ hi0 hi, canNode_mid _ _ _ hi0' hi'] at he
    have he' : Nat.pair j.val i = Nat.pair j'.val i' := by omega
    have := Nat.pair_eq_pair.mp he'
    exact ⟨Fin.ext this.1, this.2⟩
  · intro u _ v _
    simp only [id]
    constructor
    · rintro rfl; exact Relation.EqvGen.refl _
    · intro hg
      exact eqvGen_empty (fun a b ⟨j, hj, _⟩ => hne j.val (hjlt j) hj) hg
  · simp [canQ, deltaQ]
  · ext e
    simp only [Finset.mem_coe, mem_canQ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, i, hi, rfl⟩
      refine ⟨⟨j, by simp; omega⟩, i, hi, ?_⟩
      simp [List.getElem?_eq_getElem hi]
    · rintro ⟨j, i, hi, rfl⟩
      refine ⟨j.val, by have := hjlt j; omega, i, hi, ?_⟩
      simp [List.getElem?_eq_getElem hi]

end Canonical

/-! ## If every word of `K` has a factor in all `Lⱼ`, then `δ` is not strongly minimal -/

section NotSM

variable {K : NFAData} {Ls : List NFAData} {hash : ℕ} {atL : ℕ → ℕ}

lemma isExpansion_single {ξ : CQ} :
    IsExpansion ⟨[deltaQ K Ls]⟩ ξ ↔ IsExpansionOfCRPQ (deltaQ K Ls) ξ := by
  simp [IsExpansion]

theorem not_stronglyMinimal (h : Hyps K Ls hash atL)
    (hc : ∀ w ∈ K.lang, ∃ f, f <:+: w ∧ ∀ j < Ls.length, f ∈ (LsAt Ls j).lang) :
    ¬ StronglyMinimal ⟨[deltaQ K Ls]⟩ := by
  classical
  rintro ⟨ξ, ⟨hexp, hmin⟩, c, hcore, hseg⟩
  rw [isExpansion_single] at hexp
  obtain ⟨W, g, P, hd⟩ := exists_expD h hexp
  obtain ⟨f, ⟨u, v, hwf⟩, hf⟩ := hc (W 0) hd.wlang0
  have hLpos : 0 < Ls.length := List.length_pos_iff.mpr h.ne
  have hfne : f ≠ [] := by
    rintro rfl; exact h.lne 0 hLpos (hf 0 hLpos)
  set s := u.length
  set ℓ := f.length
  have hlenW : (W 0).length = s + ℓ + v.length := by rw [← hwf]; simp [s, ℓ]; omega
  have hgetW : ∀ i < ℓ, f.getD i 0 = (W 0).getD (s + i) 0 := by
    intro i hi
    rw [← hwf, List.append_assoc, List.getD_append_right _ _ _ _ (by simp [s]),
      List.getD_append _ _ _ _ (by simpa [s] using hi)]
    simp [s]
  let ws : ℕ → List ℕ := fun j => if j = 0 then W 0 else f
  have hws0 : ws 0 = W 0 := by simp [ws]
  have hwsj : ∀ j, j ≠ 0 → ws j = f := fun j hj => by simp [ws, hj]
  have hCan : IsExpansionOfCRPQ (deltaQ K Ls) (canQ (Ls.length + 1) ws) := by
    refine canQ_isExp h ws (by rw [hws0]; exact hd.wlang0) fun j hj => ?_
    rw [hwsj _ (by omega)]; exact hf j hj
  let off : ℕ → ℕ := fun j => if j = 0 then 0 else s
  let H : ℕ → ℕ := fun x => if x = 0 then P 0 0 else if x = 1 then P 0 (W 0).length
    else if x = 2 then P 0 s else if x = 3 then P 0 (s + ℓ)
    else if (Nat.unpair (x - 4)).1 = 0 then P 0 (Nat.unpair (x - 4)).2
    else P 0 (s + (Nat.unpair (x - 4)).2)
  have hWne : W 0 ≠ [] := hd.ne_nil h 0 (Nat.zero_le _)
  have hH : ∀ j ≤ Ls.length, ∀ i ≤ (ws j).length, H (canNode ws j i) = P 0 (off j + i) := by
    intro j hj i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [canNode_zero]
      by_cases hj0 : j = 0
      · subst hj0; simp [H, srcOf, off]
      · simp [H, srcOf, off, hj0]
    rcases Nat.lt_or_ge i (ws j).length with hil | hil
    · rw [canNode_mid _ _ _ hi0 hil]
      have hx : H (4 + Nat.pair j i) = if j = 0 then P 0 i else P 0 (s + i) := by
        simp only [H]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp only [show 4 + Nat.pair j i - 4 = Nat.pair j i by omega, Nat.unpair_pair]
      rw [hx]
      by_cases hj0 : j = 0
      · subst hj0; simp [off]
      · simp [hj0, off]
    · have hieq : i = (ws j).length := by omega
      subst hieq
      have hne : ws j ≠ [] := by
        by_cases hj0 : j = 0
        · subst hj0; rw [hws0]; exact hWne
        · rw [hwsj _ hj0]; exact hfne
      rw [canNode_len _ _ hne]
      by_cases hj0 : j = 0
      · subst hj0; simp [H, tgtOf, off, hws0]
      · simp [H, tgtOf, off, hj0, hwsj _ hj0, ℓ]
  -- every atom of the canonical expansion is sent onto an atom of the `K`-path of `ξ`
  have hHat : ∀ e ∈ (canQ (Ls.length + 1) ws).atoms, ∃ i < (W 0).length,
      (H e.1, e.2.1, H e.2.2) = (P 0 i, (W 0).getD i 0, P 0 (i + 1)) := by
    intro e he
    obtain ⟨j, hj, i, hi, rfl⟩ := mem_canQ.mp he
    refine ⟨off j + i, ?_, ?_⟩
    · by_cases hj0 : j = 0
      · subst hj0; simpa [off, hws0] using hi
      · rw [hwsj _ hj0] at hi; simp [off, hj0]; omega
    · simp only
      rw [hH j (by omega) i hi.le, hH j (by omega) (i + 1) hi]
      by_cases hj0 : j = 0
      · subst hj0; simp [off, hws0]
      · rw [hwsj _ hj0] at hi ⊢
        simp only [off, hj0, if_false]
        rw [hgetW i hi]; simp [Nat.add_assoc]
  have hHom : IsHom H (canQ (Ls.length + 1) ws) ξ := by
    refine ⟨fun e he => ?_, by simp [canQ, hd.out]⟩
    obtain ⟨i, hi, he'⟩ := hHat e he
    rw [he']
    rw [hd.atoms]
    exact ⟨0, Nat.zero_le _, i, hi, rfl⟩
  obtain ⟨-, ψ, hψ⟩ := hmin _ (isExpansion_single.mpr hCan) ⟨H, hHom⟩
  obtain ⟨hcout, hcsub, -, α, hα⟩ := hcore.1, hcore.2.1, hcore.2.2.1
  have hcmin := hcore.2.2.2
  have hαξ : ∀ e ∈ ξ.atoms, (α e.1, e.2.1, α e.2.2) ∈ c.atoms := hα.1
  let θ : ℕ → ℕ := α ∘ H ∘ ψ
  let Q : Finset (ℕ × ℕ × ℕ) := (Finset.range (W 0).length).image
    fun i => (α (P 0 i), (W 0).getD i 0, α (P 0 (i + 1)))
  have hQc : Q ⊆ c.atoms := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have hi' : i < (W 0).length := Finset.mem_range.mp hi
    have := hαξ _ (hd.mem (Nat.zero_le _) hi')
    rw [List.getD_eq_getElem _ _ hi']; exact this
  have hθQ : ∀ e ∈ c.atoms, (θ e.1, e.2.1, θ e.2.2) ∈ Q := by
    intro e he
    have h1 := hψ.1 e (hcsub he)
    obtain ⟨i, hi, hi'⟩ := hHat _ h1
    simp only [Prod.mk.injEq] at hi'
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    simp only [θ, Function.comp, hi'.1, hi'.2.2, ← hi'.2.1]
  let c'' : CQ := ⟨[], c.atoms.image fun e => (θ e.1, e.2.1, θ e.2.2)⟩
  have hc''Q : c''.atoms ⊆ Q := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact hθQ e' he'
  have hξout : ξ.out = [] := hd.out
  have hc'' : c.atoms.card ≤ c''.atoms.card := by
    refine hcmin c'' (by simp [c'', hξout]) ((hc''Q.trans hQc).trans hcsub) ⟨⟨id, ?_, ?_⟩, ⟨θ ∘ α, ?_, ?_⟩⟩
    · intro e he; simpa using hcsub (hQc (hc''Q he))
    · simp [c'', hξout]
    · intro e he
      exact Finset.mem_image.mpr ⟨_, hαξ e he, rfl⟩
    · simp [c'', hξout]
  have hcQ : c.atoms = Q := by
    have h1 : c''.atoms = c.atoms := Finset.eq_of_subset_of_card_le
      ((hc''Q.trans hQc)) hc''
    exact Finset.Subset.antisymm (h1 ▸ hc''Q) hQc
  -- `c` is a simple path
  obtain ⟨r, hr⟩ := hd.exists_rank
  have hwalk : IsWalk ξ (α ∘ P 0) (W 0) := by
    intro i hi
    have := hcsub (hαξ _ (hd.mem (Nat.zero_le _) hi))
    simpa using this
  have hseg1 : c.numSegments = 1 := by
    refine numSegments_path c (by rw [hcout, hξout]) (α ∘ P 0) (W 0) hWne
      (walk_rank_inj hr hwalk) fun e => ?_
    rw [hcQ]
    simp only [Q, Finset.mem_image, Finset.mem_range, edgeOf, Function.comp]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [hseg1, numAtoms_deltaQ] at hseg
  omega

end NotSM

/-! ## If some word of `K` has no factor in all `Lⱼ`, then `δ` is strongly minimal -/

section SM

variable {K : NFAData} {Ls : List NFAData} {hash : ℕ} {atL : ℕ → ℕ}

/-- The words of the expansion `X`. -/
def xWords (wK : List ℕ) (atL : ℕ → ℕ) : ℕ → List ℕ := fun j => if j = 0 then wK else [atL (j - 1)]

/-- Data about `X`. -/
structure XData (Ls : List NFAData) (hash : ℕ) (atL : ℕ → ℕ) (wK : List ℕ) : Prop where
  len : 2 ≤ wK.length
  hashpos : ∀ i < wK.length, (wK.getD i 0 = hash ↔ i = 0 ∨ i = wK.length - 1)
  noat : ∀ i < wK.length, ∀ j, wK.getD i 0 ≠ atL j
  hat : ∀ j, hash ≠ atL j

lemma xdata_of (h : Hyps K Ls hash atL) {wK : List ℕ} (hw : wK ∈ K.lang) : XData Ls hash atL wK := by
  obtain ⟨u, rfl, hu⟩ := h.kshape wK hw
  have hlen : (hash :: (u ++ [hash])).length = u.length + 2 := by simp
  have hget : ∀ i (h1 : i < u.length), (hash :: (u ++ [hash])).getD (i + 1) 0 = u[i] := by
    intro i h1
    rw [List.getD_cons_succ, List.getD_append _ _ _ _ h1, List.getD_eq_getElem _ _ h1]
  have hlast : (hash :: (u ++ [hash])).getD (u.length + 1) 0 = hash := by simp
  refine ⟨by simp, fun i hi => ?_, fun i hi j => ?_, h.hat⟩
  · rw [hlen] at hi ⊢
    rcases i with _ | i
    · simp
    rcases Nat.lt_or_ge i u.length with h1 | h1
    · rw [hget i h1]
      constructor
      · intro he; exact absurd he (hu _ (List.getElem_mem h1)).1
      · intro h2; omega
    · have hi' : i = u.length := by omega
      subst hi'
      simp
  · rw [hlen] at hi
    rcases i with _ | i
    · simpa using h.hat j
    rcases Nat.lt_or_ge i u.length with h1 | h1
    · rw [hget i h1]
      exact (hu _ (List.getElem_mem h1)).2 j
    · have hi' : i = u.length := by omega
      subst hi'
      rw [hlast]; exact h.hat j

section XFacts

set_option linter.unusedSectionVars false

variable {wK : List ℕ} (hx : XData Ls hash atL wK)
include hx

lemma cn_zero : canNode (xWords wK atL) 0 0 = 0 := by simp [canNode, srcOf]

lemma cn_len : canNode (xWords wK atL) 0 wK.length = 1 := by
  have := hx.len
  simp [canNode, xWords, tgtOf, show wK.length ≠ 0 by omega]

lemma cn_mid {i : ℕ} (h0 : 0 < i) (hi : i < wK.length) :
    canNode (xWords wK atL) 0 i = 4 + Nat.pair 0 i :=
  canNode_mid _ _ _ h0 (by simpa [xWords] using hi)

lemma cn_ne {i : ℕ} (hi : i ≤ wK.length) :
    canNode (xWords wK atL) 0 i ≠ 2 ∧ canNode (xWords wK atL) 0 i ≠ 3 := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [cn_zero hx]; omega
  rcases Nat.lt_or_ge i wK.length with h1 | h1
  · rw [cn_mid hx h0 h1]; omega
  · rw [show i = wK.length by omega, cn_len hx]; omega

lemma cn_inj {i i' : ℕ} (hi : i ≤ wK.length) (hi' : i' ≤ wK.length)
    (he : canNode (xWords wK atL) 0 i = canNode (xWords wK atL) 0 i') : i = i' := by
  have hL := hx.len
  have key : ∀ k ≤ wK.length, (k = 0 ∧ canNode (xWords wK atL) 0 k = 0) ∨
      (k = wK.length ∧ canNode (xWords wK atL) 0 k = 1) ∨
      (0 < k ∧ k < wK.length ∧ canNode (xWords wK atL) 0 k = 4 + Nat.pair 0 k) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact Or.inl ⟨rfl, cn_zero hx⟩
    rcases Nat.lt_or_ge k wK.length with h1 | h1
    · exact Or.inr (Or.inr ⟨h0, h1, cn_mid hx h0 h1⟩)
    · exact Or.inr (Or.inl ⟨by omega, by rw [show k = wK.length by omega]; exact cn_len hx⟩)
  rcases key i hi with ⟨hi1, h1⟩ | ⟨hi1, h1⟩ | ⟨_, _, h1⟩ <;>
  rcases key i' hi' with ⟨hi2, h2⟩ | ⟨hi2, h2⟩ | ⟨_, _, h2⟩ <;>
  rw [h1, h2] at he <;> try omega
  have := Nat.pair_eq_pair.mp (by omega : Nat.pair 0 i = Nat.pair 0 i')
  exact this.2

lemma mem_X {e : ℕ × ℕ × ℕ} :
    e ∈ (canQ (Ls.length + 1) (xWords wK atL)).atoms ↔
      (∃ i < wK.length, e = edgeOf (canNode (xWords wK atL) 0) wK i) ∨
      (∃ j < Ls.length, e = (2, atL j, 3)) := by
  rw [mem_canQ]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · left; exact ⟨i, by simpa [xWords] using hi, by simp [edgeOf, xWords]⟩
    · right
      have hw : xWords wK atL j = [atL (j - 1)] := by simp [xWords, show j ≠ 0 by omega]
      rw [hw] at hi ⊢
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      refine ⟨j - 1, by omega, ?_⟩
      have h1 : canNode (xWords wK atL) j 1 = tgtOf j := by
        have := canNode_len (xWords wK atL) j (by rw [hw]; simp)
        rwa [hw] at this
      rw [canNode_zero, zero_add, h1]
      simp [srcOf, tgtOf, show j ≠ 0 by omega]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨0, by omega, i, by simpa [xWords] using hi, by simp [edgeOf, xWords]⟩
    · refine ⟨j + 1, by omega, 0, by simp [xWords], ?_⟩
      have hw : xWords wK atL (j + 1) = [atL j] := by simp [xWords]
      have h1 : canNode (xWords wK atL) (j + 1) 1 = tgtOf (j + 1) := by
        have := canNode_len (xWords wK atL) (j + 1) (by rw [hw]; simp)
        rwa [hw] at this
      rw [canNode_zero, zero_add, h1, hw]
      simp [srcOf, tgtOf]

/-- A walk in `X` from a node of the `K`-path follows the `K`-path. -/
lemma X_walk {n : ℕ → ℕ} {v : List ℕ} (hw : IsWalk (canQ (Ls.length + 1) (xWords wK atL)) n v)
    {s : ℕ} (hs : s ≤ wK.length) (h0 : n 0 = canNode (xWords wK atL) 0 s) :
    s + v.length ≤ wK.length ∧ (∀ k ≤ v.length, n k = canNode (xWords wK atL) 0 (s + k)) ∧
      ∀ k < v.length, v.getD k 0 = wK.getD (s + k) 0 := by
  have key : ∀ k ≤ v.length, s + k ≤ wK.length ∧ n k = canNode (xWords wK atL) 0 (s + k) ∧
      ∀ k' < k, v.getD k' 0 = wK.getD (s + k') 0 := by
    intro k hk
    induction k with
    | zero => exact ⟨by omega, by simpa using h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have he := hw k (by omega)
      rw [mem_X hx] at he
      rcases he with ⟨i, hi, he⟩ | ⟨j, hj, he⟩
      · simp only [edgeOf, Prod.mk.injEq] at he
        obtain ⟨ha, hb, hc⟩ := he
        rw [h2] at ha
        have hik := cn_inj hx h1 hi.le ha
        subst hik
        refine ⟨by omega, by rw [hc]; congr 1, fun k' hk' => ?_⟩
        rcases Nat.lt_or_ge k' k with h4 | h4
        · exact h3 k' h4
        · have : k' = k := by omega
          subst this
          rw [List.getD_eq_getElem _ _ (by omega), hb]
      · simp only [Prod.mk.injEq] at he
        exact absurd (h2 ▸ he.1) (cn_ne hx h1).1
  refine ⟨(key v.length le_rfl).1, fun k hk => (key k hk).2.1,
    fun k hk => (key v.length le_rfl).2.2 k hk⟩

/-- A walk in `X` labelled by a word of length at least 2 starting with `#` follows the `K`-path
from its start. -/
lemma X_walk_hash {n : ℕ → ℕ} {v : List ℕ}
    (hw : IsWalk (canQ (Ls.length + 1) (xWords wK atL)) n v) (hv : 2 ≤ v.length)
    (hv0 : v.getD 0 0 = hash) :
    v.length ≤ wK.length ∧ (∀ k ≤ v.length, n k = canNode (xWords wK atL) 0 k) ∧
      ∀ k < v.length, v.getD k 0 = wK.getD k 0 := by
  have he := hw 0 (by omega)
  rw [mem_X hx] at he
  rcases he with ⟨i, hi, he⟩ | ⟨j, hj, he⟩
  · simp only [edgeOf, Prod.mk.injEq] at he
    obtain ⟨ha, hb, -⟩ := he
    have hih : wK.getD i 0 = hash := by rw [← hb, ← hv0, List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨h1, h2, h3⟩ := X_walk hx hw hi.le ha
    have hi0 : i = 0 := by
      rcases (hx.hashpos i hi).mp hih with h | h
      · exact h
      · omega
    subst hi0
    simp only [zero_add] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · simp only [Prod.mk.injEq] at he
    exact absurd (by rw [← hv0, List.getD_eq_getElem _ _ (by omega), he.2.1]) (hx.hat j)

end XFacts

theorem stronglyMinimal_of (h : Hyps K Ls hash atL) {wK : List ℕ} (hwK : wK ∈ K.lang)
    (hno : ∀ f, f <:+: wK → ∃ j < Ls.length, f ∉ (LsAt Ls j).lang) :
    StronglyMinimal ⟨[deltaQ K Ls]⟩ := by
  classical
  have hx := xdata_of h hwK
  have hL := hx.len
  have hp : 0 < Ls.length := List.length_pos_iff.mpr h.ne
  set ws := xWords wK atL with hws
  set X := canQ (Ls.length + 1) ws with hX
  set cn := canNode ws 0 with hcn
  have hws0 : ws 0 = wK := by simp [ws, xWords]
  have hwsj : ∀ j, ws (j + 1) = [atL j] := fun j => by simp [ws, xWords]
  have hXexp : IsExpansionOfCRPQ (deltaQ K Ls) X := by
    refine canQ_isExp h ws (by rw [hws0]; exact hwK) fun j hj => ?_
    rw [hwsj]; exact (h.latt j j hj).mpr rfl
  have hXout : X.out = [] := rfl
  -- labels: `#` appears on the `K`-path only at both ends; `@`s only on the `L`-atoms
  have hatinj : ∀ i j, i < Ls.length → j < Ls.length → atL i = atL j → i = j := by
    intro i j hi hj he
    exact (h.latt i j hj).mp (by rw [he]; exact (h.latt j j hj).mpr rfl)
  refine ⟨X, ⟨isExpansion_single.mpr hXexp, ?_⟩, X, ?_, ?_⟩
  /- hom-minimality -/
  · rintro ξ' hξ' ⟨hh, hhom⟩
    rw [isExpansion_single] at hξ'
    obtain ⟨W, g, P, hd⟩ := exists_expD h hξ'
    have hne := hd.ne_nil h
    -- the `K`-path
    have hW0 : W 0 = wK := by
      obtain ⟨u, hu, _⟩ := h.kshape _ hd.wlang0
      have hwalk := (hd.walk (Nat.zero_le _)).hom hhom
      have hlen : 2 ≤ (W 0).length := by rw [hu]; simp
      have h0 : (W 0).getD 0 0 = hash := by rw [hu]; simp
      obtain ⟨h1, -, h3⟩ := X_walk_hash hx hwalk hlen h0
      have hlast : (W 0).getD ((W 0).length - 1) 0 = hash := by rw [hu]; simp
      have hl2 : (W 0).length = wK.length := by
        have := h3 ((W 0).length - 1) (by omega)
        rw [hlast] at this
        rcases (hx.hashpos _ (by omega)).mp this.symm with h4 | h4 <;> omega
      apply List.ext_getElem hl2
      intro k hk1 hk2
      have := h3 k hk1
      rwa [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at this
    -- the `L`-paths
    have hWj : ∀ j < Ls.length, W (j + 1) = [atL j] := by
      -- the image of the common source of the `L`-paths
      have hfirst : ∀ j < Ls.length, (hh (g 2), (W (j + 1)).getD 0 0, hh (P (j + 1) 1)) ∈ X.atoms := by
        intro j hj
        have := hhom.1 _ (hd.mem (j := j + 1) (by omega) (i := 0)
          (List.length_pos_iff.mpr (hne _ (by omega))))
        rw [hd.p0 _ (by omega)] at this
        rwa [List.getD_eq_getElem _ _ (List.length_pos_iff.mpr (hne _ (by omega)))]
      have hsrc : ∀ j ≤ Ls.length, j ≠ 0 → P j 0 = g 2 := fun j hj hj0 => by
        rw [hd.p0 j hj]; simp [srcOf, hj0]
      have htgt : ∀ j ≤ Ls.length, j ≠ 0 → P j (W j).length = g 3 := fun j hj hj0 => by
        rw [hd.pend j hj]; simp [tgtOf, hj0]
      have h0 := hfirst 0 hp
      rw [mem_X hx] at h0
      rcases h0 with ⟨i0, hi0, he0⟩ | ⟨j0, hj0, he0⟩
      · -- all `L`-paths would follow the `K`-path from the same node: a common factor
        exfalso
        simp only [edgeOf, Prod.mk.injEq] at he0
        have hwalkj : ∀ j < Ls.length, (j + 1 + i0 ≤ j + 1 + i0) ∧ i0 + (W (j + 1)).length ≤ wK.length ∧
            hh (g 3) = cn (i0 + (W (j + 1)).length) ∧
            ∀ k < (W (j + 1)).length, (W (j + 1)).getD k 0 = wK.getD (i0 + k) 0 := by
          intro j hj
          have hwalk := (hd.walk (j := j + 1) (by omega)).hom hhom
          have hstart : (hh ∘ P (j + 1)) 0 = cn i0 := by
            simp only [Function.comp]; rw [hsrc _ (by omega) (by omega), he0.1]
          obtain ⟨h1, h2, h3⟩ := X_walk hx hwalk hi0.le hstart
          refine ⟨le_rfl, h1, ?_, h3⟩
          have := h2 _ le_rfl
          simp only [Function.comp] at this
          rw [htgt _ (by omega) (by omega)] at this
          exact this
        set ℓ := (W 1).length
        have e0 : hh (g 3) = cn (i0 + ℓ) := (hwalkj 0 hp).2.2.1
        have h0l : i0 + ℓ ≤ wK.length := (hwalkj 0 hp).2.1
        have hlenj : ∀ j < Ls.length, (W (j + 1)).length = ℓ := by
          intro j hj
          have e1 := (hwalkj j hj).2.2.1
          rw [e1] at e0
          have := cn_inj hx (hwalkj j hj).2.1 h0l e0
          omega
        let f := (wK.drop i0).take ℓ
        have hfeq : ∀ j < Ls.length, W (j + 1) = f := by
          intro j hj
          have hl : (W (j + 1)).length = f.length := by
            simp only [f, List.length_take, List.length_drop]
            rw [hlenj j hj]; omega
          apply List.ext_getElem hl
          intro k hk1 hk2
          have := (hwalkj j hj).2.2.2 k hk1
          rw [List.getD_eq_getElem _ _ hk1] at this
          rw [this]
          simp only [f, List.getElem_take, List.getElem_drop]
          rw [List.getD_eq_getElem]
        have hinf : f <:+: wK := ⟨wK.take i0, wK.drop (i0 + ℓ), by
          simp only [f]
          rw [List.append_assoc, show wK.drop (i0 + ℓ) = (wK.drop i0).drop ℓ by
            rw [List.drop_drop], List.take_append_drop, List.take_append_drop]⟩
        obtain ⟨j, hj, hfj⟩ := hno f hinf
        exact hfj (hfeq j hj ▸ hd.wlang j hj)
      · simp only [Prod.mk.injEq] at he0
        intro j hj
        have h1 := hfirst j hj
        rw [mem_X hx] at h1
        rcases h1 with ⟨i1, hi1, he1⟩ | ⟨j1, hj1, he1⟩
        · simp only [edgeOf, Prod.mk.injEq] at he1
          exact absurd (he0.1 ▸ he1.1).symm (cn_ne hx hi1.le).1
        · simp only [Prod.mk.injEq] at he1
          -- the path has length one
          have hl1 : (W (j + 1)).length = 1 := by
            by_contra hl
            have hl2 : 1 < (W (j + 1)).length := by
              have := List.length_pos_iff.mpr (hne (j + 1) (by omega)); omega
            have h2 := hhom.1 _ (hd.mem (j := j + 1) (by omega) (i := 1) hl2)
            rw [he1.2.2, mem_X hx] at h2
            rcases h2 with ⟨i2, hi2, he2⟩ | ⟨j2, _, he2⟩
            · simp only [edgeOf, Prod.mk.injEq] at he2
              exact absurd he2.1.symm (cn_ne hx hi2.le).2
            · simp only [Prod.mk.injEq] at he2; omega
          have hw : W (j + 1) = [atL j1] := by
            apply List.ext_getElem (by simp [hl1])
            intro k hk _
            have : k = 0 := by omega
            subst this
            have := he1.2.1
            rw [List.getD_eq_getElem _ _ hk] at this
            simpa using this
          have := hd.wlang j hj
          rw [hw, h.latt j1 j hj] at this
          rw [hw, this]
    -- the inverse homomorphism
    let φ : ℕ → ℕ := fun x => if x = 0 then P 0 0 else if x = 1 then P 0 wK.length
      else if x = 2 then g 2 else if x = 3 then g 3 else P 0 (Nat.unpair (x - 4)).2
    have hφcn : ∀ i ≤ wK.length, φ (cn i) = P 0 i := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [show cn 0 = 0 from cn_zero hx]; simp [φ]
      rcases Nat.lt_or_ge i wK.length with h1 | h1
      · rw [show cn i = 4 + Nat.pair 0 i from cn_mid hx h0 h1]
        simp only [φ]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp
      · rw [show i = wK.length by omega, show cn wK.length = 1 from cn_len hx]
        simp [φ]
    refine ⟨⟨hh, hhom⟩, φ, fun e he => ?_, by simp [X, canQ, hd.out]⟩
    rw [mem_X hx] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · simp only [edgeOf]
      rw [hφcn i hi.le, hφcn (i + 1) hi]
      have := hd.mem (Nat.zero_le _) (show i < (W 0).length by rw [hW0]; exact hi)
      rwa [← List.getD_eq_getElem _ 0, hW0] at this
    · have := hd.mem (j := j + 1) (by omega) (i := 0) (by rw [hWj j hj]; simp)
      have hp1 : P (j + 1) 1 = g 3 := by
        have := hd.pend (j + 1) (by omega)
        rw [hWj j hj] at this; simpa [tgtOf] using this
      rw [hd.p0 _ (by omega), hp1] at this
      simpa [φ, hWj j hj, srcOf] using this
  /- `X` is its own core -/
  · refine ⟨rfl, subset_refl _, ⟨⟨id, fun e he => by simpa using he, by simp⟩,
      ⟨id, fun e he => by simpa using he, by simp⟩⟩, fun c' hc'out hc'sub ⟨_, φ, hφ⟩ => ?_⟩
    have hφX : IsHom φ X X := ⟨fun e he => hc'sub (hφ.1 e he), by simp [X, canQ]⟩
    -- `φ` fixes the `K`-path
    have hwalk : IsWalk X (φ ∘ cn) wK := by
      intro i hi
      have := hφX.1 _ ((mem_X hx).mpr (Or.inl ⟨i, hi, rfl⟩))
      simp only [edgeOf, List.getD_eq_getElem _ _ hi] at this
      exact this
    obtain ⟨-, hfix, -⟩ := X_walk_hash hx hwalk hL ((hx.hashpos 0 (by omega)).mpr (Or.inl rfl))
    -- `φ` fixes `2` and `3`
    have h23 : φ 2 = 2 ∧ φ 3 = 3 := by
      have := hφX.1 _ ((mem_X hx).mpr (Or.inr ⟨0, hp, rfl⟩))
      rw [mem_X hx] at this
      rcases this with ⟨i, hi, he⟩ | ⟨j, _, he⟩
      · simp only [edgeOf, Prod.mk.injEq] at he
        exact absurd he.2.1.symm (hx.noat i hi 0)
      · simp only [Prod.mk.injEq] at he
        exact ⟨he.1, he.2.2⟩
    apply Finset.card_le_card
    intro e he
    have := hφ.1 e he
    rw [mem_X hx] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · simp only [edgeOf] at this ⊢
      have e1 := hfix i hi.le
      have e2 := hfix (i + 1) hi
      simp only [Function.comp] at e1 e2
      rwa [e1, e2] at this
    · simpa [h23.1, h23.2] using this
  /- segments -/
  · rw [numAtoms_deltaQ]
    have hother : ∀ e ∈ X.atoms, (∃ i < wK.length, e = edgeOf cn wK i) ∨
        (∀ k, 0 < k → k < wK.length → e.1 ≠ cn k ∧ e.2.2 ≠ cn k) := by
      intro e he
      rcases (mem_X hx).mp he with h1 | ⟨j, _, rfl⟩
      · exact Or.inl h1
      · exact Or.inr fun k _ hk => ⟨(cn_ne hx hk.le).1.symm, (cn_ne hx hk.le).2.symm⟩
    obtain ⟨-, hchain⟩ := path_chain X hXout cn wK (fun i i' hi hi' => cn_inj hx hi hi')
      (fun i hi => (mem_X hx).mpr (Or.inl ⟨i, hi, rfl⟩)) hother
    -- `2` has no incoming atom and `3` no outgoing one
    have hin2 : ¬ X.Internal 2 := by
      rintro ⟨-, hin, -⟩
      rw [CQ.inDeg, Finset.card_eq_one] at hin
      obtain ⟨e, he⟩ := hin
      have : e ∈ X.atoms.filter (fun e => e.2.2 = 2) := by rw [he]; simp
      rw [Finset.mem_filter, mem_X hx] at this
      rcases this with ⟨⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩, h2⟩
      · exact (cn_ne hx hi).1 h2
      · simp at h2
    have hout3 : ¬ X.Internal 3 := by
      rintro ⟨-, -, hout⟩
      rw [CQ.outDeg, Finset.card_eq_one] at hout
      obtain ⟨e, he⟩ := hout
      have : e ∈ X.atoms.filter (fun e => e.1 = 3) := by rw [he]; simp
      rw [Finset.mem_filter, mem_X hx] at this
      rcases this with ⟨⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩, h2⟩
      · exact (cn_ne hx hi.le).2 h2
      · simp at h2
    let SK : Set (ℕ × ℕ × ℕ) := {e | ∃ i < wK.length, e = edgeOf cn wK i}
    have hcons : ∀ e e', X.Consecutive e e' → e ∈ SK ∧ e' ∈ SK := by
      rintro e e' ⟨he, he', hee, hint⟩
      constructor
      · rcases (mem_X hx).mp he with h1 | ⟨j, _, rfl⟩
        · exact h1
        · exact absurd hint hout3
      · rcases (mem_X hx).mp he' with h1 | ⟨j, _, rfl⟩
        · exact h1
        · simp only at hee; rw [hee] at hint; exact absurd hint hin2
    have hSKseg : ∀ i < wK.length, X.segmentOf (edgeOf cn wK i) = SK := by
      intro i hi
      ext e
      simp only [CQ.segmentOf, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨-, hg⟩
        exact (eqvGen_closed SK (fun a b hab => ⟨fun _ => (hcons a b hab).2,
          fun _ => (hcons a b hab).1⟩) hg).mp ⟨i, hi, rfl⟩
      · rintro ⟨i', hi', rfl⟩
        exact ⟨(mem_X hx).mpr (Or.inl ⟨i', hi', rfl⟩), Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (hchain i hi)) (hchain i' hi')⟩
    have hAseg : ∀ j < Ls.length, X.segmentOf (2, atL j, 3) = {(2, atL j, 3)} := by
      intro j hj
      ext e
      simp only [CQ.segmentOf, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, hg⟩
        have hclosed := eqvGen_closed {(2, atL j, 3)} (fun a b hab => by
          obtain ⟨ha, hb⟩ := hcons a b hab
          obtain ⟨i, _, rfl⟩ := ha
          obtain ⟨i', _, rfl⟩ := hb
          simp only [Set.mem_singleton_iff, edgeOf, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, -⟩; exact absurd h1 (cn_ne hx (by omega)).1
          · rintro ⟨h1, -⟩; exact absurd h1 (cn_ne hx (by omega)).1) hg
        exact (hclosed.mp rfl)
      · rintro rfl
        exact ⟨(mem_X hx).mpr (Or.inr ⟨j, hj, rfl⟩), Relation.EqvGen.refl _⟩
    let F : Fin (Ls.length + 1) → Set (ℕ × ℕ × ℕ) := fun k =>
      if k.val = 0 then SK else {(2, atL (k.val - 1), 3)}
    have hF : {S | ∃ e ∈ X.atoms, S = X.segmentOf e} = Set.range F := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨e, he, rfl⟩
        rcases (mem_X hx).mp he with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩; rw [hSKseg i hi]; simp [F]
        · refine ⟨⟨j + 1, by omega⟩, ?_⟩; rw [hAseg j hj]; simp [F]
      · rintro ⟨k, rfl⟩
        by_cases hk : k.val = 0
        · refine ⟨_, (mem_X hx).mpr (Or.inl ⟨0, by omega, rfl⟩), ?_⟩
          rw [hSKseg 0 (by omega)]; simp only [F, hk, if_true]
        · refine ⟨_, (mem_X hx).mpr (Or.inr ⟨k.val - 1, by have := k.isLt; omega, rfl⟩), ?_⟩
          rw [hAseg (k.val - 1) (by have := k.isLt; omega)]; simp only [F, hk, if_false]
    have hFinj : Function.Injective F := by
      intro k k' hkk
      have hSK : edgeOf cn wK 0 ∈ SK := ⟨0, by omega, rfl⟩
      have hSKA : ∀ j, edgeOf cn wK 0 ≠ (2, atL j, 3) := fun j he => by
        simp only [edgeOf, Prod.mk.injEq] at he
        exact (cn_ne hx (by omega)).1 he.1
      apply Fin.ext
      by_cases hk : k.val = 0 <;> by_cases hk' : k'.val = 0
      · omega
      · simp only [F, hk, hk', if_true, if_false] at hkk
        rw [hkk] at hSK; exact absurd hSK (hSKA _)
      · simp only [F, hk, hk', if_true, if_false] at hkk
        rw [← hkk] at hSK; exact absurd hSK (hSKA _)
      · simp only [F, hk, hk', if_false, Set.singleton_eq_singleton_iff, Prod.mk.injEq] at hkk
        have := hatinj _ _ (by have := k.isLt; omega) (by have := k'.isLt; omega) hkk.2.1
        omega
    rw [CQ.numSegments, hF, Set.ncard_range_of_injective hFinj, Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-- **Strong minimality of `δ`.** -/
theorem stronglyMinimal_iff (h : Hyps K Ls hash atL) :
    StronglyMinimal ⟨[deltaQ K Ls]⟩ ↔
      ∃ w ∈ K.lang, ∀ f, f <:+: w → ∃ j < Ls.length, f ∉ (LsAt Ls j).lang := by
  constructor
  · intro hsm
    by_contra hc
    push_neg at hc
    exact not_stronglyMinimal h hc hsm
  · rintro ⟨w, hw, hno⟩
    exact stronglyMinimal_of h hw hno

end SM

end Proof
