import Proof.Interp

/-!
# The output of the interpretation is the encoding of the instance

For a finite, nonempty, linearly ordered graph `A` with `n` vertices, the
structure interpreted in `A` is isomorphic to the encoding of the instance
`inst n G` (with `2 + n * n` bit positions), where `G` is the graph `A` read on the
ranks of its vertices.
-/

set_option linter.unusedSectionVars false

namespace Thm14

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-! ### Trees: the subtrees at each address -/

section Trees

variable {n : ℕ} {G : ℕ → ℕ → Bool}

theorem sub_data_d {N : ℕ} (hN : N < n * n) :
    subtreeAt (dataT n G) [N] = some (dataD G (N / n) (N % n)) := by
  simp [subtreeAt_cons, dataT, dataDs, OTree.children, hN]

theorem sub_data_ch {N c : ℕ} (hN : N < n * n) (hc : c < 9) :
    subtreeAt (dataT n G) [c, N] = some (dataP G (N / n) (N % n) c) := by
  rw [subtreeAt_cons, sub_data_d hN]
  simp [dataD, dataPs, OTree.children, hc]

theorem sub_data_lf {N c b : ℕ} (hN : N < n * n) (hc : c < 9) (hb : b < 2) :
    subtreeAt (dataT n G) [b, c, N] =
      some (leaf ((if b = 0 then c / 3 else c % 3) + 1)) := by
  rw [subtreeAt_cons, sub_data_ch hN hc]
  simp only [dataP, OTree.children, Option.bind_some]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp

theorem sub_pat_d {N : ℕ} (hN : N < n * n) :
    subtreeAt (patT n) [N] = some (patD n (N / n) (N % n) N) := by
  simp [subtreeAt_cons, patT, patDs, OTree.children, hN]

theorem sub_pat_ch {N c : ℕ} (hN : N < n * n) (hc : c < 3) :
    subtreeAt (patT n) [c, N] =
      some ([pleaf (.ivar (wv N)), patM n (N / n) (N % n), pleaf (.ivar (wv N + 1))][c]'(by simpa using hc)) := by
  rw [subtreeAt_cons, sub_pat_d hN]
  simp [patD, OTree.children, hc]

theorem sub_pat_lf {N b : ℕ} (hN : N < n * n) (hb : b < 2) :
    subtreeAt (patT n) [b, 1, N] =
      some (pleaf (.tvar (xv n (if b = 0 then N / n else N % n)))) := by
  rw [subtreeAt_cons, sub_pat_ch hN (by omega)]
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, patM, OTree.children, Option.bind_some]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp

/-- The addresses of the source tree. -/
theorem sub_data_cases :
    ∀ p : List ℕ, subtreeAt (dataT n G) p = none ∨ p = [] ∨ (∃ N < n * n, p = [N]) ∨
      (∃ c < 9, ∃ N < n * n, p = [c, N]) ∨ (∃ b < 2, ∃ c < 9, ∃ N < n * n, p = [b, c, N])
  | [] => Or.inr (Or.inl rfl)
  | i :: q => by
    rcases sub_data_cases q with h | rfl | ⟨N, hN, rfl⟩ | ⟨c, hc, N, hN, rfl⟩ |
        ⟨b, hb, c, hc, N, hN, rfl⟩
    · left; simp [subtreeAt_cons, h]
    · by_cases hi : i < n * n
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
      · left; simp [subtreeAt_cons, dataT, dataDs, OTree.children, hi]
    · by_cases hi : i < 9
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, N, hN, rfl⟩)))
      · left; rw [subtreeAt_cons, sub_data_d hN]; simp [dataD, dataPs, OTree.children, hi]
    · by_cases hi : i < 2
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, c, hc, N, hN, rfl⟩)))
      · left; rw [subtreeAt_cons, sub_data_ch hN hc]
        simp only [dataP, OTree.children, Option.bind_some]
        simp only [List.getElem?_eq_none_iff, List.length_cons, List.length_nil]
        omega
    · left; rw [subtreeAt_cons, sub_data_lf hN hc hb]; simp [leaf, OTree.children]

/-- The addresses of the body. -/
theorem sub_pat_cases :
    ∀ p : List ℕ, subtreeAt (patT n) p = none ∨ p = [] ∨ (∃ N < n * n, p = [N]) ∨
      (∃ c < 3, ∃ N < n * n, p = [c, N]) ∨ (∃ b < 2, ∃ N < n * n, p = [b, 1, N])
  | [] => Or.inr (Or.inl rfl)
  | i :: q => by
    rcases sub_pat_cases q with h | rfl | ⟨N, hN, rfl⟩ | ⟨c, hc, N, hN, rfl⟩ |
        ⟨b, hb, N, hN, rfl⟩
    · left; simp [subtreeAt_cons, h]
    · by_cases hi : i < n * n
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
      · left; simp [subtreeAt_cons, patT, patDs, OTree.children, hi]
    · by_cases hi : i < 3
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, N, hN, rfl⟩)))
      · left; rw [subtreeAt_cons, sub_pat_d hN]
        simp only [patD, OTree.children, Option.bind_some]
        simp only [List.getElem?_eq_none_iff, List.length_cons, List.length_nil]
        omega
    · rw [subtreeAt_cons, sub_pat_ch hN hc]
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
      · left; simp [pleaf, OTree.children]
      · by_cases hi : i < 2
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, N, hN, rfl⟩)))
        · left
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, patM, OTree.children,
            Option.bind_some, List.getElem?_eq_none_iff, List.length_cons, List.length_nil]
          omega
      · left; simp [pleaf, OTree.children]
    · left; rw [subtreeAt_cons, sub_pat_lf hN hb]; simp [pleaf, OTree.children]

end Trees

/-! ### Labels -/

section Labels

variable {n : ℕ} {G : ℕ → ℕ → Bool}

/-- The label of a node of a tree of the instance. -/
def lblOf (n : ℕ) (G : ℕ → ℕ → Bool) (k : TreeKind) (u v : ℕ) (s : Sh) : PLabel :=
  if isData k then .lab (labD G u v s) else labP n u v s

theorem labelAt_inst {k : TreeKind} {s : Sh} {u v : ℕ} (hu : u < n) (hv : v < n)
    (hs : valid k s = true) :
    labelAt (inst n G) k (addr (pr n u v) s) = some (lblOf n G k u v s) := by
  have hN : pr n u v < n * n := pr_lt hu hv
  obtain ⟨h1, h2⟩ := div_mod_pair (u := u) hv
  have h1' : pr n u v / n = u := h1
  have h2' : pr n u v % n = v := h2
  have hpat : ∀ s : Sh, valid .body s = true →
      (subtreeAt (patT n) (addr (pr n u v) s)).map OTree.label = some (labP n u v s) := by
    intro s hs
    cases s with
    | root => simp [addr, patT, OTree.label, labP]
    | d => rw [addr, sub_pat_d hN]; simp [patD, OTree.label, labP]
    | ch c =>
      have hc : c.val < 3 := by simpa [valid, isData] using hs
      rw [addr, sub_pat_ch hN hc]
      rcases (by omega : c.val = 0 ∨ c.val = 1 ∨ c.val = 2) with h | h | h <;>
        simp [h, pleaf, patM, OTree.label, labP]
    | lf c b =>
      have hc : c.val = 1 := by simpa [valid, isData] using hs
      rw [addr, hc, sub_pat_lf hN b.isLt]
      simp [pleaf, OTree.label, labP, h1', h2']
  have hdat : ∀ s : Sh,
      (subtreeAt (dataT n G) (addr (pr n u v) s)).map (fun t => PLabel.lab t.label) =
        some (.lab (labD G u v s)) := by
    intro s
    cases s with
    | root => simp [addr, dataT, OTree.label, labD]
    | d => rw [addr, sub_data_d hN]; simp [dataD, OTree.label, labD]
    | ch c =>
      rw [addr, sub_data_ch hN c.isLt]
      simp [dataP, OTree.label, labD, h1', h2']
    | lf c b =>
      rw [addr, sub_data_lf hN c.isLt b.isLt]
      simp [leaf, OTree.label, labD]
  have hvb : valid .head s = valid .body s := by cases s <;> rfl
  cases k
  · simpa [labelAt, inst, lblOf, isData] using hpat s hs
  · simpa [labelAt, inst, lblOf, isData] using hpat s (hvb ▸ hs)
  · simpa [labelAt, inst, lblOf, isData] using hdat s
  · simpa [labelAt, inst, lblOf, isData] using hdat s

end Labels

/-- The addresses of the nodes of the instance. -/
theorem labelAt_cases {n : ℕ} {G : ℕ → ℕ → Bool} (hn : 0 < n) {k : TreeKind} {p : List ℕ}
    (h : (labelAt (inst n G) k p).isSome) :
    ∃ s u v, u < n ∧ v < n ∧ valid k s = true ∧ p = addr (pr n u v) s := by
  have hpr : ∀ N < n * n, pr n (N / n) (N % n) = N := fun N _ => Nat.div_add_mod N n
  have hu : ∀ N < n * n, N / n < n := fun N hN => (Nat.div_lt_iff_lt_mul hn).mpr hN
  have hv : ∀ N, N % n < n := fun N => Nat.mod_lt N hn
  have hdat : (subtreeAt (dataT n G) p).isSome →
      ∃ s u v, u < n ∧ v < n ∧ (∀ k, isData k = true → valid k s = true) ∧
        p = addr (pr n u v) s := by
    intro h
    rcases sub_data_cases (n := n) (G := G) p with h' | rfl | ⟨N, hN, rfl⟩ | ⟨c, hc, N, hN, rfl⟩ |
        ⟨b, hb, c, hc, N, hN, rfl⟩
    · simp [h'] at h
    · exact ⟨.root, 0, 0, hn, hn, fun _ _ => rfl, rfl⟩
    · exact ⟨.d, N / n, N % n, hu N hN, hv N, fun _ _ => rfl, by simp [addr, hpr N hN]⟩
    · exact ⟨.ch ⟨c, hc⟩, N / n, N % n, hu N hN, hv N, fun k hk => by simp [valid, hk],
        by simp [addr, hpr N hN]⟩
    · exact ⟨.lf ⟨c, hc⟩ ⟨b, hb⟩, N / n, N % n, hu N hN, hv N, fun k hk => by simp [valid, hk],
        by simp [addr, hpr N hN]⟩
  have hpat : (subtreeAt (patT n) p).isSome →
      ∃ s u v, u < n ∧ v < n ∧ (∀ k, valid k s = true) ∧ p = addr (pr n u v) s := by
    intro h
    rcases sub_pat_cases (n := n) p with h' | rfl | ⟨N, hN, rfl⟩ | ⟨c, hc, N, hN, rfl⟩ |
        ⟨b, hb, N, hN, rfl⟩
    · simp [h'] at h
    · exact ⟨.root, 0, 0, hn, hn, fun _ => rfl, rfl⟩
    · exact ⟨.d, N / n, N % n, hu N hN, hv N, fun _ => rfl, by simp [addr, hpr N hN]⟩
    · exact ⟨.ch ⟨c, by omega⟩, N / n, N % n, hu N hN, hv N, fun k => by simp [valid, hc],
        by simp [addr, hpr N hN]⟩
    · exact ⟨.lf ⟨1, by omega⟩ ⟨b, hb⟩, N / n, N % n, hu N hN, hv N, fun k => by simp [valid],
        by simp [addr, hpr N hN]⟩
  cases k
  · obtain ⟨s, u, v, h1, h2, h3, h4⟩ := hpat (by simpa [labelAt, inst] using h)
    exact ⟨s, u, v, h1, h2, h3 _, h4⟩
  · obtain ⟨s, u, v, h1, h2, h3, h4⟩ := hpat (by simpa [labelAt, inst] using h)
    exact ⟨s, u, v, h1, h2, h3 _, h4⟩
  · obtain ⟨s, u, v, h1, h2, h3, h4⟩ := hdat (by simpa [labelAt, inst] using h)
    exact ⟨s, u, v, h1, h2, h3 _ rfl, h4⟩
  · obtain ⟨s, u, v, h1, h2, h3, h4⟩ := hdat (by simpa [labelAt, inst] using h)
    exact ⟨s, u, v, h1, h2, h3 _ rfl, h4⟩

/-! ### The map from the interpreted structure to the encoding -/

section Map

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] [Finite A]

/-- The number of a pair of elements. -/
noncomputable def Nn (a : Fin 2 → A) : ℕ := pr (Nat.card A) (ι (a 0)) (ι (a 1))

/-- The element of the encoding that a tagged pair stands for. -/
noncomputable def φ : Tg → (Fin 2 → A) → Elem
  | .inl (k, s), a => .node k (addr (Nn a) s)
  | .inr .c0, _ => .pos 0
  | .inr .c1, _ => .pos 1
  | .inr .pp, a => .pos (2 + Nn a)

/-- The domain, read on ranks. -/
def Dom : Tg → (Fin 2 → A) → Prop
  | .inl (_, .root), a => ι (a 0) = 0 ∧ ι (a 1) = 0
  | .inl (k, .d), _ => valid k .d = true
  | .inl (k, .ch c), _ => valid k (.ch c) = true
  | .inl (k, .lf c b), _ => valid k (.lf c b) = true
  | .inr .c0, a => ι (a 0) = 0 ∧ ι (a 1) = 0
  | .inr .c1, a => ι (a 0) = 0 ∧ ι (a 1) = 0
  | .inr .pp, _ => True

theorem realize_domF (t : Tg) (a : Fin 2 → A) : (domF t).Realize a ↔ Dom t a := by
  rcases t with ⟨k, s⟩ | q
  · cases s <;> simp [domF, Dom, ι_min]
  · cases q <;> simp [domF, Dom, ι_min]

theorem valid_of_dom {k : TreeKind} {s : Sh} {a : Fin 2 → A} (h : Dom (.inl (k, s)) a) :
    valid k s = true := by
  cases s <;> simp_all [Dom, valid]

theorem Nn_inj {a a' : Fin 2 → A} : Nn a = Nn a' ↔ a = a' := by
  rw [Nn, Nn, pr_inj (ι_lt _) (ι_lt _), ι_inj, ι_inj]
  constructor
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem eq_of_root {a a' : Fin 2 → A} (h : ι (a 0) = 0 ∧ ι (a 1) = 0)
    (h' : ι (a' 0) = 0 ∧ ι (a' 1) = 0) : a = a' := by
  rw [← Nn_inj, Nn, Nn, h.1, h.2, h'.1, h'.2]

theorem Nn_lt (a : Fin 2 → A) : Nn a < Nat.card A * Nat.card A := pr_lt (ι_lt _) (ι_lt _)

/-- The graph, read on ranks. -/
noncomputable def gA (A : Type) [Language.graph.Structure A] [LinearOrder A] [Finite A] :
    ℕ → ℕ → Bool := fun u v =>
  if h : u < Nat.card A ∧ v < Nat.card A then
    @decide (RelMap adj ![ofRank (A := A) u h.1, ofRank v h.2]) (Classical.dec _)
  else false

theorem ofRank_ι (a : A) : ofRank (ι a) (ι_lt a) = a := by
  rw [← ι_inj, ι_ofRank]

theorem gA_ι (a b : A) : gA A (ι a) (ι b) = true ↔ RelMap adj ![a, b] := by
  simp only [gA, ι_lt, and_self, dite_true, decide_eq_true_eq, ofRank_ι]

/-- The instance read off `A`. -/
noncomputable def instA (A : Type) [Language.graph.Structure A] [LinearOrder A] [Finite A] :
    Instance := inst (Nat.card A) (gA A)

/-- The number of bit positions. -/
noncomputable def mA (A : Type) [Finite A] : ℕ := 2 + Nat.card A * Nat.card A

theorem φ_valid {t : Tg} {a : Fin 2 → A} (h : Dom t a) : (φ t a).Valid (instA A) (mA A) := by
  rcases t with ⟨k, s⟩ | q
  · have := labelAt_inst (G := gA A) (ι_lt (a 0)) (ι_lt (a 1)) (valid_of_dom h)
    simp only [φ, Elem.Valid, instA, Nn, this, Option.isSome_some]
  · have := Nn_lt a
    cases q <;> simp [φ, Elem.Valid, mA] <;> omega

theorem φ_inj {t t' : Tg} {a a' : Fin 2 → A} (h : Dom t a) (h' : Dom t' a')
    (he : φ t a = φ t' a') : t = t' ∧ a = a' := by
  rcases t with ⟨k, s⟩ | q <;> rcases t' with ⟨k', s'⟩ | q'
  · simp only [φ, Elem.node.injEq] at he
    obtain ⟨rfl, he⟩ := he
    cases s <;> cases s' <;> simp [addr, Nn_inj, Fin.ext_iff] at he ⊢
    · exact eq_of_root h h'
    all_goals first
      | exact he
      | (obtain ⟨h1, h2, h3⟩ := he; exact ⟨⟨h2, h1⟩, h3⟩)
  · cases q' <;> simp [φ] at he
  · cases q <;> simp [φ] at he
  · cases q <;> cases q' <;> simp [φ] at he ⊢ <;>
      first | exact eq_of_root h h' | exact Nn_inj.mp he | omega

theorem φ_surj [Nonempty A] {e : Elem} (he : e.Valid (instA A) (mA A)) :
    ∃ (t : Tg) (a : Fin 2 → A), Dom t a ∧ φ t a = e := by
  have hn : 0 < Nat.card A := Nat.card_pos
  have hr : ∀ u (hu : u < Nat.card A) v (hv : v < Nat.card A),
      Nn ![ofRank (A := A) u hu, ofRank v hv] = pr (Nat.card A) u v := by
    intro u hu v hv
    simp [Nn, ι_ofRank]
  have hr0 : Dom (A := A) (.inr .c0) ![ofRank 0 hn, ofRank 0 hn] := by simp [Dom, ι_ofRank]
  rcases e with ⟨k, p⟩ | i
  · obtain ⟨s, u, v, hu, hv, hs, rfl⟩ := labelAt_cases (G := gA A) hn he
    cases s with
    | root => exact ⟨.inl (k, .root), ![ofRank 0 hn, ofRank 0 hn], by simp [Dom, ι_ofRank], rfl⟩
    | d => exact ⟨.inl (k, .d), ![ofRank u hu, ofRank v hv], hs, by simp [φ, hr]⟩
    | ch c => exact ⟨.inl (k, .ch c), ![ofRank u hu, ofRank v hv], hs, by simp [φ, hr]⟩
    | lf c b => exact ⟨.inl (k, .lf c b), ![ofRank u hu, ofRank v hv], hs, by simp [φ, hr]⟩
  · simp only [Elem.Valid, mA] at he
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
    · exact ⟨.inr .c0, _, hr0, rfl⟩
    · exact ⟨.inr .c1, _, hr0, rfl⟩
    · have hN : i - 2 < Nat.card A * Nat.card A := by omega
      refine ⟨.inr .pp, ![ofRank ((i - 2) / Nat.card A) ((Nat.div_lt_iff_lt_mul hn).mpr hN),
        ofRank ((i - 2) % Nat.card A) (Nat.mod_lt _ hn)], trivial, ?_⟩
      simp only [φ, hr]
      rw [pr, Nat.div_add_mod]
      congr 1
      omega

/-! ### The relations -/

section Rel

variable {t t' : Tg} {a a' : Fin 2 → A}

theorem tree_iff (k0 : TreeKind) {v : Fin 1 × Fin 2 → A} :
    (boolF (tKind t == some k0)).Realize v ↔ (φ t a).inTree k0 = true := by
  rcases t with ⟨k, s⟩ | q
  · simp [tKind, φ, Elem.inTree]
  · cases q <;> simp [tKind, φ, Elem.inTree]

theorem root_iff {v : Fin 1 × Fin 2 → A} :
    (boolF (tShape t == some .root)).Realize v ↔ (φ t a).isRoot = true := by
  rcases t with ⟨k, s⟩ | q
  · cases s <;> simp [tShape, φ, addr, Elem.isRoot]
  · cases q <;> simp [tShape, φ, Elem.isRoot]

theorem pos_iff {v : Fin 1 × Fin 2 → A} :
    (boolF (tKind t).isNone).Realize v ↔ (φ t a).isPos = true := by
  rcases t with ⟨k, s⟩ | q
  · simp [tKind, φ, Elem.isPos]
  · cases q <;> simp [tKind, φ, Elem.isPos]

theorem kind_iff (f : PLabel → Bool) (hf : ∀ n u v s, f (labP n u v s) = f (labP 0 0 0 s))
    (h : Dom t a) {v : Fin 1 × Fin 2 → A} :
    (boolF (kindB f t)).Realize v ↔ kindIs (instA A) f (φ t a) = true := by
  rcases t with ⟨k, s⟩ | q
  · have hl := labelAt_inst (G := gA A) (ι_lt (a 0)) (ι_lt (a 1)) (valid_of_dom h)
    cases k <;>
      simp [kindB, φ, kindIs, patLabel, instA, Nn, hl, lblOf, isData, hf]
  · cases q <;> simp [kindB, φ, kindIs, patLabel]

theorem labP_isLab (n u v : ℕ) (s : Sh) : isLab (labP n u v s) = isLab (labP 0 0 0 s) := by
  cases s <;> simp only [labP] <;> split_ifs <;> rfl

theorem labP_isNVar (n u v : ℕ) (s : Sh) : isNVar (labP n u v s) = isNVar (labP 0 0 0 s) := by
  cases s <;> simp only [labP] <;> split_ifs <;> rfl

theorem labP_isTVar (n u v : ℕ) (s : Sh) : isTVar (labP n u v s) = isTVar (labP 0 0 0 s) := by
  cases s <;> simp only [labP] <;> split_ifs <;> rfl

theorem labP_isIVar (n u v : ℕ) (s : Sh) : isIVar (labP n u v s) = isIVar (labP 0 0 0 s) := by
  cases s <;> simp only [labP] <;> split_ifs <;> rfl

variable {v : Fin 2 × Fin 2 → A}

theorem fc_iff (h : Dom t a) (h' : Dom t' a') (hv : ∀ j, v (0, j) = a j)
    (hv' : ∀ j, v (1, j) = a' j) :
    (sameTree fcS t t').Realize v ↔ firstChildRaw (φ t a) (φ t' a') = true := by
  have hn : 0 < Nat.card A := card_pos (a 0)
  rcases t with ⟨k, s⟩ | q <;> rcases t' with ⟨k', s'⟩ | q'
  · by_cases hk : k = k'
    · subst hk
      cases s <;> cases s' <;>
        simp [sameTree, fcS, φ, addr, firstChildRaw, hv, hv', Nn, pr_inj, ι_lt, pr_eq_zero hn]
      all_goals simp only [Fin.ext_iff] at *; omega
    · simp [sameTree, hk, φ, firstChildRaw]
  · cases q' <;> simp [sameTree, φ, firstChildRaw]
  · cases q <;> simp [sameTree, φ, firstChildRaw]
  · cases q <;> cases q' <;> simp [sameTree, φ, firstChildRaw]

theorem ns_iff (h : Dom t a) (h' : Dom t' a') (hv : ∀ j, v (0, j) = a j)
    (hv' : ∀ j, v (1, j) = a' j) :
    (sameTree nsS t t').Realize v ↔ nextSiblingRaw (φ t a) (φ t' a') = true := by
  rcases t with ⟨k, s⟩ | q <;> rcases t' with ⟨k', s'⟩ | q'
  · by_cases hk : k = k'
    · subst hk
      cases s <;> cases s' <;>
        simp [sameTree, nsS, φ, addr, nextSiblingRaw, hv, hv', Nn, pr_inj, ι_lt]
      all_goals (try simp only [Fin.ext_iff] at *); omega
    · cases s <;> cases s' <;> simp [sameTree, hk, φ, addr, nextSiblingRaw]
  · cases q' <;> simp [sameTree, φ, nextSiblingRaw]
  · cases q <;> simp [sameTree, φ, nextSiblingRaw]
  · cases q <;> cases q' <;> simp [sameTree, φ, nextSiblingRaw]

theorem succ_iff (h : Dom t a) (h' : Dom t' a') (hv : ∀ j, v (0, j) = a j)
    (hv' : ∀ j, v (1, j) = a' j) :
    (succT t t').Realize v ↔ succRaw (φ t a) (φ t' a') = true := by
  have hn : 0 < Nat.card A := card_pos (a 0)
  rcases t with ⟨k, s⟩ | q <;> rcases t' with ⟨k', s'⟩ | q'
  · simp [succT, φ, succRaw]
  · cases q' <;> simp [succT, φ, succRaw]
  · cases q <;> simp [succT, φ, succRaw]
  · cases q <;> cases q' <;> simp [succT, φ, succRaw, hv, hv', Nn, pr_eq_zero hn]
    all_goals omega

theorem tb_pow_one {k : ℕ} (i : ℕ) (hk : 1 ≤ k) :
    (2 ^ k + 1).testBit i = (decide (k = i) || decide (i = 0)) := by
  rcases lt_trichotomy i k with hi | rfl | hi
  · rw [Nat.testBit_two_pow_add_gt hi]
    rcases i with _ | i
    · simp [Nat.testBit_zero]
    · have : k ≠ i + 1 := by omega
      simp [Nat.testBit_succ, this]
  · rw [Nat.testBit_two_pow_add_eq]
    simp [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (n := i) (by omega))]
  · rw [Nat.testBit_eq_false_of_lt]
    · have : k ≠ i := by omega
      have : i ≠ 0 := by omega
      simp [*]
    · have := Nat.one_lt_two_pow (n := k) (by omega)
      calc 2 ^ k + 1 < 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi

theorem tb_small {x : ℕ} (N : ℕ) (hx : x < 4) : x.testBit (2 + N) = false := by
  apply Nat.testBit_eq_false_of_lt
  calc x < 4 := hx
    _ = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 + N) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem wv_testBit (N i : ℕ) : (wv N).testBit i = decide (2 + N = i) := by
  rw [wv, Nat.testBit_two_pow]

theorem wv1_testBit (N i : ℕ) : (wv N + 1).testBit i = (decide (2 + N = i) || decide (i = 0)) := by
  rw [wv]; exact tb_pow_one i (by omega)

theorem xv_testBit (n w i : ℕ) : (xv n w).testBit i = decide (2 + n * w + w = i) := by
  rw [xv, Nat.testBit_two_pow]

theorem pLabel_testBit (G : ℕ → ℕ → Bool) (u v c i : ℕ) :
    (pLabel G u v c).testBit i = (decide (i = 0) && (G u v && c / 3 == c % 3)) := by
  unfold pLabel
  split_ifs with h
  · rcases i with _ | i
    · simp [h]
    · simp [Nat.testBit_succ]
  · simp only [Nat.zero_testBit]
    cases hb : (G u v && c / 3 == c % 3) <;> simp_all

theorem labD_testBit (G : ℕ → ℕ → Bool) (u v N : ℕ) (s : Sh) :
    (labD G u v s).testBit (2 + N) = false := by
  apply tb_small
  cases s with
  | root => simp [labD]
  | d => simp [labD]
  | ch c => simp only [labD, pLabel]; split_ifs <;> omega
  | lf c b => simp only [labD]; split_ifs <;> omega

theorem bit_iff (h : Dom t a) (h' : Dom t' a') (hv : ∀ j, v (0, j) = a j)
    (hv' : ∀ j, v (1, j) = a' j) :
    (bitT t t').Realize v ↔ bitRaw (instA A) (φ t a) (φ t' a') = true := by
  rcases t with ⟨k, s⟩ | q <;> rcases t' with ⟨k', s'⟩ | q'
  · simp [bitT, φ, bitRaw]
  · have hl := labelAt_inst (G := gA A) (ι_lt (a 0)) (ι_lt (a 1)) (valid_of_dom h)
    have hs := valid_of_dom h
    have hu := ι_lt (a 0)
    have hv1 := ι_lt (a 1)
    have t20 : Nat.testBit 2 0 = false := by decide
    have t21 : Nat.testBit 2 1 = true := by decide
    have hpp : ∀ w < Nat.card A, ∀ x y : A,
        (2 + Nat.card A * w + w = 2 + pr (Nat.card A) (ι x) (ι y) ↔ ι x = w ∧ ι y = w) := by
      intro w hw x y
      have := pr_inj (n := Nat.card A) (u := w) (u' := ι x) hw (ι_lt y)
      unfold pr at this ⊢
      constructor
      · intro h; have := this.mp (by omega); omega
      · intro h; have := this.mpr ⟨h.1.symm, h.2.symm⟩; omega
    cases q' <;> cases k <;> rcases s with _ | _ | c | ⟨c, b⟩ <;>
      simp only [bitT, φ, bitRaw, instA, Nn, hl, lblOf, isData, labelIdx, bitD, bitP, bitDj, labD, labP,
        Bool.false_eq_true, ite_false, ite_true, Formula.realize_bot, Formula.realize_top,
        realize_boolF, Nat.zero_testBit, t20, t21, pLabel_testBit, xv_testBit,
        realize_adjF, realize_eqF, realize_eqCoF, Formula.realize_inf, hv, hv']
    all_goals first
      | (simp only [Bool.and_eq_true, beq_iff_eq, decide_true, Bool.true_and, gA_ι]; tauto)
      | (simp [tb_small _ (by norm_num : 2 < 4)]; done)
      | (rw [tb_small]; · simp
         split_ifs <;> omega)
      | (have hc : c.val < 3 := by simpa [valid, isData] using hs
         rcases (by omega : c.val = 0 ∨ c.val = 1 ∨ c.val = 2) with h0 | h0 | h0 <;>
           simp [h0, wv_testBit, wv1_testBit, pr_inj, ι_lt, wv_mod_two] <;> omega)
      | (fin_cases b <;> simp [hpp _ hu, hpp _ hv1, ι_inj] <;> omega)
  · cases q <;> simp [bitT, φ, bitRaw]
  · cases q <;> simp [bitT, φ, bitRaw]

end Rel

end Map

end Thm14
