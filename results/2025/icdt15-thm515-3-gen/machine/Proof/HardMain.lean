import Proof.HardCorrect

/-!
# Correctness of the hardness reduction: main equivalence
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

/-- `x` is an assignment of the existential variables making the matrix true for all values of
the universal ones. -/
def Good (a : PrenexQBF) (x : ℕ → Bool) : Prop :=
  ∀ τ : ℕ → Bool, (∀ v ∈ Xp a, τ v = x v) → a.matrix.eval τ = true

/-- The evaluation map from the elements of the positive example to `{0, 1}`. -/
def fval (a : PrenexQBF) (τ : ℕ → Bool) (dv : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then dv else if n % 2 = 1 then b2n (τ ((n - 3) / 2))
  else b2n (nodeVal τ a.matrix 0 ((n - 2) / 2))

theorem fval_ev (a : PrenexQBF) (τ : ℕ → Bool) (dv v : ℕ) : fval a τ dv (ev v) = b2n (τ v) := by
  unfold fval ev
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr; omega

theorem fval_nd (a : PrenexQBF) (τ : ℕ → Bool) (dv i : ℕ) :
    fval a τ dv (nd i) = b2n (nodeVal τ a.matrix 0 i) := by
  unfold fval nd
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr; omega

theorem fval_u (a : PrenexQBF) (τ : ℕ → Bool) (dv : ℕ) : fval a τ dv u = 0 := by
  simp [fval, u]

theorem fval_dd (a : PrenexQBF) (τ : ℕ → Bool) (dv : ℕ) : fval a τ dv dd = dv := by
  simp [fval, dd]

theorem pos_mem_red (a : PrenexQBF) : (⟨posFacts a, []⟩ : DataExample) ∈ (red a).pos := by
  simp [red]

theorem b_mem_red (a : PrenexQBF) : (⟨bFacts a, []⟩ : DataExample) ∈ (red a).neg := by
  simp [red]

theorem n_mem_red {a : PrenexQBF} {K : List ℕ} (hK : K ∈ classes a) :
    (⟨nFacts a K, []⟩ : DataExample) ∈ (red a).neg := by
  simp only [red, List.mem_cons, List.mem_map]
  exact Or.inr ⟨K, hK, rfl⟩

theorem pos_hom {a : PrenexQBF} {p : CQ} (_hp : InLanguage (red a) p)
    (hf : Fits p (red a).pos (red a).neg) :
    ∃ h, ∀ α ∈ p.body, renameAtom h α ∈ posFacts a := by
  obtain ⟨h, hh, -⟩ := hf.1 _ (pos_mem_red a)
  exact ⟨h, fun α hα => List.mem_toFinset.mp (hh α hα)⟩

theorem nr_of_fits {a : PrenexQBF} {p : CQ} (hp : InLanguage (red a) p)
    (hf : Fits p (red a).pos (red a).neg) {C : Finset Atom} (hC : IsCoreOf p C) :
    ∀ α ∈ C, NR α := by
  obtain ⟨h, hh⟩ := pos_hom hp hf
  intro α hα
  have hα' : α ∈ p.body := List.mem_toFinset.mp (hC.1 hα)
  exact NR.of_rename (NR_posFacts a _ (hh α hα'))

/-- A CQ answering via a core: if the core maps to `J`, the CQ answers on `J`. -/
theorem answers_of_core {p : CQ} {C : Finset Atom} (hC : IsCoreOf p C) {g : ℕ → ℕ}
    {J : Finset Atom} (hans : p.answer = []) (hg : ∀ α ∈ C, renameAtom g α ∈ J) :
    Answers p J [] := by
  obtain ⟨h, hh⟩ := hC.2.2.1
  rw [answers_iff_isHom]
  refine ⟨g ∘ h, hh.comp ⟨hg, by simp [hans]⟩⟩

theorem meets_of_fits {a : PrenexQBF} {p : CQ} (hp : InLanguage (red a) p)
    (hf : Fits p (red a).pos (red a).neg) {C : Finset Atom} (hC : IsCoreOf p C) :
    ∀ K ∈ classes a, ∃ α ∈ C, α.1 ∈ K := by
  intro K hK
  by_contra hno
  push Not at hno
  apply hf.2 _ (n_mem_red hK)
  refine answers_of_core hC (answer_eq_nil hp) (g := fun _ => 0) fun α hα => ?_
  have hα' : α ∈ p.body := List.mem_toFinset.mp (hC.1 hα)
  have ht := mem_table_of_inLanguage hp α hα'
  simp only [List.mem_toFinset, nFacts, List.mem_map, List.mem_filter]
  refine ⟨(α.1, α.2.length), ⟨ht, by simp [hno α hα]⟩, ?_⟩
  simp [zeroAtom, renameAtom, List.map_const']

/-- A fitting CQ with a core of at most `|classes|` atoms yields a good assignment. -/
theorem good_of_small {a : PrenexQBF} (hqf : a.matrix.QuantifierFree) {p : CQ}
    (hp : InLanguage (red a) p) (hf : Fits p (red a).pos (red a).neg) {C : Finset Atom}
    (hC : IsCoreOf p C) (hcard : C.card ≤ (classes a).length) : ∃ x, Good a x := by
  classical
  have hmeet := meets_of_fits hp hf hC
  have huniq := (card_classes (nodup_classes a)
    (fun K hK K' hK' s hs hs' => classes_disjoint hK hK' hs hs') hmeet).2 hcard
  obtain ⟨h, hh⟩ := pos_hom hp hf
  let x : ℕ → Bool := fun v => decide (∃ α ∈ C, α.1 = symT v)
  refine ⟨x, fun τ hτ => ?_⟩
  by_contra hM
  simp only [Bool.not_eq_true] at hM
  let dv : ℕ := if ∃ α ∈ C, α.1 = 1 then 1 else 0
  apply hf.2 _ (b_mem_red a)
  refine answers_of_core hC (answer_eq_nil hp) (g := fval a τ dv ∘ h) fun α hα => ?_
  have hα' : α ∈ p.body := List.mem_toFinset.mp (hC.1 hα)
  have hβ := hh α hα'
  rw [← renameAtom_renameAtom, List.mem_toFinset]
  have hfst : (renameAtom h α).1 = α.1 := rfl
  generalize renameAtom h α = β at hβ hfst
  simp only [posFacts, gadget_eq, List.mem_append, List.mem_cons, List.mem_flatMap] at hβ
  rcases hβ with hβ | rfl | rfl | rfl | ⟨v, hv, hβ⟩
  · have := gad_complete τ (fval a τ dv) (fval_u a τ dv) (fval_ev a τ dv) a.matrix 0 hqf
      (aligned_root a) (fun i _ _ => fval_nd a τ dv i) β hβ
    simp only [bFacts, List.mem_append]; exact Or.inl this
  · simp only [rootFact, renameAtom, List.map_cons, List.map_nil, fval_nd, fval_u]
    rw [nodeVal_self _ _ _ hqf, hM]
    rw [mem_bFacts_small (by norm_num)]; simp [bFixed, b2n]
  · have hd : dv = 1 := if_pos ⟨α, hα, by simpa [dumT] using hfst.symm⟩
    simp only [dumT, renameAtom, List.map_cons, List.map_nil, fval_dd, fval_u, hd]
    rw [mem_bFacts_small (by norm_num)]; simp [bFixed]
  · have hd : dv = 0 := by
      refine if_neg ?_
      rintro ⟨α', hα', h1⟩
      have := huniq [1, 2] (by simp [classes]) α' hα' α hα (by simp [h1])
        (by rw [← hfst]; simp [dumF])
      rw [this, ← hfst] at h1
      simp [dumF] at h1
    simp only [dumF, renameAtom, List.map_cons, List.map_nil, fval_dd, fval_u, hd]
    rw [mem_bFacts_small (by norm_num)]; simp [bFixed]
  · have hcls : [symT v, symF v] ∈ classes a := by
      simp only [classes, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
    have hlit : ∀ l : List ℕ, (symT v, l) ∈ bLits v → (symT v, l) ∈ bFacts a := by
      intro l hl; simp only [bFacts, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inr ⟨v, hv, hl⟩)
    have hlitF : ∀ l : List ℕ, (symF v, l) ∈ bLits v → (symF v, l) ∈ bFacts a := by
      intro l hl; simp only [bFacts, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inr ⟨v, hv, hl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl
    · have hx : x v = true := decide_eq_true ⟨α, hα, by simpa [litT] using hfst.symm⟩
      have htv : τ v = true := (hτ v hv).trans hx
      simp only [litT, renameAtom, List.map_cons, List.map_nil, fval_ev, fval_u, htv]
      exact hlit _ (by simp [bLits, b2n])
    · have hx : x v = false := by
        refine decide_eq_false ?_
        rintro ⟨α', hα', h1⟩
        have := huniq _ hcls α' hα' α hα (by simp [h1])
          (by rw [← hfst]; simp [litF])
        rw [this, ← hfst] at h1
        simp [litF, symT, symF] at h1
      have htv : τ v = false := (hτ v hv).trans hx
      simp only [litF, renameAtom, List.map_cons, List.map_nil, fval_ev, fval_u, htv]
      exact hlitF _ (by simp [bLits, b2n])

theorem value_of_fits {a : PrenexQBF} {p : CQ} (hp : InLanguage (red a) p)
    (hf : Fits p (red a).pos (red a).neg) {n : ℕ} (hn : n ∈ editDistValues (qmax a) p) :
    ∃ C, IsCoreOf p C ∧ n = (qF a).card + C.card := by
  obtain ⟨C1, C2, ρ, h1, h2, -, rfl⟩ := hn
  rw [eq_qF_of_isCoreOf h1]
  exact ⟨C2, h2, card_symmDiff_qF (nr_of_fits hp hf h2) ρ⟩

theorem editDist_nonempty {a : PrenexQBF} {p : CQ} (hp : InLanguage (red a) p) :
    (editDistValues (qmax a) p).Nonempty := by
  obtain ⟨C, hC⟩ := exists_isCoreOf p
  exact ⟨_, qF a, C, 1, isCoreOf_qF a, hC, by simp [answer_eq_nil hp, qmax], rfl⟩

theorem length_gadgetOf_toks (a : PrenexQBF) : (gadgetOf (toks a)).length = (toks a).length := by
  rw [gadget_eq, length_gad]; rfl

theorem card_canonical_cand (a : PrenexQBF) :
    (canonicalFacts (cand a)).card = (classes a).length + 1 := by
  rw [canonicalFacts, List.toFinset_card_of_nodup (List.Nodup.of_map _ (nodup_map_fst_cand a)),
    length_classes]
  simp only [cand, List.length_append, length_gadgetOf_toks, List.length_cons, List.length_map]
  omega

theorem editDist_cand (a : PrenexQBF) :
    editDist (qmax a) (cand a) = (qF a).card + (classes a).length + 1 := by
  have hall : ∀ n ∈ editDistValues (qmax a) (cand a), n = (qF a).card + (classes a).length + 1 := by
    intro n hn
    obtain ⟨C, hC, rfl⟩ := value_of_fits (inLanguage_cand a) (fits_cand a) hn
    have : C = canonicalFacts (cand a) :=
      eq_of_isHom_of_nodup (sym_unique_of_nodup (nodup_map_fst_cand a)) hC.1 hC.2.2.1.choose_spec
    rw [this, card_canonical_cand]; omega
  obtain ⟨n, hn⟩ := editDist_nonempty (inLanguage_cand a)
  rw [editDist, ← hall n hn]
  exact le_antisymm (Nat.sInf_le hn) (le_csInf ⟨n, hn⟩ fun m hm => (hall m hm).trans (hall n hn).symm |>.ge)

/-! ## The witness CQ of a good assignment -/

/-- The CQ selecting the literals of `x`. -/
def candX (a : PrenexQBF) (x : ℕ → Bool) : CQ :=
  ⟨[], gadgetOf (toks a) ++ (rootFact :: dumT :: (Xp a).map fun v => if x v then litT v else litF v)⟩

theorem candX_sub_posFacts (a : PrenexQBF) (x : ℕ → Bool) :
    ∀ α ∈ (candX a x).body, α ∈ posFacts a := by
  intro α hα
  simp only [candX, List.mem_append, List.mem_cons, List.mem_map] at hα
  rcases hα with hα | rfl | rfl | ⟨v, hv, rfl⟩
  · simpa [posFacts] using Or.inl hα
  · simp [posFacts]
  · simp [posFacts]
  · split
    · exact litT_mem_posFacts hv
    · exact litF_mem_posFacts hv

theorem candX_meets (a : PrenexQBF) (x : ℕ → Bool) :
    ∀ K ∈ classes a, ∃ α ∈ (candX a x).body, α.1 ∈ K := by
  intro K hK
  simp only [classes, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hK
  rcases hK with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩
  · exact ⟨rootFact, by simp [candX], by simp [rootFact]⟩
  · exact ⟨dumT, by simp [candX], by simp [dumT]⟩
  · obtain ⟨α, hα, he⟩ := symS_mem_gad a hi
    exact ⟨α, by simp [candX, gadget_eq, hα], by simp [he]⟩
  · refine ⟨if x v then litT v else litF v, ?_, ?_⟩
    · simp only [candX, List.mem_append, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
    · split <;> simp [litT, litF]

theorem fits_candX {a : PrenexQBF} (hqf : a.matrix.QuantifierFree) {x : ℕ → Bool}
    (hx : Good a x) : Fits (candX a x) (red a).pos (red a).neg := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · simp only [red, List.mem_singleton] at he; subst he
    exact ⟨id, fun α hα => by simpa using candX_sub_posFacts a x α hα, by simp [candX]⟩
  · simp only [red, List.mem_cons] at he
    rcases he with rfl | he
    · rintro ⟨g, hg, -⟩
      have hg' : ∀ α ∈ (candX a x).body, renameAtom g α ∈ bFacts a :=
        fun α hα => List.mem_toFinset.mp (hg α hα)
      have hsound := gad_sound g a.matrix 0 hqf (aligned_root a) fun α hα => by
        obtain ⟨i, -, -, hi⟩ := fst_mem_gad hα
        have := hg' α (by simp [candX, gadget_eq, hα])
        obtain ⟨α1, α2⟩ := α
        simp only at hi; subst hi
        exact mem_bFacts_symS this
      have hroot := hg' rootFact (by simp [candX])
      simp only [rootFact, renameAtom, List.map_cons, List.map_nil] at hroot
      rw [mem_bFacts_small (by norm_num)] at hroot
      simp only [bFixed, List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil,
        or_false] at hroot
      have hg0 : g (nd 0) = 0 := by omega
      rw [hg0] at hsound
      have hev := hx (fun v => decide (g (ev v) = 1)) fun v hv => by
        by_cases hxv : x v = true
        · have := hg' (litT v) (by
            simp only [candX, List.mem_append, List.mem_cons, List.mem_map]
            exact Or.inr (Or.inr (Or.inr ⟨v, hv, by simp [hxv]⟩)))
          simp only [litT, renameAtom, List.map_cons, List.map_nil] at this
          have h1 : g (ev v) = 1 := by
            rcases mem_bFacts_symT this with h | h <;> simp only [List.cons.injEq] at h <;> exact h.1
          simp [h1, hxv]
        · have := hg' (litF v) (by
            simp only [candX, List.mem_append, List.mem_cons, List.mem_map]
            exact Or.inr (Or.inr (Or.inr ⟨v, hv, by simp [hxv]⟩)))
          simp only [litF, renameAtom, List.map_cons, List.map_nil] at this
          simp only [Bool.not_eq_true] at hxv
          have h1 : g (ev v) = 0 := by
            rcases mem_bFacts_symF this with h | h <;> simp only [List.cons.injEq] at h <;> exact h.1
          simp [h1, hxv]
      rw [hev] at hsound
      simp [b2n] at hsound
    · exact not_answers_classes (candX_meets a x) e he

theorem card_canonical_candX (a : PrenexQBF) (x : ℕ → Bool) :
    (canonicalFacts (candX a x)).card ≤ (classes a).length := by
  refine (List.toFinset_card_le _).trans ?_
  rw [length_classes]
  simp only [candX, List.length_append, length_gadgetOf_toks, List.length_cons, List.length_map]
  omega

theorem card_symmDiff_le' (A B : Finset Atom) : (symmDiff A B).card ≤ A.card + B.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le A B)

theorem editDist_candX_le (a : PrenexQBF) (x : ℕ → Bool) :
    editDist (qmax a) (candX a x) ≤ (qF a).card + (classes a).length := by
  obtain ⟨C, hC⟩ := exists_isCoreOf (candX a x)
  have hmem : (symmDiff (qF a) (C.image (renameAtom (1 : Equiv.Perm ℕ)))).card ∈
      editDistValues (qmax a) (candX a x) :=
    ⟨qF a, C, 1, isCoreOf_qF a, hC, by simp [candX, qmax], rfl⟩
  refine (Nat.sInf_le hmem).trans ?_
  have h1 : C.image (renameAtom (1 : Equiv.Perm ℕ)) = C := by
    rw [Equiv.Perm.coe_one]
    have : renameAtom id = id := funext renameAtom_id
    rw [this, Finset.image_id]
  rw [h1]
  refine (card_symmDiff_le' _ _).trans ?_
  have := (Finset.card_le_card hC.1).trans (card_canonical_candX a x)
  omega

/-! ## The main equivalence -/

theorem isYes_red_iff (a : PrenexQBF) (hqf : a.matrix.QuantifierFree) :
    IsYes (red a) ↔ ¬ ∃ x, Good a x := by
  constructor
  · rintro ⟨-, -, -, hno⟩ ⟨x, hx⟩
    apply hno
    refine ⟨candX a x, inLanguage_of_subset_posFacts rfl (candX_sub_posFacts a x),
      ⟨fits_candX hqf hx, contained_qmax
        (inLanguage_of_subset_posFacts rfl (candX_sub_posFacts a x))⟩, ?_⟩
    have h1 := editDist_candX_le a x
    have h2 := editDist_cand a
    change editDist (qmax a) (candX a x) ≤ editDist (qmax a) (cand a) ∧
      ¬ editDist (qmax a) (cand a) ≤ editDist (qmax a) (candX a x)
    omega
  · intro hno
    refine ⟨wellFormed_red a, inLanguage_cand a,
      ⟨fits_cand a, contained_qmax (inLanguage_cand a)⟩, ?_⟩
    rintro ⟨p, hp, ⟨hf, -⟩, hlt⟩
    apply hlt.2
    change editDist (qmax a) (cand a) ≤ editDist (qmax a) p
    rw [editDist_cand]
    refine le_csInf (editDist_nonempty hp) fun n hn => ?_
    obtain ⟨C, hC, rfl⟩ := value_of_fits hp hf hn
    by_contra hlt'
    exact hno (good_of_small hqf hp hf hC (by omega))

/-! ## The quantified formula -/

theorem formula_true_iff (a : PrenexQBF) (hwf : a.WellFormed 2) :
    (a.formula true).eval (fun _ => false) = true ↔ ∃ x, Good a x := by
  obtain ⟨hlen, -, hfv⟩ := hwf
  obtain ⟨X, Y, hb⟩ : ∃ X Y, a.blocks = [X, Y] := by
    match h : a.blocks, hlen with
    | [X, Y], _ => exact ⟨X, Y, rfl⟩
  have hX : Xs a = X := by simp [Xs, hb]
  have hY : Ys a = Y := by simp [Ys, hb]
  have hform : a.formula true = QBF.exs X (QBF.alls Y a.matrix) := by
    simp [PrenexQBF.formula, hb, QBF.blocks]
  rw [hb] at hfv
  rw [hform, QBF.eval_exs_eq_true_iff]
  constructor
  · rintro ⟨τ1, -, h⟩
    rw [QBF.eval_alls_eq_true_iff] at h
    refine ⟨τ1, fun τ hτ => ?_⟩
    classical
    let τ2 : ℕ → Bool := fun z => if z ∈ Y then τ z else τ1 z
    have h2 := h τ2 fun z hz => by simp [τ2, hz]
    rw [← h2]
    refine QBF.eval_congr fun w hw => ?_
    have hw' := hfv hw
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_toFinset,
      List.mem_append] at hw'
    by_cases hwY : w ∈ Y
    · simp [τ2, hwY]
    · have hwX : w ∈ X := hw'.resolve_right hwY
      have : w ∈ Xp a := mem_Xp.mpr ⟨hX ▸ hwX, hY ▸ hwY⟩
      simp only [τ2, hwY, if_false]
      exact hτ w this
  · rintro ⟨x, hx⟩
    classical
    refine ⟨fun z => if z ∈ X then x z else false, fun z hz => by simp [hz], ?_⟩
    rw [QBF.eval_alls_eq_true_iff]
    intro τ2 hτ2
    refine hx τ2 fun v hv => ?_
    obtain ⟨hvX, hvY⟩ := mem_Xp.mp hv
    rw [hX] at hvX; rw [hY] at hvY
    rw [hτ2 v hvY]
    simp [hvX]

end Hard
