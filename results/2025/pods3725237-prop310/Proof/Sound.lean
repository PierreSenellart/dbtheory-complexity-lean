import Proof.Encode
import Proof.PosList

/-!
# From a tiling to a word without errors: the setting

Given a tiling `τ` of the wide corridor of height `h`, its word lists the rows
`0, …, h`, each row the columns in increasing order, each column its bits and its
tile. The positions of the word are *annotated*: `bit k i e` is the bit of element
number `e` of cell `i` of row `k`, `tile k i` its tile, `sep k` the separator after
row `k`. Consecutive annotations are related by `Succ`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open scoped Classical

/-- Annotations of the positions of the word of a tiling. -/
inductive Ann
  | beg
  | bit (k i e : ℕ)
  | tile (k i : ℕ)
  | sep (k : ℕ)
  | fin
  deriving DecidableEq

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The element of index `e`. -/
noncomputable def elD (e : ℕ) : A := (els A).getD e (amin A)

theorem elD_eq {e : ℕ} (he : e < (els A).length) : elD e = (els A)[e] :=
  List.getD_eq_getElem _ _ he

theorem idx_elD {e : ℕ} (he : e < (els A).length) : idx (elD e : A) = e := by
  rw [elD_eq he, idx_els]

theorem elD_idx (a : A) : elD (idx a) = a := by rw [elD_eq (idx_lt a), els_idx]

section Tiling

variable (hlin : IsLinOrd (WTLe (A := A))) (h : ℕ) (τ : ℕ → WPoint A → WPoint A)

/-- The column of index `i`. -/
noncomputable def colD (i : ℕ) : A → Prop := (posL hlin).getD i (fun _ => False)

/-- The tile of cell `i` of row `k`. -/
noncomputable def tileOf (k i : ℕ) : A :=
  match τ k (Sum.inl (colD hlin i)) with
  | Sum.inr t => t
  | Sum.inl _ => amin A

/-- The letter at an annotated position. -/
noncomputable def lbl : Ann → LTag × A
  | .beg => begL A
  | .bit _ i e => (.bit (decide (colD hlin i (elD e))), elD e)
  | .tile k i => (.tile, tileOf hlin τ k i)
  | .sep _ => sepL A
  | .fin => finL A

/-- The successor relation on annotations. -/
inductive Succ : Ann → Ann → Prop
  | beg : Succ .beg (.bit 0 0 0)
  | bitbit (k i e : ℕ) : e + 1 < (els A).length → Succ (.bit k i e) (.bit k i (e + 1))
  | bittile (k i : ℕ) : Succ (.bit k i ((els A).length - 1)) (.tile k i)
  | tilebit (k i : ℕ) : i + 1 < (posL hlin).length → Succ (.tile k i) (.bit k (i + 1) 0)
  | tilesep (k : ℕ) : k < h → Succ (.tile k ((posL hlin).length - 1)) (.sep k)
  | tilefin : Succ (.tile h ((posL hlin).length - 1)) .fin
  | sepbit (k : ℕ) : Succ (.sep k) (.bit (k + 1) 0 0)

/-- The annotations of a cell. -/
def cellAnns (n k i : ℕ) : List Ann := (List.range n).map (.bit k i) ++ [.tile k i]

/-- The annotations of a row. -/
def rowAnns (n N k : ℕ) : List Ann := (List.range N).flatMap (cellAnns n k)

/-- The annotations of the word. -/
def anns (n N h : ℕ) : List Ann :=
  .beg :: (List.range (h + 1)).flatMap fun k => rowAnns n N k ++ [if k < h then .sep k else .fin]

/-! ### The chain of annotations -/

theorem isChain_flatMap_range {β : Type*} {R : β → β → Prop} (f : ℕ → List β) (m : ℕ)
    (hne : ∀ i, f i ≠ [])
    (hin : ∀ i < m, (f i).IsChain R)
    (hbr : ∀ i, i + 1 < m → ∀ x ∈ (f i).getLast?, ∀ y ∈ (f (i + 1)).head?, R x y) :
    ((List.range m).flatMap f).IsChain R ∧
      (0 < m → ((List.range m).flatMap f).head? = (f 0).head? ∧
        ((List.range m).flatMap f).getLast? = (f (m - 1)).getLast?) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hin i (by omega)) (fun i hi => hbr i (by omega))
    refine ⟨List.isChain_append.2 ⟨ih1, hin m (by omega), ?_⟩, fun _ => ?_⟩
    · intro x hx y hy
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hx
      · rw [(ih2 hm).2] at hx
        have := hbr (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at this
        exact this x hx y hy
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · refine ⟨?_, ?_⟩
        · rw [List.head?_append, (ih2 hm).1, List.head?_eq_some_head (hne 0)]
          simp
        · rw [List.getLast?_append, List.getLast?_eq_some_getLast (hne m)]
          simp [List.getLast?_eq_some_getLast (hne m)]

theorem cellAnns_chain (k i : ℕ) :
    (cellAnns (els A).length k i).IsChain (Succ hlin h) ∧
      (cellAnns (els A).length k i).head? = some (.bit k i 0) ∧
      (cellAnns (els A).length k i).getLast? = some (.tile k i) := by
  have hn := els_pos (A := A)
  have := isChain_flatMap_range (R := Succ hlin h) (fun e => [Ann.bit k i e]) (els A).length
    (fun _ => by simp) (fun _ _ => List.isChain_singleton _)
    (fun e he x hx y hy => by
      simp at hx hy; subst hx hy; exact Succ.bitbit k i e he)
  rw [← List.map_eq_flatMap] at this
  obtain ⟨h1, -⟩ := this
  refine ⟨List.isChain_append.2 ⟨h1, List.isChain_singleton _, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    have : ((List.range (els A).length).map (Ann.bit k i)).getLast? =
        some (.bit k i ((els A).length - 1)) := by
      rw [List.getLast?_map, List.getLast?_range, if_neg (by omega)]; rfl
    rw [this] at hx
    simp at hx hy; subst hx hy
    exact Succ.bittile k i
  · simp only [cellAnns, List.head?_append, List.head?_map, List.head?_range,
      if_neg (show (els A).length ≠ 0 by omega)]
    rfl
  · simp [cellAnns]

theorem rowAnns_chain (k : ℕ) :
    (rowAnns (els A).length (posL hlin).length k).IsChain (Succ hlin h) ∧
      (rowAnns (els A).length (posL hlin).length k).head? = some (.bit k 0 0) ∧
      (rowAnns (els A).length (posL hlin).length k).getLast? =
        some (.tile k ((posL hlin).length - 1)) := by
  have hN := posL_length_pos hlin
  obtain ⟨h1, h2⟩ := isChain_flatMap_range (R := Succ hlin h)
    (cellAnns (els A).length k) (posL hlin).length (fun _ => by simp [cellAnns])
    (fun i _ => (cellAnns_chain hlin h k i).1)
    (fun i hi x hx y hy => by
      rw [(cellAnns_chain hlin h k i).2.2] at hx
      rw [(cellAnns_chain hlin h k (i + 1)).2.1] at hy
      simp at hx hy; subst hx hy; exact Succ.tilebit k i hi)
  obtain ⟨h3, h4⟩ := h2 hN
  exact ⟨h1, by rw [rowAnns, h3, (cellAnns_chain hlin h k 0).2.1],
    by rw [rowAnns, h4, (cellAnns_chain hlin h k _).2.2]⟩

theorem anns_chain :
    (anns (els A).length (posL hlin).length h).IsChain (Succ hlin h) ∧
      (anns (els A).length (posL hlin).length h).getLast? = some .fin := by
  let F : ℕ → List Ann := fun k =>
    rowAnns (els A).length (posL hlin).length k ++ [if k < h then .sep k else .fin]
  have hF : ∀ k, k ≤ h → (F k).IsChain (Succ hlin h) ∧ (F k).head? = some (.bit k 0 0) ∧
      (F k).getLast? = some (if k < h then .sep k else .fin) := by
    intro k hk
    obtain ⟨c1, c2, c3⟩ := rowAnns_chain hlin h k
    refine ⟨List.isChain_append.2 ⟨c1, List.isChain_singleton _, ?_⟩, ?_, by simp [F]⟩
    · intro x hx y hy
      rw [c3] at hx
      simp at hx hy; subst hx hy
      split_ifs with hk'
      · exact Succ.tilesep k hk'
      · have : k = h := by omega
        subst this; exact Succ.tilefin
    · simp only [F, List.head?_append, c2]; rfl
  obtain ⟨h1, h2⟩ := isChain_flatMap_range (R := Succ hlin h) F (h + 1) (fun _ => by simp [F])
    (fun k hk => (hF k (by omega)).1)
    (fun k hk x hx y hy => by
      rw [(hF k (by omega)).2.2] at hx
      rw [(hF (k + 1) (by omega)).2.1] at hy
      simp at hx hy; subst hx hy
      rw [if_pos (by omega)]; exact Succ.sepbit k)
  obtain ⟨h3, h4⟩ := h2 (by omega)
  refine ⟨?_, ?_⟩
  · rw [anns, List.isChain_cons]
    refine ⟨fun y hy => ?_, h1⟩
    rw [h3, (hF 0 (by omega)).2.1] at hy
    simp at hy; subst hy; exact Succ.beg
  · rw [Nat.add_sub_cancel] at h4
    rw [anns, List.getLast?_cons, h4, (hF h le_rfl).2.2]
    simp

/-! ### Valid annotations -/

/-- The bounds of the annotations of the word. -/
def AnnOk (n N h : ℕ) : Ann → Prop
  | .bit k i e => k ≤ h ∧ i < N ∧ e < n
  | .tile k i => k ≤ h ∧ i < N
  | .sep k => k < h
  | _ => True

omit [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A] in
theorem annOk_of_mem {n N h : ℕ} {a : Ann} (ha : a ∈ anns n N h) : AnnOk n N h a := by
  simp only [anns, rowAnns, cellAnns, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.mem_append, List.mem_map, List.mem_singleton] at ha
  rcases ha with rfl | ⟨k, hk, (⟨i, hi, (⟨e, he, rfl⟩ | rfl | h0)⟩ | h')⟩
  · trivial
  · exact ⟨by omega, hi, he⟩
  · exact ⟨by omega, hi⟩
  · simp at h0
  · split_ifs at h' with hk' <;> simp at h' <;> subst h' <;> simp [AnnOk, hk']

/-! ### What a tiling gives -/

/-- The facts of a tiling used below, read on cells. -/
structure TilingFacts : Prop where
  tile : ∀ k i, k ≤ h → i < (posL hlin).length →
    τ k (Sum.inl (colD hlin i)) = Sum.inr (tileOf hlin τ k i) ∧ WTTile (tileOf hlin τ k i)
  start : WTStart (tileOf hlin τ 0 0)
  first : ∀ i, 0 < i → i < (posL hlin).length →
    (∃ x, WMFileSeg WTLe WTHasFirst (colD hlin i) x ∧ WTFirst x (tileOf hlin τ 0 i)) ∨
      ((∀ x y, WMFileSeg WTLe WTHasFirst (colD hlin i) x → ¬ WTFirst x y) ∧
        WTBase (tileOf hlin τ 0 i))
  edgeL : ∀ k ≤ h, WTEdgeL (tileOf hlin τ k 0)
  edgeR : ∀ k ≤ h, WTEdgeR (tileOf hlin τ k ((posL hlin).length - 1))
  horiz : ∀ k i, k ≤ h → i + 1 < (posL hlin).length →
    WTHoriz (tileOf hlin τ k i) (tileOf hlin τ k (i + 1))
  vert : ∀ k i, k < h → i < (posL hlin).length →
    WTVert (tileOf hlin τ k i) (tileOf hlin τ (k + 1) i)
  acc : ∃ i < (posL hlin).length, WTAcc (tileOf hlin τ h i)

theorem colD_eq {i : ℕ} (hi : i < (posL hlin).length) : colD hlin i = (posL hlin)[i] :=
  List.getD_eq_getElem _ _ hi

theorem tilingFacts (hτ : (wideTileData A).IsCorridor h τ) : TilingFacts hlin h τ := by
  obtain ⟨htile, hfst, hel, her, hhor, hver, x, hx, hacc⟩ := hτ
  have hN := posL_length_pos hlin
  have htl : ∀ k i, k ≤ h → i < (posL hlin).length →
      τ k (Sum.inl (colD hlin i)) = Sum.inr (tileOf hlin τ k i) ∧ WTTile (tileOf hlin τ k i) := by
    intro k i hk hi
    have := htile k (Sum.inl (colD hlin i)) hk (by rw [colD_eq hlin hi]; exact posL_isPos hlin hi)
    unfold tileOf
    revert this
    rcases τ k (Sum.inl (colD hlin i)) with s | t
    · intro h; exact h.elim
    · intro h; exact ⟨rfl, h⟩
  have hpos : ∀ i (hi : i < (posL hlin).length),
      (wideTileData A).Posn (Sum.inl (colD hlin i)) := fun i hi => by
    rw [colD_eq hlin hi]; exact posL_isPos hlin hi
  refine ⟨htl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (hfst (Sum.inl (colD hlin 0)) (hpos 0 hN)).1
      (by rw [colD_eq hlin hN]; exact (posL_minPos_iff hlin hN).2 rfl)
    rw [(htl 0 0 (by omega) hN).1] at this
    exact this
  · intro i hi0 hi
    have := (hfst (Sum.inl (colD hlin i)) (hpos i hi)).2 (by
      rw [colD_eq hlin hi, posL_minPos_iff hlin hi]; omega)
    rw [(htl 0 i (by omega) hi).1] at this
    rcases this with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨fun x y hseg hf => h1 (Sum.inr y) ⟨x, hseg, hf⟩, h2⟩
  · intro k hk
    have := hel k (Sum.inl (colD hlin 0)) hk
      (by rw [colD_eq hlin hN]; exact (posL_minPos_iff hlin hN).2 rfl)
    rw [(htl k 0 hk hN).1] at this
    exact this
  · intro k hk
    have := her k (Sum.inl (colD hlin ((posL hlin).length - 1))) hk
      (by rw [colD_eq hlin (by omega)]; exact (posL_maxPos_iff hlin (by omega)).2 rfl)
    rw [(htl k _ hk (by omega)).1] at this
    exact this
  · intro k i hk hi
    have := hhor k (Sum.inl (colD hlin i)) (Sum.inl (colD hlin (i + 1))) hk (by
      rw [colD_eq hlin (by omega), colD_eq hlin hi]; exact posL_succPos hlin hi)
    rw [(htl k i hk (by omega)).1, (htl k (i + 1) hk hi).1] at this
    exact this
  · intro k i hk hi
    have := hver k (Sum.inl (colD hlin i)) hk (hpos i hi)
    rw [(htl k i (by omega) hi).1, (htl (k + 1) i (by omega) hi).1] at this
    exact this
  · rcases x with s | t
    · have hs : IsPos s := hx
      refine ⟨idxP hlin s, idxP_lt hlin hs, ?_⟩
      have e : colD hlin (idxP hlin s) = s := by
        rw [colD_eq hlin (idxP_lt hlin hs), posL_idxP hlin hs]
      have := (htl h (idxP hlin s) le_rfl (idxP_lt hlin hs)).1
      rw [e] at this
      rw [this] at hacc
      exact hacc
    · exact hx.elim

/-! ### The word of the tiling is in `K₀` -/

theorem path_chain {α σ : Type*} {M : NFA α σ} {R : Ann → Ann → Prop} (st : Ann → σ)
    (lb : Ann → α) : ∀ (rest : List Ann) (a : Ann), (a :: rest).IsChain R →
    (∀ x y, R x y → x ∈ a :: rest → st y ∈ M.step (st x) (lb y)) →
    NPath M (st a) (rest.map lb) (st ((a :: rest).getLast (by simp))) := by
  intro rest
  induction rest with
  | nil => intro a _ _; exact .nil _
  | cons b rest ih =>
    intro a hc hst
    rw [List.isChain_cons_cons] at hc
    refine .cons (hst a b hc.1 (by simp)) ?_
    have := ih b hc.2 (fun x y hxy hx => hst x y hxy (List.mem_cons_of_mem _ hx))
    simpa using this

theorem colD_isPos (i : ℕ) : IsPos (colD hlin i) := by
  by_cases hi : i < (posL hlin).length
  · rw [colD_eq hlin hi]; exact posL_isPos hlin hi
  · unfold colD; rw [List.getD_eq_default _ _ (by omega)]; exact empty_isPos

theorem elD_zero : (elD 0 : A) = amin A := by rw [elD_eq els_pos, els_zero]

theorem elD_last : (elD ((els A).length - 1) : A) = amax A := by
  rw [elD_eq (by have := els_pos (A := A); omega), els_last]

theorem aNext_elD {e : ℕ} (he : e + 1 < (els A).length) : ANext (elD e : A) (elD (e + 1)) := by
  rw [elD_eq (by omega), elD_eq he]; exact aNext_els e he

/-- The word of the tiling. -/
noncomputable def word : List (LTag × A) :=
  (anns (els A).length (posL hlin).length h).map (lbl hlin τ)

/-- The states of the run of `K` on the word. -/
noncomputable def stK : Ann → STag × A
  | .beg => (.qB, amin A)
  | .bit _ _ e => if e + 1 < (els A).length then (.qB, elD (e + 1)) else (.qT, amin A)
  | .tile _ i => if i + 1 < (posL hlin).length then (.qB, amin A) else (.qE, amin A)
  | .sep _ => (.qB, amin A)
  | .fin => (.qF, amin A)

theorem stK_bit_step (k i e : ℕ) (he : e < (els A).length) {T : STag × A}
    (hT : T = (if e + 1 < (els A).length then (.qB, elD (e + 1)) else (.qT, amin A))) :
    T ∈ (nfa A .K (amin A)).step (.qB, elD e) (lbl hlin τ (.bit k i e)) := by
  have hb : decide (colD hlin i (elD e)) = true → Dg (elD e : A) := fun h =>
    colD_isPos hlin i _ (of_decide_eq_true h)
  subst hT
  split_ifs with h1
  · exact mkStep (.kbit _) rfl rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) ⟨rfl, aNext_elD h1, hb⟩
  · have : e = (els A).length - 1 := by omega
    subst this
    exact mkStep (.kbitL _) rfl rfl (Or.inl rfl) (Or.inl rfl) (okS_amin _) ⟨rfl, elD_last, hb⟩

theorem word_mem_K0 (hT : TilingFacts hlin h τ) : word hlin h τ ∈ K0 A := by
  obtain ⟨hc, hlast⟩ := anns_chain hlin h
  have hN := posL_length_pos hlin
  have hn := els_pos (A := A)
  have hstep : ∀ a a', Succ hlin h a a' → a ∈ anns (els A).length (posL hlin).length h →
      stK hlin a' ∈ (nfa A .K (amin A)).step (stK hlin a) (lbl hlin τ a') := by
    intro a a' hs ha
    have hok := annOk_of_mem ha
    cases hs with
    | beg =>
      have := stK_bit_step hlin τ 0 0 0 hn (T := stK hlin (.bit 0 0 0)) rfl
      rwa [elD_zero] at this
    | bitbit k i e he =>
      simp only [stK, if_pos he]
      exact stK_bit_step hlin τ k i (e + 1) he rfl
    | bittile k i =>
      have hT' := (hT.tile k i hok.1 hok.2.1).2
      simp only [stK, if_neg (show ¬ ((els A).length - 1 + 1 < (els A).length) by omega)]
      split_ifs with h1
      · exact mkStep .ktile rfl rfl (okS_amin _) (Or.inl rfl) (okS_amin _) ⟨hT', rfl⟩
      · exact mkStep .ktileE rfl rfl (okS_amin _) (Or.inl rfl) (okS_amin _) hT'
    | tilebit k i hi =>
      have := stK_bit_step hlin τ k (i + 1) 0 hn (T := stK hlin (.bit k (i + 1) 0)) rfl
      simp only [stK, if_pos hi]
      rwa [elD_zero] at this
    | tilesep k hk =>
      simp only [stK, if_neg (show ¬ ((posL hlin).length - 1 + 1 < (posL hlin).length) by omega)]
      exact mkStep .ksep rfl rfl (okS_amin _) (okL_amin _) (okS_amin _) rfl
    | tilefin =>
      simp only [stK, if_neg (show ¬ ((posL hlin).length - 1 + 1 < (posL hlin).length) by omega)]
      exact mkStep .kfin rfl rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial
    | sepbit k =>
      have := stK_bit_step hlin τ (k + 1) 0 0 hn (T := stK hlin (.bit (k + 1) 0 0)) rfl
      rwa [elD_zero] at this
  have e : (anns (els A).length (posL hlin).length h).getLast (by simp [anns]) = .fin := by
    have := List.getLast?_eq_some_getLast (l := anns (els A).length (posL hlin).length h)
      (by simp [anns])
    rw [hlast] at this
    exact (Option.some_injective _ this).symm
  unfold anns at hc hstep e
  have key := path_chain (M := nfa A .K (amin A)) (R := Succ hlin h) (stK hlin) (lbl hlin τ) _
    .beg hc hstep
  rw [e] at key
  unfold word anns
  rw [List.map_cons]
  exact .cons (r := stK hlin .beg) (mkStep .kbeg rfl rfl (okS_amin _) (okL_amin _)
    (okS_amin _) rfl) key

end Tiling

end Proof
