import Proof.ValidEnc

/-!
# Valid rows are corridor tilings

Valid rows describe a tiling of the wide corridor, and every tiling of the wide
corridor is described by valid rows.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

open Classical

/-! ### The order of the wide tile system -/

theorem lin_of_wf (h : IsLinOrd (wideTileData A).Le) : IsLinOrd (WTLe (A := A)) :=
  ⟨fun a => h.1 (Sum.inr a), fun a b c => h.2.1 (Sum.inr a) (Sum.inr b) (Sum.inr c),
    fun a b h1 h2 => Sum.inr_injective (h.2.2.1 (Sum.inr a) (Sum.inr b) h1 h2),
    fun a b => h.2.2.2 (Sum.inr a) (Sum.inr b)⟩

theorem wf_of_lin [Finite A] (h : IsLinOrd (WTLe (A := A))) : (wideTileData A).WellFormed := by
  have hs := isLinOrd_wmSetLe h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨Sum.inl fun _ => False, fun _ hc => hc.elim⟩⟩
  · rintro (s | x)
    · exact hs.1 s
    · exact h.1 x
  · rintro (s | x) (t | y) (u | z) h1 h2 <;>
      first
        | exact trivial
        | exact False.elim h1
        | exact False.elim h2
        | exact hs.2.1 _ _ _ h1 h2
        | exact h.2.1 _ _ _ h1 h2
  · rintro (s | x) (t | y) h1 h2 <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact congrArg Sum.inl (hs.2.2.1 _ _ h1 h2)
        | exact congrArg Sum.inr (h.2.2.1 _ _ h1 h2)
  · rintro (s | x) (t | y)
    · exact hs.2.2.2 s t
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact h.2.2.2 x y

/-! ### The bottom row -/

section First

variable [Finite A] (hl : IsLinOrd (WTLe (A := A)))
include hl

theorem fileSeg_unique {s : A → Prop} {x x' : A} (hx : WTHasFirst x) (hx' : WTHasFirst x')
    (h : WMFileSeg WTLe WTHasFirst s x) (h' : WMFileSeg WTLe WTHasFirst s x') : x = x' := by
  have h1 : s x := (h x).mpr ⟨hl.1 x, hx⟩
  have h2 : s x' := (h' x').mpr ⟨hl.1 x', hx'⟩
  exact hl.2.2.1 _ _ ((h' x).mp h1).1 ((h x').mp h2).1

/-- From valid rows to the bottom row of a tiling. -/
theorem firstTile_of {s : A → Prop} (hs : Posn s) (hne : ∃ x, s x) {β : Cell A} (hβ : addr β = s)
    (hfb : ¬FirstBad β) {a : A} (ha : (β a).2 = true) :
    (wideTileData A).FirstTile (Sum.inl s) (Sum.inr a) := by
  have hsa : ∀ y, s y ↔ (WTDig y ∧ (β y).1 = true) := fun y => by rw [← hβ]; rfl
  by_cases hex : ∃ x, WTHasFirst x ∧ WMFileSeg WTLe WTHasFirst s x
  · obtain ⟨x, hx, hseg⟩ := hex
    left
    refine ⟨x, hseg, ?_⟩
    by_contra hc
    exact hfb (Or.inr (Or.inl ⟨x, hx, fun y => (hsa y).symm.trans (hseg y), a, ha, hc⟩))
  · right
    refine ⟨?_, ?_⟩
    · rintro (t | t) ht
      · exact ht
      · obtain ⟨x, hseg, hf⟩ := ht
        exact hex ⟨x, ⟨t, hf⟩, hseg⟩
    · by_contra hc
      apply hfb (Or.inr (Or.inr ⟨?_, a, ha, hc⟩))
      obtain ⟨y, hy, hmax⟩ := exists_greatest hl hne
      by_cases hfy : WTHasFirst y
      · have hnseg : ¬WMFileSeg WTLe WTHasFirst s y := fun h => hex ⟨y, hfy, h⟩
        unfold WMFileSeg at hnseg
        push_neg at hnseg
        obtain ⟨z, hz⟩ := hnseg
        rcases hz with ⟨hsz, hz⟩ | ⟨hsz, hz1, hz2⟩
        · exact ⟨z, (hsa z).mp hsz, Or.inl fun hfz => hz (hmax z hsz) hfz⟩
        · refine ⟨y, (hsa y).mp hy, Or.inr ⟨z, ⟨hz1, fun h => ?_⟩, hz2, fun h' => hsz ((hsa z).mpr h')⟩⟩
          have : z = y := hl.2.2.1 _ _ hz1 h
          exact hsz (this ▸ hy)
      · exact ⟨y, (hsa y).mp hy, Or.inl hfy⟩

/-- From the bottom row of a tiling to valid rows. -/
theorem not_firstBad_of {s : A → Prop} {β : Cell A} (hβ : addr β = s) {a0 : A}
    (hm : ∀ a, (β a).2 = true ↔ a = a0)
    (hmin : (∀ x, ¬s x) → WTStart a0)
    (hft : (∃ x, s x) → (wideTileData A).FirstTile (Sum.inl s) (Sum.inr a0)) :
    ¬FirstBad β := by
  have hsa : ∀ y, s y ↔ (WTDig y ∧ (β y).1 = true) := fun y => by rw [← hβ]; rfl
  rintro (⟨h0, a, ha, hna⟩ | ⟨x, hx, hseg, a, ha, hna⟩ | ⟨⟨y, hy, hw⟩, a, ha, hna⟩)
  · rw [(hm a).mp ha] at hna
    exact hna (hmin fun x hx => by
      have := (hsa x).mp hx
      rw [h0 x this.1] at this; simp at this)
  · rw [(hm a).mp ha] at hna
    have hseg' : WMFileSeg WTLe WTHasFirst s x := fun y => (hsa y).trans (hseg y)
    have hxs : s x := (hseg' x).mpr ⟨hl.1 x, hx⟩
    rcases hft ⟨x, hxs⟩ with ⟨x', hseg'', hf⟩ | ⟨hno, -⟩
    · have := fileSeg_unique hl hx ⟨a0, hf⟩ hseg' hseg''
      subst this
      exact hna hf
    · obtain ⟨t, ht⟩ := hx
      exact hno (Sum.inr t) ⟨x, hseg', ht⟩
  · rw [(hm a).mp ha] at hna
    have hys : s y := (hsa y).mpr hy
    rcases hft ⟨y, hys⟩ with ⟨x', hseg'', hf⟩ | ⟨-, hb⟩
    · have hy' := (hseg'' y).mp hys
      rcases hw with hw | ⟨z, hzy, hz, hzs⟩
      · exact hw hy'.2
      · exact hzs ((hsa z).mp ((hseg'' z).mpr ⟨hl.2.1 _ _ _ hzy.1 hy'.1, hz⟩))
    · exact hna hb

end First

end Proof

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

open Classical

/-! ### From valid rows to a tiling -/

section T1

variable [Finite A] (hl : IsLinOrd (WTLe (A := A))) {rows : List (List (Cell A))}
  (hv : ValidRows rows)

/-- The cell of a row at a column. -/
noncomputable def cellAt (rows : List (List (Cell A))) (k : ℕ) (s : A → Prop) : Cell A :=
  if h : ∃ β ∈ rows.getD k [], addr β = s then h.choose else fun _ => (false, false)

include hl hv

theorem cellAt_spec {k : ℕ} (hk : k < rows.length) {s : A → Prop} (hs : Posn s) :
    cellAt rows k s ∈ rows[k] ∧ addr (cellAt rows k s) = s := by
  have hch := hv.chain rows[k] (List.getElem_mem hk)
  obtain ⟨i, hi, he⟩ := chain_mem hl hch s hs
  have hi' : i < rows[k].length := by simpa using hi
  have hex : ∃ β ∈ rows.getD k [], addr β = s :=
    ⟨rows[k][i], by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _, by simpa using he⟩
  unfold cellAt
  rw [dif_pos hex]
  have key : ∀ β, β ∈ rows.getD k [] → β ∈ rows[k] := fun β h => by
    rwa [List.getD_eq_getElem _ _ hk] at h
  exact ⟨key _ hex.choose_spec.1, hex.choose_spec.2⟩

theorem cellAt_unique {k : ℕ} (hk : k < rows.length) {β : Cell A} (hβ : β ∈ rows[k]) :
    cellAt rows k (addr β) = β := by
  have hs : Posn (addr β) := fun a ha => ha.1
  obtain ⟨h1, h2⟩ := cellAt_spec hl hv hk hs
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hβ
  have hch := hv.chain rows[k] (List.getElem_mem hk)
  have := chain_inj hl hch (i := i) (j := j) (by simpa using hi) (by simpa using hj)
    (by simp only [List.getElem_map]; rw [hie, h2])
  subst this
  exact hie.symm

omit hl hv in
/-- The tile chosen in a cell: an accepting one if there is one. -/
noncomputable def pick (a0 : A) (β : Cell A) : A :=
  if h : ∃ a, (β a).2 = true ∧ WTAcc a then h.choose
  else if h' : ∃ a, (β a).2 = true then h'.choose else a0

omit hl hv in
theorem pick_marked (a0 : A) (β : Cell A) (h : ∃ a, (β a).2 = true) : (β (pick a0 β)).2 = true := by
  unfold pick
  split_ifs with h1
  · exact h1.choose_spec.1
  · exact h.choose_spec

omit hl hv in
theorem pick_acc (a0 : A) (β : Cell A) (h : ∃ a, (β a).2 = true ∧ WTAcc a) : WTAcc (pick a0 β) := by
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec.2

omit hl hv in
/-- The tiling. -/
noncomputable def tauOf (rows : List (List (Cell A))) (a0 : A) (k : ℕ) : WPoint A → WPoint A
  | Sum.inl s => Sum.inr (pick a0 (cellAt rows k s))
  | Sum.inr _ => Sum.inr a0

/-- **Valid rows describe a tiling of the corridor.** -/
theorem tileable_of_valid (a0 : A) : (wideTileData A).CorridorTileable := by
  have hpos : 0 < rows.length := List.length_pos_of_ne_nil hv.ne
  have hcell : ∀ k s (hk : k < rows.length), Posn s →
      cellAt rows k s ∈ rows[k] ∧ addr (cellAt rows k s) = s ∧
        (cellAt rows k s (pick a0 (cellAt rows k s))).2 = true := by
    intro k s hk hs
    obtain ⟨h1, h2⟩ := cellAt_spec hl hv hk hs
    exact ⟨h1, h2, pick_marked a0 _ (hv.mark _ (List.getElem_mem hk) _ h1).1⟩
  refine ⟨rows.length - 1, tauOf rows a0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tiles
    intro k x hk hx
    obtain ⟨s, rfl, hs⟩ := (posn_iff hl x).mp hx
    obtain ⟨h1, -, h3⟩ := hcell k s (by omega) hs
    exact (hv.mark _ (List.getElem_mem _) _ h1).2 _ h3
  · -- the bottom row
    intro x hx
    obtain ⟨s, rfl, hs⟩ := (posn_iff hl x).mp hx
    obtain ⟨h1, h2, h3⟩ := hcell 0 s hpos hs
    have hfb := hv.first rows[0] rows.tail (by
      rcases rows with _ | ⟨r, R⟩
      · exact absurd rfl hv.ne
      · rfl) _ h1
    constructor
    · intro hmin
      have he := ((minPos_iff hl s).mp hmin).2
      show WTStart _
      by_contra hc
      exact hfb (Or.inl ⟨fun a ha => by
        by_contra hb
        exact he a (h2 ▸ ⟨ha, by simpa using hb⟩), _, h3, hc⟩)
    · intro hmin
      have hne : ∃ x, s x := by
        by_contra hc
        push_neg at hc
        exact hmin ((minPos_iff hl s).mpr ⟨hs, hc⟩)
      exact firstTile_of hl hs hne h2 hfb h3
  · -- the left edge
    intro k x hk hmin
    obtain ⟨s, rfl, hs⟩ := (posn_iff hl x).mp hmin.1
    have he := ((minPos_iff hl s).mp hmin).2
    obtain ⟨h1, h2, h3⟩ := hcell k s (by omega) hs
    exact hv.edgeL _ (List.getElem_mem _) _ h1 (fun x hx => he x (h2 ▸ hx)) _ h3
  · -- the right edge
    intro k x hk hmax
    obtain ⟨s, rfl, hs⟩ := (posn_iff hl x).mp hmax.1
    have hf := ((maxPos_iff hl s).mp hmax).2
    obtain ⟨h1, h2, h3⟩ := hcell k s (by omega) hs
    exact hv.edgeR _ (List.getElem_mem _) _ h1 (by rw [h2]; exact hf) _ h3
  · -- horizontal neighbors
    intro k x x' hk hsucc
    obtain ⟨s, rfl, hs⟩ := (posn_iff hl x).mp hsucc.1
    obtain ⟨s', rfl, hs'⟩ := (posn_iff hl x').mp hsucc.2.1
    have hk' : k < rows.length := by omega
    obtain ⟨h1, h2, h3⟩ := hcell k s hk' hs
    obtain ⟨h1', h2', h3'⟩ := hcell k s' hk' hs'
    have hch := hv.chain rows[k] (List.getElem_mem hk')
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h1
    have hsi : (rows[k].map addr)[i]'(by simpa using hi) = s := by simp [hie, h2]
    rw [← hsi] at hsucc
    obtain ⟨hi1, hs'e⟩ := chain_succ hl hch (by simpa using hi) hsucc
    have hi1' : i + 1 < rows[k].length := by simpa using hi1
    have hβ' : cellAt rows k s' = rows[k][i + 1] := by
      rw [hs'e]; simp only [List.getElem_map]
      exact cellAt_unique hl hv hk' (List.getElem_mem _)
    have hdec : rows[k] = rows[k].take i ++ rows[k][i] :: rows[k][i + 1] :: rows[k].drop (i + 1 + 1) := by
      rw [← List.drop_eq_getElem_cons hi1', ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    show WTHoriz _ _
    have := hv.horiz _ (List.getElem_mem hk') _ _ _ _ hdec
    rw [hie, ← hβ'] at this
    exact this _ _ h3 h3'
  · -- vertical neighbors
    intro k x hk hx
    obtain ⟨s, rfl, hs⟩ := (posn_iff hl x).mp hx
    have hk' : k + 1 < rows.length := by omega
    obtain ⟨h1, h2, h3⟩ := hcell k s (by omega) hs
    obtain ⟨h1', h2', h3'⟩ := hcell (k + 1) s hk' hs
    have hdec : rows = rows.take k ++ rows[k] :: rows[k + 1] :: rows.drop (k + 1 + 1) := by
      rw [← List.drop_eq_getElem_cons hk', ← List.drop_eq_getElem_cons (by omega : k < rows.length),
        List.take_append_drop]
    show WTVert _ _
    exact hv.vert _ _ _ _ hdec _ h1 _ h1' (by rw [h2, h2']) _ _ h3 h3'
  · -- an accepting tile in the last row
    have hdec : rows = rows.dropLast ++ [rows[rows.length - 1] ] := by
      rw [← List.getLast_eq_getElem hv.ne]; exact (List.dropLast_append_getLast hv.ne).symm
    obtain ⟨β, hβ, a, ha1, ha2⟩ := hv.acc _ _ hdec
    have hk : rows.length - 1 < rows.length := by omega
    refine ⟨Sum.inl (addr β), fun a ha => ha.1, ?_⟩
    show WTAcc (pick a0 (cellAt rows (rows.length - 1) (addr β)))
    rw [cellAt_unique hl hv hk hβ]
    exact pick_acc a0 β ⟨a, ha1, ha2⟩

end T1

end Proof

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

open Classical

/-! ### From a tiling to valid rows -/

theorem decomp2 {α : Type} {L R1 R2 : List α} {x y : α} (h : L = R1 ++ x :: y :: R2) :
    ∃ hi : R1.length + 1 < L.length, L[R1.length] = x ∧ L[R1.length + 1] = y := by
  subst h
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.getElem_append_right (le_refl _)]; simp
  · rw [List.getElem_append_right (by omega)]; simp

section T2

variable (τ : ℕ → WPoint A → WPoint A) (a0 : A)

/-- The tile of a cell. -/
def tileAt (k : ℕ) (s : A → Prop) : A :=
  match τ k (Sum.inl s) with
  | Sum.inr a => a
  | Sum.inl _ => a0

/-- The cell of a column in row `k`. -/
noncomputable def cellOfT (k : ℕ) (s : A → Prop) : Cell A :=
  fun a => (decide (s a), decide (a = tileAt τ a0 k s))

/-- The rows of a tiling. -/
noncomputable def rowsOf (h : ℕ) (cols : List (A → Prop)) : List (List (Cell A)) :=
  (List.range (h + 1)).map fun k => cols.map (cellOfT τ a0 k)

variable {τ a0}

theorem addr_cellOfT {k : ℕ} {s : A → Prop} (hs : Posn s) : addr (cellOfT τ a0 k s) = s := by
  funext a
  simp only [addr, cellOfT, decide_eq_true_eq, eq_iff_iff]
  exact ⟨fun h => h.2, fun h => ⟨hs a h, h⟩⟩

theorem cellOfT_mark (k : ℕ) (s : A → Prop) (a : A) :
    (cellOfT τ a0 k s a).2 = true ↔ a = tileAt τ a0 k s := by
  simp [cellOfT]

variable [Finite A] (hl : IsLinOrd (WTLe (A := A))) {h : ℕ}
  (hc : (wideTileData A).IsCorridor h τ) {cols : List (A → Prop)} (hcols : IsChain cols)

include hc

theorem tau_eq {k : ℕ} (hk : k ≤ h) {s : A → Prop} (hs : Posn s) :
    τ k (Sum.inl s) = Sum.inr (tileAt τ a0 k s) := by
  have := hc.1 k (Sum.inl s) hk hs
  unfold tileAt
  revert this
  cases τ k (Sum.inl s) with
  | inl _ => intro h; exact h.elim
  | inr a => intro _; rfl

include hl hcols

theorem mem_rowsOf {r : List (Cell A)} (hr : r ∈ rowsOf τ a0 h cols) :
    ∃ k, k ≤ h ∧ r = cols.map (cellOfT τ a0 k) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  exact ⟨k, by simp at hk; omega, rfl⟩

theorem rowsOf_getElem {k : ℕ} (hk : k < (rowsOf τ a0 h cols).length) :
    (rowsOf τ a0 h cols)[k] = cols.map (cellOfT τ a0 k) := by
  simp [rowsOf]

/-- **A tiling gives valid rows.** -/
theorem valid_of_tiling : ValidRows (rowsOf τ a0 h cols) := by
  have hposn : ∀ s ∈ cols, Posn s := hcols.posn
  have hmemc : ∀ (k : ℕ) (β : Cell A), β ∈ cols.map (cellOfT τ a0 k) →
      ∃ s ∈ cols, β = cellOfT τ a0 k s := by
    intro k β hβ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hβ
    exact ⟨s, hs, rfl⟩
  have hlen : (rowsOf τ a0 h cols).length = h + 1 := by simp [rowsOf]
  refine ⟨by simp [rowsOf], fun r hr => ?_, fun r hr β hβ => ?_, fun r hr => ?_,
    fun r hr β hβ h0 a ha => ?_, fun r hr β hβ hf a ha => ?_, fun r hr c1 β β' c2 hrc t e ht he => ?_,
    fun r R hrows β hβ => ?_, fun R r hrows => ?_,
    fun R1 r r' R2 hrows β hβ β' hβ' hab t e ht he => ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_rowsOf hl hc hcols hr
    simpa using hcols.ne
  · obtain ⟨k, hk, rfl⟩ := mem_rowsOf hl hc hcols hr
    obtain ⟨s, hs, rfl⟩ := hmemc k β hβ
    refine ⟨⟨_, (cellOfT_mark k s _).mpr rfl⟩, fun a ha => ?_⟩
    rw [cellOfT_mark] at ha
    subst ha
    have := hc.1 k (Sum.inl s) hk (hposn s hs)
    rw [tau_eq hc hk (hposn s hs)] at this
    exact this
  · obtain ⟨k, -, rfl⟩ := mem_rowsOf hl hc hcols hr
    have : (cols.map (cellOfT τ a0 k)).map addr = cols := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id cols]
      exact List.map_congr_left (fun s hs => addr_cellOfT (hposn s hs))
    rw [this]; exact hcols
  · obtain ⟨k, hk, rfl⟩ := mem_rowsOf hl hc hcols hr
    obtain ⟨s, hs, rfl⟩ := hmemc k β hβ
    rw [addr_cellOfT (hposn s hs)] at h0
    rw [cellOfT_mark] at ha; subst ha
    have := hc.2.2.1 k (Sum.inl s) hk ((minPos_iff hl s).mpr ⟨hposn s hs, h0⟩)
    rw [tau_eq hc hk (hposn s hs)] at this; exact this
  · obtain ⟨k, hk, rfl⟩ := mem_rowsOf hl hc hcols hr
    obtain ⟨s, hs, rfl⟩ := hmemc k β hβ
    rw [addr_cellOfT (hposn s hs)] at hf
    rw [cellOfT_mark] at ha; subst ha
    have := hc.2.2.2.1 k (Sum.inl s) hk ((maxPos_iff hl s).mpr ⟨hposn s hs, hf⟩)
    rw [tau_eq hc hk (hposn s hs)] at this; exact this
  · obtain ⟨k, hk, rfl⟩ := mem_rowsOf hl hc hcols hr
    obtain ⟨hi, h1, h2⟩ := decomp2 hrc
    replace hi : c1.length + 1 < cols.length := by simpa using hi
    simp only [List.getElem_map] at h1 h2
    subst h1 h2
    rw [cellOfT_mark] at ht he
    subst ht he
    have hs1 := hposn _ (List.getElem_mem (by omega : c1.length < cols.length))
    have hs2 := hposn _ (List.getElem_mem hi)
    have hsucc := (succPos_iff hl _ _).mpr ⟨hs1, hs2, hcols.step c1.length hi⟩
    have := hc.2.2.2.2.1 k _ _ hk hsucc
    rw [tau_eq hc hk hs1, tau_eq hc hk hs2] at this
    exact this
  · have hr : r = cols.map (cellOfT τ a0 0) := by
      have : (rowsOf τ a0 h cols)[0]'(by rw [hlen]; omega) = r := by simp only [hrows]; rfl
      rw [← this, rowsOf_getElem hl hc hcols]
    subst hr
    obtain ⟨s, hs, rfl⟩ := hmemc 0 β hβ
    have hps := hposn s hs
    refine not_firstBad_of hl (addr_cellOfT hps) (cellOfT_mark 0 s) (fun h0 => ?_) (fun hne => ?_)
    · have := (hc.2.1 (Sum.inl s) hps).1 ((minPos_iff hl s).mpr ⟨hps, h0⟩)
      rw [tau_eq hc (Nat.zero_le _) hps] at this; exact this
    · have hnm : ¬MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) := by
        intro hm
        obtain ⟨x, hx⟩ := hne
        exact ((minPos_iff hl s).mp hm).2 x hx
      have := (hc.2.1 (Sum.inl s) hps).2 hnm
      rw [tau_eq hc (Nat.zero_le _) hps] at this; exact this
  · have hr : r = cols.map (cellOfT τ a0 h) := by
      have hl' : R.length = h := by
        have := congrArg List.length hrows; rw [hlen] at this; simp at this; omega
      have e : ∀ (L : List (List (Cell A))) (hL : L = R ++ [r]),
          L[R.length]'(by rw [hL]; simp) = r := by
        intro L hL; subst hL; simp
      have := e _ hrows
      rw [rowsOf_getElem hl hc hcols, hl'] at this
      exact this.symm
    subst hr
    obtain ⟨x, hx, hacc⟩ := hc.2.2.2.2.2.2
    obtain ⟨s, rfl, hs⟩ := (posn_iff hl x).mp hx
    obtain ⟨i, hi, rfl⟩ := chain_mem hl hcols s hs
    refine ⟨cellOfT τ a0 h cols[i], List.mem_map_of_mem (List.getElem_mem hi), tileAt τ a0 h cols[i],
      (cellOfT_mark _ _ _).mpr rfl, ?_⟩
    rw [tau_eq hc (le_refl _) hs] at hacc
    exact hacc
  · obtain ⟨hi, h1, h2⟩ := decomp2 hrows
    rw [rowsOf_getElem hl hc hcols] at h1 h2
    rw [hlen] at hi
    subst h1 h2
    obtain ⟨s, hs, rfl⟩ := hmemc _ β hβ
    obtain ⟨s', hs', rfl⟩ := hmemc _ β' hβ'
    rw [addr_cellOfT (hposn s hs), addr_cellOfT (hposn s' hs')] at hab
    subst hab
    rw [cellOfT_mark] at ht he
    subst ht he
    have := hc.2.2.2.2.2.1 R1.length (Sum.inl s) (by omega) (hposn s hs)
    rw [tau_eq hc (by omega) (hposn s hs), tau_eq hc (by omega) (hposn s hs)] at this
    exact this

end T2

end Proof
