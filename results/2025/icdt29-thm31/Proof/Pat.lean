import Proof.Occ

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- The positions strictly after `x` up to `y` carry the digits of the token beginning at `q`. -/
def TermEq (P : A → A → A → Prop) (q x y : A) : Prop :=
  (∀ d, (∃ z, P q d z ∧ InTok q z) ↔ (∃ z' z'', P x d z' ∧ Succ z' z'' ∧ Le' z'' y)) ∧
    ∀ d z z' z'', P q d z → InTok q z → P x d z' → Succ z' z'' → Le' z'' y → DcEq z z''

end Defs

section Forms

variable {n : ℕ} {α : Type}

noncomputable def fTermEq (k : Fin n) (q x y : α) : (LX n).Formula α :=
  fo%[q, x, y] (∀ d, ((∃ z, (fPlus k)⟨q, d, z⟩ ∧ fInTok⟨q, z⟩) ↔
      (∃ z' z'', (fPlus k)⟨x, d, z'⟩ ∧ fSucc⟨z', z''⟩ ∧ fLe⟨z'', y⟩))) ∧
    ∀ d z z' z'', (fPlus k)⟨q, d, z⟩ → fInTok⟨q, z⟩ → (fPlus k)⟨x, d, z'⟩ → fSucc⟨z', z''⟩ →
      fLe⟨z'', y⟩ → fDcEq⟨z, z''⟩

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fTermEq (k : Fin n) (q x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fTermEq k q x y) v ↔
      TermEq (fun a b c => ρs k .plus ![a, b, c]) (v q) (v x) (v y) := by
  unfold fTermEq; fo_simp; rfl

end Forms

theorem ofDcl_dcl_letter (c : Sym) (h : c.kind = some .letter) : ofDcl .letter (dcl c) = c := by
  cases c with
  | zero k => simp [Sym.kind] at h; subst h; rfl
  | one k => simp [Sym.kind] at h; subst h; rfl
  | bit k b => simp [Sym.kind] at h; subst h; cases b <;> rfl
  | tally => simp [Sym.kind] at h

theorem eq_numSyms_of_dcl (l : List Sym) (hk : ∀ c ∈ l, c.kind = some .letter) (v : ℕ)
    (h : l.map dcl = dclList v) : l = numSyms .letter v := by
  rw [numSyms_eq_map, ← h, List.map_map]
  conv_lhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro c hc
  exact (ofDcl_dcl_letter c (hk c hc)).symm

section View

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem seg_length (i k : ℕ) (h : i + k ≤ (ser j).length) : (seg j i k).length = k := by
  simp [seg]; omega

theorem seg_getElem (i k d : ℕ) (hd : d < (seg j i k).length) :
    (seg j i k)[d] = (ser j)[i + d]'(by simp [seg] at hd; omega) := by
  simp [seg]

theorem seg_kind_letter (i k : ℕ) (hi : Np j ≤ i) : ∀ c ∈ seg j i k, c.kind = some .letter := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hc
  rw [seg_getElem]
  have h1 : i + d < (ser j).length := by simp [seg] at hd; omega
  rw [ser_length] at h1
  have := getElem_ser_w (j := j) (i + d - Np j) (by omega)
  simp only [show Np j + (i + d - Np j) = i + d by omega] at this
  rw [this]
  exact kind_wsyms j _ (List.getElem_mem _)

theorem termEq_iff {P : A → A → A → Prop} (hP : PlusPin P) (q x y : A) (hq : TS q)
    {K : Kind} {val : ℕ} (htk : tk e q = .num K val) (hxy : idx e x ≤ idx e y)
    (hx : Np j ≤ idx e x + 1) :
    TermEq P q x y ↔ seg j (idx e x + 1) (idx e y - idx e x) = numSyms .letter val := by
  have hq0 := (ts_iff e q).mp hq
  have hlq := tok_end_le e q hq0
  have hy := idx_lt_card e y
  unfold TermEq
  simp only [plusPin_iff e hP, inTok_iff e _ _ hq, succ_iff e, le_iff_idx e, dcEq_iff e]
  have hex1 : ∀ d : A, (∃ z, idx e q + idx e d = idx e z ∧ ti e z = ti e q) ↔
      idx e d < (tk e q).syms.length := by
    intro d
    constructor
    · rintro ⟨z, h1, h2⟩
      have := (ti_eq_iff_idx e q z hq0).mp h2
      omega
    · intro hd
      obtain ⟨z, hz⟩ := exists_idx e (idx e q + idx e d) (by omega)
      exact ⟨z, hz.symm, (ti_eq_iff_idx e q z hq0).mpr ⟨by omega, by omega⟩⟩
  have hex2 : ∀ d : A, (∃ z' z'', idx e x + idx e d = idx e z' ∧ idx e z'' = idx e z' + 1 ∧
      idx e z'' ≤ idx e y) ↔ idx e d < idx e y - idx e x := by
    intro d
    constructor
    · rintro ⟨z', z'', h1, h2, h3⟩; omega
    · intro hd
      obtain ⟨z', hz'⟩ := exists_idx e (idx e x + idx e d) (by omega)
      obtain ⟨z'', hz''⟩ := exists_idx e (idx e x + idx e d + 1) (by omega)
      exact ⟨z', z'', hz'.symm, by omega, by omega⟩
  simp only [hex1, hex2]
  have hsl := seg_length (j := j) (idx e x + 1) (idx e y - idx e x) (by omega)
  have hnum : (tk e q).syms = numSyms K val := by rw [htk]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    have hlen : (tk e q).syms.length = idx e y - idx e x := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨d, hd⟩ := exists_idx e (tk e q).syms.length (by omega)
        have := (h1 d).mpr (by omega); omega
      · obtain ⟨d, hd⟩ := exists_idx e (idx e y - idx e x) (by omega)
        have := (h1 d).mp (by omega); omega
    apply eq_numSyms_of_dcl _ (seg_kind_letter (j := j) _ _ hx)
    rw [← map_dcl_numSyms K val, ← hnum]
    apply List.ext_getElem (by simp [hsl, hlen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    rw [seg_getElem]
    simp only [List.length_map] at hi1 hi2
    obtain ⟨d, hd⟩ := exists_idx e i (by omega)
    obtain ⟨z, hz⟩ := exists_idx e (idx e q + i) (by omega)
    obtain ⟨z', hz'⟩ := exists_idx e (idx e x + i) (by omega)
    obtain ⟨z'', hz''⟩ := exists_idx e (idx e x + 1 + i) (by omega)
    have hzt : ti e z = ti e q := (ti_eq_iff_idx e q z hq0).mpr ⟨by omega, by omega⟩
    have := h2 d z z' z'' (by omega) hzt (by omega) (by omega) (by omega)
    obtain ⟨hzi, hsz⟩ := sym_in_tok e q z hq0 hzt
    rw [hsz, getElem_idx_congr _ (show idx e z - idx e q = i by omega)] at this
    rw [this]
    have hh : (tk e z'').syms[dg e z'']'(dg_lt' e z'') = (ser j)[idx e z'']'(idx_lt_card e z'') := by
      have := (sym_iff e ((tk e z'').syms[dg e z'']'(dg_lt' e z'')) z'').mpr rfl
      exact ((sym_idx_iff e _ z'').mp this).symm
    rw [hh]
    exact congrArg dcl (getElem_idx_congr _ (by omega))
  · intro h
    have hlen : (tk e q).syms.length = idx e y - idx e x := by
      rw [hnum, ← hsl, h, length_numSyms, length_numSyms]
    refine ⟨fun d => by rw [hlen], fun d z z' z'' h1 h2 h3 h4 h5 => ?_⟩
    obtain ⟨hi, hsz⟩ := sym_in_tok e q z hq0 h2
    rw [hsz]
    have hh : (tk e z'').syms[dg e z'']'(dg_lt' e z'') = (ser j)[idx e z'']'(idx_lt_card e z'') := by
      have := (sym_iff e ((tk e z'').syms[dg e z'']'(dg_lt' e z'')) z'').mpr rfl
      exact ((sym_idx_iff e _ z'').mp this).symm
    rw [hh]
    have hseg : (ser j)[idx e z'']'(idx_lt_card e z'') =
        (seg j (idx e x + 1) (idx e y - idx e x))[idx e z - idx e q]'(by rw [hsl]; omega) := by
      rw [seg_getElem]; congr 1; omega
    rw [hseg]
    have := map_eq_getElem (f := dcl) (show (tk e q).syms.map dcl =
      (seg j (idx e x + 1) (idx e y - idx e x)).map dcl by
        rw [hnum, h, map_dcl_numSyms, map_dcl_numSyms]) (idx e z - idx e q) hi (by rw [hsl]; omega)
    exact this

end View

/-- Cutting a segment at monotone points. -/
theorem drop_take_cuts {α : Type} (L : List α) (c : ℕ → ℕ) (k : ℕ)
    (hmono : ∀ i, i < k → c i ≤ c (i + 1)) (hk : c k ≤ L.length) :
    (L.drop (c 0)).take (c k - c 0) =
      ((List.range k).map fun i => (L.drop (c i)).take (c (i + 1) - c i)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : c 0 ≤ c k := by
      clear ih hk
      induction k with
      | zero => exact le_rfl
      | succ k ih' => exact le_trans (ih' fun i hi => hmono i (by omega)) (hmono k (by omega))
    rw [List.range_succ, List.map_append, List.flatten_append, ← ih (fun i hi => hmono i (by omega))
      (le_trans (hmono k (by omega)) hk)]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have h1 := hmono k (by omega)
    rw [show c (k + 1) - c 0 = (c k - c 0) + (c (k + 1) - c k) by omega, ← List.take_append_drop
      (c k - c 0) ((L.drop (c 0)).take ((c k - c 0) + (c (k + 1) - c k)))]
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
    rw [show c 0 + (c k - c 0) = c k by omega, show c k - c 0 + (c (k + 1) - c k) - (c k - c 0) =
      c (k + 1) - c k by omega]

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section PatDef

variable {A : Type} [Spec.L.Structure A]

/-- The pieces `Pc` cut the factor of the left-hand variable of the pattern equation beginning at
`p` into the images of the pattern symbols. -/
def PatOK (P : A → A → A → Prop) (V Pc : A → A → A → Prop) (p : A) : Prop :=
  (∀ s t, V p s t →
     ((¬ ∃ q, ItemOf p q) → s = t) ∧
     (∀ q, ItemOf p q → PrevTok p q → ∀ x y, Pc q x y → x = s) ∧
     (∀ q, ItemOf p q → (¬ ∃ q', ItemOf p q' ∧ PrevTok q q') → ∀ x y, Pc q x y → y = t)) ∧
  (∀ q q', ItemOf p q → ItemOf p q' → PrevTok q q' → ∀ x y x' y', Pc q x y → Pc q' x' y' →
    y = x') ∧
  (∀ q, ItemOf p q → ∃ x y, Pc q x y ∧ Le' x y) ∧
  (∀ q, ItemOf p q → KindIs .pvar q → ∀ x y x' y', Pc q x y → V q x' y' → WEq P x y x' y') ∧
  (∀ q, ItemOf p q → KindIs .pterm q → ∀ x y, Pc q x y → TermEq P q x y)

end PatDef

section PatForm

variable {n : ℕ} {α : Type}

noncomputable def fPatOK (k : Fin n) (p : α) : (LX n).Formula α :=
  fo%[p] (∀ s t, (fVal k)⟨p, s, t⟩ →
     ((¬ ∃ q, fItemOf⟨p, q⟩) → s ≐ t) ∧
     (∀ q, fItemOf⟨p, q⟩ → fPrevTok⟨p, q⟩ → ∀ x y, (fPiece k)⟨q, x, y⟩ → x ≐ s) ∧
     (∀ q, fItemOf⟨p, q⟩ → (¬ ∃ q', fItemOf⟨p, q'⟩ ∧ fPrevTok⟨q, q'⟩) →
       ∀ x y, (fPiece k)⟨q, x, y⟩ → y ≐ t)) ∧
  (∀ q q', fItemOf⟨p, q⟩ → fItemOf⟨p, q'⟩ → fPrevTok⟨q, q'⟩ → ∀ x y x' y', (fPiece k)⟨q, x, y⟩ →
    (fPiece k)⟨q', x', y'⟩ → y ≐ x') ∧
  (∀ q, fItemOf⟨p, q⟩ → ∃ x y, (fPiece k)⟨q, x, y⟩ ∧ fLe⟨x, y⟩) ∧
  (∀ q, fItemOf⟨p, q⟩ → (fKind .pvar)⟨q⟩ → ∀ x y x' y', (fPiece k)⟨q, x, y⟩ →
    (fVal k)⟨q, x', y'⟩ → (fWEq k)⟨x, y, x', y'⟩) ∧
  (∀ q, fItemOf⟨p, q⟩ → (fKind .pterm)⟨q⟩ → ∀ x y, (fPiece k)⟨q, x, y⟩ → (fTermEq k)⟨q, x, y⟩)

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fPatOK (k : Fin n) (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fPatOK k p) v ↔
      PatOK (fun a b c => ρs k .plus ![a, b, c]) (fun a b c => ρs k .val ![a, b, c])
        (fun a b c => ρs k .piece ![a, b, c]) (v p) := by
  unfold fPatOK PatOK; fo_simp

end PatForm

/-- The letters of the image of a pattern under a substitution. -/
def imgSyms (θ : Subst) (σ : PSym) : List Sym := (applySubst θ [σ]).flatMap (numSyms .letter)

theorem flatMap_imgSyms (θ : Subst) (α : Pattern) :
    α.flatMap (imgSyms θ) = (applySubst θ α).flatMap (numSyms .letter) := by
  induction α with
  | nil => simp [applySubst]
  | cons σ α ih =>
    rw [List.flatMap_cons, ih]
    simp only [imgSyms, applySubst, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_append]

section Sound

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

/-- The items of a pattern equation, as positions. -/
structure Items (p : A) (α : Pattern) (qs : ℕ → A) : Prop where
  item_iff : ∀ q, ItemOf p q ↔ ∃ i < α.length, q = qs i
  ti_eq : ∀ i < α.length, ti e (qs i) = ti e p + 1 + i
  dg_eq : ∀ i < α.length, dg e (qs i) = 0
  tk_eq : ∀ i (h : i < α.length), tk e (qs i) = psymTok α[i]
  dg_p : dg e p = 0

theorem Items.prev_iff {p : A} {α : Pattern} {qs : ℕ → A} (hI : Items e p α qs) (a : A) (i : ℕ)
    (hi : i < α.length) : PrevTok a (qs i) ↔ dg e a = 0 ∧ ti e (qs i) = ti e a + 1 := by
  apply prevTok_iff e
  rw [ts_iff e]; exact hI.dg_eq i hi

theorem Items.qs_inj {p : A} {α : Pattern} {qs : ℕ → A} (hI : Items e p α qs) {i i' : ℕ}
    (hi : i < α.length) (hi' : i' < α.length) (h : qs i = qs i') : i = i' := by
  have h1 := hI.ti_eq i hi
  have h2 := hI.ti_eq i' hi'
  rw [h] at h1
  omega

theorem range_map_eq {β γ : Type} (α : List β) (g : ℕ → γ) (f : β → γ)
    (h : ∀ i (hi : i < α.length), g i = f α[i]) : (List.range α.length).map g = α.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact h i (by simpa using h1)

theorem fwd_self (x : A) : fwd e x x = [] := by
  simp [fwd, seg, tokenize, splitStarts, splitAux]

theorem patOK_sound {P V Pc : A → A → A → Prop} (hP : PlusPin P) {p : A} {x : Var}
    {α : Pattern} {qs : ℕ → A} (hI : Items e p α qs) (θ : Subst) {s t : A} (hst : V p s t)
    (hfp : FPair s t) (hθx : fwd e s t = θ x)
    (hvar : ∀ i (hi : i < α.length) y, α[i] = .var y →
      ∃ x' y', V (qs i) x' y' ∧ FPair x' y' ∧ fwd e x' y' = θ y)
    (h : PatOK P V Pc p) : θ x = applySubst θ α := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hnone, hfirst, hlast⟩ := h1 s t hst
  have hitem : ∀ i, i < α.length → ItemOf p (qs i) :=
    fun i hi => (hI.item_iff _).mpr ⟨i, hi, rfl⟩
  rcases Nat.eq_zero_or_pos α.length with hk | hk
  · have hα : α = [] := List.eq_nil_of_length_eq_zero hk
    subst hα
    have : s = t := hnone (fun ⟨q, hq⟩ => by
      obtain ⟨i, hi, -⟩ := (hI.item_iff q).mp hq; simp at hi)
    subst this
    rw [← hθx, fwd_self]; rfl
  have hc : ∀ i, i < α.length → ∃ x y, Pc (qs i) x y ∧ Le' x y :=
    fun i hi => h3 (qs i) (hitem i hi)
  have : Nonempty A := ⟨s⟩
  choose! px py hpc hle using hc
  have hle' : ∀ i, i < α.length → idx e (px i) ≤ idx e (py i) :=
    fun i hi => (le_iff_idx e _ _).mp (hle i hi)
  have hp0 : px 0 = s := hfirst (qs 0) (hitem 0 hk)
    ((hI.prev_iff (e := e) p 0 hk).mpr ⟨hI.dg_p, by rw [hI.ti_eq 0 hk]⟩) _ _ (hpc 0 hk)
  have hchain : ∀ i, i + 1 < α.length → py i = px (i + 1) := by
    intro i hi
    exact h2 (qs i) (qs (i + 1)) (hitem i (by omega)) (hitem (i + 1) hi)
      ((hI.prev_iff (e := e) _ (i + 1) hi).mpr ⟨hI.dg_eq i (by omega),
        by rw [hI.ti_eq _ hi, hI.ti_eq _ (by omega)]; omega⟩) _ _ _ _ (hpc i (by omega))
      (hpc (i + 1) hi)
  have hpl : py (α.length - 1) = t := by
    apply hlast (qs (α.length - 1)) (hitem _ (by omega)) _ _ _ (hpc _ (by omega))
    rintro ⟨q', hq', hpv⟩
    obtain ⟨i', hi', rfl⟩ := (hI.item_iff q').mp hq'
    rw [hI.prev_iff (e := e) _ i' hi', hI.ti_eq _ hi', hI.ti_eq _ (by omega)] at hpv
    omega
  -- the cuts
  let c : ℕ → ℕ := fun i => if i < α.length then idx e (px i) + 1 else idx e t + 1
  have hc_succ : ∀ i, i < α.length → c (i + 1) = idx e (py i) + 1 := by
    intro i hi
    simp only [c]
    split_ifs with h'
    · rw [hchain i h']
    · rw [show i = α.length - 1 by omega, hpl]
  have hc_lt : ∀ i, i < α.length → c i = idx e (px i) + 1 := by
    intro i hi; simp only [c, if_pos hi]
  have hmono : ∀ i, i < α.length → c i ≤ c (i + 1) := by
    intro i hi; rw [hc_succ i hi, hc_lt i hi]; have := hle' i hi; omega
  have hst' := (le_iff_idx e s t).mp hfp.1
  have hck : c α.length = idx e t + 1 := by simp only [c, lt_irrefl, if_false]
  have hc0 : c 0 = idx e s + 1 := by rw [hc_lt 0 hk, hp0]
  have htl := idx_lt_card e t
  have hcut := drop_take_cuts (ser j) c α.length hmono (by rw [hck]; omega)
  rw [hc0, hck, show idx e t + 1 - (idx e s + 1) = idx e t - idx e s by omega] at hcut
  have hc0i : ∀ i, i ≤ α.length → c 0 ≤ c i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact le_trans (ih (by omega)) (hmono i (by omega))
  have hseg : seg j (idx e s + 1) (idx e t - idx e s) = α.flatMap (imgSyms θ) := by
    unfold seg
    rw [hcut, List.flatMap_def]
    congr 1
    apply range_map_eq
    intro i hi
    rw [hc_succ i hi, hc_lt i hi,
      show idx e (py i) + 1 - (idx e (px i) + 1) = idx e (py i) - idx e (px i) by omega]
    change seg j (idx e (px i) + 1) (idx e (py i) - idx e (px i)) = imgSyms θ α[i]
    have htk := hI.tk_eq i hi
    have hts : TS (qs i) := (ts_iff e _).mpr (hI.dg_eq i hi)
    cases hσ : α[i] with
    | var y =>
      obtain ⟨x', y', hv, hfp', hw⟩ := hvar i hi y hσ
      have hk' : KindIs .pvar (qs i) := by rw [kindIs_iff e, htk, hσ]; rfl
      have := h4 (qs i) (hitem i hi) hk' _ _ _ _ (hpc i hi) hv
      rw [wEq_iff e hP _ _ _ _ (hle' i hi) ((le_iff_idx e _ _).mp hfp'.1)] at this
      rw [this, seg_fwd e x' y' hfp', hw]
      simp [imgSyms, applySubst]
    | term a =>
      have hk' : KindIs .pterm (qs i) := by rw [kindIs_iff e, htk, hσ]; rfl
      have := h5 (qs i) (hitem i hi) hk' _ _ (hpc i hi)
      have hNp : Np j ≤ idx e (px i) + 1 := by
        obtain ⟨l1, l2, -, -, hl1, -⟩ := (fPair_iff e s t).mp hfp
        have : c 0 ≤ c i := hc0i i hi.le
        rw [hc0, hc_lt i hi] at this
        omega
      rw [termEq_iff e hP _ _ _ hts (htk.trans (by rw [hσ]; rfl)) (hle' i hi) hNp] at this
      rw [this]
      simp [imgSyms, applySubst]
  rw [seg_fwd e s t hfp, hθx, flatMap_imgSyms] at hseg
  exact flatMap_numSyms_letter_inj hseg

/-- The cut points of the canonical pieces. -/
def cut (s0 : ℕ) (θ : Subst) (α : Pattern) (i : ℕ) : ℕ := s0 + ((α.take i).flatMap (imgSyms θ)).length

theorem cut_succ (s0 : ℕ) (θ : Subst) (α : Pattern) (i : ℕ) (hi : i < α.length) :
    cut s0 θ α (i + 1) = cut s0 θ α i + (imgSyms θ α[i]).length := by
  simp only [cut, List.take_add_one, List.getElem?_eq_getElem hi, List.flatMap_append,
    List.length_append, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  omega

theorem cut_mono (s0 : ℕ) (θ : Subst) (α : Pattern) {i i' : ℕ} (h : i ≤ i') :
    cut s0 θ α i ≤ cut s0 θ α i' := by
  unfold cut
  rw [show i' = i + (i' - i) by omega, List.take_add, List.flatMap_append, List.length_append]
  omega

theorem cut_length (s0 : ℕ) (θ : Subst) (α : Pattern) :
    cut s0 θ α α.length = s0 + (α.flatMap (imgSyms θ)).length := by
  simp [cut]

theorem seg_sub (i0 k a b : ℕ) (L : List Sym) (h : seg j i0 k = L) (hab : a + b ≤ k) :
    seg j (i0 + a) b = (L.drop a).take b := by
  subst h
  simp only [seg, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem slice_flatMap {β γ : Type} (α : List β) (f : β → List γ) (i : ℕ) (hi : i < α.length) :
    ((α.flatMap f).drop ((α.take i).flatMap f).length).take (f α[i]).length = f α[i] := by
  have key : α.flatMap f = (α.take i).flatMap f ++ (f α[i] ++ (α.drop (i + 1)).flatMap f) := by
    conv_lhs => rw [← List.take_append_drop i α]
    rw [List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons]
  rw [key, List.drop_left' rfl, List.take_left' rfl]

theorem patOK_complete {P V Pc : A → A → A → Prop} (hP : PlusPin P) {p : A} {x : Var}
    {α : Pattern} {qs : ℕ → A} (hI : Items e p α qs) (θ : Subst) {s t : A}
    (hVp : ∀ s' t', V p s' t' ↔ s' = s ∧ t' = t) (hfp : FPair s t) (hθx : fwd e s t = θ x)
    (hvar : ∀ i (hi : i < α.length) y, α[i] = .var y →
      ∀ x' y', V (qs i) x' y' → FPair x' y' ∧ fwd e x' y' = θ y)
    (heq : θ x = applySubst θ α)
    (hPc : ∀ i, i < α.length → ∀ a b, Pc (qs i) a b ↔
      idx e a = cut (idx e s) θ α i ∧ idx e b = cut (idx e s) θ α (i + 1)) :
    PatOK P V Pc p := by
  have hitem : ∀ i, i < α.length → ItemOf p (qs i) :=
    fun i hi => (hI.item_iff _).mpr ⟨i, hi, rfl⟩
  have hst := (le_iff_idx e s t).mp hfp.1
  have htl := idx_lt_card e t
  have hseg : seg j (idx e s + 1) (idx e t - idx e s) = α.flatMap (imgSyms θ) := by
    rw [seg_fwd e s t hfp, hθx, heq, flatMap_imgSyms]
  have hlen : (α.flatMap (imgSyms θ)).length = idx e t - idx e s := by
    rw [← hseg, seg_length]; omega
  have hcutk : cut (idx e s) θ α α.length = idx e t := by rw [cut_length, hlen]; omega
  have hcut0 : cut (idx e s) θ α 0 = idx e s := by simp [cut]
  have hcutle : ∀ i, i ≤ α.length → cut (idx e s) θ α i ≤ idx e t := fun i hi => by
    rw [← hcutk]; exact cut_mono _ _ _ hi
  refine ⟨fun s' t' hv => ?_, fun q q' hq hq' hpv a b a' b' hab ha'b' => ?_,
    fun q hq => ?_, fun q hq hk a b x' y' hab hv => ?_, fun q hq hk a b hab => ?_⟩
  · obtain ⟨rfl, rfl⟩ := (hVp s' t').mp hv
    refine ⟨fun hno => ?_, fun q hq hpv a b hab => ?_, fun q hq hno a b hab => ?_⟩
    · have hα : α = [] := by
        rcases α with _ | ⟨σ, α⟩
        · rfl
        · exact absurd ⟨qs 0, hitem 0 (by simp)⟩ hno
      subst hα
      simp at hlen
      exact idx_inj e (by omega)
    · obtain ⟨i, hi, rfl⟩ := (hI.item_iff q).mp hq
      rw [prevTok_iff e _ _ ((ts_iff e _).mpr (hI.dg_eq i hi)), hI.ti_eq i hi] at hpv
      have : i = 0 := by omega
      subst this
      exact idx_inj e (by rw [((hPc 0 hi) a b).mp hab |>.1, hcut0])
    · obtain ⟨i, hi, rfl⟩ := (hI.item_iff q).mp hq
      have hlast : i + 1 = α.length := by
        by_contra hne
        exact hno ⟨qs (i + 1), hitem (i + 1) (by omega), (prevTok_iff e _ _
          ((ts_iff e _).mpr (hI.dg_eq _ (by omega)))).mpr ⟨hI.dg_eq i hi,
            by rw [hI.ti_eq _ hi, hI.ti_eq _ (by omega)]; omega⟩⟩
      exact idx_inj e (by rw [((hPc i hi) a b).mp hab |>.2, hlast, hcutk])
  · obtain ⟨i, hi, rfl⟩ := (hI.item_iff q).mp hq
    obtain ⟨i', hi', rfl⟩ := (hI.item_iff q').mp hq'
    rw [prevTok_iff e _ _ ((ts_iff e _).mpr (hI.dg_eq i' hi')), hI.ti_eq i hi,
      hI.ti_eq i' hi'] at hpv
    have : i' = i + 1 := by omega
    subst this
    exact idx_inj e (by rw [((hPc i hi) a b).mp hab |>.2, ((hPc _ hi') a' b').mp ha'b' |>.1])
  · obtain ⟨i, hi, rfl⟩ := (hI.item_iff q).mp hq
    have h1 := hcutle i hi.le
    have h2 := hcutle (i + 1) hi
    obtain ⟨a, ha⟩ := exists_idx e (cut (idx e s) θ α i) (by omega)
    obtain ⟨b, hb⟩ := exists_idx e (cut (idx e s) θ α (i + 1)) (by omega)
    refine ⟨a, b, ((hPc i hi) a b).mpr ⟨ha, hb⟩, (le_iff_idx e a b).mpr ?_⟩
    rw [ha, hb]; exact cut_mono _ _ _ (by omega)
  all_goals
    obtain ⟨i, hi, rfl⟩ := (hI.item_iff q).mp hq
    obtain ⟨ha, hb⟩ := ((hPc i hi) a b).mp hab
    have hci := cut_succ (idx e s) θ α i hi
    have h2 := hcutle (i + 1) hi
    have hpiece : seg j (idx e a + 1) (idx e b - idx e a) = imgSyms θ α[i] := by
      rw [ha, hb, hci, show cut (idx e s) θ α i + (imgSyms θ α[i]).length -
        cut (idx e s) θ α i = (imgSyms θ α[i]).length by omega]
      rw [show cut (idx e s) θ α i + 1 = (idx e s + 1) + ((α.take i).flatMap (imgSyms θ)).length
        by simp [cut]; omega]
      rw [seg_sub _ _ _ _ _ hseg (by rw [← hlen]; have := hci; simp only [cut] at this h2 ⊢; omega)]
      exact slice_flatMap α (imgSyms θ) i hi
    have hab' : idx e a ≤ idx e b := by rw [ha, hb]; exact cut_mono _ _ _ (by omega)
  · have htk := hI.tk_eq i hi
    rw [kindIs_iff e, htk] at hk
    cases hσ : α[i] with
    | var y =>
      obtain ⟨hfp', hw⟩ := hvar i hi y hσ x' y' hv
      rw [wEq_iff e hP _ _ _ _ hab' ((le_iff_idx e _ _).mp hfp'.1), hpiece, seg_fwd e x' y' hfp',
        hw, hσ]
      simp [imgSyms, applySubst]
    | term a0 => rw [hσ] at hk; simp [psymTok, Tok.kind] at hk
  · have htk := hI.tk_eq i hi
    have hk' := hk
    rw [kindIs_iff e, htk] at hk'
    cases hσ : α[i] with
    | var y => rw [hσ] at hk'; simp [psymTok, Tok.kind] at hk'
    | term a0 =>
      have hNp : Np j ≤ idx e a + 1 := by
        obtain ⟨l1, l2, -, -, hl1, -⟩ := (fPair_iff e s t).mp hfp
        have := cut_mono (idx e s) θ α (Nat.zero_le i)
        rw [hcut0] at this
        omega
      rw [termEq_iff e hP _ _ _ ((ts_iff e _).mpr (hI.dg_eq i hi)) (htk.trans (by rw [hσ]; rfl))
        hab' hNp, hpiece, hσ]
      simp [imgSyms, applySubst]

end Sound

end FCD
