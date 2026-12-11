import Proof.Forms

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- `P` is the graph of addition of indices, pinned by its recursive characterization. -/
def PlusPin (P : A → A → A → Prop) : Prop :=
  ∀ x y z, P x y z ↔ ((IsMin y ∧ z = x) ∨ ∃ y' z', Succ y' y ∧ Succ z' z ∧ P x y' z')

/-- The letters at `x` and `y` have the same digit class. -/
def DcEq (x y : A) : Prop :=
  ∀ c c' : Sym, RelMap (symR c) ![x] → RelMap (symR c') ![y] → dcl c = dcl c'

/-- The tokens beginning at `p` and `q` have the same digits. -/
def NumEq (P : A → A → A → Prop) (p q : A) : Prop :=
  (∀ d, (∃ x, P p d x ∧ InTok p x) ↔ (∃ y, P q d y ∧ InTok q y)) ∧
    ∀ d x y, P p d x → InTok p x → P q d y → InTok q y → DcEq x y

end Defs

section Forms

variable {n : ℕ} {α : Type}

/-- The letters of two positions have the same digit class. -/
noncomputable def fDcEq (x y : α) : (LX n).Formula α :=
  bigAnd ((allSyms.flatMap fun c => (allSyms.filter fun c' => dcl c != dcl c').map
    fun c' => ∼ (fSym c x ⊓ fSym c' y)))

noncomputable def fPlusPin (k : Fin n) : (LX n).Formula α :=
  fo% ∀ x y z, ((fPlus k)⟨x, y, z⟩ ↔ ((fIsMin⟨y⟩ ∧ x ≐ z) ∨
    ∃ y' z', fSucc⟨y', y⟩ ∧ fSucc⟨z', z⟩ ∧ (fPlus k)⟨x, y', z'⟩))

noncomputable def fNumEq (k : Fin n) (p q : α) : (LX n).Formula α :=
  fo%[p, q] (∀ d, ((∃ x, (fPlus k)⟨p, d, x⟩ ∧ fInTok⟨p, x⟩) ↔
      (∃ y, (fPlus k)⟨q, d, y⟩ ∧ fInTok⟨q, y⟩))) ∧
    ∀ d x y, (fPlus k)⟨p, d, x⟩ → fInTok⟨p, x⟩ → (fPlus k)⟨q, d, y⟩ → fInTok⟨q, y⟩ →
      fDcEq⟨x, y⟩

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fDcEq (x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fDcEq x y) v ↔ DcEq (v x) (v y) := by
  unfold fDcEq DcEq
  rw [realize_bigAnd]
  constructor
  · intro h c c' hc hc'
    by_contra hne
    have := h (∼ (fSym c x ⊓ fSym c' y)) (List.mem_flatMap.mpr ⟨c, mem_allSyms c,
      List.mem_map.mpr ⟨c', List.mem_filter.mpr ⟨mem_allSyms c', by simpa using hne⟩, rfl⟩⟩)
    fo_simp at this
    exact this ⟨hc, hc'⟩
  · intro h φ hφ
    obtain ⟨c, -, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hφ
    have hne : dcl c ≠ dcl c' := by simpa using (List.mem_filter.mp hc').2
    fo_simp
    exact fun ⟨hc, hc'⟩ => hne (h c c' hc hc')

@[simp, fo_rw] theorem realize_fPlusPin (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fPlusPin k) v ↔
      PlusPin (fun x y z => ρs k .plus ![x, y, z]) := by
  unfold fPlusPin PlusPin
  fo_simp
  constructor
  · intro h x y z
    rw [h x y z]
    constructor
    · rintro (⟨h1, h2⟩ | h) <;> [exact Or.inl ⟨h1, h2.symm⟩; exact Or.inr h]
    · rintro (⟨h1, h2⟩ | h) <;> [exact Or.inl ⟨h1, h2.symm⟩; exact Or.inr h]
  · intro h x y z
    rw [h x y z]
    constructor
    · rintro (⟨h1, h2⟩ | h) <;> [exact Or.inl ⟨h1, h2.symm⟩; exact Or.inr h]
    · rintro (⟨h1, h2⟩ | h) <;> [exact Or.inl ⟨h1, h2.symm⟩; exact Or.inr h]

@[simp, fo_rw] theorem realize_fNumEq (k : Fin n) (p q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fNumEq k p q) v ↔
      NumEq (fun x y z => ρs k .plus ![x, y, z]) (v p) (v q) := by
  unfold fNumEq NumEq
  fo_simp

end Forms

section View

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem plusPin_iff {P : A → A → A → Prop} (h : PlusPin P) (x y z : A) :
    P x y z ↔ idx e x + idx e y = idx e z := by
  induction hy : idx e y using Nat.strong_induction_on generalizing y z with
  | _ m ih =>
    rw [h x y z]
    simp only [isMin_iff e, succ_iff e]
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨y', z', h1, h2, h3⟩)
      · omega
      · rw [ih (idx e y') (by omega) y' z' rfl] at h3
        omega
    · intro hs
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · left; exact ⟨by omega, idx_inj e (by omega)⟩
      · right
        obtain ⟨y', hy'⟩ := exists_idx e (m - 1) (by have := idx_lt_card e y; omega)
        obtain ⟨z', hz'⟩ := exists_idx e (idx e z - 1) (by have := idx_lt_card e z; omega)
        refine ⟨y', z', by omega, by omega, ?_⟩
        rw [ih (idx e y') (by omega) y' z' rfl]
        omega

theorem dcEq_iff (x y : A) :
    DcEq x y ↔ dcl ((tk e x).syms[dg e x]'(dg_lt' e x)) = dcl ((tk e y).syms[dg e y]'(dg_lt' e y)) := by
  unfold DcEq
  simp only [sym_iff e]
  constructor
  · intro h; exact h _ _ rfl rfl
  · rintro h c c' rfl rfl; exact h

/-- The letters of the token of a token start, as a function of the offset. -/
theorem sym_at_offset (p x : A) (hp : dg e p = 0) (hx : ti e x = ti e p) :
    dg e x = idx e x - idx e p := by
  have h1 := idx_eq' e x
  have h2 := idx_eq' e p
  rw [hx] at h1; rw [hp] at h2
  omega

theorem map_eq_getElem {α β : Type} {f : α → β} {l1 l2 : List α} (h : l1.map f = l2.map f)
    (i : ℕ) (h1 : i < l1.length) (h2 : i < l2.length) : f l1[i] = f l2[i] := by
  have := congrArg (fun l => l[i]?) h
  simpa [h1, h2] using this

theorem getElem_idx_congr {α : Type} (l : List α) {a b : ℕ} (h : a = b) {ha : a < l.length} :
    l[a] = l[b]'(h ▸ ha) := by
  subst h; rfl

theorem tok_end_le (p : A) (hp0 : dg e p = 0) :
    idx e p + (tk e p).syms.length ≤ (ser j).length := by
  obtain ⟨x, -, -, hx3⟩ := exists_digit e p hp0 ((tk e p).syms.length - 1)
    (by have := syms_length_pos (tk e p); omega)
  have := idx_lt_card e x
  have := syms_length_pos (tk e p)
  omega

/-- The letter at offset `i` in the token of a token start. -/
theorem sym_in_tok (p x : A) (hp0 : dg e p = 0) (hx : ti e x = ti e p) :
    ∃ h : idx e x - idx e p < (tk e p).syms.length,
      (tk e x).syms[dg e x]'(dg_lt' e x) = (tk e p).syms[idx e x - idx e p] := by
  have hd := sym_at_offset e p x hp0 hx
  have ht := tk_eq_of_ti' e x p hx
  have hl := dg_lt' e x
  refine ⟨by rw [← hd, ← ht]; exact hl, ?_⟩
  simp only [ht, hd]

theorem numEq_iff {P : A → A → A → Prop} (hP : PlusPin P) (p q : A) (hp : TS p) (hq : TS q) :
    NumEq P p q ↔ (tk e p).syms.map dcl = (tk e q).syms.map dcl := by
  have hp0 := (ts_iff e p).mp hp
  have hq0 := (ts_iff e q).mp hq
  have hlp := tok_end_le e p hp0
  have hlq := tok_end_le e q hq0
  unfold NumEq
  simp only [plusPin_iff e hP, inTok_iff e _ _ hp, inTok_iff e _ _ hq]
  have hex : ∀ (r : A), dg e r = 0 → idx e r + (tk e r).syms.length ≤ (ser j).length →
      ∀ d : A, (∃ x, idx e r + idx e d = idx e x ∧ ti e x = ti e r) ↔
        idx e d < (tk e r).syms.length := by
    intro r hr0 hlr d
    constructor
    · rintro ⟨x, hx1, hx2⟩
      have := (ti_eq_iff_idx e r x hr0).mp hx2
      omega
    · intro hd
      obtain ⟨x, hx⟩ := exists_idx e (idx e r + idx e d) (by omega)
      exact ⟨x, hx.symm, (ti_eq_iff_idx e r x hr0).mpr ⟨by omega, by omega⟩⟩
  simp only [hex p hp0 hlp, hex q hq0 hlq]
  constructor
  · rintro ⟨h1, h2⟩
    have hlen : (tk e p).syms.length = (tk e q).syms.length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨d, hd⟩ := exists_idx e (tk e p).syms.length (by omega)
        have := (h1 d).mpr (by omega); omega
      · obtain ⟨d, hd⟩ := exists_idx e (tk e q).syms.length (by omega)
        have := (h1 d).mp (by omega); omega
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp only [List.length_map] at hi1 hi2
    simp only [List.getElem_map]
    obtain ⟨d, hd⟩ := exists_idx e i (by omega)
    obtain ⟨x, hx⟩ := exists_idx e (idx e p + i) (by omega)
    obtain ⟨y, hy⟩ := exists_idx e (idx e q + i) (by omega)
    have hxt : ti e x = ti e p := (ti_eq_iff_idx e p x hp0).mpr ⟨by omega, by omega⟩
    have hyt : ti e y = ti e q := (ti_eq_iff_idx e q y hq0).mpr ⟨by omega, by omega⟩
    have := h2 d x y (by omega) hxt (by omega) hyt
    rw [dcEq_iff e] at this
    obtain ⟨hx1, hsx⟩ := sym_in_tok e p x hp0 hxt
    obtain ⟨hy1, hsy⟩ := sym_in_tok e q y hq0 hyt
    rw [hsx, hsy] at this
    rw [getElem_idx_congr _ (show idx e x - idx e p = i by omega),
      getElem_idx_congr _ (show idx e y - idx e q = i by omega)] at this
    exact this
  · intro h
    have hlen : (tk e p).syms.length = (tk e q).syms.length := by
      have := congrArg List.length h; simpa using this
    refine ⟨fun d => by rw [hlen], fun d x y hx hxt hy hyt => ?_⟩
    rw [dcEq_iff e]
    obtain ⟨h1, hsx⟩ := sym_in_tok e p x hp0 hxt
    obtain ⟨h2, hsy⟩ := sym_in_tok e q y hq0 hyt
    rw [hsx, hsy]
    have hi : idx e x - idx e p = idx e y - idx e q := by omega
    rw [map_eq_getElem h _ h1 (by omega), getElem_idx_congr _ hi]

theorem numEq_num_iff {P : A → A → A → Prop} (hP : PlusPin P) (p q : A) (hp : TS p) (hq : TS q)
    {K K' : Kind} {u u' : ℕ} (hu : tk e p = .num K u) (hu' : tk e q = .num K' u') :
    NumEq P p q ↔ u = u' := by
  rw [numEq_iff e hP p q hp hq, hu, hu']
  exact numSyms_dcl_iff K K' u u'

end View

end FCD
