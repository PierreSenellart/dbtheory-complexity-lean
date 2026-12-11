import Proof.Ix

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-! ### The letters of the word in the serialization -/

/-- The tokens before the word. -/
def tpre (j : Instance) : List Tok :=
  .num .univ j.program.univ :: (j.program.rels.flatMap relToks ++
    (.num .ans j.program.ans :: j.program.rules.flatMap ruleToks))

/-- The letters before the word. -/
def preS (j : Instance) : List Sym := (tpre j).flatMap Tok.syms

/-- The letters of the word. -/
def wsyms (j : Instance) : List Sym := j.word.flatMap (numSyms .letter)

/-- The number of letters before the word. -/
def Np (j : Instance) : ℕ := (preS j).length

theorem toks_split (j : Instance) : toks j = tpre j ++ j.word.map (.num .letter) := by
  simp [toks, tpre]

theorem ser_split (j : Instance) : ser j = preS j ++ wsyms j := by
  rw [ser, toks_split, List.flatMap_append, preS, wsyms, List.flatMap_map]
  rfl

theorem Np_pos (j : Instance) : 0 < Np j := by
  unfold Np preS tpre
  simp only [List.flatMap_cons, List.length_append]
  have := syms_length_pos (.num .univ j.program.univ)
  omega

theorem kind_tpre (j : Instance) (t : Tok) (ht : t ∈ tpre j) : t.kind ≠ some .letter := by
  simp only [tpre, List.mem_cons, List.mem_append, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨p, -, hp⟩ | rfl | ⟨ρ, -, hρ⟩
  · simp [Tok.kind]
  · simp only [relToks, List.mem_cons, List.mem_replicate] at hp
    rcases hp with rfl | ⟨-, rfl⟩ <;> simp [Tok.kind]
  · simp [Tok.kind]
  · simp only [ruleToks, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hρ
    rcases hρ with rfl | ⟨x, -, rfl⟩ | ⟨φ, -, hφ⟩
    · simp [Tok.kind]
    · simp [Tok.kind]
    · rw [atomToks_eq, List.mem_cons] at hφ
      rcases hφ with rfl | hφ
      · rcases atomHd_kind φ with h | h <;> rw [h] <;> simp
      · rcases atomIt_kind φ t hφ with h | h | h <;> rw [h] <;> simp

theorem kind_preS (j : Instance) (c : Sym) (hc : c ∈ preS j) : c.kind ≠ some .letter := by
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
  rw [kind_of_mem_syms t c hc]
  exact kind_tpre j t ht

theorem kind_wsyms (j : Instance) (c : Sym) (hc : c ∈ wsyms j) : c.kind = some .letter := by
  obtain ⟨a, -, hc⟩ := List.mem_flatMap.mp hc
  exact kind_of_mem_syms (.num .letter a) c hc

section Idx

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem sym_idx_iff (c : Sym) (a : A) :
    RelMap (symR c) ![a] ↔ (ser j)[idx e a]'(idx_lt_card e a) = c := by
  rw [← e.map_rel (symR c) (![a])]
  have : (e ∘ ![a]) = ![e a] := by ext i; fin_cases i; rfl
  rw [this, word_sym]
  rfl

theorem kindIs_idx_iff (K : Kind) (a : A) :
    KindIs K a ↔ ((ser j)[idx e a]'(idx_lt_card e a)).kind = some K := by
  unfold KindIs
  simp only [sym_idx_iff e]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro h; exact ⟨_, h, rfl⟩

theorem ts_idx_iff (a : A) : TS a ↔ ((ser j)[idx e a]'(idx_lt_card e a)).isStart = true := by
  unfold TS
  simp only [sym_idx_iff e]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro h; exact ⟨_, h, rfl⟩

theorem getElem_ser_pre (i : ℕ) (hi : i < Np j) :
    (ser j)[i]'(by rw [ser_split]; simp only [List.length_append]; unfold Np at hi; omega) =
      (preS j)[i] := by
  simp only [ser_split]
  rw [List.getElem_append_left hi]

theorem getElem_ser_w (i : ℕ) (hi : i < (wsyms j).length) :
    (ser j)[Np j + i]'(by rw [ser_split]; simp only [List.length_append]; unfold Np; omega) =
      (wsyms j)[i] := by
  simp only [ser_split]
  rw [List.getElem_append_right (by unfold Np; omega)]
  congr 1; unfold Np; omega

theorem ser_length : (ser j).length = Np j + (wsyms j).length := by
  rw [ser_split, List.length_append]; rfl

theorem letter_iff (a : A) : KindIs .letter a ↔ Np j ≤ idx e a := by
  rw [kindIs_idx_iff e]
  constructor
  · intro h
    by_contra hlt
    have hlt : idx e a < Np j := by omega
    rw [getElem_ser_pre _ hlt] at h
    exact kind_preS j _ (List.getElem_mem _) h
  · intro h
    have h1 := idx_lt_card e a
    rw [ser_length] at h1
    have := getElem_ser_w (j := j) (idx e a - Np j) (by omega)
    simp only [show Np j + (idx e a - Np j) = idx e a by omega] at this
    rw [this]
    exact kind_wsyms j _ (List.getElem_mem _)

end Idx

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- Where the `l`-th letter of the word begins, within the letters of the word. -/
def B (j : Instance) (l : ℕ) : ℕ := bstart (numSyms .letter) j.word l

theorem B_length (j : Instance) : B j j.word.length = (wsyms j).length := by
  simp [B, bstart, wsyms]

theorem B_succ (j : Instance) (l : ℕ) (hl : l < j.word.length) :
    B j (l + 1) = B j l + (numSyms .letter j.word[l]).length :=
  bstart_succ _ _ l hl

theorem B_strictMono (j : Instance) {l l' : ℕ} (h : l < l') (hl' : l' ≤ j.word.length) :
    B j l < B j l' := by
  have h1 := B_succ j l (by omega)
  have h2 : B j (l + 1) ≤ B j l' := bstart_mono _ _ (by omega)
  have := syms_length_pos (.num .letter j.word[l])
  simp only [Tok.syms] at this
  omega

theorem B_mono (j : Instance) {l l' : ℕ} (h : l ≤ l') : B j l ≤ B j l' := bstart_mono _ _ h

theorem B_inj (j : Instance) {l l' : ℕ} (hl : l ≤ j.word.length) (hl' : l' ≤ j.word.length)
    (h : B j l = B j l') : l = l' := by
  rcases lt_trichotomy l l' with h1 | h1 | h1
  · have := B_strictMono j h1 hl'; omega
  · exact h1
  · have := B_strictMono j h1 hl; omega

theorem B_le (j : Instance) (l : ℕ) (hl : l ≤ j.word.length) : B j l ≤ (wsyms j).length := by
  rw [← B_length]; exact B_mono j hl

/-- The letters of the word from letter `l₁` to letter `l₂`. -/
theorem wsyms_segment (j : Instance) (l1 l2 : ℕ) (h : l1 ≤ l2) :
    ((wsyms j).drop (B j l1)).take (B j l2 - B j l1) =
      ((j.word.drop l1).take (l2 - l1)).flatMap (numSyms .letter) := by
  unfold wsyms B
  generalize j.word = w
  induction w generalizing l1 l2 with
  | nil => simp [bstart]
  | cons a w ih =>
    rcases l1 with _ | l1
    · rcases l2 with _ | l2
      · simp [bstart]
      · simp only [bstart_zero, List.drop_zero, Nat.sub_zero, bstart_cons_succ,
          List.flatMap_cons, List.take_succ_cons]
        rw [List.take_append, List.take_of_length_le (by omega)]
        congr 1
        have := ih 0 l2 (Nat.zero_le _)
        simp only [bstart_zero, List.drop_zero, Nat.sub_zero] at this
        rw [← this]
        congr 1; omega
    · rcases l2 with _ | l2
      · omega
      · simp only [bstart_cons_succ, List.flatMap_cons, List.drop_succ_cons,
          Nat.add_sub_add_left, Nat.add_sub_add_right]
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          show (numSyms .letter a).length + bstart (numSyms .letter) w l1 -
            (numSyms .letter a).length = bstart (numSyms .letter) w l1 by omega]
        exact ih l1 l2 (by omega)

theorem flatMap_numSyms_letter_inj {u u' : List ℕ}
    (h : u.flatMap (numSyms .letter) = u'.flatMap (numSyms .letter)) : u = u' := by
  have key : ∀ v : List ℕ, v.flatMap (numSyms .letter) = (v.map (.num .letter)).flatMap Tok.syms := by
    intro v; rw [List.flatMap_map]; rfl
  have h1 := tokenize_flatMap (u.map (.num .letter))
  rw [← key, h, key, tokenize_flatMap] at h1
  exact (List.map_injective_iff.mpr (fun a b h => (Tok.num.inj h).2) h1).symm

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- The position just after `z` begins a letter of the word, or `z` is the last position. -/
def Bnd (z : A) : Prop := (∃ z', Succ z z' ∧ TS z' ∧ KindIs .letter z') ∨ ∀ z', ¬ Lt z z'

/-- Two positions carry the same letter. -/
def SymEq (z z' : A) : Prop := ∀ c : Sym, RelMap (symR c) ![z] ↔ RelMap (symR c) ![z']

/-- The positions strictly after `x` up to `y`, and those after `x'` up to `y'`, carry the same
letters (offsets are read through `P`). -/
def WEq (P : A → A → A → Prop) (x y x' y' : A) : Prop :=
  (∀ d, (∃ z, P x d z ∧ Lt x z ∧ Le' z y) ↔ (∃ z', P x' d z' ∧ Lt x' z' ∧ Le' z' y')) ∧
    ∀ d z z', P x d z → Lt x z → Le' z y → P x' d z' → Lt x' z' → Le' z' y' → SymEq z z'

/-- A factor of the word, delimited by two boundaries. -/
def FPair (x y : A) : Prop := Le' x y ∧ Bnd x ∧ Bnd y

end Defs

section Forms

variable {n : ℕ} {α : Type}

noncomputable def fBnd (z : α) : (LX n).Formula α :=
  fo%[z] (∃ z', fSucc⟨z, z'⟩ ∧ fTS⟨z'⟩ ∧ (fKind .letter)⟨z'⟩) ∨ ∀ z', ¬ fLt⟨z, z'⟩

noncomputable def fSymEq (z z' : α) : (LX n).Formula α :=
  bigAnd (allSyms.map fun c => (fSym c z).iff (fSym c z'))

noncomputable def fWEq (k : Fin n) (x y x' y' : α) : (LX n).Formula α :=
  fo%[x, y, x', y'] (∀ d, ((∃ z, (fPlus k)⟨x, d, z⟩ ∧ fLt⟨x, z⟩ ∧ fLe⟨z, y⟩) ↔
      (∃ z', (fPlus k)⟨x', d, z'⟩ ∧ fLt⟨x', z'⟩ ∧ fLe⟨z', y'⟩))) ∧
    ∀ d z z', (fPlus k)⟨x, d, z⟩ → fLt⟨x, z⟩ → fLe⟨z, y⟩ → (fPlus k)⟨x', d, z'⟩ →
      fLt⟨x', z'⟩ → fLe⟨z', y'⟩ → fSymEq⟨z, z'⟩

noncomputable def fFPair (x y : α) : (LX n).Formula α :=
  fo%[x, y] fLe⟨x, y⟩ ∧ fBnd⟨x⟩ ∧ fBnd⟨y⟩

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fBnd (z : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fBnd z) v ↔ Bnd (v z) := by
  unfold fBnd; fo_simp; rfl

@[simp, fo_rw] theorem realize_fSymEq (z z' : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fSymEq z z') v ↔ SymEq (v z) (v z') := by
  unfold fSymEq SymEq
  rw [realize_bigAnd]
  constructor
  · intro h c
    have := h _ (List.mem_map.mpr ⟨c, mem_allSyms c, rfl⟩)
    fo_simp at this; exact this
  · rintro h φ hφ
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hφ
    fo_simp; exact h c

@[simp, fo_rw] theorem realize_fWEq (k : Fin n) (x y x' y' : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fWEq k x y x' y') v ↔
      WEq (fun a b c => ρs k .plus ![a, b, c]) (v x) (v y) (v x') (v y') := by
  unfold fWEq; fo_simp; rfl

@[simp, fo_rw] theorem realize_fFPair (x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fFPair x y) v ↔ FPair (v x) (v y) := by
  unfold fFPair; fo_simp; rfl

end Forms

section View

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem wsyms_getElem (l d : ℕ) (hl : l < j.word.length)
    (hd : d < (numSyms .letter j.word[l]).length) (h : B j l + d < (wsyms j).length) :
    (wsyms j)[B j l + d] = (numSyms .letter j.word[l])[d] :=
  getElem_flatMap_bstart (numSyms .letter) j.word l d hl hd h

theorem wsyms_isStart (i : ℕ) (hi : i < (wsyms j).length) :
    ((wsyms j)[i]).isStart = true ↔ ∃ l < j.word.length, i = B j l := by
  obtain ⟨l, d, hl, hd, rfl⟩ := exists_bstart (numSyms .letter) j.word i hi
  show ((wsyms j)[B j l + d]'hi).isStart = true ↔ ∃ l' < j.word.length, B j l + d = B j l'
  have := wsyms_getElem (j := j) l d hl hd hi
  simp only [this]
  have key : ((numSyms .letter j.word[l])[d]'hd).isStart = true ↔ d = 0 :=
    isStart_getElem_syms (Tok.num .letter j.word[l]) d hd
  rw [key]
  constructor
  · rintro rfl; exact ⟨l, hl, rfl⟩
  · rintro ⟨l', hl', h⟩
    have hle : B j l ≤ B j l' := by omega
    have hle' : B j l' ≤ B j l + d := by omega
    have h1 : l ≤ l' := by
      by_contra hc; have := B_strictMono j (show l' < l by omega) (by omega); omega
    rcases h1.lt_or_eq with h1 | rfl
    · have := B_succ j l hl
      have := B_mono j (show l + 1 ≤ l' by omega)
      omega
    · omega

theorem bnd_iff (z : A) : Bnd z ↔ ∃ l ≤ j.word.length, idx e z + 1 = Np j + B j l := by
  unfold Bnd
  simp only [succ_iff e, ts_idx_iff e, letter_iff e, lt_iff_idx e]
  have hz := idx_lt_card e z
  rw [ser_length] at hz
  constructor
  · rintro (⟨z', h1, h2, h3⟩ | h)
    · have hz' := idx_lt_card e z'
      rw [ser_length] at hz'
      have := getElem_ser_w (j := j) (idx e z' - Np j) (by omega)
      simp only [show Np j + (idx e z' - Np j) = idx e z' by omega] at this
      rw [this, wsyms_isStart] at h2
      obtain ⟨l, hl, hl'⟩ := h2
      exact ⟨l, hl.le, by omega⟩
    · refine ⟨j.word.length, le_rfl, ?_⟩
      rw [B_length]
      by_contra hne
      obtain ⟨z', hz'⟩ := exists_idx e (idx e z + 1) (by rw [ser_length]; omega)
      exact h z' (by omega)
  · rintro ⟨l, hl, hzl⟩
    rcases hl.lt_or_eq with hl | rfl
    · left
      have hBl : B j l < (wsyms j).length := by
        rw [← B_length]; exact B_strictMono j hl le_rfl
      obtain ⟨z', hz'⟩ := exists_idx e (idx e z + 1) (by rw [ser_length]; omega)
      refine ⟨z', hz', ?_, by omega⟩
      have := getElem_ser_w (j := j) (B j l) hBl
      have hh : (ser j)[idx e z']'(idx_lt_card e z') =
          (ser j)[Np j + B j l]'(by rw [ser_length]; omega) := by
        congr 1; omega
      rw [hh, this, wsyms_isStart]
      exact ⟨l, hl, rfl⟩
    · right
      intro z' hz'
      have := idx_lt_card e z'
      rw [ser_length, ← B_length] at this
      omega

theorem symEq_iff (z z' : A) : SymEq z z' ↔ (ser j)[idx e z]'(idx_lt_card e z) =
    (ser j)[idx e z']'(idx_lt_card e z') := by
  unfold SymEq
  simp only [sym_idx_iff e]
  constructor
  · intro h; exact ((h _).mp rfl).symm
  · intro h c; rw [h]

/-- A segment of the serialization. -/
def seg (j : Instance) (i k : ℕ) : List Sym := ((ser j).drop i).take k

theorem wEq_iff {P : A → A → A → Prop} (hP : PlusPin P) (x y x' y' : A)
    (hxy : idx e x ≤ idx e y) (hxy' : idx e x' ≤ idx e y') :
    WEq P x y x' y' ↔
      seg j (idx e x + 1) (idx e y - idx e x) = seg j (idx e x' + 1) (idx e y' - idx e x') := by
  unfold WEq
  simp only [plusPin_iff e hP, lt_iff_idx e, le_iff_idx e, symEq_iff e]
  have hy := idx_lt_card e y
  have hy' := idx_lt_card e y'
  have hex : ∀ (a b : A), idx e a ≤ idx e b → ∀ d : A,
      (∃ z, idx e a + idx e d = idx e z ∧ idx e a < idx e z ∧ idx e z ≤ idx e b) ↔
        (1 ≤ idx e d ∧ idx e d ≤ idx e b - idx e a) := by
    intro a b hab d
    constructor
    · rintro ⟨z, h1, h2, h3⟩; omega
    · rintro ⟨h1, h2⟩
      obtain ⟨z, hz⟩ := exists_idx e (idx e a + idx e d) (by have := idx_lt_card e b; omega)
      exact ⟨z, hz.symm, by omega, by omega⟩
  simp only [hex x y hxy, hex x' y' hxy']
  have hl1 : (seg j (idx e x + 1) (idx e y - idx e x)).length = idx e y - idx e x := by
    simp [seg]; omega
  have hl2 : (seg j (idx e x' + 1) (idx e y' - idx e x')).length = idx e y' - idx e x' := by
    simp [seg]; omega
  have hget : ∀ (a : A) (L : ℕ) (i : ℕ) (hi : i < (seg j (idx e a + 1) L).length),
      (seg j (idx e a + 1) L)[i] = (ser j)[idx e a + 1 + i]'(by simp [seg] at hi; omega) := by
    intro a L i hi
    simp [seg, List.getElem_take, List.getElem_drop]
  constructor
  · rintro ⟨h1, h2⟩
    have hL : idx e y - idx e x = idx e y' - idx e x' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨d, hd⟩ := exists_idx e (idx e y' - idx e x') (by omega)
        have := (h1 d).mpr ⟨by omega, by omega⟩; omega
      · obtain ⟨d, hd⟩ := exists_idx e (idx e y - idx e x) (by omega)
        have := (h1 d).mp ⟨by omega, by omega⟩; omega
    apply List.ext_getElem (by rw [hl1, hl2, hL])
    intro i hi1 hi2
    rw [hget, hget]
    obtain ⟨d, hd⟩ := exists_idx e (i + 1) (by rw [hl1] at hi1; omega)
    obtain ⟨z, hz⟩ := exists_idx e (idx e x + 1 + i) (by rw [hl1] at hi1; omega)
    obtain ⟨z', hz'⟩ := exists_idx e (idx e x' + 1 + i) (by rw [hl2] at hi2; omega)
    have := h2 d z z' (by omega) (by omega) (by rw [hl1] at hi1; omega) (by omega) (by omega)
      (by rw [hl2] at hi2; omega)
    simp only [hz, hz'] at this
    exact this
  · intro h
    have hL : idx e y - idx e x = idx e y' - idx e x' := by rw [← hl1, ← hl2, h]
    refine ⟨fun d => by rw [hL], fun d z z' h1 h2 h3 h4 h5 h6 => ?_⟩
    have hi : idx e d - 1 < (seg j (idx e x + 1) (idx e y - idx e x)).length := by
      rw [hl1]; omega
    have := congrArg (fun l => l[idx e d - 1]?) h
    simp only [List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show idx e d - 1 < (seg j (idx e x' + 1)
        (idx e y' - idx e x')).length by rw [hl2]; omega), Option.some.injEq] at this
    rw [hget, hget] at this
    have e1 : (ser j)[idx e z]'(idx_lt_card e z) =
        (ser j)[idx e x + 1 + (idx e d - 1)]'(by omega) := by congr 1; omega
    have e2 : (ser j)[idx e z']'(idx_lt_card e z') =
        (ser j)[idx e x' + 1 + (idx e d - 1)]'(by omega) := by congr 1; omega
    rw [e1, e2]; exact this

end View

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Word

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem fPair_iff (x y : A) : FPair x y ↔ ∃ l1 l2, l1 ≤ l2 ∧ l2 ≤ j.word.length ∧
    idx e x + 1 = Np j + B j l1 ∧ idx e y + 1 = Np j + B j l2 := by
  unfold FPair
  rw [le_iff_idx e, bnd_iff e, bnd_iff e]
  constructor
  · rintro ⟨h, ⟨l1, hl1, h1⟩, ⟨l2, hl2, h2⟩⟩
    refine ⟨l1, l2, ?_, hl2, h1, h2⟩
    by_contra hc
    have := B_strictMono j (show l2 < l1 by omega) hl1
    omega
  · rintro ⟨l1, l2, h12, hl2, h1, h2⟩
    exact ⟨by have := B_mono j h12; omega, ⟨l1, by omega, h1⟩, ⟨l2, hl2, h2⟩⟩

theorem seg_letters (l1 l2 : ℕ) (h : l1 ≤ l2) :
    seg j (Np j + B j l1) (B j l2 - B j l1) =
      ((j.word.drop l1).take (l2 - l1)).flatMap (numSyms .letter) := by
  unfold seg
  rw [ser_split, List.drop_append, List.drop_of_length_le (by unfold Np; omega), List.nil_append,
    show Np j + B j l1 - (preS j).length = B j l1 by unfold Np; omega]
  exact wsyms_segment j l1 l2 h

/-- The word of a factor pair. -/
def fwd (x y : A) : List ℕ :=
  (tokenize (seg j (idx e x + 1) (idx e y - idx e x))).map Tok.val

theorem fwd_eq (x y : A) (l1 l2 : ℕ) (h12 : l1 ≤ l2)
    (h1 : idx e x + 1 = Np j + B j l1) (h2 : idx e y + 1 = Np j + B j l2) :
    fwd e x y = (j.word.drop l1).take (l2 - l1) := by
  unfold fwd
  rw [show idx e x + 1 = Np j + B j l1 from h1, show idx e y - idx e x = B j l2 - B j l1 by omega,
    seg_letters l1 l2 h12]
  have : ((j.word.drop l1).take (l2 - l1)).flatMap (numSyms .letter) =
      (((j.word.drop l1).take (l2 - l1)).map (.num .letter)).flatMap Tok.syms := by
    rw [List.flatMap_map]; rfl
  rw [this, tokenize_flatMap, List.map_map]
  exact List.map_id' _ |>.trans rfl

theorem seg_fwd (x y : A) (h : FPair x y) :
    seg j (idx e x + 1) (idx e y - idx e x) = (fwd e x y).flatMap (numSyms .letter) := by
  obtain ⟨l1, l2, h12, hl2, h1, h2⟩ := (fPair_iff e x y).mp h
  rw [fwd_eq e x y l1 l2 h12 h1 h2, show idx e x + 1 = Np j + B j l1 from h1,
    show idx e y - idx e x = B j l2 - B j l1 by omega, seg_letters l1 l2 h12]

theorem fwd_infix (x y : A) (h : FPair x y) : fwd e x y <:+: j.word := by
  obtain ⟨l1, l2, h12, hl2, h1, h2⟩ := (fPair_iff e x y).mp h
  rw [fwd_eq e x y l1 l2 h12 h1 h2]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem wEq_fpair_iff {P : A → A → A → Prop} (hP : PlusPin P) (x y x' y' : A) (h : FPair x y)
    (h' : FPair x' y') : WEq P x y x' y' ↔ fwd e x y = fwd e x' y' := by
  have hxy := (le_iff_idx e x y).mp h.1
  have hxy' := (le_iff_idx e x' y').mp h'.1
  rw [wEq_iff e hP x y x' y' hxy hxy', seg_fwd e x y h, seg_fwd e x' y' h']
  exact ⟨flatMap_numSyms_letter_inj, fun h => by rw [h]⟩

/-- Every factor of the word is the word of a factor pair. -/
theorem exists_fpair (u : List ℕ) (hu : u <:+: j.word) :
    ∃ x y : A, FPair x y ∧ fwd e x y = u := by
  obtain ⟨s, t, hst⟩ := hu
  have hl : s.length + u.length ≤ j.word.length := by rw [← hst]; simp
  have hB1 := B_le j s.length (by omega)
  have hB2 := B_le j (s.length + u.length) hl
  have hN := Np_pos j
  have hc := ser_length (j := j)
  obtain ⟨x, hx⟩ := exists_idx e (Np j + B j s.length - 1) (by omega)
  obtain ⟨y, hy⟩ := exists_idx e (Np j + B j (s.length + u.length) - 1) (by omega)
  have hmono := B_mono j (show s.length ≤ s.length + u.length by omega)
  refine ⟨x, y, (fPair_iff e x y).mpr ⟨s.length, s.length + u.length, by omega, hl,
    by omega, by omega⟩, ?_⟩
  rw [fwd_eq e x y s.length (s.length + u.length) (by omega) (by omega) (by omega)]
  rw [← hst]
  simp

end Word

end FCD
