import Proof.Basic

/-- Normalizes comparisons and equalities of explicit lists of naturals. -/
macro "key_simp" : tactic => `(tactic| simp only [List.cons_lt_cons_iff, List.cons.injEq,
  List.not_lt_nil, List.nil_lt_cons, lt_self_iff_false, true_and, and_true, false_or, or_false,
  and_false, false_and, Nat.lt_irrefl, Nat.zero_lt_one, true_or, or_true, zero_ne_one,
  one_ne_zero, Nat.succ_ne_self, not_true, not_false_eq_true, OfNat.ofNat_ne_zero,
  Nat.ofNat_pos, reduceCtorEq, List.cons_ne_nil, List.nil_eq ] at *)

namespace FCD

open Problem Spec FirstOrder Language Structure

section Inversion

variable {j : Instance}

theorem valid_k0 (t : Tok) : Valid j [0] t ↔ t = .num .univ j.program.univ := by
  simp [Valid]

theorem valid_k1m0 (m : ℕ) (t : Tok) :
    Valid j [1, m, 0] t ↔ ∃ p, j.program.rels[m]? = some p ∧ t = .num .rel p.1 := by
  simp [Valid]

theorem valid_k1m1i (m i : ℕ) (t : Tok) :
    Valid j [1, m, 1, i] t ↔ ∃ p, j.program.rels[m]? = some p ∧ i < p.2 ∧ t = .tally := by
  simp [Valid]

theorem valid_k2 (t : Tok) : Valid j [2] t ↔ t = .num .ans j.program.ans := by
  simp [Valid]

theorem valid_k3r0 (r : ℕ) (t : Tok) :
    Valid j [3, r, 0] t ↔ ∃ ρ, j.program.rules[r]? = some ρ ∧ t = .num .head ρ.head := by
  simp [Valid]

theorem valid_k3r1i (r i : ℕ) (t : Tok) :
    Valid j [3, r, 1, i] t ↔ ∃ ρ x, j.program.rules[r]? = some ρ ∧ ρ.headArgs[i]? = some x ∧
      t = .num .harg x := by
  simp [Valid]

theorem valid_k3r2a0 (r a : ℕ) (t : Tok) :
    Valid j [3, r, 2, a, 0] t ↔ ∃ ρ φ, j.program.rules[r]? = some ρ ∧ ρ.body[a]? = some φ ∧
      t = atomHd φ := by
  simp [Valid]

theorem valid_k3r2a1i (r a i : ℕ) (t : Tok) :
    Valid j [3, r, 2, a, 1, i] t ↔ ∃ ρ φ, j.program.rules[r]? = some ρ ∧ ρ.body[a]? = some φ ∧
      (atomIt φ)[i]? = some t := by
  simp [Valid]

theorem valid_k4l (l : ℕ) (t : Tok) :
    Valid j [4, l] t ↔ ∃ a, j.word[l]? = some a ∧ t = .num .letter a := by
  simp [Valid]

end Inversion

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure

/-! ### Position predicates -/

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- Strict order of positions. -/
def Lt (a b : A) : Prop := RelMap ltR ![a, b]

/-- Non-strict order of positions. -/
def Le' (a b : A) : Prop := a = b ∨ Lt a b

/-- The least position. -/
def IsMin (a : A) : Prop := ∀ y, ¬ Lt y a

/-- `b` immediately follows `a`. -/
def Succ (a b : A) : Prop := Lt a b ∧ ∀ z, ¬ (Lt a z ∧ Lt z b)

/-- `x` belongs to the token beginning at `p`. -/
def InTok (p x : A) : Prop := Le' p x ∧ ∀ y, Lt p y → Le' y x → ¬ TS y

/-- `q'` begins the token just before the token of `q`. -/
def PrevTok (q' q : A) : Prop := TS q' ∧ Lt q' q ∧ ∀ y, Lt q' y → Lt y q → ¬ TS y

/-- Kinds of the rules part. -/
def isRuleK : Option Kind → Bool
  | some .head | some .harg | some .eqv | some .pterm | some .pvar | some .rsym | some .rarg => true
  | _ => false

/-- Kinds of atom starts. -/
def isAtomK : Option Kind → Bool
  | some .eqv | some .rsym => true
  | _ => false

/-- Kinds of atom items. -/
def isItemK : Option Kind → Bool
  | some .pterm | some .pvar | some .rarg => true
  | _ => false

/-- Positions whose letter has a kind satisfying `p`. -/
def KindSat (p : Option Kind → Bool) (x : A) : Prop :=
  ∃ c : Sym, p c.kind = true ∧ RelMap (symR c) ![x]

/-- `x` belongs to the rule whose head token begins at `r`. -/
def InRule (r x : A) : Prop :=
  TS r ∧ KindIs .head r ∧ Le' r x ∧ KindSat isRuleK x ∧
    ∀ y, Lt r y → Le' y x → ¬ (TS y ∧ KindIs .head y)

/-- `x` is an item of the atom beginning at `p`. -/
def InAtom (p x : A) : Prop :=
  TS p ∧ KindSat isAtomK p ∧ Lt p x ∧ KindSat isItemK x ∧
    ∀ y, Lt p y → Le' y x → ¬ (TS y ∧ KindSat isAtomK y)

end Defs

section View

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem lt_kk_iff (a b : A) : Lt a b ↔ kk e a < kk e b ∨ (kk e a = kk e b ∧ dg e a < dg e b) := by
  rw [Lt, lt_iff e, kk_lt_iff e, kk_eq_iff e]

theorem le_kk_iff (a b : A) : Le' a b ↔ kk e a < kk e b ∨ (kk e a = kk e b ∧ dg e a ≤ dg e b) := by
  rw [Le', lt_kk_iff e]
  constructor
  · rintro (rfl | h | h)
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2.le⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl h)
    · rcases h2.lt_or_eq with h2 | h2
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inl (ext_of e a b ((kk_eq_iff e a b).mp h1) h2)

theorem kindSat_iff (p : Option Kind → Bool) (a : A) : KindSat p a ↔ p (tk e a).kind = true := by
  unfold KindSat
  simp only [sym_iff e]
  constructor
  · rintro ⟨c, hc, rfl⟩; rwa [kind_getElem_syms] at hc
  · intro h; exact ⟨_, by rw [kind_getElem_syms]; exact h, rfl⟩

theorem valid_kind_key {k : List ℕ} {t : Tok} (h : Valid j k t) (P : Option Kind → List ℕ → Prop)
    (h0 : P (some .univ) [0]) (h1 : ∀ m, P (some .rel) [1, m, 0])
    (h2 : ∀ m i, P none [1, m, 1, i]) (h3 : P (some .ans) [2])
    (h4 : ∀ r, P (some .head) [3, r, 0]) (h5 : ∀ r i, P (some .harg) [3, r, 1, i])
    (h6 : ∀ r a, P (some .eqv) [3, r, 2, a, 0]) (h6' : ∀ r a, P (some .rsym) [3, r, 2, a, 0])
    (h7 : ∀ r a i, P (some .pterm) [3, r, 2, a, 1, i])
    (h7' : ∀ r a i, P (some .pvar) [3, r, 2, a, 1, i])
    (h7'' : ∀ r a i, P (some .rarg) [3, r, 2, a, 1, i])
    (h8 : ∀ l, P (some .letter) [4, l]) : P t.kind k := by
  rcases valid_cases h with ⟨rfl, hk⟩ | ⟨m, rfl, hk⟩ | ⟨m, i, rfl, rfl⟩ | ⟨rfl, hk⟩ |
    ⟨r, rfl, hk⟩ | ⟨r, i, rfl, hk⟩ | ⟨r, i, rfl, hk | hk⟩ | ⟨r, a, i, rfl, hk | hk | hk⟩ |
    ⟨l, rfl, hk⟩ <;> (try rw [hk]) <;> first
    | exact h0 | exact h1 _ | exact h2 _ _ | exact h3 | exact h4 _ | exact h5 _ _
    | exact h6 _ _ | exact h6' _ _ | exact h7 _ _ _ | exact h7' _ _ _ | exact h7'' _ _ _
    | exact h8 _

theorem ruleK_iff (a : A) : isRuleK (tk e a).kind = true ↔ ∃ r rest, kk e a = 3 :: r :: rest :=
  valid_kind_key (valid_kk e a) (fun K k => isRuleK K = true ↔ ∃ r rest, k = 3 :: r :: rest)
    (by simp [isRuleK]) (by simp [isRuleK]) (by simp [isRuleK]) (by simp [isRuleK])
    (by simp [isRuleK]) (by simp [isRuleK]) (by simp [isRuleK]) (by simp [isRuleK])
    (by simp [isRuleK]) (by simp [isRuleK]) (by simp [isRuleK]) (by simp [isRuleK])

theorem headK_iff (a : A) : (tk e a).kind = some .head ↔ ∃ r, kk e a = [3, r, 0] :=
  valid_kind_key (valid_kk e a) (fun K k => K = some .head ↔ ∃ r, k = [3, r, 0])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)

theorem atomK_iff (a : A) : isAtomK (tk e a).kind = true ↔ ∃ r i, kk e a = [3, r, 2, i, 0] :=
  valid_kind_key (valid_kk e a) (fun K k => isAtomK K = true ↔ ∃ r i, k = [3, r, 2, i, 0])
    (by simp [isAtomK]) (by simp [isAtomK]) (by simp [isAtomK]) (by simp [isAtomK])
    (by simp [isAtomK]) (by simp [isAtomK]) (by simp [isAtomK]) (by simp [isAtomK])
    (by simp [isAtomK]) (by simp [isAtomK]) (by simp [isAtomK]) (by simp [isAtomK])

theorem itemK_iff (a : A) :
    isItemK (tk e a).kind = true ↔ ∃ r i k, kk e a = [3, r, 2, i, 1, k] :=
  valid_kind_key (valid_kk e a) (fun K k => isItemK K = true ↔ ∃ r i l, k = [3, r, 2, i, 1, l])
    (by simp [isItemK]) (by simp [isItemK]) (by simp [isItemK]) (by simp [isItemK])
    (by simp [isItemK]) (by simp [isItemK]) (by simp [isItemK]) (by simp [isItemK])
    (by simp [isItemK]) (by simp [isItemK]) (by simp [isItemK]) (by simp [isItemK])

theorem rule_of_valid {r : ℕ} {rest : List ℕ} {t : Tok} (h : Valid j (3 :: r :: rest) t) :
    ∃ ρ, j.program.rules[r]? = some ρ := by
  rcases h with ⟨h, -⟩ | ⟨m, p, -, h, -⟩ | ⟨m, p, i, -, -, h, -⟩ | ⟨h, -⟩ | ⟨r', ρ, hρ, h, -⟩ |
    ⟨r', ρ, i, x, hρ, -, h, -⟩ | ⟨r', ρ, a, φ, hρ, -, h, -⟩ | ⟨r', ρ, a, φ, i, hρ, -, -, h⟩ |
    ⟨l, a, -, h, -⟩ <;> simp only [List.cons.injEq, List.ne_cons_self] at h <;>
    (try omega) <;> (try exact ⟨ρ, h.2.1 ▸ hρ⟩)
  all_goals simp_all

theorem k3_lt (a b : ℕ) (s t : List ℕ) :
    (3 :: a :: s : List ℕ) < 3 :: b :: t ↔ a < b ∨ (a = b ∧ s < t) := by
  simp [List.cons_lt_cons_iff]

theorem singleton_zero_le (rest : List ℕ) (h : rest ≠ []) : ([0] : List ℕ) ≤ rest := by
  obtain ⟨a, tl, rfl⟩ := List.exists_cons_of_ne_nil h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact le_of_lt_or_eq (by
      rcases tl with _ | ⟨b, tl⟩
      · exact Or.inr rfl
      · exact Or.inl (by simp [List.cons_lt_cons_iff]))
  · exact le_of_lt (by simp [List.cons_lt_cons_iff, ha])

theorem rest_ne_nil_of_valid {r : ℕ} {rest : List ℕ} {t : Tok} (h : Valid j (3 :: r :: rest) t) :
    rest ≠ [] := by
  rintro rfl
  rcases h with ⟨h, -⟩ | ⟨m, p, -, h, -⟩ | ⟨m, p, i, -, -, h, -⟩ | ⟨h, -⟩ | ⟨r', ρ, hρ, h, -⟩ |
    ⟨r', ρ, i, x, hρ, -, h, -⟩ | ⟨r', ρ, a, φ, hρ, -, h, -⟩ | ⟨r', ρ, a, φ, i, hρ, -, -, h⟩ |
    ⟨l, a, -, h, -⟩ <;> simp at h

theorem inRule_iff (r x : A) :
    InRule r x ↔ ∃ ri, kk e r = [3, ri, 0] ∧ dg e r = 0 ∧ ∃ rest, kk e x = 3 :: ri :: rest := by
  unfold InRule
  rw [ts_iff e, kindIs_iff e, headK_iff e, kindSat_iff e, ruleK_iff e, le_kk_iff e]
  constructor
  · rintro ⟨hd, ⟨ri, hr⟩, hle, ⟨ri', rest, hx⟩, hno⟩
    refine ⟨ri, hr, hd, rest, ?_⟩
    rw [hx]
    congr 1; congr 1
    have hle' : ri ≤ ri' := by
      rw [hr, hx] at hle
      rcases hle with h | ⟨h, -⟩
      · simp only [List.cons_lt_cons_iff, lt_self_iff_false, true_and, false_or] at h
        rcases h with h | ⟨rfl, -⟩
        · exact h.le
        · exact le_rfl
      · simp only [List.cons.injEq] at h; exact h.2.1.le
    by_contra hne
    have hlt : ri < ri' := lt_of_le_of_ne hle' (Ne.symm hne)
    have hv := valid_kk e x
    rw [hx] at hv
    obtain ⟨ρ, hρ⟩ := rule_of_valid hv
    obtain ⟨y, hy1, hy2, hy3⟩ := exists_of_valid e [3, ri', 0] (.num .head ρ.head)
      ((valid_k3r0 ri' _).mpr ⟨ρ, hρ, rfl⟩) 0 (syms_length_pos _)
    apply hno y
    · rw [lt_kk_iff e, hr, hy1]
      left; simp [List.cons_lt_cons_iff, hlt]
    · rw [le_kk_iff e, hy1, hx]
      have h0 := singleton_zero_le rest (rest_ne_nil_of_valid hv)
      rcases h0.lt_or_eq with h0 | h0
      · left; simp [List.cons_lt_cons_iff, h0]
      · right; refine ⟨by rw [← h0], by rw [hy3]; exact Nat.zero_le _⟩
    · rw [ts_iff e, kindIs_iff e, headK_iff e]; exact ⟨hy3, ri', hy1⟩
  · rintro ⟨ri, hr, hd, rest, hx⟩
    have hv := valid_kk e x
    rw [hx] at hv
    refine ⟨hd, ⟨ri, hr⟩, ?_, ⟨ri, rest, hx⟩, ?_⟩
    · rw [hr, hx]
      have h0 := singleton_zero_le rest (rest_ne_nil_of_valid hv)
      rcases h0.lt_or_eq with h0 | h0
      · left; simp [List.cons_lt_cons_iff, h0]
      · right; refine ⟨by rw [← h0], by rw [hd]; exact Nat.zero_le _⟩
    · rintro y hy hyx ⟨hT, hK⟩
      rw [ts_iff e] at hT
      rw [kindIs_iff e, headK_iff e] at hK
      obtain ⟨ri'', hy'⟩ := hK
      rw [lt_kk_iff e, hr, hy', hd, hT] at hy
      rw [le_kk_iff e, hy', hx] at hyx
      have h1 : ri < ri'' := by
        rcases hy with h | ⟨-, h'⟩
        · rw [k3_lt] at h
          rcases h with h | ⟨-, h⟩
          · exact h
          · simp at h
        · exact absurd h' (lt_irrefl 0)
      have h2 : ri'' ≤ ri := by
        rcases hyx with h | ⟨h, -⟩
        · rw [k3_lt] at h
          rcases h with h | ⟨h, -⟩
          · exact h.le
          · exact h.le
        · simp only [List.cons.injEq] at h; exact h.2.1.le
      omega

theorem inAtom_iff (p x : A) :
    InAtom p x ↔ ∃ r a, kk e p = [3, r, 2, a, 0] ∧ dg e p = 0 ∧ ∃ i, kk e x = [3, r, 2, a, 1, i] := by
  unfold InAtom
  rw [ts_iff e, kindSat_iff e, atomK_iff e, kindSat_iff e, itemK_iff e, lt_kk_iff e]
  constructor
  · rintro ⟨hd, ⟨r, a, hp⟩, hlt, ⟨r', a', i, hx⟩, hno⟩
    refine ⟨r, a, hp, hd, i, ?_⟩
    rw [hx]
    have hv := valid_kk e x
    rw [hx, valid_k3r2a1i] at hv
    obtain ⟨ρ, φ, hρ, hφ, -⟩ := hv
    obtain ⟨y, hy1, -, hy3⟩ := exists_of_valid e [3, r', 2, a', 0] (atomHd φ)
      ((valid_k3r2a0 r' a' _).mpr ⟨ρ, φ, hρ, hφ, rfl⟩) 0 (syms_length_pos _)
    rw [hp, hx] at hlt
    by_contra hne
    apply hno y
    · rw [lt_kk_iff e, hp, hy1]
      left
      rcases hlt with h | ⟨h, -⟩
      · key_simp
        omega
      · simp at h
    · rw [le_kk_iff e, hy1, hx]
      left; simp [List.cons_lt_cons_iff]
    · rw [ts_iff e, kindSat_iff e, atomK_iff e]; exact ⟨hy3, r', a', hy1⟩
  · rintro ⟨r, a, hp, hd, i, hx⟩
    refine ⟨hd, ⟨r, a, hp⟩, ?_, ⟨r, a, i, hx⟩, ?_⟩
    · rw [hp, hx]; left; simp [List.cons_lt_cons_iff]
    · rintro y hy hyx ⟨hT, hK⟩
      rw [ts_iff e] at hT
      rw [kindSat_iff e, atomK_iff e] at hK
      obtain ⟨r'', a'', hy'⟩ := hK
      rw [lt_kk_iff e, hp, hy', hd, hT] at hy
      rw [le_kk_iff e, hy', hx] at hyx
      rcases hy with h | ⟨-, h⟩
      · rcases hyx with h' | ⟨h', -⟩
        · key_simp
          omega
        · simp at h'
      · exact absurd h (lt_irrefl 0)

theorem lt_iff_idx (a b : A) : Lt a b ↔ idx e a < idx e b := idx_lt_iff e a b

theorem le_iff_idx (a b : A) : Le' a b ↔ idx e a ≤ idx e b := by
  rw [Le', lt_iff_idx e]
  constructor
  · rintro (rfl | h)
    · exact le_rfl
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inr h
    · exact Or.inl (idx_inj e h)

theorem isMin_iff (a : A) : IsMin a ↔ idx e a = 0 := by
  unfold IsMin
  simp only [lt_iff_idx e]
  constructor
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ := exists_idx e 0 (by have := idx_lt_card e a; omega)
    exact h y (by omega)
  · intro h y; omega

theorem succ_iff (a b : A) : Succ a b ↔ idx e b = idx e a + 1 := by
  unfold Succ
  simp only [lt_iff_idx e]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    obtain ⟨z, hz⟩ := exists_idx e (idx e a + 1) (by have := idx_lt_card e b; omega)
    exact h2 z ⟨by omega, by omega⟩
  · intro h
    exact ⟨by omega, fun z hz => by omega⟩

theorem idx_ge_of_ti_lt (a b : A) (h : ti e a < ti e b) :
    idx e a + (tk e a).syms.length ≤ idx e b + dg e a := by
  have h1 := idx_eq' e a
  have h2 := idx_eq' e b
  have h3 := bstart_succ F (kt j) (ti e a) (ti_lt e a)
  rw [len_tk] at h3
  have h4 := bstart_mono F (kt j) (show ti e a + 1 ≤ ti e b by omega)
  omega

theorem idx_le_of_ti_le (b a : A) (hb : dg e b = 0) (h : ti e b ≤ ti e a) : idx e b ≤ idx e a := by
  have h1 := idx_eq' e a
  have h2 := idx_eq' e b
  have := bstart_mono F (kt j) h
  omega

theorem idx_tok_start (a : A) (m : ℕ) (hm : m < (kt j).length) (h : ti e a + 1 = m) (b : A)
    (hb : ti e b = m) (hb0 : dg e b = 0) : idx e b = idx e a - dg e a + (tk e a).syms.length := by
  have h1 := idx_eq' e a
  have h2 := idx_eq' e b
  have h3 := bstart_succ F (kt j) (ti e a) (ti_lt e a)
  rw [len_tk] at h3
  rw [hb, hb0, ← h] at h2
  omega

theorem inTok_iff (p x : A) (hp : TS p) : InTok p x ↔ ti e x = ti e p := by
  rw [ts_iff e] at hp
  unfold InTok
  simp only [le_iff_idx e, lt_iff_idx e, ts_iff e]
  rw [ti_eq_iff_idx e p x hp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hge
    have htp : ti e p < ti e x := by
      rcases lt_trichotomy (ti e x) (ti e p) with h | h | h
      · have := idx_ge_of_ti_lt e x p h
        have := dg_lt' e x
        omega
      · exact absurd ((ti_eq_iff_idx e p x hp).mp h).2 hge
      · exact h
    obtain ⟨y, hy1, hy2⟩ := exists_of e (ti e p + 1) 0 (by have := ti_lt e x; omega)
      (syms_length_pos _)
    have hyi := idx_tok_start e p _ (by have := ti_lt e x; omega) rfl y hy1 hy2
    rw [hp] at hyi
    have hyx := idx_le_of_ti_le e y x hy2 (by omega)
    have hl := syms_length_pos (tk e p)
    exact h2 y (by omega) hyx hy2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy hyx hy0 => ?_⟩
    have hyt : ti e y = ti e p := (ti_eq_iff_idx e p y hp).mpr ⟨by omega, by omega⟩
    have := idx_eq' e y
    have := idx_eq' e p
    rw [hyt, hy0] at *
    omega

theorem prevTok_iff (q' q : A) (hq : TS q) : PrevTok q' q ↔ dg e q' = 0 ∧ ti e q = ti e q' + 1 := by
  rw [ts_iff e] at hq
  unfold PrevTok
  simp only [lt_iff_idx e, ts_iff e]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_⟩
    have e1 := idx_eq' e q
    have e2 := idx_eq' e q'
    rw [hq] at e1; rw [h0] at e2
    have hlt : ti e q' < ti e q := by
      by_contra hc
      have := bstart_mono F (kt j) (show ti e q ≤ ti e q' by omega)
      omega
    by_contra hne
    obtain ⟨y, hy1, hy2⟩ := exists_of e (ti e q' + 1) 0 (by have := ti_lt e q; omega)
      (syms_length_pos _)
    have hyi := idx_tok_start e q' _ (by have := ti_lt e q; omega) rfl y hy1 hy2
    have := idx_ge_of_ti_lt e y q (by omega)
    have := syms_length_pos (tk e q')
    have := syms_length_pos (tk e y)
    exact h2 y (by omega) (by omega) hy2
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_, fun y hy hyq hy0 => ?_⟩
    · have := idx_ge_of_ti_lt e q' q (by omega)
      have := syms_length_pos (tk e q')
      omega
    · have hyi := idx_eq' e y
      have e1 := idx_eq' e q
      have e2 := idx_eq' e q'
      rw [hy0] at hyi; rw [hq] at e1; rw [h0] at e2
      rcases lt_trichotomy (ti e y) (ti e q') with h | h | h
      · have := bstart_mono F (kt j) (show ti e y + 1 ≤ ti e q' by omega)
        have := bstart_succ F (kt j) (ti e y) (ti_lt e y)
        omega
      · rw [h] at hyi; omega
      · have := bstart_mono F (kt j) (show ti e q ≤ ti e y by omega)
        omega

end View

end FCD
