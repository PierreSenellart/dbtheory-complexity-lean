import Proof.Pat

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- `p` begins a declaration of a relation symbol. -/
def RelDecl (p : A) : Prop := TS p ∧ KindIs .rel p

/-- `x` is a tally of the declaration beginning at `p`. -/
def TallyOf (p x : A) : Prop := IsTal x ∧ Lt p x ∧ ∀ y, Lt p y → Lt y x → TS y → IsTal y

/-- `a` is the token of `Ans`. -/
def AnsTok (a : A) : Prop := TS a ∧ KindIs .ans a

/-- `a` is the token of the universe variable. -/
def UnivTok (a : A) : Prop := TS a ∧ KindIs .univ a

/-- The arity declared at `p` is the number of run tokens `R` sees. -/
def ArityMatch (I : A → A → Prop) (p : A) (R : A → Prop) : Prop :=
  ∀ c, (∃ x, TallyOf p x ∧ I x c) ↔ (∃ q, R q ∧ I q c)

/-- The checks that the instance is a Boolean FC-Datalog program. -/
def BoolProg (P : A → A → A → Prop) (I : A → A → Prop) : Prop :=
  (∀ p q : A, RelDecl p → RelDecl q → Lt p q → ¬ NumEq P p q) ∧
  (∃ p a : A, RelDecl p ∧ AnsTok a ∧ NumEq P p a ∧ ¬ ∃ x, TallyOf p x) ∧
  (∀ r : A, TS r → KindIs .head r → ∃ p, RelDecl p ∧ NumEq P p r ∧ ArityMatch I p (HArg r)) ∧
  (∀ r : A, TS r → KindIs .head r → ∃ x, InRule r x ∧ TS x ∧ KindSat isAtomK x) ∧
  (∀ a : A, TS a → KindIs .rsym a → ∃ p, RelDecl p ∧ NumEq P p a ∧ ArityMatch I p (ItemOf a)) ∧
  (∀ r q : A, HArg r q → ∃ q', InRule r q' ∧ TS q' ∧
    (KindIs .eqv q' ∨ KindIs .pvar q' ∨ KindIs .rarg q') ∧ NumEq P q q')

end Defs

section Forms

variable {n : ℕ} {α : Type}

noncomputable def fRelDecl (p : α) : (LX n).Formula α := fo%[p] fTS⟨p⟩ ∧ (fKind .rel)⟨p⟩
noncomputable def fTallyOf (p x : α) : (LX n).Formula α :=
  fo%[p, x] fTal⟨x⟩ ∧ fLt⟨p, x⟩ ∧ ∀ y, fLt⟨p, y⟩ → fLt⟨y, x⟩ → fTS⟨y⟩ → fTal⟨y⟩
noncomputable def fAnsTok (a : α) : (LX n).Formula α := fo%[a] fTS⟨a⟩ ∧ (fKind .ans)⟨a⟩
noncomputable def fUnivTok (a : α) : (LX n).Formula α := fo%[a] fTS⟨a⟩ ∧ (fKind .univ)⟨a⟩

noncomputable def fBoolProg (k : Fin n) : (LX n).Formula α :=
  fo% (∀ p q, fRelDecl⟨p⟩ → fRelDecl⟨q⟩ → fLt⟨p, q⟩ → ¬ (fNumEq k)⟨p, q⟩) ∧
  (∃ p a, fRelDecl⟨p⟩ ∧ fAnsTok⟨a⟩ ∧ (fNumEq k)⟨p, a⟩ ∧ ¬ ∃ x, fTallyOf⟨p, x⟩) ∧
  (∀ r, fTS⟨r⟩ → (fKind .head)⟨r⟩ → ∃ p, fRelDecl⟨p⟩ ∧ (fNumEq k)⟨p, r⟩ ∧
    ∀ c, ((∃ x, fTallyOf⟨p, x⟩ ∧ (fIx k)⟨x, c⟩) ↔ (∃ q, fHArg⟨r, q⟩ ∧ (fIx k)⟨q, c⟩))) ∧
  (∀ r, fTS⟨r⟩ → (fKind .head)⟨r⟩ → ∃ x, fInRule⟨r, x⟩ ∧ fTS⟨x⟩ ∧ (fKSat isAtomK)⟨x⟩) ∧
  (∀ a, fTS⟨a⟩ → (fKind .rsym)⟨a⟩ → ∃ p, fRelDecl⟨p⟩ ∧ (fNumEq k)⟨p, a⟩ ∧
    ∀ c, ((∃ x, fTallyOf⟨p, x⟩ ∧ (fIx k)⟨x, c⟩) ↔ (∃ q, fItemOf⟨a, q⟩ ∧ (fIx k)⟨q, c⟩))) ∧
  (∀ r q, fHArg⟨r, q⟩ → ∃ q', fInRule⟨r, q'⟩ ∧ fTS⟨q'⟩ ∧
    ((fKind .eqv)⟨q'⟩ ∨ (fKind .pvar)⟨q'⟩ ∨ (fKind .rarg)⟨q'⟩) ∧ (fNumEq k)⟨q, q'⟩)

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fRelDecl (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fRelDecl p) v ↔ RelDecl (v p) := by
  unfold fRelDecl; fo_simp; rfl
@[simp, fo_rw] theorem realize_fTallyOf (p x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fTallyOf p x) v ↔ TallyOf (v p) (v x) := by
  unfold fTallyOf; fo_simp; rfl
@[simp, fo_rw] theorem realize_fAnsTok (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fAnsTok p) v ↔ AnsTok (v p) := by
  unfold fAnsTok; fo_simp; rfl
@[simp, fo_rw] theorem realize_fUnivTok (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fUnivTok p) v ↔ UnivTok (v p) := by
  unfold fUnivTok; fo_simp; rfl
@[simp, fo_rw] theorem realize_fBoolProg (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fBoolProg k) v ↔
      BoolProg (fun a b c => ρs k .plus ![a, b, c]) (fun a b => ρs k .ix ![a, b]) := by
  unfold fBoolProg BoolProg ArityMatch Lt; fo_simp

end Forms

end FCD

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section View

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem bstart_ge {β γ : Type} (f : β → List γ) (hf : ∀ x, f x ≠ []) (l : List β) (m : ℕ)
    (hm : m ≤ l.length) : m ≤ bstart f l m := by
  induction l generalizing m with
  | nil => simp at hm; subst hm; simp
  | cons x l ih =>
    rcases m with _ | m
    · simp
    · rw [bstart_cons_succ]
      have := List.length_pos_iff.mpr (hf x)
      have := ih m (by simpa using hm)
      omega

theorem ti_le_idx (a : A) : ti e a ≤ idx e a := by
  rw [idx_eq']
  have := bstart_ge F (fun x => syms_ne_nil x.2) (kt j) (ti e a) (ti_lt e a).le
  omega

theorem lastKey_le_ti (q : A) (hq : RunTok q) : lastKey (kk e q) ≤ ti e q := by
  induction hL : lastKey (kk e q) using Nat.strong_induction_on generalizing q with
  | _ L ih =>
    obtain ⟨q', hq'0, hq'1⟩ := prev_start e q (ti_pos_of_run e q hq)
    have hp : PrevTok q' q := (prevTok_iff e q' q hq.1).mpr ⟨hq'0, hq'1⟩
    obtain ⟨hS, hS'⟩ := run_prev e q q' hq hp
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · omega
    · rw [hL] at hS hS'
      obtain ⟨hr, hlk⟩ := hS' (hS.mpr hpos)
      have := ih _ (by omega) q' hr rfl
      omega

theorem relDecl_iff (p : A) : RelDecl p ↔ ∃ m pr, j.program.rels[m]? = some pr ∧
    kk e p = [1, m, 0] ∧ dg e p = 0 ∧ tk e p = .num .rel pr.1 := by
  unfold RelDecl
  rw [ts_iff e, kindIs_iff e]
  constructor
  · rintro ⟨h0, hk⟩
    obtain ⟨m, hm⟩ : ∃ m, kk e p = [1, m, 0] :=
      valid_kind_key (valid_kk e p) (fun K k => K = some .rel → ∃ m, k = [1, m, 0])
        (by simp) (fun m _ => ⟨m, rfl⟩) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) hk
    have hv := valid_kk e p
    rw [hm, valid_k1m0] at hv
    obtain ⟨pr, hpr, ht⟩ := hv
    exact ⟨m, pr, hpr, hm, h0, ht⟩
  · rintro ⟨m, pr, hpr, hm, h0, ht⟩
    exact ⟨h0, by rw [ht]; rfl⟩

theorem tallyOf_iff (p x : A) (m : ℕ) (hp : kk e p = [1, m, 0]) (hp0 : dg e p = 0) :
    TallyOf p x ↔ ∃ i, kk e x = [1, m, 1, i] := by
  unfold TallyOf
  rw [isTal_iff e, lt_kk_iff e]
  constructor
  · rintro ⟨ht, hlt, hno⟩
    obtain ⟨m', i, hx⟩ : ∃ m' i, kk e x = [1, m', 1, i] :=
      valid_kind_key (valid_kk e x) (fun K k => K = none → ∃ m i, k = [1, m, 1, i])
        (by simp) (by simp) (fun m i _ => ⟨m, i, rfl⟩) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by rw [ht]; rfl)
    refine ⟨i, ?_⟩
    rw [hx]
    have hle : m ≤ m' := by
      rw [hp, hx] at hlt
      rcases hlt with h | ⟨h, -⟩
      · key_simp; omega
      · simp at h
    rcases hle.lt_or_eq with hlt' | rfl
    · exfalso
      have hv := valid_kk e x
      rw [hx, valid_k1m1i] at hv
      obtain ⟨pr, hpr, -, -⟩ := hv
      obtain ⟨y, hy1, hy2, hy3⟩ := exists_of_valid e [1, m', 0] (.num .rel pr.1)
        ((valid_k1m0 m' _).mpr ⟨pr, hpr, rfl⟩) 0 (syms_length_pos _)
      have := hno y (by rw [lt_kk_iff e, hp, hy1]; left; key_simp; omega)
        (by rw [lt_kk_iff e, hy1, hx]; left; key_simp)
        ((ts_iff e y).mpr hy3)
      rw [isTal_iff e, hy2] at this
      exact absurd this (by simp)
    · rfl
  · rintro ⟨i, hx⟩
    have hv := valid_kk e x
    rw [hx, valid_k1m1i] at hv
    obtain ⟨pr, -, -, ht⟩ := hv
    refine ⟨ht, by rw [hp, hx]; left; key_simp, fun y hy hyx hyts => ?_⟩
    rw [isTal_iff e]
    rw [lt_kk_iff e, hp] at hy
    rw [lt_kk_iff e, hx] at hyx
    rw [ts_iff e] at hyts
    have hv := valid_kk e y
    rcases valid_cases hv with ⟨h1, -⟩ | ⟨m', h1, -⟩ | ⟨m', i', h1, h2⟩ | ⟨h1, -⟩ | ⟨r, h1, -⟩ |
      ⟨r, i', h1, -⟩ | ⟨r, a, h1, -⟩ | ⟨r, a, i', h1, -⟩ | ⟨l, h1, -⟩ <;> rw [h1] at hy hyx
    all_goals first
      | exact h2
      | (exfalso; rcases hy with hy | ⟨hy, hy'⟩ <;> rcases hyx with hyx | ⟨hyx, -⟩ <;>
          key_simp <;> omega)

theorem ansTok_iff (a : A) : AnsTok a ↔ kk e a = [2] ∧ dg e a = 0 := by
  unfold AnsTok
  rw [ts_iff e, kindIs_iff e]
  constructor
  · rintro ⟨h0, hk⟩
    exact ⟨valid_kind_key (valid_kk e a) (fun K k => K = some .ans → k = [2])
        (by simp) (by simp) (by simp) (fun _ => rfl) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) hk, h0⟩
  · rintro ⟨hk, h0⟩
    have hv := valid_kk e a
    rw [hk, valid_k2] at hv
    exact ⟨h0, by rw [hv]; rfl⟩

theorem univTok_iff (a : A) : UnivTok a ↔ kk e a = [0] ∧ dg e a = 0 := by
  unfold UnivTok
  rw [ts_iff e, kindIs_iff e]
  constructor
  · rintro ⟨h0, hk⟩
    exact ⟨valid_kind_key (valid_kk e a) (fun K k => K = some .univ → k = [0])
        (fun _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) hk, h0⟩
  · rintro ⟨hk, h0⟩
    have hv := valid_kk e a
    rw [hk, valid_k0] at hv
    exact ⟨h0, by rw [hv]; rfl⟩

theorem headTok_iff (r : A) : (TS r ∧ KindIs .head r) ↔ ∃ ri ρ, j.program.rules[ri]? = some ρ ∧
    kk e r = [3, ri, 0] ∧ dg e r = 0 ∧ tk e r = .num .head ρ.head := by
  rw [ts_iff e, kindIs_iff e, headK_iff e]
  constructor
  · rintro ⟨h0, ri, hk⟩
    have hv := valid_kk e r
    rw [hk, valid_k3r0] at hv
    obtain ⟨ρ, hρ, ht⟩ := hv
    exact ⟨ri, ρ, hρ, hk, h0, ht⟩
  · rintro ⟨ri, ρ, hρ, hk, h0, -⟩
    exact ⟨h0, ri, hk⟩

theorem arityMatch_iff {I : A → A → Prop} (hI : IxPin I) (p : A) (m : ℕ) (pr : RelSym × ℕ)
    (hpr : j.program.rels[m]? = some pr) (hp : kk e p = [1, m, 0]) (hp0 : dg e p = 0)
    (R : A → Prop) (n : ℕ) (hR : ∀ q, R q → RunTok q)
    (hRidx : ∀ i, (∃ q, R q ∧ lastKey (kk e q) = i) ↔ i < n) :
    ArityMatch I p R ↔ pr.2 = n := by
  unfold ArityMatch
  simp only [ixPin_iff e hI, tallyOf_iff e p _ m hp hp0]
  have htal : ∀ i, (∃ x : A, (∃ i', kk e x = [1, m, 1, i']) ∧ RunTok x ∧ lastKey (kk e x) = i) ↔
      i < pr.2 := by
    intro i
    constructor
    · rintro ⟨x, ⟨i', hx⟩, -, hl⟩
      have hv := valid_kk e x
      rw [hx, valid_k1m1i] at hv
      obtain ⟨pr', hpr', hi', -⟩ := hv
      rw [hpr] at hpr'; cases hpr'
      rw [hx] at hl; simp [lastKey] at hl; omega
    · intro hi
      obtain ⟨x, hx1, hx2, hx3⟩ := exists_of_valid e [1, m, 1, i] .tally
        ((valid_k1m1i m i _).mpr ⟨pr, hpr, hi, rfl⟩) 0 (syms_length_pos _)
      refine ⟨x, ⟨i, hx1⟩, (runTok_iff e x).mpr ⟨hx3, Or.inr (Or.inr hx2)⟩, ?_⟩
      rw [hx1]; simp [lastKey]
  have hbound : ∀ k, (∀ i, i < k → ∃ q : A, RunTok q ∧ lastKey (kk e q) = i) →
      k ≤ (ser j).length := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    · obtain ⟨q, hq, hl⟩ := hk (k - 1) (by omega)
      have := lastKey_le_ti e q hq
      have := ti_le_idx e q
      have := idx_lt_card e q
      omega
  have hk1 := hbound pr.2 (fun i hi => by
    obtain ⟨x, -, hx, hl⟩ := (htal i).mpr hi; exact ⟨x, hx, hl⟩)
  have hk2 := hbound n (fun i hi => by
    obtain ⟨q, hq, hl⟩ := (hRidx i).mpr hi; exact ⟨q, hR q hq, hl⟩)
  have h1 : ∀ c : A, (∃ x, (∃ i, kk e x = [1, m, 1, i]) ∧ RunTok x ∧ idx e c = lastKey (kk e x)) ↔
      idx e c < pr.2 := by
    intro c
    rw [← htal]
    constructor
    · rintro ⟨x, h1, h2, h3⟩; exact ⟨x, h1, h2, h3.symm⟩
    · rintro ⟨x, h1, h2, h3⟩; exact ⟨x, h1, h2, h3.symm⟩
  have h2 : ∀ c : A, (∃ q, R q ∧ RunTok q ∧ idx e c = lastKey (kk e q)) ↔ idx e c < n := by
    intro c
    rw [← hRidx]
    constructor
    · rintro ⟨q, h1, -, h3⟩; exact ⟨q, h1, h3.symm⟩
    · rintro ⟨q, h1, h3⟩; exact ⟨q, h1, hR q h1, h3.symm⟩
  simp only [h1, h2]
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨c, hc⟩ := exists_idx e pr.2 (by omega)
      have := (h c).mpr (by omega); omega
    · obtain ⟨c, hc⟩ := exists_idx e n (by omega)
      have := (h c).mp (by omega); omega
  · intro h c; rw [h]

theorem hargIdx (r : A) (ri : ℕ) (ρ : Rule) (hρ : j.program.rules[ri]? = some ρ)
    (hr : kk e r = [3, ri, 0]) (hr0 : dg e r = 0) (i : ℕ) :
    (∃ q, HArg r q ∧ lastKey (kk e q) = i) ↔ i < ρ.headArgs.length := by
  constructor
  · rintro ⟨q, hq, hl⟩
    obtain ⟨ri', ρ', i', x, hρ', hx, hr', -, hq', -, -⟩ := (hArg_iff e r q).mp hq
    rw [hr] at hr'; simp at hr'; subst hr'
    rw [hρ] at hρ'; cases hρ'
    rw [hq'] at hl; simp [lastKey] at hl; subst hl
    exact (List.getElem?_eq_some_iff.mp hx).1
  · intro hi
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_of_valid e [3, ri, 1, i] (.num .harg ρ.headArgs[i])
      ((valid_k3r1i ri i _).mpr ⟨ρ, _, hρ, List.getElem?_eq_getElem hi, rfl⟩) 0 (syms_length_pos _)
    refine ⟨q, (hArg_iff e r q).mpr ⟨ri, ρ, i, _, hρ, List.getElem?_eq_getElem hi, hr, hr0, hq1,
      hq3, hq2⟩, ?_⟩
    rw [hq1]; simp [lastKey]

theorem hArg_run (r q : A) (h : HArg r q) : RunTok q :=
  ⟨h.2.1, Or.inl h.2.2⟩

theorem itemIdx (a : A) (ri ai : ℕ) (ρ : Rule) (φ : Atom) (hρ : j.program.rules[ri]? = some ρ)
    (hφ : ρ.body[ai]? = some φ) (ha : kk e a = [3, ri, 2, ai, 0]) (ha0 : dg e a = 0) (i : ℕ) :
    (∃ q, ItemOf a q ∧ lastKey (kk e q) = i) ↔ i < (atomIt φ).length := by
  constructor
  · rintro ⟨q, hq, hl⟩
    obtain ⟨ri', ai', i', ρ', φ', t, hρ', hφ', hit, ha', -, hq', -, -, -⟩ := (itemOf_iff e a q).mp hq
    rw [ha] at ha'; simp at ha'; obtain ⟨rfl, rfl⟩ := ha'
    rw [hρ] at hρ'; cases hρ'
    rw [hφ] at hφ'; cases hφ'
    rw [hq'] at hl; simp [lastKey] at hl; subst hl
    exact (List.getElem?_eq_some_iff.mp hit).1
  · intro hi
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_of_valid e [3, ri, 2, ai, 1, i] (atomIt φ)[i]
      ((valid_k3r2a1i ri ai i _).mpr ⟨ρ, φ, hρ, hφ, List.getElem?_eq_getElem hi⟩) 0
      (syms_length_pos _)
    have hv := valid_kk e a
    rw [ha, valid_k3r2a0] at hv
    obtain ⟨ρ', φ', hρ', hφ', hta⟩ := hv
    rw [hρ] at hρ'; cases hρ'
    rw [hφ] at hφ'; cases hφ'
    refine ⟨q, (itemOf_iff e a q).mpr ⟨ri, ai, i, ρ, φ, _, hρ, hφ, List.getElem?_eq_getElem hi, ha,
      ha0, hq1, hq3, hq2, hta⟩, ?_⟩
    rw [hq1]; simp [lastKey]

theorem rsymTok_iff (a : A) : (TS a ∧ KindIs .rsym a) ↔ ∃ ri ai ρ R args,
    j.program.rules[ri]? = some ρ ∧ ρ.body[ai]? = some (.rel R args) ∧
    kk e a = [3, ri, 2, ai, 0] ∧ dg e a = 0 ∧ tk e a = .num .rsym R := by
  rw [ts_iff e, kindIs_iff e]
  constructor
  · rintro ⟨h0, hk⟩
    obtain ⟨ri, ai, ha⟩ := kind_key_atom e a (Or.inr hk)
    have hv := valid_kk e a
    rw [ha, valid_k3r2a0] at hv
    obtain ⟨ρ, φ, hρ, hφ, ht⟩ := hv
    cases φ with
    | eq y α => rw [ht] at hk; simp [atomHd, Tok.kind] at hk
    | rel R args => exact ⟨ri, ai, ρ, R, args, hρ, hφ, ha, h0, ht⟩
  · rintro ⟨ri, ai, ρ, R, args, -, -, -, h0, ht⟩
    exact ⟨h0, by rw [ht]; rfl⟩

include e in
theorem itemOf_run (a q : A) (ha : TS a ∧ KindIs .rsym a) (h : ItemOf a q) : RunTok q := by
  obtain ⟨ri', ai', i', ρ', φ', t, hρ', hφ', hit, ha', -, hq', hq0, htk, hta⟩ := (itemOf_iff e a q).mp h
  refine (runTok_iff e q).mpr ⟨hq0, Or.inr (Or.inl ?_)⟩
  have hk := (kindIs_iff e _ a).mp ha.2
  rw [hta] at hk
  cases φ' with
  | eq y α => simp [atomHd, Tok.kind] at hk
  | rel R args =>
    simp only [atomIt, List.getElem?_map] at hit
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [htk]; rfl

theorem relPos (m : ℕ) (pr : RelSym × ℕ) (hpr : j.program.rels[m]? = some pr) :
    ∃ p : A, RelDecl p ∧ kk e p = [1, m, 0] ∧ dg e p = 0 ∧ tk e p = .num .rel pr.1 := by
  obtain ⟨p, h1, h2, h3⟩ := exists_of_valid e [1, m, 0] (.num .rel pr.1)
    ((valid_k1m0 m _).mpr ⟨pr, hpr, rfl⟩) 0 (syms_length_pos _)
  exact ⟨p, (relDecl_iff e p).mpr ⟨m, pr, hpr, h1, h3, h2⟩, h1, h3, h2⟩

include e in
theorem b1_iff {P : A → A → A → Prop} (hP : PlusPin P) :
    (∀ p q : A, RelDecl p → RelDecl q → Lt p q → ¬ NumEq P p q) ↔
      (j.program.rels.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
  constructor
  · intro h m m' hm hm' hlt heq
    obtain ⟨p, hp, hpk, hp0, hpt⟩ := relPos e m _ (List.getElem?_eq_getElem hm)
    obtain ⟨q, hq, hqk, hq0, hqt⟩ := relPos e m' _ (List.getElem?_eq_getElem hm')
    apply h p q hp hq (by rw [lt_kk_iff e, hpk, hqk]; left; key_simp; omega)
    rw [numEq_num_iff e hP p q hp.1 hq.1 hpt hqt]
    exact heq
  · intro h p q hp hq hlt heq
    obtain ⟨m, pr, hpr, hpk, hp0, hpt⟩ := (relDecl_iff e p).mp hp
    obtain ⟨m', pr', hpr', hqk, hq0, hqt⟩ := (relDecl_iff e q).mp hq
    rw [numEq_num_iff e hP p q hp.1 hq.1 hpt hqt] at heq
    rw [lt_kk_iff e, hpk, hqk, hp0, hq0] at hlt
    have hmm : m < m' := by
      rcases hlt with h' | ⟨-, h'⟩
      · key_simp; omega
      · omega
    obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hpr
    obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.mp hpr'
    exact h m m' hm hm' hmm heq

theorem decl_exists_iff {P : A → A → A → Prop} (hP : PlusPin P) (r : A) {K : Kind} {name : ℕ}
    (hr : TS r) (hrt : tk e r = .num K name) (Q : A → ℕ → Prop) :
    (∃ p, RelDecl p ∧ NumEq P p r ∧ ∃ m pr, j.program.rels[m]? = some pr ∧ kk e p = [1, m, 0] ∧
        Q p pr.2) ↔
      ∃ m pr, j.program.rels[m]? = some pr ∧ pr.1 = name ∧
        ∃ p, kk e p = [1, m, 0] ∧ dg e p = 0 ∧ Q p pr.2 := by
  constructor
  · rintro ⟨p, hp, heq, m, pr, hpr, hpk, hQ⟩
    obtain ⟨m', pr', hpr', hpk', hp0, hpt⟩ := (relDecl_iff e p).mp hp
    rw [hpk] at hpk'; simp at hpk'; subst hpk'
    rw [hpr] at hpr'; cases hpr'
    rw [numEq_num_iff e hP p r hp.1 hr hpt hrt] at heq
    exact ⟨m, pr, hpr, heq, p, hpk, hp0, hQ⟩
  · rintro ⟨m, pr, hpr, hname, p, hpk, hp0, hQ⟩
    have hv := valid_kk e p
    rw [hpk, valid_k1m0] at hv
    obtain ⟨pr', hpr', hpt⟩ := hv
    rw [hpr] at hpr'; cases hpr'
    have hp : RelDecl p := (relDecl_iff e p).mpr ⟨m, pr, hpr, hpk, hp0, hpt⟩
    exact ⟨p, hp, (numEq_num_iff e hP p r hp.1 hr hpt hrt).mpr hname, m, pr, hpr, hpk, hQ⟩

theorem mem_rels_iff (R : RelSym) (k : ℕ) :
    (R, k) ∈ j.program.rels ↔ ∃ (m : ℕ) (pr : RelSym × ℕ), j.program.rels[m]? = some pr ∧
      pr.1 = R ∧ pr.2 = k := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, _, hm, rfl, rfl⟩
  · rintro ⟨m, pr, hm, rfl, rfl⟩; exact ⟨m, hm⟩

include e in
theorem b2_iff {P : A → A → A → Prop} (hP : PlusPin P) :
    (∃ p a : A, RelDecl p ∧ AnsTok a ∧ NumEq P p a ∧ ¬ ∃ x, TallyOf p x) ↔
      j.program.HasArity j.program.ans 0 := by
  unfold Program.HasArity
  rw [mem_rels_iff]
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_of_valid e [2] (.num .ans j.program.ans)
    ((valid_k2 _).mpr rfl) 0 (syms_length_pos _)
  have hA : AnsTok a := (ansTok_iff e a).mpr ⟨ha1, ha3⟩
  have hAuniq : ∀ a', AnsTok a' → a' = a := fun a' h' => by
    obtain ⟨h1, h2⟩ := (ansTok_iff e a').mp h'
    exact eq_of_kk e a' a h2 ha3 (by rw [h1, ha1])
  have key : (∃ p, RelDecl p ∧ NumEq P p a ∧ ¬ ∃ x, TallyOf p x) ↔
      ∃ p, RelDecl p ∧ NumEq P p a ∧ ∃ m pr, j.program.rels[m]? = some pr ∧
        kk e p = [1, m, 0] ∧ pr.2 = 0 := by
    constructor
    · rintro ⟨p, hp, heq, hno⟩
      obtain ⟨m, pr, hpr, hpk, hp0, -⟩ := (relDecl_iff e p).mp hp
      refine ⟨p, hp, heq, m, pr, hpr, hpk, ?_⟩
      by_contra hne
      obtain ⟨x, hx1, -, -⟩ := exists_of_valid e [1, m, 1, 0] .tally
        ((valid_k1m1i m 0 _).mpr ⟨pr, hpr, by omega, rfl⟩) 0 (syms_length_pos _)
      exact hno ⟨x, (tallyOf_iff e p x m hpk hp0).mpr ⟨0, hx1⟩⟩
    · rintro ⟨p, hp, heq, m, pr, hpr, hpk, h0⟩
      refine ⟨p, hp, heq, ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨m', pr', hpr', hpk', hp0, -⟩ := (relDecl_iff e p).mp hp
      rw [hpk] at hpk'; simp at hpk'; subst hpk'
      rw [hpr] at hpr'; cases hpr'
      obtain ⟨i, hxk⟩ := (tallyOf_iff e p x m hpk hp0).mp hx
      have hv := valid_kk e x
      rw [hxk, valid_k1m1i] at hv
      obtain ⟨pr', hpr', hi, -⟩ := hv
      rw [hpr] at hpr'; cases hpr'
      omega
  constructor
  · rintro ⟨p, a', hp, ha', heq, hno⟩
    rw [hAuniq a' ha'] at heq
    obtain ⟨p, hp, heq, m, pr, hpr, hpk, h0⟩ := key.mp ⟨p, hp, heq, hno⟩
    obtain ⟨m', pr', hpr', hpk', hp0, hpt⟩ := (relDecl_iff e p).mp hp
    rw [hpk] at hpk'; simp at hpk'; subst hpk'
    rw [hpr] at hpr'; cases hpr'
    have hat : tk e a = .num .ans j.program.ans := ha2
    rw [numEq_num_iff e hP p a hp.1 hA.1 hpt hat] at heq
    exact ⟨_, pr, hpr, heq, h0⟩
  · rintro ⟨m, pr, hpr, h1, h2⟩
    obtain ⟨p, hp, hpk, hp0, hpt⟩ := relPos e m pr hpr
    have hat : tk e a = .num .ans j.program.ans := ha2
    obtain ⟨p, hp, heq, hno⟩ := key.mpr ⟨p, hp,
      (numEq_num_iff e hP p a hp.1 hA.1 hpt hat).mpr h1, m, pr, hpr, hpk, h2⟩
    exact ⟨p, a, hp, hA, heq, hno⟩

theorem rulePos (ri : ℕ) (ρ : Rule) (hρ : j.program.rules[ri]? = some ρ) :
    ∃ r : A, kk e r = [3, ri, 0] ∧ dg e r = 0 ∧ tk e r = .num .head ρ.head := by
  obtain ⟨r, h1, h2, h3⟩ := exists_of_valid e [3, ri, 0] (.num .head ρ.head)
    ((valid_k3r0 ri _).mpr ⟨ρ, hρ, rfl⟩) 0 (syms_length_pos _)
  exact ⟨r, h1, h3, h2⟩

theorem forall_rules_iff (Q : A → Rule → Prop) :
    (∀ r : A, TS r → KindIs .head r → ∀ ri ρ, j.program.rules[ri]? = some ρ →
        kk e r = [3, ri, 0] → Q r ρ) ↔
      ∀ ri ρ, j.program.rules[ri]? = some ρ → ∀ r, kk e r = [3, ri, 0] → dg e r = 0 → Q r ρ := by
  constructor
  · intro h ri ρ hρ r hr hr0
    exact h r ((ts_iff e r).mpr hr0) ((headTok_iff e r).mpr ⟨ri, ρ, hρ, hr, hr0, by
      have hv := valid_kk e r; rw [hr, valid_k3r0] at hv
      obtain ⟨ρ', hρ', ht⟩ := hv; rw [hρ] at hρ'; cases hρ'; exact ht⟩).2 ri ρ hρ hr
  · intro h r hts hk ri ρ hρ hr
    exact h ri ρ hρ r hr ((ts_iff e r).mp hts)

theorem mem_rules_iff (ρ : Rule) : ρ ∈ j.program.rules ↔ ∃ ri : ℕ, j.program.rules[ri]? = some ρ :=
  List.mem_iff_getElem?

include e in
theorem b3_iff {P : A → A → A → Prop} {I : A → A → Prop} (hP : PlusPin P) (hI : IxPin I) :
    (∀ r : A, TS r → KindIs .head r → ∃ p, RelDecl p ∧ NumEq P p r ∧ ArityMatch I p (HArg r)) ↔
      ∀ ρ ∈ j.program.rules, j.program.HasArity ρ.head ρ.headArgs.length := by
  constructor
  · intro h ρ hρ
    obtain ⟨ri, hri⟩ := (mem_rules_iff ρ).mp hρ
    obtain ⟨r, hr, hr0, hrt⟩ := rulePos e ri ρ hri
    obtain ⟨p, hp, heq, harity⟩ := h r ((ts_iff e r).mpr hr0) (by rw [kindIs_iff e, hrt]; rfl)
    obtain ⟨m, pr, hpr, hpk, hp0, hpt⟩ := (relDecl_iff e p).mp hp
    rw [numEq_num_iff e hP p r hp.1 ((ts_iff e r).mpr hr0) hpt hrt] at heq
    rw [arityMatch_iff e hI p m pr hpr hpk hp0 (HArg r) ρ.headArgs.length (hArg_run r)
      (hargIdx e r ri ρ hri hr hr0)] at harity
    exact (mem_rels_iff _ _).mpr ⟨m, pr, hpr, heq, harity⟩
  · intro h r hts hk
    obtain ⟨ri, ρ, hri, hr, hr0, hrt⟩ := (headTok_iff e r).mp ⟨hts, hk⟩
    obtain ⟨m, pr, hpr, h1, h2⟩ := (mem_rels_iff _ _).mp (h ρ ((mem_rules_iff ρ).mpr ⟨ri, hri⟩))
    obtain ⟨p, hp, hpk, hp0, hpt⟩ := relPos e m pr hpr
    refine ⟨p, hp, (numEq_num_iff e hP p r hp.1 hts hpt hrt).mpr h1, ?_⟩
    rw [arityMatch_iff e hI p m pr hpr hpk hp0 (HArg r) ρ.headArgs.length (hArg_run r)
      (hargIdx e r ri ρ hri hr hr0)]
    exact h2

include e in
theorem b4_iff :
    (∀ r : A, TS r → KindIs .head r → ∃ x, InRule r x ∧ TS x ∧ KindSat isAtomK x) ↔
      ∀ ρ ∈ j.program.rules, ρ.body ≠ [] := by
  constructor
  · intro h ρ hρ
    obtain ⟨ri, hri⟩ := (mem_rules_iff ρ).mp hρ
    obtain ⟨r, hr, hr0, hrt⟩ := rulePos e ri ρ hri
    obtain ⟨x, hx, hxt, hxk⟩ := h r ((ts_iff e r).mpr hr0) (by rw [kindIs_iff e, hrt]; rfl)
    obtain ⟨ri', hr', -, rest, hxr⟩ := (inRule_iff e r x).mp hx
    rw [hr] at hr'; simp at hr'; subst hr'
    obtain ⟨ri'', a, hxa⟩ := (atomK_iff e x).mp ((kindSat_iff e _ x).mp hxk)
    have hv := valid_kk e x
    rw [hxa, valid_k3r2a0] at hv
    obtain ⟨ρ', φ, hρ', hφ, -⟩ := hv
    rw [hxa] at hxr; simp only [List.cons.injEq] at hxr; obtain ⟨-, rfl, -⟩ := hxr
    rw [hri] at hρ'; cases hρ'
    intro hnil; rw [hnil] at hφ; simp at hφ
  · intro h r hts hk
    obtain ⟨ri, ρ, hri, hr, hr0, hrt⟩ := (headTok_iff e r).mp ⟨hts, hk⟩
    have hne := h ρ ((mem_rules_iff ρ).mpr ⟨ri, hri⟩)
    obtain ⟨φ, rest, hb⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨x, hx1, hx2, hx3⟩ := exists_of_valid e [3, ri, 2, 0, 0] (atomHd φ)
      ((valid_k3r2a0 ri 0 _).mpr ⟨ρ, φ, hri, by rw [hb]; rfl, rfl⟩) 0 (syms_length_pos _)
    refine ⟨x, (inRule_iff e r x).mpr ⟨ri, hr, hr0, [2, 0, 0], hx1⟩, (ts_iff e x).mpr hx3, ?_⟩
    rw [kindSat_iff e, atomK_iff e]
    exact ⟨ri, 0, hx1⟩

include e in
theorem b5_iff {P : A → A → A → Prop} {I : A → A → Prop} (hP : PlusPin P) (hI : IxPin I) :
    (∀ a : A, TS a → KindIs .rsym a → ∃ p, RelDecl p ∧ NumEq P p a ∧ ArityMatch I p (ItemOf a)) ↔
      ∀ ρ ∈ j.program.rules, ∀ φ ∈ ρ.body, j.program.AtomWF φ := by
  constructor
  · intro h ρ hρ φ hφ
    obtain ⟨ri, hri⟩ := (mem_rules_iff ρ).mp hρ
    obtain ⟨ai, hai⟩ := List.mem_iff_getElem?.mp hφ
    cases φ with
    | eq y α => trivial
    | rel R args =>
      obtain ⟨a, ha1, ha2, ha3⟩ := exists_of_valid e [3, ri, 2, ai, 0] (atomHd (.rel R args))
        ((valid_k3r2a0 ri ai _).mpr ⟨ρ, _, hri, hai, rfl⟩) 0 (syms_length_pos _)
      have hat : tk e a = .num .rsym R := ha2
      obtain ⟨p, hp, heq, harity⟩ := h a ((ts_iff e a).mpr ha3) (by rw [kindIs_iff e, hat]; rfl)
      obtain ⟨m, pr, hpr, hpk, hp0, hpt⟩ := (relDecl_iff e p).mp hp
      rw [numEq_num_iff e hP p a hp.1 ((ts_iff e a).mpr ha3) hpt hat] at heq
      rw [arityMatch_iff e hI p m pr hpr hpk hp0 (ItemOf a) (atomIt (.rel R args)).length
        (itemOf_run e a · ⟨(ts_iff e a).mpr ha3, by rw [kindIs_iff e, hat]; rfl⟩ ·)
        (itemIdx e a ri ai ρ _ hri hai ha1 ha3)] at harity
      exact (mem_rels_iff _ _).mpr ⟨m, pr, hpr, heq, by simpa [atomIt] using harity⟩
  · intro h a hts hk
    obtain ⟨ri, ai, ρ, R, args, hri, hai, ha, ha0, hat⟩ := (rsymTok_iff e a).mp ⟨hts, hk⟩
    have hwf := h ρ ((mem_rules_iff ρ).mpr ⟨ri, hri⟩) _ (List.mem_of_getElem? hai)
    obtain ⟨m, pr, hpr, h1, h2⟩ := (mem_rels_iff _ _).mp hwf
    obtain ⟨p, hp, hpk, hp0, hpt⟩ := relPos e m pr hpr
    refine ⟨p, hp, (numEq_num_iff e hP p a hp.1 hts hpt hat).mpr h1, ?_⟩
    rw [arityMatch_iff e hI p m pr hpr hpk hp0 (ItemOf a) (atomIt (.rel R args)).length
      (itemOf_run e a · ⟨hts, hk⟩ ·) (itemIdx e a ri ai ρ _ hri hai ha ha0)]
    simpa [atomIt] using h2

theorem mem_patternVars (x : Var) (α : Pattern) : x ∈ patternVars α ↔ PSym.var x ∈ α := by
  unfold patternVars
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s with
    | term a => simp at h
    | var y => simp at h; subst h; exact hs
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_atomVars_iff (φ : Atom) (x : Var) : x ∈ atomVars φ ↔
    atomHd φ = Tok.num .eqv x ∨ ∃ i : ℕ, (atomIt φ)[i]? = some (Tok.num .pvar x) ∨
      (atomIt φ)[i]? = some (Tok.num .rarg x) := by
  cases φ with
  | eq y α =>
    simp only [atomVars, List.mem_cons, mem_patternVars, atomHd, atomIt, List.getElem?_map,
      Tok.num.injEq, true_and, reduceCtorEq, false_and, or_false]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
        exact Or.inr ⟨i, by simp [hi, psymTok]⟩
    · rintro (rfl | ⟨i, hi | hi⟩)
      · exact Or.inl rfl
      · right
        obtain ⟨s, hs, hst⟩ := Option.map_eq_some_iff.mp hi
        cases s with
        | term a => simp [psymTok] at hst
        | var z => simp [psymTok] at hst; subst hst; exact List.mem_of_getElem? hs
      · exfalso
        obtain ⟨s, hs, hst⟩ := Option.map_eq_some_iff.mp hi
        cases s <;> simp [psymTok] at hst
  | rel R args =>
    simp only [atomVars, atomHd, atomIt, List.getElem?_map, Tok.num.injEq, reduceCtorEq,
      false_and, false_or]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
      exact ⟨i, Or.inr (by simp [hi])⟩
    · rintro ⟨i, hi | hi⟩
      · obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.mp hi; simp at hz
      · obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.mp hi
        simp at hz'; subst hz'; exact List.mem_of_getElem? hz

theorem tok_val_of_kind (t : Tok) (K : Kind) (h : t.kind = some K) : t = .num K t.val := by
  cases t with
  | num K' n => simp [Tok.kind] at h; subst h; rfl
  | tally => simp [Tok.kind] at h

theorem varTok_iff (r q : A) (ri : ℕ) (ρ : Rule) (hri : j.program.rules[ri]? = some ρ)
    (hr : kk e r = [3, ri, 0]) (hr0 : dg e r = 0) :
    (InRule r q ∧ TS q ∧ (KindIs .eqv q ∨ KindIs .pvar q ∨ KindIs .rarg q)) ↔
      dg e q = 0 ∧ ∃ ai φ, ρ.body[ai]? = some φ ∧
        ((kk e q = [3, ri, 2, ai, 0] ∧ tk e q = atomHd φ ∧ (atomHd φ).kind = some .eqv) ∨
          ∃ i t, kk e q = [3, ri, 2, ai, 1, i] ∧ (atomIt φ)[i]? = some t ∧ tk e q = t ∧
            (t.kind = some .pvar ∨ t.kind = some .rarg)) := by
  rw [inRule_iff e, ts_iff e, kindIs_iff e, kindIs_iff e, kindIs_iff e]
  constructor
  · rintro ⟨⟨ri', hr', -, rest, hq⟩, hq0, hk⟩
    rw [hr] at hr'; simp only [List.cons.injEq, and_true, true_and] at hr'; subst hr'
    refine ⟨hq0, ?_⟩
    rcases hk with hk | hk | hk
    · obtain ⟨r', a, hqa⟩ := kind_key_atom e q (Or.inl hk)
      rw [hqa] at hq; simp only [List.cons.injEq] at hq; obtain ⟨-, rfl, -⟩ := hq
      have hv := valid_kk e q
      rw [hqa, valid_k3r2a0] at hv
      obtain ⟨ρ', φ, hρ', hφ, ht⟩ := hv
      rw [hri] at hρ'; cases hρ'
      exact ⟨a, φ, hφ, Or.inl ⟨hqa, ht, ht ▸ hk⟩⟩
    all_goals
      obtain ⟨r', a, i, hqa⟩ := kind_key_item e q (by simp [hk])
      rw [hqa] at hq; simp only [List.cons.injEq] at hq; obtain ⟨-, rfl, -⟩ := hq
      have hv := valid_kk e q
      rw [hqa, valid_k3r2a1i] at hv
      obtain ⟨ρ', φ, hρ', hφ, hit⟩ := hv
      rw [hri] at hρ'; cases hρ'
      exact ⟨a, φ, hφ, Or.inr ⟨i, _, hqa, hit, rfl, by simp [hk]⟩⟩
  · rintro ⟨hq0, ai, φ, hφ, ⟨hqa, ht, hk⟩ | ⟨i, t, hqa, hit, ht, hk⟩⟩
    · exact ⟨⟨ri, hr, hr0, _, hqa⟩, hq0, Or.inl (ht ▸ hk)⟩
    · refine ⟨⟨ri, hr, hr0, _, hqa⟩, hq0, ?_⟩
      rw [ht]; rcases hk with hk | hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr hk)

include e in
theorem b6_iff {P : A → A → A → Prop} (hP : PlusPin P) :
    (∀ r q : A, HArg r q → ∃ q', InRule r q' ∧ TS q' ∧
      (KindIs .eqv q' ∨ KindIs .pvar q' ∨ KindIs .rarg q') ∧ NumEq P q q') ↔
      ∀ ρ ∈ j.program.rules, ∀ x ∈ ρ.headArgs, ∃ φ ∈ ρ.body, x ∈ atomVars φ := by
  constructor
  · intro h ρ hρ x hx
    obtain ⟨ri, hri⟩ := (mem_rules_iff ρ).mp hρ
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨r, hr, hr0, -⟩ := rulePos e ri ρ hri
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_of_valid e [3, ri, 1, i] (.num .harg x)
      ((valid_k3r1i ri i _).mpr ⟨ρ, x, hri, hi, rfl⟩) 0 (syms_length_pos _)
    obtain ⟨q', hq', hts', hk', heq⟩ := h r q
      ((hArg_iff e r q).mpr ⟨ri, ρ, i, x, hri, hi, hr, hr0, hq1, hq3, hq2⟩)
    obtain ⟨hq0', ai, φ, hφ, hcase⟩ := (varTok_iff e r q' ri ρ hri hr hr0).mp ⟨hq', hts', hk'⟩
    refine ⟨φ, List.mem_of_getElem? hφ, (mem_atomVars_iff φ x).mpr ?_⟩
    rcases hcase with ⟨hqa, ht, hk⟩ | ⟨i', t, hqa, hit, ht, hk⟩
    · left
      have h1 := tok_val_of_kind _ _ hk
      rw [numEq_num_iff e hP q q' ((ts_iff e q).mpr hq3) hts' hq2 (ht.trans h1)] at heq
      rw [h1, heq]
    · right
      refine ⟨i', ?_⟩
      rcases hk with hk | hk
      · left
        have h1 := tok_val_of_kind _ _ hk
        have h2 := h1; rw [← ht] at h2
        rw [numEq_num_iff e hP q q' ((ts_iff e q).mpr hq3) hts' hq2 h2] at heq
        rw [hit, h1, ← ht, ← heq]
      · right
        have h1 := tok_val_of_kind _ _ hk
        have h2 := h1; rw [← ht] at h2
        rw [numEq_num_iff e hP q q' ((ts_iff e q).mpr hq3) hts' hq2 h2] at heq
        rw [hit, h1, ← ht, ← heq]
  · intro h r q hq
    obtain ⟨ri, ρ, i, x, hri, hx, hr, hr0, hq1, hq0, hq2⟩ := (hArg_iff e r q).mp hq
    obtain ⟨φ, hφ, hxv⟩ := h ρ ((mem_rules_iff ρ).mpr ⟨ri, hri⟩) x (List.mem_of_getElem? hx)
    obtain ⟨ai, hai⟩ := List.mem_iff_getElem?.mp hφ
    have hqts : TS q := (ts_iff e q).mpr hq0
    rcases (mem_atomVars_iff φ x).mp hxv with hd | ⟨i', hit | hit⟩
    · obtain ⟨q', h1, h2, h3⟩ := exists_of_valid e [3, ri, 2, ai, 0] (atomHd φ)
        ((valid_k3r2a0 ri ai _).mpr ⟨ρ, φ, hri, hai, rfl⟩) 0 (syms_length_pos _)
      have hv := (varTok_iff e r q' ri ρ hri hr hr0).mpr ⟨h3, ai, φ, hai,
        Or.inl ⟨h1, h2, by rw [hd]; rfl⟩⟩
      exact ⟨q', hv.1, hv.2.1, hv.2.2,
        (numEq_num_iff e hP q q' hqts hv.2.1 hq2 (h2.trans hd)).mpr rfl⟩
    all_goals
      obtain ⟨q', h1, h2, h3⟩ := exists_of_valid e [3, ri, 2, ai, 1, i'] _
        ((valid_k3r2a1i ri ai i' _).mpr ⟨ρ, φ, hri, hai, hit⟩) 0 (syms_length_pos _)
      have hv := (varTok_iff e r q' ri ρ hri hr hr0).mpr ⟨h3, ai, φ, hai,
        Or.inr ⟨i', _, h1, hit, h2, by simp [Tok.kind]⟩⟩
      exact ⟨q', hv.1, hv.2.1, hv.2.2,
        (numEq_num_iff e hP q q' hqts hv.2.1 hq2 h2).mpr rfl⟩

include e in
/-- **The first-order checks capture Boolean programs.** -/
theorem boolProg_iff {P : A → A → A → Prop} {I : A → A → Prop} (hP : PlusPin P) (hI : IxPin I) :
    BoolProg P I ↔ j.program.IsBooleanProgram := by
  unfold BoolProg Program.IsBooleanProgram Program.RuleWF
  rw [b1_iff e hP, b2_iff e hP, b3_iff e hP hI, b4_iff e, b5_iff e hP hI, b6_iff e hP]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, fun ρ hρ => ⟨h3 ρ hρ, h4 ρ hρ, h5 ρ hρ, h6 ρ hρ⟩⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨h1, h2, fun ρ hρ => (h ρ hρ).1, fun ρ hρ => (h ρ hρ).2.1, fun ρ hρ => (h ρ hρ).2.2.1,
      fun ρ hρ => (h ρ hρ).2.2.2⟩

end View

end FCD
