import Proof.Arith

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- A token of a run: a head argument, an argument of a relation atom, or a tally. -/
def RunTok (q : A) : Prop := TS q ∧ (KindIs .harg q ∨ KindIs .rarg q ∨ IsTal q)

/-- Two positions have the same run kind. -/
def SameK (q' q : A) : Prop :=
  (KindIs .harg q' ↔ KindIs .harg q) ∧ (KindIs .rarg q' ↔ KindIs .rarg q) ∧ (IsTal q' ↔ IsTal q)

/-- `I` is the index of each run token within its run, pinned recursively. -/
def IxPin (I : A → A → Prop) : Prop :=
  ∀ q c, I q c ↔ RunTok q ∧ ((∃ q', PrevTok q' q ∧ SameK q' q ∧ ∃ c', I q' c' ∧ Succ c' c) ∨
    ((¬ ∃ q', PrevTok q' q ∧ SameK q' q) ∧ IsMin c))

end Defs

section Forms

variable {n : ℕ} {α : Type}

noncomputable def fRunTok (q : α) : (LX n).Formula α :=
  fo%[q] fTS⟨q⟩ ∧ ((fKind .harg)⟨q⟩ ∨ (fKind .rarg)⟨q⟩ ∨ fTal⟨q⟩)

noncomputable def fSameK (q' q : α) : (LX n).Formula α :=
  fo%[q', q] ((fKind .harg)⟨q'⟩ ↔ (fKind .harg)⟨q⟩) ∧ ((fKind .rarg)⟨q'⟩ ↔ (fKind .rarg)⟨q⟩) ∧
    (fTal⟨q'⟩ ↔ fTal⟨q⟩)

noncomputable def fIxPin (k : Fin n) : (LX n).Formula α :=
  fo% ∀ q c, ((fIx k)⟨q, c⟩ ↔ fRunTok⟨q⟩ ∧
    ((∃ q', fPrevTok⟨q', q⟩ ∧ fSameK⟨q', q⟩ ∧ ∃ c', (fIx k)⟨q', c'⟩ ∧ fSucc⟨c', c⟩) ∨
      ((¬ ∃ q', fPrevTok⟨q', q⟩ ∧ fSameK⟨q', q⟩) ∧ fIsMin⟨c⟩)))

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fRunTok (q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fRunTok q) v ↔ RunTok (v q) := by
  unfold fRunTok; fo_simp; rfl

@[simp, fo_rw] theorem realize_fSameK (q' q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fSameK q' q) v ↔ SameK (v q') (v q) := by
  unfold fSameK; fo_simp; rfl

@[simp, fo_rw] theorem realize_fIxPin (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fIxPin k) v ↔ IxPin (fun q c => ρs k .ix ![q, c]) := by
  unfold fIxPin; fo_simp; rfl

end Forms

/-! ### Adjacent tokens -/

section View

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

/-- If no valid key lies strictly between the keys of two tokens, they are consecutive. -/
theorem ti_succ_of_adjacent (a b : A) (hab : kk e a < kk e b)
    (hno : ∀ k t, Valid j k t → ¬ (kk e a < k ∧ k < kk e b)) : ti e b = ti e a + 1 := by
  have hlt := (kk_lt_iff e a b).mp hab
  by_contra hne
  obtain ⟨y, hy1, -⟩ := exists_of e (ti e a + 1) 0 (by have := ti_lt e b; omega)
    (syms_length_pos _)
  apply hno (kk e y) (tk e y) (valid_kk e y)
  rw [kk_lt_iff e, kk_lt_iff e]
  omega

/-- The token start of the token just before a given one. -/
theorem prev_start (q : A) (hq : 0 < ti e q) : ∃ q' : A, dg e q' = 0 ∧ ti e q = ti e q' + 1 := by
  obtain ⟨q', h1, h2⟩ := exists_of e (ti e q - 1) 0 (by have := ti_lt e q; omega)
    (syms_length_pos _)
  exact ⟨q', h2, by omega⟩

/-- The last component of a key. -/
def lastKey (k : List ℕ) : ℕ := k.getLastD 0

theorem no_between {K1 K2 : List ℕ}
    (H : ∀ k : List ℕ, ((k = [0]) ∨ (∃ m, k = [1, m, 0]) ∨ (∃ m i, k = [1, m, 1, i]) ∨ k = [2] ∨
      (∃ r, k = [3, r, 0]) ∨ (∃ r i, k = [3, r, 1, i]) ∨ (∃ r a, k = [3, r, 2, a, 0]) ∨
      (∃ r a i, k = [3, r, 2, a, 1, i]) ∨ (∃ l, k = [4, l])) → ¬ (K1 < k ∧ k < K2)) :
    ∀ k t, Valid j k t → ¬ (K1 < k ∧ k < K2) := by
  intro k t hv
  apply H
  rcases valid_cases hv with ⟨h, -⟩ | ⟨m, h, -⟩ | ⟨m, i, h, -⟩ | ⟨h, -⟩ | ⟨r, h, -⟩ |
    ⟨r, i, h, -⟩ | ⟨r, a, h, -⟩ | ⟨r, a, i, h, -⟩ | ⟨l, h, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨m, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, i, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, i, h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, a, h⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, a, i, h⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, h⟩)))))))

theorem nb_harg (r i : ℕ) : ∀ k t, Valid j k t → ¬ ([3, r, 1, i] < k ∧ k < [3, r, 1, i + 1]) :=
  by
  apply no_between
  intro k hk
  rcases hk with rfl | ⟨m, rfl⟩ | ⟨m, i, rfl⟩ | rfl | ⟨r', rfl⟩ | ⟨r', i', rfl⟩ | ⟨r', a', rfl⟩ |
    ⟨r', a', i', rfl⟩ | ⟨l, rfl⟩ <;> key_simp <;> omega

theorem nb_harg0 (r : ℕ) : ∀ k t, Valid j k t → ¬ ([3, r, 0] < k ∧ k < [3, r, 1, 0]) :=
  by
  apply no_between
  intro k hk
  rcases hk with rfl | ⟨m, rfl⟩ | ⟨m, i, rfl⟩ | rfl | ⟨r', rfl⟩ | ⟨r', i', rfl⟩ | ⟨r', a', rfl⟩ |
    ⟨r', a', i', rfl⟩ | ⟨l, rfl⟩ <;> key_simp <;> omega

theorem nb_item (r a i : ℕ) :
    ∀ k t, Valid j k t → ¬ ([3, r, 2, a, 1, i] < k ∧ k < [3, r, 2, a, 1, i + 1]) :=
  by
  apply no_between
  intro k hk
  rcases hk with rfl | ⟨m, rfl⟩ | ⟨m, i, rfl⟩ | rfl | ⟨r', rfl⟩ | ⟨r', i', rfl⟩ | ⟨r', a', rfl⟩ |
    ⟨r', a', i', rfl⟩ | ⟨l, rfl⟩ <;> key_simp <;> omega

theorem nb_item0 (r a : ℕ) : ∀ k t, Valid j k t → ¬ ([3, r, 2, a, 0] < k ∧ k < [3, r, 2, a, 1, 0]) :=
  by
  apply no_between
  intro k hk
  rcases hk with rfl | ⟨m, rfl⟩ | ⟨m, i, rfl⟩ | rfl | ⟨r', rfl⟩ | ⟨r', i', rfl⟩ | ⟨r', a', rfl⟩ |
    ⟨r', a', i', rfl⟩ | ⟨l, rfl⟩ <;> key_simp <;> omega

theorem nb_tal (m i : ℕ) : ∀ k t, Valid j k t → ¬ ([1, m, 1, i] < k ∧ k < [1, m, 1, i + 1]) :=
  by
  apply no_between
  intro k hk
  rcases hk with rfl | ⟨m, rfl⟩ | ⟨m, i, rfl⟩ | rfl | ⟨r', rfl⟩ | ⟨r', i', rfl⟩ | ⟨r', a', rfl⟩ |
    ⟨r', a', i', rfl⟩ | ⟨l, rfl⟩ <;> key_simp <;> omega

theorem nb_tal0 (m : ℕ) : ∀ k t, Valid j k t → ¬ ([1, m, 0] < k ∧ k < [1, m, 1, 0]) :=
  by
  apply no_between
  intro k hk
  rcases hk with rfl | ⟨m, rfl⟩ | ⟨m, i, rfl⟩ | rfl | ⟨r', rfl⟩ | ⟨r', i', rfl⟩ | ⟨r', a', rfl⟩ |
    ⟨r', a', i', rfl⟩ | ⟨l, rfl⟩ <;> key_simp <;> omega

theorem eq_of_kk (a b : A) (ha : dg e a = 0) (hb : dg e b = 0) (h : kk e a = kk e b) : a = b :=
  ext_of e a b ((kk_eq_iff e a b).mp h) (by rw [ha, hb])

theorem runTok_iff (q : A) : RunTok q ↔ dg e q = 0 ∧
    ((tk e q).kind = some .harg ∨ (tk e q).kind = some .rarg ∨ tk e q = .tally) := by
  unfold RunTok
  rw [ts_iff e, kindIs_iff e, kindIs_iff e, isTal_iff e]

theorem sameK_iff (q' q : A) : SameK q' q ↔
    ((tk e q').kind = some .harg ↔ (tk e q).kind = some .harg) ∧
    ((tk e q').kind = some .rarg ↔ (tk e q).kind = some .rarg) ∧
    (tk e q' = .tally ↔ tk e q = .tally) := by
  unfold SameK
  rw [kindIs_iff e, kindIs_iff e, kindIs_iff e, kindIs_iff e, isTal_iff e, isTal_iff e]

/-- The key and token of the token start preceding a token start, given a candidate. -/
theorem prev_is (q q' y : A) (hq' : PrevTok q' q) (hq : TS q) (hy0 : dg e y = 0)
    (hlt : kk e y < kk e q) (hno : ∀ k t, Valid j k t → ¬ (kk e y < k ∧ k < kk e q)) : q' = y := by
  rw [prevTok_iff e q' q hq] at hq'
  have := ti_succ_of_adjacent e y q hlt hno
  exact ext_of e q' y (by omega) (by rw [hq'.1, hy0])

theorem atomIt_rarg {φ : Atom} {i : ℕ} {x : ℕ} (h : (atomIt φ)[i]? = some (.num .rarg x)) :
    ∃ R args, φ = .rel R args := by
  cases φ with
  | eq y α =>
    simp only [atomIt, List.getElem?_map] at h
    obtain ⟨s, -, hs⟩ := Option.map_eq_some_iff.mp h
    cases s <;> simp [psymTok] at hs
  | rel R args => exact ⟨R, args, rfl⟩

/-- How a run token sits after the token before it. -/
theorem run_prev (q q' : A) (hq : RunTok q) (hq' : PrevTok q' q) :
    (SameK q' q ↔ 0 < lastKey (kk e q)) ∧
      (SameK q' q → RunTok q' ∧ lastKey (kk e q') + 1 = lastKey (kk e q)) := by
  have hqT : TS q := hq.1
  rw [runTok_iff e] at hq
  obtain ⟨hq0, hk⟩ := hq
  have hv := valid_kk e q
  rcases hk with hk | hk | hk
  · -- a head argument
    obtain ⟨r, i, hkey⟩ : ∃ r i, kk e q = [3, r, 1, i] := by
      revert hk
      exact valid_kind_key hv (fun K k => K = some .harg → ∃ r i, k = [3, r, 1, i])
        (by simp) (by simp) (by simp) (by simp) (by simp) (fun r i _ => ⟨r, i, rfl⟩) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hkey, valid_k3r1i] at hv
    obtain ⟨ρ, x, hρ, hx, htk⟩ := hv
    rcases i with _ | i
    · obtain ⟨y, hy1, hy2, hy3⟩ := exists_of_valid e [3, r, 0] (.num .head ρ.head)
        ((valid_k3r0 r _).mpr ⟨ρ, hρ, rfl⟩) 0 (syms_length_pos _)
      have := prev_is e q q' y hq' hqT hy3 (by rw [hy1, hkey]; key_simp)
        (by rw [hy1, hkey]; exact nb_harg0 r)
      subst this
      rw [sameK_iff e, hy2, htk]
      simp [lastKey, Tok.kind, hkey]
    · obtain ⟨x', hx'⟩ : ∃ x', ρ.headArgs[i]? = some x' := by
        have := (List.getElem?_eq_some_iff.mp hx).1
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, hy1, hy2, hy3⟩ := exists_of_valid e [3, r, 1, i] (.num .harg x')
        ((valid_k3r1i r i _).mpr ⟨ρ, x', hρ, hx', rfl⟩) 0 (syms_length_pos _)
      have := prev_is e q q' y hq' hqT hy3 (by rw [hy1, hkey]; key_simp; omega)
        (by rw [hy1, hkey]; exact nb_harg r i)
      subst this
      rw [sameK_iff e, hy2, htk, runTok_iff e, hy2, hkey, hy1]
      simp [lastKey, Tok.kind, hy3]
  · -- an argument of a relation atom
    obtain ⟨r, a, i, hkey⟩ : ∃ r a i, kk e q = [3, r, 2, a, 1, i] := by
      revert hk
      exact valid_kind_key hv (fun K k => K = some .rarg → ∃ r a i, k = [3, r, 2, a, 1, i])
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (fun r a i _ => ⟨r, a, i, rfl⟩) (by simp)
    rw [hkey, valid_k3r2a1i] at hv
    obtain ⟨ρ, φ, hρ, hφ, hit⟩ := hv
    obtain ⟨xq, hxq⟩ : ∃ x, tk e q = .num .rarg x := by
      cases h : tk e q with
      | num K x => rw [h] at hk; simp [Tok.kind] at hk; subst hk; exact ⟨x, rfl⟩
      | tally => rw [h] at hk; simp [Tok.kind] at hk
    rw [hxq] at hit
    obtain ⟨R, args, rfl⟩ := atomIt_rarg hit
    rcases i with _ | i
    · obtain ⟨y, hy1, hy2, hy3⟩ := exists_of_valid e [3, r, 2, a, 0] (atomHd (.rel R args))
        ((valid_k3r2a0 r a _).mpr ⟨ρ, _, hρ, hφ, rfl⟩) 0 (syms_length_pos _)
      have := prev_is e q q' y hq' hqT hy3 (by rw [hy1, hkey]; key_simp)
        (by rw [hy1, hkey]; exact nb_item0 r a)
      subst this
      rw [sameK_iff e, hy2, hxq]
      simp [lastKey, Tok.kind, atomHd, hkey]
    · simp only [atomIt, List.getElem?_map] at hit
      obtain ⟨x', hx'⟩ : ∃ x', args[i]? = some x' := by
        have := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp hit).choose_spec.1).1
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, hy1, hy2, hy3⟩ := exists_of_valid e [3, r, 2, a, 1, i] (.num .rarg x')
        ((valid_k3r2a1i r a i _).mpr ⟨ρ, _, hρ, hφ, by simp [atomIt, hx']⟩) 0 (syms_length_pos _)
      have := prev_is e q q' y hq' hqT hy3 (by rw [hy1, hkey]; key_simp; omega)
        (by rw [hy1, hkey]; exact nb_item r a i)
      subst this
      rw [sameK_iff e, hy2, hxq, runTok_iff e, hy2, hkey, hy1]
      simp [lastKey, Tok.kind, hy3]
  · -- a tally
    obtain ⟨m, i, hkey⟩ : ∃ m i, kk e q = [1, m, 1, i] := by
      have := valid_kind_key hv (fun K k => K = none → ∃ m i, k = [1, m, 1, i])
        (by simp) (by simp) (fun m i _ => ⟨m, i, rfl⟩) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)
      exact this (by rw [hk]; rfl)
    rw [hkey, valid_k1m1i] at hv
    obtain ⟨p, hp, hi, -⟩ := hv
    rcases i with _ | i
    · obtain ⟨y, hy1, hy2, hy3⟩ := exists_of_valid e [1, m, 0] (.num .rel p.1)
        ((valid_k1m0 m _).mpr ⟨p, hp, rfl⟩) 0 (syms_length_pos _)
      have := prev_is e q q' y hq' hqT hy3 (by rw [hy1, hkey]; key_simp)
        (by rw [hy1, hkey]; exact nb_tal0 m)
      subst this
      rw [sameK_iff e, hy2, hk]
      simp [lastKey, Tok.kind, hkey]
    · obtain ⟨y, hy1, hy2, hy3⟩ := exists_of_valid e [1, m, 1, i] .tally
        ((valid_k1m1i m i _).mpr ⟨p, hp, by omega, rfl⟩) 0 (syms_length_pos _)
      have := prev_is e q q' y hq' hqT hy3 (by rw [hy1, hkey]; key_simp; omega)
        (by rw [hy1, hkey]; exact nb_tal m i)
      subst this
      rw [sameK_iff e, hy2, hk, runTok_iff e, hy2, hkey, hy1]
      simp [lastKey, Tok.kind, hy3]

theorem ti_pos_of_run (q : A) (hq : RunTok q) : 0 < ti e q := by
  rw [runTok_iff e] at hq
  by_contra h0
  have h0 : ti e q = 0 := by omega
  have htk : tk e q = .num .univ j.program.univ := by
    simp only [tk, h0]; simp [kt]
  rw [htk] at hq
  simp [Tok.kind] at hq

include e in
theorem prevTok_unique (q q' q'' : A) (hq : TS q) (h1 : PrevTok q' q) (h2 : PrevTok q'' q) :
    q' = q'' := by
  rw [prevTok_iff e _ _ hq] at h1 h2
  exact ext_of e q' q'' (by omega) (by rw [h1.1, h2.1])

theorem ixPin_iff {I : A → A → Prop} (hI : IxPin I) (q c : A) :
    I q c ↔ RunTok q ∧ idx e c = lastKey (kk e q) := by
  induction hL : lastKey (kk e q) using Nat.strong_induction_on generalizing q c with
  | _ L ih =>
    rw [hI q c]
    by_cases hq : RunTok q
    · obtain ⟨q', hq'0, hq'1⟩ := prev_start e q (ti_pos_of_run e q hq)
      have hp : PrevTok q' q := (prevTok_iff e q' q hq.1).mpr ⟨hq'0, hq'1⟩
      obtain ⟨hS, hS'⟩ := run_prev e q q' hq hp
      rw [hL] at hS hS'
      simp only [hq, true_and]
      rcases Nat.eq_zero_or_pos L with h0 | hpos
      · have hno : ¬ ∃ q'', PrevTok q'' q ∧ SameK q'' q := by
          rintro ⟨q'', h1, h2⟩
          rw [prevTok_unique (e := e) q q'' q' hq.1 h1 hp] at h2
          have := hS.mp h2; omega
        simp only [hno, not_false_eq_true, true_and, isMin_iff e, h0]
        constructor
        · rintro (⟨q'', h1, h2, -⟩ | h)
          · exact absurd ⟨q'', h1, h2⟩ hno
          · exact h
        · exact Or.inr
      · have hsk := hS.mpr hpos
        obtain ⟨hrq', hlk⟩ := hS' hsk
        have hex : ∃ q'', PrevTok q'' q ∧ SameK q'' q := ⟨q', hp, hsk⟩
        simp only [hex, not_true_eq_false, false_and, or_false]
        constructor
        · rintro ⟨q'', h1, h2, c', hc', hsucc⟩
          rw [prevTok_unique (e := e) q q'' q' hq.1 h1 hp] at hc'
          rw [ih _ (by omega) q' c' rfl] at hc'
          rw [succ_iff e] at hsucc
          omega
        · intro hc
          obtain ⟨c', hc'⟩ := exists_idx e (L - 1) (by have := idx_lt_card e c; omega)
          refine ⟨q', hp, hsk, c', ?_, ?_⟩
          · rw [ih _ (by omega) q' c' rfl]; exact ⟨hrq', by omega⟩
          · rw [succ_iff e]; omega
    · simp [hq]

end View

end FCD
