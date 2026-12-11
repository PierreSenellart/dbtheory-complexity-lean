import Proof.SymExp

/-!
# Soundness of the symbolic checker
-/

namespace Res

open Problem

/-! ### Strict infixes -/

theorem strict_of_infix {a b : List ℕ} (h : a <:+: b) (hl : a.length < b.length) :
    IsStrictInfix a b := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s, t, rfl, fun h => ?_⟩
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  simp at hl

theorem not_mem_of_strict {L : Finset (List ℕ)} (red : IsReduced L) {a b : List ℕ} (hb : b ∈ L)
    (h : IsStrictInfix a b) : a ∉ L := fun ha => red b hb a ha h

theorem not_mem_of_infix_lt {L : Finset (List ℕ)} (red : IsReduced L) {a b : List ℕ}
    (hb : b ∈ L) (h : a <:+: b) (hl : a.length < b.length) : a ∉ L :=
  not_mem_of_strict red hb (strict_of_infix h hl)

namespace MG

variable (G : MG) (σ : ℕ → List ℕ)

/-- Hypotheses on the interpretation of the symbols. -/
structure Hyp (Sig : Finset ℕ) (L : Finset (List ℕ)) : Prop where
  hL : ∀ s, G.isL s = true → (σ s).length = 1
  hNE : ∀ s, G.isNE s = true → σ s ≠ []
  red : IsReduced L
  nil : [] ∉ L
  known : ∀ K ∈ G.known, K.flatMap σ ∈ L
  noinf : ∀ N ∈ G.noinf, ∀ w, w <:+: N.flatMap σ → w ∉ L
  spec : ∀ j, (G.mt.getD j ([], false)).2 = true →
    ∃ s t, ((((G.mt.getD j ([], false)).1.flatMap (G.word σ)).drop s).take t) ∈ L
  sig : ∀ s, ∀ c ∈ σ s, c ∈ Sig

/-! ### Unpacking the checker -/

structure SOK : Prop where
  ne : ∀ e < G.E, ∃ s ∈ G.syms e, G.isNE s = true
  fin : G.fin < G.E
  fout : G.fout < G.E
  single : G.single G.fin = true
  same : G.syms G.fout = G.syms G.fin
  spec : G.special.Nodup
  pre : ∀ e < G.E, e ≠ G.fin → e ≠ G.fout →
    G.dst e ∉ G.special ∧ G.src e ≠ G.src G.fin ∧ G.src e ≠ G.src G.fout
  np : ∀ e < G.E, ∀ e' < G.E, G.src e = G.src e' → G.dst e = G.dst e' → e = e'
  pnd : (G.spath.map Prod.fst).Nodup
  plt : ∀ p ∈ G.spath, p.1 < G.E
  even : G.mid.length % 2 = 0

theorem structOK_spec (h : G.structOK = true) : G.SOK := by
  simp only [structOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    List.contains_eq_mem, Bool.not_eq_true, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, h9, h10, h11⟩
  · intro e he hf hfo
    rcases h7 e he with (h | h) | h
    · exact absurd h hf
    · exact absurd h hfo
    · exact ⟨by simpa using h.1.1, h.1.2, h.2⟩
  · intro e he e' he' hs hd
    exact List.inj_on_of_nodup_map h8 (List.mem_range.2 he) (List.mem_range.2 he')
      (by simp [hs, hd])

structure COK : Prop where
  s : G.SOK
  acyc : G.Wk (G.E + 1) = []
  walks : ∀ w ∈ G.allW, G.walkOK w = true
  mtlen : G.mt.length = G.spath.length - 1
  mts : ∀ j < G.mt.length,
    G.matchOK j (G.mt.getD j ([], false)).1 (G.mt.getD j ([], false)).2 = true

theorem check_spec (h : G.check = true) : G.COK := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨G.structOK_spec h1, h2, h3, h4, h5⟩

/-! ### Enumeration of macro walks -/

theorem mem_Wk : ∀ P : List ℕ, G.consec P = true → (∀ e ∈ P, e < G.E) → P ∈ G.Wk P.length
  | [] => fun _ _ => by simp [Wk]
  | e :: P => fun hc hE => by
    have hP : G.consec P = true := by
      cases P with
      | nil => rfl
      | cons f P => simp only [consec, Bool.and_eq_true] at hc; exact hc.2
    have ih := mem_Wk P hP (fun x hx => hE x (by simp [hx]))
    simp only [Wk, List.length_cons, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range]
    refine ⟨P, ih, e, ⟨hE e (by simp), ?_⟩, rfl⟩
    cases P with
    | nil => rfl
    | cons f P => simp only [consec, Bool.and_eq_true] at hc; simp [canPre, hc.1]

theorem consec_take : ∀ (P : List ℕ) (n : ℕ), G.consec P = true → G.consec (P.take n) = true
  | [], _ => fun _ => by simp [consec]
  | [_], n => fun _ => by cases n <;> simp [consec]
  | e :: f :: P, n => fun h => by
    simp only [consec, Bool.and_eq_true] at h
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have := consec_take (f :: P) (n + 1) h.2
        simp only [List.take_succ_cons] at this ⊢
        simp [consec, h.1, this]

theorem mem_allW (hc : G.COK) {P : List ℕ} (hne : P ≠ []) (hcons : G.consec P = true)
    (hE : ∀ e ∈ P, e < G.E) : P ∈ G.allW := by
  have hlen : P.length ≤ G.E := by
    by_contra hlt
    have := G.mem_Wk (P.take (G.E + 1)) (G.consec_take P _ hcons)
      (fun e he => hE e (List.mem_of_mem_take he))
    rw [List.length_take, min_eq_left (by omega), hc.acyc] at this
    simp at this
  simp only [allW, List.mem_flatMap, List.mem_range]
  refine ⟨P.length - 1, by have := List.length_pos_of_ne_nil hne; omega, ?_⟩
  have := G.mem_Wk P hcons hE
  rwa [show P.length - 1 + 1 = P.length by have := List.length_pos_of_ne_nil hne; omega]

/-! ### Occurrences -/

theorem occ_spec {p s : List ℕ} {o : ℕ} (h : o ∈ occ p s) :
    s = s.take o ++ p ++ s.drop (o + p.length) := by
  simp only [occ, List.mem_filter, beq_iff_eq] at h
  have h2 := h.2
  conv_lhs => rw [← List.take_append_drop o s]
  rw [List.append_assoc]
  congr 1
  conv_lhs => rw [← List.take_append_drop p.length (s.drop o)]
  rw [h2, List.drop_drop]

theorem outNE_spec (hy : ∀ s, G.isNE s = true → σ s ≠ []) {s : List ℕ} {o len : ℕ}
    (h : G.outNE s o len = true) : (s.take o).flatMap σ ++ (s.drop (o + len)).flatMap σ ≠ [] := by
  simp only [outNE, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨i, hi, hio, hne⟩ := h
  rw [List.getD_eq_getElem _ _ hi] at hne
  have hσ := hy _ hne
  intro hnil
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hnil
  rcases hio with hio | hio
  · exact hσ (hnil.1 _ (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩))
  · exact hσ (hnil.2 _ (List.mem_iff_getElem.2 ⟨i - (o + len), by simp; omega, by
      simp; congr 1; omega⟩))

/-- Rule 1: strict infixes of known words. -/
theorem rule1_sound (hy : G.Hyp σ Sig L) {w : List ℕ} {f0 fr : Bool} {lw : List ℕ}
    (h : G.rule1 w f0 fr = true) (hinf : lw <:+: w.flatMap (G.word σ))
    (hlen : (f0 = false ∨ fr = false) → lw.length < (w.flatMap (G.word σ)).length) : lw ∉ L := by
  simp only [rule1, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨K, hK, o, ho, hcase⟩ := h
  have hKe := occ_spec ho
  have hKσ : K.flatMap σ = (K.take o).flatMap σ ++ w.flatMap (G.word σ) ++
      (K.drop (o + (G.seqOf w).length)).flatMap σ := by
    conv_lhs => rw [hKe]
    simp [flatMap_word]
  have hinf' : lw <:+: K.flatMap σ := by
    rw [hKσ]
    exact hinf.trans ⟨_, _, rfl⟩
  apply not_mem_of_infix_lt hy.red (hy.known K hK) hinf'
  rw [hKσ]
  simp only [List.length_append]
  rcases hcase with (h1 | h1) | h1
  · have := hlen (Or.inl h1); omega
  · have := hlen (Or.inr h1); omega
  · have := G.outNE_spec σ hy.hNE h1
    have hinfl := hinf.length_le
    have : 0 < ((K.take o).flatMap σ).length + ((K.drop (o + (G.seqOf w).length)).flatMap σ).length := by
      rcases Nat.eq_zero_or_pos ((K.take o).flatMap σ).length with h0 | h0
      · rw [List.length_eq_zero_iff] at h0
        rw [h0, List.nil_append] at this
        have := List.length_pos_of_ne_nil this
        omega
      · omega
    omega

/-- Rule 2: infixes of words without infixes in the language. -/
theorem rule2_sound (hy : G.Hyp σ Sig L) {w : List ℕ} {lw : List ℕ}
    (h : G.rule2 w = true) (hinf : lw <:+: w.flatMap (G.word σ)) : lw ∉ L := by
  simp only [rule2, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨N, hN, hne⟩ := h
  obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hne
  have hNe := occ_spec ho
  apply hy.noinf N hN
  refine hinf.trans ?_
  rw [hNe]
  simp only [List.flatMap_append, ← flatMap_word]
  exact ⟨_, _, rfl⟩

/-- Rule 3: words containing a known word strictly. -/
theorem rule3_sound (hy : G.Hyp σ Sig L) {w : List ℕ} {f0 fr : Bool} {lw X Y : List ℕ}
    (h : G.rule3 w f0 fr = true)
    (hdec : lw = X ++ (G.gs w f0 fr).1.flatMap σ ++ Y)
    (hX : (G.gs w f0 fr).2.1 = true → X ≠ []) (hY : (G.gs w f0 fr).2.2 = true → Y ≠ []) :
    lw ∉ L := by
  simp only [rule3, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨-, K, hK, o, ho, hcase⟩ := h
  have hge := occ_spec ho
  set g := (G.gs w f0 fr).1
  have hlw : lw = (X ++ (g.take o).flatMap σ) ++ K.flatMap σ ++
      ((g.drop (o + K.length)).flatMap σ ++ Y) := by
    rw [hdec]
    conv_lhs => rw [hge]
    simp [List.append_assoc]
  intro hlwL
  refine not_mem_of_strict hy.red hlwL ?_ (hy.known K hK)
  · refine ⟨X ++ (g.take o).flatMap σ, (g.drop (o + K.length)).flatMap σ ++ Y, hlw, ?_⟩
    intro hnil
    simp only [List.append_eq_nil_iff] at hnil
    rcases hcase with (h1 | h1) | h1
    · exact hX h1 hnil.1.1
    · exact hY h1 hnil.2.2
    · exact G.outNE_spec σ hy.hNE h1 (by simp [hnil.1.2, hnil.2.1])

/-! ### Lengths of the expansion -/

variable {G σ}

theorem m_pos (hs : G.SOK) (hNE : ∀ s, G.isNE s = true → σ s ≠ []) {e : ℕ} (he : e < G.E) :
    0 < G.m σ e := by
  obtain ⟨s, hs, hne⟩ := hs.ne e he
  have := hNE s hne
  simp only [m, word, List.length_flatMap]
  have hpos : 0 < (σ s).length := List.length_pos_of_ne_nil this
  have hle : (σ s).length ≤ ((G.syms e).map (fun x => (σ x).length)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hs)
  omega

theorem m_single (hL : ∀ s, G.isL s = true → (σ s).length = 1) {e : ℕ}
    (h : G.single e = true) : G.m σ e = 1 := by
  unfold single at h
  unfold m word
  split at h
  · rename_i s hs
    rw [hs]; simp [hL s h]
  · simp at h

theorem word_single (hL : ∀ s, G.isL s = true → (σ s).length = 1) {e : ℕ}
    (h : G.single e = true) : ∃ c, G.word σ e = [c] := by
  have := m_single hL h
  unfold m at this
  exact List.length_eq_one_iff.1 this

theorem pfact_mem {p : ℕ × Bool} (hp : 0 < G.m σ p.1) : G.pfact σ p ∈ G.rf σ p.1 := by
  rw [mem_rf]
  unfold pfact
  split
  · exact ⟨_, by omega, rfl⟩
  · exact ⟨0, hp, rfl⟩

/-! ### Real walks and the checker -/

theorem lbl_caseII (e0 er s t : ℕ) (mid : List ℕ) (hs : s < G.m σ e0) (ht : t ≤ G.m σ er) :
    lbl (G.seg σ e0 s (G.m σ e0 - s) ++ mid.flatMap (G.rf σ) ++ G.seg σ er 0 t) =
      (G.word σ e0).drop s ++ mid.flatMap (G.word σ) ++ (G.word σ er).take t := by
  rw [lbl_append, lbl_append, lbl_seg _ _ _ _ _ (by omega), lbl_seg _ _ _ _ _ (by omega),
    lbl_flatMap_rf]
  congr 2
  rw [List.take_of_length_le]; simp [m]

theorem eq_dropLast_getLastD {l : List ℕ} (h : l ≠ []) : l = l.dropLast ++ [l.getLastD 0] := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast h]
  exact (List.dropLast_append_getLast h).symm

/-- The left part of a walk, for rule 3. -/
theorem left_dec (hL : ∀ s, G.isL s = true → (σ s).length = 1) (e0 s : ℕ)
    (hne : G.syms e0 ≠ []) (hs : s < G.m σ e0) :
    ∃ X, (G.word σ e0).drop s = X ++ (G.lpart e0 (decide (s = 0))).1.flatMap σ ∧
      ((G.lpart e0 (decide (s = 0))).2 = true → X ≠ []) := by
  unfold lpart
  by_cases h0 : s = 0
  · subst h0
    refine ⟨[], ?_, by simp⟩
    simp [word]
  · simp only [h0, decide_false, Bool.false_eq_true, if_false]
    generalize hℓ : (G.syms e0).getLastD 0 = ℓ
    have he : G.syms e0 = (G.syms e0).dropLast ++ [ℓ] := hℓ ▸ eq_dropLast_getLastD hne
    by_cases hl : G.isL ℓ = true
    · have hw : G.word σ e0 = (G.syms e0).dropLast.flatMap σ ++ σ ℓ := by
        simp only [word]
        conv_lhs => rw [he]
        simp
      have h1 := hL _ hl
      have hlen : s ≤ ((G.syms e0).dropLast.flatMap σ).length := by
        have := hs
        unfold m at this
        rw [hw, List.length_append, h1] at this
        omega
      refine ⟨((G.syms e0).dropLast.flatMap σ).drop s, ?_, by simp [hl]⟩
      simp only [hl, if_true]
      rw [hw, List.drop_append_of_le_length hlen]
      simp
    · simp only [hl, Bool.false_eq_true, if_false, List.flatMap_nil, List.append_nil]
      refine ⟨(G.word σ e0).drop s, rfl, ?_⟩
      intro _
      simp only [ne_eq, List.drop_eq_nil_iff, not_le]
      exact hs

/-- The right part of a walk, for rule 3. -/
theorem right_dec (hL : ∀ s, G.isL s = true → (σ s).length = 1) (er t : ℕ)
    (hne : G.syms er ≠ []) (ht : 0 < t) (htm : t ≤ G.m σ er) :
    ∃ Y, (G.word σ er).take t = (G.rpart er (decide (t = G.m σ er))).1.flatMap σ ++ Y ∧
      ((G.rpart er (decide (t = G.m σ er))).2 = true → Y ≠ []) := by
  unfold rpart
  by_cases h0 : t = G.m σ er
  · refine ⟨[], ?_, by simp [h0]⟩
    simp only [h0, decide_true, if_true, List.append_nil]
    rw [List.take_of_length_le (by simp [m])]
    rfl
  · simp only [h0, decide_false, Bool.false_eq_true, if_false]
    obtain ⟨h, rest, hsr⟩ := List.exists_cons_of_ne_nil hne
    have hhd : (G.syms er).headD 0 = h := by simp [hsr]
    rw [hhd]
    by_cases hl : G.isL h = true
    · have h1 := hL _ hl
      have hw : G.word σ er = σ h ++ rest.flatMap σ := by simp [word, hsr]
      refine ⟨(rest.flatMap σ).take (t - 1), ?_, by simp [hl]⟩
      simp only [hl, if_true]
      rw [hw, List.take_append, List.take_of_length_le (by omega), h1]
      simp
    · simp only [hl, Bool.false_eq_true, if_false, List.flatMap_nil, List.nil_append]
      refine ⟨(G.word σ er).take t, rfl, ?_⟩
      intro _
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      constructor
      · omega
      · intro hw
        have : G.m σ er = 0 := by simp [m, hw]
        omega

theorem flagOK_unfold {w : List ℕ} {f0 fr : Bool} (h : G.flagOK w f0 fr = true) :
    G.hasPair w f0 fr = true ∨ G.rule1 w f0 fr = true ∨ G.rule2 w = true ∨
      G.rule3 w f0 fr = true := by
  simp only [flagOK, Bool.or_eq_true] at h
  tauto

theorem hasPair_spec {w : List ℕ} {f0 fr : Bool} (h : G.hasPair w f0 fr = true) :
    ∃ j, j + 1 < G.spath.length ∧ guar' w f0 fr (G.spath.getD j (0, false)) = true ∧
      guar' w f0 fr (G.spath.getD (j + 1) (0, false)) = true := by
  simp only [hasPair, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨j, hj, h1, h2⟩ := h
  exact ⟨j, by omega, h1, h2⟩

/-- **Condition (A), symbolically.** -/
theorem soundA (hc : G.COK) (hy : G.Hyp σ Sig L) (W : List Problem.Fact) (hW : IsW W)
    (hD : ∀ f ∈ W, f ∈ G.RD σ) (hWL : lbl W ∈ L) :
    ∃ j, j + 1 < G.spath.length ∧ G.pfact σ (G.spath.getD j (0, false)) ∈ W ∧
      G.pfact σ (G.spath.getD (j + 1) (0, false)) ∈ W := by
  have hpos : ∀ e < G.E, 0 < G.m σ e := fun e he => m_pos hc.s hy.hNE he
  have hplt : ∀ j, j < G.spath.length → (G.spath.getD j (0, false)).1 < G.E := fun j hj =>
    hc.s.plt _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  have hWne : W ≠ [] := by rintro rfl; exact hy.nil hWL
  have hsyne : ∀ e < G.E, G.syms e ≠ [] := by
    intro e he hnil
    obtain ⟨s, hs, -⟩ := hc.s.ne e he
    rw [hnil] at hs; simp at hs
  rcases G.decomp σ hpos W hWne hW hD with ⟨e, s, n, he, hn, hsn, rfl⟩ |
    ⟨e0, mid, er, s, t, hcons, hE, hs, ht, htm, rfl⟩
  · -- a walk inside one edge
    let full := decide (s = 0 ∧ n = G.m σ e)
    have hw := hc.walks [e] (G.mem_allW hc (by simp) rfl (by simpa using he))
    simp only [walkOK, List.length_singleton, if_true, List.headD_cons, Bool.and_eq_true,
      Bool.or_eq_true] at hw
    have hflag : G.flagOK [e] full full = true := by
      by_cases hf : s = 0 ∧ n = G.m σ e
      · have : full = true := by simp [full, hf]
        rw [this]; exact hw.1
      · have : full = false := by simp only [full, decide_eq_false_iff_not]; exact hf
        rw [this]
        rcases hw.2 with h | h
        · have := m_single hy.hL h
          exfalso; apply hf; omega
        · exact h
    have hinf : lbl (G.seg σ e s n) <:+: [e].flatMap (G.word σ) := by
      rw [lbl_seg _ _ _ _ _ hsn]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
    have hlen : (full = false ∨ full = false) →
        (lbl (G.seg σ e s n)).length < ([e].flatMap (G.word σ)).length := by
      intro hf
      have hf' : ¬ (s = 0 ∧ n = G.m σ e) := by simpa [full] using hf
      rw [lbl_seg _ _ _ _ _ hsn]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_take,
        List.length_drop]
      have : (G.word σ e).length = G.m σ e := rfl
      rw [this]
      omega
    rcases flagOK_unfold hflag with h | h | h | h
    · obtain ⟨j, hj, h1, h2⟩ := hasPair_spec h
      have hfull : full = true := by
        simp only [guar', List.length_singleton, if_true, Bool.and_eq_true] at h1
        exact h1.1.1
      have hf : s = 0 ∧ n = G.m σ e := by simpa [full] using hfull
      obtain ⟨rfl, rfl⟩ := hf
      have hm : ∀ k < G.spath.length, guar' [e] full full (G.spath.getD k (0, false)) = true →
          G.pfact σ (G.spath.getD k (0, false)) ∈ G.seg σ e 0 (G.m σ e) := by
        intro k hk hg
        simp only [guar', List.length_singleton, if_true, Bool.and_eq_true, beq_iff_eq,
          List.headD_cons] at hg
        rw [← rf_eq_seg, ← hg.2]
        exact pfact_mem (hpos _ (hg.2 ▸ he))
      exact ⟨j, hj, hm j (by omega) h1, hm (j + 1) hj h2⟩
    · exact absurd hWL (G.rule1_sound σ hy h hinf hlen)
    · exact absurd hWL (G.rule2_sound σ hy h hinf)
    · have hfull : full = true := by
        simp only [rule3, List.length_singleton, bne_self_eq_false, Bool.false_or,
          Bool.and_eq_true] at h
        exact h.1.1
      have hf : s = 0 ∧ n = G.m σ e := by simpa [full] using hfull
      obtain ⟨rfl, rfl⟩ := hf
      refine absurd hWL (G.rule3_sound σ hy h (X := []) (Y := []) ?_ (by simp [gs]) (by simp [gs]))
      rw [← rf_eq_seg, lbl_rf]
      simp [gs, word]
  · -- a walk along several edges
    set w := e0 :: (mid ++ [er]) with hwdef
    have hwlen : w.length ≠ 1 := by simp [w]
    have hhead : w.headD 0 = e0 := rfl
    have hlast : w.getLastD 0 = er := by
      rw [hwdef, ← List.cons_append, List.getLastD_eq_getLast?, List.getLast?_append]
      simp
    have hinner : (w.drop 1).dropLast = mid := by simp [w]
    have he0 := hE e0 (by simp [w])
    have her := hE er (by simp [w])
    let f0 := decide (s = 0)
    let fr := decide (t = G.m σ er)
    have hw := hc.walks w (G.mem_allW hc (by simp [w]) hcons hE)
    simp only [walkOK, hwlen, if_false, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, Bool.false_and, false_or,
      Bool.not_false, Bool.true_and, hhead, hlast, Bool.false_eq_true, false_or, or_false] at hw
    have hflag : G.flagOK w f0 fr = true := by
      obtain ⟨⟨h11, h12⟩, h21, h22⟩ := hw
      have ns0 : f0 = false → G.single e0 = false := by
        intro hf
        have : s ≠ 0 := by simpa [f0] using hf
        by_contra hsg
        have := m_single hy.hL (by simpa using hsg)
        omega
      have nsr : fr = false → G.single er = false := by
        intro hf
        have : t ≠ G.m σ er := by simpa [fr] using hf
        by_contra hsg
        have := m_single hy.hL (by simpa using hsg)
        omega
      cases hf0 : f0 <;> cases hfr : fr
      · rcases h22 with ((h | h) | h)
        · simp [ns0 hf0] at h
        · simp [nsr hfr] at h
        · exact h
      · rcases h21 with h | h
        · simp [ns0 hf0] at h
        · exact h
      · rcases h12 with h | h
        · simp [nsr hfr] at h
        · exact h
      · exact h11
    have hlbl := G.lbl_caseII (σ := σ) e0 er s t mid hs htm
    have hwf : w.flatMap (G.word σ) = G.word σ e0 ++ mid.flatMap (G.word σ) ++ G.word σ er := by
      simp [w]
    have hinf : lbl (G.seg σ e0 s (G.m σ e0 - s) ++ mid.flatMap (G.rf σ) ++ G.seg σ er 0 t) <:+:
        w.flatMap (G.word σ) := by
      rw [hlbl, hwf]
      refine ⟨(G.word σ e0).take s, (G.word σ er).drop t, ?_⟩
      conv_rhs => rw [← List.take_append_drop s (G.word σ e0), ← List.take_append_drop t (G.word σ er)]
      simp only [List.append_assoc]
    have hlen : (f0 = false ∨ fr = false) →
        (lbl (G.seg σ e0 s (G.m σ e0 - s) ++ mid.flatMap (G.rf σ) ++ G.seg σ er 0 t)).length <
          (w.flatMap (G.word σ)).length := by
      intro hf
      rw [hlbl, hwf]
      simp only [List.length_append, List.length_drop, List.length_take]
      have e1 : (G.word σ e0).length = G.m σ e0 := rfl
      have e2 : (G.word σ er).length = G.m σ er := rfl
      rw [e1, e2]
      rcases hf with hf | hf
      · have : s ≠ 0 := by simpa [f0] using hf
        omega
      · have : t ≠ G.m σ er := by simpa [fr] using hf
        omega
    rcases flagOK_unfold hflag with h | h | h | h
    · obtain ⟨j, hj, h1, h2⟩ := hasPair_spec h
      have hm : ∀ k < G.spath.length, guar' w f0 fr (G.spath.getD k (0, false)) = true →
          G.pfact σ (G.spath.getD k (0, false)) ∈
            G.seg σ e0 s (G.m σ e0 - s) ++ mid.flatMap (G.rf σ) ++ G.seg σ er 0 t := by
        intro k hk hg
        set p := G.spath.getD k (0, false)
        have hp := hplt k hk
        simp only [guar', hwlen, if_false, hinner, hhead, hlast, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq,
          Bool.not_eq_true'] at hg
        simp only [List.mem_append]
        rcases hg with (hg | ⟨hg1, hg2⟩) | ⟨hg1, hg2⟩
        · exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨p.1, hg, pfact_mem (hpos _ hp)⟩))
        · left; left
          rw [mem_seg]
          unfold pfact
          rcases hg2 with hg2 | hg2
          · rw [if_pos hg2, hg1]
            exact ⟨_, by omega, by omega, rfl⟩
          · have : s = 0 := by simpa [f0] using hg2
            split
            · rw [hg1]; exact ⟨_, by omega, by omega, rfl⟩
            · rw [hg1]; exact ⟨0, by omega, by omega, rfl⟩
        · right
          rw [mem_seg]
          unfold pfact
          rcases hg2 with hg2 | hg2
          · rw [if_neg (by simpa using hg2), hg1]
            exact ⟨0, by omega, by omega, rfl⟩
          · have : t = G.m σ er := by simpa [fr] using hg2
            split
            · rw [hg1]; exact ⟨_, by omega, by omega, rfl⟩
            · rw [hg1]; exact ⟨0, by omega, by omega, rfl⟩
      exact ⟨j, hj, hm j (by omega) h1, hm (j + 1) hj h2⟩
    · exact absurd hWL (G.rule1_sound σ hy h hinf hlen)
    · exact absurd hWL (G.rule2_sound σ hy h hinf)
    · obtain ⟨X, hX1, hX2⟩ := G.left_dec (σ := σ) hy.hL e0 s (hsyne e0 he0) hs
      obtain ⟨Y, hY1, hY2⟩ := G.right_dec (σ := σ) hy.hL er t (hsyne er her) ht htm
      refine absurd hWL (G.rule3_sound σ hy h (X := X) (Y := Y) ?_ ?_ ?_)
      · rw [hlbl, hX1, hY1]
        simp only [gs, hwlen, if_false, hhead, hlast, hinner, List.flatMap_append, f0, fr]
        simp only [List.flatMap_assoc, List.append_assoc]
        rfl
      · simpa only [gs, hwlen, if_false, hhead, f0] using hX2
      · simpa only [gs, hwlen, if_false, hlast, fr] using hY2

theorem phiR_eq (hc : G.COK) (hy : G.Hyp σ Sig L) {e j : ℕ} (he : e < G.E) (hj : j < G.m σ e) :
    G.phiR σ (G.rfact σ e j) = G.pfact σ (G.spath.getD (G.phi.getD e 0) (0, false)) := by
  have hpos : ∀ e < G.E, 0 < G.m σ e := fun e he => m_pos hc.s hy.hNE he
  unfold phiR
  split
  · rename_i e' he'
    have h1 := List.find?_some he'
    have h2 := List.mem_of_find?_eq_some he'
    simp only [List.contains_eq_mem, decide_eq_true_eq, mem_rf] at h1
    obtain ⟨j', hj', hjj⟩ := h1
    rw [List.mem_range] at h2
    obtain ⟨rfl, -⟩ := G.rfact_inj σ hc.s.np h2 he hj' hj hjj.symm
    rfl
  · rename_i hnone
    rw [List.find?_eq_none] at hnone
    exfalso
    apply hnone e (List.mem_range.2 he)
    simp only [List.contains_eq_mem, decide_eq_true_eq, mem_rf]
    exact ⟨j, hj, rfl⟩

theorem allPair_spec (hc : G.COK) (hy : G.Hyp σ Sig L) {e : ℕ} (h : G.allPair e = true) :
    ∀ f ∈ G.rf σ e, f ∈ G.spath.map (G.pfact σ) := by
  intro f hf
  rw [mem_rf] at hf
  obtain ⟨j, hj, rfl⟩ := hf
  unfold allPair at h
  split at h
  · rename_i s hs
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨hl, p, hp, rfl⟩ := h
    have hm : G.m σ p.1 = 1 := by simp [m, word, hs, hy.hL s hl]
    have : j = 0 := by omega
    subst this
    refine List.mem_map.2 ⟨p, hp, ?_⟩
    unfold pfact
    split <;> simp [hm]
  · rename_i s1 s2 hs
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hm : G.m σ e = 2 := by simp [m, word, hs, hy.hL s1 h1, hy.hL s2 h2]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact List.mem_map.2 ⟨(e, false), h3, by simp [pfact]⟩
    · exact List.mem_map.2 ⟨(e, true), h4, by simp [pfact, hm]⟩
  · simp at h

theorem spath_getD_mem {k : ℕ} (hk : k < G.spath.length) : G.spath.getD k (0, false) ∈ G.spath := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

/-- **Condition (B), symbolically.** -/
theorem soundB (hc : G.COK) (hy : G.Hyp σ Sig L) (i : ℕ) (hi : i + 1 < G.spath.length) :
    ∃ W, IsW W ∧ (∀ f ∈ W, f ∈ G.RD σ) ∧ lbl W ∈ L ∧ ∀ f ∈ W,
      f = G.pfact σ (G.spath.getD i (0, false)) ∨ f = G.pfact σ (G.spath.getD (i + 1) (0, false)) ∨
      (f ∉ G.spath.map (G.pfact σ) ∧ (G.phiR σ f = G.pfact σ (G.spath.getD i (0, false)) ∨
        G.phiR σ f = G.pfact σ (G.spath.getD (i + 1) (0, false)))) := by
  have hpos : ∀ e < G.E, 0 < G.m σ e := fun e he => m_pos hc.s hy.hNE he
  have him : i < G.mt.length := by rw [hc.mtlen]; omega
  have hm := hc.mts i him
  set P := (G.mt.getD i ([], false)).1 with hPdef
  set sp := (G.mt.getD i ([], false)).2 with hspdef
  simp only [matchOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_eq_mem,
    List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨hne, hcons⟩, hE⟩, hknown⟩, hdom⟩ := hm
  -- the facts of the edges of `P` are dominated
  have hdomf : ∀ f ∈ P.flatMap (G.rf σ),
      f = G.pfact σ (G.spath.getD i (0, false)) ∨ f = G.pfact σ (G.spath.getD (i + 1) (0, false)) ∨
      (f ∉ G.spath.map (G.pfact σ) ∧ (G.phiR σ f = G.pfact σ (G.spath.getD i (0, false)) ∨
        G.phiR σ f = G.pfact σ (G.spath.getD (i + 1) (0, false)))) := by
    intro f hf
    obtain ⟨e, heP, hfe⟩ := List.mem_flatMap.1 hf
    have he := hE e heP
    obtain ⟨j, hj, rfl⟩ := (mem_rf _ _).1 hfe
    obtain ⟨hk, hph⟩ := hdom e heP
    by_cases hfp : G.rfact σ e j ∈ G.spath.map (G.pfact σ)
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hfp
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hp
      have hpm := pfact_mem (G := G) (σ := σ) (hpos _ (hc.s.plt _ hp))
      rw [hpe, mem_rf] at hpm
      obtain ⟨j', hj', hjj⟩ := hpm
      obtain ⟨hee, -⟩ := G.rfact_inj σ hc.s.np he (hc.s.plt _ hp) hj hj' hjj
      have := hk k hk'
      rw [List.getD_eq_getElem _ _ hk'] at this
      rcases this with (h | h) | h
      · exact absurd hee.symm h
      · subst h; left; rw [← hpe, List.getD_eq_getElem _ _ hk']
      · subst h; right; left; rw [← hpe, List.getD_eq_getElem _ _ hk']
    · right; right
      refine ⟨hfp, ?_⟩
      rcases hph with (h | h) | h
      · exact absurd (allPair_spec hc hy h _ ((mem_rf _ _).2 ⟨j, hj, rfl⟩)) hfp
      · left; rw [phiR_eq hc hy he hj, h]
      · right; rw [phiR_eq hc hy he hj, h]
  have hWD : ∀ f ∈ P.flatMap (G.rf σ), f ∈ G.RD σ := by
    intro f hf
    obtain ⟨e, heP, hfe⟩ := List.mem_flatMap.1 hf
    exact List.mem_flatMap.2 ⟨e, List.mem_range.2 (hE e heP), hfe⟩
  have hWw := G.isW_flatMap σ hpos P hcons hE
  cases hsp : sp
  · rw [hsp] at hknown
    simp only [Bool.false_eq_true, false_or] at hknown
    refine ⟨P.flatMap (G.rf σ), hWw, hWD, ?_, hdomf⟩
    rw [lbl_flatMap_rf, flatMap_word]
    exact hy.known _ hknown
  · obtain ⟨s, t, hst⟩ := hy.spec i hsp
    refine ⟨((P.flatMap (G.rf σ)).drop s).take t, (hWw.drop s).take t,
      fun f hf => hWD f (List.mem_of_mem_drop (List.mem_of_mem_take hf)), ?_,
      fun f hf => hdomf f (List.mem_of_mem_drop (List.mem_of_mem_take hf))⟩
    simp only [lbl, List.map_take, List.map_drop] at hst ⊢
    rw [← lbl, lbl_flatMap_rf]
    exact hst

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem path_eq (hc : G.COK) (hy : G.Hyp σ Sig L) :
    (G.toSG σ).path = G.spath.map (G.pfact σ) := by
  have h1 := m_single hy.hL hc.s.single
  have h2 : G.m σ G.fout = 1 := by unfold m word; rw [hc.s.same]; exact h1
  obtain ⟨c, hcw⟩ := word_single hy.hL hc.s.single
  have hcw' : G.word σ G.fout = [c] := by unfold word; rw [hc.s.same]; exact hcw
  simp only [SG.path, spath, List.map_cons, List.map_append, List.map_nil, toSG, SG.Fin,
    SG.Fout]
  congr 1
  · simp only [pfact, rfact, hcw]
    simp [node, h1]
  · congr 2
    simp only [pfact, rfact, hcw, hcw']
    simp [node, h2]

/-- **Soundness of the checker**: a symbolic gadget that passes the check expands, under any
interpretation satisfying the hypotheses, into a valid gadget. -/
theorem valid (hch : G.check = true) (hy : G.Hyp σ Sig L) : (G.toSG σ).Valid Sig L := by
  have hc := G.check_spec hch
  have hpos : ∀ e < G.E, 0 < G.m σ e := fun e he => m_pos hc.s hy.hNE he
  have hpe := path_eq hc hy
  have hFin : (G.toSG σ).Fin = G.pfact σ (G.fin, false) := by
    have := congrArg List.head? hpe
    simpa [SG.path, spath] using this
  have hFout : (G.toSG σ).Fout = G.pfact σ (G.fout, false) := by
    have := congrArg List.getLast? hpe
    simp only [SG.path, spath, List.map_cons, List.map_append, List.map_nil] at this
    rw [← List.cons_append, ← List.cons_append, List.getLast?_append, List.getLast?_append] at this
    simpa using this
  have hspec := hc.s.spec
  simp only [special, List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
    List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hspec
  have hplt := hc.s.plt
  have hmem : ∀ p ∈ G.spath, G.pfact σ p ∈ G.RD σ := fun p hp =>
    List.mem_flatMap.2 ⟨p.1, List.mem_range.2 (hplt p hp), pfact_mem (hpos _ (hplt p hp))⟩
  have hpgetD : ∀ k, k < G.spath.length →
      (G.toSG σ).path.getD k default = G.pfact σ (G.spath.getD k (0, false)) := by
    intro k hk
    rw [hpe, List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
    simp
  have hplen : (G.toSG σ).path.length = G.spath.length := by rw [hpe]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [toSG]; omega
  · rw [hFin]; exact hmem _ (by simp [spath])
  · rw [hFout]; exact hmem _ (by simp [spath])
  · intro f hf hf1 hf2
    obtain ⟨e, he, j, hj, rfl⟩ := (mem_RD _ _).1 hf
    have hefin : e ≠ G.fin := by
      rintro rfl
      apply hf1
      rw [hFin]
      have : j = 0 := by have := m_single hy.hL hc.s.single; omega
      subst this; rfl
    have hefout : e ≠ G.fout := by
      rintro rfl
      apply hf2
      rw [hFout]
      have h1 := m_single hy.hL hc.s.single
      have : j = 0 := by
        have : G.m σ G.fout = 1 := by unfold m word; rw [hc.s.same]; exact h1
        omega
      subst this; rfl
    obtain ⟨hd, hs1, hs2⟩ := hc.s.pre e he hefin hefout
    simp only [special, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      or_false] at hd
    simp only [toSG, rfact]
    have hhead : G.node σ e (j + 1) % 2 = 1 ∨ G.node σ e (j + 1) = 2 * G.dst e := by
      by_cases hj1 : j + 1 < G.m σ e
      · left; rw [node_int _ _ _ _ (by omega) hj1]; omega
      · right; rw [show j + 1 = G.m σ e by omega, node_m _ _ _ (by omega)]
    have htail : G.node σ e j % 2 = 1 ∨ G.node σ e j = 2 * G.src e := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · right; exact node_zero _ _ _
      · left; rw [node_int _ _ _ _ hj0 hj]; omega
    omega
  · intro f hf
    have hf' : f ∈ G.RD σ := hf
    have := le_foldr_max (List.mem_map_of_mem (f := fun f : Problem.Fact => max f.1 f.2.2) hf')
    have h1 := le_max_left f.1 f.2.2
    have h2 := le_max_right f.1 f.2.2
    simp only [toSG, bnd]
    omega
  · intro f hf
    obtain ⟨e, he, j, hj, rfl⟩ := (mem_RD _ _).1 hf
    simp only [toSG, rfact]
    rw [List.getD_eq_getElem _ _ hj]
    have hmem := List.getElem_mem (l := G.word σ e) hj
    obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 hmem
    exact hy.sig s _ hs
  · simp only [toSG, List.length_map]; exact hc.s.even
  · rw [hpe]
    have hnd := hc.s.pnd
    refine (List.Nodup.of_map _ hnd).map_on ?_
    intro p hp q hq hpq
    have hp' := pfact_mem (G := G) (σ := σ) (hpos _ (hplt p hp))
    have hq' := pfact_mem (G := G) (σ := σ) (hpos _ (hplt q hq))
    rw [mem_rf] at hp' hq'
    obtain ⟨j, hj, hjp⟩ := hp'
    obtain ⟨j', hj', hjq⟩ := hq'
    rw [hjp, hjq] at hpq
    obtain ⟨he, -⟩ := G.rfact_inj σ hc.s.np (hplt p hp) (hplt q hq) hj hj' hpq
    exact List.inj_on_of_nodup_map hnd hp hq he
  · intro f hf
    simp only [toSG, List.mem_map] at hf
    obtain ⟨p, hp, rfl⟩ := hf
    exact hmem p (by simp [spath, hp])
  · intro W hW hWD hWL
    obtain ⟨j, hj, h1, h2⟩ := G.soundA hc hy W hW hWD hWL
    exact ⟨j, by omega, by rw [hpgetD j (by omega)]; exact h1, by rw [hpgetD (j + 1) hj]; exact h2⟩
  · intro i hi
    rw [hplen] at hi
    obtain ⟨W, h1, h2, h3, h4⟩ := G.soundB hc hy i hi
    refine ⟨W, h1, h2, h3, fun f hf => ?_⟩
    rw [hpgetD i (by omega), hpgetD (i + 1) hi, hpe]
    exact h4 f hf

end MG

end Res
