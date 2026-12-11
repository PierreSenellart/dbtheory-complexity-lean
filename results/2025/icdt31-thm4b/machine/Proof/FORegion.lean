import Proof.TokFacts

/-!
# Slices: starts and indices
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

/-- `p` is the first position of a slice. -/
def SStart (M : Ordered.Structure tokLang) (p : M) : Prop :=
  (∃ q : M, p.val = q.val + 1 ∧ (TokAt M .eL q ∨ TokAt M .eSl q)) ∧
    ∃ s : M, TokAt M .eS s ∧ p < s

/-- `p'` is the slice start following `p`. -/
def NextS (M : Ordered.Structure tokLang) (p p' : M) : Prop :=
  SStart M p ∧ SStart M p' ∧ p < p' ∧ ∀ q : M, p < q → q < p' → ¬ SStart M q

/-- `p` is the start of the slice of index `o`. -/
def SliceIdx (M : Ordered.Structure tokLang) (p o : M) : Prop :=
  ∃ p₀ z : M, SStart M p₀ ∧ (∃ q : M, p₀.val = q.val + 1 ∧ TokAt M .eL q) ∧ z.val = 0 ∧
    Relation.ReflTransGen (fun x y : Fin 2 → M => NextS M (x 0) (y 0) ∧ (y 1).val = (x 1).val + 1)
      ![p₀, z] ![p, o]

namespace FO

variable {α : Type}

theorem def_sStart (a : α) : Def tokLang α fun M v => SStart M (v a) :=
  (((def_succ none (some a)).and ((def_tok .eL none).or (def_tok .eSl none))).ex.and
    ((def_tok .eS none).and (Def.lt (some a) none)).ex).congr fun M v => Iff.rfl

theorem def_nextS (a b : α) : Def tokLang α fun M v => NextS M (v a) (v b) :=
  ((def_sStart a).and ((def_sStart b).and ((Def.lt a b).and
    ((Def.lt (some a) none).imp ((Def.lt none (some b)).imp (def_sStart none).not)).all))).congr
    fun M v => Iff.rfl

theorem def_sliceIdx (a b : α) : Def tokLang α fun M v => SliceIdx M (v a) (v b) := by
  have hstep : Def tokLang ((α ⊕ Fin 2) ⊕ Fin (2 * 2)) fun M v =>
      NextS M ((TC.left (fun i => v (.inr i))) 0) ((TC.right (fun i => v (.inr i))) 0) ∧
      ((TC.right (fun i => v (.inr i))) 1).val = ((TC.left (fun i => v (.inr i))) 1).val + 1 :=
    (def_nextS _ _).and (def_succ _ _)
  have htc := Def.tc (hstep.congr fun M v => by
      simp only [TC.left, TC.right]; exact Iff.rfl) (k := 2)
    ![Sum.inr 0, Sum.inr 1] ![Sum.inl a, Sum.inl b]
  have inner : Def tokLang (α ⊕ Fin 2) fun M v =>
      SStart M (v (.inr 0)) ∧ (∃ q : M, (v (.inr 0)).val = q.val + 1 ∧ TokAt M .eL q) ∧
      (v (.inr 1)).val = 0 ∧ Relation.ReflTransGen
        (fun x y : Fin 2 → M => NextS M (x 0) (y 0) ∧ (y 1).val = (x 1).val + 1)
        ![v (.inr 0), v (.inr 1)] ![v (.inl a), v (.inl b)] := by
    refine ((def_sStart (Sum.inr 0)).and (((def_succ none (some (Sum.inr 0))).and
      (def_tok .eL none)).ex.and ((Def.isZero (Sum.inr 1)).and htc))).congr fun M v => ?_
    have e1 : (v ∘ ![Sum.inr 0, Sum.inr 1]) = ![v (.inr 0), v (.inr 1)] := by
      funext j; fin_cases j <;> rfl
    have e2 : (v ∘ ![Sum.inl a, Sum.inl b]) = ![v (.inl a), v (.inl b)] := by
      funext j; fin_cases j <;> rfl
    rw [e1, e2]
    have e3 : (fun xs ys : Fin 2 → M =>
        NextS M (Sum.elim v (TC.pair xs ys) (Sum.inr (Fin.cast TC.left._proof_1 (Fin.castAdd 2 0))))
          (Sum.elim v (TC.pair xs ys) (Sum.inr (Fin.cast TC.left._proof_1 (Fin.natAdd 2 0)))) ∧
        (Sum.elim v (TC.pair xs ys) (Sum.inr (Fin.cast TC.left._proof_1 (Fin.natAdd 2 1)))).val =
          (Sum.elim v (TC.pair xs ys) (Sum.inr (Fin.cast TC.left._proof_1 (Fin.castAdd 2 1)))).val + 1) =
        fun x y => NextS M (x 0) (y 0) ∧ (y 1).val = (x 1).val + 1 := by
      funext xs ys
      simp only [TC.pair, Sum.elim_inr, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left, Fin.append_right]
    rw [e3]
    exact Iff.rfl
  refine inner.exs.congr fun M v => ?_
  simp only [SliceIdx, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨xs, h⟩; exact ⟨xs 0, xs 1, h⟩
  · rintro ⟨p₀, z, h⟩; exact ⟨![p₀, z], h⟩

end FO

/-! ### Correctness on the token structures of instances -/

/-- The slices, as blocks of tokens. -/
noncomputable def sBlocks (i : Instance) : List (List Tok) := i.db.slices.map sliceBody

/-- The position of the slice `t`. -/
noncomputable def sStart (i : Instance) (t : ℕ) : ℕ := posL i + 1 + bstart (sBlocks i) t

theorem partB_eq (i : Instance) : partB i = sepJoin (sBlocks i) Tok.eSl := rfl

theorem length_sBlocks (i : Instance) : (sBlocks i).length = i.db.slices.length := by
  simp [sBlocks]

theorem posS_eq (i : Instance) : posS i = sStart i i.db.slices.length := by
  simp [posS, sStart, partB_eq, length_sepJoin, length_sBlocks]

theorem eSl_notMem (i : Instance) : ∀ b ∈ sBlocks i, Tok.eSl ∉ b := by
  intro b hb h
  simp only [sBlocks, List.mem_map] at hb
  obtain ⟨S, -, rfl⟩ := hb
  rcases mem_sliceBody h with h | h | ⟨x, h⟩ <;> cases h

theorem toks_eSl (i : Instance) (q : ℕ) : (toks i)[q]? = some Tok.eSl ↔
    ∃ t, ∃ ht : t < (sBlocks i).length, q = sStart i t + (sBlocks i)[t].length := by
  rw [toks_B_only i (.inl rfl)]
  constructor
  · rintro ⟨q', rfl, h⟩
    rw [partB_eq, sep_iff _ _ (eSl_notMem i)] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨t, ht, by simp [sStart]; omega⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨bstart (sBlocks i) t + (sBlocks i)[t].length, by simp [sStart]; omega, ?_⟩
    rw [partB_eq, sep_iff _ _ (eSl_notMem i)]
    exact ⟨t, ht, rfl⟩

variable {M : Ordered.Structure tokLang} {i : Instance}

theorem posT_lt_size (hM : RepW M (toks i)) : posT i < M.size := by
  have := hM.1; rw [length_toks] at this; omega

theorem posS_lt_size (hM : RepW M (toks i)) : posS i < M.size := by
  have := posT_lt_size hM; simp [posT] at this; omega

theorem sStart_iff (hM : RepW M (toks i)) (p : M) :
    SStart M p ↔ ∃ t < i.db.slices.length, p.val = sStart i t := by
  have hS := posS_lt_size hM
  simp only [SStart, hM.2, toks_eL, toks_eS, toks_eSl]
  constructor
  · rintro ⟨⟨q, hq, h | ⟨t, ht, h⟩⟩, s, hs, hps⟩
    · rw [Fin.lt_def, hs, posS_eq] at hps
      refine ⟨0, ?_, by simp [sStart]; omega⟩
      by_contra h0
      have : i.db.slices.length = 0 := by omega
      rw [this] at hps; simp [sStart] at hps; omega
    · refine ⟨t + 1, ?_, ?_⟩
      · rw [Fin.lt_def, hs, posS_eq] at hps
        rw [length_sBlocks] at ht
        have e := bstart_succ (sBlocks i) (t := t) (by rw [length_sBlocks]; exact ht)
        simp only [sStart] at hps h
        by_contra hc
        have := bstart_mono (sBlocks i) (show i.db.slices.length ≤ t + 1 by omega)
        omega
      · have e := bstart_succ (sBlocks i) ht
        simp only [sStart] at h ⊢; omega
  · rintro ⟨t, ht, hp⟩
    have hlt : sStart i t < sStart i i.db.slices.length := by
      simp only [sStart]
      have := bstart_lt_of_lt (sBlocks i) ht (by rw [length_sBlocks])
      omega
    refine ⟨?_, ⟨posS i, hS⟩, by simp [posS_eq], ?_⟩
    swap
    · show p.val < posS i
      rw [posS_eq]; omega
    cases t with
    | zero =>
      exact ⟨⟨posL i, by simp [posS] at hS; omega⟩, by simp [sStart] at hp; simp; omega,
        .inl rfl⟩
    | succ t =>
      have ht' : t < (sBlocks i).length := by rw [length_sBlocks]; omega
      have e := bstart_succ (sBlocks i) ht'
      refine ⟨⟨sStart i t + (sBlocks i)[t].length, by simp [sStart] at hlt hp ⊢; omega⟩,
        by simp [sStart] at hp ⊢; omega, .inr ⟨t, ht', rfl⟩⟩

theorem nextS_iff (hM : RepW M (toks i)) (p p' : M) :
    NextS M p p' ↔ ∃ t, t + 1 < i.db.slices.length ∧ p.val = sStart i t ∧
      p'.val = sStart i (t + 1) := by
  have hmono : ∀ t u, t ≤ i.db.slices.length → u ≤ i.db.slices.length →
      (sStart i t < sStart i u ↔ t < u) := fun t u ht hu => by
    simp only [sStart]
    have := bstart_lt_iff (sBlocks i) (t := t) (u := u) (by rwa [length_sBlocks])
      (by rwa [length_sBlocks])
    omega
  simp only [NextS, sStart_iff hM]
  constructor
  · rintro ⟨⟨t, ht, hp⟩, ⟨u, hu, hp'⟩, hlt, hno⟩
    rw [Fin.lt_def, hp, hp'] at hlt
    have htu := (hmono t u ht.le hu.le).1 hlt
    refine ⟨t, by omega, hp, ?_⟩
    by_contra hne
    have hu' : t + 1 < u := by
      rcases Nat.lt_or_ge (t + 1) u with h | h
      · exact h
      · exfalso; apply hne; rw [hp']; congr 1; omega
    have h1 := (hmono t (t + 1) ht.le (by omega)).2 (by omega)
    have h2 := (hmono (t + 1) u (by omega) hu.le).2 hu'
    have hlt' : sStart i (t + 1) < M.size := by
      have := p'.isLt; omega
    exact hno ⟨_, hlt'⟩ (by rw [Fin.lt_def, hp]; exact h1) (by rw [Fin.lt_def, hp']; exact h2)
      ⟨t + 1, hu.trans' (by omega), rfl⟩
  · rintro ⟨t, ht, hp, hp'⟩
    refine ⟨⟨t, by omega, hp⟩, ⟨t + 1, ht, hp'⟩, ?_, ?_⟩
    · rw [Fin.lt_def, hp, hp']; exact (hmono _ _ (by omega) (by omega)).2 (by omega)
    · rintro q hq1 hq2 ⟨u, hu, hq⟩
      rw [Fin.lt_def, hp, hq] at hq1
      rw [Fin.lt_def, hp', hq] at hq2
      have := (hmono _ _ (by omega) hu.le).1 hq1
      have := (hmono _ _ hu.le (by omega)).1 hq2
      omega

theorem sStart_inj {t u : ℕ} (ht : t ≤ i.db.slices.length) (hu : u ≤ i.db.slices.length)
    (h : sStart i t = sStart i u) : t = u :=
  bstart_inj (sBlocks i) (by rwa [length_sBlocks]) (by rwa [length_sBlocks])
    (by simp only [sStart] at h; omega)

theorem sStart_le_posS {t : ℕ} (ht : t ≤ i.db.slices.length) : sStart i t ≤ posS i := by
  rw [posS_eq]; simp only [sStart]
  have := bstart_mono (sBlocks i) ht; omega

theorem slices_le_partB (i : Instance) : i.db.slices.length ≤ (partB i).length := by
  rw [partB_eq, length_sepJoin, ← length_sBlocks]
  have : ∀ bs : List (List Tok), bs.length ≤ bstart bs bs.length := by
    intro bs; induction bs with
    | nil => simp
    | cons b bs ih => rw [List.length_cons, bstart_cons_succ]; omega
  exact this _

theorem sliceIdx_iff (hM : RepW M (toks i)) (p o : M) :
    SliceIdx M p o ↔ o.val < i.db.slices.length ∧ p.val = sStart i o.val := by
  have hS := posS_lt_size hM
  have hns : i.db.slices.length < M.size := by
    have := slices_le_partB i; simp [posS] at hS; omega
  constructor
  · rintro ⟨p₀, z, hp₀, ⟨q, hq, hqL⟩, hz, hpath⟩
    rw [hM.2, toks_eL] at hqL
    obtain ⟨t, ht, hpt⟩ := (sStart_iff hM p₀).1 hp₀
    have ht0 : t = 0 := sStart_inj ht.le (Nat.zero_le _) (by simp [sStart] at hpt ⊢; omega)
    subst ht0
    have key : ∀ x : Fin 2 → M, Relation.ReflTransGen
        (fun x y : Fin 2 → M => NextS M (x 0) (y 0) ∧ (y 1).val = (x 1).val + 1) ![p₀, z] x →
        (x 1).val < i.db.slices.length ∧ (x 0).val = sStart i (x 1).val := by
      intro x hx
      induction hx with
      | refl => simpa [hz] using ⟨ht, hpt⟩
      | tail _ hxy ih =>
        obtain ⟨hn, hy⟩ := hxy
        obtain ⟨u, hu, h1, h2⟩ := (nextS_iff hM _ _).1 hn
        have := sStart_inj (t := u) (by omega) ih.1.le (by rw [← h1, ih.2])
        exact ⟨by omega, by rw [h2, hy, this]⟩
    simpa using key _ hpath
  · rintro ⟨ho, hp⟩
    have hp₀ : posL i + 1 < M.size := by simp [posS] at hS; omega
    refine ⟨⟨posL i + 1, hp₀⟩, ⟨0, by omega⟩, (sStart_iff hM _).2 ⟨0, by omega, by simp [sStart]⟩,
      ⟨⟨posL i, by omega⟩, rfl, by rw [hM.2, toks_eL]⟩, rfl, ?_⟩
    have key : ∀ n (hn : n ≤ o.val), Relation.ReflTransGen
        (fun x y : Fin 2 → M => NextS M (x 0) (y 0) ∧ (y 1).val = (x 1).val + 1)
        ![⟨posL i + 1, hp₀⟩, ⟨0, by omega⟩]
        ![⟨sStart i n, by have := sStart_le_posS (i := i) (t := n) (by omega); omega⟩,
          ⟨n, by omega⟩] := by
      intro n hn
      induction n with
      | zero =>
        have : (⟨sStart i 0, by have := sStart_le_posS (i := i) (t := 0) (by omega); omega⟩ : M)
            = ⟨posL i + 1, hp₀⟩ := Fin.ext (by simp [sStart])
        rw [this]
      | succ n ih =>
        refine (ih (by omega)).tail ⟨(nextS_iff hM _ _).2 ⟨n, by omega, rfl, rfl⟩, rfl⟩
    have := key o.val le_rfl
    have e : (![p, o] : Fin 2 → M) = ![⟨sStart i o.val, by omega⟩, ⟨o.val, o.isLt⟩] := by
      funext j; fin_cases j
      · exact Fin.ext hp
      · rfl
    rw [e]; exact this

end Proof
