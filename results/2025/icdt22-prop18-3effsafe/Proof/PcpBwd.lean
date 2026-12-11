import Proof.PcpFwd

/-!
# From a match to a database satisfying `Ψ`
-/

open Problem FirstOrder Language DescriptiveComplexity DescriptiveComplexity.Pcp

namespace Proof

theorem forall₂_word {A : Type} [Language.pcp.Structure A] [Finite A] (hwf : IsWF A)
    (W : A → A → A → Prop) (hfun : ∀ d p c c', W d p c → W d p c' → c = c') :
    ∀ {ds : List A} {ws : List (List A)}, List.Forall₂ (IsWord W) ds ws → ws = ds.map (word W)
  | [], [], _ => rfl
  | _ :: _, _ :: _, List.Forall₂.cons h t => by
    rw [List.map_cons, ← isWord_unique W hwf hfun h, ← forall₂_word hwf W hfun t]

/-- The data of the backward direction. -/
structure Bwd (A : Type) [Language.pcp.Structure A] where
  vl : A → ℕ
  inj : Function.Injective vl
  wf : IsWF A
  ds : List A
  ne : ds ≠ []
  dom : ∀ d ∈ ds, DomG d
  flat : (ds.map (word UAt)).flatten = (ds.map (word VAt)).flatten

namespace Bwd

variable {A : Type} [Language.pcp.Structure A] [Finite A] [Nonempty A] (b : Bwd A)

/-- The number of occurrences. -/
def k : ℕ := b.ds.length
/-- The occurrences. -/
def os : List ℕ := List.range b.k
/-- The domino of an occurrence. -/
noncomputable def dm (i : ℕ) : A := b.ds.getD i (Classical.arbitrary A)

theorem ds_eq : b.ds = b.os.map b.dm := by
  apply List.ext_getElem
  · simp [os, k]
  · intro n h1 h2
    simp [os, dm, List.getElem?_eq_getElem h1]

theorem k_pos : 0 < b.k := List.length_pos_iff.mpr b.ne

/-- The top positions. -/
noncomputable abbrev TP := TPof (pos UAt) b.os b.dm
/-- The bottom positions. -/
noncomputable abbrev BP := TPof (pos VAt) b.os b.dm

theorem flatTP : (b.TP).map (fun x => lett UAt (b.dm x.1) x.2) =
    (b.BP).map (fun x => lett VAt (b.dm x.1) x.2) := by
  have hw : ∀ W : A → A → A → Prop, word W = fun a => (pos W a).map (lett W a) := fun W => rfl
  have := b.flat
  rw [b.ds_eq, hw, hw, flatten_TPof, flatten_TPof] at this
  exact this

theorem len_eq : b.TP.length = b.BP.length := by
  have := congrArg List.length b.flatTP
  simpa using this

theorem mem_TP (x : ℕ × A) : x ∈ b.TP ↔ x.1 < b.k ∧ ∃ y, UAt (b.dm x.1) x.2 y := by
  rw [mem_TPof, (pos_spec UAt b.wf _).2]; simp [os]

theorem mem_BP (x : ℕ × A) : x ∈ b.BP ↔ x.1 < b.k ∧ ∃ y, VAt (b.dm x.1) x.2 y := by
  rw [mem_TPof, (pos_spec VAt b.wf _).2]; simp [os]

/-! ### The database -/

/-- The domain. -/
noncomputable def ADf : Finset ℕ :=
  haveI := Fintype.ofFinite A
  Finset.range (b.k + 6) ∪ Finset.univ.image b.vl

theorem mem_ADf (x : ℕ) : x ∈ b.ADf ↔ x < b.k + 6 ∨ ∃ a, x = b.vl a := by
  simp [ADf, eq_comm]

theorem vl_mem (a : A) : b.vl a ∈ b.ADf := (b.mem_ADf _).mpr (Or.inr ⟨a, rfl⟩)

theorem small_mem {x : ℕ} (h : x < b.k + 6) : x ∈ b.ADf := (b.mem_ADf _).mpr (Or.inl h)

/-- The database. -/
noncomputable def DB (l : List (List ℕ)) : List (Finset (List ℕ)) :=
  [(base :: l).toFinset,
   (b.os.map fun i => [i, b.vl (b.dm i)]).toFinset,
   ((Finset.range b.k ×ˢ Finset.range b.k).filter (fun p => p.1 < p.2)).image (fun p => [p.1, p.2]),
   ((b.TP.zip b.BP).map fun xy => [xy.1.1, b.vl xy.1.2, xy.2.1, b.vl xy.2.2]).toFinset,
   b.ADf.image (fun x => [x])]

variable (l : List (List ℕ)) (hl : ∀ t, t ∈ l ↔ t ∈ LitSet b.vl)
include hl

theorem mD0 (t : List ℕ) : t ∈ dbRel (b.DB l) 0 ↔ t ∈ LitB b.vl := by
  simp only [dbRel, DB, List.getD_cons_zero, Finset.mem_coe, List.mem_toFinset, List.mem_cons, hl,
    LitB, Set.mem_ofPred_eq]
  tauto

omit hl in
theorem mD1 (o d : ℕ) : [o, d] ∈ dbRel (b.DB l) 1 ↔ o < b.k ∧ d = b.vl (b.dm o) := by
  simp only [dbRel, DB, List.getD_cons_succ, List.getD_cons_zero, Finset.mem_coe, List.mem_toFinset,
    List.mem_map, os, List.mem_range, List.cons.injEq, and_true]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨hi, rfl⟩
  · rintro ⟨hi, rfl⟩; exact ⟨o, hi, rfl, rfl⟩

omit hl in
theorem mD2 (o o' : ℕ) : [o, o'] ∈ dbRel (b.DB l) 2 ↔ o < b.k ∧ o' < b.k ∧ o < o' := by
  simp only [dbRel, DB, List.getD_cons_succ, List.getD_cons_zero, Finset.mem_coe, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.cons.injEq, and_true]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, rfl, rfl⟩; exact ⟨hi, hj, hij⟩
  · rintro ⟨hi, hj, hij⟩; exact ⟨(o, o'), ⟨⟨hi, hj⟩, hij⟩, rfl, rfl⟩

omit hl in
theorem mD3 (o p o' p' : ℕ) : [o, p, o', p'] ∈ dbRel (b.DB l) 3 ↔
    ∃ n, ∃ h : n < b.TP.length, ∃ h' : n < b.BP.length, o = b.TP[n].1 ∧ p = b.vl b.TP[n].2 ∧
      o' = b.BP[n].1 ∧ p' = b.vl b.BP[n].2 := by
  simp only [dbRel, DB, List.getD_cons_succ, List.getD_cons_zero, Finset.mem_coe, List.mem_toFinset,
    List.mem_map, List.cons.injEq, and_true]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h1, h2, h3, h4⟩
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hxy
    simp only [List.length_zip, List.getElem_zip, Prod.mk.injEq] at hn e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨n, by omega, by omega, h1.symm, h2.symm, h3.symm, h4.symm⟩
  · rintro ⟨n, h, h', rfl, rfl, rfl, rfl⟩
    refine ⟨(b.TP[n], b.BP[n]), List.mem_iff_getElem.mpr ⟨n, by simp; omega, by simp⟩, rfl, rfl,
      rfl, rfl⟩

omit hl in
theorem mD4 (x : ℕ) : [x] ∈ dbRel (b.DB l) 4 ↔ x ∈ b.ADf := by
  simp [dbRel, DB]

omit hl in
theorem AD_eq : AD (dbRel (b.DB l)) 4 = {x | x ∈ b.ADf} := by
  ext x; exact b.mD4 l x

theorem isDB : IsDB S0 (b.DB l) := by
  refine ⟨rfl, ?_⟩
  intro r m T hS hD t ht
  match r, hS, hD with
  | 0, hS, hD =>
    simp only [S0, List.getElem?_cons_zero, Option.some.injEq] at hS
    simp only [DB, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hS hD
    simp only [List.mem_toFinset, List.mem_cons] at ht
    rcases ht with rfl | ht
    · rfl
    · exact litB_length b.vl t (Or.inl ((hl t).mp ht))
  | 1, hS, hD =>
    simp only [S0, DB] at hS hD
    cases hS; cases hD
    simp only [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨_, _, rfl⟩ := ht; rfl
  | 2, hS, hD =>
    simp only [S0, DB] at hS hD
    cases hS; cases hD
    simp only [Finset.mem_image] at ht
    obtain ⟨_, _, rfl⟩ := ht; rfl
  | 3, hS, hD =>
    simp only [S0, DB] at hS hD
    cases hS; cases hD
    simp only [List.mem_toFinset, List.mem_map] at ht
    obtain ⟨_, _, rfl⟩ := ht; rfl
  | 4, hS, hD =>
    simp only [S0, DB] at hS hD
    cases hS; cases hD
    simp only [Finset.mem_image] at ht
    obtain ⟨_, _, rfl⟩ := ht; rfl
  | r + 5, hS, _ => simp [S0] at hS

theorem le_iff (a c : A) : [4, b.vl a, b.vl c, 0] ∈ dbRel (b.DB l) 0 ↔ Ord a c := by
  rw [b.mD0 l hl, mem_lit4]
  constructor
  · rintro ⟨a', c', h, e1, e2, -⟩; rwa [b.inj e1, b.inj e2]
  · intro h; exact ⟨a, c, h, rfl, rfl, rfl⟩

/-- The order of occurrences. -/
def R' (i j : ℕ) : Prop := i < b.k ∧ j < b.k ∧ i < j

theorem lex_iff (o q : ℕ) (p r : A) :
    LexV (dbRel (b.DB l)) o (b.vl p) q (b.vl r) ↔ LexP b.R' (o, p) (q, r) := by
  simp only [LexV, LexP, b.le_iff l hl, OrdLt, b.inj.eq_iff, b.mD2 l, R']

omit hl in
theorem pw_TP : b.TP.Pairwise (LexP b.R') :=
  pairwise_TPof _ _ _ _ ((List.pairwise_lt_range (n := b.k)).imp_of_mem
    (fun ha hb h => ⟨List.mem_range.mp ha, List.mem_range.mp hb, h⟩))
    (fun a => (pos_spec UAt b.wf a).1)

omit hl in
theorem pw_BP : b.BP.Pairwise (LexP b.R') :=
  pairwise_TPof _ _ _ _ ((List.pairwise_lt_range (n := b.k)).imp_of_mem
    (fun ha hb h => ⟨List.mem_range.mp ha, List.mem_range.mp hb, h⟩))
    (fun a => (pos_spec VAt b.wf a).1)

omit hl in
theorem asym (x y : ℕ × A) (h1 : LexP b.R' x y) (h2 : LexP b.R' y x) : False :=
  lexP_asym b.wf b.R' Set.univ (fun _ _ _ _ h h' => by simp only [R'] at h h'; omega) x y trivial
    trivial h1 h2

theorem tpv_inv {o p : ℕ} (h : TPv (dbRel (b.DB l)) {x | x ∈ b.ADf} o p) :
    ∃ p₀, p = b.vl p₀ ∧ (o, p₀) ∈ b.TP := by
  obtain ⟨d, -, c, -, h1, h2⟩ := h
  rw [b.mD1] at h1
  obtain ⟨ho, rfl⟩ := h1
  rw [b.mD0 l hl, mem_lit2] at h2
  obtain ⟨d', p', c', hu, e1, rfl, rfl⟩ := h2
  rw [← b.inj e1] at hu
  exact ⟨p', rfl, (b.mem_TP _).mpr ⟨ho, c', hu⟩⟩

theorem bpv_inv {o p : ℕ} (h : BPv (dbRel (b.DB l)) {x | x ∈ b.ADf} o p) :
    ∃ p₀, p = b.vl p₀ ∧ (o, p₀) ∈ b.BP := by
  obtain ⟨d, -, c, -, h1, h2⟩ := h
  rw [b.mD1] at h1
  obtain ⟨ho, rfl⟩ := h1
  rw [b.mD0 l hl, mem_lit3] at h2
  obtain ⟨d', p', c', hu, e1, rfl, rfl⟩ := h2
  rw [← b.inj e1] at hu
  exact ⟨p', rfl, (b.mem_BP _).mpr ⟨ho, c', hu⟩⟩

theorem tpv_of {x : ℕ × A} (hx : x ∈ b.TP) : TPv (dbRel (b.DB l)) {x | x ∈ b.ADf} x.1 (b.vl x.2) := by
  obtain ⟨ho, c, hc⟩ := (b.mem_TP x).mp hx
  refine ⟨_, b.vl_mem (b.dm x.1), _, b.vl_mem c, (b.mD1 l _ _).mpr ⟨ho, rfl⟩, ?_⟩
  rw [b.mD0 l hl, mem_lit2]
  exact ⟨_, _, _, hc, rfl, rfl, rfl⟩

theorem bpv_of {x : ℕ × A} (hx : x ∈ b.BP) : BPv (dbRel (b.DB l)) {x | x ∈ b.ADf} x.1 (b.vl x.2) := by
  obtain ⟨ho, c, hc⟩ := (b.mem_BP x).mp hx
  refine ⟨_, b.vl_mem (b.dm x.1), _, b.vl_mem c, (b.mD1 l _ _).mpr ⟨ho, rfl⟩, ?_⟩
  rw [b.mD0 l hl, mem_lit3]
  exact ⟨_, _, _, hc, rfl, rfl, rfl⟩

omit hl in
theorem TP_k {x : ℕ × A} (hx : x ∈ b.TP) : x.1 ∈ b.ADf :=
  b.small_mem (by have := ((b.mem_TP x).mp hx).1; omega)

omit hl in
theorem BP_k {x : ℕ × A} (hx : x ∈ b.BP) : x.1 ∈ b.ADf :=
  b.small_mem (by have := ((b.mem_BP x).mp hx).1; omega)

theorem good : Good (dbRel (b.DB l)) {x | x ∈ b.ADf} := by
  have hwf := b.wf
  have m0 := b.mD0 l hl
  have m1 := b.mD1 l
  have m2 := b.mD2 l
  have m3 := b.mD3 l
  refine
    { w1 := ?_, w2 := ?_, w3 := ?_, w4 := ?_, w5 := ?_, w6 := ?_, s1 := ?_, s2 := ?_,
      s3 := ?_, s4 := ?_, s5 := ?_, s6 := ?_, s7 := ?_, m1 := ?_, m2 := ?_, m3 := ?_,
      m4 := ?_, m5 := ?_, m6 := ?_ }
  · intro a _ h
    rw [m0, mem_lit5] at h
    obtain ⟨x, rfl, -⟩ := h
    exact (b.le_iff l hl x x).mpr (hwf.ord_refl x)
  · intro a _ c _ e _ h1 h2
    rw [m0, mem_lit4] at h1 h2
    obtain ⟨x, y, hxy, rfl, rfl, -⟩ := h1
    obtain ⟨y', z, hyz, e1, rfl, -⟩ := h2
    rw [← b.inj e1] at hyz
    exact (b.le_iff l hl x z).mpr (hwf.ord_trans _ _ _ hxy hyz)
  · intro a _ c _ h1 h2
    rw [m0, mem_lit4] at h1 h2
    obtain ⟨x, y, hxy, rfl, rfl, -⟩ := h1
    obtain ⟨y', x', hyx, e1, e2, -⟩ := h2
    rw [← b.inj e1, ← b.inj e2] at hyx
    rw [hwf.ord_antisymm _ _ hxy hyx]
  · intro a _ c _ h1 h2
    rw [m0, mem_lit5] at h1 h2
    obtain ⟨x, rfl, -⟩ := h1
    obtain ⟨y, rfl, -⟩ := h2
    exact (hwf.ord_total x y).imp (b.le_iff l hl x y).mpr (b.le_iff l hl y x).mpr
  · intro d _ p _ c _ c' _ h1 h2
    rw [m0, mem_lit2] at h1 h2
    obtain ⟨x, y, z, h, rfl, rfl, rfl⟩ := h1
    obtain ⟨x', y', z', h', e1, e2, rfl⟩ := h2
    rw [← b.inj e1, ← b.inj e2] at h'
    rw [hwf.uAt_fun _ _ _ _ h h']
  · intro d _ p _ c _ c' _ h1 h2
    rw [m0, mem_lit3] at h1 h2
    obtain ⟨x, y, z, h, rfl, rfl, rfl⟩ := h1
    obtain ⟨x', y', z', h', e1, e2, rfl⟩ := h2
    rw [← b.inj e1, ← b.inj e2] at h'
    rw [hwf.vAt_fun _ _ _ _ h h']
  · exact ⟨0, b.small_mem (by omega), _, b.vl_mem (b.dm 0), (m1 _ _).mpr ⟨b.k_pos, rfl⟩⟩
  · intro o _ d _ h
    obtain ⟨ho, rfl⟩ := (m1 _ _).mp h
    rw [m0, mem_lit1]
    refine ⟨b.dm o, b.dom _ ?_, rfl, rfl, rfl⟩
    rw [b.ds_eq]
    exact List.mem_map.mpr ⟨o, List.mem_range.mpr ho, rfl⟩
  · intro o _ d _ d' _ h1 h2
    rw [((m1 _ _).mp h1).2, ((m1 _ _).mp h2).2]
  · intro o _ o' _ h
    obtain ⟨h1, h2, -⟩ := (m2 _ _).mp h
    exact ⟨⟨_, b.vl_mem _, (m1 _ _).mpr ⟨h1, rfl⟩⟩, ⟨_, b.vl_mem _, (m1 _ _).mpr ⟨h2, rfl⟩⟩⟩
  · intro o _ h
    have := ((m2 _ _).mp h).2.2
    omega
  · intro o _ o' _ o'' _ h1 h2
    obtain ⟨a1, -, a3⟩ := (m2 _ _).mp h1
    obtain ⟨-, b2, b3⟩ := (m2 _ _).mp h2
    exact (m2 _ _).mpr ⟨a1, b2, by omega⟩
  · rintro o _ o' _ ⟨d, -, hd⟩ ⟨d', -, hd'⟩
    have h1 := ((m1 _ _).mp hd).1
    have h2 := ((m1 _ _).mp hd').1
    rcases Nat.lt_trichotomy o o' with h | h | h
    · exact Or.inr (Or.inl ((m2 _ _).mpr ⟨h1, h2, h⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr ((m2 _ _).mpr ⟨h2, h1, h⟩))
  · intro o _ p _ o' _ p' _ h
    obtain ⟨n, hn, hn', rfl, rfl, rfl, rfl⟩ := (m3 _ _ _ _).mp h
    exact ⟨b.tpv_of l hl (List.getElem_mem hn), b.bpv_of l hl (List.getElem_mem hn')⟩
  · intro o _ p _ h
    obtain ⟨p₀, rfl, hx⟩ := b.tpv_inv l hl h
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hx
    have hn' : n < b.BP.length := b.len_eq ▸ hn
    refine ⟨_, b.BP_k (List.getElem_mem hn'), _, b.vl_mem _, (m3 _ _ _ _).mpr
      ⟨n, hn, hn', by rw [e], by rw [e], rfl, rfl⟩⟩
  · intro o' _ p' _ h
    obtain ⟨p₀, rfl, hx⟩ := b.bpv_inv l hl h
    obtain ⟨n, hn', e⟩ := List.mem_iff_getElem.mp hx
    have hn : n < b.TP.length := b.len_eq ▸ hn'
    refine ⟨_, b.TP_k (List.getElem_mem hn), _, b.vl_mem _, (m3 _ _ _ _).mpr
      ⟨n, hn, hn', rfl, rfl, by rw [e], by rw [e]⟩⟩
  · intro o _ p _ o' _ p' _ q _ r _ q' _ r' _ h1 h2 hlex
    obtain ⟨n, hn, hn', rfl, rfl, rfl, rfl⟩ := (m3 _ _ _ _).mp h1
    obtain ⟨m, hm, hm', rfl, rfl, rfl, rfl⟩ := (m3 _ _ _ _).mp h2
    rw [b.lex_iff l hl] at hlex ⊢
    have hnm := pairwise_index_lt b.pw_TP (fun x _ y _ h h' => b.asym x y h h') hn hm hlex
    exact List.pairwise_iff_getElem.mp b.pw_BP n m hn' hm' hnm
  · intro o _ p _ o' _ p' _ q' _ r' _ h1 h2
    obtain ⟨n, hn, hn', e1, e2, rfl, rfl⟩ := (m3 _ _ _ _).mp h1
    obtain ⟨m, hm, hm', e3, e4, rfl, rfl⟩ := (m3 _ _ _ _).mp h2
    have hnd : b.TP.Nodup := nodup_of_pairwise b.pw_TP (fun x _ h => b.asym x x h h)
    have heq : b.TP[n] = b.TP[m] := Prod.ext (e1.symm.trans e3) (b.inj (e2.symm.trans e4))
    have := (hnd.getElem_inj_iff).mp heq
    subst this
    exact ⟨rfl, rfl⟩
  · intro o _ p _ o' _ p' _ h
    obtain ⟨n, hn, hn', rfl, rfl, rfl, rfl⟩ := (m3 _ _ _ _).mp h
    have hx := (b.mem_TP _).mp (List.getElem_mem hn)
    have hy := (b.mem_BP _).mp (List.getElem_mem hn')
    have hlet : lett UAt (b.dm b.TP[n].1) b.TP[n].2 = lett VAt (b.dm b.BP[n].1) b.BP[n].2 := by
      have := congrArg (fun L => L[n]?) b.flatTP
      simpa [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn'] using this
    refine ⟨_, b.vl_mem _, _, b.vl_mem _, _, b.vl_mem (lett UAt (b.dm b.TP[n].1) b.TP[n].2),
      (m1 _ _).mpr ⟨hx.1, rfl⟩, (m1 _ _).mpr ⟨hy.1, rfl⟩, ?_, ?_⟩
    · rw [m0, mem_lit2]; exact ⟨_, _, _, lett_spec UAt hx.2, rfl, rfl, rfl⟩
    · rw [m0, mem_lit3, hlet]; exact ⟨_, _, _, lett_spec VAt hy.2, rfl, rfl, rfl⟩

theorem cols : ∀ t ∈ dbRel (b.DB l) 0, at' t 2 ∈ AD (dbRel (b.DB l)) 4 ∧
    at' t 3 ∈ AD (dbRel (b.DB l)) 4 ∧ at' t 4 ∈ AD (dbRel (b.DB l)) 4 := by
  intro t ht
  rw [b.AD_eq l]
  rw [b.mD0 l hl] at ht
  have h0 : (0 : ℕ) ∈ b.ADf := b.small_mem (by omega)
  simp only [LitB, LitSet, base, Set.mem_ofPred_eq] at ht
  rcases ht with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩) | rfl <;>
    simp [at', b.vl_mem, h0]

end Bwd

theorem isDB_len {S : List ℕ} {D : List (Finset (List ℕ))} (h : IsDB S D) (r : ℕ) (a : List ℕ)
    (ha : a ∈ dbRel D r) : a.length = S.getD r 0 := by
  simp only [dbRel, Finset.mem_coe] at ha
  by_cases hr : r < D.length
  · have hr' : r < S.length := h.1 ▸ hr
    rw [List.getD_eq_getElem _ _ hr] at ha
    rw [List.getD_eq_getElem _ _ hr']
    exact h.2 r _ _ (List.getElem?_eq_getElem hr') (List.getElem?_eq_getElem hr) a ha
  · rw [List.getD_eq_default _ _ (by omega)] at ha
    simp at ha

/-- **Backward direction.** -/
theorem db_of_pcp {A : Type} [Language.pcp.Structure A] [Finite A] [Nonempty A] (vl : A → ℕ)
    (hinj : Function.Injective vl) (l : List (List ℕ)) (hl : ∀ t, t ∈ l ↔ t ∈ LitSet vl)
    (hP : PcpOn A) : ∃ Dl : List (Finset (List ℕ)), IsDB S0 Dl ∧
      ((FE l).sem lam0 (dbRel Dl)).Nonempty := by
  obtain ⟨hwf, ds, us, vs, hne, hdom, hu, hv, hflat⟩ := hP
  have eu := forall₂_word hwf UAt hwf.uAt_fun hu
  have ev := forall₂_word hwf VAt hwf.vAt_fun hv
  subst eu ev
  let b : Bwd A := ⟨vl, hinj, hwf, ds, hne, hdom, hflat⟩
  refine ⟨b.DB l, b.isDB l hl, ?_⟩
  rw [FE_nonempty]
  · refine ⟨?_, ?_, b.cols l hl⟩
    · rw [b.AD_eq l]; exact b.good l hl
    · ext t; rw [b.mD0 l hl]; simp only [LitB, hl, Set.mem_ofPred_eq]; exact Iff.rfl
  · intro r a ha
    exact isDB_len (b.isDB l hl) r a ha

end Proof
