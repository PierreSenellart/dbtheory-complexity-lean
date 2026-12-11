import Proof.PcpWords

/-!
# From a database satisfying `Ψ` to a match
-/

open Problem FirstOrder Language DescriptiveComplexity DescriptiveComplexity.Pcp

namespace Proof

/-- The hypotheses of the forward direction. -/
structure Ctx (A : Type) [Language.pcp.Structure A] where
  vl : A → ℕ
  inj : Function.Injective vl
  D : ℕ → Set (List ℕ)
  AD : Set ℕ
  fin : AD.Finite
  h0 : D 0 = LitB vl
  cols : ∀ t ∈ D 0, at' t 2 ∈ AD ∧ at' t 3 ∈ AD ∧ at' t 4 ∈ AD
  good : Good D AD

namespace Ctx

variable {A : Type} [Language.pcp.Structure A] (c : Ctx A)

theorem vl_mem (a : A) : c.vl a ∈ c.AD := by
  have : [5, c.vl a, 0, 0] ∈ c.D 0 := by rw [c.h0]; exact (mem_lit5 _ _ _ _).mpr ⟨a, rfl, rfl, rfl⟩
  simpa [at'] using (c.cols _ this).1

theorem le_iff (a b : A) : [4, c.vl a, c.vl b, 0] ∈ c.D 0 ↔ Ord a b := by
  rw [c.h0, mem_lit4]
  constructor
  · rintro ⟨a', b', h, e1, e2, -⟩; rwa [c.inj e1, c.inj e2]
  · intro h; exact ⟨a, b, h, rfl, rfl, rfl⟩

theorem u_iff (d p x : A) : [2, c.vl d, c.vl p, c.vl x] ∈ c.D 0 ↔ UAt d p x := by
  rw [c.h0, mem_lit2]
  constructor
  · rintro ⟨d', p', x', h, e1, e2, e3⟩; rwa [c.inj e1, c.inj e2, c.inj e3]
  · intro h; exact ⟨d, p, x, h, rfl, rfl, rfl⟩

theorem v_iff (d p x : A) : [3, c.vl d, c.vl p, c.vl x] ∈ c.D 0 ↔ VAt d p x := by
  rw [c.h0, mem_lit3]
  constructor
  · rintro ⟨d', p', x', h, e1, e2, e3⟩; rwa [c.inj e1, c.inj e2, c.inj e3]
  · intro h; exact ⟨d, p, x, h, rfl, rfl, rfl⟩

theorem el_mem (a : A) : [5, c.vl a, 0, 0] ∈ c.D 0 := by
  rw [c.h0]; exact (mem_lit5 _ _ _ _).mpr ⟨a, rfl, rfl, rfl⟩

theorem wf (c : Ctx A) : IsWF A where
  ord_refl x := (c.le_iff x x).mp (c.good.w1 _ (c.vl_mem x) (c.el_mem x))
  ord_trans x y z h1 h2 := (c.le_iff x z).mp (c.good.w2 _ (c.vl_mem x) _ (c.vl_mem y) _
    (c.vl_mem z) ((c.le_iff x y).mpr h1) ((c.le_iff y z).mpr h2))
  ord_antisymm x y h1 h2 := c.inj (c.good.w3 _ (c.vl_mem x) _ (c.vl_mem y)
    ((c.le_iff x y).mpr h1) ((c.le_iff y x).mpr h2))
  ord_total x y := (c.good.w4 _ (c.vl_mem x) _ (c.vl_mem y) (c.el_mem x) (c.el_mem y)).imp
    (c.le_iff x y).mp (c.le_iff y x).mp
  uAt_fun d p x x' h1 h2 := c.inj (c.good.w5 _ (c.vl_mem d) _ (c.vl_mem p) _ (c.vl_mem x) _
    (c.vl_mem x') ((c.u_iff d p x).mpr h1) ((c.u_iff d p x').mpr h2))
  vAt_fun d p x x' h1 h2 := c.inj (c.good.w6 _ (c.vl_mem d) _ (c.vl_mem p) _ (c.vl_mem x) _
    (c.vl_mem x') ((c.v_iff d p x).mpr h1) ((c.v_iff d p x').mpr h2))

/-! ### Occurrences -/

/-- The occurrences. -/
def occ : Set ℕ := {o | o ∈ c.AD ∧ ∃ d ∈ c.AD, [o, d] ∈ c.D 1}

/-- The order of occurrences. -/
def R (o o' : ℕ) : Prop := [o, o'] ∈ c.D 2

theorem exists_os : ∃ os : List ℕ, os.Pairwise c.R ∧ ∀ o, o ∈ os ↔ o ∈ c.occ := by
  classical
  have hfin : c.occ.Finite := c.fin.subset fun o ho => ho.1
  obtain ⟨l, h1, h2⟩ := exists_sorted c.R _ hfin.toFinset rfl
    (fun o ho => c.good.s5 o ((hfin.mem_toFinset).mp ho).1)
    (fun x hx y hy z hz => c.good.s6 x ((hfin.mem_toFinset).mp hx).1 y
      ((hfin.mem_toFinset).mp hy).1 z ((hfin.mem_toFinset).mp hz).1)
    (fun x hx y hy hxy => by
      have hx' := (hfin.mem_toFinset).mp hx
      have hy' := (hfin.mem_toFinset).mp hy
      rcases c.good.s7 x hx'.1 y hy'.1 hx'.2 hy'.2 with h | h | h
      · exact absurd h hxy
      · exact Or.inl h
      · exact Or.inr h)
  exact ⟨l, h1, fun o => (h2 o).trans hfin.mem_toFinset⟩

theorem R_asym : ∀ o ∈ c.occ, ∀ o' ∈ c.occ, c.R o o' → ¬c.R o' o := by
  intro o ho o' ho' h1 h2
  exact c.good.s5 o ho.1 (c.good.s6 o ho.1 o' ho'.1 o ho.1 h1 h2)

variable [Nonempty A]

open Classical in
/-- The domino of an occurrence. -/
noncomputable def dmOf (o : ℕ) : A :=
  if h : ∃ a, [o, c.vl a] ∈ c.D 1 then Classical.choose h else Classical.arbitrary A

theorem dom_inv {d : ℕ} (h : [1, d, 0, 0] ∈ c.D 0) : ∃ a, DomG a ∧ d = c.vl a := by
  rw [c.h0, mem_lit1] at h
  obtain ⟨a, ha, e, -⟩ := h
  exact ⟨a, ha, e⟩

theorem dm_spec {o : ℕ} (ho : o ∈ c.occ) : [o, c.vl (c.dmOf o)] ∈ c.D 1 ∧ DomG (c.dmOf o) := by
  obtain ⟨hoAD, d, hd, hod⟩ := ho
  obtain ⟨a, _, rfl⟩ := c.dom_inv (c.good.s2 o hoAD _ hd hod)
  have h : ∃ a, [o, c.vl a] ∈ c.D 1 := ⟨a, hod⟩
  have h1 : [o, c.vl (c.dmOf o)] ∈ c.D 1 := by
    simp only [dmOf, dif_pos h]; exact Classical.choose_spec h
  refine ⟨h1, ?_⟩
  obtain ⟨b, hb, e⟩ := c.dom_inv (c.good.s2 o hoAD _ (c.vl_mem _) h1)
  rwa [c.inj e]

theorem dm_unique {o d : ℕ} (ho : o ∈ c.AD) (hd : d ∈ c.AD) (h : [o, d] ∈ c.D 1) :
    d = c.vl (c.dmOf o) :=
  c.good.s3 o ho _ hd _ (c.vl_mem _) h (c.dm_spec ⟨ho, d, hd, h⟩).1

theorem tpv_iff {o : ℕ} (ho : o ∈ c.AD) (p : A) :
    TPv c.D c.AD o (c.vl p) ↔ o ∈ c.occ ∧ ∃ x, UAt (c.dmOf o) p x := by
  constructor
  · rintro ⟨d, hd, x, hx, hod, hu⟩
    have e := c.dm_unique ho hd hod
    subst e
    rw [c.h0, mem_lit2] at hu
    obtain ⟨d', p', x', hu, e1, e2, rfl⟩ := hu
    rw [c.inj e1, c.inj e2]
    exact ⟨⟨ho, _, hd, hod⟩, x', hu⟩
  · rintro ⟨hocc, x, hx⟩
    exact ⟨_, c.vl_mem _, _, c.vl_mem x, (c.dm_spec hocc).1, (c.u_iff _ _ _).mpr hx⟩

theorem bpv_iff {o : ℕ} (ho : o ∈ c.AD) (p : A) :
    BPv c.D c.AD o (c.vl p) ↔ o ∈ c.occ ∧ ∃ x, VAt (c.dmOf o) p x := by
  constructor
  · rintro ⟨d, hd, x, hx, hod, hu⟩
    have e := c.dm_unique ho hd hod
    subst e
    rw [c.h0, mem_lit3] at hu
    obtain ⟨d', p', x', hu, e1, e2, rfl⟩ := hu
    rw [c.inj e1, c.inj e2]
    exact ⟨⟨ho, _, hd, hod⟩, x', hu⟩
  · rintro ⟨hocc, x, hx⟩
    exact ⟨_, c.vl_mem _, _, c.vl_mem x, (c.dm_spec hocc).1, (c.v_iff _ _ _).mpr hx⟩

theorem tpv_inv {o y : ℕ} (h : TPv c.D c.AD o y) : ∃ p, y = c.vl p := by
  obtain ⟨d, -, x, -, -, hu⟩ := h
  rw [c.h0, mem_lit2] at hu
  obtain ⟨_, p, _, -, -, e, -⟩ := hu
  exact ⟨p, e⟩

theorem bpv_inv {o y : ℕ} (h : BPv c.D c.AD o y) : ∃ p, y = c.vl p := by
  obtain ⟨d, -, x, -, -, hu⟩ := h
  rw [c.h0, mem_lit3] at hu
  obtain ⟨_, p, _, -, -, e, -⟩ := hu
  exact ⟨p, e⟩

theorem lex_iff (o q : ℕ) (p r : A) :
    LexV c.D o (c.vl p) q (c.vl r) ↔ LexP c.R (o, p) (q, r) := by
  simp only [LexV, LexP, c.le_iff, OrdLt, c.inj.eq_iff]
  rfl

/-! ### The match -/

section Match

variable (os : List ℕ) (hos1 : os.Pairwise c.R) (hos2 : ∀ o, o ∈ os ↔ o ∈ c.occ)
include hos1 hos2

/-- The top positions. -/
noncomputable abbrev TP := TPof (pos UAt) os c.dmOf
/-- The bottom positions. -/
noncomputable abbrev BP := TPof (pos VAt) os c.dmOf

theorem mem_TP [Finite A] (x : ℕ × A) : x ∈ TP c os ↔ x.1 ∈ c.occ ∧ ∃ y, UAt (c.dmOf x.1) x.2 y := by
  rw [mem_TPof, hos2, (pos_spec UAt c.wf _).2]

theorem mem_BP [Finite A] (x : ℕ × A) : x ∈ BP c os ↔ x.1 ∈ c.occ ∧ ∃ y, VAt (c.dmOf x.1) x.2 y := by
  rw [mem_TPof, hos2, (pos_spec VAt c.wf _).2]

open Classical in
/-- The matching, read off `Mt`. -/
noncomputable def g (x : ℕ × A) : ℕ × A :=
  if h : ∃ y : ℕ × A, y.1 ∈ c.AD ∧ [x.1, c.vl x.2, y.1, c.vl y.2] ∈ c.D 3 then Classical.choose h
  else x

omit hos1 hos2 in
theorem g_spec [Finite A] {x : ℕ × A} (hx : x.1 ∈ c.occ ∧ ∃ y, UAt (c.dmOf x.1) x.2 y) :
    (c.g x).1 ∈ c.AD ∧ [x.1, c.vl x.2, (c.g x).1, c.vl (c.g x).2] ∈ c.D 3 ∧
      ((c.g x).1 ∈ c.occ ∧ ∃ y, VAt (c.dmOf (c.g x).1) (c.g x).2 y) := by
  have htp := (c.tpv_iff hx.1.1 x.2).mpr hx
  obtain ⟨o', ho', p', hp', hmt⟩ := c.good.m2 _ hx.1.1 _ (c.vl_mem _) htp
  obtain ⟨q, rfl⟩ := c.bpv_inv (c.good.m1 _ hx.1.1 _ (c.vl_mem _) _ ho' _ hp' hmt).2
  have h : ∃ y : ℕ × A, y.1 ∈ c.AD ∧ [x.1, c.vl x.2, y.1, c.vl y.2] ∈ c.D 3 := ⟨(o', q), ho', hmt⟩
  have hs : (c.g x).1 ∈ c.AD ∧ [x.1, c.vl x.2, (c.g x).1, c.vl (c.g x).2] ∈ c.D 3 := by
    simp only [g, dif_pos h]; exact Classical.choose_spec h
  refine ⟨hs.1, hs.2, ?_⟩
  have := (c.good.m1 _ hx.1.1 _ (c.vl_mem _) _ hs.1 _ (c.vl_mem _) hs.2).2
  exact (c.bpv_iff hs.1 _).mp this

theorem map_g [Finite A] : (TP c os).map c.g = BP c os := by
  have hwf := c.wf
  apply pairwise_eq (R := LexP c.R)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (pairwise_TPof _ os c.dmOf c.R hos1 fun a => (pos_spec UAt hwf a).1)
    intro x y hx hy hxy
    have hx' := (mem_TP c os hos1 hos2 x).mp hx
    have hy' := (mem_TP c os hos1 hos2 y).mp hy
    obtain ⟨gx1, gx2, -⟩ := c.g_spec hx'
    obtain ⟨gy1, gy2, -⟩ := c.g_spec hy'
    rw [← c.lex_iff] at hxy ⊢
    exact c.good.m4 _ hx'.1.1 _ (c.vl_mem _) _ gx1 _ (c.vl_mem _) _ hy'.1.1 _ (c.vl_mem _) _ gy1 _
      (c.vl_mem _) gx2 gy2 hxy
  · exact pairwise_TPof _ os c.dmOf c.R hos1 fun a => (pos_spec VAt hwf a).1
  · intro y
    rw [mem_BP c os hos1 hos2]
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (c.g_spec ((mem_TP c os hos1 hos2 x).mp hx)).2.2
    · intro hy
      have hb := (c.bpv_iff hy.1.1 y.2).mpr hy
      obtain ⟨o, ho, q, hq, hmt⟩ := c.good.m3 _ hy.1.1 _ (c.vl_mem _) hb
      have htp := (c.good.m1 _ ho _ hq _ hy.1.1 _ (c.vl_mem _) hmt).1
      obtain ⟨p, rfl⟩ := c.tpv_inv htp
      have hx := (c.tpv_iff ho p).mp htp
      refine List.mem_map.mpr ⟨(o, p), (mem_TP c os hos1 hos2 _).mpr hx, ?_⟩
      obtain ⟨g1, g2, -⟩ := c.g_spec (x := (o, p)) hx
      obtain ⟨e1, e2⟩ := c.good.m5 _ ho _ (c.vl_mem _) _ g1 _ (c.vl_mem _) _ hy.1.1 _ (c.vl_mem _)
        g2 hmt
      exact Prod.ext e1 (c.inj e2)
  · intro a ha b hb h1 h2
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact lexP_asym hwf c.R c.occ c.R_asym _ _
      (c.g_spec ((mem_TP c os hos1 hos2 x).mp hx)).2.2.1
      (c.g_spec ((mem_TP c os hos1 hos2 y).mp hy)).2.2.1 h1 h2

theorem lett_g [Finite A] (x : ℕ × A) (hx : x ∈ TP c os) :
    lett UAt (c.dmOf x.1) x.2 = lett VAt (c.dmOf (c.g x).1) (c.g x).2 := by
  have hwf := c.wf
  have hx' := (mem_TP c os hos1 hos2 x).mp hx
  obtain ⟨g1, g2, g3⟩ := c.g_spec hx'
  obtain ⟨d, hd, d', hd', z, hz, h1, h2, h3, h4⟩ :=
    c.good.m6 _ hx'.1.1 _ (c.vl_mem _) _ g1 _ (c.vl_mem _) g2
  have e1 := c.dm_unique hx'.1.1 hd h1
  have e2 := c.dm_unique g1 hd' h2
  subst e1 e2
  rw [c.h0, mem_lit2] at h3
  obtain ⟨d1, p1, w, hw, e1, e2, rfl⟩ := h3
  rw [c.h0, mem_lit3] at h4
  obtain ⟨d2, p2, w', hw', e3, e4, e5⟩ := h4
  rw [← c.inj e1, ← c.inj e2] at hw
  rw [← c.inj e3, ← c.inj e4, ← c.inj e5] at hw'
  rw [hwf.uAt_fun _ _ _ _ (lett_spec UAt ⟨w, hw⟩) hw,
    hwf.vAt_fun _ _ _ _ (lett_spec VAt ⟨w, hw'⟩) hw']

theorem pcp [Finite A] : PcpOn A := by
  have hwf := c.wf
  refine ⟨hwf, os.map c.dmOf, (os.map c.dmOf).map (word UAt), (os.map c.dmOf).map (word VAt),
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨o, ho, d, hd, h⟩ := c.good.s1
    have : o ∈ os := (hos2 o).mpr ⟨ho, d, hd, h⟩
    intro hn
    rw [List.map_eq_nil_iff] at hn
    subst hn
    simp at this
  · intro d hd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hd
    exact (c.dm_spec ((hos2 o).mp ho)).2
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun a _ => (isWordU_iff _ _).mpr (isWord_word UAt hwf a)
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun a _ => (isWordV_iff _ _).mpr (isWord_word VAt hwf a)
  · have hw : ∀ W : A → A → A → Prop, word W = fun a => (pos W a).map (lett W a) :=
      fun W => rfl
    rw [hw, hw, flatten_TPof, flatten_TPof]
    have hm := map_g c os hos1 hos2
    simp only [TP, BP] at hm
    rw [← hm, List.map_map]
    apply List.map_congr_left
    intro x hx
    exact lett_g c os hos1 hos2 x hx

end Match

end Ctx

/-- **Forward direction.** -/
theorem pcp_of_ctx {A : Type} [Language.pcp.Structure A] [Finite A] [Nonempty A] (c : Ctx A) :
    PcpOn A := by
  obtain ⟨os, h1, h2⟩ := c.exists_os
  exact c.pcp os h1 h2

end Proof
