import Proof.Mem.PDx
import Proof.Mem.OrdIso

/-!
# The interface read off the string, with order-isomorphism certificates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Mem

open Spec

/-! ### Generic facts -/

section Generic

variable {W : Type} [LinearOrder W]

theorem isoOK_congr {X Y : W → Prop} {R R' : W → W → Prop}
    (h : ∀ a b, X a → Y b → (R a b ↔ R' a b)) (hR : IsoOK X Y R) : IsoOK X Y R' := by
  obtain ⟨h1, h2, h3, h4⟩ := hR
  refine ⟨fun a a' b b' ha ha' hb hb' r r' => h1 a a' b b' ha ha' hb hb' ((h _ _ ha hb).mpr r)
    ((h _ _ ha' hb').mpr r'), ?_, ?_, ?_⟩
  · intro a b ha hb r a' ha' hlt
    obtain ⟨b', hb', r'⟩ := h2 a b ha hb ((h _ _ ha hb).mpr r) a' ha' hlt
    exact ⟨b', hb', (h _ _ ha' hb').mp r'⟩
  · intro a b ha hb r b' hb' hlt
    obtain ⟨a', ha', r'⟩ := h3 a b ha hb ((h _ _ ha hb).mpr r) b' hb' hlt
    exact ⟨a', ha', (h _ _ ha' hb').mp r'⟩
  · rcases h4 with h4 | h4
    · left; intro a ha
      obtain ⟨b, hb, r⟩ := h4 a ha
      exact ⟨b, hb, (h _ _ ha hb).mp r⟩
    · right; intro b hb
      obtain ⟨a, ha, r⟩ := h4 b hb
      exact ⟨a, ha, (h _ _ ha hb).mp r⟩

theorem nodup_of_sorted {xs : List W} (hx : xs.Pairwise (· < ·)) : xs.Nodup :=
  hx.imp ne_of_lt

/-- Equal indices in two lists. -/
theorem idxOf_eq_iff [DecidableEq W] {xs ys : List W} (hx : xs.Nodup) (hy : ys.Nodup) {z z' : W}
    (hz : z ∈ xs) (hz' : z' ∈ ys) :
    xs.idxOf z = ys.idxOf z' ↔ ∃ (i : ℕ) (hi : i < xs.length) (hi' : i < ys.length),
      xs[i] = z ∧ ys[i] = z' := by
  constructor
  · intro h
    refine ⟨xs.idxOf z, List.idxOf_lt_length_of_mem hz, by rw [h]; exact List.idxOf_lt_length_of_mem hz',
      List.getElem_idxOf _, ?_⟩
    simp only [h]; exact List.getElem_idxOf _
  · rintro ⟨i, hi, hi', rfl, rfl⟩
    rw [List.Nodup.idxOf_getElem hx, List.Nodup.idxOf_getElem hy]

/-- The relation of equal indices, for a family of lists. -/
def idxRel [DecidableEq W] (F : W → List W) (z z' : W) : Prop := (F z).idxOf z = (F z').idxOf z'

theorem isoOK_idxRel [DecidableEq W] (F : W → List W) (hs : ∀ h, (F h).Pairwise (· < ·))
    (hF : ∀ h z, z ∈ F h → F z = F h) (h h' : W) :
    IsoOK (· ∈ F h) (· ∈ F h') (idxRel F) := by
  refine isoOK_congr ?_ (isoOK_idx (hs h) (hs h'))
  intro z z' hz hz'
  simp only [idxRel, hF h z hz, hF h' z' hz']
  exact (idxOf_eq_iff (nodup_of_sorted (hs h)) (nodup_of_sorted (hs h')) hz hz').symm

theorem isoOK_idx_iff [DecidableEq W] {xs ys : List W} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) {R : W → W → Prop} (hR : IsoOK (· ∈ xs) (· ∈ ys) R) {z z' : W}
    (hz : z ∈ xs) (hz' : z' ∈ ys) : R z z' ↔ xs.idxOf z = ys.idxOf z' := by
  have e1 : z = xs[xs.idxOf z]'(List.idxOf_lt_length_of_mem hz) := (List.getElem_idxOf _).symm
  have e2 : z' = ys[ys.idxOf z']'(List.idxOf_lt_length_of_mem hz') := (List.getElem_idxOf _).symm
  conv_lhs => rw [e1, e2]
  exact isoOK_iff hx hy hR _ _ _ _

/-- Comparison of two lists through a certificate. -/
def SameL (xs ys : List W) (R : W → W → Prop) (f : W → Bool) : Prop :=
  (∀ z, z ∈ xs → ∃ z', z' ∈ ys ∧ R z z') ∧ (∀ z', z' ∈ ys → ∃ z, z ∈ xs ∧ R z z') ∧
    (∀ z z', z ∈ xs → z' ∈ ys → R z z' → (f z = true ↔ f z' = true))

theorem sameL_iff {xs ys : List W} (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    {R : W → W → Prop} (hR : IsoOK (· ∈ xs) (· ∈ ys) R) (f : W → Bool) :
    SameL xs ys R f ↔ xs.map f = ys.map f := by
  have key := isoOK_iff hx hy hR
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hlen : xs.length = ys.length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · obtain ⟨z, hz, r⟩ := h2 ys[xs.length] (List.getElem_mem _)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        have := (key i xs.length hi h).mp r
        omega
      · obtain ⟨z', hz', r⟩ := h1 xs[ys.length] (List.getElem_mem _)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz'
        have := (key ys.length j h hj).mp r
        omega
    apply List.ext_getElem (by simp [hlen])
    intro i h1' h2'
    simp only [List.getElem_map]
    rw [Bool.eq_iff_iff]
    exact h3 _ _ (List.getElem_mem _) (List.getElem_mem _)
      ((key i i (by simpa using h1') (by simpa using h2')).mpr rfl)
  · intro he
    have hlen : xs.length = ys.length := by simpa using congrArg List.length he
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      exact ⟨ys[i], List.getElem_mem _, (key i i hi (by omega)).mpr rfl⟩
    · intro z' hz'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz'
      exact ⟨xs[i], List.getElem_mem _, (key i i (by omega) hi).mpr rfl⟩
    · intro z z' hz hz' r
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz'
      have hij := (key i j hi hj).mp r
      subst hij
      have := congrArg (fun l => l[i]?) he
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.map_some, Option.some.injEq] at this
      rw [this]

end Generic

/-! ### Segments, by identifiers -/

theorem segs_filter {α β : Type} [DecidableEq β] {S : α → Bool} {sid : α → β} :
    ∀ {segs : List (List α)}, Segs segs S sid → ∀ {s0 : List α}, s0 ∈ segs → ∀ {e0 : α}, e0 ∈ s0 →
      segs.flatten.filter (fun e => sid e == sid e0) = s0 := by
  intro segs
  induction segs with
  | nil => intro _ s0 hs0; simp at hs0
  | cons s segs ih =>
    intro h s0 hs0 e0 he0
    have h' : Segs segs S sid := ⟨fun s hs => h.start s (List.mem_cons_of_mem _ hs),
      fun s hs => h.const s (List.mem_cons_of_mem _ hs),
      (List.pairwise_cons.mp (List.map_cons ▸ h.nodup)).2⟩
    have hnd := (List.pairwise_cons.mp (List.map_cons ▸ h.nodup)).1
    -- the identifier of a segment is that of its head
    have hhead : ∀ s' ∈ s :: segs, ∀ e ∈ s', s'.head?.map sid = some (sid e) := by
      intro s' hs' e he
      obtain ⟨a, rest, rfl, -, -⟩ := h.start s' hs'
      simp only [List.head?_cons, Option.map_some, Option.some.injEq]
      exact h.const _ hs' _ (List.mem_cons_self ..) _ he
    rw [List.flatten_cons, List.filter_append]
    rcases List.mem_cons.mp hs0 with rfl | hs0'
    · rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
      · intro e he
        obtain ⟨s', hs', he'⟩ := List.mem_flatten.mp he
        have := hnd _ (List.mem_map_of_mem hs')
        rw [hhead _ (List.mem_cons_self ..) _ he0, hhead _ (List.mem_cons_of_mem _ hs') _ he'] at this
        have hne : sid e ≠ sid e0 := fun h => this (by rw [h])
        simpa using hne
      · intro e he
        simpa using h.const _ hs0 _ he _ he0
    · rw [List.filter_eq_nil_iff.mpr, List.nil_append, ih h' hs0' he0]
      intro e he
      have := hnd _ (List.mem_map_of_mem hs0')
      rw [hhead _ (List.mem_cons_self ..) _ he, hhead _ (List.mem_cons_of_mem _ hs0') _ he0] at this
      simpa using this

theorem blocksSN_shape : ∀ i bs, ∀ s ∈ blocksSN i bs, (∃ k i', s = [headA k i']) ∨
    (∃ k c n i' l, s = numA k c n i' l) := by
  have hallT : ∀ k i j t, ∀ s ∈ tupSegs k i j t, ∃ c n l, s = numA k c n i l := by
    intro k i j t
    induction t generalizing j with
    | nil => simp [tupSegs]
    | cons n t ih =>
      intro s hs
      simp only [tupSegs, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨_, _, _, rfl⟩
      · exact ih (j + 1) s hs
  have hallR : ∀ k i a m t, ∀ s ∈ argSegs k i a m t, ∃ c n l, s = numA k c n i l := by
    intro k i a m t
    induction t generalizing m with
    | nil => simp [argSegs]
    | cons n t ih =>
      intro s hs
      simp only [argSegs, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨_, _, _, rfl⟩
      · exact ih (m + 1) s hs
  have hallA : ∀ k i a ats, ∀ s ∈ atomNSegs k i a ats, ∃ c n l, s = numA k c n i l := by
    intro k i a ats
    induction ats generalizing a with
    | nil => simp [atomNSegs]
    | cons at' ats ih =>
      intro s hs
      simp only [atomNSegs, List.mem_append, List.mem_cons] at hs
      rcases hs with (rfl | hs) | hs
      · exact ⟨_, _, _, rfl⟩
      · exact hallR _ _ _ _ _ s hs
      · exact ih (a + 1) s hs
  intro i bs
  induction bs generalizing i with
  | nil => simp [blocksSN]
  | cons kb bs ih =>
    intro s hs
    simp only [blocksSN, List.mem_append, List.mem_cons] at hs
    rcases hs with (rfl | hs | hs) | hs
    · exact Or.inl ⟨_, _, rfl⟩
    · obtain ⟨c, n, l, rfl⟩ := hallT _ _ _ _ s hs; exact Or.inr ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c, n, l, rfl⟩ := hallA _ _ _ _ s hs; exact Or.inr ⟨_, _, _, _, _, rfl⟩
    · exact ih (i + 1) s hs

/-! ### Bits of numbers -/

/-- The bit carried by a token (`false` for heads). -/
def bitOf : Tok → Bool
  | .head _ => false
  | .lead _ _ b => b
  | .bit _ _ b => b

/-- The bits of the encoding of a number. -/
def shp (n : ℕ) : List Bool := if n = 0 then [false] else true :: binDigits n

theorem numToks_bits (k : Kind) (c : Ctx) (n : ℕ) : (numToks k c n).map bitOf = shp n := by
  unfold numToks shp
  split
  · rfl
  · simp [bitOf, Function.comp_def]

theorem shp_inj {n m : ℕ} (h : shp n = shp m) : n = m := by
  unfold shp at h
  by_cases hn : n = 0 <;> by_cases hm : m = 0
  · omega
  · simp [hn, hm] at h
  · simp [hn, hm] at h
  · simp only [hn, hm, if_false, List.cons.injEq, true_and] at h
    rw [← foldl_bump_binDigits n (by omega), ← foldl_bump_binDigits m (by omega), h]

theorem seg_shape {s : List Ann} (hs : (∃ k i', s = [headA k i']) ∨ (∃ k c n i' l, s = numA k c n i' l))
    {e0 : Ann} (he0 : e0 ∈ s) : s.map (fun e => bitOf e.tok) = shp e0.val ∧ ∀ e ∈ s, e.val = e0.val := by
  rcases hs with ⟨k, i', rfl⟩ | ⟨k, c, n, i', l, rfl⟩
  · simp only [List.mem_singleton] at he0; subst he0
    simp [headA, bitOf, shp]
  · have hv : ∀ e ∈ numA k c n i' l, e.val = n := fun e he => (mem_numA he).2.2.1
    rw [hv _ he0]
    refine ⟨?_, fun e he => hv e he⟩
    rw [← numToks_bits k c n, ← numA_tok k c n i' l, List.map_map]
    rfl

/-! ### The positions of a number -/

variable (x : Problem.Instance)

/-- The positions of the number containing a position. -/
def xsN (p : Wx x) : List (Wx x) :=
  (List.finRange (serialize x).length).filter fun z => pcN x z == pcN x p

variable {x}

theorem finRange_filter_sorted (n : ℕ) (P : Fin n → Bool) :
    ((List.finRange n).filter P).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

theorem xsN_sorted (p : Wx x) : (xsN x p).Pairwise (· < ·) := finRange_filter_sorted _ _

theorem mem_xsN {p z : Wx x} : z ∈ xsN x p ↔ pcN x z = pcN x p := by simp [xsN]

theorem xsN_eq_of_mem {p z : Wx x} (h : z ∈ xsN x p) : xsN x z = xsN x p := by
  rw [mem_xsN] at h
  unfold xsN
  apply List.filter_congr
  intro w _
  rw [h]

theorem xsN_bits (p : Wx x) : (xsN x p).map (fun z => bitOf (serialize x)[z]) = shp (annAt x p).val ∧
    ∀ z ∈ xsN x p, (annAt x z).val = (annAt x p).val := by
  have hp : p.val < (blocksSN 0 (toBlocks x)).flatten.length := by
    rw [ann_eq_N, len_ann]; exact p.isLt
  have hmem : (blocksSN 0 (toBlocks x)).flatten[p.val] ∈ (blocksSN 0 (toBlocks x)).flatten :=
    List.getElem_mem _
  obtain ⟨s0, hs0, he0⟩ := List.mem_flatten.mp hmem
  have hfilt := segs_filter (segsN 0 (toBlocks x)) hs0 he0
  have hpa : (blocksSN 0 (toBlocks x)).flatten[p.val] = annAt x p := by
    simp only [annAt]; congr 1 <;> simp [ann_eq_N]
  rw [hpa, ann_eq_N] at hfilt
  rw [hpa] at he0
  have hx : (xsN x p).map (annAt x) = s0 := by
    have : xsN x p = (List.finRange (serialize x).length).filter
        fun z => (fun e => (e.blk, e.loc) == ((annAt x p).blk, (annAt x p).loc)) (annAt x z) := by
      apply List.filter_congr
      intro z _
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, pcN_iff]
    rw [this, filter_pos x (fun e => (e.blk, e.loc) == ((annAt x p).blk, (annAt x p).loc))]
    exact hfilt
  obtain ⟨h1, h2⟩ := seg_shape (blocksSN_shape 0 _ s0 hs0) he0
  refine ⟨?_, fun z hz => h2 _ (hx ▸ List.mem_map_of_mem hz)⟩
  rw [← h1, ← hx, List.map_map]
  apply List.map_congr_left
  intro z _
  simp [annAt_tok]

/-! ### The lists of the description -/

theorem tlx_sorted (h : Wx x) : (tlx x h).Pairwise (· < ·) := finRange_filter_sorted _ _
theorem argsx_sorted (h : Wx x) : (argsx x h).Pairwise (· < ·) := finRange_filter_sorted _ _

theorem mem_tlx {h t : Wx x} : t ∈ tlx x h ↔ isTupLd (annAt x t).tok = true ∧ pcB x t = pcB x h := by
  simp [tlx]

theorem mem_alx {h t : Wx x} : t ∈ alx x h ↔ isSymLd (annAt x t).tok = true ∧ pcB x t = pcB x h := by
  simp [alx]

theorem mem_argsx {h t : Wx x} : t ∈ argsx x h ↔ isArgLd (annAt x t).tok = true ∧ pcA x t = pcA x h := by
  simp [argsx]

theorem tlx_eq_of_mem {h t : Wx x} (ht : t ∈ tlx x h) : tlx x t = tlx x h := by
  rw [mem_tlx] at ht
  unfold tlx
  apply List.filter_congr
  intro w _
  rw [ht.2]

theorem argsx_eq_of_mem {h t : Wx x} (ht : t ∈ argsx x h) : argsx x t = argsx x h := by
  rw [mem_argsx] at ht
  unfold argsx
  apply List.filter_congr
  intro w _
  rw [ht.2]

/-! ### The interface with certificates -/

/-- The certificates: the matching of digits, of tuple slots and of arguments. -/
structure Cert (W : Type) where
  M : W → W → Prop
  TM : W → W → Prop
  AM : W → W → Prop

variable (x)

/-- The interface read off the string through certificates. -/
def Ic (C : Cert (Wx x)) : Intf (Wx x) where
  iq h := h = hqx x
  ic h := h = hcx x
  ip h := h ∈ headsK .pos
  inn h := h ∈ headsK .neg
  itl h t := t ∈ tlx x h
  ial h s := s ∈ alx x h
  iarg s b := b ∈ argsx x s
  same p q := SameL (xsN x p) (xsN x q) C.M fun z => bitOf (serialize x)[z]
  teq t t' := (isTupLd (annAt x t).tok = true ∧ isTupLd (annAt x t').tok = true ∧ C.TM t t') ∨
    (¬ isTupLd (annAt x t).tok = true ∧ ¬ isTupLd (annAt x t').tok = true)
  aeq b b' := (isArgLd (annAt x b).tok = true ∧ isArgLd (annAt x b').tok = true ∧ C.AM b b') ∨
    (¬ isArgLd (annAt x b).tok = true ∧ ¬ isArgLd (annAt x b').tok = true)

/-- The conditions on the certificates. -/
def CertOK (C : Cert (Wx x)) : Prop :=
  (∀ p q, IsoOK (· ∈ xsN x p) (· ∈ xsN x q) C.M) ∧
  (∀ h h', IsoOK (· ∈ tlx x h) (· ∈ tlx x h') C.TM) ∧
  (∀ s s', IsoOK (· ∈ argsx x s) (· ∈ argsx x s') C.AM)

/-- The canonical certificates. -/
def certx : Cert (Wx x) where
  M := idxRel (xsN x)
  TM := idxRel (tlx x)
  AM := idxRel (argsx x)

theorem certOK_certx : CertOK x (certx x) :=
  ⟨isoOK_idxRel _ xsN_sorted (fun _ _ hz => xsN_eq_of_mem hz),
    isoOK_idxRel _ tlx_sorted (fun _ _ hz => tlx_eq_of_mem hz),
    isoOK_idxRel _ argsx_sorted (fun _ _ hz => argsx_eq_of_mem hz)⟩

variable {x}

theorem mem_tlx_self {t : Wx x} : t ∈ tlx x t ↔ isTupLd (annAt x t).tok = true := by
  simp [mem_tlx]

theorem mem_argsx_self {t : Wx x} : t ∈ argsx x t ↔ isArgLd (annAt x t).tok = true := by
  simp [mem_argsx]

theorem length_filter_finRange_lt (P : Fin (serialize x).length → Bool) {z : Wx x}
    (hz : z ∈ (List.finRange (serialize x).length).filter P) :
    ((List.finRange (serialize x).length).filter P).idxOf z < (serialize x).length + 1 := by
  have h1 := List.idxOf_lt_length_of_mem hz
  have h2 := List.length_filter_le P (List.finRange (serialize x).length)
  simp only [List.length_finRange] at h2
  omega

theorem ic_eq {C : Cert (Wx x)} (hC : CertOK x C) : Ic x C = (PDx x).intf := by
  obtain ⟨hM, hT, hA⟩ := hC
  have hsame : ∀ p q, (Ic x C).same p q ↔ (PDx x).val p = (PDx x).val q := by
    intro p q
    change SameL _ _ _ _ ↔ (annAt x p).val = (annAt x q).val
    rw [sameL_iff (xsN_sorted p) (xsN_sorted q) (hM p q), (xsN_bits p).1, (xsN_bits q).1]
    exact ⟨shp_inj, fun h => by rw [h]⟩
  have hteq : ∀ t t', (Ic x C).teq t t' ↔ (PDx x).tIdx t = (PDx x).tIdx t' := by
    intro t t'
    change _ ↔ (if isTupLd (annAt x t).tok then (tlx x t).idxOf t else (serialize x).length + 1) =
      (if isTupLd (annAt x t').tok then (tlx x t').idxOf t' else (serialize x).length + 1)
    simp only [Ic]
    by_cases h1 : isTupLd (annAt x t).tok = true <;> by_cases h2 : isTupLd (annAt x t').tok = true
    · have m1 := mem_tlx_self.mpr h1
      have m2 := mem_tlx_self.mpr h2
      rw [if_pos h1, if_pos h2, ← isoOK_idx_iff (tlx_sorted t) (tlx_sorted t') (hT t t') m1 m2]
      simp [h1, h2]
    · have : (tlx x t).idxOf t < (serialize x).length + 1 :=
        length_filter_finRange_lt _ (mem_tlx_self.mpr h1)
      rw [if_pos h1, if_neg h2]
      constructor
      · rintro (⟨-, h, -⟩ | ⟨h, -⟩) <;> contradiction
      · intro h; omega
    · have : (tlx x t').idxOf t' < (serialize x).length + 1 :=
        length_filter_finRange_lt _ (mem_tlx_self.mpr h2)
      rw [if_neg h1, if_pos h2]
      constructor
      · rintro (⟨h, -, -⟩ | ⟨-, h⟩) <;> contradiction
      · intro h; omega
    · rw [if_neg h1, if_neg h2]; simp [h1, h2]
  have haeq : ∀ t t', (Ic x C).aeq t t' ↔ (PDx x).aIdx t = (PDx x).aIdx t' := by
    intro t t'
    change _ ↔ (if isArgLd (annAt x t).tok then (argsx x t).idxOf t else (serialize x).length + 1) =
      (if isArgLd (annAt x t').tok then (argsx x t').idxOf t' else (serialize x).length + 1)
    simp only [Ic]
    by_cases h1 : isArgLd (annAt x t).tok = true <;> by_cases h2 : isArgLd (annAt x t').tok = true
    · have m1 := mem_argsx_self.mpr h1
      have m2 := mem_argsx_self.mpr h2
      rw [if_pos h1, if_pos h2, ← isoOK_idx_iff (argsx_sorted t) (argsx_sorted t') (hA t t') m1 m2]
      simp [h1, h2]
    · have : (argsx x t).idxOf t < (serialize x).length + 1 :=
        length_filter_finRange_lt _ (mem_argsx_self.mpr h1)
      rw [if_pos h1, if_neg h2]
      constructor
      · rintro (⟨-, h, -⟩ | ⟨h, -⟩) <;> contradiction
      · intro h; omega
    · have : (argsx x t').idxOf t' < (serialize x).length + 1 :=
        length_filter_finRange_lt _ (mem_argsx_self.mpr h2)
      rw [if_neg h1, if_pos h2]
      constructor
      · rintro (⟨h, -, -⟩ | ⟨-, h⟩) <;> contradiction
      · intro h; omega
    · rw [if_neg h1, if_neg h2]; simp [h1, h2]
  have e1 : (Ic x C).same = (PDx x).intf.same := funext fun p => funext fun q => propext (hsame p q)
  have e2 : (Ic x C).teq = (PDx x).intf.teq := funext fun p => funext fun q => propext (hteq p q)
  have e3 : (Ic x C).aeq = (PDx x).intf.aeq := funext fun p => funext fun q => propext (haeq p q)
  have : Ic x C = Intf.mk (PDx x).intf.iq (PDx x).intf.ic (PDx x).intf.ip (PDx x).intf.inn
      (PDx x).intf.itl (PDx x).intf.ial (PDx x).intf.iarg (Ic x C).same (Ic x C).teq
      (Ic x C).aeq := rfl
  rw [this, e1, e2, e3]

end Mem
