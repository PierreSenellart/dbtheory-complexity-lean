import Proof.Diversity

/-!
# Block counts from the gaps between consecutive elements
-/

namespace Proof

open Finset

theorem shr_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) : a >>> k ≤ b >>> k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h

theorem bc_succ_le (S : Finset ℕ) (h : ℕ) : bc S (h + 1) ≤ bc S h := by
  unfold bc
  have : S.image (· >>> (h + 1)) = (S.image (· >>> h)).image (· >>> 1) := by
    rw [image_image]; congr 1
  rw [this]; exact card_image_le

theorem bc_anti (S : Finset ℕ) {h h' : ℕ} (hh : h ≤ h') : bc S h' ≤ bc S h := by
  induction h', hh using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans (bc_succ_le S n) ih

theorem wt_sum (N : ℕ) (hN : 1 ≤ N) : ∑ h ∈ Ico 1 (N + 1), wt h = 2 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => simp [wt]
  | succ n hn ih =>
    rw [sum_Ico_succ_top (by omega), ih]
    unfold wt; rw [if_neg (by omega)]
    simp [pow_succ]; ring

theorem abel (S : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ h ∈ Ico 1 N, wt h * (bc S h - bc S N) = ∑ j ∈ Ico 1 N, nodes S j * 2 ^ j := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn, ← ih]
    have key : ∀ h ∈ Ico 1 n, wt h * (bc S h - bc S (n + 1)) =
        wt h * (bc S h - bc S n) + wt h * (bc S n - bc S (n + 1)) := by
      intro h hh
      rw [mem_Ico] at hh
      have h1 := bc_anti S (show h ≤ n by omega)
      have h2 := bc_succ_le S n
      rw [← Nat.mul_add]; congr 1; omega
    rw [sum_congr rfl key, sum_add_distrib, ← sum_mul]
    have hw := wt_sum n hn
    rw [sum_Ico_succ_top hn] at hw
    unfold nodes
    rw [add_assoc, ← add_mul, hw]
    ring

theorem Pw_nodes {S : Finset ℕ} (hS : S.Nonempty) :
    Pw S = ∑ j ∈ Ico 1 (bnd S), nodes S j * 2 ^ j := by
  rw [← abel S (bnd S) (by unfold bnd; omega), bc_eq_one hS (by unfold bnd; omega)]
  rfl

theorem Pw_nodes' {S : Finset ℕ} (hS : S.Nonempty) {N : ℕ} (hN : bnd S ≤ N) :
    Pw S = ∑ j ∈ Ico 1 N, nodes S j * 2 ^ j := by
  rw [Pw_nodes hS, ← sum_Ico_consecutive _ (show 1 ≤ bnd S by unfold bnd; omega) hN,
    sum_eq_zero (s := Ico (bnd S) N), add_zero]
  intro j hj
  rw [mem_Ico] at hj
  rw [nodes_eq_zero hS (by unfold bnd at hj; omega)]; simp

/-! ### Gaps -/

/-- Index of the highest differing bit. -/
def msbx (x y : ℕ) : ℕ := Nat.size (x ^^^ y) - 1

/-- Gaps of a (decreasing) list, from the head. -/
def gapsR : List ℕ → List ℕ
  | x :: y :: rest => msbx x y :: gapsR (y :: rest)
  | _ => []

theorem size_xor_pos {x y : ℕ} (h : x ≠ y) : 1 ≤ Nat.size (x ^^^ y) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero, Nat.xor_eq_zero_iff]; exact h

theorem shr_ne_iff {x y : ℕ} (hxy : x ≠ y) (h : ℕ) : x >>> h ≠ y >>> h ↔ h ≤ msbx x y := by
  have := size_xor_pos hxy
  rw [Ne, shr_eq_iff]; unfold msbx; omega

theorem msbx_comm (x y : ℕ) : msbx x y = msbx y x := by unfold msbx; rw [Nat.xor_comm]

theorem mem_image_shr_iff {z z' : ℕ} {T : Finset ℕ} (hz' : z' ∈ T) (hmax : ∀ t ∈ T, t ≤ z')
    (hz : z' < z) (h : ℕ) : z >>> h ∈ T.image (· >>> h) ↔ z >>> h = z' >>> h := by
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, e⟩
    have h1 := shr_mono (hmax t ht) h
    have h2 := shr_mono hz.le h
    omega
  · intro e; exact ⟨z', hz', e.symm⟩

theorem bc_gaps (zs : List ℕ) (hs : zs.Pairwise (· > ·)) (hne : zs ≠ []) (h : ℕ) :
    bc zs.toFinset h = 1 + (gapsR zs).countP (fun d => decide (h ≤ d)) := by
  induction zs with
  | nil => exact absurd rfl hne
  | cons z rest ih =>
    cases rest with
    | nil => simp [bc, gapsR]
    | cons z' rest' =>
      rw [List.pairwise_cons] at hs
      have hzz : z' < z := hs.1 z' (by simp)
      have hT : ∀ t ∈ (z' :: rest').toFinset, t ≤ z' := by
        intro t ht
        rw [List.mem_toFinset] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs.2).1 t ht |>.le
      have e := mem_image_shr_iff (T := (z' :: rest').toFinset) (by simp) hT hzz h
      unfold bc at ih ⊢
      rw [List.toFinset_cons, image_insert, gapsR, List.countP_cons]
      rw [← add_assoc, ← ih hs.2 (by simp)]
      by_cases hc : z >>> h = z' >>> h
      · rw [insert_eq_of_mem (e.mpr hc)]
        have : ¬ h ≤ msbx z z' := fun hh => (shr_ne_iff (Nat.ne_of_gt hzz) h).mpr hh hc
        simp [this]
      · rw [card_insert_of_notMem (fun hm => hc (e.mp hm))]
        have : h ≤ msbx z z' := (shr_ne_iff (Nat.ne_of_gt hzz) h).mp hc
        simp [this]

theorem countP_le_split (ds : List ℕ) (j : ℕ) :
    ds.countP (fun d => decide (j ≤ d)) =
      ds.countP (fun d => decide (j + 1 ≤ d)) + ds.count j := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    by_cases h1 : d = j
    · subst h1; simp; omega
    · by_cases h2 : j < d
      · simp [h1, show j ≤ d by omega, show j + 1 ≤ d by omega]; omega
      · simp [h1, show ¬ j ≤ d by omega, show ¬ j + 1 ≤ d by omega]

theorem nodes_gaps (zs : List ℕ) (hs : zs.Pairwise (· > ·)) (hne : zs ≠ []) (j : ℕ) :
    nodes zs.toFinset j = (gapsR zs).count j := by
  unfold nodes
  rw [bc_gaps zs hs hne, bc_gaps zs hs hne, countP_le_split]
  omega

end Proof

namespace Proof

open Finset

/-! ### Covered nodes -/

/-- The block of value `c` at level `j + 1`. -/
def blk (S : Finset ℕ) (j c : ℕ) : Finset ℕ := S.filter (fun x => x >>> (j + 1) = c)

/-- The block splits at bit `j`. -/
def bsplit (S : Finset ℕ) (j c : ℕ) : Prop :=
  ∃ x ∈ blk S j c, ∃ y ∈ blk S j c, x >>> j ≠ y >>> j

/-- The block contains a doubled pair. -/
def bdbl (S : Finset ℕ) (j c : ℕ) : Prop :=
  ∃ x ∈ blk S j c, ∃ y ∈ blk S j c, x ≠ y ∧ x >>> 1 = y >>> 1

theorem covP_iff (S : Finset ℕ) (j x : ℕ) (hx : x ∈ S) :
    covP S j x ↔ bsplit S j (x >>> (j + 1)) ∧ bdbl S j (x >>> (j + 1)) := by
  unfold covP bsplit bdbl blk
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨y, hy, e1, e2⟩, ⟨y2, hy2, w, hw, e3, e4, e5⟩⟩
    have hw' : w >>> (j + 1) = x >>> (j + 1) := by
      rw [← e5, Nat.add_comm j 1, Nat.shiftRight_add, Nat.shiftRight_add, e4]
    exact ⟨⟨y, ⟨hy, e1⟩, x, ⟨hx, rfl⟩, e2⟩, ⟨y2, ⟨hy2, e5⟩, w, ⟨hw, hw'⟩, e3, e4⟩⟩
  · rintro ⟨⟨x1, ⟨hx1, e1⟩, y1, ⟨hy1, e2⟩, e3⟩, ⟨y, ⟨hy, e4⟩, w, ⟨hw, e5⟩, e6, e7⟩⟩
    refine ⟨?_, ⟨y, hy, w, hw, e6, e7, e4⟩⟩
    by_cases hc : x >>> j = x1 >>> j
    · exact ⟨y1, hy1, e2, fun h => e3 (by rw [← hc, h])⟩
    · exact ⟨x1, hx1, e1, fun h => hc h.symm⟩

open Classical in
theorem cov_eq_blocks (S : Finset ℕ) (j : ℕ) :
    cov S j = ((S.image (· >>> (j + 1))).filter (fun c => bsplit S j c ∧ bdbl S j c)).card := by
  unfold cov
  congr 1
  ext c
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (covP_iff S j x hx).mp hp⟩
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨x, ⟨hx, (covP_iff S j x hx).mpr hp⟩, rfl⟩

/-- One step of the segment scan computing the covered nodes at bit `j`. -/
def covStep (j : ℕ) (st : Bool × Bool × ℕ) (d : ℕ) : Bool × Bool × ℕ :=
  if j < d then (false, false, st.2.2 + if st.1 && st.2.1 then 1 else 0)
  else (st.1 || decide (d = j), st.2.1 || decide (d = 0), st.2.2)

theorem covStep_lt {j d : ℕ} (st : Bool × Bool × ℕ) (h : j < d) :
    covStep j st d = (false, false, st.2.2 + if st.1 && st.2.1 then 1 else 0) := by
  unfold covStep; rw [if_pos h]

theorem covStep_ge {j d : ℕ} (st : Bool × Bool × ℕ) (h : ¬ j < d) :
    covStep j st d = (st.1 || decide (d = j), st.2.1 || decide (d = 0), st.2.2) := by
  unfold covStep; rw [if_neg h]

/-- Closing the last segment. -/
def covFin (st : Bool × Bool × ℕ) : ℕ := st.2.2 + if st.1 && st.2.1 then 1 else 0

/-- The number of covered nodes, from the gaps. -/
def covCount (j : ℕ) (ds : List ℕ) : ℕ := covFin (ds.foldl (covStep j) (false, false, 0))

open Classical in
/-- Generalized count, with extra flags on the head block. -/
noncomputable def covG (S : Finset ℕ) (j hd : ℕ) (fj f0 : Bool) : ℕ :=
  ((S.image (· >>> (j + 1))).filter (fun c =>
    if c = hd then ((fj = true ∨ bsplit S j c) ∧ (f0 = true ∨ bdbl S j c))
    else (bsplit S j c ∧ bdbl S j c))).card

theorem blk_insert_ne {T : Finset ℕ} {j c z : ℕ} (h : z >>> (j + 1) ≠ c) :
    blk (insert z T) j c = blk T j c := by
  unfold blk; rw [filter_insert, if_neg h]

theorem blk_insert_eq {T : Finset ℕ} {j z : ℕ} :
    blk (insert z T) j (z >>> (j + 1)) = insert z (blk T j (z >>> (j + 1))) := by
  unfold blk; rw [filter_insert, if_pos rfl]

theorem bsplit_singleton_of_blk {S : Finset ℕ} {j c z : ℕ} (h : blk S j c = {z}) :
    ¬ bsplit S j c := by
  rintro ⟨x, hx, y, hy, e⟩; rw [h, mem_singleton] at hx hy; subst hx; subst hy; exact e rfl

theorem bdbl_singleton_of_blk {S : Finset ℕ} {j c z : ℕ} (h : blk S j c = {z}) :
    ¬ bdbl S j c := by
  rintro ⟨x, hx, y, hy, e, -⟩; rw [h, mem_singleton] at hx hy; subst hx; subst hy; exact e rfl

theorem bsplit_congr {S T : Finset ℕ} {j c : ℕ} (h : blk S j c = blk T j c) :
    bsplit S j c ↔ bsplit T j c := by unfold bsplit; rw [h]

theorem bdbl_congr {S T : Finset ℕ} {j c : ℕ} (h : blk S j c = blk T j c) :
    bdbl S j c ↔ bdbl T j c := by unfold bdbl; rw [h]

theorem shr_le_shr_of_le {a b : ℕ} (h : a ≤ b) (k : ℕ) : a >>> k ≤ b >>> k := shr_mono h k

theorem or_aux (a b p q r t : Prop) :
    ((a ∨ p) ∨ q) ∧ ((b ∨ r) ∨ t) ↔ (a ∨ q ∨ p) ∧ (b ∨ t ∨ r) := by tauto

theorem covG_gaps (j : ℕ) (zs : List ℕ) (hs : zs.Pairwise (· > ·)) (z : ℕ) (rest : List ℕ)
    (hz : zs = z :: rest) (fj f0 : Bool) (c : ℕ) :
    covFin ((gapsR zs).foldl (covStep j) (fj, f0, c)) =
      c + covG zs.toFinset j (z >>> (j + 1)) fj f0 := by
  classical
  induction rest generalizing zs z fj f0 c with
  | nil =>
    subst hz
    have hb : blk {z} j (z >>> (j + 1)) = {z} := by
      unfold blk; rw [filter_singleton, if_pos rfl]
    have h1 := bsplit_singleton_of_blk hb
    have h2 := bdbl_singleton_of_blk hb
    simp only [gapsR, List.foldl_nil, covFin, covG, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, image_singleton]
    rw [filter_singleton]
    by_cases g1 : fj = true <;> by_cases g2 : f0 = true <;> simp [g1, g2, h1, h2]
  | cons z' rest' ih =>
    subst hz
    rw [List.pairwise_cons] at hs
    have hzz : z' < z := hs.1 z' (by simp)
    have hne : z ≠ z' := Nat.ne_of_gt hzz
    have hT : ∀ t ∈ (z' :: rest').toFinset, t ≤ z' := by
      intro t ht
      rw [List.mem_toFinset] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs.2).1 t ht |>.le
    set T := (z' :: rest').toFinset with hTdef
    have hz'T : z' ∈ T := by simp [T]
    have hS : (z :: z' :: rest').toFinset = insert z T := by simp [T]
    rw [gapsR, List.foldl_cons, hS]
    have e := mem_image_shr_iff (T := T) hz'T hT hzz (j + 1)
    by_cases hd : j < msbx z z'
    · -- z is alone in its block
      rw [covStep_lt _ hd, ih (z' :: rest') hs.2 z' rfl]
      have hc : z >>> (j + 1) ≠ z' >>> (j + 1) :=
        (shr_ne_iff hne (j + 1)).mpr (by omega)
      have hnm : z >>> (j + 1) ∉ T.image (· >>> (j + 1)) := fun hm => hc (e.mp hm)
      have hbz : blk (insert z T) j (z >>> (j + 1)) = {z} := by
        rw [blk_insert_eq]
        have : blk T j (z >>> (j + 1)) = ∅ := by
          unfold blk; rw [filter_eq_empty_iff]
          intro x hx ex; exact hnm (mem_image.mpr ⟨x, hx, ex⟩)
        rw [this]; rfl
      have key : covG (insert z T) j (z >>> (j + 1)) fj f0 =
          (if (fj && f0) = true then 1 else 0) + covG T j (z' >>> (j + 1)) false false := by
        unfold covG
        rw [image_insert, filter_insert]
        have hfilt : ((T.image (· >>> (j + 1))).filter (fun c' =>
              if c' = z >>> (j + 1) then ((fj = true ∨ bsplit (insert z T) j c') ∧
                (f0 = true ∨ bdbl (insert z T) j c'))
              else (bsplit (insert z T) j c' ∧ bdbl (insert z T) j c'))) =
            ((T.image (· >>> (j + 1))).filter (fun c' =>
              if c' = z' >>> (j + 1) then ((false = true ∨ bsplit T j c') ∧
                (false = true ∨ bdbl T j c'))
              else (bsplit T j c' ∧ bdbl T j c'))) := by
          apply filter_congr
          intro c' hc'
          have hne' : c' ≠ z >>> (j + 1) := fun h => hnm (h ▸ hc')
          have hb := blk_insert_ne (T := T) (j := j) (Ne.symm hne')
          rw [if_neg hne', bsplit_congr hb, bdbl_congr hb]
          by_cases hh : c' = z' >>> (j + 1)
          · rw [if_pos hh]; simp
          · rw [if_neg hh]
        rw [hfilt]
        have hP : (if z >>> (j + 1) = z >>> (j + 1) then
              ((fj = true ∨ bsplit (insert z T) j (z >>> (j + 1))) ∧
                (f0 = true ∨ bdbl (insert z T) j (z >>> (j + 1))))
            else (bsplit (insert z T) j (z >>> (j + 1)) ∧ bdbl (insert z T) j (z >>> (j + 1))))
            ↔ (fj && f0) = true := by
          rw [if_pos rfl]
          simp [bsplit_singleton_of_blk hbz, bdbl_singleton_of_blk hbz]
        by_cases hq : (fj && f0) = true
        · rw [if_pos (hP.mpr hq), card_insert_of_notMem (fun hm => hnm (mem_filter.mp hm).1),
            if_pos hq]; omega
        · rw [if_neg (fun h => hq (hP.mp h)), if_neg hq]; omega
      rw [key, ← hTdef]
      simp only
      omega
    · -- z joins the block of z'
      rw [covStep_ge _ hd, ih (z' :: rest') hs.2 z' rfl]
      have hc : z >>> (j + 1) = z' >>> (j + 1) := by
        by_contra hc; exact hd (by have := (shr_ne_iff hne (j + 1)).mp hc; omega)
      have hm : z >>> (j + 1) ∈ T.image (· >>> (j + 1)) := e.mpr hc
      unfold covG
      rw [image_insert, insert_eq_of_mem hm, hc, ← hTdef]
      congr 2
      apply filter_congr
      intro c' hc'
      by_cases hcc : c' = z' >>> (j + 1)
      · subst hcc
        rw [if_pos rfl, if_pos rfl]
        have hb : blk (insert z T) j (z' >>> (j + 1)) = insert z (blk T j (z' >>> (j + 1))) := by
          rw [← hc]; exact blk_insert_eq
        have hz'b : z' ∈ blk T j (z' >>> (j + 1)) := by unfold blk; simp [hz'T]
        have hbT : ∀ y ∈ blk T j (z' >>> (j + 1)), y ≤ z' := fun y hy =>
          hT y (mem_filter.mp hy).1
        -- split
        have hsplit : bsplit (insert z T) j (z' >>> (j + 1)) ↔
            bsplit T j (z' >>> (j + 1)) ∨ decide (msbx z z' = j) = true := by
          unfold bsplit; rw [hb]
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨x, hx, y, hy, exy⟩
            rw [mem_insert] at hx hy
            by_cases hj : msbx z z' = j
            · exact Or.inr hj
            left
            have hzj : z >>> j = z' >>> j := by
              by_contra h; exact hj (by have := (shr_ne_iff hne j).mp h; omega)
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact absurd rfl exy
            · exact ⟨z', hz'b, y, hy, by rwa [← hzj]⟩
            · exact ⟨x, hx, z', hz'b, by rwa [← hzj]⟩
            · exact ⟨x, hx, y, hy, exy⟩
          · rintro (⟨x, hx, y, hy, exy⟩ | hj)
            · exact ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, exy⟩
            · exact ⟨z, mem_insert_self _ _, z', mem_insert_of_mem hz'b,
                (shr_ne_iff hne j).mpr (by omega)⟩
        have hdbl : bdbl (insert z T) j (z' >>> (j + 1)) ↔
            bdbl T j (z' >>> (j + 1)) ∨ decide (msbx z z' = 0) = true := by
          unfold bdbl; rw [hb]
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨x, hx, y, hy, nxy, exy⟩
            rw [mem_insert] at hx hy
            by_cases h0 : msbx z z' = 0
            · exact Or.inr h0
            left
            have hz1 : z >>> 1 ≠ z' >>> 1 := (shr_ne_iff hne 1).mpr (by omega)
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact absurd rfl nxy
            · exfalso
              have h1 := shr_mono (hbT y hy) 1
              have h2 := shr_mono hzz.le 1
              exact hz1 (by omega)
            · exfalso
              have h1 := shr_mono (hbT x hx) 1
              have h2 := shr_mono hzz.le 1
              exact hz1 (by omega)
            · exact ⟨x, hx, y, hy, nxy, exy⟩
          · rintro (⟨x, hx, y, hy, nxy, exy⟩ | h0)
            · exact ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, nxy, exy⟩
            · refine ⟨z, mem_insert_self _ _, z', mem_insert_of_mem hz'b, hne, ?_⟩
              by_contra h; exact absurd ((shr_ne_iff hne 1).mp h) (by omega)
        rw [hsplit, hdbl]
        dsimp only
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact or_aux _ _ _ _ _ _
      · have hne' : c' ≠ z >>> (j + 1) := by rw [hc]; exact hcc
        have hb := blk_insert_ne (T := T) (j := j) (Ne.symm hne')
        rw [if_neg hcc, if_neg hcc, bsplit_congr hb, bdbl_congr hb]

theorem cov_gaps (zs : List ℕ) (hs : zs.Pairwise (· > ·)) (hne : zs ≠ []) (j : ℕ) :
    cov zs.toFinset j = covCount j (gapsR zs) := by
  classical
  obtain ⟨z, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold covCount
  rw [covG_gaps j _ hs z rest rfl false false 0, zero_add, cov_eq_blocks]
  unfold covG
  congr 1
  apply filter_congr
  intro c _
  split_ifs <;> simp

end Proof
