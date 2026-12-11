import Proof.UpNum

/-!
# Upper bound, part 5: a `Σ₂` check for the existence of a closer fitting query

The certificate `c = (B, C₁, C₂, f₁, f₂, P)` proposes the body `B` of a fitting query with the
answer variables of `q`, cores `C₁` of `q` and `C₂` of `q'` with homomorphisms `f₁`, `f₂` into
them, and homomorphisms `P` of `B` into the positive examples. The universal certificate
`d = (h₁, h₂, h₃, j, g, m)` tries endomorphisms of `C₁`, `C₂`, `B`, a homomorphism of `B` into
the negative example `j`, and a partial renaming `m` of the variables of `C₂`.
-/

namespace Problem.Up

open Finset

abbrev Cert1 := List RA × List RA × List RA × Map × Map × List Map
abbrev Cert2 := Map × Map × Map × ℕ × Map × Map

def c1R (r : RawInst) (c : Cert1) : Bool :=
  inLangR r (qh r) c.1 && c.2.1.all (fun a => decide (a ∈ qb r)) &&
    c.2.2.1.all (fun a => decide (a ∈ cb r)) &&
    homR c.2.2.2.1 (qh r) (qb r) (qh r) c.2.1 && homR c.2.2.2.2.1 (ch r) (cb r) (ch r) c.2.2.1 &&
    decide (c.2.2.2.2.2.length = (posR r).length) &&
    ((posR r).zip c.2.2.2.2.2).all (fun ep => homR ep.2 (qh r) c.1 ep.1.2 ep.1.1)

def validR (r : RawInst) (m : Map) : Bool :=
  decide (m.map Prod.fst).Nodup && decide (m.map Prod.snd).Nodup &&
    ((ch r).zip (qh r)).all (fun uv => decide (uv ∈ m))

def sdR (C₁ B : List RA) : ℕ :=
  ((dd C₁).filter fun a => !decide (a ∈ B)).length + ((dd B).filter fun a => !decide (a ∈ C₁)).length

def cntR (m : Map) (C₁ C₂ : List RA) : ℕ :=
  ((dd C₂).filter fun a =>
    a.2.all (fun u => decide (u ∈ m.map Prod.fst)) && decide (renR m a ∈ C₁)).length

def negAt (r : RawInst) (j : ℕ) : RawEx := (negR r).getD j ([], [])

def c2R (r : RawInst) (c : Cert1) (d : Cert2) : Bool :=
  coreR d.1 (qh r) c.2.1 && coreR d.2.1 (ch r) c.2.2.1 && coreR d.2.2.1 (qh r) c.1 &&
    (!decide (d.2.2.2.1 < (negR r).length) ||
      !homR d.2.2.2.2.1 (qh r) c.1 (negAt r d.2.2.2.1).2 (negAt r d.2.2.2.1).1) &&
    (!validR r d.2.2.2.2.2 || decide (sdR c.2.1 c.1 + 2 * cntR d.2.2.2.2.2 c.2.1 c.2.2.1 <
      (dd c.2.1).length + (dd c.2.2.1).length))

def checkC (r : RawInst) (c : Cert1) (d : Cert2) : Bool := baseR r && c1R r c && c2R r c d

/-- Smallness of the universal certificate. -/
def Small2 (r : RawInst) (c : Cert1) (d : Cert2) : Prop :=
  Small (qh r ++ adomR c.2.1) (qh r ++ adomR c.2.1) d.1 ∧
    Small (ch r ++ adomR c.2.2.1) (ch r ++ adomR c.2.2.1) d.2.1 ∧
    Small (qh r ++ adomR c.1) (qh r ++ adomR c.1) d.2.2.1 ∧ d.2.2.2.1 ≤ (negR r).length ∧
    Small (qh r ++ adomR c.1) (allNums r) d.2.2.2.2.1 ∧
    Small (ch r ++ adomR c.2.2.1) (qh r ++ adomR c.2.1) d.2.2.2.2.2

/-- The existence of a closer fitting query. -/
def Main (x : Instance) : Prop :=
  ∃ p, x.InLanguage p ∧ Fits p x.pos x.neg ∧ ProxLT x.query p x.candidate

/-! ### Counting with raw lists -/

lemma sdR_eq (C₁ B : List RA) : sdR C₁ B = val (fs C₁) (fs B) (fun x => x) := by
  unfold sdR val
  have himg : (fs B).image (Atom.rename fun x => x) = fs B := by
    conv_rhs => rw [← Finset.image_id (s := fs B)]
    exact Finset.image_congr fun α _ => Atom.rename_id' α
  rw [himg, card_union_of_disjoint disjoint_sdiff_sdiff, length_filter_dd_eq_card,
    length_filter_dd_eq_card]
  congr 1 <;> (congr 1; ext α; simp only [Finset.mem_filter, Finset.mem_sdiff, Bool.not_eq_true',
    decide_eq_false_iff_not]; rw [← toAtom_mem_fs]; rfl)

lemma cntR_eq (m : Map) (C₁ C₂ : List RA) :
    cntR m C₁ C₂ = ((fs C₂).filter fun α =>
      (∀ u ∈ α.args, u ∈ m.map Prod.fst) ∧ α.rename (lk m) ∈ fs C₁).card := by
  unfold cntR
  rw [length_filter_dd_eq_card]
  congr 1; ext α
  simp only [Finset.mem_filter, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  apply and_congr_right; intro
  apply and_congr_right; intro
  rw [← toAtom_mem_fs]; rfl

lemma cntR_le (m : Map) (C₁ C₂ : List RA) (ρ : Equiv.Perm ℕ)
    (hρ : ∀ u ∈ m.map Prod.fst, ρ u = lk m u) :
    cntR m C₁ C₂ ≤ (fs C₁ ∩ (fs C₂).image (Atom.rename ρ)).card := by
  rw [cntR_eq]
  apply card_le_card_of_injOn (Atom.rename ρ)
  · intro α hα
    simp only [coe_filter, Set.mem_ofPred_eq] at hα
    have e : α.rename ρ = α.rename (lk m) := Atom.rename_congr fun u hu => hρ u (hα.2.1 u hu)
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_image]
    exact ⟨e ▸ hα.2.2, α, hα.1, rfl⟩
  · intro α _ β _ e
    exact Atom.rename_injective_of_injective ρ.injective e

lemma cntR_ge (m : Map) (C₁ C₂ : List RA) (ρ : Equiv.Perm ℕ)
    (hρ : ∀ u ∈ m.map Prod.fst, ρ u = lk m u)
    (hk : ∀ u ∈ adom (fs C₂), ρ u ∈ adom (fs C₁) → u ∈ m.map Prod.fst) :
    (fs C₁ ∩ (fs C₂).image (Atom.rename ρ)).card ≤ cntR m C₁ C₂ := by
  rw [cntR_eq]
  refine le_trans (card_le_card (t := ((fs C₂).filter (fun α => (∀ u ∈ α.args, u ∈ m.map Prod.fst) ∧
      α.rename (lk m) ∈ fs C₁)).image (Atom.rename ρ)) ?_) card_image_le
  intro β hβ
  obtain ⟨hβ1, hβ2⟩ := mem_inter.1 hβ
  obtain ⟨α, hα, rfl⟩ := mem_image.1 hβ2
  have hargs : ∀ u ∈ α.args, u ∈ m.map Prod.fst := fun u hu =>
    hk u (mem_adom.2 ⟨α, hα, hu⟩) (mem_adom.2 ⟨_, hβ1, by simp [hu]⟩)
  have e : α.rename ρ = α.rename (lk m) := Atom.rename_congr fun u hu => hρ u (hargs u hu)
  exact mem_image.2 ⟨α, mem_filter.2 ⟨hα, hargs, e ▸ hβ1⟩, rfl⟩

/-! ### Soundness of the check -/

lemma small_nil (K V : List ℕ) : Small K V [] := ⟨by simp, by simp⟩

lemma isCoreOf_of_raw {t : List ℕ} {F C : List RA} {f : Map} (hsub : ∀ a ∈ C, a ∈ F)
    (hcore : IsCoreEx (fs C, t)) (hf : homR f t F t C = true) :
    IsCoreOf (fs C) ⟨t, F.map toAtom⟩ := by
  refine ⟨fun α hα => ?_, hcore, ⟨lk f, homR_iff.1 hf⟩, ⟨fun x => x, IsHom.id_of_subset ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := mem_fs.1 hα
    exact (toAtom_mem_fs.2 (hsub a ha))
  · intro α hα
    obtain ⟨a, ha, rfl⟩ := mem_fs.1 hα
    exact toAtom_mem_fs.2 (hsub a ha)

lemma isCoreOf_self {t : List ℕ} {B : List RA} (hcore : IsCoreEx (fs B, t)) :
    IsCoreOf (fs B) ⟨t, B.map toAtom⟩ :=
  ⟨subset_rfl, hcore, ⟨fun x => x, IsHom.id_of_subset subset_rfl⟩,
    ⟨fun x => x, IsHom.id_of_subset subset_rfl⟩⟩

theorem checkC_sound {r : RawInst} (c : Cert1) (hc : ∀ d, Small2 r c d → checkC r c d = true) :
    (instOf r).WellFormed ∧ (instOf r).InLanguage (instOf r).candidate ∧ Main (instOf r) := by
  classical
  obtain ⟨B, C₁, C₂, f₁, f₂, P⟩ := c
  have h0 := hc ([], [], [], 0, [], []) ⟨small_nil _ _, small_nil _ _, small_nil _ _,
    Nat.zero_le _, small_nil _ _, small_nil _ _⟩
  simp only [checkC, Bool.and_eq_true] at h0
  obtain ⟨⟨hbase, hc1⟩, -⟩ := h0
  obtain ⟨hWF, hIL⟩ := baseR_iff.1 hbase
  simp only [c1R, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc1
  obtain ⟨⟨⟨⟨⟨⟨hBIL, hC₁sub⟩, hC₂sub⟩, hf₁⟩, hf₂⟩, hPlen⟩, hP⟩ := hc1
  have hPlen' : P.length = (posR r).length := hPlen
  -- the second-level conditions, for one component at a time
  have hcore1 : IsCoreEx (fs C₁, qh r) := isCoreEx_of_coreR fun m hm => by
    have := hc (m, [], [], 0, [], []) ⟨hm, small_nil _ _, small_nil _ _, Nat.zero_le _,
      small_nil _ _, small_nil _ _⟩
    simp only [checkC, c2R, Bool.and_eq_true] at this
    exact this.2.1.1.1.1
  have hcore2 : IsCoreEx (fs C₂, ch r) := isCoreEx_of_coreR fun m hm => by
    have := hc ([], m, [], 0, [], []) ⟨small_nil _ _, hm, small_nil _ _, Nat.zero_le _,
      small_nil _ _, small_nil _ _⟩
    simp only [checkC, c2R, Bool.and_eq_true] at this
    exact this.2.1.1.1.2
  have hcoreB : IsCoreEx (fs B, qh r) := isCoreEx_of_coreR fun m hm => by
    have := hc ([], [], m, 0, [], []) ⟨small_nil _ _, small_nil _ _, hm, Nat.zero_le _,
      small_nil _ _, small_nil _ _⟩
    simp only [checkC, c2R, Bool.and_eq_true] at this
    exact this.2.1.1.2
  have hC₁core : IsCoreOf (fs C₁) (instOf r).query := isCoreOf_of_raw hC₁sub hcore1 hf₁
  have hC₂core : IsCoreOf (fs C₂) (instOf r).candidate := isCoreOf_of_raw hC₂sub hcore2 hf₂
  set p : CQ := ⟨qh r, B.map toAtom⟩
  have hBcore : IsCoreOf (fs B) p := isCoreOf_self hcoreB
  refine ⟨hWF, hIL, p, inLangR_iff.1 hBIL, ⟨fun e he => ?_, fun e he => ?_⟩, ?_⟩
  · -- positive examples
    rw [instOf_pos, List.mem_map] at he
    obtain ⟨e, he, rfl⟩ := he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hmem : ((posR r)[i], P[i]'(by omega)) ∈ (posR r).zip P := by
      have : ((posR r).zip P)[i]'(by simp; omega) = ((posR r)[i], P[i]'(by omega)) := by simp
      rw [← this]; exact List.getElem_mem _
    exact answers_raw.2 ⟨_, homR_iff.1 (hP _ hmem)⟩
  · -- negative examples
    rw [instOf_neg, List.mem_map] at he
    obtain ⟨e, he, rfl⟩ := he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rintro hans
    obtain ⟨f, hf⟩ := answers_raw.1 hans
    have hsmall : Small (qh r ++ adomR B) (allNums r) (mapOf f (qh r ++ adomR B)) :=
      small_mapOf fun u hu => by
        have := isHom_values hf hu
        refine ex_sub (List.mem_append_right _ he) ?_
        rcases List.mem_append.1 this with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (adomR_subset_numsF h)
    have := hc ([], [], [], j, mapOf f (qh r ++ adomR B), []) ⟨small_nil _ _, small_nil _ _,
      small_nil _ _, hj.le, hsmall, small_nil _ _⟩
    simp only [checkC, c2R, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    have hnegAt : negAt r j = (negR r)[j] := by simp [negAt, hj]
    rw [hnegAt, homR_iff.2 (isHom_mapOf hf)] at this
    simp [hj] at this
  · -- the edit distances
    rw [proxLT_iff]
    have hle : editDist (instOf r).query p ≤ sdR C₁ B := by
      rw [sdR_eq]
      exact Nat.sInf_le ⟨fs C₁, fs B, 1, hC₁core, hBcore, by simp [p, instOf_query], rfl⟩
    -- an admissible renaming for the candidate
    have hqnd : (qh r).Nodup := hWF.1.2.1
    have hcnd : (ch r).Nodup := hIL.1.2.1
    have hclen : (ch r).length = (qh r).length := hIL.1.1
    obtain ⟨ρ₀, hρ₀⟩ := exists_perm_map_eq hqnd hcnd hclen
    have hne : (editDistValues (instOf r).query (instOf r).candidate).Nonempty :=
      ⟨_, fs C₁, fs C₂, ρ₀, hC₁core, hC₂core, hρ₀, rfl⟩
    have hmem := Nat.sInf_mem hne
    rw [editDistValues_eq hC₁core hC₂core] at hmem
    obtain ⟨ρ, hρ, hval⟩ := hmem
    have hval' : editDist (instOf r).query (instOf r).candidate = val (fs C₁) (fs C₂) ρ := by
      unfold editDist; rw [editDistValues_eq hC₁core hC₂core]; exact hval
    rw [hval']
    -- the restriction of `ρ`
    set K := dd ((ch r ++ adomR C₂).filter fun u => decide (ρ u ∈ qh r ++ adomR C₁))
    set m := mapOf ρ K
    have hkeys : m.map Prod.fst = K := by simp [m, mapOf, List.map_map, Function.comp_def]
    have hsmall : Small (ch r ++ adomR C₂) (qh r ++ adomR C₁) m := by
      refine ⟨fun pr hpr => ?_, ?_⟩
      · simp only [m, mapOf, List.mem_map] at hpr
        obtain ⟨u, hu, rfl⟩ := hpr
        rw [mem_dd, List.mem_filter, decide_eq_true_eq] at hu
        exact hu
      · simp only [m, mapOf, List.length_map]
        exact (List.eraseDupsBy_sublist _).length_le.trans (List.length_filter_le _ _)
    have hvalid : validR r m = true := by
      simp only [validR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨by rw [hkeys]; exact nodup_dd _, ?_⟩, fun uv huv => ?_⟩
      · simp only [m, mapOf, List.map_map, Function.comp_def]
        exact (nodup_dd _).map ρ.injective
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huv
        have hi1 : i < (ch r).length := by simp at hi; omega
        have hi2 : i < (qh r).length := by simp at hi; omega
        simp only [List.getElem_zip]
        have hρi : ρ (ch r)[i] = (qh r)[i] := by
          have hρ' : (ch r).map ρ = qh r := hρ
          have := List.getElem_of_eq hρ' (by simpa using hi1)
          simpa using this
        have hK : (ch r)[i] ∈ K := by
          rw [mem_dd, List.mem_filter, hρi]
          exact ⟨List.mem_append_left _ (List.getElem_mem _),
            decide_eq_true (List.mem_append_left _ (List.getElem_mem _))⟩
        rw [← hρi]
        simp only [m, mapOf, List.mem_map]
        exact ⟨_, hK, rfl⟩
    have := hc ([], [], [], 0, [], m) ⟨small_nil _ _, small_nil _ _, small_nil _ _, Nat.zero_le _,
      small_nil _ _, hsmall⟩
    simp only [checkC, c2R, Bool.and_eq_true, hvalid, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at this
    have hlt := this.2.2
    have hagree : ∀ u ∈ m.map Prod.fst, ρ u = lk m u := fun u hu => by
      rw [hkeys] at hu; exact (lk_mapOf ρ hu).symm
    have hcnt : cntR m C₁ C₂ = (fs C₁ ∩ (fs C₂).image (Atom.rename ρ)).card := by
      apply le_antisymm (cntR_le m C₁ C₂ ρ hagree)
      apply cntR_ge m C₁ C₂ ρ hagree
      intro u hu hρu
      rw [hkeys, mem_dd, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_append_right _ (mem_adomR.2 hu),
        List.mem_append_right _ (mem_adomR.2 hρu)⟩
    have hsum := val_add_inter (fs C₁) (fs C₂) ρ
    rw [length_dd_eq_card, length_dd_eq_card] at hlt
    omega

end Problem.Up

namespace Problem.Up

open Finset

/-- A permutation fixing `Fixed` and moving `All` below `M + |All|`. -/
lemma exists_perm_small (Fixed All : Finset ℕ) (M : ℕ) (hF : ∀ v ∈ Fixed, v < M) :
    ∃ π : Equiv.Perm ℕ, (∀ v ∈ Fixed, π v = v) ∧ ∀ v ∈ All, π v < M + All.card := by
  classical
  set Other := (All \ Fixed).toList
  let π₀ : ℕ → ℕ := fun v => if v ∈ Fixed then v else M + Other.idxOf v
  have hinj : Set.InjOn π₀ ((Fixed ∪ All : Finset ℕ) : Set ℕ) := by
    intro v hv w hw e
    simp only [coe_union, Set.mem_union, mem_coe] at hv hw
    simp only [π₀] at e
    by_cases h1 : v ∈ Fixed <;> by_cases h2 : w ∈ Fixed <;> simp only [h1, h2, ite_true,
      ite_false] at e
    · exact e
    · have := hF v h1; omega
    · have := hF w h2; omega
    · have hv' : v ∈ Other := by simp [Other, hv.resolve_left h1, h1]
      have hw' : w ∈ Other := by simp [Other, hw.resolve_left h2, h2]
      exact (List.idxOf_inj hv').1 (by omega)
  obtain ⟨π, hπ⟩ := exists_perm_extend _ π₀ hinj
  refine ⟨π, fun v hv => by rw [hπ v (by simp [hv])]; simp [π₀, hv], fun v hv => ?_⟩
  rw [hπ v (by simp [hv])]
  simp only [π₀]
  split_ifs with h
  · have := hF v h; omega
  · have hv' : v ∈ Other := by simp [Other, hv, h]
    have h1 := List.idxOf_lt_length_of_mem hv'
    have h2 : Other.length ≤ All.card := by
      simp only [Other, length_toList]; exact card_le_card sdiff_subset
    omega

def Small1 (r : RawInst) (c : Cert1) : Prop :=
  (∀ a ∈ c.2.1, a ∈ qb r) ∧ c.2.1.length ≤ (qb r).length ∧
    (∀ a ∈ c.2.2.1, a ∈ cb r) ∧ c.2.2.1.length ≤ (cb r).length ∧
    c.1.length ≤ 2 * (qb r).length + (cb r).length ∧ (∀ a ∈ c.1, symOccR r a = true) ∧
    (∀ u ∈ adomR c.1, u < 2 ^ sz r + (adomR c.1).length) ∧
    Small (qh r ++ adomR (qb r)) (allNums r) c.2.2.2.1 ∧
    Small (ch r ++ adomR (cb r)) (allNums r) c.2.2.2.2.1 ∧
    c.2.2.2.2.2.length = (posR r).length ∧
    ∀ p ∈ c.2.2.2.2.2, Small (qh r ++ adomR c.1) (allNums r) p

lemma card_fs_le (F : List RA) : (fs F).card ≤ F.length :=
  (List.toFinset_card_le _).trans (by simp)

lemma rawOf_sub {X : Finset Atom} {F : List RA} (h : X ⊆ fs F) : ∀ a ∈ rawOf X, a ∈ F :=
  fun a ha => toAtom_mem_fs.1 (h (mem_rawOf.1 ha))

lemma length_rawOf_le {X : Finset Atom} {F : List RA} (h : X ⊆ fs F) :
    (rawOf X).length ≤ F.length := by
  rw [length_rawOf]; exact (card_le_card h).trans (card_fs_le F)

lemma adomR_rawOf_sub {X : Finset Atom} {F : List RA} (h : X ⊆ fs F) {u : ℕ}
    (hu : u ∈ adomR (rawOf X)) : u ∈ adomR F := by
  rw [mem_adomR, fs_rawOf] at hu
  exact mem_adomR.2 (adom_mono h hu)

theorem checkC_complete {r : RawInst} (hWF : (instOf r).WellFormed)
    (hIL : (instOf r).InLanguage (instOf r).candidate) (hM : Main (instOf r)) :
    ∃ c, Small1 r c ∧ ∀ d, checkC r c d = true := by
  classical
  obtain ⟨p, hpIL, hpFits, hlt⟩ := hM
  rw [proxLT_iff] at hlt
  have hqnd : (qh r).Nodup := hWF.1.2.1
  obtain ⟨ρp, hρp⟩ := exists_perm_map_eq hqnd hpIL.1.2.1 hpIL.1.1
  obtain ⟨C₁₀, hC₁₀⟩ := exists_core (instOf r).query
  obtain ⟨C₂₀, hC₂₀⟩ := exists_core p
  have hne : (editDistValues (instOf r).query p).Nonempty :=
    ⟨_, C₁₀, C₂₀, ρp, hC₁₀, hC₂₀, hρp, rfl⟩
  obtain ⟨C₁, C₂p, ρ, hC₁, hC₂p, hρ, hn⟩ := Nat.sInf_mem hne
  have hn' : editDist (instOf r).query p = val C₁ C₂p ρ := hn
  obtain ⟨C₂, hC₂⟩ := exists_core (instOf r).candidate
  obtain ⟨ρc, hρc⟩ := exists_perm_map_eq hqnd hIL.1.2.1 hIL.1.1
  have hcle : editDist (instOf r).query (instOf r).candidate ≤ val C₁ C₂ ρc :=
    Nat.sInf_le ⟨C₁, C₂, ρc, hC₁, hC₂, hρc, rfl⟩
  -- the renaming to small variables
  have hC₁sub : C₁ ⊆ fs (qb r) := hC₁.1
  have hC₂sub : C₂ ⊆ fs (cb r) := hC₂.1
  have hFixed : ∀ v ∈ adom C₁ ∪ (qh r).toFinset, v < 2 ^ sz r := by
    intro v hv
    apply lt_two_pow_of_bitLen_le
    apply allNums_bound.1
    rcases mem_union.1 hv with hv | hv
    · exact qb_sub (adomR_subset_numsF (mem_adomR.2 (adom_mono hC₁sub hv)))
    · exact qh_sub (List.mem_toFinset.1 hv)
  obtain ⟨π, hπfix, hπsmall⟩ :=
    exists_perm_small _ (adom (C₂p.image (Atom.rename ρ))) _ hFixed
  set σ : Equiv.Perm ℕ := ρ.trans π with hσ
  set Bset := C₂p.image (Atom.rename σ) with hBset
  have hBset' : Bset = (C₂p.image (Atom.rename ρ)).image (Atom.rename π) := by
    rw [hBset, image_image]
    apply image_congr; intro α _
    simp [σ, Function.comp_def, Atom.rename_rename]
  have hπC₁ : C₁.image (Atom.rename π) = C₁ := by
    conv_rhs => rw [← image_id (s := C₁)]
    apply image_congr; intro α hα
    simp only [id]
    conv_rhs => rw [← Atom.rename_id' α]
    exact Atom.rename_congr fun u hu => hπfix u (mem_union_left _ (mem_adom.2 ⟨α, hα, hu⟩))
  have hπqh : (qh r).map π = qh r := map_eq_self_iff.2 fun u hu => hπfix u (by simp [hu])
  have hσp : p.head.map σ = qh r := by
    have : p.head.map σ = (p.head.map ρ).map π := by simp [σ, List.map_map, Function.comp_def]
    rw [this, hρ]; exact hπqh
  set B := rawOf Bset with hB
  have hfsB : fs B = Bset := fs_rawOf _
  -- the value of `B`
  have hsd : sdR (rawOf C₁) B = editDist (instOf r).query p := by
    rw [sdR_eq, fs_rawOf, hfsB, hn']
    unfold val
    have himg : Bset.image (Atom.rename fun x => x) = Bset := by
      conv_rhs => rw [← image_id (s := Bset)]
      exact image_congr fun α _ => Atom.rename_id' α
    rw [himg, hBset']
    conv_lhs => rw [← hπC₁]
    exact card_symmDiff_image π C₁ (C₂p.image (Atom.rename ρ))
  -- `B` is homomorphically equivalent to `p`
  have hBp : HomTo (Bset, qh r) p.canonical := by
    refine ⟨σ.symm, ?_, fun α hα => ?_⟩
    · rw [← hσp]; simp [List.map_map, Function.comp_def]; rfl
    · obtain ⟨β, hβ, rfl⟩ := mem_image.1 hα
      rw [rename_symm_rename]
      exact hC₂p.1 hβ
  have hpB : HomTo p.canonical (Bset, qh r) := by
    refine hC₂p.2.2.1.trans ⟨σ, ?_, fun α hα => mem_image_of_mem _ hα⟩
    exact hσp
  have hBcore : IsCoreEx (Bset, qh r) := by
    have := hC₂p.2.1.perm σ
    rwa [hσp] at this
  -- homomorphisms into the positive examples
  let Pf : RawEx → Map := fun e =>
    if h : HomTo (fs B, qh r) (fs e.1, e.2) then mapOf (Classical.choose h) (qh r ++ adomR B)
    else []
  have hPf : ∀ e ∈ posR r, homR (Pf e) (qh r) B e.2 e.1 = true ∧
      Small (qh r ++ adomR B) (allNums r) (Pf e) := by
    intro e he
    have hans := hpFits.1 (exOf e) (by rw [instOf_pos]; exact List.mem_map_of_mem he)
    have hh : HomTo (fs B, qh r) (fs e.1, e.2) := by
      rw [hfsB]; exact hBp.trans (answers_iff_homTo.1 hans)
    simp only [Pf, hh, dite_true]
    have hspec := Classical.choose_spec hh
    refine ⟨homR_iff.2 (isHom_mapOf hspec), small_mapOf fun u hu => ?_⟩
    refine ex_sub (List.mem_append_left _ he) ?_
    rcases List.mem_append.1 (isHom_values hspec hu) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (adomR_subset_numsF h)
  -- homomorphisms onto the cores
  obtain ⟨g₁, hg₁⟩ := hC₁.2.2.1
  obtain ⟨g₂, hg₂⟩ := hC₂.2.2.1
  have hg₁' : IsHom (fs (qb r), qh r) (fs (rawOf C₁), qh r) g₁ := by rw [fs_rawOf]; exact hg₁
  have hg₂' : IsHom (fs (cb r), ch r) (fs (rawOf C₂), ch r) g₂ := by rw [fs_rawOf]; exact hg₂
  refine ⟨(B, rawOf C₁, rawOf C₂, mapOf g₁ (qh r ++ adomR (qb r)),
    mapOf g₂ (ch r ++ adomR (cb r)), (posR r).map Pf), ?_, fun d => ?_⟩
  · -- smallness
    refine ⟨rawOf_sub hC₁sub, length_rawOf_le hC₁sub, rawOf_sub hC₂sub, length_rawOf_le hC₂sub,
      ?_, ?_, ?_, small_mapOf fun u hu => ?_, small_mapOf fun u hu => ?_, by simp,
      fun pm hpm => ?_⟩
    · -- the size of `B`
      show B.length ≤ _
      have h1 := val_add_inter C₁ C₂p ρ
      have h2 := val_add_inter C₁ C₂ ρc
      have h3 : (C₁ ∩ C₂p.image (Atom.rename ρ)).card ≤ C₁.card := card_le_card inter_subset_left
      have h4 := card_le_card hC₁sub
      have h5 := card_le_card hC₂sub
      have h6 := card_fs_le (qb r)
      have h7 := card_fs_le (cb r)
      have h8 : B.length = C₂p.card := by
        rw [hB, length_rawOf, hBset,
          card_image_of_injective _ (Atom.rename_injective_of_injective σ.injective)]
      simp only [val] at h1 h2 hn' hcle
      omega
    · intro a ha
      rw [symOccR_iff]
      have ha' := mem_rawOf.1 ha
      obtain ⟨β, hβ, e⟩ := mem_image.1 ha'
      rw [← e, Atom.symbol_rename]
      exact hpIL.2 β (by simpa [CQ.canonical] using hC₂p.1 hβ)
    · show ∀ u ∈ adomR B, u < 2 ^ sz r + (adomR B).length
      intro u hu
      rw [mem_adomR, hfsB, hBset', adom_image_rename] at hu
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
      have := hπsmall w hw
      have hcard : (adom (C₂p.image (Atom.rename ρ))).card ≤ (adomR B).length := by
        have e1 : adom (C₂p.image (Atom.rename ρ)) = (adom Bset).image π.symm := by
          have e0 := adom_image_rename π (C₂p.image (Atom.rename ρ))
          rw [hBset', e0, image_image]
          conv_lhs => rw [← image_id (s := adom (C₂p.image (Atom.rename ρ)))]
          exact image_congr fun v _ => by simp
        rw [e1]
        refine card_image_le.trans ?_
        have e2 : adom Bset = (adomR B).toFinset := by
          ext v; rw [List.mem_toFinset, mem_adomR, hfsB]
        rw [e2]; exact List.toFinset_card_le _
      omega
    · rcases List.mem_append.1 (isHom_values hg₁' hu) with h | h
      · exact qh_sub h
      · exact qb_sub (adomR_subset_numsF (adomR_rawOf_sub hC₁sub h))
    · rcases List.mem_append.1 (isHom_values hg₂' hu) with h | h
      · exact ch_sub h
      · exact cb_sub (adomR_subset_numsF (adomR_rawOf_sub hC₂sub h))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hpm
      exact (hPf e he).2
  · -- the check
    simp only [checkC, c1R, c2R, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨baseR_iff.2 ⟨hWF, hIL⟩, ⟨⟨⟨⟨⟨⟨?_, rawOf_sub hC₁sub⟩, rawOf_sub hC₂sub⟩,
      homR_iff.2 (isHom_mapOf hg₁')⟩, homR_iff.2 (isHom_mapOf hg₂')⟩, by simp⟩, ?_⟩⟩,
      ⟨⟨⟨⟨coreR_of_isCoreEx (by rw [fs_rawOf]; exact hC₁.2.1) _,
        coreR_of_isCoreEx (by rw [fs_rawOf]; exact hC₂.2.1) _⟩,
        coreR_of_isCoreEx (by rw [hfsB]; exact hBcore) _⟩, ?_⟩, ?_⟩⟩
    · -- `B` is in the query language
      rw [inLangR_iff]
      refine ⟨⟨by simp [instOf_query], hqnd, fun v hv => ?_⟩, fun α hα => ?_⟩
      · have hv' : v ∈ adom Bset := by
          rw [← hσp] at hv
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
          have := IsCoreOf.head_subset_adom hC₂p hpIL.1.2.2 w hw
          rw [hBset, adom_image_rename]
          exact mem_image_of_mem _ this
        rw [← hfsB] at hv'
        obtain ⟨β, hβ, hvβ⟩ := mem_adom.1 hv'
        exact ⟨β, by simpa [fs] using hβ, hvβ⟩
      · simp only [List.mem_map] at hα
        obtain ⟨a, ha, rfl⟩ := hα
        have ha' := mem_rawOf.1 ha
        obtain ⟨β, hβ, e⟩ := mem_image.1 ha'
        rw [← e, Atom.symbol_rename]
        exact hpIL.2 β (by simpa [CQ.canonical] using hC₂p.1 hβ)
    · intro ep hep
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hep
      simp only [List.getElem_zip, List.getElem_map]
      exact (hPf _ (List.getElem_mem _)).1
    · -- the negative examples
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      by_cases hj : d.2.2.2.1 < (negR r).length
      · right
        cases hh : homR d.2.2.2.2.1 (qh r) B (negAt r d.2.2.2.1).2 (negAt r d.2.2.2.1).1
        · rfl
        · exfalso
          have hnegAt : negAt r d.2.2.2.1 = (negR r)[d.2.2.2.1] := by simp [negAt, hj]
          rw [hnegAt] at hh
          apply hpFits.2 (exOf (negR r)[d.2.2.2.1])
            (by rw [instOf_neg]; exact List.mem_map_of_mem (List.getElem_mem _))
          exact answers_iff_homTo.2 (hpB.trans (hfsB ▸ ⟨_, homR_iff.1 hh⟩))
      · left; omega
    · -- the renamings of the candidate's core
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      cases hv : validR r d.2.2.2.2.2
      · left; rfl
      right
      set m := d.2.2.2.2.2
      simp only [validR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      obtain ⟨⟨hk, hvals⟩, hhead⟩ := hv
      have hinj : Set.InjOn (lk m) ((m.map Prod.fst).toFinset : Set ℕ) := by
        intro u hu u' hu' e
        simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hu hu'
        have h1 := mem_of_lk hu
        have h2 := mem_of_lk hu'
        have := List.inj_on_of_nodup_map hvals h1 h2 (by simp [e])
        simpa using congrArg Prod.fst this
      obtain ⟨ρ', hρ'⟩ := exists_perm_extend _ _ hinj
      have hagree : ∀ u ∈ m.map Prod.fst, ρ' u = lk m u := fun u hu => hρ' u (by simpa using hu)
      have hρ'valid : (ch r).map ρ' = qh r := by
        have hlen : (ch r).length = (qh r).length := hIL.1.1
        refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
        have hmem : ((ch r)[i]'(by simpa using hi), (qh r)[i]) ∈ m := by
          apply hhead
          have : ((ch r).zip (qh r))[i]'(by simp; omega) = ((ch r)[i]'(by simpa using hi),
            (qh r)[i]) := by simp
          rw [← this]; exact List.getElem_mem _
        simp only [List.getElem_map]
        rw [hagree _ (List.mem_map_of_mem (f := Prod.fst) hmem), lk_of_mem hk hmem]
      have hvalc : editDist (instOf r).query (instOf r).candidate ≤ val C₁ C₂ ρ' :=
        Nat.sInf_le ⟨C₁, C₂, ρ', hC₁, hC₂, hρ'valid, rfl⟩
      have hcnt := cntR_le m (rawOf C₁) (rawOf C₂) ρ' hagree
      rw [fs_rawOf, fs_rawOf] at hcnt
      have hsum := val_add_inter C₁ C₂ ρ'
      rw [length_dd_eq_card, length_dd_eq_card, fs_rawOf, fs_rawOf]
      omega

end Problem.Up
