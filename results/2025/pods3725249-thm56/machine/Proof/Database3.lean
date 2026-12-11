import Proof.Database2

/-!
# The simple walks of the database: count and labels
-/

namespace Proof

open Problem

lemma wpow_add {σ : Type} (β : List σ) (a b : ℕ) : wpow β (a + b) = wpow β a ++ wpow β b := by
  rw [wpow, wpow, wpow, List.replicate_add, List.flatten_append]

lemma wpow_double {σ : Type} (β : List σ) : ∀ L, wpow (β ++ β) L = wpow β (2 * L)
  | 0 => by simp [wpow]
  | L + 1 => by
    rw [wpow_succ, wpow_double β L, show 2 * (L + 1) = 1 + 1 + 2 * L by ring, wpow_add,
      wpow_add]
    simp [wpow]

lemma flatten_wpow {σ τ : Type} (β : List σ) (n : τ → ℕ) :
    ∀ l : List τ, (l.map fun x => wpow β (n x)).flatten = wpow β (l.map n).sum
  | [] => by simp [wpow]
  | x :: l => by simp [flatten_wpow β n l, wpow_add]

namespace DB

variable {c d : ℕ} {αs βs γs : List ℕ} {Hs' : Finset Fact} {Lay : Fact → ℕ} {s0 t0 : ℕ}

lemma src_ne_c (hS : SkelOK Hs' Lay c d) {f : Fact} (hf : f ∈ Hs') : f.src ≠ c := by
  obtain ⟨h, hh⟩ := hS.src f hf; rw [hh]; exact c_ne_vH.symm

lemma tgt_ne_d (hS : SkelOK Hs' Lay c d) {f : Fact} (hf : f ∈ Hs') : f.tgt ≠ d := by
  obtain ⟨h, hh⟩ := hS.tgt f hf; rw [hh]; exact d_ne_vH.symm

lemma src_not_c (hS : SkelOK Hs' Lay c d) {hs : List Fact} (h : ∀ f ∈ hs, f ∈ Hs') :
    c ∉ hs.map Fact.src := by
  intro hc
  obtain ⟨f, hf, he⟩ := List.mem_map.1 hc
  exact src_ne_c hS (h f hf) he

lemma tgt_not_d (hS : SkelOK Hs' Lay c d) {hs : List Fact} (h : ∀ f ∈ hs, f ∈ Hs') :
    d ∉ hs.map Fact.tgt := by
  intro hd
  obtain ⟨f, hf, he⟩ := List.mem_map.1 hd
  exact tgt_ne_d hS (h f hf) he

/-- The simple walks of the skeleton. -/
theorem kwalk (hS : SkelOK Hs' Lay c d) (hst : s0 ≠ t0) {ks : List Fact} :
    ks ∈ swFin (Kskel c d Hs' s0 t0) c d ↔
      ∃ hs ∈ swFin Hs' (vH (off c d) s0) (vH (off c d) t0), ks = aE c d s0 :: (hs ++ [gE c d t0]) := by
  have hST : vH (off c d) s0 ≠ vH (off c d) t0 := fun h => hst (vH_inj.1 h)
  constructor
  · intro hks
    rw [mem_swFin] at hks
    obtain ⟨⟨hw, hne, hs, ht⟩, hK⟩ := hks
    obtain ⟨g, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hg : g = aE c d s0 := by
      rcases mem_Kskel.1 (hK g (by simp)) with h | h | h
      · exact h
      · exfalso; rw [h] at hw; exact c_ne_vH hw.1.symm
      · exact absurd hw.1 (src_ne_c hS h)
    subst hg
    have hw' : IsWalk (vH (off c d) s0) rest d := hw.2
    have hrne : rest ≠ [] := by
      rintro rfl; exact d_ne_vH hw'.symm
    obtain ⟨hs', l, rfl⟩ : ∃ hs' l, rest = hs' ++ [l] :=
      ⟨rest.dropLast, rest.getLast hrne, (List.dropLast_append_getLast hrne).symm⟩
    have hlt : l.tgt = d := by
      have := hw'.getLast_tgt hrne; simpa using this
    have hl : l = gE c d t0 := by
      rcases mem_Kskel.1 (hK l (by simp)) with h | h | h
      · exfalso; rw [h] at hlt; exact d_ne_vH hlt.symm
      · exact h
      · exact absurd hlt (tgt_ne_d hS h)
    subst hl
    rw [isWalk_append] at hw'
    obtain ⟨m, hm1, hm2⟩ := hw'
    have hm : m = vH (off c d) t0 := hm2.1.symm
    subst hm
    have hsrc : (aE c d s0 :: (hs' ++ [gE c d t0])).map Fact.src =
        c :: (hs'.map Fact.src ++ [vH (off c d) t0]) := by simp [aE, gE, Fact.src]
    have htgt : (aE c d s0 :: (hs' ++ [gE c d t0])).map Fact.tgt =
        vH (off c d) s0 :: (hs'.map Fact.tgt ++ [d]) := by simp [aE, gE, Fact.tgt]
    rw [hsrc] at hs
    rw [htgt] at ht
    have hsub : ∀ f ∈ hs', f ∈ Hs' := by
      intro f hf
      rcases mem_Kskel.1 (hK f (by simp [hf])) with h | h | h
      · exfalso
        subst h
        exact (List.nodup_cons.1 hs).1 (List.mem_append_left _ (List.mem_map.2 ⟨_, hf, rfl⟩))
      · exfalso
        subst h
        have := (List.nodup_cons.1 ht).2
        rw [List.nodup_append] at this
        exact this.2.2 d (List.mem_map.2 ⟨_, hf, rfl⟩) d (List.mem_singleton.2 rfl) rfl
      · exact h
    have hhne : hs' ≠ [] := by rintro rfl; exact hST hm1
    refine ⟨hs', mem_swFin.2 ⟨⟨hm1, hhne, ?_, ?_⟩, hsub⟩, rfl⟩
    · exact ((List.nodup_cons.1 hs).2).sublist (List.sublist_append_left _ _)
    · exact ((List.nodup_cons.1 ht).2).sublist (List.sublist_append_left _ _)
  · rintro ⟨hs, hhs, rfl⟩
    rw [mem_swFin] at hhs ⊢
    obtain ⟨⟨hw, hne, hs1, ht1⟩, hH⟩ := hhs
    have hsw : SW (vH (off c d) s0) hs (vH (off c d) t0) := ⟨hw, hne, hs1, ht1⟩
    refine ⟨⟨?_, by simp, ?_, ?_⟩, ?_⟩
    · refine ⟨rfl, ?_⟩
      rw [isWalk_append]
      exact ⟨_, hw, rfl, rfl⟩
    · simp only [List.map_cons, List.map_append, List.map_nil, aE, gE]
      refine List.nodup_cons.2 ⟨?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨src_not_c hS hH, c_ne_vH⟩
      · rw [List.nodup_append]
        refine ⟨hs1, by simp, ?_⟩
        intro x hx y hy hxy
        rw [List.mem_singleton] at hy
        subst hy hxy
        exact hsw.end_not_mem_src hST hx
    · simp only [List.map_cons, List.map_append, List.map_nil, aE, gE]
      refine List.nodup_cons.2 ⟨?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hsw.start_not_mem_tgt hST, d_ne_vH.symm⟩
      · rw [List.nodup_append]
        refine ⟨ht1, by simp, ?_⟩
        intro x hx y hy hxy
        rw [List.mem_singleton] at hy
        subst hy hxy
        exact tgt_not_d hS hH hx
    · intro f hf
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | hf | rfl
      · exact mem_Kskel.2 (Or.inl rfl)
      · exact mem_Kskel.2 (Or.inr (Or.inr (hH f hf)))
      · exact mem_Kskel.2 (Or.inr (Or.inl rfl))

variable (hα : αs ≠ []) (hβ : βs ≠ []) (hγ : γs ≠ []) (hS : SkelOK Hs' Lay c d)
include hα hβ hγ hS

lemma c_mem_V : c ∈ (gTop c d αs βs γs (s0 := s0) (t0 := t0) hα hβ hγ hS).V :=
  ⟨aE c d s0, mem_Kskel.2 (Or.inl rfl), Or.inl rfl⟩

lemma d_mem_V : d ∈ (gTop c d αs βs γs (s0 := s0) (t0 := t0) hα hβ hγ hS).V :=
  ⟨gE c d t0, mem_Kskel.2 (Or.inr (Or.inl rfl)), Or.inr rfl⟩

lemma swFin_Fg_H {f : Fact} (hf : f ∈ Hs') :
    (swFin (Fg c d αs βs γs s0 t0 Lay f) f.src f.tgt).card = 2 ^ Lay f := by
  rw [Fg_H hS hf]
  obtain ⟨h, hh⟩ := hS.src f hf
  obtain ⟨h', hh'⟩ := hS.tgt f hf
  exact card_gadget hβ (hh ▸ notInt_vH h) (hh' ▸ notInt_vH h') (hS.loop f hf) (hS.lay f hf)

/-- **The number of simple walks of the database.** -/
theorem card_db (hst : s0 ≠ t0) :
    (swFin (gTop c d αs βs γs (s0 := s0) (t0 := t0) hα hβ hγ hS).D c d).card =
      ∑ hs ∈ swFin Hs' (vH (off c d) s0) (vH (off c d) t0), (hs.map fun f => 2 ^ Lay f).prod := by
  classical
  set G := gTop c d αs βs γs (s0 := s0) (t0 := t0) hα hβ hγ hS
  rw [G.card_swFin (c_mem_V hα hβ hγ hS) (d_mem_V hα hβ hγ hS)]
  have hset : swFin G.S c d = (swFin Hs' (vH (off c d) s0) (vH (off c d) t0)).image
      fun hs => aE c d s0 :: (hs ++ [gE c d t0]) := by
    ext ks
    rw [Finset.mem_image]
    exact (kwalk hS hst).trans (by simp only [eq_comm])
  rw [hset, Finset.sum_image (fun hs _ hs' _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun hs hhs => ?_
  have hH : ∀ f ∈ hs, f ∈ Hs' := (mem_swFin.1 hhs).2
  have h1 : (swFin (G.F (aE c d s0)) (aE c d s0).src (aE c d s0).tgt).card = 1 := by
    change (swFin (Fg c d αs βs γs s0 t0 Lay (aE c d s0)) c (vH (off c d) s0)).card = 1
    rw [Fg_aE, swFin_of_sw (sw_aPath hα s0), Finset.card_singleton]
  have h2 : (swFin (G.F (gE c d t0)) (gE c d t0).src (gE c d t0).tgt).card = 1 := by
    change (swFin (Fg c d αs βs γs s0 t0 Lay (gE c d t0)) (vH (off c d) t0) d).card = 1
    rw [Fg_gE, swFin_of_sw (sw_gPath hγ t0), Finset.card_singleton]
  simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append,
    List.prod_nil, h1, h2, one_mul, mul_one]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  exact swFin_Fg_H hα hβ hγ hS (hH f hf)

/-- **The simple walks of the database from `c` to `d` are labelled `α β^N γ`.** -/
theorem lab_db (hst : s0 ≠ t0) {Q : List Fact}
    (hQ : Q ∈ swFin (gTop c d αs βs γs (s0 := s0) (t0 := t0) hα hβ hγ hS).D c d) :
    ∃ N, lab Q = αs ++ wpow βs N ++ γs := by
  set G := gTop c d αs βs γs (s0 := s0) (t0 := t0) hα hβ hγ hS
  rw [mem_swFin] at hQ
  obtain ⟨zs, hdec, hsk, rfl⟩ := G.dec_exists (c_mem_V hα hβ hγ hS) (d_mem_V hα hβ hγ hS)
    Q.length _ le_rfl hQ
  obtain ⟨hs, hhs, hzs⟩ := (kwalk hS hst).1 (mem_swFin.2 hsk)
  have hH : ∀ f ∈ hs, f ∈ Hs' := (mem_swFin.1 hhs).2
  obtain ⟨z0, zs1, rfl, hz0, hzs1⟩ := List.map_eq_cons_iff.1 hzs
  obtain ⟨zs2, zs3, rfl, hzs2, hzs3⟩ := List.map_eq_append_iff.1 hzs1
  obtain ⟨zl, rfl, hzl⟩ := List.map_eq_singleton_iff.1 hzs3
  have hw0 := mem_swFin.2 (hdec z0 (by simp)).2
  have hwl := mem_swFin.2 (hdec zl (by simp)).2
  change z0.2 ∈ swFin (Fg c d αs βs γs s0 t0 Lay z0.1) z0.1.src z0.1.tgt at hw0
  change zl.2 ∈ swFin (Fg c d αs βs γs s0 t0 Lay zl.1) zl.1.src zl.1.tgt at hwl
  rw [hz0, Fg_aE] at hw0
  rw [hzl, Fg_gE] at hwl
  rw [show (aE c d s0).src = c from rfl, show (aE c d s0).tgt = vH (off c d) s0 from rfl,
    swFin_of_sw (sw_aPath hα s0), Finset.mem_singleton] at hw0
  rw [show (gE c d t0).src = vH (off c d) t0 from rfl, show (gE c d t0).tgt = d from rfl,
    swFin_of_sw (sw_gPath hγ t0), Finset.mem_singleton] at hwl
  have hmid : ∀ z ∈ zs2, lab z.2 = wpow βs (2 * Lay z.1) := by
    intro z hz
    have hz1 : z.1 ∈ Hs' := hH _ (hzs2 ▸ List.mem_map.2 ⟨z, hz, rfl⟩)
    have hw := mem_swFin.2 (hdec z (by simp [hz])).2
    change z.2 ∈ swFin (Fg c d αs βs γs s0 t0 Lay z.1) z.1.src z.1.tgt at hw
    rw [Fg_H hS hz1] at hw
    obtain ⟨h, hh⟩ := hS.src _ hz1
    obtain ⟨h', hh'⟩ := hS.tgt _ hz1
    rw [lab_gadget hβ (hh ▸ notInt_vH h) (hh' ▸ notInt_vH h') (hS.loop _ hz1) (hS.lay _ hz1) hw,
      lsB, wpow_double]
  refine ⟨(zs2.map fun z => 2 * Lay z.1).sum, ?_⟩
  simp only [List.map_cons, List.map_append, List.map_nil, List.flatten_cons,
    List.flatten_append, List.flatten_nil, List.append_nil, lab, List.map_append]
  rw [hw0, hwl, aPath, gPath, rel_pathFacts, rel_pathFacts]
  have : (zs2.map Prod.snd).flatten.map Fact.rel = wpow βs (zs2.map fun z => 2 * Lay z.1).sum := by
    have hfw := flatten_wpow βs (fun z : Fact × List Fact => 2 * Lay z.1) zs2
    rw [← hfw, List.map_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun z hz => hmid z hz
  rw [this, List.append_assoc]

/-- The facts of the database. -/
theorem D_eq : (gTop c d αs βs γs (s0 := s0) (t0 := t0) hα hβ hγ hS).D =
    (aPath c d αs s0).toFinset ∪ (gPath c d γs t0).toFinset ∪
      Hs'.biUnion fun f => (gadget (off c d) βs f.src f.tgt (Lay f)).toFinset := by
  ext g
  simp only [Gadgets.D, gTop, Gadgets.ofTouch, Kskel, Finset.biUnion_insert, Finset.mem_union]
  rw [Fg_aE, Fg_gE]
  have : ∀ g, g ∈ Hs'.biUnion (Fg c d αs βs γs s0 t0 Lay) ↔
      g ∈ Hs'.biUnion fun f => (gadget (off c d) βs f.src f.tgt (Lay f)).toFinset := by
    intro g
    simp only [Finset.mem_biUnion]
    exact exists_congr fun f => and_congr_right fun hf => by rw [Fg_H hS hf]
  rw [this]
  tauto

/-- The labels of the database. -/
theorem rel_db {g : Fact} (hg : g ∈ (gTop c d αs βs γs (s0 := s0) (t0 := t0) hα hβ hγ hS).D) :
    g.rel ∈ αs ∨ g.rel ∈ βs ∨ g.rel ∈ γs := by
  rw [D_eq] at hg
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion] at hg
  rcases hg with (hg | hg) | ⟨f, -, hg⟩
  · left
    have := congrArg (fun l => g.rel ∈ l) (rel_pathFacts αs (aV c d αs s0))
    simp only [eq_iff_iff] at this
    exact this.1 (List.mem_map.2 ⟨g, hg, rfl⟩)
  · right; right
    have := congrArg (fun l => g.rel ∈ l) (rel_pathFacts γs (gV c d γs t0))
    simp only [eq_iff_iff] at this
    exact this.1 (List.mem_map.2 ⟨g, hg, rfl⟩)
  · right; left
    exact (gadget_facts hg).2.2.2

end DB

end Proof
