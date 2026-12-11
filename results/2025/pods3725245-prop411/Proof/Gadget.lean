import Problem

/-!
# Hitting sets of condensed hypergraphs and of odd paths

From a gadget (Definition 4.9) we extract the numerical facts used in the reduction from
vertex cover: Claim 4.8 for the hitting sets "with endpoints", and the hitting sets of an
odd path.
-/

namespace Proof

open Problem

/-- Local name for the hypergraphs of `Problem`. -/
abbrev HG (α : Type) := Problem.Hypergraph α

section Hitting

variable {α : Type}

/-- `T` is a hitting set of `H` (it meets every hyperedge). -/
def Hits (T : Set α) (H : HG α) : Prop := ∀ e ∈ H.E, (T ∩ e).Nonempty

theorem hits_of_step {H H' : HG α} (h : CondenseStep H H') {T : Set α}
    (hT : Hits T H') : Hits T H := by
  cases h with
  | edgeDom e e' he he' hne hsub =>
    intro f hf
    by_cases hfe : f = e'
    · subst hfe
      obtain ⟨x, hx⟩ := hT e ⟨he, hne⟩
      exact ⟨x, hx.1, hsub hx.2⟩
    · exact hT f ⟨hf, hfe⟩
  | nodeDom v v' hv hv' hne hinc =>
    intro f hf
    obtain ⟨x, hx1, hx2⟩ := hT (f \ {v}) ⟨f, hf, rfl⟩
    exact ⟨x, hx1, hx2.1⟩

theorem hits_of_cond {H H' : HG α} (h : IsCondensationOf H' H) {T : Set α}
    (hT : Hits T H') : Hits T H := by
  unfold IsCondensationOf at h
  revert hT
  induction h with
  | refl => exact id
  | tail _ hs ih => exact fun hT => ih (hits_of_step hs hT)

theorem V_step {H H' : HG α} (h : CondenseStep H H') : H'.V ⊆ H.V := by
  cases h with
  | edgeDom => exact le_rfl
  | nodeDom v v' => exact Set.sdiff_subset

theorem V_cond {H H' : HG α} (h : IsCondensationOf H' H) : H'.V ⊆ H.V := by
  unfold IsCondensationOf at h
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (V_step hs).trans ih

/-- The measure of a hitting set relative to the endpoint set `F`. -/
noncomputable def mu (F T : Set α) : ℕ := (T \ F).ncard + min 1 (T ∩ F).ncard

theorem down_step {H H' : HG α} (h : CondenseStep H H') {F : Set α}
    (hF : F ⊆ H'.V) {T : Set α} (hTf : T.Finite) (hT : Hits T H) :
    ∃ T', T'.Finite ∧ Hits T' H' ∧ mu F T' ≤ mu F T := by
  cases h with
  | edgeDom e e' he he' hne hsub =>
    exact ⟨T, hTf, fun f hf => hT f hf.1, le_rfl⟩
  | nodeDom v v' hv hv' hne hinc =>
    have hvF : v ∉ F := fun h => (hF h).2 rfl
    by_cases hvT : v ∈ T
    · refine ⟨insert v' (T \ {v}), (hTf.sdiff).insert v', ?_, ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        obtain ⟨x, hxT, hxf⟩ := hT f hf
        by_cases hxv : x = v
        · subst hxv
          have : f ∈ H.incident v' := hinc ⟨hf, hxf⟩
          exact ⟨v', Set.mem_insert _ _, this.2, fun h => hne (h : v' = x).symm⟩
        · exact ⟨x, Set.mem_insert_of_mem _ ⟨hxT, hxv⟩, hxf, hxv⟩
      · unfold mu
        have hA : ((T \ F) \ {v}).ncard + 1 = (T \ F).ncard :=
          Set.ncard_sdiff_singleton_add_one ⟨hvT, hvF⟩ (hTf.sdiff)
        have hfin1 : ((T \ F) \ {v}).Finite := hTf.sdiff.sdiff
        by_cases hv'F : v' ∈ F
        · have h1 : insert v' (T \ {v}) \ F ⊆ (T \ F) \ {v} := by
            rintro x ⟨hx1, hx2⟩
            rcases hx1 with rfl | ⟨hxT, hxv⟩
            · exact absurd hv'F hx2
            · exact ⟨⟨hxT, hx2⟩, hxv⟩
          have := Set.ncard_le_ncard h1 hfin1
          have := min_le_left 1 (insert v' (T \ {v}) ∩ F).ncard
          omega
        · have h1 : insert v' (T \ {v}) \ F ⊆ insert v' ((T \ F) \ {v}) := by
            rintro x ⟨hx1, hx2⟩
            rcases hx1 with rfl | ⟨hxT, hxv⟩
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ ⟨⟨hxT, hx2⟩, hxv⟩
          have h2 : insert v' (T \ {v}) ∩ F ⊆ T ∩ F := by
            rintro x ⟨hx1, hx2⟩
            rcases hx1 with rfl | ⟨hxT, hxv⟩
            · exact absurd hx2 hv'F
            · exact ⟨hxT, hx2⟩
          have := (Set.ncard_le_ncard h1 (hfin1.insert v')).trans (Set.ncard_insert_le _ _)
          have := Set.ncard_le_ncard h2 (hTf.inter_of_left F)
          have : min 1 (insert v' (T \ {v}) ∩ F).ncard ≤ min 1 (T ∩ F).ncard :=
            min_le_min_left 1 this
          omega
    · refine ⟨T, hTf, ?_, le_rfl⟩
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨x, hxT, hxf⟩ := hT f hf
      exact ⟨x, hxT, hxf, fun h => hvT ((h : x = v) ▸ hxT)⟩

theorem down_cond {H Hf : HG α} (h : IsCondensationOf Hf H) {F : Set α}
    (hF : F ⊆ Hf.V) {T : Set α} (hTf : T.Finite) (hT : Hits T H) :
    ∃ T', T'.Finite ∧ Hits T' Hf ∧ mu F T' ≤ mu F T := by
  unfold IsCondensationOf at h
  induction h with
  | refl => exact ⟨T, hTf, hT, le_rfl⟩
  | @tail b c hbc hs ih =>
    obtain ⟨T1, h1f, h1, h1le⟩ := ih ((hF.trans (V_step hs)))
    obtain ⟨T2, h2f, h2, h2le⟩ := down_step hs hF h1f h1
    exact ⟨T2, h2f, h2, h2le.trans h1le⟩

end Hitting

section Path

variable {α : Type}

theorem path_card_ge (w : List α) (hnd : w.Nodup) (S : Set α) (hS : S.Finite) (o m : ℕ)
    (hhit : ∀ j : Fin m, ∃ x ∈ S, ∃ i, ∃ h : i < w.length,
      (i = o + 2 * j.1 ∨ i = o + 2 * j.1 + 1) ∧ w[i] = x) :
    m ≤ S.ncard := by
  choose g hgS i hi hidx hgw using hhit
  have hinj : Function.Injective g := by
    intro j j' hjj
    have := (hnd.getElem_inj_iff).mp ((hgw j).trans (hjj.trans (hgw j').symm))
    have h1 := hidx j
    have h2 := hidx j'
    ext
    omega
  have := Set.ncard_le_ncard_of_injOn g (s := Set.univ) (fun j _ => hgS j) hinj.injOn hS
  simpa using this

/-- The numerical content of an odd path from `u` to `v` with `2K` nodes. -/
theorem oddPath_facts {H : HG α} {u v : α} (hP : IsOddPath H u v) :
    ∃ K, 1 ≤ K ∧ (∀ T, T.Finite → Hits T H → K ≤ mu {u, v} T) ∧
      ∃ Tin Tout : Set α, Tin.Finite ∧ Tout.Finite ∧ Tin ⊆ H.V ∧ Tout ⊆ H.V ∧
        Hits Tin H ∧ Hits Tout H ∧ u ∈ Tin ∧ v ∉ Tin ∧ v ∈ Tout ∧ u ∉ Tout ∧
        (Tin \ {u, v}).ncard + 1 ≤ K ∧ (Tout \ {u, v}).ncard + 1 ≤ K := by
  obtain ⟨-, -, w, hnd, ⟨K, hK⟩, hhead, hlast, hV, hE⟩ := hP
  rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hhead
  obtain ⟨h0, hu0⟩ := hhead
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hlast
  obtain ⟨hl, hvl⟩ := hlast
  have hK1 : 1 ≤ K := by omega
  have hedge : ∀ i (h : i + 1 < w.length), ({w[i], w[i + 1]} : Set α) ∈ H.E := by
    intro i h
    rw [hE]
    exact ⟨i, h, rfl⟩
  -- an element of the path is an endpoint only at index `0` or `2K - 1`
  have hendu : ∀ i (h : i < w.length), w[i] = u → i = 0 := by
    intro i h hmem
    rw [← hu0] at hmem
    exact (hnd.getElem_inj_iff).mp hmem
  have hendv : ∀ i (h : i < w.length), w[i] = v → i = K + K - 1 := by
    intro i h hmem
    rw [← hvl] at hmem
    have := (hnd.getElem_inj_iff).mp hmem
    omega
  have hend : ∀ i (h : i < w.length), w[i] ∈ ({u, v} : Set α) → i = 0 ∨ i = K + K - 1 := by
    intro i h hmem
    rcases hmem with hmem | hmem
    · exact Or.inl (hendu i h hmem)
    · exact Or.inr (hendv i h hmem)
  refine ⟨K, hK1, ?_, ?_⟩
  · intro T hTf hT
    have hsf : (T \ {u, v}).Finite := hTf.sdiff
    unfold mu
    by_cases hTF : (T ∩ {u, v}).Nonempty
    · have h1 : 1 ≤ (T ∩ {u, v}).ncard :=
        Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (hTf.inter_of_left _)).mpr hTF).ne'
      have : K - 1 ≤ (T \ {u, v}).ncard := by
        refine path_card_ge w hnd _ hsf 1 (K - 1) fun j => ?_
        have hj := j.2
        obtain ⟨x, hxT, hxe⟩ := hT _ (hedge (1 + 2 * j.1) (by omega))
        rcases hxe with rfl | rfl
        · refine ⟨_, ⟨hxT, fun hm => ?_⟩, _, _, Or.inl rfl, rfl⟩
          have := hend _ _ hm
          omega
        · refine ⟨_, ⟨hxT, fun hm => ?_⟩, _, _, Or.inr rfl, rfl⟩
          have := hend _ _ hm
          omega
      omega
    · have : K ≤ (T \ {u, v}).ncard := by
        refine path_card_ge w hnd _ hsf 0 K fun j => ?_
        have hj := j.2
        obtain ⟨x, hxT, hxe⟩ := hT _ (hedge (0 + 2 * j.1) (by omega))
        rcases hxe with rfl | rfl
        · exact ⟨_, ⟨hxT, fun hm => hTF ⟨_, hxT, hm⟩⟩, _, _, Or.inl rfl, rfl⟩
        · exact ⟨_, ⟨hxT, fun hm => hTF ⟨_, hxT, hm⟩⟩, _, _, Or.inr rfl, rfl⟩
      omega
  · have hwf : {x | x ∈ w}.Finite := w.finite_toSet
    refine ⟨{x | ∃ i, ∃ h : i < w.length, i % 2 = 0 ∧ w[i] = x},
      {x | ∃ i, ∃ h : i < w.length, i % 2 = 1 ∧ w[i] = x},
      hwf.subset ?_, hwf.subset ?_, ?_, ?_, ?_, ?_, ⟨0, h0, rfl, hu0⟩, ?_,
      ⟨w.length - 1, hl, by omega, hvl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨i, h, -, rfl⟩
      exact List.getElem_mem h
    · rintro _ ⟨i, h, -, rfl⟩
      exact List.getElem_mem h
    · rintro _ ⟨i, h, -, rfl⟩
      exact hV _ (List.getElem_mem h)
    · rintro _ ⟨i, h, -, rfl⟩
      exact hV _ (List.getElem_mem h)
    · intro e he
      rw [hE] at he
      obtain ⟨i, h, rfl⟩ := he
      by_cases hi : i % 2 = 0
      · exact ⟨w[i], ⟨i, by omega, hi, rfl⟩, Or.inl rfl⟩
      · exact ⟨w[i + 1], ⟨i + 1, h, by omega, rfl⟩, Or.inr rfl⟩
    · intro e he
      rw [hE] at he
      obtain ⟨i, h, rfl⟩ := he
      by_cases hi : i % 2 = 1
      · exact ⟨w[i], ⟨i, by omega, hi, rfl⟩, Or.inl rfl⟩
      · exact ⟨w[i + 1], ⟨i + 1, h, by omega, rfl⟩, Or.inr rfl⟩
    · rintro ⟨i, h, hi, heq⟩
      have := hendv i h heq
      omega
    · rintro ⟨i, h, hi, heq⟩
      have := hendu i h heq
      omega
    · have hsub : {x | ∃ i, ∃ h : i < w.length, i % 2 = 0 ∧ w[i] = x} \ {u, v} ⊆
          (fun j : Fin (K - 1) => w[2 * j.1 + 2]'(by omega)) '' Set.univ := by
        rintro _ ⟨⟨i, h, hi, rfl⟩, hm⟩
        have hne := fun hh => hm (Set.mem_insert_iff.mpr (Or.inl hh))
        have hi0 : i ≠ 0 := by
          rintro rfl
          exact hne hu0
        refine ⟨⟨i / 2 - 1, by omega⟩, Set.mem_univ _, ?_⟩
        simp only
        congr 1
        omega
      have := (Set.ncard_le_ncard hsub (Set.finite_univ.image _)).trans
        (Set.ncard_image_le Set.finite_univ)
      simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      omega
    · have hsub : {x | ∃ i, ∃ h : i < w.length, i % 2 = 1 ∧ w[i] = x} \ {u, v} ⊆
          (fun j : Fin (K - 1) => w[2 * j.1 + 1]'(by omega)) '' Set.univ := by
        rintro _ ⟨⟨i, h, hi, rfl⟩, hm⟩
        have hne := fun hh => hm (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hh))
        have hi0 : i ≠ K + K - 1 := by
          rintro rfl
          exact hne (by rw [← hvl]; congr 1; omega)
        refine ⟨⟨i / 2, by omega⟩, Set.mem_univ _, ?_⟩
        simp only
        congr 1
        omega
      have := (Set.ncard_le_ncard hsub (Set.finite_univ.image _)).trans
        (Set.ncard_image_le Set.finite_univ)
      simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      omega

end Path

section Gadget

theorem hits_iff_not_sat {β γ : Type} (L : Set (List γ)) (D : Set (β × γ × β))
    (T : Set (β × γ × β)) : Hits T (matchHypergraph L D) ↔ ¬ Satisfies L (D \ T) := by
  constructor
  · rintro hT ⟨w, ⟨hmem, hcons⟩, hlab⟩
    obtain ⟨x, hxT, hxw⟩ := hT {e | e ∈ w} ⟨w, ⟨fun e he => (hmem e he).1, hcons⟩, hlab, rfl⟩
    exact (hmem x hxw).2 hxT
  · rintro h m ⟨w, hw, hlab, rfl⟩
    by_contra hne
    exact h ⟨w, ⟨fun e he => ⟨hw.1 e he, fun heT => hne ⟨e, heT, he⟩⟩, hw.2⟩, hlab⟩

/-- The facts of a completion. -/
abbrev Fct (n : ℕ) := CDom × Fin n × CDom

/-- The numerical content of a gadget: the hitting sets of its hypergraph of matches. -/
theorem gadget_facts {n : ℕ} {L : Set (List (Fin n))} {Γ : PreGadget n} (hG : IsGadget L Γ) :
    ∃ c : ℕ, (∀ T : Set (Fct n), T.Finite → ¬ Satisfies L (Γ.completion \ T) →
        c + 1 ≤ mu {Γ.fIn, Γ.fOut} T) ∧
      ∃ Tin Tout : Set (Fct n), Tin.Finite ∧ Tout.Finite ∧
        Tin ⊆ Γ.completion ∧ Tout ⊆ Γ.completion ∧
        ¬ Satisfies L (Γ.completion \ Tin) ∧ ¬ Satisfies L (Γ.completion \ Tout) ∧
        Γ.fIn ∈ Tin ∧ Γ.fOut ∉ Tin ∧ Γ.fOut ∈ Tout ∧ Γ.fIn ∉ Tout ∧
        (Tin \ {Γ.fIn, Γ.fOut}).ncard ≤ c ∧ (Tout \ {Γ.fIn, Γ.fOut}).ncard ≤ c := by
  obtain ⟨-, H', hcond, hpath⟩ := hG
  have hFV : ({Γ.fIn, Γ.fOut} : Set (Fct n)) ⊆ H'.V := by
    rintro x (rfl | rfl)
    · exact hpath.1
    · exact hpath.2.1
  obtain ⟨K, hK1, hlow, Tin, Tout, hfi, hfo, hVi, hVo, hhi, hho, h1, h2, h3, h4, h5, h6⟩ :=
    oddPath_facts hpath
  have hV := V_cond hcond
  refine ⟨K - 1, ?_, Tin, Tout, hfi, hfo, hVi.trans hV, hVo.trans hV,
    (hits_iff_not_sat _ _ _).mp (hits_of_cond hcond hhi),
    (hits_iff_not_sat _ _ _).mp (hits_of_cond hcond hho), h1, h2, h3, h4, by omega, by omega⟩
  intro T hTf hT
  obtain ⟨T', hT'f, hT', hle⟩ := down_cond hcond hFV hTf ((hits_iff_not_sat _ _ _).mpr hT)
  have := hlow T' hT'f hT'
  omega

end Gadget

end Proof
