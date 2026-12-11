import Proof.MemKS

/-!
# The semantic kernel defines the problem

`IsYes (parse w) ↔ ∃ r₁, ∀ r₂, ∃ r₃, KS r₁ r₂ r₃`.
-/

open Problem

namespace PF

namespace MM

open WPos MP MS MF MK

variable {w : List Spec.Tok}

/-! ### Diagonal families -/

theorem diagFam_OK (A : Pos w → Prop) : (diagFam A).OK := by
  intro s _
  refine ⟨⟨s, rfl⟩, fun a a' h h' => h.trans h'.symm, fun a j _ _ => ⟨⟨(j, j), rfl⟩, ?_⟩⟩
  intro t t' ht ht'; exact ht.trans ht'.symm

theorem famPQ_diag_src (A : Pos w → Prop) (H : List (Tm w)) (i : Fin 1) (s : Pos w) :
    (famPQ [diagFam A] H).src (i, s) = s := by
  classical
  have hex : ∃ a, ([diagFam A] : List (Fam w))[i].src s a := by
    fin_cases i; exact ⟨s, rfl⟩
  simp only [famPQ, dif_pos hex]
  have := hex.choose_spec
  fin_cases i; exact this

theorem famPQ_diag_tm (A : Pos w → Prop) (H : List (Tm w)) (i : Fin 1) (s j : Pos w) :
    (famPQ [diagFam A] H).tm (i, s) j = (j, j) := by
  classical
  have hex : ∃ t, ([diagFam A] : List (Fam w))[i].trm s j t := by
    fin_cases i; exact ⟨(j, j), rfl⟩
  simp only [famPQ, dif_pos hex]
  have := hex.choose_spec
  fin_cases i; exact this

theorem famPQ_diag_atoms (A : Pos w → Prop) (H : List (Tm w)) (L : List (Pos w))
    (hL : ∀ d, A d ↔ d ∈ L) :
    (famPQ [diagFam A] H).atoms = (L.map fun d => atomT w d fun j => (j, j)).toFinset := by
  classical
  ext α
  simp only [PQ.atoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨i, s⟩, hm, rfl⟩
    have hs : A s := by fin_cases i; exact hm
    refine ⟨s, (hL s).mp hs, ?_⟩
    simp only [atomT, famPQ_diag_src, famPQ_diag_tm]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(0, d), (hL d).mpr hd, ?_⟩
    simp only [atomT, famPQ_diag_src, famPQ_diag_tm]

theorem famPQ_head (Fs : List (Fam w)) (H : List (Tm w)) : (famPQ Fs H).head = H := rfl

/-! ### Cores, by positions -/

theorem hom_image {P P' : PQ w} {M : Tm w → Tm w → Prop} (hM : HomP P P' M) {i : P.ι} (hi : P.mem i)
    {j : Pos w} (hj : j ∈ args w (P.src i)) : ∃ u, M (P.tm i j) u := by
  obtain ⟨i', -, ⟨-, hlen⟩, harg⟩ := hM.2.1 i hi
  obtain ⟨m, hm, hjm⟩ := List.getElem_of_mem hj
  have h1 := (args_getElem w _ m j).mp (by rw [List.getElem?_eq_getElem hm, hjm])
  have hm' : m < (args w (P'.src i')).length := hlen ▸ hm
  have h2 := (args_getElem w _ m _).mp (List.getElem?_eq_getElem hm')
  obtain ⟨u, hu, -⟩ := harg j _ ⟨h1.1, h2.1, by rw [h1.2, h2.2]⟩
  exact ⟨u, hu⟩

/-- Surjectivity, by positions. -/
def SurjP (P : PQ w) (M : Tm w → Tm w → Prop) : Prop :=
  ∀ i, P.mem i → ∀ j ∈ args w (P.src i), ∃ i', P.mem i' ∧ ∃ j' ∈ args w (P.src i'),
    ∃ u, M (P.tm i' j') u ∧ name w u = name w (P.tm i j)

theorem isCoreEx_iff (P : PQ w) : IsCoreEx P.ex ↔ ∀ M, HomP P P M → SurjP P M := by
  constructor
  · intro hc M hM i hi j hj
    obtain ⟨h, hh, hhM⟩ := hom_of_homP hM
    obtain ⟨u, hu, huv⟩ := hc h hh _ ((mem_adom_ex P _).mpr ⟨i, hi, j, hj, rfl⟩)
    obtain ⟨i', hi', j', hj', rfl⟩ := (mem_adom_ex P u).mp hu
    obtain ⟨u', hu'⟩ := hom_image hM hi' hj'
    exact ⟨i', hi', j', hj', u', hu', by rw [← hhM _ _ hu', huv]⟩
  · intro hs h hh v hv
    obtain ⟨i, hi, j, hj, rfl⟩ := (mem_adom_ex P v).mp hv
    obtain ⟨i', hi', j', hj', u, hu, hne⟩ := hs _ (homP_of_hom hh) i hi j hj
    exact ⟨_, (mem_adom_ex P _).mpr ⟨i', hi', j', hj', rfl⟩, by rw [← hne, hu]⟩

theorem famPQ_src_iff (Ks : List (Fam w)) (hK : ∀ K ∈ Ks, K.OK) (H : List (Tm w))
    (i : Fin Ks.length) (s a : Pos w) (hm : Ks[i].mem s) :
    Ks[i].src s a ↔ (famPQ Ks H).src (i, s) = a := by
  classical
  have hok := hK Ks[i] (List.getElem_mem _) s hm
  have hex : ∃ a, Ks[i].src s a := hok.1
  simp only [famPQ, dif_pos hex]
  constructor
  · intro ha; exact hok.2.1 _ _ hex.choose_spec ha
  · rintro rfl; exact hex.choose_spec

theorem famPQ_tm_iff (Ks : List (Fam w)) (hK : ∀ K ∈ Ks, K.OK) (H : List (Tm w))
    (i : Fin Ks.length) (s a j : Pos w) (t : Tm w) (hm : Ks[i].mem s) (ha : Ks[i].src s a)
    (hj : j ∈ args w a) : Ks[i].trm s j t ↔ (famPQ Ks H).tm (i, s) j = t := by
  classical
  have hok := (hK Ks[i] (List.getElem_mem _) s hm).2.2 a j ha hj
  have hex : ∃ t, Ks[i].trm s j t := hok.1
  simp only [famPQ, dif_pos hex]
  constructor
  · intro ht; exact hok.2 _ _ hex.choose_spec ht
  · rintro rfl; exact hex.choose_spec

theorem surj_iff (Fs : List (Fam w)) (hFs : ∀ F ∈ Fs, F.OK) (H : List (Tm w))
    (M : Tm w → Tm w → Prop) : Surj (OffR w) Fs M ↔ SurjP (famPQ Fs H) M := by
  classical
  constructor
  · intro h ⟨fi, s⟩ hm j hj
    have hsrc := (famPQ_src_iff Fs hFs H fi s _ hm).mpr rfl
    have htm := (famPQ_tm_iff Fs hFs H fi s _ j _ hm hsrc hj).mpr rfl
    obtain ⟨F', hF', s', a', j', t', u, hm', ha', hj', ht', hu, hue⟩ :=
      h Fs[fi] (List.getElem_mem _) s _ j _ hm hsrc ((argOf_iff j _).mpr hj) htm
    obtain ⟨gi, hgi, rfl⟩ := List.getElem_of_mem hF'
    have ha'' := (famPQ_src_iff Fs hFs H ⟨gi, hgi⟩ s' a' hm').mp ha'
    refine ⟨(⟨gi, hgi⟩, s'), hm', j', by rw [ha'']; exact (argOf_iff j' a').mp hj', u, ?_,
      (tEq_iff u _).mp hue⟩
    have e1 := (famPQ_tm_iff Fs hFs H ⟨gi, hgi⟩ s' a' j' t' hm' ha' ((argOf_iff j' a').mp hj')).mp ht'
    exact e1 ▸ hu
  · intro h F hF s a j t hm ha hj ht
    obtain ⟨fi, hfi, rfl⟩ := List.getElem_of_mem hF
    have ha' := (famPQ_src_iff Fs hFs H ⟨fi, hfi⟩ s a hm).mp ha
    have ht' := (famPQ_tm_iff Fs hFs H ⟨fi, hfi⟩ s a j t hm ha ((argOf_iff j a).mp hj)).mp ht
    obtain ⟨⟨gi, s'⟩, hm', j', hj', u, hu, hue⟩ := h (⟨fi, hfi⟩, s) hm j (by rw [ha']; exact (argOf_iff j a).mp hj)
    have hsrc' := (famPQ_src_iff Fs hFs H gi s' _ hm').mpr rfl
    refine ⟨Fs[gi], List.getElem_mem _, s', _, j', _, u, hm', hsrc', (argOf_iff _ _).mpr hj',
      (famPQ_tm_iff Fs hFs H gi s' _ j' _ hm' hsrc' hj').mpr rfl, hu, ?_⟩
    rw [tEq_iff, hue, ht']

/-- The cores, by kernel conditions. -/
theorem isCoreEx_iff_KS (Fs : List (Fam w)) (hFs : ∀ F ∈ Fs, F.OK) (hs : Pos w → Prop)
    (H : List (Tm w)) (hH : Represents hs H) :
    IsCoreEx (famPQ Fs H).ex ↔ ∀ M, HomS (OffR w) (IxR w) Fs Fs hs hs M → Surj (OffR w) Fs M := by
  rw [isCoreEx_iff]
  refine forall_congr' fun M => ?_
  rw [homS_iff Fs Fs hFs hFs hs hs H H hH hH, surj_iff Fs hFs H]

/-! ### The parsed objects, by positions -/

variable (w) in
/-- The answer terms of `q` and `q'`. -/
noncomputable def HQL : List (Tm w) := ((firstItem w 0).map headT).getD []
variable (w) in
noncomputable def HCL : List (Tm w) := ((firstItem w 1).map headT).getD []

theorem length_kids_lt (k : ℕ) (d : Pos w) : (kids w k d).length < w.length := by
  classical
  have h : (kids w k d).length ≤ (d : ℕ) := by
    unfold kids
    rw [filter_length_eq_card]
    calc _ ≤ (Finset.Iio d).card := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simpa using hx.2.1
      _ = d := Fin.card_Iio d
  exact lt_of_le_of_lt h d.2

theorem represents_headT (e : Pos w) : Represents (fun p => HeadOf p e) (headT e) := by
  refine ⟨fun p ⟨d, _, hp⟩ => hp.1, ?_, fun k t => headT_getElem e k t⟩
  unfold headT
  rcases (kids w 2 e)[0]? with _ | d
  · simp only [Option.map_none, Option.getD_none, List.length_nil]
    exact lt_of_le_of_lt (Nat.zero_le _) e.2
  · simp only [Option.map_some, Option.getD_some, List.length_map]
    exact length_kids_lt 1 d

theorem headQ_iff (p : Pos w) : HeadQ p ↔ ∃ e, firstItem w 0 = some e ∧ HeadOf p e := by
  simp only [HeadQ, firstItemOf_iff 0 (by norm_num)]
theorem headC_iff (p : Pos w) : HeadC p ↔ ∃ e, firstItem w 1 = some e ∧ HeadOf p e := by
  simp only [HeadC, firstItemOf_iff 1 (by norm_num)]

theorem represents_HQ (hw : 0 < w.length) : Represents (HeadQ (w := w)) (HQL w) := by
  unfold HQL
  rcases h : firstItem w 0 with _ | e
  · refine ⟨fun p hp => ?_, by simpa using hw, fun k t => ?_⟩
    · rw [headQ_iff, h] at hp; simp at hp
    · simp only [Option.map_none, Option.getD_none, List.getElem?_nil, reduceCtorEq, false_iff,
        not_exists, not_and]
      intro p _ hp; rw [headQ_iff, h] at hp; simp at hp
  · have hr := represents_headT e
    simp only [Option.map_some, Option.getD_some]
    refine ⟨fun p hp => hr.1 p ?_, hr.2.1, fun k t => ?_⟩
    · rw [headQ_iff, h] at hp; obtain ⟨_, he, hp⟩ := hp; cases he; exact hp
    · rw [hr.2.2]
      simp only [headQ_iff, h, Option.some.injEq, exists_eq_left']

theorem represents_HC (hw : 0 < w.length) : Represents (HeadC (w := w)) (HCL w) := by
  unfold HCL
  rcases h : firstItem w 1 with _ | e
  · refine ⟨fun p hp => ?_, by simpa using hw, fun k t => ?_⟩
    · rw [headC_iff, h] at hp; simp at hp
    · simp only [Option.map_none, Option.getD_none, List.getElem?_nil, reduceCtorEq, false_iff,
        not_exists, not_and]
      intro p _ hp; rw [headC_iff, h] at hp; simp at hp
  · have hr := represents_headT e
    simp only [Option.map_some, Option.getD_some]
    refine ⟨fun p hp => hr.1 p ?_, hr.2.1, fun k t => ?_⟩
    · rw [headC_iff, h] at hp; obtain ⟨_, he, hp⟩ := hp; cases he; exact hp
    · rw [hr.2.2]
      simp only [headC_iff, h, Option.some.injEq, exists_eq_left']

theorem qAtom_iff (d : Pos w) : QAtom d ↔ d ∈ ((firstItem w 0).map fun e => (kids w 2 e).tail).getD [] := by
  simp only [QAtom, firstItemOf_iff 0 (by norm_num), atomList_iff]
  rcases firstItem w 0 with _ | e <;> simp

theorem cAtom_iff (d : Pos w) : CAtom d ↔ d ∈ ((firstItem w 1).map fun e => (kids w 2 e).tail).getD [] := by
  simp only [CAtom, firstItemOf_iff 1 (by norm_num), atomList_iff]
  rcases firstItem w 1 with _ | e <;> simp

theorem cqAt_canonical (o : Option (Pos w)) :
    (cqAt w o).canonical = ((((o.map fun e => (kids w 2 e).tail).getD []).map
      fun d => atomT w d fun j => (j, j)).toFinset, ((o.map headT).getD []).map (name w)) := by
  rcases o with _ | e
  · simp [cqAt, CQ.canonical]
  · simp [cqAt, CQ.canonical, itemBody_eq, itemHead_eq]

theorem q_ex : (famPQ qAtFams (HQL w)).ex = (cqAt w (firstItem w 0)).canonical := by
  rw [cqAt_canonical, PQ.ex, qAtFams, famPQ_diag_atoms _ _ _ qAtom_iff, famPQ_head, HQL]

theorem c_ex : (famPQ cFams (HCL w)).ex = (cqAt w (firstItem w 1)).canonical := by
  rw [cqAt_canonical, PQ.ex, cFams, famPQ_diag_atoms _ _ _ cAtom_iff, famPQ_head, HCL]

theorem e_ex (e : Pos w) :
    (famPQ (eFams e) (headT e)).ex = ((exAt w e).facts.toFinset, (exAt w e).tuple) := by
  rw [PQ.ex, eFams, famPQ_diag_atoms _ _ (kids w 2 e).tail (fun d => atomList_iff d e), famPQ_head]
  simp [exAt, itemBody_eq, itemHead_eq]

end MM

end PF
