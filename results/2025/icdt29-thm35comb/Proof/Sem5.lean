import Proof.Sem4

/-!
# A frame derives the head of its rule (rule application)
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- The boundary at index `i`. -/
def bd (l : List Token) (i : ℕ) : ℕ := (bnds l).getD i 0

theorem bd_eq {i : ℕ} (h : i < (bnds l).length) : bd l i = (bnds l)[i] := by
  unfold bd; rw [List.getD_eq_getElem _ _ h]

/-- The boundary indices of the factor of a slot. -/
noncomputable def slotIdx (l : List Token) (Th : ℕ → ℕ → ℕ → Prop) (o : ℕ) : ℕ × ℕ :=
  Classical.epsilon fun p : ℕ × ℕ => p.2 < (bnds l).length ∧ p.1 ≤ p.2 ∧ Th o (bd l p.1) (bd l p.2)

theorem applySubst_cons (θ : ℕ → List ℕ) (x : Sym) (xs : List Sym) :
    applySubst θ (x :: xs) = applySubst θ [x] ++ applySubst θ xs := by
  simp [applySubst]

theorem applySubst_term (θ : ℕ → List ℕ) (t : ℕ) : applySubst θ [.term t] = [t] := by
  simp [applySubst]

theorem applySubst_var (θ : ℕ → List ℕ) (x : ℕ) : applySubst θ [.var x] = θ x := by
  simp [applySubst]

theorem applySubst_map (θ : ℕ → List ℕ) (f : ℕ → Sym) :
    ∀ S : List ℕ, applySubst θ (S.map f) = S.flatMap fun s => applySubst θ [f s]
  | [] => rfl
  | x :: xs => by rw [List.map_cons, applySubst_cons, applySubst_map θ f xs, List.flatMap_cons]

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem slotIdx_spec {Th : ℕ → ℕ → ℕ → Prop} {o : ℕ} (hF : FunTh l Th o) :
    (slotIdx l Th o).2 < (bnds l).length ∧ (slotIdx l Th o).1 ≤ (slotIdx l Th o).2 ∧
      Th o (bd l (slotIdx l Th o).1) (bd l (slotIdx l Th o).2) ∧
      slotWord l Th o = wf l (slotIdx l Th o).1 (slotIdx l Th o).2 := by
  obtain ⟨i, i', hi', hii, hT⟩ := funTh_get hg hn hF
  have hex : ∃ p : ℕ × ℕ, p.2 < (bnds l).length ∧ p.1 ≤ p.2 ∧ Th o (bd l p.1) (bd l p.2) :=
    ⟨(i, i'), hi', hii, by rw [bd_eq (by omega), bd_eq hi']; exact hT⟩
  obtain ⟨hj', hjj, hT'⟩ := Classical.epsilon_spec hex
  rw [← slotIdx] at hj' hjj hT'
  refine ⟨hj', hjj, hT', ?_⟩
  rw [bd_eq (by omega), bd_eq hj'] at hT'
  exact slotWord_eq hg hn hF hj' hjj hT'

theorem slot_of_sym {r a s : ℕ} (hr : kk l r = .rule) (ha : a ∈ atoms l r) (hs : s ∈ syms l a) :
    InRule l r s ∧ kp l isSlotK s := by
  obtain ⟨⟨-, hak⟩, hra⟩ := (mem_atoms hr).mp ha
  obtain ⟨⟨hsl, hss⟩, has⟩ := (mem_syms hak).mp hs
  refine ⟨inRule_of_inAtom hra has, hsl, ?_⟩
  revert hss; unfold isSlotK isVSlotK; cases kk l s <;> simp [isSymK]

/-- The factor of a pattern equation is cut by its symbols. -/
theorem eq_atom_word {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop} {Th : ℕ → ℕ → ℕ → Prop}
    {r a : ℕ} (hD : DOK l D) (hE : EOK l E) (hF : FrameOK l D E Th r) (hr : kk l r = .rule)
    (ha : a ∈ atoms l r) (he : kk l a = .eqAtom) :
    theta l Th r (nameAt l a) = applySubst (theta l Th r) ((syms l a).map (symV l)) := by
  obtain ⟨⟨hal, hak⟩, hra⟩ := (mem_atoms hr).mp ha
  have haV : kp l isVSlotK a := ⟨hal, by rw [he]; rfl⟩
  have haS : kp l isSlotK a := ⟨hal, by rw [he]; rfl⟩
  have hFa := hF.1 a hal hra haS
  obtain ⟨hi2, hi12, hTa, hwa⟩ := slotIdx_spec hg hn hFa
  rw [theta_slot hg hn hD hE hF hra haV, hwa]
  set i1 := (slotIdx l Th a).1
  set i2 := (slotIdx l Th a).2
  rw [bd_eq (by omega), bd_eq hi2] at hTa
  have hEq := hF.2.2.2.2 a hal hra ⟨hal, he⟩ _ (bnds_lt hg hn (by omega)) _ (bnds_lt hg hn hi2) hTa
  set S := syms l a with hS
  have hsl : ∀ s ∈ S, InRule l r s ∧ kp l isSlotK s := fun s hs => slot_of_sym hg hn hr ha hs
  have hFs : ∀ s ∈ S, FunTh l Th s := fun s hs =>
    hF.1 s (hsl s hs).2.1 (hsl s hs).1 (hsl s hs).2
  let st : ℕ → ℕ := fun s => (slotIdx l Th s).1
  let en : ℕ → ℕ := fun s => (slotIdx l Th s).2
  have hspec : ∀ s ∈ S, en s < (bnds l).length ∧ st s ≤ en s ∧
      Th s (bd l (st s)) (bd l (en s)) ∧ slotWord l Th s = wf l (st s) (en s) :=
    fun s hs => slotIdx_spec hg hn (hFs s hs)
  -- the word of each symbol
  have hsym : ∀ s ∈ S, applySubst (theta l Th r) [symV l s] = wf l (st s) (en s) := by
    intro s hs
    obtain ⟨hen, hle, hT, hw⟩ := hspec s hs
    by_cases hst : kk l s = .term
    · simp only [symV, hst, if_true, applySubst_term]
      have hsl' := (hsl s hs).2.1
      rw [bd_eq (by omega), bd_eq hen] at hT
      obtain ⟨hsucc, hne⟩ := hF.2.2.2.1 s hsl' (hsl s hs).1 ⟨hsl', hst⟩ _
        (bnds_lt hg hn (by omega)) _ (bnds_lt hg hn hen) hT
      rw [bSucc_get hg hn (by omega) hen] at hsucc
      have hstl : st s < (letters l).length := by rw [length_bnds] at hen; omega
      rw [bnds_get_lt hstl] at hne
      rw [nameEq_iff hD (by
          have := (kd_letter_iff.mpr (List.getElem_mem hstl)).2; rw [this]; rfl)
        (by rw [hst]; rfl)] at hne
      rw [hsucc]
      unfold wf
      rw [show st s + 1 - st s = 1 by omega, List.take_one, List.head?_drop, wordL_get hstl, hne]
      rfl
    · simp only [symV, hst, if_false, applySubst_var]
      have hv : kp l isVSlotK s := by
        refine ⟨(hsl s hs).2.1, ?_⟩
        obtain ⟨⟨-, hss⟩, -⟩ := (mem_syms hak).mp hs
        revert hss hst; cases kk l s <;> simp [isSymK, isVSlotK]
      rw [theta_slot hg hn hD hE hF (hsl s hs).1 hv, hw]
  have hflat : applySubst (theta l Th r) (S.map (symV l)) =
      S.flatMap (fun s => wf l (st s) (en s)) := by
    rw [applySubst_map]
    exact List.flatMap_congr hsym
  rw [hflat]
  have hsorted : S.Pairwise (· < ·) := posIn_sorted _ _ _
  have hlt_iff := List.pairwise_iff_getElem.mp hsorted
  have hget_lt : ∀ i j (hi : i < S.length) (hj : j < S.length), S[i] < S[j] ↔ i < j := by
    intro i j hi hj
    constructor
    · intro h
      by_contra h'
      rcases Nat.lt_or_ge j i with h'' | h''
      · exact absurd (hlt_iff _ _ hj hi h'') (by omega)
      · have : i = j := by omega
        subst this; omega
    · exact hlt_iff _ _ hi hj
  have hmemS : ∀ z, z < l.length → (InAtom l a z ∧ kp l isSymK z ↔ z ∈ S) := fun z _ =>
    ⟨fun ⟨h1, h2⟩ => (mem_syms hak).mpr ⟨h2, h1⟩, fun h => ⟨((mem_syms hak).mp h).2,
      ((mem_syms hak).mp h).1⟩⟩
  have hmS : ∀ k (hk : k < S.length), InAtom l a S[k] ∧ kp l isSymK S[k] := fun k hk =>
    (hmemS _ ((mem_syms hak).mp (List.getElem_mem hk)).1.1).mpr (List.getElem_mem hk)
  have hSl : ∀ k (hk : k < S.length), S[k] < l.length := fun k hk => (hmS k hk).2.1
  obtain ⟨hE1, hE2, hE3, hE4⟩ := hEq
  have hTs : ∀ k (hk : k < S.length), Th S[k] ((bnds l)[st S[k]]'(by
      have := (hspec _ (List.getElem_mem hk)).1; have := (hspec _ (List.getElem_mem hk)).2.1; omega))
      ((bnds l)[en S[k]]'(hspec _ (List.getElem_mem hk)).1) := by
    intro k hk
    have := (hspec _ (List.getElem_mem hk)).2.2.1
    rwa [bd_eq, bd_eq] at this
  have hchain : Chain st en i1 i2 S := by
    apply chain_of_get
    · intro hS0
      have := hE4 (fun z hz hza hzs => by
        have := (hmemS z hz).mp ⟨hza, hzs⟩; rw [hS0] at this; simp at this)
      exact bnds_get_inj hg hn (by omega) hi2 this
    · intro h0
      have := hE1 S[0] (hSl 0 h0) (hmS 0 h0).1 (hmS 0 h0).2 (fun s' hs' h1 h2 hlt => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmemS s' hs').mp ⟨h1, h2⟩)
          rw [hget_lt k 0 hk h0] at hlt; omega) _ (bnds_lt hg hn _) _ (bnds_lt hg hn _) (hTs 0 h0)
      exact bnds_get_inj hg hn _ (by omega) this
    · intro k hk
      have := hE2 S[k] (hSl k (by omega)) S[k + 1] (hSl (k + 1) hk) (hmS k (by omega)).1
        (hmS (k + 1) hk).1 (hmS k (by omega)).2 (hmS (k + 1) hk).2
        ((hget_lt k (k + 1) (by omega) hk).mpr (by omega)) (fun z hz h1 h2 ⟨hz1, hz2⟩ => by
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((hmemS z hz).mp ⟨h1, h2⟩)
          rw [hget_lt k m (by omega) hm] at hz1
          rw [hget_lt m (k + 1) hm hk] at hz2
          omega) _ (bnds_lt hg hn _) _ (bnds_lt hg hn _) _ (bnds_lt hg hn _) _ (bnds_lt hg hn _)
        (hTs k (by omega)) (hTs (k + 1) hk)
      exact bnds_get_inj hg hn _ _ this
    · intro h0
      have := hE3 S[S.length - 1] (hSl _ (by omega)) (hmS _ (by omega)).1 (hmS _ (by omega)).2
        (fun s' hs' h1 h2 hlt => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmemS s' hs').mp ⟨h1, h2⟩)
          rw [hget_lt _ k (by omega) hk] at hlt; omega)
        _ (bnds_lt hg hn _) _ (bnds_lt hg hn _) (hTs _ (by omega))
      exact bnds_get_inj hg hn _ hi2 this
  exact ((chain_flatMap st en S i1 i2 (fun s hs => (hspec s hs).2.1) hchain).2).symm

omit hg hn in
theorem ruleV_mem {r : ℕ} (hr : kd l .rule r) : ruleV l r ∈ (viewInst l).program.rules := by
  unfold viewInst
  exact List.mem_map_of_mem (mem_posIn.mpr ⟨Nat.zero_le _, hr.1, by rw [hr.2]; rfl⟩)

omit hg hn in
theorem viewInst_word : (viewInst l).word = wordL l := rfl

omit hg hn in
theorem ruleV_eq (r : ℕ) : ruleV l r = ⟨nameAt l r, (heads l r).map (nameAt l),
    (atoms l r).map (atomV l)⟩ := rfl

omit hg hn in
theorem atomV_rel {a : ℕ} (h : kk l a = .relAtom) :
    atomV l a = .rel (nameAt l a) ((args l a).map (nameAt l)) := by
  unfold atomV; rw [if_neg (by rw [h]; decide)]; rfl

omit hg hn in
theorem atomV_eq {a : ℕ} (h : kk l a = .eqAtom) :
    atomV l a = .eq (nameAt l a) ((syms l a).map (symV l)) := by
  unfold atomV; rw [if_pos h]; rfl

/-- **Rule application**: a well-formed frame whose relation atoms are derivable derives the
head of its rule. -/
theorem frame_derives {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop} {Th : ℕ → ℕ → ℕ → Prop}
    {r : ℕ} (hD : DOK l D) (hE : EOK l E) (hF : FrameOK l D E Th r) (hr : kd l .rule r)
    (hall : ∀ a ∈ atoms l r, kk l a = .relAtom →
      Derives (viewInst l).program (wordL l) (nameAt l a)
        ((args l a).map fun y => theta l Th r (nameAt l y))) :
    Derives (viewInst l).program (wordL l) (nameAt l r)
      ((heads l r).map fun h => theta l Th r (nameAt l h)) := by
  have h := Derives.rule (ruleV l r) (theta l Th r) (ruleV_mem hr) (theta_univ hg hn hD hE hF)
    ?_ ?_ ?_ ?_
  · simp only [ruleV_eq, List.map_map] at h
    exact h
  · intro x hx
    simp only [Rule.bodyVars, ruleV_eq, List.flatMap_map, List.mem_flatMap] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨o, -, hro, ho, rfl⟩ := slot_of_var hg hn ha hr.2 hxa
    exact theta_infix hg hn hD hE hF hro ho
  · intro x α hxa
    simp only [ruleV_eq, List.mem_map] at hxa
    obtain ⟨a, ha, hae⟩ := hxa
    have he : kk l a = .eqAtom := by
      by_contra hne
      have hak := ((mem_atoms hr.2).mp ha).1.2
      have hrel : kk l a = .relAtom := by revert hak hne; cases kk l a <;> simp [isAtomK]
      rw [atomV_rel hrel] at hae; exact absurd hae (by simp)
    rw [atomV_eq he, Atom.eq.injEq] at hae
    obtain ⟨rfl, rfl⟩ := hae
    have := eq_atom_word hg hn hD hE hF hr.2 ha he
    obtain ⟨⟨hal, -⟩, hra⟩ := (mem_atoms hr.2).mp ha
    have hinf := theta_infix hg hn hD hE hF hra ⟨hal, by rw [he]; rfl⟩
    exact ⟨this, hinf, this ▸ hinf⟩
  · intro R ys hR y hy
    simp only [ruleV_eq, List.mem_map] at hR
    obtain ⟨a, ha, hae⟩ := hR
    have hrel : kk l a = .relAtom := by
      by_contra hne
      have hak := ((mem_atoms hr.2).mp ha).1.2
      have he : kk l a = .eqAtom := by revert hak hne; cases kk l a <;> simp [isAtomK]
      rw [atomV_eq he] at hae; exact absurd hae (by simp)
    rw [atomV_rel hrel, Atom.rel.injEq] at hae
    obtain ⟨rfl, rfl⟩ := hae
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨-, hak⟩, hra⟩ := (mem_atoms hr.2).mp ha
    obtain ⟨⟨hyl, hyk⟩, hay⟩ := (mem_args hak).mp hy'
    exact theta_infix hg hn hD hE hF (inRule_of_inAtom hra hay) ⟨hyl, by rw [hyk]; rfl⟩
  · intro R ys hR
    simp only [ruleV_eq, List.mem_map] at hR
    obtain ⟨a, ha, hae⟩ := hR
    have hrel : kk l a = .relAtom := by
      by_contra hne
      have hak := ((mem_atoms hr.2).mp ha).1.2
      have he : kk l a = .eqAtom := by revert hak hne; cases kk l a <;> simp [isAtomK]
      rw [atomV_eq he] at hae; exact absurd hae (by simp)
    rw [atomV_rel hrel, Atom.rel.injEq] at hae
    obtain ⟨rfl, rfl⟩ := hae
    rw [List.map_map]
    exact hall a ha hrel

end WithGrammar

end FCD
