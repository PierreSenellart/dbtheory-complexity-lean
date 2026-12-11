import Proof.TmplSub
import DescriptiveComplexity.Relativized

/-!
# The interpretation of a template, and its output as the encoded word
-/

set_option linter.unusedSectionVars false

namespace Tmpl

open FirstOrder Language Structure Spec DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}
variable {A : Type} [L.Structure A] [LinearOrder A]

theorem elems_slots (els : List A) : ∀ {d : ℕ} (T : TT L D d) (w : Fin D → A),
    ∀ e ∈ elems els T w, e.1 ∈ slots T := by
  intro d T
  induction T with
  | raw t => intro w e he; simp [elems] at he; subst he; simp [slots]
  | zero => intro w e he; simp [elems] at he; subst he; simp [slots]
  | eps => intro w e he; simp [elems] at he; subst he; simp [slots]
  | char hd a b φ =>
    intro w e he
    simp only [elems, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨i, hi, rfl⟩
    · simp [slots]
    · simp only [slots, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩
  | seq a b iha ihb =>
    intro w e he
    simp only [elems, List.mem_append, List.mem_map] at he
    simp only [slots, List.mem_append, List.mem_map]
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact Or.inl ⟨_, iha w e' he', rfl⟩
    · exact Or.inr ⟨_, ihb w e' he', rfl⟩
  | plus r s ihr ihs =>
    intro w e he
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map] at he
    simp only [slots, List.mem_cons, List.mem_append, List.mem_map]
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, ihr w e' he', rfl⟩)
    · exact Or.inr (Or.inr ⟨_, ihs w e' he', rfl⟩)
  | comp r s ihr ihs =>
    intro w e he
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map] at he
    simp only [slots, List.mem_cons, List.mem_append, List.mem_map]
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, ihr w e' he', rfl⟩)
    · exact Or.inr (Or.inr ⟨_, ihs w e' he', rfl⟩)
  | star r ihr =>
    intro w e he
    simp only [elems, List.mem_cons, List.mem_map] at he
    simp only [slots, List.mem_cons, List.mem_map]
    rcases he with rfl | ⟨e', he', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, ihr w e' he', rfl⟩
  | fold isPlus hd φ body last ihb ihl =>
    intro w e he
    simp only [elems, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at he
    simp only [slots, List.mem_cons, List.mem_append, List.mem_map]
    rcases he with ⟨p, -, rfl | ⟨e', he', rfl⟩⟩ | ⟨e', he', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, ihb _ e' he', rfl⟩)
    · exact Or.inr (Or.inr ⟨_, ihl w e' he', rfl⟩)

theorem isStart_iff (els : List A) : ∀ {d : ℕ} (T : TT L D d), WF T → ∀ (w : Fin D → A),
    ∀ e ∈ elems els T w, (isStart T e.1 = true ↔ (tokAt T e.1 e.2).isReg = true) := by
  intro d T
  induction T with
  | raw t => intro hwf w e _; simp only [isStart, tokAt]; rw [show t.isReg = false from hwf]
  | zero => intro _ w e he; simp [elems] at he; subst he; simp [isStart, tokAt, Tok.isReg]
  | eps => intro _ w e he; simp [elems] at he; subst he; simp [isStart, tokAt, Tok.isReg]
  | char hd a b φ =>
    intro _ w e he
    simp only [elems, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨i, -, rfl⟩
    · simp [isStart, tokAt, Tok.isReg]
    · simp [isStart, tokAt, Tok.isReg]
  | seq a b iha ihb =>
    intro hwf w e he
    simp only [elems, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact iha hwf.1 w e' he'
    · exact ihb hwf.2 w e' he'
  | plus r s ihr ihs =>
    intro hwf w e he
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · simp [isStart, tokAt, Tok.isReg]
    · exact ihr hwf.1 w e' he'
    · exact ihs hwf.2 w e' he'
  | comp r s ihr ihs =>
    intro hwf w e he
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · simp [isStart, tokAt, Tok.isReg]
    · exact ihr hwf.1 w e' he'
    · exact ihs hwf.2 w e' he'
  | star r ihr =>
    intro hwf w e he
    simp only [elems, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩
    · simp [isStart, tokAt, Tok.isReg]
    · exact ihr hwf w e' he'
  | fold isPlus hd φ body last ihb ihl =>
    intro hwf w e he
    simp only [elems, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at he
    rcases he with ⟨p, -, rfl | ⟨e', he', rfl⟩⟩ | ⟨e', he', rfl⟩
    · cases isPlus <;> simp [isStart, tokAt, opTok, Tok.isReg]
    · exact ihb hwf.1 _ e' he'
    · exact ihl hwf.2 w e' he'

/-! ## The interpretation -/

variable (q : Problem.Param)

/-- The interpretation of a template: the universe is the set of its elements. -/
noncomputable def interp (T0 : TT L D 0) :
    RelFOInterpretation (L.sum Language.order) (Spec.L q) {π // π ∈ slots T0} D where
  relFormula := fun {n} R τ => match n, R with
    | _, Spec.Rel.tok t => (tokF T0 (τ 0).1 t).relabel (fun j => ((0 : Fin 1), j))
    | _, Spec.Rel.lt => kLtF (key T0 (τ 0).1) (key T0 (τ 1).1)
    | _, Spec.Rel.sub => subF T0 (τ 0).1 (τ 1).1
  domFormula τ := domF T0 τ.1 ⊓ padF (depth T0 τ.1)

section Iso

variable (T0 : TT L D 0) (els : List A) (m0 : A) (I : Problem.Instance)
  (hs : els.Pairwise (· < ·)) (hall : ∀ a, a ∈ els) (hm0 : ∀ a, m0 ≤ a) (hwf : WF T0)
  (hready : SubReady els T0 (fun _ => m0) [])
  (htoks : toks els T0 (fun _ => m0) = instToks I)

include hs hall hm0 hwf hready htoks

theorem mapRel_iso :
    Nonempty ((interp q T0).MapRel A ≃[Spec.L q] (encoding q).Univ I) := by
  classical
  set w0 : Fin D → A := fun _ => m0 with hw0
  set E := elems els T0 w0 with hE
  have hpad0 : ∀ j : Fin D, 0 ≤ j.val → w0 j = m0 := fun _ _ => rfl
  have hsort := sorted_elems els hs T0 w0
  have hnd : E.Nodup := by
    refine hsort.imp ?_
    intro a b h heq
    subst heq
    exact kLt_irrefl _ h
  have hmap : E.map (fun e => tokAt T0 e.1 e.2) = instToks I := by
    rw [elems_toks els T0 hwf w0]; exact htoks
  have hlen : E.length = (instToks I).length := by rw [← hmap, List.length_map]
  have hminiff : ∀ v : Fin D → A, ∀ k, (padF (L := L) k).Realize v ↔
      ∀ j : Fin D, k ≤ j.val → v j = m0 := by
    intro v k
    rw [realize_padF]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    exact ⟨fun h => le_antisymm (h m0) (hm0 _), fun h y => h ▸ hm0 y⟩
  have hmemE : ∀ e : Elem D A, e ∈ E ↔ (domF T0 e.1).Realize e.2 ∧
      ∀ j : Fin D, depth T0 e.1 ≤ j.val → e.2 j = m0 := by
    intro e
    rw [hE, mem_elems els m0 hall T0 w0 hpad0 e]
    simp
  -- the map from positions to elements
  let g : Fin (instToks I).length → (interp q T0).MapRel A := fun i =>
    ⟨(⟨(E[i.val]'(by rw [hlen]; exact i.isLt)).1,
        elems_slots els T0 w0 _ (List.getElem_mem _)⟩, (E[i.val]'(by rw [hlen]; exact i.isLt)).2),
      by
        have := (hmemE _).mp (List.getElem_mem (l := E) (by rw [hlen]; exact i.isLt))
        exact Formula.realize_inf.mpr ⟨this.1, (hminiff _ _).mpr this.2⟩⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    have h1 := congrArg (fun x : (interp q T0).MapRel A => (x.1.1.1, x.1.2)) hij
    simp only [g] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hg_surj : Function.Surjective g := by
    rintro ⟨⟨τ, v⟩, hdom⟩
    have hdom' := Formula.realize_inf.mp hdom
    have hmem : (τ.1, v) ∈ E := (hmemE _).mpr ⟨hdom'.1, (hminiff _ _).mp hdom'.2⟩
    obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨i, by rw [← hlen]; exact hi⟩, ?_⟩
    apply Subtype.ext
    simp only [g]
    rw [Prod.ext_iff] at hei ⊢
    exact ⟨Subtype.ext hei.1, hei.2⟩
  let eqv : Fin (instToks I).length ≃ (interp q T0).MapRel A := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  have hEget : ∀ i : Fin (instToks I).length, ((eqv i).1.1.1, (eqv i).1.2) =
      E[i.val]'(by rw [hlen]; exact i.isLt) := fun i => rfl
  -- the word at a position
  have hword : ∀ (i : ℕ) (hi : i < E.length),
      (instToks I)[i]'(by rw [← hlen]; exact hi) = tokAt T0 E[i].1 E[i].2 := by
    intro i hi
    simp only [← hmap, List.getElem_map]
  have hsubOK := subOK_top els m0 hall T0 hwf w0 hpad0 [] hready
  refine ⟨(⟨eqv, fun f => isEmptyElim f, ?_⟩ : (encoding q).Univ I ≃[Spec.L q] _).symm⟩
  intro n R x
  -- coordinates and slots of the images
  have hx : ∀ k, ((eqv (x k)).1.1.1, (eqv (x k)).1.2) =
      E[(x k).val]'(by rw [hlen]; exact (x k).isLt) := fun k => hEget (x k)
  have hkey : ∀ (i j : ℕ) (hi : i < E.length) (hj : j < E.length),
      kLt (rk T0 E[i]) (rk T0 E[j]) ↔ i < j := by
    intro i j hi hj
    constructor
    · intro h
      by_contra hc
      rcases Nat.lt_or_ge j i with hlt | hge
      · exact kLt_asymm h (List.pairwise_iff_getElem.mp hsort j i hj hi hlt)
      · have : i = j := by omega
        subst this
        exact kLt_irrefl _ h
    · intro h
      exact List.pairwise_iff_getElem.mp hsort i j hi hj h
  have hsubchar : ∀ (i j : ℕ) (hi : i < E.length) (hj : j < E.length),
      ((isStart T0 E[i].1 = true ∧ E[j].1 = endPath T0 E[i].1) ∧
        ∀ k : Fin D, k.val < depth T0 E[j].1 → E[i].2 k = E[j].2 k) ↔
      ((instToks I)[i]'(by rw [← hlen]; exact hi)).isReg = true ∧
        j + 1 = i + termLen ((instToks I).drop i) := by
    intro i j hi hj
    rw [hword i hi, ← isStart_iff els T0 hwf w0 _ (List.getElem_mem hi), ← hmap]
    constructor
    · rintro ⟨⟨hst, hpath⟩, hagree⟩
      refine ⟨hst, ?_⟩
      obtain ⟨n, hn, hle, hterm, hlast, hend⟩ := subOK_index hsubOK i hi hst
      rw [hterm]
      have hEj : E[j] = endElem m0 T0 E[i] := by
        have hpadj := ((hmemE _).mp (List.getElem_mem hj)).2
        refine Prod.ext hpath ?_
        funext k
        simp only [endElem, trunc]
        split
        · next hk => rw [← hpath] at hk; exact (hagree k hk).symm
        · next hk => rw [← hpath] at hk; exact hpadj k (by omega)
      rw [← hend] at hEj
      have := (List.Nodup.getElem_inj_iff hnd).mp hEj
      omega
    · rintro ⟨hst, hjeq⟩
      obtain ⟨n, hn, hle, hterm, hlast, hend⟩ := subOK_index hsubOK i hi hst
      rw [hterm] at hjeq
      have hEj : E[j] = endElem m0 T0 E[i] := by
        rw [← hend]; congr 1; omega
      refine ⟨⟨hst, by rw [hEj]; rfl⟩, fun k hk => ?_⟩
      rw [hEj] at hk ⊢
      simp only [endElem, trunc] at hk ⊢
      rw [if_pos hk]
  cases R with
  | tok t =>
    have h0 : (x 0).val < E.length := by rw [hlen]; exact (x 0).isLt
    have key := realize_tokF els T0 w0 (E[(x 0).val]) (List.getElem_mem h0) t
    have hw := hword (x 0).val h0
    show ((tokF T0 (E[(x 0).val]).1 t).relabel (fun j => ((0 : Fin 1), j))).Realize
        (fun p => (E[(x p.1).val]'(by rw [hlen]; exact (x p.1).isLt)).2 p.2) ↔
      ((instToks I).get (show Fin (instToks I).length from x 0) == t) = true
    rw [Formula.realize_relabel, beq_iff_eq, List.get_eq_getElem, hw]
    exact key
  | lt =>
    have h0 : (x 0).val < E.length := by rw [hlen]; exact (x 0).isLt
    have h1 : (x 1).val < E.length := by rw [hlen]; exact (x 1).isLt
    show (kLtF (key T0 (E[(x 0).val]).1) (key T0 (E[(x 1).val]).1)).Realize
        (fun p => (E[(x p.1).val]'(by rw [hlen]; exact (x p.1).isLt)).2 p.2) ↔
      decide ((show Fin (instToks I).length from x 0) < (show Fin (instToks I).length from x 1)) = true
    rw [realize_kLtF, decide_eq_true_iff, Fin.lt_def]
    exact hkey _ _ h0 h1
  | sub =>
    have h0 : (x 0).val < E.length := by rw [hlen]; exact (x 0).isLt
    have h1 : (x 1).val < E.length := by rw [hlen]; exact (x 1).isLt
    show (subF T0 (E[(x 0).val]).1 (E[(x 1).val]).1).Realize
        (fun p => (E[(x p.1).val]'(by rw [hlen]; exact (x p.1).isLt)).2 p.2) ↔
      (((instToks I).get (show Fin (instToks I).length from x 0)).isReg &&
        ((show Fin (instToks I).length from x 1).val + 1 ==
          (show Fin (instToks I).length from x 0).val +
        termLen ((instToks I).drop (show Fin (instToks I).length from x 0).val))) = true
    rw [realize_subF, Bool.and_eq_true, beq_iff_eq, List.get_eq_getElem]
    exact hsubchar _ _ h0 h1

end Iso

end Tmpl
