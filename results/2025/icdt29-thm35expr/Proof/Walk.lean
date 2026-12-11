import Proof.Index

/-!
# The walk, at the Lean level

The states of the SO(TC) walk deciding linear FC-Datalog with a fixed word, as records of
relations, and its transition relation. A state holds

* `pend a`: the relation atom `a` is a pending goal;
* `th i r v`: in the frame of the rule `r`, the variable `v` has the value `fac i`;
* `pv i p`: the prefix of the image of a pattern ending at position `p` is `fac i`
  (scratch space, guessed at each step);
* `corr`: the relation of equal indices (checked by every step);
* `rch`: an over-approximation of the transitive dependency relation (checked at the start).

A step picks a pending goal, a rule for it and a frame for that rule, and replaces the goal
by the relation atoms of the rule. The frames are indexed by rules; a rule whose frame still
has pending goals cannot be reused. This module proves soundness.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity Problem

namespace FCProof

open Classical

/-! ### Factors of the word -/

/-- The factors of `w`, without repetition. -/
def facts (w : List ℕ) : List (List ℕ) := ((w.tails).flatMap List.inits).dedup

theorem mem_facts {w x : List ℕ} : x ∈ facts w ↔ x <:+: w := by
  rw [facts, List.mem_dedup, List.mem_flatMap, List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨t, (List.mem_inits _ _).mp hx, (List.mem_tails _ _).mp ht⟩
  · rintro ⟨t, hx, ht⟩
    exact ⟨t, (List.mem_tails _ _).mpr ht, (List.mem_inits _ _).mpr hx⟩

theorem nodup_facts (w : List ℕ) : (facts w).Nodup := List.nodup_dedup _

/-- The number of factors. -/
abbrev nF (w : List ℕ) : ℕ := (facts w).length

/-- The factor of index `i`. -/
def fac (w : List ℕ) (i : Fin (nF w)) : List ℕ := (facts w).get i

theorem fac_infix (w : List ℕ) (i : Fin (nF w)) : fac w i <:+: w :=
  mem_facts.mp (List.get_mem _ _)

theorem fac_inj {w : List ℕ} {i j : Fin (nF w)} (h : fac w i = fac w j) : i = j :=
  (nodup_facts w).get_inj_iff.mp h

/-- The index of a factor. -/
def facIdx (w : List ℕ) (x : List ℕ) (hx : x <:+: w) : Fin (nF w) :=
  ⟨(facts w).idxOf x, List.idxOf_lt_length_of_mem (mem_facts.mpr hx)⟩

theorem fac_facIdx (w : List ℕ) (x : List ℕ) (hx : x <:+: w) : fac w (facIdx w x hx) = x :=
  List.getElem_idxOf _

theorem exists_fac {w x : List ℕ} (hx : x <:+: w) : ∃ i, fac w i = x := ⟨_, fac_facIdx w x hx⟩

/-- The index of the word itself. -/
def iW (w : List ℕ) : Fin (nF w) := facIdx w w (List.infix_refl w)

/-- The index of the empty word. -/
def iE (w : List ℕ) : Fin (nF w) := facIdx w [] List.nil_infix

theorem fac_iW (w : List ℕ) : fac w (iW w) = w := fac_facIdx _ _ _
theorem fac_iE (w : List ℕ) : fac w (iE w) = [] := fac_facIdx _ _ _

/-! ### States -/

/-- A state of the walk. -/
structure WRec (A : Type) (n : ℕ) where
  pend : A → Prop
  th : Fin n → A → A → Prop
  pv : Fin n → A → Prop
  corr : A → A → Prop
  rch : A → A → Prop

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

section Defs

variable (w : List ℕ) (k : ℕ)

/-- The value of the variable `v` in the frame of `r`. -/
noncomputable def thF (ρ : WRec A (nF w)) (r v : A) : List ℕ :=
  if h : ∃ i, ρ.th i r v then fac w h.choose else []

/-- The position `p` holds a terminal whose letter is the only letter of `f`. -/
def TermIs (p : A) : List ℕ → Prop
  | [c] => cntA (UnitOf · p) = c
  | _ => False

/-- The image of the position `p` in the frame of `r` is `fac l`. -/
def Img (ρ : WRec A (nF w)) (r : A) (l : Fin (nF w)) (p : A) : Prop :=
  (∃ v, PosVar p v ∧ ρ.th l r v) ∨ ((∀ v, ¬ PosVar p v) ∧ TermIs p (fac w l))

/-- The frame of `r` is a `w`-substitution satisfying the pattern equations of `r`. -/
def FrameOK (ρ : WRec A (nF w)) (r : A) : Prop :=
  (∀ v, IsVar v → ∃ i, ρ.th i r v) ∧
  (∀ v i j, ρ.th i r v → ρ.th j r v → i = j) ∧
  (∀ u, IsUniv u → ρ.th (iW w) r u) ∧
  ∀ a, InBody a r → IsEqAtom a → ∀ x, EqLhs a x →
    ((∀ p, ¬ PosOf p a) → ρ.th (iE w) r x) ∧
    (∀ p, PosOf p a → ∃ i, ρ.pv i p) ∧
    (∀ p i, PosOf p a → ρ.pv i p →
      (First p → Img w ρ r i p) ∧
      (∀ p', Succ p' p → ∃ j l, ρ.pv j p' ∧ Img w ρ r l p ∧ fac w j ++ fac w l = fac w i) ∧
      (Last p → ρ.th i r x))

/-- A step of the walk. -/
def StepL (ρ σ : WRec A (nF w)) : Prop :=
  CorrOK ρ.corr ∧ ∃ a r r' s : A, ρ.pend a ∧ InBody a r ∧ IsRule r' ∧ AtomSym a s ∧
    HeadSym r' s ∧ (∀ b, ρ.pend b → InBody b r' → b = a) ∧ FrameOK w σ r' ∧
    (∀ p, PosOf p a → ∃ p', PosOf p' r' ∧ ρ.corr p p') ∧
    (∀ p', PosOf p' r' → ∃ p, PosOf p a ∧ ρ.corr p p') ∧
    (∀ p p' v v', PosOf p a → PosOf p' r' → ρ.corr p p' → PosVar p v → PosVar p' v' →
      ∀ i, ρ.th i r v ↔ σ.th i r' v') ∧
    (∀ b, σ.pend b ↔ (ρ.pend b ∧ b ≠ a) ∨ (InBody b r' ∧ IsRelAtom b)) ∧
    (∀ r'' v i, r'' ≠ r' → (σ.th i r'' v ↔ ρ.th i r'' v))

/-- The accepting states: no pending goal. -/
def TgtL (σ : WRec A (nF w)) : Prop := ∀ a, ¬ σ.pend a

/-- `c` elements satisfy `P`. -/
def AtLeast (c : ℕ) (P : A → Prop) : Prop :=
  ∃ f : Fin c → A, (∀ i j, i ≠ j → f i ≠ f j) ∧ ∀ i, P (f i)

/-- Owners with equally many members, through `C`. -/
def SameCnt (C : A → A → Prop) (o1 o2 : A) : Prop :=
  (∀ x, Mem x o1 → ∃ y, Mem y o2 ∧ C x y) ∧ (∀ y, Mem y o2 → ∃ x, Mem x o1 ∧ C x y)

/-- The Boolean-program checks, with counts compared through `C`. -/
def BoolF (C : A → A → Prop) : Prop :=
  (∀ d d' s : A, IsDecl d → IsDecl d' → DeclSym d s → DeclSym d' s → d = d') ∧
  (∃ d s : A, IsDecl d ∧ IsAns s ∧ DeclSym d s ∧ ∀ e, ¬ UnitOf e d) ∧
  ∀ r : A, IsRule r →
    (∃ d s, IsDecl d ∧ DeclSym d s ∧ HeadSym r s ∧ SameCnt C d r) ∧
    (∃ a, InBody a r) ∧
    (∀ p v, PosOf p r → PosVar p v →
      ∃ a, InBody a r ∧ (EqLhs a v ∨ ∃ p', PosOf p' a ∧ PosVar p' v)) ∧
    (∀ a, InBody a r → IsEqAtom a → ∀ p, PosOf p a → (∀ v, ¬ PosVar p v) →
      ¬ AtLeast k (UnitOf · p)) ∧
    (∀ a, InBody a r → IsRelAtom a →
      ∃ d s, IsDecl d ∧ DeclSym d s ∧ AtomSym a s ∧ SameCnt C d a)

/-- The linearity checks, with the dependency relation over-approximated by `R`. -/
def LinF (R : A → A → Prop) : Prop :=
  (∀ x y, DepA x y → R x y) ∧ (∀ x y z, R x y → R y z → R x z) ∧
  ∀ r a b h sa sb : A, IsRule r → InBody a r → InBody b r → a ≠ b → IsRelAtom a →
    IsRelAtom b → HeadSym r h → AtomSym a sa → AtomSym b sb →
    ¬ (R h sa ∧ R sa h ∧ R h sb ∧ R sb h)

/-- The initial frame: a rule for `Ans` without head arguments. -/
def InitF (ρ : WRec A (nF w)) : Prop :=
  ∃ r0 s : A, IsRule r0 ∧ HeadSym r0 s ∧ IsAns s ∧ (∀ p, ¬ PosOf p r0) ∧ FrameOK w ρ r0 ∧
    ∀ a, ρ.pend a ↔ InBody a r0 ∧ IsRelAtom a

/-- The starting states. -/
def SrcL (ρ : WRec A (nF w)) : Prop :=
  WF A ∧ CorrOK ρ.corr ∧ BoolF k ρ.corr ∧ LinF ρ.rch ∧ InitF w ρ

end Defs

/-! ### Counting -/

theorem atLeast_iff {c : ℕ} {P : A → Prop} (hw : WF A) : AtLeast c P ↔ c ≤ cntA P := by
  constructor
  · rintro ⟨f, hf, hP⟩
    have hinj : Function.Injective f := fun i j h => by_contra fun hne => hf i j hne h
    rw [cntA]
    have : (Finset.univ.image f) ⊆ (ordList P).toFinset := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      simp only [List.mem_toFinset, mem_ordList hw]
      exact hP i
    have h1 := Finset.card_le_card this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (List.toFinset_card_le _)
  · intro h
    refine ⟨fun i => (ordList P)[i.1]'(lt_of_lt_of_le i.2 h), fun i j hij he => hij ?_,
      fun i => (mem_ordList hw).mp (List.getElem_mem _)⟩
    exact Fin.ext ((nodup_ordList hw P).getElem_inj_iff.mp he)

/-! ### Soundness -/

/-- The image of a position, under the values of a frame. -/
noncomputable def imgP (θ : A → List ℕ) (p : A) : List ℕ :=
  if ∃ v, PosVar p v then θ (varOf p) else [cntA (UnitOf · p)]

theorem imgA_eq (θ : A → List ℕ) (a : A) : imgA θ a = (posL a).flatMap (imgP θ) := rfl


section Sound

variable (w : List ℕ) (k : ℕ) (hw : WF A)
include hw

/-- The meaning of a state: every pending goal holds. -/
def SemL (ρ : WRec A (nF w)) : Prop :=
  ∀ a r s : A, ρ.pend a → InBody a r → AtomSym a s → DerivedA w s (argT (thF w ρ r) a)

theorem thF_eq {ρ : WRec A (nF w)} {r v : A} {i : Fin (nF w)}
    (hfun : ∀ i j, ρ.th i r v → ρ.th j r v → i = j) (h : ρ.th i r v) : thF w ρ r v = fac w i := by
  have hex : ∃ i, ρ.th i r v := ⟨i, h⟩
  rw [thF, dif_pos hex, hfun _ _ hex.choose_spec h]

theorem thF_infix (ρ : WRec A (nF w)) (r v : A) : thF w ρ r v <:+: w := by
  unfold thF
  split
  · exact fac_infix _ _
  · exact List.nil_infix

theorem img_eq {ρ : WRec A (nF w)} {r p : A} {l : Fin (nF w)}
    (hfun : ∀ v i j, ρ.th i r v → ρ.th j r v → i = j) (h : Img w ρ r l p) :
    fac w l = imgP (thF w ρ r) p := by
  rcases h with ⟨v, hv, ht⟩ | ⟨hnv, ht⟩
  · rw [imgP, if_pos ⟨v, hv⟩, theF_posVar hw hv, thF_eq w hw (hfun v) ht]
  · rw [imgP, if_neg (by push Not; exact hnv)]
    unfold TermIs at ht
    split at ht
    · next c hc => rw [hc, ht]
    · exact ht.elim

theorem frame_eq {ρ : WRec A (nF w)} {r : A} (hF : FrameOK w ρ r) {a x : A}
    (ha : InBody a r) (he : IsEqAtom a) (hx : EqLhs a x) :
    thF w ρ r x = imgA (thF w ρ r) a := by
  obtain ⟨-, hfun, -, heq⟩ := hF
  obtain ⟨hnil, hex, hpv⟩ := heq a ha he x hx
  have hao : IsRule a ∨ IsEqAtom a ∨ IsRelAtom a := Or.inr (Or.inl he)
  have hmem : ∀ p, Mem p a ↔ PosOf p a := fun p => by
    rw [← mem_memL hw, memL_eq_posL hw hao, mem_posL hw]
  -- prefix values
  have key : ∀ m (hm : m < (memL a).length) (i : Fin (nF w)), ρ.pv i ((memL a)[m]) →
      fac w i = ((posL a).take (m + 1)).flatMap (imgP (thF w ρ r)) := by
    intro m
    induction m with
    | zero =>
      intro hm i hi
      have hp : Mem (memL a)[0] a := (mem_memL hw).mp (List.getElem_mem hm)
      have hf : First (memL a)[0] := (first_iff hw).mpr ⟨⟨a, hp⟩, gidx_getElem hw hm⟩
      have := ((hpv _ i ((hmem _).mp hp) hi).1 hf)
      rw [img_eq w hw hfun this]
      rw [← memL_eq_posL hw hao, List.take_succ, List.take_zero, List.nil_append,
        List.getElem?_eq_getElem hm]
      simp
    | succ m ih =>
      intro hm i hi
      have hm' : m < (memL a).length := by omega
      have hp : Mem (memL a)[m + 1] a := (mem_memL hw).mp (List.getElem_mem hm)
      have hp' : Mem (memL a)[m] a := (mem_memL hw).mp (List.getElem_mem hm')
      have hs : Succ (memL a)[m] (memL a)[m + 1] :=
        (succ_iff hw).mpr ⟨a, hp', hp, by rw [gidx_getElem hw hm, gidx_getElem hw hm']⟩
      obtain ⟨j, l, hj, hl, hjl⟩ := (hpv _ i ((hmem _).mp hp) hi).2.1 _ hs
      rw [← hjl, ih hm' j hj, img_eq w hw hfun hl, ← memL_eq_posL hw hao,
        List.take_succ (i := m + 1), List.getElem?_eq_getElem hm, List.flatMap_append]
      simp
  by_cases h0 : (memL a).length = 0
  · have hnp : ∀ p, ¬ PosOf p a := fun p hp => by
      have := List.length_pos_of_mem ((mem_memL hw).mpr ((hmem p).mpr hp))
      omega
    rw [thF_eq w hw (hfun x) (hnil hnp), fac_iE, imgA_eq, ← memL_eq_posL hw hao,
      List.length_eq_zero_iff.mp h0]
    rfl
  · have hlt : (memL a).length - 1 < (memL a).length := by omega
    have hp : Mem (memL a)[(memL a).length - 1] a := (mem_memL hw).mp (List.getElem_mem hlt)
    obtain ⟨i, hi⟩ := hex _ ((hmem _).mp hp)
    have hlast : Last (memL a)[(memL a).length - 1] :=
      (last_iff hw).mpr ⟨a, hp, by rw [gidx_getElem hw hlt]; omega⟩
    rw [thF_eq w hw (hfun x) ((hpv _ i ((hmem _).mp hp) hi).2.2 hlast), key _ hlt i hi,
      imgA_eq, show (memL a).length - 1 + 1 = (posL a).length by
        rw [← memL_eq_posL hw hao]; omega, List.take_length]

/-- A frame that is a `w`-substitution satisfying the equations of its rule, and whose
relation atoms all hold, derives the head. -/
theorem derivedA_of_frame {ρ : WRec A (nF w)} {r s : A} (hr : IsRule r) (hs : HeadSym r s)
    (hF : FrameOK w ρ r)
    (hrel : ∀ a, InBody a r → IsRelAtom a → ∀ s', AtomSym a s' →
      DerivedA w s' (argT (thF w ρ r) a)) :
    DerivedA w s (argT (thF w ρ r) r) := by
  refine DerivedA.mk r s hr hs _ ?_ (thF_infix w hw ρ r) ?_ hrel
  · intro u hu
    rw [thF_eq w hw (hF.2.1 u) (hF.2.2.1 u hu), fac_iW]
  · intro a ha he x hx
    exact frame_eq w hw hF ha he hx

theorem argT_congr {θ θ' : A → List ℕ} {o o' : A} (ho : IsRule o ∨ IsEqAtom o ∨ IsRelAtom o)
    (ho' : IsRule o' ∨ IsEqAtom o' ∨ IsRelAtom o') (hl : (memL o).length = (memL o').length)
    (h : ∀ p p', Mem p o → Mem p' o' → CorrT p p' → θ (varOf p) = θ' (varOf p')) :
    argT θ o = argT θ' o' := by
  rw [argT, argT, ← memL_eq_posL hw ho, ← memL_eq_posL hw ho']
  exact (map_eq_iff_corr hw _ _).mpr ⟨hl, h⟩

theorem semL_of_step {ρ σ : WRec A (nF w)} (hst : StepL w ρ σ) (hS : SemL w σ) :
    SemL w ρ := by
  obtain ⟨hC, a, r, r', s, hpa, har, hr', has, hr's, hu, hF, hm1, hm2, hm3, hpend, hth⟩ := hst
  intro b rb sb hpb hbrb hbs
  by_cases hba : b = a
  · subst hba
    have hrb : rb = r := by
      obtain ⟨y, -, hu'⟩ := hw.fun_inBody b (hw.typ_inBody b r har).1
      rw [hu' rb hbrb, hu' r har]
    have hsb : sb = s := by
      obtain ⟨y, -, hu'⟩ := hw.fun_atomSym b (hw.typ_atomSym b s has).1
      rw [hu' sb hbs, hu' s has]
    subst hrb hsb
    have hra : IsRelAtom b := (hw.typ_atomSym b sb has).1
    have hd := derivedA_of_frame w hw hr' hr's hF fun c hc hrc s' hs' =>
      hS c r' s' ((hpend c).mpr (Or.inr ⟨hc, hrc⟩)) hc hs'
    have : argT (thF w σ r') r' = argT (thF w ρ rb) b := by
      have hcorr : ∀ x y, ρ.corr x y ↔ CorrT x y := fun x y => corrOK_iff hw hC
      refine argT_congr hw (Or.inl hr') (Or.inr (Or.inr hra)) ?_ ?_
      · refine ((length_eq_iff_corr hw).mpr ⟨fun p' hp' => ?_, fun p hp => ?_⟩)
        · have hp'' : PosOf p' r' := by
            rw [← mem_posL hw, ← memL_eq_posL hw (Or.inl hr'), mem_memL hw]; exact hp'
          obtain ⟨p, hp, hc⟩ := hm2 p' hp''
          exact ⟨p, Or.inl hp, by
            have := (hcorr p p').mp hc
            exact ⟨this.2.1, this.1, this.2.2.symm⟩⟩
        · have hp'' : PosOf p b := by
            rw [← mem_posL hw, ← memL_eq_posL hw (Or.inr (Or.inr hra)), mem_memL hw]; exact hp
          obtain ⟨p', hp', hc⟩ := hm1 p hp''
          exact ⟨p', Or.inl hp', by
            have := (hcorr p p').mp hc
            exact ⟨this.2.1, this.1, this.2.2.symm⟩⟩
      · intro p' p hp' hp hc
        have hp'' : PosOf p' r' := by
          rw [← mem_posL hw, ← memL_eq_posL hw (Or.inl hr'), mem_memL hw]; exact hp'
        have hp3 : PosOf p b := by
          rw [← mem_posL hw, ← memL_eq_posL hw (Or.inr (Or.inr hra)), mem_memL hw]; exact hp
        have hc' : ρ.corr p p' := (hcorr p p').mpr ⟨hc.2.1, hc.1, hc.2.2.symm⟩
        have hv := posVar_varOf hw (hw.pos_var p b hp3 (Or.inr hra))
        have hv' := posVar_varOf hw (hw.pos_var p' r' hp'' (Or.inl hr'))
        have hiff := hm3 p p' _ _ hp3 hp'' hc' hv hv'
        obtain ⟨i, hi⟩ := hF.1 _ (hw.typ_posVar p' _ hv').2
        rw [thF_eq w hw (hF.2.1 _) hi, thF_eq w hw (fun i j h1 h2 => ?_) ((hiff i).mpr hi)]
        exact hF.2.1 _ i j ((hiff i).mp h1) ((hiff j).mp h2)
    rw [← this]
    exact hd
  · have hpb' : σ.pend b := (hpend b).mpr (Or.inl ⟨hpb, hba⟩)
    have hne : rb ≠ r' := fun he => hba (hu b hpb (he ▸ hbrb))
    have : thF w σ rb = thF w ρ rb := by
      funext v
      unfold thF
      simp only [hth rb v _ hne]
    rw [← this]
    exact hS b rb sb hpb' hbrb hbs

theorem semL_of_reach {ρ σ : WRec A (nF w)} (h : Relation.ReflTransGen (StepL w) ρ σ)
    (ht : TgtL w σ) : SemL w ρ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun a r s hp => absurd hp (ht a)
  | head hst _ ih => exact semL_of_step w hw hst ih

theorem accepts_of_src {ρ : WRec A (nF w)} (hS : SemL w ρ) (hI : InitF w ρ) :
    ∃ s : A, IsAns s ∧ DerivedA w s [] := by
  obtain ⟨r0, s, hr0, hs, ha, hnp, hF, hpend⟩ := hI
  refine ⟨s, ha, ?_⟩
  have hd := derivedA_of_frame w hw hr0 hs hF fun c hc hrc s' hs' =>
    hS c r0 s' ((hpend c).mpr ⟨hc, hrc⟩) hc hs'
  have : argT (thF w ρ r0) r0 = [] := by
    rw [argT, List.map_eq_nil_iff, posL, ordList_eq_nil hw]
    exact hnp
  rwa [this] at hd

end Sound

end FCProof
