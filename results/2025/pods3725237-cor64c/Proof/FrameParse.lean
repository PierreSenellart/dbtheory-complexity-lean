import Proof.FrameWF
import Proof.Pres
import Proof.General

/-!
# Reading back the interpreted structure

The concrete instance read from the interpreted structure: one disjunct, no
output variables, and one atom per atom element, whose source and target are
the positions of its source and target variables and whose label is the
disjunction of the ranks of the letters of its occurrences.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PF

namespace Gadget

variable {VK AK LK : Type} [DecidableEq VK] [DecidableEq AK] [DecidableEq LK]
  [Fintype VK] [Fintype AK] [Fintype LK] {G : Gadget VK AK LK}
  {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

instance finiteM : Finite (G.M A) := RelFOInterpretation.mapRel_finite _ _

noncomputable instance fintypeM : Fintype (G.M A) := Fintype.ofFinite _

variable (G A) in
/-- The numbering of the elements in the order of `lt`. -/
noncomputable def ord : G.M A ≃ Fin (Fintype.card (G.M A)) := PP.ordE wfOrder

theorem isOrd_ord : IsOrd (ord G A) := PP.isOrd_ordE _

variable (G A) in
/-- The presentation read by `Spec.parse`. -/
noncomputable abbrev S : FinPresentation Language.crpqMin := presOf (ord G A)

variable (G A) in
/-- The numbering, with the codomain of the presentation. -/
noncomputable def ordS : G.M A ≃ Fin (S G A).card := ord G A

theorem U_S (R : Language.crpqMin.Relations 1) (x : G.M A) :
    U (S G A) R (ordS G A x) = true ↔ RelMap R ![x] :=
  (PP.U_presOf (ord G A) R (ordS G A x)).trans
    (Iff.of_eq (congrArg (fun y => RelMap R ![y]) ((ord G A).symm_apply_apply x)))

theorem B_S (R : Language.crpqMin.Relations 2) (x y : G.M A) :
    B (S G A) R (ordS G A x) (ordS G A y) = true ↔ RelMap R ![x, y] :=
  (PP.B_presOf (ord G A) R (ordS G A x) (ordS G A y)).trans
    (Iff.of_eq (congrArg₂ (fun y z => RelMap R ![y, z]) ((ord G A).symm_apply_apply x)
      ((ord G A).symm_apply_apply y)))

/-! ### Elements -/

theorem domI {t : Tag VK AK LK} {w : Fin 3 → A} (h : (G.domF t).Realize w) :
    (G.interp.domFormula t).Realize w := h

/-- The element with a given tag and coordinates in the domain. -/
def elt (t : Tag VK AK LK) (w : Fin 3 → A) (h : (G.domF t).Realize w) : G.M A := ⟨(t, w), domI h⟩

@[simp] theorem tag_elt {t : Tag VK AK LK} {w : Fin 3 → A} {h : (G.domF t).Realize w} :
    tag (elt t w h) = t := rfl

@[simp] theorem co_elt {t : Tag VK AK LK} {w : Fin 3 → A} {h : (G.domF t).Realize w} :
    co (elt t w h) = w := rfl

theorem eq_elt (x : G.M A) : x = elt (tag x) (co x) (dom_of x) := rfl

open Classical in
/-- The element with a given tag and coordinates (junk if not in the domain). -/
noncomputable def mkElt (t : Tag VK AK LK) (w : Fin 3 → A) : G.M A :=
  if h : (G.domF t).Realize w then elt t w h else D0 G A

theorem mkElt_of {t : Tag VK AK LK} {w : Fin 3 → A} (h : (G.domF t).Realize w) :
    mkElt (G := G) t w = elt t w h := by
  unfold mkElt; exact dif_pos h

/-- The source variable of an atom. -/
noncomputable def srcOf (T : G.M A) : G.M A :=
  match tag T with
  | .atom a => mkElt (.var (G.aSrc a).1) (selW (G.aSrc a).2 (G.var_ar (G.aSrc a).1) (co T))
  | _ => T

/-- The target variable of an atom. -/
noncomputable def tgtOf (T : G.M A) : G.M A :=
  match tag T with
  | .atom a => mkElt (.var (G.aTgt a).1) (selW (G.aTgt a).2 (G.var_ar (G.aTgt a).1) (co T))
  | _ => T

/-- The factor of an atom. -/
noncomputable def facOf (T : G.M A) : G.M A :=
  match tag T with
  | .atom a => mkElt (.fac a) (co T)
  | _ => T

/-- The occurrences of an atom. -/
noncomputable def occOf (T : G.M A) (b : Bool) : G.M A :=
  match tag T with
  | .atom a => mkElt (.occ a b) (co T)
  | _ => T

/-- The letter of an occurrence. -/
noncomputable def labOf (o : G.M A) : G.M A :=
  match tag o with
  | .occ a b =>
    match G.aLet a b with
    | some (l, σ) => mkElt (.letter l) (selW σ (G.lar l) (co o))
    | none => o
  | _ => o

theorem atom_parts {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    Canon (G.aar a) (co T) ∧ (G.aDom a).Realize (co T) := by
  have := dom_parts (dom_of T); rw [h] at this; exact this

theorem srcOf_eq (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    srcOf T = elt (.var (G.aSrc a).1) (selW (G.aSrc a).2 (G.var_ar (G.aSrc a).1) (co T))
      (aDom_src_ok hG a _ (atom_parts h).1 (atom_parts h).2) := by
  simp only [srcOf, h]; exact mkElt_of _

theorem tgtOf_eq (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    tgtOf T = elt (.var (G.aTgt a).1) (selW (G.aTgt a).2 (G.var_ar (G.aTgt a).1) (co T))
      (aDom_tgt_ok hG a _ (atom_parts h).1 (atom_parts h).2) := by
  simp only [tgtOf, h]; exact mkElt_of _

theorem dom_fac {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    (G.domF (.fac a)).Realize (co T) :=
  (domF_iff _ _).mpr (atom_parts h)

theorem facOf_eq {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    facOf T = elt (.fac a) (co T) (dom_fac h) := by
  simp only [facOf, h]; exact mkElt_of _

theorem dom_occ {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) {b : Bool}
    (hb : (G.aLet a b).isSome = true) : (G.domF (.occ a b)).Realize (co T) :=
  (domF_iff _ _).mpr ⟨(atom_parts h).1, (atom_parts h).2, hb⟩

theorem occOf_eq {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) {b : Bool}
    (hb : (G.aLet a b).isSome = true) : occOf T b = elt (.occ a b) (co T) (dom_occ h hb) := by
  simp only [occOf, h]; exact mkElt_of _

theorem src_srcOf (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    CMSrc T (srcOf T) := by
  rw [srcOf_eq hG h, src_iff, tag_elt, co_elt, h]
  exact ⟨rfl, fun i hi => selW_lt i hi⟩

theorem tgt_tgtOf (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    CMTgt T (tgtOf T) := by
  rw [tgtOf_eq hG h, tgt_iff, tag_elt, co_elt, h]
  exact ⟨rfl, fun i hi => selW_lt i hi⟩

theorem src_iff_srcOf (hG : G.Ok) {T y : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    CMSrc T y ↔ y = srcOf T :=
  ⟨fun hy => src_unique hy (src_srcOf hG h), fun hy => hy ▸ src_srcOf hG h⟩

theorem tgt_iff_tgtOf (hG : G.Ok) {T y : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    CMTgt T y ↔ y = tgtOf T :=
  ⟨fun hy => tgt_unique hy (tgt_tgtOf hG h), fun hy => hy ▸ tgt_tgtOf hG h⟩

theorem labOf_eq (hG : G.Ok) {o : G.M A} {a : AK ⊕ VK} {b : Bool} (h : tag o = .occ a b)
    {l : LK ⊕ VK} {σ : Sel} (hl : G.aLet a b = some (l, σ)) :
    labOf o = elt (.letter l) (selW σ (G.lar l) (co o))
      (aDom_let_ok hG a b l σ hl (co o) (by
        have := dom_parts (dom_of o); rw [h] at this; exact this.1) (by
        have := dom_parts (dom_of o); rw [h] at this; exact this.2.1)) := by
  simp only [labOf, h, hl]; exact mkElt_of _

theorem lab_labOf (hG : G.Ok) {o : G.M A} {a : AK ⊕ VK} {b : Bool} (h : tag o = .occ a b) :
    CMLab o (labOf o) := by
  have hs : (G.aLet a b).isSome = true := by
    have := dom_parts (dom_of o); rw [h] at this; exact this.2.2
  obtain ⟨⟨l, σ⟩, hl⟩ := Option.isSome_iff_exists.mp hs
  rw [labOf_eq hG h hl, lab_iff, tag_elt, co_elt, h]
  exact ⟨σ, hl, fun i hi => selW_lt i hi⟩

theorem lab_iff_labOf (hG : G.Ok) {o y : G.M A} {a : AK ⊕ VK} {b : Bool} (h : tag o = .occ a b) :
    CMLab o y ↔ y = labOf o :=
  ⟨fun hy => lab_unique hy (lab_labOf hG h), fun hy => hy ▸ lab_labOf hG h⟩

theorem fac_own_iff {T F : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    (CMFac F ∧ CMOwn F T) ↔ F = facOf T := by
  rw [fac_iff, own_iff, facOf_eq h]
  constructor
  · rintro ⟨hf, ho⟩
    rcases F with ⟨⟨tf, wf⟩, hF⟩
    simp only [tag, co] at hf ho h ⊢
    rw [h] at ho
    cases tf <;> simp [Tag.sort] at hf
    simp only [OwnP] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rfl
  · rintro rfl
    simp [h, Tag.sort, OwnP]

theorem occ_own_iff {T o : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    (CMOcc o ∧ CMOwn o (facOf T)) ↔
      ∃ b, ∃ hb : (G.aLet a b).isSome = true, o = occOf T b := by
  rw [occ_iff, own_iff, facOf_eq h]
  constructor
  · rintro ⟨hf, ho⟩
    rcases o with ⟨⟨tf, wf⟩, hF⟩
    simp only [tag, co] at hf ho ⊢
    cases tf <;> simp [Tag.sort] at hf
    rename_i a' b
    simp only [OwnP] at ho
    obtain ⟨rfl, rfl⟩ := ho
    have hs : (G.aLet a' b).isSome = true := (dom_parts_i (G := G) hF).2.2
    exact ⟨b, hs, by rw [occOf_eq h hs]; rfl⟩
  · rintro ⟨b, hb, rfl⟩
    rw [occOf_eq h hb]
    simp [Tag.sort, OwnP]

theorem atom_own_D0 (T : G.M A) : (CMAtom T ∧ CMOwn T (D0 G A)) ↔ CMAtom T := by
  refine ⟨And.left, fun h => ⟨h, own_D0 T (Or.inr ?_)⟩⟩
  rw [atom_iff] at h
  rcases ht : tag T with _ | _ | _ | _ | a | _ | _ <;> rw [ht] at h <;> simp [Tag.sort] at h
  exact ⟨a, rfl⟩

theorem disj_iff_D0 (x : G.M A) : CMDisj x ↔ x = D0 G A := by
  rw [disj_iff]
  constructor
  · intro h
    apply eq_D0
    rcases ht : tag x <;> rw [ht] at h <;> simp_all [Tag.sort]
  · rintro rfl; rfl

/-! ### The parsed instance -/

theorem forall_fin (P : Fin (S G A).card → Prop) :
    (∀ z, P z) ↔ ∀ x : G.M A, P (ordS G A x) :=
  ⟨fun h x => h _, fun h z => by simpa using h ((ordS G A).symm z)⟩

theorem elems_disj : elems (S G A) (U (S G A) cmDisj) = [ordS G A (D0 G A)] := by
  apply PP.elems_eq_singleton
  rw [forall_fin]
  intro x
  rw [U_S]
  exact (disj_iff_D0 x).trans (by simp)

theorem elems_out (y : G.M A) :
    elems (S G A) (fun z => U (S G A) cmOut z && B (S G A) cmOwn z (ordS G A y)) = [] := by
  apply PP.elems_eq_nil
  intro z
  obtain ⟨x, rfl⟩ := (ordS G A).surjective z
  simp only [Bool.and_eq_false_iff]
  left
  rw [Bool.eq_false_iff, ne_eq, U_S]
  rw [show RelMap cmOut ![x] ↔ CMOut x from Iff.rfl, out_iff]
  rcases x with ⟨⟨t, w⟩, _⟩
  cases t <;> simp [Tag.sort]

theorem mem_elems_atom (z : Fin (S G A).card) :
    z ∈ elems (S G A) (fun z => U (S G A) cmAtom z && B (S G A) cmOwn z (ordS G A (D0 G A))) ↔
      CMAtom ((ordS G A).symm z) := by
  obtain ⟨x, rfl⟩ := (ordS G A).surjective z
  rw [PP.mem_elems]
  simp only [Bool.and_eq_true, Equiv.symm_apply_apply]
  rw [U_S, B_S]
  exact atom_own_D0 x

theorem elems_fac {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    elems (S G A) (fun z => U (S G A) cmFac z && B (S G A) cmOwn z (ordS G A T)) =
      [ordS G A (facOf T)] := by
  apply PP.elems_eq_singleton
  rw [forall_fin]
  intro x
  simp only [Bool.and_eq_true]
  rw [U_S, B_S]
  exact (fac_own_iff h).trans (by simp)

theorem plus_false (x : G.M A) : U (S G A) cmPlus (ordS G A x) = false := by
  rw [Bool.eq_false_iff, ne_eq, U_S]
  exact plus_iff x

theorem target_src (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    target (S G A) cmSrc (ordS G A T) = (ordS G A (srcOf T)).val := by
  apply PP.target_eq
  rw [forall_fin]
  intro x
  rw [B_S]
  exact (src_iff_srcOf hG h).trans (by simp)

theorem target_tgt (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    target (S G A) cmTgt (ordS G A T) = (ordS G A (tgtOf T)).val := by
  apply PP.target_eq
  rw [forall_fin]
  intro x
  rw [B_S]
  exact (tgt_iff_tgtOf hG h).trans (by simp)

/-- The rank of a letter. -/
noncomputable def rk (ℓ : G.M A) : ℕ := PP.rkS (S G A) (ordS G A ℓ)

theorem letterOf_occ (hG : G.Ok) {o : G.M A} {a : AK ⊕ VK} {b : Bool} (h : tag o = .occ a b) :
    letterOf (S G A) (ordS G A o) = rk (labOf o) := by
  rw [PP.letterOf_eq (S G A) (ordS G A o) (ordS G A (labOf o))]
  · rfl
  · rw [forall_fin]
    intro x
    rw [B_S]
    exact (lab_iff_labOf hG h).trans (by simp)

/-- The parsed atom of an atom element. -/
noncomputable def pA (T : G.M A) : SREAtom := parseAtom (S G A) (ordS G A T)

/-- The letters of an atom element. -/
noncomputable def letL (T : G.M A) : List ℕ :=
  (occsOf (S G A) (ordS G A (facOf T))).map (letterOf (S G A))

theorem pA_eq (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    pA T = ⟨(ordS G A (srcOf T)).val, [.alt (letL T)], (ordS G A (tgtOf T)).val⟩ := by
  unfold pA parseAtom
  rw [target_src hG h, target_tgt hG h, elems_fac h]
  simp only [List.map_cons, List.map_nil]
  unfold parseFactor
  rw [plus_false]
  rfl

theorem lets_pA (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) :
    PG.lets (pA T) = letL T := by
  rw [pA_eq hG h]; rfl

theorem mem_letL (hG : G.Ok) {T : G.M A} {a : AK ⊕ VK} (h : tag T = .atom a) (n : ℕ) :
    n ∈ letL T ↔ ∃ b, ∃ _ : (G.aLet a b).isSome = true, n = rk (labOf (occOf T b)) := by
  unfold letL occsOf
  simp only [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := (ordS G A).surjective z
    rw [PP.mem_elems] at hz
    simp only [Bool.and_eq_true] at hz
    rw [U_S, B_S] at hz
    obtain ⟨b, hb, rfl⟩ := (occ_own_iff h).mp hz
    refine ⟨b, hb, ?_⟩
    rw [occOf_eq h hb]
    exact letterOf_occ hG rfl
  · rintro ⟨b, hb, rfl⟩
    refine ⟨ordS G A (occOf T b), ?_, ?_⟩
    · rw [PP.mem_elems]
      simp only [Bool.and_eq_true]
      rw [U_S, B_S]
      exact (occ_own_iff h).mpr ⟨b, hb, rfl⟩
    · rw [occOf_eq h hb]
      exact letterOf_occ hG rfl

/-- The parsed query. -/
noncomputable def gam : SRECRPQ := parseQuery (S G A) (ordS G A (D0 G A))

theorem parse_eq : parse (S G A) =
    ⟨numLetters (S G A), [gam (G := G) (A := A)], (elems (S G A) (U (S G A) cmKunit)).length⟩ := by
  unfold parse
  rw [elems_disj]
  rfl

theorem gam_outputs : (gam (G := G) (A := A)).outputs = [] := by
  unfold gam parseQuery
  simp only
  rw [elems_out]
  rfl

theorem mem_gam_atoms (hG : G.Ok) (α : SREAtom) :
    α ∈ (gam (G := G) (A := A)).atoms ↔ ∃ T : G.M A, (∃ a, tag T = .atom a) ∧ α = pA T := by
  unfold gam parseQuery
  simp only [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := (ordS G A).surjective z
    rw [mem_elems_atom, Equiv.symm_apply_apply, atom_iff] at hz
    rcases ht : tag x with _ | _ | _ | _ | a | _ | _ <;> rw [ht] at hz <;> simp [Tag.sort] at hz
    exact ⟨x, ⟨a, ht⟩, rfl⟩
  · rintro ⟨T, ⟨a, ha⟩, rfl⟩
    refine ⟨ordS G A T, ?_, rfl⟩
    rw [mem_elems_atom, Equiv.symm_apply_apply, atom_iff, ha]
    rfl

end Gadget

end PF
