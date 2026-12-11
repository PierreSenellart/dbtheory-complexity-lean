import Proof.RedIIA

/-!
# The reduction in case I
-/

open Turing.MultiTapeTM Finset Cslib.Complexity

namespace Problem

theorem cu_eq (r w l : ℕ) : cu r w l = ((1 + w * r + l : ℕ) : ℤ) := rfl

/-- The membership pairs of case I, as a list. -/
def MIL (n : ℕ) (EL : List (ℕ × ℕ)) (r d : ℕ) : List (ℤ × ℤ) :=
  EL.flatMap (fun e => (List.range r).map fun l => (cu r e.1 l, ev n e))
    ++ EL.flatMap (fun e => (List.range r).map fun l => (cu r (n + e.2) l, ev n e))
    ++ EL.map (fun e => ((0 : ℤ), ev n e))
    ++ (List.range d).flatMap (fun t => EL.map fun e => (bv t, ev n e))

theorem MIL_toFinset (n : ℕ) (EL : List (ℕ × ℕ)) (r d : ℕ) :
    (MIL n EL r d).toFinset = MI n EL.toFinset r d := by
  ext ⟨u, v⟩
  rw [mem_MI, List.mem_toFinset]
  unfold MIL
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq, List.mem_toFinset, Prod.exists]
  constructor
  · rintro (((⟨a, b, he, l, hl, rfl, rfl⟩ | ⟨a, b, he, l, hl, rfl, rfl⟩) | ⟨a, b, he, rfl, rfl⟩) |
      ⟨t, ht, a, b, he, rfl, rfl⟩)
    · exact Or.inl ⟨a, b, he, a, Or.inl rfl, l, hl, rfl, rfl⟩
    · exact Or.inl ⟨a, b, he, n + b, Or.inr rfl, l, hl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a, b, he, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨t, ht, a, b, he, rfl, rfl⟩)
  · rintro (⟨a, b, he, w, hw, l, hl, rfl, rfl⟩ | ⟨a, b, he, rfl, rfl⟩ | ⟨t, ht, a, b, he, rfl, rfl⟩)
    · rcases hw with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl ⟨w, b, he, l, hl, rfl, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨a, b, he, l, hl, rfl, rfl⟩))
    · exact Or.inl (Or.inr ⟨a, b, he, rfl, rfl⟩)
    · exact Or.inr ⟨t, ht, a, b, he, rfl, rfl⟩

/-- The element values of the players of case I. -/
def elemsIL (n r d : ℕ) : List ℤ :=
  ((List.range (2 * n)).flatMap fun w => (List.range r).map fun l => cu r w l) ++ [0] ++
    (List.range d).map bv

theorem MIL_poly {γ : Type} {encIn : γ ↪ List Bool} {n r d : γ → ℕ} {EL : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hr : ComputableInPolyTime r encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hEL : ComputableInPolyTime EL encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun g => MIL (n g) (EL g) (r g) (d g)) encIn
      (encList (encPair encIntBin encIntBin)) := by
  unfold MIL
  have hel : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => cu (r q.1.1) q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encIntBin := by
    simp only [cu_eq]
    have h : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => 1 + q.1.2 * r q.1.1 + q.2)
        (encPair (encPair encIn encUnary) encUnary) encUnary := by
      have := hr.comp ((ComputableInPolyTime.fst encIn encUnary).comp
        (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
      polytime
    exact ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.unary_to_binary.comp h)
  have hp1 := edgePart_poly (el := fun g w l => cu (r g) w l) hn hr hEL hel (fun _ e => e.1)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hp2 := edgePart_poly (el := fun g w l => cu (r g) w l) hn hr hEL hel (fun g e => n g + e.2) (by
    have := hn.comp (ComputableInPolyTime.fst encIn (encPair encUnary encUnary))
    have := (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encIn (encPair encUnary encUnary))
    polytime)
  have hev : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => ev (n p.1) p.2)
      (encPair encIn (encPair encUnary encUnary)) encIntBin :=
    ev_poly.comp (g := fun p : γ × (ℕ × ℕ) => (n p.1, p.2))
      ((hn.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hp3 : ComputableInPolyTime (fun g => (EL g).map fun e => ((0 : ℤ), ev (n g) e)) encIn
      (encList (encPair encIntBin encIntBin)) :=
    ComputableInPolyTime.mapWithInput (f := fun g e => ((0 : ℤ), ev (n g) e)) hEL
      ((ComputableInPolyTime.const 0).prod hev)
  have hp4 : ComputableInPolyTime (fun g => (List.range (d g)).flatMap fun t =>
      (EL g).map fun e => (bv t, ev (n g) e)) encIn (encList (encPair encIntBin encIntBin)) := by
    have hEL' : ComputableInPolyTime (fun p : γ × ℕ => EL p.1) (encPair encIn encUnary)
        (encList (encPair encUnary encUnary)) := hEL.comp (ComputableInPolyTime.fst _ _)
    have hb : ComputableInPolyTime (fun q : (γ × ℕ) × (ℕ × ℕ) => (bv q.1.2, ev (n q.1.1) q.2))
        (encPair (encPair encIn encUnary) (encPair encUnary encUnary)) (encPair encIntBin encIntBin) :=
      (bv_poly.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
        (ev_poly.comp (g := fun q : (γ × ℕ) × (ℕ × ℕ) => (n q.1.1, q.2))
          ((hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.snd _ _)))
    have hm := ComputableInPolyTime.mapWithInput (f := fun (p : γ × ℕ) e => (bv p.2, ev (n p.1) e))
      hEL' hb
    exact ComputableInPolyTime.flatMapWithInput (f := fun g t => (EL g).map fun e => (bv t, ev (n g) e))
      (ComputableInPolyTime.range.comp hd) hm
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hp1 hp2) hp3) hp4

attribute [local irreducible] rI cu

section
variable (p : Param) (D : IData p.case.val.1)

/-- The endogenous facts of case I, as a list. -/
def endoIL (n : ℕ) (EL : List (ℕ × ℕ)) (r d : ℕ) : List Fact :=
  (elemsIL n r d).map (fun u => toFact D.x D.y (D.aX, (u, 0))) ++
    (EL.map (ev n)).map (fun v => toFact D.x D.y (D.aY, (0, v)))

/-- The exogenous facts of case I, as a list. -/
noncomputable def exoIL (n : ℕ) (EL : List (ℕ × ℕ)) (r d : ℕ) : List Fact :=
  fullPartL D.x D.y p.case.val.1 {D.aX, D.aY} (MIL n EL r d)

theorem endoIL_toFinset (A : List (List Bool)) (d : ℕ) :
    (endoIL p D A.length (edgeList A) (rI A) d).toFinset = (instI D A d).endo := by
  unfold endoIL instI instI' DBof PpI UcI VeI BlI elemsIL
  ext f
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map,
    List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton, Finset.mem_image,
    Finset.mem_insert, Finset.mem_product, Finset.mem_range, mem_edgeList]
  constructor
  · rintro ((⟨u, ((⟨w, hw, l, hl, rfl⟩ | rfl) | ⟨t, ht, rfl⟩), rfl⟩) | ⟨v, ⟨e, he, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨Sum.inl (cu (rI A) w l), Or.inr (Or.inl (Or.inl ⟨(w, l), ⟨hw, hl⟩, rfl⟩)), rfl⟩, rfl⟩
    · exact ⟨_, ⟨Sum.inl 0, Or.inl rfl, rfl⟩, rfl⟩
    · exact ⟨_, ⟨Sum.inl (bv t), Or.inr (Or.inr ⟨t, ht, rfl⟩), rfl⟩, rfl⟩
    · exact ⟨_, ⟨Sum.inr (ev A.length e), Or.inr (Or.inl (Or.inr ⟨e, he, rfl⟩)), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rcases ha with rfl | ((⟨wl, ⟨hw, hl⟩, rfl⟩ | ⟨e, he, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨0, Or.inl (Or.inr rfl), rfl⟩
    · exact Or.inl ⟨_, Or.inl (Or.inl ⟨wl.1, hw, wl.2, hl, rfl⟩), rfl⟩
    · exact Or.inr ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨t, ht, rfl⟩, rfl⟩

theorem exoIL_toFinset (A : List (List Bool)) (d : ℕ) :
    (exoIL p D A.length (edgeList A) (rI A) d).toFinset = (instI D A d).exo := by
  unfold exoIL instI instI'
  rw [fullPartL_toFinset, MIL_toFinset, edgeList_toFinset]

theorem instI_poly : ComputableInPolyTime (fun x : List (List Bool) × ℕ => instI D x.1 x.2)
    (encPair encBoolTable encUnary) Spec.enc := by
  have hEL : ComputableInPolyTime (fun x : List (List Bool) × ℕ => edgeList x.1)
      (encPair encBoolTable encUnary) (encList (encPair encUnary encUnary)) :=
    edgeList_poly.comp (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime (fun x : List (List Bool) × ℕ => x.1.length)
      (encPair encBoolTable encUnary) encUnary := by polytime
  have hr : ComputableInPolyTime (fun x : List (List Bool) × ℕ => rI x.1)
      (encPair encBoolTable encUnary) encUnary := by
    have h : (fun x : List (List Bool) × ℕ => rI x.1) = fun x => (edgeList x.1).length + 1 := by
      funext x; unfold rI; rw [length_edgeList]
    rw [h]
    have h2 : ComputableInPolyTime (fun x : List (List Bool) × ℕ => (edgeList x.1).length)
        (encPair encBoolTable encUnary) encUnary := (ComputableInPolyTime.length_list _).comp hEL
    polytime
  have hd : ComputableInPolyTime (fun x : List (List Bool) × ℕ => x.2)
      (encPair encBoolTable encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hX : ComputableInPolyTime (fun u : ℤ => toFact D.x D.y (D.aX, (u, 0))) encIntBin
      Spec.encFact := (toFact_poly D.x D.y D.aX).comp (by polytime)
  have hY : ComputableInPolyTime (fun v : ℤ => toFact D.x D.y (D.aY, (0, v))) encIntBin
      Spec.encFact := (toFact_poly D.x D.y D.aY).comp (by polytime)
  have hel : ComputableInPolyTime (fun x : List (List Bool) × ℕ => elemsIL x.1.length (rI x.1) x.2)
      (encPair encBoolTable encUnary) (encList encIntBin) := by
    unfold elemsIL
    have hcu : ComputableInPolyTime (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ => cu (rI q.1.1.1) q.1.2 q.2)
        (encPair (encPair (encPair encBoolTable encUnary) encUnary) encUnary) encIntBin := by
      simp only [cu_eq]
      have h : ComputableInPolyTime (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ =>
          1 + q.1.2 * rI q.1.1.1 + q.2)
          (encPair (encPair (encPair encBoolTable encUnary) encUnary) encUnary) encUnary := by
        have := hr.comp ((ComputableInPolyTime.fst (encPair encBoolTable encUnary) encUnary).comp
          (ComputableInPolyTime.fst (encPair (encPair encBoolTable encUnary) encUnary) encUnary))
        polytime
      exact ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.unary_to_binary.comp h)
    have hin : ComputableInPolyTime (fun q : (List (List Bool) × ℕ) × ℕ =>
        (List.range (rI q.1.1)).map fun l => cu (rI q.1.1) q.2 l)
        (encPair (encPair encBoolTable encUnary) encUnary) (encList encIntBin) :=
      ComputableInPolyTime.mapWithInput (f := fun (q : (List (List Bool) × ℕ) × ℕ) l =>
        cu (rI q.1.1) q.2 l) (ComputableInPolyTime.range.comp (hr.comp (ComputableInPolyTime.fst _ _)))
        hcu
    have hr2 : ComputableInPolyTime (fun x : List (List Bool) × ℕ => List.range (2 * x.1.length))
        (encPair encBoolTable encUnary) (encList encUnary) := by polytime
    have hp1 : ComputableInPolyTime (fun x : List (List Bool) × ℕ =>
        (List.range (2 * x.1.length)).flatMap fun w => (List.range (rI x.1)).map fun l => cu (rI x.1) w l)
        (encPair encBoolTable encUnary) (encList encIntBin) :=
      ComputableInPolyTime.flatMapWithInput (f := fun x w =>
        (List.range (rI x.1)).map fun l => cu (rI x.1) w l) hr2 hin
    have hp3 : ComputableInPolyTime (fun x : List (List Bool) × ℕ => (List.range x.2).map bv)
        (encPair encBoolTable encUnary) (encList encIntBin) :=
      ComputableInPolyTime.mapWithInput (f := fun _ t => bv t)
        (ComputableInPolyTime.range.comp hd) (bv_poly.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hp1
      (ComputableInPolyTime.const [0])) hp3
  apply enc_poly _ (fun x => endoIL p D x.1.length (edgeList x.1) (rI x.1) x.2)
    (fun x => exoIL p D x.1.length (edgeList x.1) (rI x.1) x.2)
    (fun _ => toFact D.x D.y (D.aX, (0, 0)))
  · intro x; exact endoIL_toFinset p D x.1 x.2
  · intro x; exact exoIL_toFinset p D x.1 x.2
  · intro x; rfl
  · unfold endoIL
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.mapWithInput hel (hX.comp (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.mapWithInput hEL
        (ev_poly.comp ((hn.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))))
        (hY.comp (ComputableInPolyTime.snd _ _)))
  · unfold exoIL
    exact fullPartL_poly D.x D.y _ _ (MIL_poly hn hr hd hEL)
  · exact ComputableInPolyTime.const _

end

theorem KI_eq (A : List (List Bool)) :
    KI A = 2 * A.length * ((edgeList A).length + 1) + (edgeList A).length := by
  unfold KI rI; rw [length_edgeList]

theorem KI_poly : ComputableInPolyTime KI encBoolTable encUnary := by
  rw [show KI = fun A => 2 * A.length * ((edgeList A).length + 1) + (edgeList A).length from
    funext KI_eq]
  have hn : ComputableInPolyTime (fun A : List (List Bool) => A.length) encBoolTable encUnary :=
    ComputableInPolyTime.length_list _
  have hs : ComputableInPolyTime (fun A : List (List Bool) => (edgeList A).length) encBoolTable
      encUnary := (ComputableInPolyTime.length_list _).comp edgeList_poly
  have h : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.1 * (q.2 + 1) + q.2)
      (encPair encUnary encUnary) encUnary := by polytime
  exact h.comp (hn.prod hs)

section
variable (p : Param) (D : IData p.case.val.1)

/-- The instances queried in case I. -/
def instsI (A : List (List Bool)) : List Instance :=
  (List.range (KI A + 1)).map fun d => instI D A d

theorem instsI_poly : ComputableInPolyTime (instsI p D) encBoolTable (encList Spec.enc) := by
  have hr : ComputableInPolyTime (fun A : List (List Bool) => List.range (KI A + 1)) encBoolTable
      (encList encUnary) := by
    have := KI_poly
    polytime
  exact ComputableInPolyTime.mapWithInput (f := fun A d => instI D A d) hr (instI_poly p D)

end

/-- The number of bits read per value, case I. -/
def WI (A : List (List Bool)) : ℕ := 4 * ((2 * KI A + 1) * (2 * KI A + 1) + KI A) + 4

theorem WI_poly : ComputableInPolyTime WI encBoolTable encUnary := by
  have h : ComputableInPolyTime (fun K : ℕ => 4 * ((2 * K + 1) * (2 * K + 1) + K) + 4) encUnary
      encUnary := by polytime
  exact h.comp KI_poly

/-- The inner sum of the extraction, in integers. -/
def innerZ (K i : ℕ) (P : List ℤ) : ℤ :=
  ((List.range (K + 1)).map fun k => recoverDZ K P k * (sgn (k + i) * (k.choose i : ℤ))).sum

/-- The post-processing of case I. -/
def postI (x : List (List Bool) × List ℚ) : ℕ :=
  if x.1.length = 0 then 1 else
    (((List.range ((edgeList x.1).length + 1)).map fun i =>
      ((i.choose x.1.length : ℕ) : ℤ) * innerZ (KI x.1) i (scaledP (KI x.1) x.2)).sum).natAbs

theorem innerZ_poly : ComputableInPolyTime (fun x : (ℕ × ℕ) × List ℤ => innerZ x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) (encList encIntBin)) encIntBin := by
  unfold innerZ
  have hr : ComputableInPolyTime (fun x : (ℕ × ℕ) × List ℤ => List.range (x.1.1 + 1))
      (encPair (encPair encUnary encUnary) (encList encIntBin)) (encList encUnary) := by polytime
  have hR : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℤ) × ℕ => recoverDZ q.1.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encIntBin)) encUnary) encIntBin :=
    recoverDZ_poly.comp (g := fun q : ((ℕ × ℕ) × List ℤ) × ℕ => ((q.1.1.1, q.1.2), q.2)) (by polytime)
  have hs : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℤ) × ℕ => sgn (q.2 + q.1.1.2))
      (encPair (encPair (encPair encUnary encUnary) (encList encIntBin)) encUnary) encIntBin :=
    sgn_poly.comp (by polytime)
  have hc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℤ) × ℕ => ((q.2.choose q.1.1.2 : ℕ) : ℤ))
      (encPair (encPair (encPair encUnary encUnary) (encList encIntBin)) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_choose' (by polytime)
      (by polytime))
  have hb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℤ) × ℕ =>
      recoverDZ q.1.1.1 q.1.2 q.2 * (sgn (q.2 + q.1.1.2) * ((q.2.choose q.1.1.2 : ℕ) : ℤ)))
      (encPair (encPair (encPair encUnary encUnary) (encList encIntBin)) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_mul.comp (hR.prod (ComputableInPolyTime.intBin_mul.comp (hs.prod hc)))
  exact ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput
    (f := fun (x : (ℕ × ℕ) × List ℤ) k =>
      recoverDZ x.1.1 x.2 k * (sgn (k + x.1.2) * ((k.choose x.1.2 : ℕ) : ℤ))) hr hb)

attribute [local irreducible] KI scaledP recoverDZ innerZ in
theorem postI_poly : ComputableInPolyTime postI (encPair encBoolTable (encList encRat)) encNat := by
  unfold postI
  have hs : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => (edgeList x.1).length)
      (encPair encBoolTable (encList encRat)) encUnary :=
    (ComputableInPolyTime.length_list _).comp (edgeList_poly.comp (ComputableInPolyTime.fst _ _))
  have hK : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => KI x.1)
      (encPair encBoolTable (encList encRat)) encUnary := KI_poly.comp (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => x.1.length)
      (encPair encBoolTable (encList encRat)) encUnary := by polytime
  have hP : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => scaledP (KI x.1) x.2)
      (encPair encBoolTable (encList encRat)) (encList encIntBin) :=
    scaledP_poly.comp (g := fun x : List (List Bool) × List ℚ => (KI x.1, x.2))
      (hK.prod (ComputableInPolyTime.snd _ _))
  have hr : ComputableInPolyTime (fun x : List (List Bool) × List ℚ =>
      List.range ((edgeList x.1).length + 1)) (encPair encBoolTable (encList encRat))
      (encList encUnary) := by polytime
  have hI : ComputableInPolyTime (fun q : (List (List Bool) × List ℚ) × ℕ =>
      innerZ (KI q.1.1) q.2 (scaledP (KI q.1.1) q.1.2))
      (encPair (encPair encBoolTable (encList encRat)) encUnary) encIntBin :=
    innerZ_poly.comp (g := fun q : (List (List Bool) × List ℚ) × ℕ =>
      ((KI q.1.1, q.2), scaledP (KI q.1.1) q.1.2))
      (((hK.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).prod
        (hP.comp (ComputableInPolyTime.fst _ _)))
  have hc : ComputableInPolyTime (fun q : (List (List Bool) × List ℚ) × ℕ =>
      ((q.2.choose q.1.1.length : ℕ) : ℤ))
      (encPair (encPair encBoolTable (encList encRat)) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_choose' (by polytime)
      (by polytime))
  have hsum := ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput
    (f := fun (x : List (List Bool) × List ℚ) i =>
      ((i.choose x.1.length : ℕ) : ℤ) * innerZ (KI x.1) i (scaledP (KI x.1) x.2)) hr
    (ComputableInPolyTime.intBin_mul.comp (hc.prod hI)))
  have hcnd : ComputableInPolyTime (fun x : List (List Bool) × List ℚ => decide (x.1.length < 1))
      (encPair encBoolTable (encList encRat)) encBool := by polytime
  have h := ComputableInPolyTime.ite' hcnd (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.intBin_natAbs.comp hsum)
  convert h using 2 with x
  simp only [Nat.lt_one_iff, decide_eq_true_eq, Function.comp]

/-- The count of the coalitions of size `k` with marginal contribution `1`. -/
noncomputable def cntI (A : List (List Bool)) (k : ℕ) : ℕ :=
  (((UcI A.length (rI A) ∪ VeI A.length (edges A)).powersetCard k).filter fun C =>
    (∃ e ∈ edges A, Sum.inr (ev A.length e) ∈ C) ∧
      ¬ (∃ q ∈ MI A.length (edges A) (rI A) 0, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C)).card

theorem coeff_genI_cnt (A : List (List Bool)) (k : ℕ) :
    (genI A.length (edges A) (rI A)).coeff k = (cntI A k : ℚ) := by
  rw [coeff_genI]
  unfold margI cntI
  rw [sum_boole]

theorem cntI_le (A : List (List Bool)) (k : ℕ) : cntI A k ≤ (KI A).choose k := by
  unfold cntI
  have hc : (UcI A.length (rI A) ∪ VeI A.length (edges A)).card = KI A := by
    rw [card_union_of_disjoint disjoint_UcI_VeI, card_UcI,
      card_VeI (fun e he => (edges_lt e he).2)]
    rfl
  rw [← hc, ← card_powersetCard]
  exact card_filter_le _ _

theorem shapley_instI_cnt (p : Param) (D : IData p.case.val.1) (hτ : p.tau = fun _ => 1)
    (A : List (List Bool)) (d : ℕ) :
    shapley p (instI D A d) = ∑ k ∈ range (KI A + 1), shapCoeff k (KI A + d + 1) * (cntI A k : ℚ) := by
  rw [shapley_instI p D hτ A d]
  simp_rw [coeff_genI_cnt]

theorem perm_nil {A : List (List Bool)} (h : A.length = 0) : ZeroOnePermanent A = 1 := by
  rw [List.length_eq_zero_iff] at h
  subst h
  rw [← coverCount_eq_perm]
  unfold coverCount
  simp [vset]
  rfl

/-- **The reduction in case I.** -/
theorem perm_oracle_I (p : Param) (D : IData p.case.val.1) (hτ : p.tau = fun _ => 1) :
    ComputableInPolyTimeWithOracle (bitGraph Spec.enc (count p)) ZeroOnePermanent
      encBoolTable encNat := by
  apply reduction p (instsI p D) WI postI (instsI_poly p D) WI_poly postI_poly
  · intro A I hI
    unfold instsI at hI
    rw [List.mem_map] at hI
    obtain ⟨d, _, rfl⟩ := hI
    exact valid_instI p D A d
  · intro A I hI
    unfold instsI at hI
    rw [List.mem_map] at hI
    obtain ⟨d, hd, rfl⟩ := hI
    rw [List.mem_range] at hd
    set K := KI A
    have hsh := shapley_instI_cnt p D hτ A d
    obtain ⟨⟨z, hz⟩, h0, hle⟩ := shap_sum_props K (K + d + 1) (by omega) (cntI A)
    rw [← hsh] at hz h0 hle
    have hL : (K + d + 1).factorial ≤ 2 ^ ((2 * K + 1) * (2 * K + 1) + K) := by
      calc (K + d + 1).factorial ≤ 2 ^ ((K + d + 1) * (K + d + 1)) := factorial_le_two_pow _
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
          have : K + d + 1 ≤ 2 * K + 1 := by omega
          nlinarith)
    have hsum : ∑ k ∈ range (K + 1), (cntI A k : ℚ) ≤ 2 ^ K := by
      have : ∑ k ∈ range (K + 1), (cntI A k : ℚ) ≤ ∑ k ∈ range (K + 1), ((K.choose k : ℕ) : ℚ) :=
        sum_le_sum fun k _ => by exact_mod_cast cntI_le A k
      refine this.trans ?_
      rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
    have hR : |shapley p (instI D A d)| ≤ 2 ^ ((2 * K + 1) * (2 * K + 1) + K) := by
      rw [abs_of_nonneg h0]
      refine hle.trans (hsum.trans ?_)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact ratCode_lt _ _ _ (Nat.factorial_pos _) hL ⟨z, by exact_mod_cast hz⟩ hR
  · intro A
    unfold postI instsI
    simp only
    split_ifs with hn0
    · exact (perm_nil hn0).symm
    · have hn : 1 ≤ A.length := by omega
      rw [List.map_map]
      set K := KI A
      set vals := (List.range (K + 1)).map (shapley p ∘ fun d => instI D A d)
      have hv : ∀ e ≤ K, vals.getD e 0 = ∑ k ∈ range (K + 1), shapCoeff k (K + e + 1) * (cntI A k : ℚ) := by
        intro e he
        rw [List.getD_eq_getElem _ _ (by simp [vals]; omega), List.getElem_map, List.getElem_range]
        exact shapley_instI_cnt p D hτ A e
      have hx : ∀ k ≤ K, recoverDZ K (scaledP K vals) k = (cntI A k : ℤ) := by
        intro k hk
        apply recoverDZ_spec
        rw [recoverD_congr K _ (Pd K (fun k => (cntI A k : ℚ))) (fun e he => scaledP_getD K vals _ hv e he),
          recoverD_Pd _ _ hk]
        push_cast; rfl
      have hinner : ∀ i, ((innerZ K i (scaledP K vals) : ℤ) : ℚ) = ∑ k ∈ range (K + 1),
          (genI A.length (edges A) (rI A)).coeff k * ((-1) ^ (k + i) * (k.choose i : ℚ)) := by
        intro i
        unfold innerZ
        rw [Int.cast_list_sum, List.map_map, sum_range_list]
        apply sum_congr rfl
        intro k hk
        simp only [Function.comp]
        rw [hx k (Nat.lt_succ_iff.1 (mem_range.1 hk)), coeff_genI_cnt]
        push_cast
        rw [sgn_eq]
      have hdeg : (genI A.length (edges A) (rI A)).natDegree ≤ K := by
        have := natDegree_genI_le (n := A.length) (E := edges A) edges_lt (rI A)
        simp only [K, KI]; omega
      have hext := extractI A (rI A) (by unfold rI; omega) hn K hdeg
      have hfin : (((List.range ((edgeList A).length + 1)).map fun i =>
          ((i.choose A.length : ℕ) : ℤ) * innerZ K i (scaledP K vals)).sum : ℚ) =
          (ZeroOnePermanent A : ℚ) := by
        rw [Int.cast_list_sum, List.map_map, sum_range_list, length_edgeList, ← coverCount_eq_perm,
          ← hext]
        apply sum_congr rfl
        intro i _
        simp only [Function.comp]
        push_cast
        rw [hinner]
      have hfin' : ((List.range ((edgeList A).length + 1)).map fun i =>
          ((i.choose A.length : ℕ) : ℤ) * innerZ K i (scaledP K vals)).sum = (ZeroOnePermanent A : ℤ) := by
        exact_mod_cast hfin
      rw [hfin', Int.natAbs_natCast]

end Problem
