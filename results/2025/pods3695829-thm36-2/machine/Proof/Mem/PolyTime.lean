import Proof.Mem.Game
import Proof.Hard.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits

/-!
# Membership in PSPACE: the verifier is polynomial-time
-/

namespace Mem

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

abbrev encF : Fact ↪ List Bool := Spec.encFact
abbrev encSt : St ↪ List Bool :=
  encPair (encOption encBool) (encPair (encList encF) (encPair (encList encNat) (encList encF)))
abbrev encRA : RawAtom ↪ List Bool := encPair encNat (encList encNat)
abbrev encRR : RawRule ↪ List Bool := encPair encRA (encPair (encList encRA) (encList encNat))

section Basic

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem fact_parts : ComputableInPolyTime (fun f : Fact => (f.pred, f.args)) encF
    (encPair encNat (encList encNat)) := ComputableInPolyTime.of_eq fun _ => rfl

theorem fact_pred {f : γ → Fact} (hf : ComputableInPolyTime f encIn encF) :
    ComputableInPolyTime (fun c => (f c).pred) encIn encNat :=
  (ComputableInPolyTime.fst _ _).comp (fact_parts.comp hf)

theorem fact_args {f : γ → Fact} (hf : ComputableInPolyTime f encIn encF) :
    ComputableInPolyTime (fun c => (f c).args) encIn (encList encNat) :=
  (ComputableInPolyTime.snd _ _).comp (fact_parts.comp hf)

theorem inst_db {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => (a c).db) encIn (Spec.encFinset Spec.encFact) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun i : Instance => (i.db, i.tuple, i.bag)) Spec.enc Spec.encFields).comp ha)

theorem inst_tuple {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => (a c).tuple) encIn (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.of_eq fun _ => rfl : ComputableInPolyTime
      (fun i : Instance => (i.db, i.tuple, i.bag)) Spec.enc Spec.encFields).comp ha))

theorem inst_bag {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => (a c).bag) encIn (Spec.encFinset Spec.encBagPair) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.of_eq fun _ => rfl : ComputableInPolyTime
      (fun i : Instance => (i.db, i.tuple, i.bag)) Spec.enc Spec.encFields).comp ha))

theorem dbL_pt {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => dbL (a c)) encIn (encList encF) :=
  (ComputableInPolyTime.of_eq fun s => encList_elems _ s : ComputableInPolyTime
    (elems Spec.encFact) (Spec.encFinset Spec.encFact) (encList encF)).comp (inst_db ha)

theorem bagL_pt {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => bagL (a c)) encIn (encList (encPair encF encNat)) :=
  (ComputableInPolyTime.of_eq fun s => encList_elems _ s : ComputableInPolyTime
    (elems Spec.encBagPair) (Spec.encFinset Spec.encBagPair) (encList Spec.encBagPair)).comp
      (inst_bag ha)

theorem bf_pt {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => bf (a c)) encIn (encList encF) := by
  unfold bf
  exact ComputableInPolyTime.mapWithInput (f := fun _ (p : Fact × ℕ) => p.1) (bagL_pt ha)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))

theorem B0_pt {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => B0 (a c)) encIn (encList encNat) := by
  unfold B0
  exact ComputableInPolyTime.mapWithInput (f := fun _ (p : Fact × ℕ) => p.2) (bagL_pt ha)
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))

theorem domL_pt {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => domL (a c)) encIn (encList encNat) := by
  unfold domL
  exact ComputableInPolyTime.flatMapWithInput (f := fun _ (f : Fact) => f.args) (dbL_pt ha)
    (fact_args (ComputableInPolyTime.snd _ _))

theorem Len_pt {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => Len (a c)) encIn encUnary :=
  (ComputableInPolyTime.encoding_length Spec.enc).comp ha

variable (Q : Param)

theorem W_pt {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => W Q (a c)) encIn encUnary := by
  unfold W
  have hL := Len_pt ha
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const _)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const _) hL))
    (ComputableInPolyTime.unary_mul' hL hL)) (ComputableInPolyTime.const 1)

theorem Rnd_pt {a : γ → Instance} (ha : ComputableInPolyTime a encIn Spec.enc) :
    ComputableInPolyTime (fun c => Rnd Q (a c)) encIn encUnary := by
  unfold Rnd
  have hL := Len_pt ha
  have hp : ComputableInPolyTime (fun c => (Len (a c) + 1) ^ Am Q) encIn encUnary :=
    (ComputableInPolyTime.unary_pow _).comp
      (ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const _) hp) (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const _)) (ComputableInPolyTime.const 2)

theorem choice_pt {x : γ → List Bool} (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun c => GeneralizedGeography.choice (x c)) encIn encUnary := by
  unfold GeneralizedGeography.choice
  exact ComputableInPolyTime.idxOfWithInput (ComputableInPolyTime.bitsToList.comp hx)
    (ComputableInPolyTime.const true)

theorem slot_pt {x : γ → List Bool} {off len : γ → ℕ} (hx : ComputableInPolyTime x encIn encBits)
    (hoff : ComputableInPolyTime off encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun c => slot (x c) (off c) (len c)) encIn encBits := by
  unfold slot
  exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hx hoff) hlen

theorem rIdx_pt {x : γ → List Bool} (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun c => rIdx Q (x c)) encIn encUnary := by
  unfold rIdx
  exact choice_pt (ComputableInPolyTime.bitsTakeWithInput hx (ComputableInPolyTime.const _))

theorem hIdx_pt {x : γ → List Bool} {L : γ → ℕ} (hx : ComputableInPolyTime x encIn encBits)
    (hL : ComputableInPolyTime L encIn encUnary) :
    ComputableInPolyTime (fun c => hIdx Q (x c) (L c)) encIn (encList encUnary) := by
  unfold hIdx
  refine ComputableInPolyTime.mapWithInput (f := fun c j =>
    GeneralizedGeography.choice (slot (x c) (Rn Q + j * L c) (L c)))
    (ComputableInPolyTime.const _) (choice_pt (slot_pt (hx.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const _)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd _ _)
          (hL.comp (ComputableInPolyTime.fst _ _)))) (hL.comp (ComputableInPolyTime.fst _ _))))

theorem bDec_pt {x : γ → List Bool} {L k : γ → ℕ} (hx : ComputableInPolyTime x encIn encBits)
    (hL : ComputableInPolyTime L encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun c => bDec (x c) (L c) (k c)) encIn (encList encNat) := by
  unfold bDec
  refine ComputableInPolyTime.mapWithInput (f := fun c j =>
    Cslib.BitString.binaryValue (slot (x c) (j * L c) (L c)))
    (ComputableInPolyTime.range.comp hk) (ComputableInPolyTime.bitsBinaryValue.comp
      (slot_pt (hx.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd _ _)
          (hL.comp (ComputableInPolyTime.fst _ _))) (hL.comp (ComputableInPolyTime.fst _ _))))

theorem instR_pt {vs vals : γ → List ℕ} {r : γ → RawAtom}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn encRA) :
    ComputableInPolyTime (fun c => instR (vs c) (vals c) (r c)) encIn encF := by
  unfold instR
  refine Hard.fact_mk ((ComputableInPolyTime.fst _ _).comp hr) ?_
  exact ComputableInPolyTime.mapWithInput (f := fun c v => (vals c).getD ((vs c).idxOf v) 0)
    ((ComputableInPolyTime.snd _ _).comp hr)
    (ComputableInPolyTime.listGetDWithInput (hvals.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.idxOfWithInput (hvs.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)) 0)

theorem expand_pt {a : γ → Instance} {x : γ → List Bool} {β : γ → Fact} {B : γ → List ℕ}
    {P : γ → List Fact} (ha : ComputableInPolyTime a encIn Spec.enc)
    (hx : ComputableInPolyTime x encIn encBits) (hβ : ComputableInPolyTime β encIn encF)
    (hB : ComputableInPolyTime B encIn (encList encNat))
    (hP : ComputableInPolyTime P encIn (encList encF)) :
    ComputableInPolyTime (fun c => expand Q (a c) (x c) (β c) (B c) (P c)) encIn encSt := by
  have hi := rIdx_pt Q hx
  have hr : ComputableInPolyTime (fun c => (rawRules Q).getD (rIdx Q (x c)) ((0, []), [], []))
      encIn encRR := ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const _) hi _
  have hvs : ComputableInPolyTime (fun c => ((rawRules Q).getD (rIdx Q (x c))
      ((0, []), [], [])).2.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hr)
  have hhs := hIdx_pt Q hx (Len_pt ha)
  have hvals : ComputableInPolyTime (fun c => (hIdx Q (x c) (Len (a c))).map
      fun k => (domL (a c)).getD k 0) encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput (f := fun c k => (domL (a c)).getD k 0) hhs
      (ComputableInPolyTime.listGetDWithInput ((domL_pt ha).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)
  have hbody : ComputableInPolyTime (fun c => ((rawRules Q).getD (rIdx Q (x c))
      ((0, []), [], [])).2.1.map (instR ((rawRules Q).getD (rIdx Q (x c)) ((0, []), [], [])).2.2
        ((hIdx Q (x c) (Len (a c))).map fun k => (domL (a c)).getD k 0))) encIn (encList encF) :=
    ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hr))
      (instR_pt (hvs.comp (ComputableInPolyTime.fst _ _)) (hvals.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  have hc1 : ComputableInPolyTime (fun c => decide (rIdx Q (x c) < Rn Q)) encIn encBool :=
    ComputableInPolyTime.unary_lt.comp (hi.prod (ComputableInPolyTime.const _))
  have hc2 : ComputableInPolyTime (fun c => ((hIdx Q (x c) (Len (a c))).take
      ((rawRules Q).getD (rIdx Q (x c)) ((0, []), [], [])).2.2.length).all
        (fun k => decide (k < (domL (a c)).length))) encIn encBool :=
    ComputableInPolyTime.allWithInput (test := fun c k => decide (k < (domL (a c)).length))
      (ComputableInPolyTime.listTakeWithInput hhs ((ComputableInPolyTime.length_list _).comp hvs))
      (ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.snd _ _).prod
        ((ComputableInPolyTime.length_list _).comp ((domL_pt ha).comp
          (ComputableInPolyTime.fst _ _)))))
  have hc3 : ComputableInPolyTime (fun c => decide (instR ((rawRules Q).getD (rIdx Q (x c))
      ((0, []), [], [])).2.2 ((hIdx Q (x c) (Len (a c))).map fun k => (domL (a c)).getD k 0)
        ((rawRules Q).getD (rIdx Q (x c)) ((0, []), [], [])).1 = β c)) encIn encBool :=
    ComputableInPolyTime.decide_eq' (instR_pt hvs hvals ((ComputableInPolyTime.fst _ _).comp hr)) hβ
  have hc4 : ComputableInPolyTime (fun c => (((rawRules Q).getD (rIdx Q (x c))
      ((0, []), [], [])).2.1.map (instR ((rawRules Q).getD (rIdx Q (x c)) ((0, []), [], [])).2.2
        ((hIdx Q (x c) (Len (a c))).map fun k => (domL (a c)).getD k 0))).all
          (fun f => !decide (f ∈ β c :: P c))) encIn encBool :=
    ComputableInPolyTime.allWithInput (test := fun c f => !decide (f ∈ β c :: P c)) hbody
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem
        (ComputableInPolyTime.cons' (hβ.comp (ComputableInPolyTime.fst _ _))
          (hP.comp (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.snd _ _)))
  have hcond := ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)
  have hs1 : ComputableInPolyTime (fun c => ((none : Option Bool), ((rawRules Q).getD (rIdx Q (x c))
      ((0, []), [], [])).2.1.map (instR ((rawRules Q).getD (rIdx Q (x c)) ((0, []), [], [])).2.2
        ((hIdx Q (x c) (Len (a c))).map fun k => (domL (a c)).getD k 0)), B c, β c :: P c))
      encIn encSt :=
    (ComputableInPolyTime.const _).prod (hbody.prod (hB.prod (ComputableInPolyTime.cons' hβ hP)))
  have hs2 : ComputableInPolyTime (fun c => ((some false : Option Bool), ([] : List Fact), B c, P c))
      encIn encSt :=
    (ComputableInPolyTime.const _).prod ((ComputableInPolyTime.const _).prod (hB.prod hP))
  have h := ComputableInPolyTime.ite' hcond hs1 hs2
  convert h using 2 with c
  simp only [expand, Function.comp_apply]

theorem zipWith_sub_eq (B B1 : List ℕ) :
    List.zipWith (· - ·) B B1 = (B.zip B1).map fun u => u.1 - u.2 := by
  induction B generalizing B1 with
  | nil => simp
  | cons b B ih => cases B1 with
    | nil => simp
    | cons c B1 => simp [ih]

theorem split_pt {a : γ → Instance} {x y : γ → List Bool} {L : γ → List Fact} {B : γ → List ℕ}
    {P : γ → List Fact} (ha : ComputableInPolyTime a encIn Spec.enc)
    (hx : ComputableInPolyTime x encIn encBits) (hy : ComputableInPolyTime y encIn encBits)
    (hL : ComputableInPolyTime L encIn (encList encF))
    (hB : ComputableInPolyTime B encIn (encList encNat))
    (hP : ComputableInPolyTime P encIn (encList encF)) :
    ComputableInPolyTime (fun c => split (a c) (x c) (y c) (L c) (B c) (P c)) encIn encSt := by
  have hB1 := bDec_pt hx (Len_pt ha) ((ComputableInPolyTime.length_list _).comp (bagL_pt ha))
  have hok : ComputableInPolyTime (fun c => ((bDec (x c) (Len (a c)) (bagL (a c)).length).zip
      (B c)).all fun u => decide (u.1 ≤ u.2)) encIn encBool :=
    ComputableInPolyTime.allWithInput (test := fun _ (u : ℕ × ℕ) => decide (u.1 ≤ u.2))
      ((ComputableInPolyTime.zip _ _).comp (hB1.prod hB))
      (ComputableInPolyTime.binary_le.comp (ComputableInPolyTime.snd _ _))
  have hyb : ComputableInPolyTime (fun c => (y c).headD false) encIn encBool :=
    ComputableInPolyTime.listHeadDWithInput (ComputableInPolyTime.bitsToList.comp hy)
      (ComputableInPolyTime.const false)
  have hs1 : ComputableInPolyTime (fun c => ((none : Option Bool), [(L c).headD default],
      bDec (x c) (Len (a c)) (bagL (a c)).length, P c)) encIn encSt :=
    (ComputableInPolyTime.const _).prod ((ComputableInPolyTime.cons'
      (ComputableInPolyTime.listHeadDWithInput hL (ComputableInPolyTime.const _))
      (ComputableInPolyTime.const [])).prod (hB1.prod hP))
  have hsub : ComputableInPolyTime (fun c => ((B c).zip (bDec (x c) (Len (a c))
      (bagL (a c)).length)).map fun u => u.1 - u.2) encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput (f := fun _ (u : ℕ × ℕ) => u.1 - u.2)
      ((ComputableInPolyTime.zip _ _).comp (hB.prod hB1))
      (ComputableInPolyTime.binary_sub' ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _)) ((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.snd _ _)))
  have hs2 : ComputableInPolyTime (fun c => ((none : Option Bool), (L c).tail,
      ((B c).zip (bDec (x c) (Len (a c)) (bagL (a c)).length)).map (fun u => u.1 - u.2), P c))
      encIn encSt :=
    (ComputableInPolyTime.const _).prod (((ComputableInPolyTime.listTail _).comp hL).prod
      (hsub.prod hP))
  have hs3 : ComputableInPolyTime (fun c => ((some false : Option Bool), L c, B c, P c))
      encIn encSt :=
    (ComputableInPolyTime.const _).prod (hL.prod (hB.prod hP))
  have h := ComputableInPolyTime.ite' hok (ComputableInPolyTime.ite' hyb hs1 hs2) hs3
  convert h using 2 with c
  simp only [split, zipWith_sub_eq]

theorem ind_pt {a : γ → Instance} {β : γ → Fact} (ha : ComputableInPolyTime a encIn Spec.enc)
    (hβ : ComputableInPolyTime β encIn encF) :
    ComputableInPolyTime (fun c => ind (bf (a c)) (β c)) encIn (encList encNat) := by
  have h := ComputableInPolyTime.mapWithInput (f := fun c f => if decide (f = β c) then 1 else 0)
    (bf_pt ha) (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd _ _) (hβ.comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.const (encOut := encNat) 1) (ComputableInPolyTime.const 0))
  convert h using 2 with c
  simp [ind]

theorem step2_pt {a : γ → Instance} {st : γ → St} {x y : γ → List Bool}
    (ha : ComputableInPolyTime a encIn Spec.enc) (hst : ComputableInPolyTime st encIn encSt)
    (hx : ComputableInPolyTime x encIn encBits) (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun c => step2 Q (a c) (st c) (x c) (y c)) encIn encSt := by
  have hrest : ComputableInPolyTime (fun c => (st c).2) encIn
      (encPair (encList encF) (encPair (encList encNat) (encList encF))) :=
    (ComputableInPolyTime.snd _ _).comp hst
  have hL : ComputableInPolyTime (fun c => (st c).2.1) encIn (encList encF) :=
    (ComputableInPolyTime.fst _ _).comp hrest
  have hB : ComputableInPolyTime (fun c => (st c).2.2.1) encIn (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hrest)
  have hP : ComputableInPolyTime (fun c => (st c).2.2.2) encIn (encList encF) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hrest)
  have hβ : ComputableInPolyTime (fun c => (st c).2.1.headD default) encIn encF :=
    ComputableInPolyTime.listHeadDWithInput hL (ComputableInPolyTime.const _)
  have hsome := ComputableInPolyTime.optionIsSome ((ComputableInPolyTime.fst _ _).comp hst)
  have hempty := (ComputableInPolyTime.listIsEmpty' _).comp hL
  have htempty := (ComputableInPolyTime.listIsEmpty' _).comp
    ((ComputableInPolyTime.listTail _).comp hL)
  have hedb : ComputableInPolyTime (fun c => decide (((st c).2.1.headD default).pred ∈ edbL Q))
      encIn encBool := by
    exact ComputableInPolyTime.decide_mem (ComputableInPolyTime.const _) (fact_pred hβ)
  have hnil : ComputableInPolyTime (fun c => (some ((st c).2.2.1.all (· == 0)), (st c).2))
      encIn encSt :=
    ((ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.allWithInput
      (test := fun _ (n : ℕ) => n == 0) hB (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const 0)))).prod hrest
  have hleaf : ComputableInPolyTime (fun c => (some (decide ((st c).2.1.headD default ∈ bf (a c)) &&
      decide ((st c).2.2.1 = ind (bf (a c)) ((st c).2.1.headD default))), (st c).2)) encIn encSt :=
    ((ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_mem (bf_pt ha) hβ).prod
        (ComputableInPolyTime.decide_eq' hB (ind_pt ha hβ))))).prod hrest
  have hexp := expand_pt Q ha hx hβ hB hP
  have hspl := split_pt ha hx hy hL hB hP
  have h := ComputableInPolyTime.ite' hsome hst (ComputableInPolyTime.ite' hempty hnil
    (ComputableInPolyTime.ite' htempty (ComputableInPolyTime.ite' hedb hleaf hexp) hspl))
  convert h using 2 with c
  simp only [step2, Function.comp_apply, decide_eq_true_eq]

theorem step_pt {a : γ → Instance} {st : γ → St} {blk : γ → List Bool}
    (ha : ComputableInPolyTime a encIn Spec.enc) (hst : ComputableInPolyTime st encIn encSt)
    (hblk : ComputableInPolyTime blk encIn encBits) :
    ComputableInPolyTime (fun c => step Q (a c) (st c) (blk c)) encIn encSt := by
  unfold step
  have hW := W_pt Q ha
  refine step2_pt Q ha hst ?_ ?_
  · exact ComputableInPolyTime.listToBits.comp
      (GeneralizedGeography.computableInPolyTime_moverBits hW (ComputableInPolyTime.const true) hblk)
  · exact ComputableInPolyTime.listToBits.comp
      (GeneralizedGeography.computableInPolyTime_moverBits hW (ComputableInPolyTime.const false)
        (ComputableInPolyTime.bitsDropWithInput hblk
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hW)))

end Basic

end Mem
