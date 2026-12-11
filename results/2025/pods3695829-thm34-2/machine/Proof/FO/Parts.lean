import Proof.FO.Enc

/-!
# Formulas locating the facts and constants of an encoded instance
-/

namespace WM.FO
open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator
open Turing.MultiTapeTM Problem

def oneA : F (Fin 1) := .ofFO (Term.equal (Term.var 0) (Ordered.one Lw))

@[simp] theorem sat_oneA {M : Ordered.Structure Lw} (v : Fin 1 → M) :
    Sat M oneA v ↔ (v 0).val = 1 := by
  unfold Sat oneA
  simp only [Formula.realize_ofFO, Formula.realize_equal, Term.realize_var]
  rw [← Fin.val_inj, Ordered.realize_one_val]

/-- `p` is the position of the code of a fact of the database. -/
def DFactF : F (Fin 1) :=
  exsF 3 (andF (ap zeroA ![Sum.inr 0]) (andF (ap oneA ![Sum.inr 1])
    (andF (ap (endF 1) ![Sum.inr 0, Sum.inr 2])
      (andF (ap (walkF 2) ![Sum.inr 1, Sum.inl 0]) (ap leA ![Sum.inl 0, Sum.inr 2])))))

/-- `p` is the position of the code of a fact of the candidate set. -/
def CFactF : F (Fin 1) :=
  exsF 5 (andF (ap zeroA ![Sum.inr 0]) (andF (ap (endF 1) ![Sum.inr 0, Sum.inr 1])
    (andF (ap (addA 1) ![Sum.inr 1, Sum.inr 2]) (andF (ap (endF 1) ![Sum.inr 2, Sum.inr 3])
      (andF (ap (addA 1) ![Sum.inr 3, Sum.inr 4]) (ap (walkF 1) ![Sum.inr 4, Sum.inl 0]))))))

/-- The positions of the `k` constants of the tuple. -/
def TupleF (k : ℕ) : F (Fin k) :=
  exsF 3 (andF (ap zeroA ![Sum.inr 0]) (andF (ap (endF 1) ![Sum.inr 0, Sum.inr 1])
    (andF (ap (addA 1) ![Sum.inr 1, Sum.inr 2])
      (ap (seqIn 1 k) (Sum.elim (fun _ => Sum.inr 2) Sum.inl)))))

/-- The code at `inl 0` (stride `s`) is a fact over `P` whose arguments are at `inr j`. -/
def FactIsF (s : ℕ) (P : Pred) : F (Fin 1 ⊕ Fin P.arity) :=
  exsF (P.arity + 2) (andF (ap (seqIn s (P.arity + 2)) (Sum.elim (fun _ => Sum.inl (Sum.inl 0))
      Sum.inr))
    (andF (ap (eqBitsF (2 * s) (encNat P.name)) ![Sum.inr 0])
      (andF (ap (eqBitsF (2 * s) (encNat P.arity)) ![Sum.inr 1])
        (conjL (List.finRange P.arity) fun j =>
          ap eqA ![Sum.inl (Sum.inr j), Sum.inr ⟨j.val + 2, by omega⟩]))))

variable (i : Instance)

local notation "MI" => WS (Spec.enc i) (two_le_length_enc i)
local notation "codesD" => Spec.factCodes i.database
local notation "codesC" => Spec.factCodes i.candidate

theorem size_MI : (WS (Spec.enc i) (two_le_length_enc i)).size = (Spec.enc i).length := rfl

theorem sat_DFactF (v : Fin 1 → MI) :
    Sat (MI) DFactF v ↔ ∃ j < (codesD).length, (v 0).val = off 1 2 (codesD) j := by
  have hsz := size_MI i
  have hD := layoutD i
  have hFr : FramesAt (Spec.enc i) 1 2 (codesD) := hD.inner
  have hend : off 1 2 (codesD) (codesD).length = 2 * ((codesD).flatMap frame).length + 1 := by
    rw [off_length]; ring
  have hDl := hD.lt_length
  have h2 := two_le_length_enc i
  simp only [DFactF, sat_exsF, sat_andF, sat_ap, comp_vec1, comp_vec2, Sum.elim_inl, Sum.elim_inr,
    sat_zeroA, sat_oneA, sat_leA, Matrix.cons_val_zero]
  constructor
  · rintro ⟨es, h0, h1, he, hwk, hle⟩
    rw [sat_endF hD (by omega) _ (by simpa using h0)] at he
    rw [sat_walkF_iff] at hwk
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Fin.le_def] at he hwk hle
    rcases walk_cases hFr (by omega) _ _ (by simpa using h1) hwk with ⟨j, hj, hx⟩ | hgt
    · rcases Nat.lt_or_ge j (codesD).length with hlt | hge
      · exact ⟨j, hlt, hx⟩
      · exfalso
        have : j = (codesD).length := by omega
        subst this; omega
    · exfalso; omega
  · rintro ⟨j, hj, hx⟩
    have hlt : off 1 2 (codesD) j < off 1 2 (codesD) (codesD).length :=
      off_lt_off (by omega) _ hj le_rfl
    refine ⟨![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 * ((codesD).flatMap frame).length, by omega⟩],
      rfl, rfl, ?_, ?_, ?_⟩
    · rw [sat_endF hD (by omega) _ rfl]; simp
    · rw [sat_walkF_iff]
      have := walk_reach hFr (by omega) ⟨1, by omega⟩ rfl j hj.le (by omega)
      convert this using 2 <;> (try apply Fin.ext) <;> simp [hx]
    · show (v 0).val ≤ 2 * ((codesD).flatMap frame).length
      omega

theorem sat_CFactF (v : Fin 1 → MI) :
    Sat (MI) CFactF v ↔ ∃ j < (codesC).length, (v 0).val = off (C0 i) 1 (codesC) j := by
  have hsz := size_MI i
  have hT0 : T0 i = 2 * (Dw i).length + 1 := rfl
  have hC0 : C0 i = T0 i + 2 * (Tw i).length + 1 := rfl
  have hD := layoutD i
  have hT := layoutT i
  have hC := layoutC i
  have hDl := hD.lt_length
  have hTl := hT.lt_length
  have hend := endC i
  have hTw : ((i.tuple.map encNat).flatMap frame).length = (Tw i).length := by
    show _ = (encList encNat i.tuple).length; rw [encList_encNat_eq]
  have hDw : ((codesD).flatMap frame).length = (Dw i).length := by
    show _ = (Spec.encFactSet i.database).length; rw [encFactSet_eq]
  simp only [CFactF, sat_exsF, sat_andF, sat_ap, comp_vec1, comp_vec2, Sum.elim_inl, Sum.elim_inr,
    sat_zeroA, sat_addA, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨es, h0, he0, ht0, he1, hc0, hwk⟩
    rw [sat_endF hD (by omega) _ (by simpa using h0)] at he0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at he0 ht0 he1 hc0
    rw [sat_endF hT (by omega) _ (by simp only [Matrix.cons_val_zero]; omega)] at he1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at he1
    rw [sat_walkF_iff] at hwk
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at hwk
    have hv := (v 0).isLt
    rcases walk_cases hC (by omega) _ _ (by simp only [C0]; omega) hwk with ⟨j, hj, hx⟩ | hgt
    · rcases Nat.lt_or_ge j (codesC).length with hlt | hge
      · exact ⟨j, hlt, hx⟩
      · exfalso
        have : j = (codesC).length := by omega
        subst this; omega
    · exfalso; omega
  · rintro ⟨j, hj, hx⟩
    have hlt : off (C0 i) 1 (codesC) j < off (C0 i) 1 (codesC) (codesC).length :=
      off_lt_off (by omega) _ hj le_rfl
    have hc0 : C0 i ≤ off (C0 i) 1 (codesC) j := by
      have := off_mono (b := C0 i) (s := 1) (by omega) (codesC) (Nat.zero_le j) hj.le
      rwa [off_zero] at this
    refine ⟨![⟨0, by omega⟩, ⟨2 * (Dw i).length, by omega⟩, ⟨T0 i, by omega⟩,
      ⟨T0 i + 2 * (Tw i).length, by omega⟩, ⟨C0 i, by omega⟩], rfl, ?_, rfl, ?_, rfl, ?_⟩
    · rw [sat_endF hD (by omega) _ rfl]; simp [hDw]
    · rw [sat_endF hT (by omega) _ rfl]; simp [hTw]
    · rw [sat_walkF_iff]
      have := walk_reach hC (by omega) ⟨C0 i, by omega⟩ rfl j hj.le (by omega)
      convert this using 2 <;> (try apply Fin.ext) <;> simp [hx]

theorem sat_TupleF (k : ℕ) (v : Fin k → MI) :
    Sat (MI) (TupleF k) v ↔ i.tuple.length = k ∧
      ∀ j : Fin k, (v j).val = off (T0 i + 1) 2 (i.tuple.map encNat) j := by
  have hsz := size_MI i
  have hT0 : T0 i = 2 * (Dw i).length + 1 := rfl
  have hC0 : C0 i = T0 i + 2 * (Tw i).length + 1 := rfl
  have hD := layoutD i
  have hT := layoutT i
  have hDl := hD.lt_length
  have hTl := hT.lt_length
  have hDw : ((codesD).flatMap frame).length = (Dw i).length := by
    show _ = (Spec.encFactSet i.database).length; rw [encFactSet_eq]
  simp only [TupleF, sat_exsF, sat_andF, sat_ap, comp_vec1, comp_vec2, Sum.elim_inl, Sum.elim_inr,
    sat_zeroA, sat_addA, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨es, h0, he0, ht0, hseq⟩
    rw [sat_endF hD (by omega) _ (by simpa using h0)] at he0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at he0 ht0
    have ht : ((Sum.elim v es ∘ Sum.elim (fun _ => Sum.inr 2) Sum.inl) (Sum.inl 0)).val = T0 i := by
      simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr]; omega
    rw [sat_seqIn hT (by omega) k _ ht] at hseq
    simpa [List.length_map] using hseq
  · rintro ⟨hk, hv⟩
    refine ⟨![⟨0, by omega⟩, ⟨2 * (Dw i).length, by omega⟩, ⟨T0 i, by omega⟩], rfl, ?_, rfl, ?_⟩
    · rw [sat_endF hD (by omega) _ rfl]; simp [hDw]
    · rw [sat_seqIn hT (by omega) k _ rfl]
      exact ⟨by simpa using hk, fun j => by simpa using hv j⟩


/-! ### Facts -/

theorem encNat_inj {a b : ℕ} : encNat a = encNat b ↔ a = b := encNat.injective.eq_iff

theorem length_factFrames (f : Fact) : (factFrames f).length = f.args.length + 2 := by
  simp [factFrames]

theorem sat_FactIsF {p s : ℕ} {f : Fact} (hf : FrameAt (Spec.enc i) p s (Spec.encFact f))
    (hs : 0 < s) (P : Pred) (v : Fin 1 ⊕ Fin P.arity → MI) (hv : (v (Sum.inl 0)).val = p) :
    Sat (MI) (FactIsF s P) v ↔ f.pred = P ∧ f.args.length = P.arity ∧
      ∀ j : Fin P.arity, (v (Sum.inr j)).val = off (p + s) (2 * s) (factFrames f) (j + 2) := by
  rw [encFact_eq_frames] at hf
  have hFr : FramesAt (Spec.enc i) (p + s) (2 * s) (factFrames f) := hf.inner
  have hlen := length_factFrames f
  have hname := hFr.get (j := 0) (by omega)
  have harity := hFr.get (j := 1) (by omega)
  simp only [factFrames, List.getElem_cons_zero, List.getElem_cons_succ] at hname harity
  simp only [FactIsF, sat_exsF, sat_andF, sat_ap, sat_conjL, List.mem_finRange, true_implies,
    sat_eqA, comp_vec1, comp_vec2, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hv' : ∀ zs : Fin (P.arity + 2) → MI,
      ((Sum.elim v zs ∘ Sum.elim (fun _ => Sum.inl (Sum.inl 0)) Sum.inr) (Sum.inl 0)).val = p := by
    intro zs; simpa using hv
  constructor
  · rintro ⟨zs, hseq, hn, ha, hys⟩
    rw [sat_seqIn hf hs (P.arity + 2)
      (Sum.elim v zs ∘ Sum.elim (fun _ => Sum.inl (Sum.inl 0)) Sum.inr) (hv' zs)] at hseq
    obtain ⟨hl, hzs⟩ := hseq
    simp only [Function.comp_apply, Sum.elim_inr] at hzs
    rw [sat_eqBitsF hname _ _ (by simp only [Matrix.cons_val_zero]; rw [hzs 0]; rfl)] at hn
    rw [sat_eqBitsF harity _ _ (by simp only [Matrix.cons_val_zero]; rw [hzs 1]; rfl)] at ha
    rw [encNat_inj] at hn ha
    refine ⟨by cases hp : f.pred; cases P; simp_all, by omega, fun j => ?_⟩
    rw [hys j, hzs]
  · rintro ⟨hP, hl, hys⟩
    subst hP
    refine ⟨fun j => ⟨off (p + s) (2 * s) (factFrames f) j, ?_⟩, ?_, ?_, ?_, fun j => ?_⟩
    · have hsz := size_MI i
      rcases Nat.lt_or_ge j.val ((factFrames f).length) with h | h
      · have := (hFr.get h).lt_length; omega
      · exfalso; omega
    · rw [sat_seqIn hf hs (f.pred.arity + 2) _ (hv' _)]
      exact ⟨by omega, fun j => rfl⟩
    · rw [sat_eqBitsF hname _ _ (by simp [off_zero])]
    · rw [sat_eqBitsF harity _ _ (by simp [off, factFrames])]
    · apply Fin.ext; rw [hys j]

theorem argFrame {p s : ℕ} {f : Fact} (hf : FrameAt (Spec.enc i) p s (Spec.encFact f))
    {j : ℕ} (hj : j < f.args.length) :
    FrameAt (Spec.enc i) (off (p + s) (2 * s) (factFrames f) (j + 2)) (2 * s)
      (encNat f.args[j]) := by
  rw [encFact_eq_frames] at hf
  have hFr : FramesAt (Spec.enc i) (p + s) (2 * s) (factFrames f) := hf.inner
  have := hFr.get (j := j + 2) (by rw [length_factFrames]; omega)
  simpa [factFrames] using this

theorem framesD : FramesAt (Spec.enc i) 1 2 (codesD) := (layoutD i).inner

/-- `x` is the position of an argument of a fact of the database over a predicate of `E`. -/
def DConstF (E : List Pred) : F (Fin 1) :=
  exsF 1 (andF (ap DFactF ![Sum.inr 0]) (disjL E fun P =>
    exsF P.arity (andF (ap (FactIsF 2 P) (Sum.elim (fun _ => Sum.inl (Sum.inr 0)) Sum.inr))
      (disjL (List.finRange P.arity) fun j => ap eqA ![Sum.inl (Sum.inl 0), Sum.inr j]))))

theorem dfact_frame {p : MI} (h : Sat (MI) DFactF ![p]) :
    ∃ f ∈ i.database, FrameAt (Spec.enc i) p.val 2 (Spec.encFact f) := by
  rw [sat_DFactF] at h
  obtain ⟨j, hj, hp⟩ := h
  simp only [Matrix.cons_val_zero] at hp
  obtain ⟨f, hf, hfe⟩ := mem_factCodes.mp (List.getElem_mem hj)
  refine ⟨f, hf, ?_⟩
  rw [hp, hfe]
  exact (framesD i).get hj

theorem dfact_of_mem {f : Fact} (hf : f ∈ i.database) :
    ∃ p : MI, Sat (MI) DFactF ![p] ∧ FrameAt (Spec.enc i) p.val 2 (Spec.encFact f) := by
  have hsz := size_MI i
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (mem_factCodes.mpr ⟨f, hf, rfl⟩)
  have hfr := (framesD i).get hj
  rw [hje] at hfr
  have hl := hfr.lt_length
  refine ⟨⟨off 1 2 (codesD) j, by omega⟩, ?_, hfr⟩
  rw [sat_DFactF]
  exact ⟨j, hj, rfl⟩

theorem cfact_frame {p : MI} (h : Sat (MI) CFactF ![p]) :
    ∃ f ∈ i.candidate, FrameAt (Spec.enc i) p.val 1 (Spec.encFact f) := by
  rw [sat_CFactF] at h
  obtain ⟨j, hj, hp⟩ := h
  simp only [Matrix.cons_val_zero] at hp
  obtain ⟨f, hf, hfe⟩ := mem_factCodes.mp (List.getElem_mem hj)
  refine ⟨f, hf, ?_⟩
  rw [hp, hfe]
  exact (layoutC i).get hj

theorem cfact_of_mem {f : Fact} (hf : f ∈ i.candidate) :
    ∃ p : MI, Sat (MI) CFactF ![p] ∧ FrameAt (Spec.enc i) p.val 1 (Spec.encFact f) := by
  have hsz := size_MI i
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (mem_factCodes.mpr ⟨f, hf, rfl⟩)
  have hfr := (layoutC i).get hj
  rw [hje] at hfr
  have hl := hfr.lt_length
  refine ⟨⟨off (C0 i) 1 (codesC) j, by omega⟩, ?_, hfr⟩
  rw [sat_CFactF]
  exact ⟨j, hj, rfl⟩

theorem fact_unique {p s : ℕ} (hs : 0 < s) {f g : Fact} (hf : FrameAt (Spec.enc i) p s (Spec.encFact f))
    (hg : FrameAt (Spec.enc i) p s (Spec.encFact g)) : f = g :=
  Spec.encFact.injective (FrameAt.unique hs hf hg)

theorem cfact_pos_unique {p p' : MI} (h : Sat (MI) CFactF ![p]) (h' : Sat (MI) CFactF ![p'])
    {f : Fact} (hf : FrameAt (Spec.enc i) p.val 1 (Spec.encFact f))
    (hf' : FrameAt (Spec.enc i) p'.val 1 (Spec.encFact f)) : p = p' := by
  rw [sat_CFactF] at h h'
  obtain ⟨j, hj, hp⟩ := h
  obtain ⟨j', hj', hp'⟩ := h'
  simp only [Matrix.cons_val_zero] at hp hp'
  have e1 := FrameAt.unique (by omega) hf ((layoutC i).get hj |> fun h => hp ▸ h)
  have e2 := FrameAt.unique (by omega) hf' ((layoutC i).get hj' |> fun h => hp' ▸ h)
  have hjj : j = j' := by
    have := (nodup_factCodes i.candidate).getElem_inj_iff (i := j) (j := j') (hi := hj) (hj := hj')
    exact this.mp (e1.symm.trans e2)
  subst hjj
  exact Fin.ext (hp.trans hp'.symm)

theorem dconst_frame (E : List Pred) {x : MI} (h : Sat (MI) (DConstF E) ![x]) :
    ∃ f ∈ i.database, ∃ j < f.args.length, FrameAt (Spec.enc i) x.val 4 (encNat f.args[j]!) := by
  simp only [DConstF, sat_exsF, sat_andF, sat_ap, sat_disjL, comp_vec1, comp_vec2,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, sat_eqA, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, List.mem_finRange, true_and] at h
  obtain ⟨ps, hd, P, hP, ys, hfi, j, hj⟩ := h
  obtain ⟨f, hf, hfr⟩ := dfact_frame i (p := ps 0) (by simpa using hd)
  rw [sat_FactIsF i hfr (by omega) P _ (by simp)] at hfi
  obtain ⟨hpred, hlen, hys⟩ := hfi
  simp only [Function.comp_apply, Sum.elim_inr] at hys
  refine ⟨f, hf, j, by omega, ?_⟩
  have := argFrame i hfr (j := j) (by omega)
  rw [hj, hys j]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simpa using this

theorem dconst_of_mem (E : List Pred) {f : Fact} (hf : f ∈ i.database) (hE : f.pred ∈ E)
    (hwf : f.args.length = f.pred.arity) {j : ℕ} (hj : j < f.args.length) :
    ∃ x : MI, Sat (MI) (DConstF E) ![x] ∧ FrameAt (Spec.enc i) x.val 4 (encNat f.args[j]) := by
  have hsz := size_MI i
  obtain ⟨p, hp, hfr⟩ := dfact_of_mem i hf
  have ha := argFrame i hfr hj
  have hl := ha.lt_length
  refine ⟨⟨off (p.val + 2) (2 * 2) (factFrames f) (j + 2), by omega⟩, ?_, ha⟩
  simp only [DConstF, sat_exsF, sat_andF, sat_ap, sat_disjL, comp_vec1, comp_vec2,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, sat_eqA, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, List.mem_finRange, true_and]
  refine ⟨![p], by simpa using hp, f.pred, hE, fun k => ⟨off (p.val + 2) (2 * 2) (factFrames f)
    (k + 2), ?_⟩, ?_, ⟨j, by omega⟩, ?_⟩
  · have := (argFrame i hfr (j := k) (by omega)).lt_length; omega
  · rw [sat_FactIsF i hfr (by omega) _ _ (by simp)]
    exact ⟨rfl, hwf, fun k => rfl⟩
  · rfl

end WM.FO
