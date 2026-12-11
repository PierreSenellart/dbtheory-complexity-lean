import Problem
import Proof.CQ3.Problem

/-!
# From CQfDP.3 to CQfDP (Section IV.B of the paper)

The translation `tr` of a CQfDP.3 instance into a CQfDP instance keeps the signature (the
constants `0, …, n-1` become the list `List.range n`) and the queries.  For instances in which
every free variable of every query occurs in the body of the query (`InstOK`), the instance is a
yes-instance of CQfDP.3 iff its translation is a yes-instance of CQfDP (`isYes_tr_iff`): this
is the equivalence CQfDP ⇔ CQfDP.2 ⇔ CQfDP.3 of the paper (Lemma 4).
-/

namespace Trans

/-! ## The translation -/

def trTerm : CQ3.Term → Problem.Term
  | .var x => .var x
  | .const c => .const c

def trAtom (a : CQ3.Atom) : Problem.Atom := ⟨a.rel, a.args.map trTerm⟩

def trCQ (q : CQ3.CQ) : Problem.CQ := ⟨q.free, q.body.map trAtom⟩

def trSig (σ : CQ3.Signature) : Problem.Signature := ⟨σ.arities, List.range σ.numConsts⟩

def tr (I : CQ3.Instance) : Problem.Instance :=
  ⟨trSig I.sig, I.views.map trCQ, trCQ I.query⟩

/-- Every free variable of `q` occurs in some atom of its body. -/
def FreeOK (q : CQ3.CQ) : Prop := ∀ x ∈ q.free, ∃ a ∈ q.body, CQ3.Term.var x ∈ a.args

def InstOK (I : CQ3.Instance) : Prop := (∀ q ∈ I.views, FreeOK q) ∧ FreeOK I.query

/-! ## Well-formedness -/

theorem wf_trTerm (σ : CQ3.Signature) (t : CQ3.Term) :
    (trTerm t).WellFormed (trSig σ) ↔ t.WellFormed σ := by
  cases t <;> simp [trTerm, Problem.Term.WellFormed, CQ3.Term.WellFormed, trSig]

theorem wf_trAtom (σ : CQ3.Signature) (a : CQ3.Atom) :
    (trAtom a).WellFormed (trSig σ) ↔ a.WellFormed σ := by
  simp only [trAtom, Problem.Atom.WellFormed, CQ3.Atom.WellFormed, trSig, List.length_map,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.get_eq_getElem]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, h1, fun t ht => (wf_trTerm σ t).1 (h2 t ht)⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, h1, fun t ht => (wf_trTerm σ t).2 (h2 t ht)⟩

theorem wf_trCQ (σ : CQ3.Signature) (q : CQ3.CQ) :
    (trCQ q).WellFormed (trSig σ) ↔ q.WellFormed σ := by
  simp only [trCQ, Problem.CQ.WellFormed, CQ3.CQ.WellFormed, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, wf_trAtom]

/-! ## List lemmas -/

theorem mapM_some_iff {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (t : List β), l.mapM f = some t ↔ List.Forall₂ (fun a b => f a = some b) l t
  | [], t => by
    cases t <;> simp
  | a :: l, t => by
    simp only [List.mapM_cons, bind_pure_comp]
    cases t with
    | nil =>
      simp only [List.forall₂_nil_right_iff, reduceCtorEq, iff_false]
      cases f a <;> cases l.mapM f <;> simp
    | cons b t =>
      rw [List.forall₂_cons, ← mapM_some_iff f l t]
      cases f a <;> cases l.mapM f <;> simp [and_comm]

theorem map_filterMap {α β γ : Type} (f : α → Option β) (e : β → γ) (g : α → γ) :
    ∀ l : List α, (∀ x ∈ l, ∃ d, f x = some d ∧ e d = g x) →
      l.map f = (l.filterMap f).map some ∧ (l.filterMap f).map e = l.map g
  | [], _ => by simp
  | x :: l, h => by
    obtain ⟨d, hd, hed⟩ := h x (by simp)
    obtain ⟨h1, h2⟩ := map_filterMap f e g l (fun y hy => h y (by simp [hy]))
    simp [hd, h1, h2, hed]

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} {l : List α} {t : List β}
    (H : ∀ a ∈ l, ∀ b, R a b → S a b) (h : List.Forall₂ R l t) : List.Forall₂ S l t := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (H _ (by simp) _ hab) (ih fun a ha b h => H a (by simp [ha]) b h)

/-! ## Transfer between a colour of a coloured structure and a structure over `ℕ` -/

open CQ3 in
/-- Hypotheses: `S` is the image of the colour `col` of `D` under the injection `e`, which fixes
the constants. -/
structure Emb {σ : Signature} (D : ColoredStructure σ) (col : Color) (S : Problem.Struct)
    (e : D.Dom → ℕ) : Prop where
  inj : Function.Injective e
  const : ∀ i, e (D.const i) = i.1
  facts : ∀ r l, (r, l) ∈ S.facts ↔ ∃ t ∈ D.interp col r, l = t.map e
  dom : ∀ f ∈ S.facts, ∀ x ∈ f.2, x ∈ S.dom

section Transfer

open CQ3

variable {σ : Signature} {D : ColoredStructure σ} {col : Color} {S : Problem.Struct}
  {e : D.Dom → ℕ}

theorem eval_of_evalTerm (hconst : ∀ i, e (D.const i) = i.1) (h : ℕ → Option D.Dom)
    (t : CQ3.Term) (d : D.Dom) (H : D.evalTerm h t = some d) :
    Problem.Term.eval (fun x => ((h x).map e).getD 0) (trTerm t) = e d := by
  cases t with
  | var x =>
    simp only [ColoredStructure.evalTerm] at H
    simp [trTerm, Problem.Term.eval, H]
  | const c =>
    simp only [ColoredStructure.evalTerm] at H
    split_ifs at H with hc
    cases H
    simp [trTerm, Problem.Term.eval, hconst]

theorem args_eval (hconst : ∀ i, e (D.const i) = i.1) (h : ℕ → Option D.Dom)
    (l : List CQ3.Term) (t : List D.Dom) (H : l.mapM (D.evalTerm h) = some t) :
    (l.map trTerm).map (Problem.Term.eval (fun x => ((h x).map e).getD 0)) = t.map e := by
  rw [mapM_some_iff] at H
  induction H with
  | nil => rfl
  | cons h1 _ ih => simp [eval_of_evalTerm hconst h _ _ h1, ← ih]

theorem satCQ_length {q : CQ3.CQ} {b : List D.Dom} (H : D.SatCQ col q b) :
    b.length = q.free.length := by
  obtain ⟨h, hf, -⟩ := H
  have := congrArg List.length hf
  simp only [List.length_map] at this
  exact this.symm

/-- Forward transfer. -/
theorem view_of_sat (hE : Emb D col S e) {q : CQ3.CQ} (hq : FreeOK q) {b : List D.Dom}
    (H : D.SatCQ col q b) : b.map e ∈ Problem.view (trCQ q) S := by
  obtain ⟨h, hfree, hbody⟩ := H
  set ν : ℕ → ℕ := fun x => ((h x).map e).getD 0 with hν
  have hat : ∀ a ∈ q.body, (a.rel, (a.args.map trTerm).map (Problem.Term.eval ν)) ∈ S.facts := by
    intro a ha
    obtain ⟨t, ht, hti⟩ := hbody a ha
    rw [args_eval hE.const h _ _ ht, hE.facts]
    exact ⟨t, hti, rfl⟩
  refine ⟨ν, ?_, ?_, ?_⟩
  · have := congrArg (List.map fun o => (o.map e).getD 0) hfree
    simp only [List.map_map] at this
    rw [show ((fun o : Option D.Dom => (o.map e).getD 0) ∘ some) = e from rfl] at this
    exact this.symm
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := hq x hx
    refine hE.dom _ (hat a ha) _ ?_
    exact List.mem_map.2 ⟨trTerm (.var x), List.mem_map.2 ⟨_, hxa, rfl⟩, rfl⟩
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    exact hat a' ha'

/-- Backward transfer. -/
theorem sat_of_view (hE : Emb D col S e) {q : CQ3.CQ} (hq : FreeOK q)
    (hwf : ∀ a ∈ q.body, ∀ c, CQ3.Term.const c ∈ a.args → c < σ.numConsts)
    {a : List ℕ} (H : a ∈ Problem.view (trCQ q) S) :
    ∃ b, a = b.map e ∧ D.SatCQ col q b := by
  classical
  obtain ⟨ν, ha, -, hat⟩ := H
  let h : ℕ → Option D.Dom := fun x => if hx : ∃ d, e d = ν x then some hx.choose else none
  have hh : ∀ x d, e d = ν x → h x = some d := by
    intro x d hd
    have hx : ∃ d, e d = ν x := ⟨d, hd⟩
    simp only [h, hx, dite_true, Option.some.injEq]
    exact hE.inj (hx.choose_spec.trans hd.symm)
  have hbody : ∀ a ∈ q.body, ∃ t, a.args.mapM (D.evalTerm h) = some t ∧
      t ∈ D.interp col a.rel ∧ (a.args.map trTerm).map (Problem.Term.eval ν) = t.map e := by
    intro a ha
    have := hat (trAtom a) (List.mem_map.2 ⟨a, ha, rfl⟩)
    simp only [trAtom] at this
    obtain ⟨t, ht, hte⟩ := (hE.facts _ _).1 this
    refine ⟨t, ?_, ht, hte⟩
    rw [mapM_some_iff]
    have h2 : List.Forall₂ (fun x y => Problem.Term.eval ν (trTerm x) = e y) a.args t := by
      have := (List.forall₂_eq_eq_eq (α := ℕ)).symm ▸ hte
      rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
      exact this
    have h3 : ∀ x ∈ a.args, ∀ y, Problem.Term.eval ν (trTerm x) = e y →
        D.evalTerm h x = some y := by
      intro x hx y hxy
      cases x with
      | var v =>
        simp only [trTerm, Problem.Term.eval] at hxy
        exact hh v y hxy.symm
      | const c =>
        simp only [trTerm, Problem.Term.eval] at hxy
        have hc := hwf a ha c hx
        simp only [ColoredStructure.evalTerm, hc, dite_true, Option.some.injEq]
        apply hE.inj
        rw [hE.const]
        exact hxy
    exact forall₂_imp_mem h3 h2
  have hfr : ∀ x ∈ q.free, ∃ d, h x = some d ∧ e d = ν x := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hq x hx
    obtain ⟨t, -, -, hte⟩ := hbody a ha
    have : ν x ∈ t.map e := by
      rw [← hte]
      exact List.mem_map.2 ⟨trTerm (.var x), List.mem_map.2 ⟨_, hxa, rfl⟩, rfl⟩
    obtain ⟨d, -, hd⟩ := List.mem_map.1 this
    exact ⟨d, hh x d hd, hd⟩
  obtain ⟨h1, h2⟩ := map_filterMap h e ν q.free hfr
  refine ⟨q.free.filterMap h, ?_, h, h1, fun a ha => ?_⟩
  · rw [ha, h2]
    rfl
  · obtain ⟨t, ht, hti, -⟩ := hbody a ha
    exact ⟨t, ht, hti⟩

theorem view_iff (hE : Emb D col S e) {q : CQ3.CQ} (hq : FreeOK q)
    (hwf : ∀ a ∈ q.body, ∀ c, CQ3.Term.const c ∈ a.args → c < σ.numConsts) (a : List ℕ) :
    a ∈ Problem.view (trCQ q) S ↔ ∃ b, a = b.map e ∧ D.SatCQ col q b := by
  constructor
  · exact sat_of_view hE hq hwf
  · rintro ⟨b, rfl, hb⟩
    exact view_of_sat hE hq hb

end Transfer

theorem constWF {σ : CQ3.Signature} {q : CQ3.CQ} (h : q.WellFormed σ) :
    ∀ a ∈ q.body, ∀ c, CQ3.Term.const c ∈ a.args → c < σ.numConsts := by
  intro a ha c hc
  obtain ⟨-, -, h3⟩ := h.2 a ha
  exact h3 _ hc

/-! ## CQfDP.3 ⇒ CQfDP -/

section Two

open CQ3

variable {σ : CQ3.Signature}

/-- The coloured structure with green part `D1` and red part `D2`. -/
noncomputable def mk2 (D1 D2 : Problem.Struct) (h1 : D1.WellFormed (trSig σ))
    (h2 : D2.WellFormed (trSig σ)) :
    ColoredStructure σ where
  Dom := {x : ℕ // x ∈ D1.dom ∪ D2.dom}
  finite := inferInstance
  const i := ⟨i.1, Finset.mem_union_left _ (h1.2 i.1 (List.mem_range.2 i.2))⟩
  const_injective i j h := Fin.ext (congrArg Subtype.val h)
  green r := {t | (r, t.map Subtype.val) ∈ D1.facts}
  red r := {t | (r, t.map Subtype.val) ∈ D2.facts}
  green_typed r t ht := by
    obtain ⟨h, hl, -⟩ := h1.1 _ ht
    exact ⟨h, by simpa [trSig] using hl⟩
  red_typed r t ht := by
    obtain ⟨h, hl, -⟩ := h2.1 _ ht
    exact ⟨h, by simpa [trSig] using hl⟩

theorem lift_list (p : ℕ → Prop) (l : List ℕ) (h : ∀ x ∈ l, p x) :
    ∃ t : List {x // p x}, l = t.map Subtype.val :=
  ⟨l.attach.map (fun x => ⟨x.1, h x.1 x.2⟩), by simp⟩

theorem emb_green (D1 D2 : Problem.Struct) (h1 : D1.WellFormed (trSig σ))
    (h2 : D2.WellFormed (trSig σ)) : Emb (mk2 D1 D2 h1 h2) .green D1 Subtype.val where
  inj := Subtype.val_injective
  const _ := rfl
  facts r l := by
    constructor
    · intro h
      obtain ⟨-, -, hx⟩ := h1.1 _ h
      obtain ⟨t, rfl⟩ := lift_list (fun x => x ∈ D1.dom ∪ D2.dom) l
        (fun x hxl => Finset.mem_union_left _ (hx x hxl))
      exact ⟨t, h, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht
  dom f hf x hx := (h1.1 f hf).2.2 x hx

theorem emb_red (D1 D2 : Problem.Struct) (h1 : D1.WellFormed (trSig σ))
    (h2 : D2.WellFormed (trSig σ)) : Emb (mk2 D1 D2 h1 h2) .red D2 Subtype.val where
  inj := Subtype.val_injective
  const _ := rfl
  facts r l := by
    constructor
    · intro h
      obtain ⟨-, -, hx⟩ := h2.1 _ h
      obtain ⟨t, rfl⟩ := lift_list (fun x => x ∈ D1.dom ∪ D2.dom) l
        (fun x hxl => Finset.mem_union_right _ (hx x hxl))
      exact ⟨t, h, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht
  dom f hf x hx := (h2.1 f hf).2.2 x hx

theorem subset_of_cq3 (I : CQ3.Instance) (hI : InstOK I) (hwfv : ∀ q ∈ I.views, q.WellFormed I.sig)
    (hwfq : I.query.WellFormed I.sig)
    (hY : ∀ (D : ColoredStructure I.sig) (a : List D.Dom), a.length = I.query.free.length →
      D.SatTQ I.views → D.SatCQ .green I.query a → D.SatCQ .red I.query a)
    (D1 D2 : Problem.Struct) (h1 : D1.WellFormed (trSig I.sig)) (h2 : D2.WellFormed (trSig I.sig))
    (hv : ∀ q ∈ I.views, Problem.view (trCQ q) D1 = Problem.view (trCQ q) D2) :
    Problem.view (trCQ I.query) D1 ⊆ Problem.view (trCQ I.query) D2 := by
  have eG := emb_green D1 D2 h1 h2
  have eR := emb_red D1 D2 h1 h2
  have hT : (mk2 D1 D2 h1 h2).SatTQ I.views := by
    intro q hq b _
    have hfo := hI.1 q hq
    have hcw := constWF (hwfv q hq)
    constructor
    · intro hb
      have := view_of_sat eG hfo hb
      rw [hv q hq] at this
      obtain ⟨b', hbb, hb'⟩ := sat_of_view eR hfo hcw this
      rwa [List.map_injective_iff.2 Subtype.val_injective hbb]
    · intro hb
      have := view_of_sat eR hfo hb
      rw [← hv q hq] at this
      obtain ⟨b', hbb, hb'⟩ := sat_of_view eG hfo hcw this
      rwa [List.map_injective_iff.2 Subtype.val_injective hbb]
  intro a ha
  obtain ⟨b, rfl, hb⟩ := sat_of_view eG hI.2 (constWF hwfq) ha
  exact view_of_sat eR hI.2 (hY _ b (satCQ_length hb) hT hb)

end Two

/-! ## CQfDP ⇒ CQfDP.3 -/

section One

open CQ3

variable {σ : CQ3.Signature} (D : ColoredStructure σ)

/-- The injection of the domain of `D` into `ℕ`, fixing the constants. -/
noncomputable def emb : D.Dom → ℕ := by
  classical
  haveI := D.finite
  exact fun x => if h : ∃ i, D.const i = x then h.choose.1
    else σ.numConsts + (Finite.equivFin D.Dom x).1

theorem emb_const (i : Fin σ.numConsts) : emb D (D.const i) = i.1 := by
  classical
  have h : ∃ j, D.const j = D.const i := ⟨i, rfl⟩
  simp only [emb, h, dite_true]
  rw [D.const_injective h.choose_spec]

theorem emb_inj : Function.Injective (emb D) := by
  classical
  have := D.finite
  intro x y hxy
  by_cases hx : ∃ i, D.const i = x
  · by_cases hy : ∃ i, D.const i = y
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [emb_const, emb_const] at hxy
      rw [Fin.ext hxy]
    · obtain ⟨i, rfl⟩ := hx
      rw [emb_const] at hxy
      simp only [emb, hy, dite_false] at hxy
      omega
  · by_cases hy : ∃ i, D.const i = y
    · obtain ⟨j, rfl⟩ := hy
      rw [emb_const] at hxy
      simp only [emb, hx, dite_false] at hxy
      omega
    · simp only [emb, hx, hy, dite_false] at hxy
      exact (Finite.equivFin D.Dom).injective (Fin.ext (by omega))

theorem facts_finite (col : Color) :
    {p : ℕ × List ℕ | ∃ t ∈ D.interp col p.1, p.2 = t.map (emb D)}.Finite := by
  have := D.finite
  apply ((Set.finite_Iio σ.arities.length).prod
    ((List.finite_length_le D.Dom σ.arities.sum).image (List.map (emb D)))).subset
  rintro ⟨r, l⟩ ⟨t, ht, rfl⟩
  have hty : ∃ h : r < σ.arities.length, t.length = σ.arities.get ⟨r, h⟩ := by
    cases col
    · exact D.green_typed r t ht
    · exact D.red_typed r t ht
  obtain ⟨h, hl⟩ := hty
  refine ⟨h, t, ?_, rfl⟩
  show t.length ≤ _
  rw [hl]
  exact List.le_sum_of_mem (List.get_mem _ _)

/-- The structure over `ℕ` of colour `col` of `D`. -/
noncomputable def img (col : Color) : Problem.Struct := by
  classical
  haveI := D.finite
  haveI := Fintype.ofFinite D.Dom
  exact ⟨Finset.univ.image (emb D), (facts_finite D col).toFinset⟩

theorem emb_img (col : Color) : Emb D col (img D col) (emb D) where
  inj := emb_inj D
  const := emb_const D
  facts r l := by simp [img]
  dom f hf x hx := by
    classical
    simp only [img, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hf
    obtain ⟨t, -, ht⟩ := hf
    rw [ht] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    simp [img]

theorem img_wf (col : Color) : (img D col).WellFormed (trSig σ) := by
  classical
  constructor
  · intro f hf
    have hf' := hf
    simp only [img, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hf'
    obtain ⟨t, ht, hte⟩ := hf'
    have hty : ∃ h : f.1 < σ.arities.length, t.length = σ.arities.get ⟨f.1, h⟩ := by
      cases col
      · exact D.green_typed _ t ht
      · exact D.red_typed _ t ht
    obtain ⟨h, hl⟩ := hty
    refine ⟨h, ?_, fun x hx => (emb_img D col).dom f hf x hx⟩
    simp [trSig, hte, hl]
  · intro c hc
    have hc' : c < σ.numConsts := List.mem_range.1 hc
    have := emb_const D ⟨c, hc'⟩
    simp only at this
    rw [← this]
    simp [img]

end One

/-! ## The equivalence -/

theorem isYes_tr_iff (I : CQ3.Instance) (hI : InstOK I) :
    Problem.IsYes (tr I) ↔ CQ3.IsYes I := by
  have hwfv : (∀ q ∈ (tr I).views, q.WellFormed (tr I).sig) ↔
      ∀ q ∈ I.views, q.WellFormed I.sig := by
    simp only [tr, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, wf_trCQ]
  have hwfq : (tr I).query.WellFormed (tr I).sig ↔ I.query.WellFormed I.sig := wf_trCQ _ _
  unfold Problem.IsYes CQ3.IsYes
  rw [hwfv, hwfq]
  refine and_congr_right fun hv => and_congr_right fun hq => ?_
  constructor
  · intro hF D a hlen hT hG
    have eG := emb_img D .green
    have eR := emb_img D .red
    have hviews : ∀ q ∈ (tr I).views, Problem.view q (img D .green) = Problem.view q (img D .red) := by
      intro q' hq'
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 hq'
      have hfo := hI.1 q hqm
      have hcw := constWF (hv q hqm)
      ext l
      rw [view_iff eG hfo hcw, view_iff eR hfo hcw]
      constructor
      · rintro ⟨b, rfl, hb⟩
        exact ⟨b, rfl, ((hT q hqm) b (satCQ_length hb)).1 hb⟩
      · rintro ⟨b, rfl, hb⟩
        exact ⟨b, rfl, ((hT q hqm) b (satCQ_length hb)).2 hb⟩
    have := hF _ _ (img_wf D .green) (img_wf D .red) hviews
    have ha := view_of_sat eG hI.2 hG
    change a.map (emb D) ∈ Problem.view (tr I).query _ at ha
    rw [this] at ha
    obtain ⟨b, hbb, hb⟩ := sat_of_view eR hI.2 (constWF hq) ha
    rwa [List.map_injective_iff.2 (emb_inj D) hbb]
  · intro hY D1 D2 h1 h2 hviews
    have hv' : ∀ q ∈ I.views, Problem.view (trCQ q) D1 = Problem.view (trCQ q) D2 :=
      fun q hq => hviews _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    exact Set.Subset.antisymm (subset_of_cq3 I hI hv hq hY D1 D2 h1 h2 hv')
      (subset_of_cq3 I hI hv hq hY D2 D1 h2 h1 fun q hq => (hv' q hq).symm)

end Trans
