import Proof.FOGuess

/-!
# Formulas for well-formedness and the number of examples
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

section Conv

variable {b : ℕ} {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)}

/-- The element at a position. -/
def WS.mk (r : ℕ) (hr : r < w.length) : WS b w ρ := (⟨r, hr⟩ : Fin (wordPres w).card)

@[simp] theorem WS.pos_mk (r : ℕ) (hr : r < w.length) : (WS.mk (b := b) (ρ := ρ) r hr).pos = r :=
  rfl

theorem ws_forall_iff {P : WS b w ρ → Prop} :
    (∀ a, P a) ↔ ∀ r (hr : r < w.length), P (WS.mk r hr) :=
  ⟨fun h r hr => h _, fun h a => h a.pos a.pos_lt⟩

theorem ws_exists_iff {P : WS b w ρ → Prop} :
    (∃ a, P a) ↔ ∃ r, ∃ hr : r < w.length, P (WS.mk r hr) :=
  ⟨fun ⟨a, h⟩ => ⟨a.pos, a.pos_lt, h⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

theorem ws_eq_iff (a c : WS b w ρ) : a = c ↔ a.pos = c.pos :=
  ⟨fun h => h ▸ rfl, fun h => Fin.ext h⟩

variable (w)

theorem bnd_forall {G Q : ℕ → Prop} (hG : ∀ r, G r → r < w.length) :
    (∀ r, r < w.length → G r → Q r) ↔ ∀ r, G r → Q r :=
  ⟨fun h r hr => h r (hG r hr) hr, fun h r _ => h r⟩

theorem bnd_exists {G Q : ℕ → Prop} (hG : ∀ r, G r → r < w.length) :
    (∃ r, r < w.length ∧ G r ∧ Q r) ↔ ∃ r, G r ∧ Q r :=
  ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, hG r h.1, h⟩⟩

@[simp] theorem forall_numAfter {p : ℕ} {Q : ℕ → Prop} :
    (∀ r, r < w.length → NumAfter w p r → Q r) ↔ ∀ r, NumAfter w p r → Q r :=
  bnd_forall w fun _ h => numAfter_lt h

@[simp] theorem exists_numAfter {p : ℕ} {Q : ℕ → Prop} :
    (∃ r, r < w.length ∧ NumAfter w p r ∧ Q r) ↔ ∃ r, NumAfter w p r ∧ Q r :=
  bnd_exists w fun _ h => numAfter_lt h

@[simp] theorem forall_relIn {p : ℕ} {Q : ℕ → Prop} :
    (∀ r, r < w.length → RelIn w p r → Q r) ↔ ∀ r, RelIn w p r → Q r :=
  bnd_forall w fun _ h => relIn_lt h

@[simp] theorem exists_relIn {p : ℕ} {Q : ℕ → Prop} :
    (∃ r, r < w.length ∧ RelIn w p r ∧ Q r) ↔ ∃ r, RelIn w p r ∧ Q r :=
  bnd_exists w fun _ h => relIn_lt h

@[simp] theorem forall_headTok {Q : ℕ → Prop} :
    (∀ r, r < w.length → HeadTok w r → Q r) ↔ ∀ r, HeadTok w r → Q r :=
  bnd_forall w fun _ h => headTok_lt h

@[simp] theorem exists_headTok {Q : ℕ → Prop} :
    (∃ r, r < w.length ∧ HeadTok w r ∧ Q r) ↔ ∃ r, HeadTok w r ∧ Q r :=
  bnd_exists w fun _ h => headTok_lt h

theorem letter_lt {r : ℕ} {c : Sym} (h : w[r]? = some c) : r < w.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem q0_lt {r : ℕ} (h : Q0 w r) : r < w.length := letter_lt w h.1

@[simp] theorem exists_q0 {Q : ℕ → Prop} :
    (∃ r, r < w.length ∧ Q0 w r ∧ Q r) ↔ ∃ r, Q0 w r ∧ Q r :=
  bnd_exists w fun _ h => q0_lt w h

theorem exMark_lt {r : ℕ} (h : ExMark w r) : r < w.length := by
  rcases h with h | h <;> exact letter_lt w h

@[simp] theorem forall_exMark {Q : ℕ → Prop} :
    (∀ r, r < w.length → ExMark w r → Q r) ↔ ∀ r, ExMark w r → Q r :=
  bnd_forall w fun _ h => exMark_lt w h

theorem relevant_lt {r : ℕ} (h : Relevant w r) : r < w.length :=
  let ⟨_, _, h⟩ := h
  relIn_lt h

@[simp] theorem forall_relevant {Q : ℕ → Prop} :
    (∀ r, r < w.length → Relevant w r → Q r) ↔ ∀ r, Relevant w r → Q r :=
  bnd_forall w fun _ h => relevant_lt w h

@[simp] theorem exists_relevant {Q : ℕ → Prop} :
    (∃ r, r < w.length ∧ Relevant w r ∧ Q r) ↔ ∃ r, Relevant w r ∧ Q r :=
  bnd_exists w fun _ h => relevant_lt w h

end Conv

section Formulas

variable {b : ℕ} {α : Type}

/-- `LenEqR`. -/
noncomputable def lenEqA (p p' : α) : (KL b).Formula α :=
  fo%[p, p'] (∀ u, numAfterA⟨p, u⟩ → ∃ u', numAfterA⟨p', u'⟩ ∧ iA⟨u, u'⟩) ∧
    (∀ u', numAfterA⟨p', u'⟩ → ∃ u, numAfterA⟨p, u⟩ ∧ iA⟨u, u'⟩)

/-- `ListEqR`. -/
noncomputable def listEqA (p p' : α) : (KL b).Formula α :=
  fo%[p, p'] lenEqA⟨p, p'⟩ ∧ ∀ u, numAfterA⟨p, u⟩ → ∀ u', numAfterA⟨p', u'⟩ → iA⟨u, u'⟩ →
    vEqA⟨u, u'⟩

/-- `AtomEqR`. -/
noncomputable def atomEqA (r r' : α) : (KL b).Formula α := vEqA r r' ⊓ listEqA r r'

/-- `ExEqR`. -/
noncomputable def exEqA (m m' : α) : (KL b).Formula α :=
  fo%[m, m'] listEqA⟨m, m'⟩ ∧ (∀ r, relInA⟨m, r⟩ → ∃ r', relInA⟨m', r'⟩ ∧ atomEqA⟨r, r'⟩) ∧
    (∀ r', relInA⟨m', r'⟩ → ∃ r, relInA⟨m, r⟩ ∧ atomEqA⟨r, r'⟩)

/-- `HeadLen`. -/
noncomputable def headLenA (p : α) : (KL b).Formula α :=
  fo%[p] (∀ u, numAfterA⟨p, u⟩ → ∃ h, headTokA⟨h⟩ ∧ iA⟨u, h⟩) ∧
    (∀ h, headTokA⟨h⟩ → ∃ u, numAfterA⟨p, u⟩ ∧ iA⟨u, h⟩)

/-- `WFPos`. -/
noncomputable def wfA : (KL b).Sentence :=
  fo% (∀ h, headTokA⟨h⟩ → ∃ m0, q0A⟨m0⟩ ∧ ∃ r, relInA⟨m0, r⟩ ∧ ∃ u, numAfterA⟨r, u⟩ ∧
      vEqA⟨u, h⟩) ∧
    (∀ h, headTokA⟨h⟩ → ∀ h', headTokA⟨h'⟩ → vEqA⟨h, h'⟩ → h ≐ h') ∧
    (∀ m, exMarkA⟨m⟩ → headLenA⟨m⟩) ∧
    (∀ r, relevantA⟨r⟩ → ∀ r', relevantA⟨r'⟩ → vEqA⟨r, r'⟩ → lenEqA⟨r, r'⟩)

/-- `ManyEx`. -/
noncomputable def manyExA (mk : Sym) (i : ℕ) : (KL b).Sentence :=
  Formula.iExs (Fin i) ((Formula.iInf fun a : Fin i => letA mk (Sum.inr a)) ⊓
    Formula.iInf fun a : Fin i => Formula.iInf fun a' : Fin i =>
      if a = a' then ⊤ else ∼(exEqA (Sum.inr a) (Sum.inr a')))

/-- `NumExPos`. -/
noncomputable def numExA (bb : ℕ) : (KL b).Sentence :=
  Formula.iSup fun i : Fin (bb + 2) => manyExA .pos i ⊓ manyExA .neg (bb + 1 - i)

end Formulas

section RealizeW

variable {b : ℕ} {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)} {α : Type}
  {v : α → WS b w ρ} (hg : Good ρ)
include hg

theorem realize_lenEqA (p p' : α) :
    (lenEqA (b := b) p p').Realize v ↔ LenEqR w (v p).pos (v p').pos := by
  simp only [lenEqA, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    forall_fin1, exists_fin1, Formula.realize_imp, realize_numAfterA, realize_iA_good hg,
    Sum.elim_inl, Sum.elim_inr, ws_forall_iff, ws_exists_iff, WS.pos_mk, exists_prop,
    forall_numAfter, exists_numAfter]
  rfl

theorem realize_listEqA (p p' : α) :
    (listEqA (b := b) p p').Realize v ↔ ListEqR w (v p).pos (v p').pos := by
  simp only [listEqA, Formula.realize_inf, Formula.realize_iAlls, forall_fin1,
    Formula.realize_imp, realize_numAfterA, realize_iA_good hg, realize_vEqA hg,
    realize_lenEqA hg, Sum.elim_inl, Sum.elim_inr, ws_forall_iff, WS.pos_mk, forall_numAfter]
  exact and_congr Iff.rfl ⟨fun h u u' h1 h2 => h u h1 u' h2, fun h u h1 u' h2 => h u u' h1 h2⟩

theorem realize_atomEqA (r r' : α) :
    (atomEqA (b := b) r r').Realize v ↔ AtomEqR w (v r).pos (v r').pos := by
  rw [atomEqA, Formula.realize_inf, realize_vEqA hg, realize_listEqA hg]
  rfl

theorem realize_exEqA (m m' : α) :
    (exEqA (b := b) m m').Realize v ↔ ExEqR w (v m).pos (v m').pos := by
  simp only [exEqA, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    forall_fin1, exists_fin1, Formula.realize_imp, realize_relInA, realize_atomEqA hg,
    realize_listEqA hg, Sum.elim_inl, Sum.elim_inr, ws_forall_iff, ws_exists_iff, WS.pos_mk,
    exists_prop, forall_relIn, exists_relIn]
  rfl

theorem realize_headLenA (p : α) :
    (headLenA (b := b) p).Realize v ↔ HeadLen w (v p).pos := by
  simp only [headLenA, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    forall_fin1, exists_fin1, Formula.realize_imp, realize_numAfterA, realize_headTokA,
    realize_iA_good hg, Sum.elim_inl, Sum.elim_inr, ws_forall_iff, ws_exists_iff, WS.pos_mk,
    exists_prop, forall_numAfter, exists_numAfter, forall_headTok, exists_headTok]
  rfl

theorem realize_wfA : (Sentence.Realize (WS b w ρ) (wfA (b := b))) ↔ WFPos w := by
  simp only [Sentence.Realize, wfA, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, forall_fin1, exists_fin1, Formula.realize_imp, realize_numAfterA,
    realize_headTokA, realize_q0A, realize_relInA, realize_exMarkA, realize_relevantA,
    realize_headLenA hg, realize_lenEqA hg, realize_vEqA hg, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, ws_forall_iff, ws_exists_iff, WS.pos_mk,
    exists_prop, forall_numAfter, exists_numAfter, forall_headTok, exists_headTok, exists_q0,
    exists_relIn, forall_exMark, forall_relevant, ws_eq_iff]
  unfold WFPos
  refine and_congr (forall_congr' fun h => imp_congr_right fun _ => ?_)
    (and_congr ⟨fun h a c ha hc => h a ha c hc, fun h a ha c hc => h a c ha hc⟩
      (and_congr Iff.rfl ⟨fun h a c ha hc => h a ha c hc, fun h a ha c hc => h a c ha hc⟩))
  constructor
  · rintro ⟨m0, h1, r, h2, u, h3, h4⟩
    exact ⟨m0, r, u, h1, h2, h3, h4⟩
  · rintro ⟨m0, r, u, h1, h2, h3, h4⟩
    exact ⟨m0, h1, r, h2, u, h3, h4⟩

theorem realize_manyExA (mk : Sym) (i : ℕ) :
    (Sentence.Realize (WS b w ρ) (manyExA (b := b) mk i)) ↔ ManyEx w mk i := by
  simp only [Sentence.Realize, manyExA, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf, realize_letA, Sum.elim_inr]
  have hif : ∀ (f : Fin i → WS b w ρ) (a a' : Fin i),
      (if a = a' then (⊤ : (KL b).Formula (Empty ⊕ Fin i)) else ∼(exEqA (Sum.inr a) (Sum.inr a'))).Realize
        (Sum.elim default f) ↔ (a ≠ a' → ¬ ExEqR w (f a).pos (f a').pos) := by
    intro f a a'
    split_ifs with h
    · simp [h]
    · rw [Formula.realize_not, realize_exEqA hg]
      simp [h]
  simp only [hif]
  unfold ManyEx
  constructor
  · rintro ⟨f, h1, h2⟩
    exact ⟨fun a => (f a).pos, h1, h2⟩
  · rintro ⟨ps, h1, h2⟩
    exact ⟨fun a => WS.mk (ps a) (letter_lt w (h1 a)), h1, h2⟩

theorem realize_numExA (bb : ℕ) :
    (Sentence.Realize (WS b w ρ) (numExA (b := b) bb)) ↔ NumExPos w bb := by
  unfold Sentence.Realize at *
  simp only [numExA, Formula.realize_iSup, Formula.realize_inf]
  have := realize_manyExA (b := b) (ρ := ρ) hg
  unfold Sentence.Realize at this
  simp only [this]
  unfold NumExPos
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, bb + 1 - i, by omega, h1, h2⟩
  · rintro ⟨i, j, hij, h1, h2⟩
    refine ⟨⟨i, by omega⟩, h1, ?_⟩
    simpa [show bb + 1 - i = j by omega] using h2

end RealizeW

end Spec
