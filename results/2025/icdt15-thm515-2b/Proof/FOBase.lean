import Proof.Guess
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# First-order formulas over words, with the guessed relations

The vocabulary `KL b` expands the word vocabulary by the block of guessed relations: `V`
(equal values), `Z` (value zero), `I` (equal indices), and `H m` (a homomorphism from the
labelled product of `m` examples), for `m ≤ b`.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The block of guessed relations. -/
def blk (b : ℕ) : SOBlock where
  ι := Fin 3 ⊕ Fin (b + 1)
  arity := Sum.elim ![2, 1, 2] fun m => (m : ℕ) + 2

/-- The expanded vocabulary. -/
abbrev KL (b : ℕ) : FirstOrder.Language.{0, 0} := Lang.sum (blk b).lang

/-- The symbols of `KL b`. -/
def ltS (b : ℕ) : (KL b).Relations 2 := Sum.inl ltRel
/-- A letter symbol. -/
def letS (b : ℕ) (c : Sym) : (KL b).Relations 1 := Sum.inl (letterRel c)
/-- The symbol `V`. -/
def vS (b : ℕ) : (KL b).Relations 2 := Sum.inr ⟨Sum.inl 0, rfl⟩
/-- The symbol `Z`. -/
def zS (b : ℕ) : (KL b).Relations 1 := Sum.inr ⟨Sum.inl 1, rfl⟩
/-- The symbol `I`. -/
def iS (b : ℕ) : (KL b).Relations 2 := Sum.inr ⟨Sum.inl 2, rfl⟩
/-- The symbol `H m`. -/
def hS (b : ℕ) (m : Fin (b + 1)) : (KL b).Relations ((m : ℕ) + 2) := Sum.inr ⟨Sum.inr m, rfl⟩

section Atoms

variable {b : ℕ} {α : Type}

/-- The order. -/
noncomputable def ltA (x y : α) : (KL b).Formula α :=
  Relations.formula₂ (ltS b) (Term.var x) (Term.var y)

/-- A letter. -/
noncomputable def letA (c : Sym) (x : α) : (KL b).Formula α :=
  Relations.formula₁ (letS b c) (Term.var x)

/-- The guessed relation `V`. -/
noncomputable def vA (x y : α) : (KL b).Formula α :=
  Relations.formula₂ (vS b) (Term.var x) (Term.var y)

/-- The guessed relation `Z`. -/
noncomputable def zA (x : α) : (KL b).Formula α :=
  Relations.formula₁ (zS b) (Term.var x)

/-- The guessed relation `I`. -/
noncomputable def iA (x y : α) : (KL b).Formula α :=
  Relations.formula₂ (iS b) (Term.var x) (Term.var y)

/-- The guessed relation `H m`. -/
noncomputable def hA (m : Fin (b + 1)) (us : Fin m → α) (l y : α) : (KL b).Formula α :=
  Relations.formula (hS b m) (fun j : Fin ((m : ℕ) + 2) => Term.var (Fin.addCases us ![l, y] j))

end Atoms

/-- The word structure of `w` expanded by an assignment of the block. -/
def WS (b : ℕ) (w : List Sym) (_ρ : (blk b).Assignment (Fin (wordPres w).card)) : Type :=
  Fin (wordPres w).card

instance (b : ℕ) (w : List Sym) (ρ : (blk b).Assignment (Fin (wordPres w).card)) :
    (KL b).Structure (WS b w ρ) :=
  @sumStructure Lang (blk b).lang (Fin (wordPres w).card) _ ((blk b).structure ρ)

section Realize

variable {b : ℕ} {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)} {α : Type}
  {v : α → WS b w ρ}

/-- The position of an element. -/
def WS.pos (x : WS b w ρ) : ℕ := (show Fin (wordPres w).card from x).val

theorem WS.pos_lt (x : WS b w ρ) : x.pos < w.length := (show Fin (wordPres w).card from x).isLt

@[simp] theorem realize_ltA (x y : α) : (ltA (b := b) x y).Realize v ↔ (v x).pos < (v y).pos := by
  rw [ltA, Formula.realize_rel₂]
  exact (wordPres_lt (w := w) (v x) (v y))

@[simp] theorem realize_letA (c : Sym) (x : α) :
    (letA (b := b) c x).Realize v ↔ w[(v x).pos]? = some c := by
  rw [letA, Formula.realize_rel₁]
  change RelMap (letterRel c) ![(show Fin (wordPres w).card from v x)] ↔ _
  rw [wordPres_letter, List.getElem?_eq_some_iff]
  exact ⟨fun h => ⟨(v x).pos_lt, h⟩, fun ⟨_, h⟩ => h⟩

@[simp] theorem realize_vA (x y : α) :
    (vA (b := b) x y).Realize v ↔ ρ (Sum.inl 0) ![v x, v y] := by
  rw [vA, Formula.realize_rel₂]
  change ρ (Sum.inl 0) _ ↔ _
  exact Iff.rfl

@[simp] theorem realize_zA (x : α) :
    (zA (b := b) x).Realize v ↔ ρ (Sum.inl 1) ![v x] := by
  rw [zA, Formula.realize_rel₁]
  exact Iff.rfl

@[simp] theorem realize_iA (x y : α) :
    (iA (b := b) x y).Realize v ↔ ρ (Sum.inl 2) ![v x, v y] := by
  rw [iA, Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_hA (m : Fin (b + 1)) (us : Fin m → α) (l y : α) :
    (hA (b := b) m us l y).Realize v ↔
      ρ (Sum.inr m) (fun j => v (Fin.addCases us ![l, y] j)) := by
  rw [hA, Formula.realize_rel]
  exact Iff.rfl

theorem forall_fin1 {M : Type} {P : (Fin 1 → M) → Prop} : (∀ f, P f) ↔ ∀ a, P fun _ => a := by
  refine ⟨fun h a => h _, fun h f => ?_⟩
  have : f = fun _ => f 0 := by
    funext i
    fin_cases i
    rfl
  rw [this]
  exact h _

theorem exists_fin1 {M : Type} {P : (Fin 1 → M) → Prop} : (∃ f, P f) ↔ ∃ a, P fun _ => a := by
  refine ⟨fun ⟨f, h⟩ => ⟨f 0, ?_⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩
  have : f = fun _ => f 0 := by
    funext i
    fin_cases i
    rfl
  rwa [← this]

theorem forall_fin2 {M : Type} {P : (Fin 2 → M) → Prop} : (∀ f, P f) ↔ ∀ a c, P ![a, c] := by
  refine ⟨fun h a c => h _, fun h f => ?_⟩
  have : f = ![f 0, f 1] := by
    funext i
    fin_cases i <;> rfl
  rw [this]
  exact h _ _

theorem exists_fin2 {M : Type} {P : (Fin 2 → M) → Prop} : (∃ f, P f) ↔ ∃ a c, P ![a, c] := by
  refine ⟨fun ⟨f, h⟩ => ⟨f 0, f 1, ?_⟩, fun ⟨a, c, h⟩ => ⟨_, h⟩⟩
  have : f = ![f 0, f 1] := by
    funext i
    fin_cases i <;> rfl
  rwa [← this]

theorem ws_forall {P : ℕ → Prop} : (∀ a : WS b w ρ, P a.pos) ↔ ∀ r < w.length, P r :=
  ⟨fun h r hr => h (show Fin (wordPres w).card from ⟨r, hr⟩), fun h a => h _ a.pos_lt⟩

theorem ws_exists {P : ℕ → Prop} : (∃ a : WS b w ρ, P a.pos) ↔ ∃ r < w.length, P r :=
  ⟨fun ⟨a, h⟩ => ⟨_, a.pos_lt, h⟩, fun ⟨r, hr, h⟩ => ⟨show Fin (wordPres w).card from ⟨r, hr⟩, h⟩⟩

theorem ws_forall2 {B : ℕ → ℕ → Prop} :
    (∀ a c : WS b w ρ, B a.pos c.pos) ↔ ∀ p < w.length, ∀ q < w.length, B p q :=
  ⟨fun h p hp q hq => h (show Fin (wordPres w).card from ⟨p, hp⟩)
    (show Fin (wordPres w).card from ⟨q, hq⟩), fun h a c => h _ a.pos_lt _ c.pos_lt⟩

theorem ws_forall1 {B : ℕ → Prop} :
    (∀ a : WS b w ρ, B a.pos) ↔ ∀ p < w.length, B p := ws_forall

theorem ws_exists_succ2 (p q : ℕ) (B : ℕ → ℕ → Prop) :
    (∃ a c : WS b w ρ, a.pos = p + 1 ∧ c.pos = q + 1 ∧ B a.pos c.pos) ↔
      p + 1 < w.length ∧ q + 1 < w.length ∧ B (p + 1) (q + 1) := by
  constructor
  · rintro ⟨a, c, ha, hc, h⟩
    rw [ha, hc] at h
    exact ⟨ha ▸ a.pos_lt, hc ▸ c.pos_lt, h⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨show Fin (wordPres w).card from ⟨p + 1, h1⟩, show Fin (wordPres w).card from ⟨q + 1, h2⟩,
      rfl, rfl, h⟩

end Realize

/-! ### Derived formulas without guessed relations -/

section Derived

variable {b : ℕ} {α : Type}

/-- A digit. -/
noncomputable def digA (x : α) : (KL b).Formula α := letA .zero x ⊔ letA .one x

/-- A token. -/
noncomputable def tokA (x : α) : (KL b).Formula α := ∼(digA x)

/-- A marker. -/
noncomputable def markA (x : α) : (KL b).Formula α := letA .query x ⊔ letA .pos x ⊔ letA .neg x

/-- `NumAfter`. -/
noncomputable def numAfterA (p u : α) : (KL b).Formula α :=
  fo%[p, u] ltA⟨p, u⟩ ∧ (letA .endNum)⟨u⟩ ∧
    ∀ r, ltA⟨p, r⟩ ∧ ltA⟨r, u⟩ ∧ tokA⟨r⟩ → (letA .endNum)⟨r⟩

/-- `RelIn`. -/
noncomputable def relInA (m r : α) : (KL b).Formula α :=
  fo%[m, r] ltA⟨m, r⟩ ∧ (letA .endRel)⟨r⟩ ∧ ∀ r', ltA⟨m, r'⟩ ∧ ltA⟨r', r⟩ → ¬ markA⟨r'⟩

/-- `PrevNum`. -/
noncomputable def prevNumA (v u : α) : (KL b).Formula α :=
  fo%[v, u] ltA⟨v, u⟩ ∧ (letA .endNum)⟨v⟩ ∧ ∀ r, ltA⟨v, r⟩ ∧ ltA⟨r, u⟩ → ¬ tokA⟨r⟩

/-- `RS`. -/
noncomputable def rsA (u s : α) : (KL b).Formula α :=
  fo%[u, s] ¬ ltA⟨u, s⟩ ∧ (∀ r, ¬ ltA⟨r, s⟩ ∧ ltA⟨r, u⟩ → digA⟨r⟩) ∧
    ∀ r, ltA⟨r, s⟩ ∧ (∀ r', ¬ (ltA⟨r, r'⟩ ∧ ltA⟨r', s⟩)) → ¬ digA⟨r⟩

/-- `Q0`. -/
noncomputable def q0A (m : α) : (KL b).Formula α :=
  fo%[m] (letA .query)⟨m⟩ ∧ ∀ m', ltA⟨m', m⟩ → ¬ (letA .query)⟨m'⟩

/-- `HeadTok`. -/
noncomputable def headTokA (h : α) : (KL b).Formula α :=
  fo%[h] ∃ m0, q0A⟨m0⟩ ∧ numAfterA⟨m0, h⟩

/-- `ExMark`. -/
noncomputable def exMarkA (m : α) : (KL b).Formula α := letA .pos m ⊔ letA .neg m

/-- `Relevant`. -/
noncomputable def relevantA (r : α) : (KL b).Formula α :=
  fo%[r] ∃ m, (exMarkA⟨m⟩ ∨ q0A⟨m⟩) ∧ relInA⟨m, r⟩

variable {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)} {v : α → WS b w ρ}

@[simp] theorem realize_digA (x : α) : (digA (b := b) x).Realize v ↔ digAt w (v x).pos = true := by
  have := (v x).pos_lt
  simp only [digA, Formula.realize_sup, realize_letA, digAt, List.getElem?_eq_getElem this,
    Option.some.injEq]
  cases w[(v x).pos] <;> simp [Sym.isDig]

@[simp] theorem realize_tokA (x : α) : (tokA (b := b) x).Realize v ↔ tokAtP w (v x).pos = true := by
  have := (v x).pos_lt
  rw [tokA, Formula.realize_not, realize_digA]
  simp only [digAt, tokAtP, List.getElem?_eq_getElem this]
  cases w[(v x).pos].isDig <;> simp

@[simp] theorem realize_markA (x : α) : (markA (b := b) x).Realize v ↔ IsMarkL w (v x).pos := by
  simp only [markA, Formula.realize_sup, realize_letA, IsMarkL]
  tauto

@[simp] theorem realize_numAfterA (p u : α) :
    (numAfterA (b := b) p u).Realize v ↔ NumAfter w (v p).pos (v u).pos := by
  simp only [numAfterA, Formula.realize_inf, realize_ltA, realize_letA, Formula.realize_iAlls,
    forall_fin1, Formula.realize_imp, realize_tokA, Sum.elim_inl, Sum.elim_inr]
  rw [ws_forall (P := fun r => (v p).pos < r ∧ r < (v u).pos ∧ tokAtP w r = true →
    w[r]? = some Sym.endNum)]
  unfold NumAfter
  have := (v u).pos_lt
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun r hr1 hr2 hr3 => h3 r (by omega) ⟨hr1, hr2, hr3⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun r _ ⟨hr1, hr2, hr3⟩ => h3 r hr1 hr2 hr3⟩

@[simp] theorem realize_relInA (m r : α) :
    (relInA (b := b) m r).Realize v ↔ RelIn w (v m).pos (v r).pos := by
  simp only [relInA, Formula.realize_inf, realize_ltA, realize_letA, Formula.realize_iAlls,
    forall_fin1, Formula.realize_imp, Formula.realize_not, realize_markA, Sum.elim_inl,
    Sum.elim_inr]
  rw [ws_forall (P := fun r' => (v m).pos < r' ∧ r' < (v r).pos → ¬ IsMarkL w r')]
  unfold RelIn
  have := (v r).pos_lt
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun r' hr1 hr2 => h3 r' (by omega) ⟨hr1, hr2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun r' _ ⟨hr1, hr2⟩ => h3 r' hr1 hr2⟩

@[simp] theorem realize_prevNumA (x u : α) :
    (prevNumA (b := b) x u).Realize v ↔ PrevNum w (v x).pos (v u).pos := by
  simp only [prevNumA, Formula.realize_inf, realize_ltA, realize_letA, Formula.realize_iAlls,
    forall_fin1, Formula.realize_imp, Formula.realize_not, realize_tokA, Sum.elim_inl,
    Sum.elim_inr, Bool.not_eq_true]
  rw [ws_forall (P := fun r => (v x).pos < r ∧ r < (v u).pos → tokAtP w r = false)]
  unfold PrevNum
  have := (v u).pos_lt
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun r hr1 hr2 => h3 r (by omega) ⟨hr1, hr2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun r _ ⟨hr1, hr2⟩ => h3 r hr1 hr2⟩

theorem digAt_ge {r : ℕ} (h : w.length ≤ r) : digAt w r = false := by
  simp [digAt, List.getElem?_eq_none h]

@[simp] theorem realize_rsA (u s : α) :
    (rsA (b := b) u s).Realize v ↔ RS w (v u).pos (v s).pos := by
  simp only [rsA, Formula.realize_inf, realize_ltA, realize_digA, Formula.realize_iAlls,
    forall_fin1, Formula.realize_imp, Formula.realize_not, Sum.elim_inl, Sum.elim_inr, not_lt,
    not_and, Bool.not_eq_true]
  rw [ws_forall (P := fun r => (v s).pos ≤ r ∧ r < (v u).pos → digAt w r = true),
    ws_forall (P := fun r => r < (v s).pos ∧ (∀ a : WS b w ρ, r < a.pos → (v s).pos ≤ a.pos) →
      digAt w r = false)]
  unfold RS
  have hu := (v u).pos_lt
  have hs := (v s).pos_lt
  refine and_congr Iff.rfl (and_congr ⟨fun h r h1 h2 => h r (by omega) ⟨h1, h2⟩,
    fun h r _ ⟨h1, h2⟩ => h r h1 h2⟩ ⟨fun h r hr => h r (by omega) ⟨by omega, fun a ha => by omega⟩,
    fun h r _ ⟨h1, h2⟩ => ?_⟩)
  apply h r
  by_contra hne
  have hcard : (wordPres w).card = w.length := rfl
  have h3 := h2 (show Fin (wordPres w).card from ⟨r + 1, by rw [hcard]; omega⟩)
    (show r < r + 1 by omega)
  change (v s).pos ≤ r + 1 at h3
  omega

@[simp] theorem realize_q0A (m : α) : (q0A (b := b) m).Realize v ↔ Q0 w (v m).pos := by
  simp only [q0A, Formula.realize_inf, realize_letA, Formula.realize_iAlls, forall_fin1,
    Formula.realize_imp, Formula.realize_not, realize_ltA, Sum.elim_inl, Sum.elim_inr]
  rw [ws_forall (P := fun r => r < (v m).pos → ¬ w[r]? = some Sym.query)]
  unfold Q0
  have := (v m).pos_lt
  exact and_congr Iff.rfl ⟨fun h r hr => h r (by omega) hr, fun h r _ hr => h r hr⟩

@[simp] theorem realize_headTokA (h : α) :
    (headTokA (b := b) h).Realize v ↔ HeadTok w (v h).pos := by
  simp only [headTokA, Formula.realize_iExs, exists_fin1, Formula.realize_inf, realize_q0A,
    realize_numAfterA, Sum.elim_inl, Sum.elim_inr]
  rw [ws_exists (P := fun r => Q0 w r ∧ NumAfter w r (v h).pos)]
  unfold HeadTok
  exact ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, (List.getElem?_eq_some_iff.mp h.1.1).1, h⟩⟩

@[simp] theorem realize_exMarkA (m : α) :
    (exMarkA (b := b) m).Realize v ↔ ExMark w (v m).pos := by
  simp [exMarkA, ExMark]

@[simp] theorem realize_relevantA (r : α) :
    (relevantA (b := b) r).Realize v ↔ Relevant w (v r).pos := by
  simp only [relevantA, Formula.realize_iExs, exists_fin1, Formula.realize_inf,
    Formula.realize_sup, realize_exMarkA, realize_q0A, realize_relInA, Sum.elim_inl, Sum.elim_inr]
  rw [ws_exists (P := fun x => (ExMark w x ∨ Q0 w x) ∧ RelIn w x (v r).pos)]
  unfold Relevant
  refine ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, ?_, h⟩⟩
  rcases h.1 with (h1 | h1) | h1
  · exact (List.getElem?_eq_some_iff.mp h1).1
  · exact (List.getElem?_eq_some_iff.mp h1).1
  · exact (List.getElem?_eq_some_iff.mp h1.1).1

end Derived

end Spec
