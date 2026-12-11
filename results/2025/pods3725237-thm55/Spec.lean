import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Theorem 5.5 (minimization for UCRPQ(SRE)) on finite structures

The instances of `Problem` (an alphabet, a UCRPQ whose languages are simple regular
expressions, and a bound `k`) are written as finite structures over the vocabulary `Spec.L`.

The universe of the structure written for an instance is made of

* a *ruler*: positions `0, …, P - 1`, strictly linearly ordered by `posLt`;
* one element per letter of the alphabet;
* one element per disjunct (CRPQ) of the union;
* one element per atom of each disjunct;
* one element per letter occurrence in a sum factor `a₁ + ⋯ + aₘ` of an SRE.

Every number of the instance that names a letter or a variable is written in binary on the
ruler: bit `j` of the number is the position of rank `j`. The arity and the bound `k` are
written in unary, as the number of positions marked by `arityMark` and `kMark`, after
capping (see `Spec.arityCap` and `Spec.kCap`). The lists of the instance whose order
matters (output tuples, factors of an SRE) are indexed by positions of the ruler; the other
lists (disjuncts, atoms of a disjunct, letters of a sum factor) are sets of elements.

`Spec.read` reads an instance back from any finite presented structure, and `Spec.problem`
holds on a finite structure when the instance read from it is a yes-instance.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of UCRPQ(SRE) minimization instances. -/
fo_language ucrpqInst with uq where
  /-- `pos p`: `p` is a position of the ruler. -/
  pos : 1
  /-- `posLt p q`: position `p` comes strictly before position `q`. -/
  posLt : 2
  /-- `arityMark p`: `p` is one of the marked elements counting the arity. -/
  arityMark : 1
  /-- `kMark p`: `p` is one of the marked elements counting the bound `k`. -/
  kMark : 1
  /-- `letter x`: `x` is a letter of the alphabet. -/
  letter : 1
  /-- `bit x p`: the number written on `x` (a letter of the alphabet, or a letter occurrence
  in a sum factor) has bit `1` at the rank of position `p`. -/
  bit : 2
  /-- `disj d`: `d` is a disjunct (a CRPQ) of the union. -/
  disj : 1
  /-- `outHas d p`: the output tuple of disjunct `d` has an entry at the rank of `p`. -/
  outHas : 2
  /-- `outBit d p q`: the output variable at the rank of `p` in the output tuple of `d` has
  bit `1` at the rank of `q`. -/
  outBit : 3
  /-- `atomOf a d`: `a` is an atom of disjunct `d`. -/
  atomOf : 2
  /-- `srcBit a q`: the source variable of atom `a` has bit `1` at the rank of `q`. -/
  srcBit : 2
  /-- `tgtBit a q`: the target variable of atom `a` has bit `1` at the rank of `q`. -/
  tgtBit : 2
  /-- `plusAt a p`: the factor at the rank of `p` in the SRE of atom `a` is of the form `b⁺`. -/
  plusAt : 2
  /-- `plusBit a p q`: the letter `b` of the factor `b⁺` at the rank of `p` in the SRE of
  atom `a` has bit `1` at the rank of `q`. -/
  plusBit : 3
  /-- `altAt a p`: the factor at the rank of `p` in the SRE of atom `a` is a sum
  `b₁ + ⋯ + bₘ`. -/
  altAt : 2
  /-- `altOcc o a p`: `o` is a letter occurrence of the sum factor at the rank of `p` in the
  SRE of atom `a`; its letter is written on `o` by `bit`. -/
  altOcc : 3

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary of the encoded instances. -/
abbrev L : Language := Language.ucrpqInst

/-! ## Instances with the same meaning -/

/-- The conditions an SRE factor must meet to be over the alphabet `A`. -/
def FactorOver (A : Finset ℕ) : SREFactor → Prop
  | .plus a => a ∈ A
  | .alt as => as ≠ [] ∧ ∀ a ∈ as, a ∈ A

theorem sre_isOver_iff (A : Finset ℕ) (s : SRE) :
    s.IsOver A ↔ s ≠ [] ∧ ∀ f ∈ s, FactorOver A f := by
  unfold SRE.IsOver
  refine and_congr Iff.rfl (forall₂_congr fun f _ => ?_)
  cases f <;> rfl

/-- Two SRE factors with the same language and the same well-formedness: equal letters for
`a⁺`, the same set of letters for a sum. -/
def SimF : SREFactor → SREFactor → Prop
  | .plus a, .plus b => a = b
  | .alt as, .alt bs => ∀ x, x ∈ as ↔ x ∈ bs
  | _, _ => False

theorem SimF.symm {f g : SREFactor} (h : SimF f g) : SimF g f := by
  cases f <;> cases g <;> simp only [SimF] at h ⊢
  · exact h.symm
  · exact fun x => (h x).symm

theorem SimF.lang_eq {f g : SREFactor} (h : SimF f g) : f.lang = g.lang := by
  cases f <;> cases g <;> simp only [SimF] at h
  · subst h; rfl
  · ext w
    simp only [SREFactor.lang]
    exact ⟨fun ⟨a, ha, hw⟩ => ⟨a, (h a).mp ha, hw⟩, fun ⟨a, ha, hw⟩ => ⟨a, (h a).mpr ha, hw⟩⟩

theorem SimF.over_iff {A : Finset ℕ} {f g : SREFactor} (h : SimF f g) :
    FactorOver A f ↔ FactorOver A g := by
  cases f <;> cases g <;> simp only [SimF] at h
  · subst h; rfl
  · simp only [FactorOver]
    refine and_congr ?_ (forall_congr' fun a => imp_congr (h a) Iff.rfl)
    rw [← List.length_pos_iff_ne_nil, ← List.length_pos_iff_ne_nil, List.length_pos_iff_exists_mem,
      List.length_pos_iff_exists_mem]
    exact exists_congr fun a => h a

theorem forall₂_simF_symm {s t : SRE} (h : List.Forall₂ SimF s t) : List.Forall₂ SimF t s :=
  List.Forall₂.flip (h.imp fun _ _ hab => SimF.symm hab)

theorem forall₂_simF_lang {s t : SRE} (h : List.Forall₂ SimF s t) : SRE.lang s = SRE.lang t := by
  unfold SRE.lang
  congr 1
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, ih, SimF.lang_eq hab]

theorem forall₂_simF_over {A : Finset ℕ} {s t : SRE} (h : List.Forall₂ SimF s t) :
    s.IsOver A ↔ t.IsOver A := by
  rw [sre_isOver_iff, sre_isOver_iff]
  refine and_congr ?_ ?_
  · cases h <;> simp
  · induction h with
    | nil => simp
    | cons hab _ ih => simp only [List.mem_cons, forall_eq_or_imp, SimF.over_iff hab, ih]

/-- Two atoms with the same endpoints and SREs related factor by factor by `SimF`. -/
def SimA (t t' : ℕ × SRE × ℕ) : Prop :=
  t.1 = t'.1 ∧ t.2.2 = t'.2.2 ∧ List.Forall₂ SimF t.2.1 t'.2.1

theorem SimA.symm {t t' : ℕ × SRE × ℕ} (h : SimA t t') : SimA t' t :=
  ⟨h.1.symm, h.2.1.symm, forall₂_simF_symm h.2.2⟩

/-- Two CRPQs with the same output tuple and corresponding sets of atoms. -/
def SimC (γ γ' : CRPQ SRE) : Prop :=
  γ.outputs = γ'.outputs ∧ (∀ t ∈ γ.atoms, ∃ t' ∈ γ'.atoms, SimA t t') ∧
    (∀ t' ∈ γ'.atoms, ∃ t ∈ γ.atoms, SimA t t')

theorem SimC.symm {γ γ' : CRPQ SRE} (h : SimC γ γ') : SimC γ' γ :=
  ⟨h.1.symm, fun t' ht' => let ⟨t, ht, hs⟩ := h.2.2 t' ht'; ⟨t, ht, hs.symm⟩,
    fun t ht => let ⟨t', ht', hs⟩ := h.2.1 t ht; ⟨t', ht', hs.symm⟩⟩

/-- Two instances with the same alphabet, arity and bound, and corresponding sets of
disjuncts. -/
def SimI (i j : Instance) : Prop :=
  i.alphabet = j.alphabet ∧ i.k = j.k ∧ i.query.arity = j.query.arity ∧
    (∀ γ ∈ i.query.disjuncts, ∃ γ' ∈ j.query.disjuncts, SimC γ γ') ∧
    (∀ γ' ∈ j.query.disjuncts, ∃ γ ∈ i.query.disjuncts, SimC γ γ')

theorem SimI.symm {i j : Instance} (h : SimI i j) : SimI j i :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm,
    fun γ' hγ' => let ⟨γ, hγ, hs⟩ := h.2.2.2.2 γ' hγ'; ⟨γ, hγ, hs.symm⟩,
    fun γ hγ => let ⟨γ', hγ', hs⟩ := h.2.2.2.1 γ hγ; ⟨γ', hγ', hs.symm⟩⟩

theorem attach_map_congr {α β : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (g₁ : {x // x ∈ l₁} → β) (g₂ : {x // x ∈ l₂} → β)
    (hg : ∀ x h₁ h₂, g₁ ⟨x, h₁⟩ = g₂ ⟨x, h₂⟩) : l₁.attach.map g₁ = l₂.attach.map g₂ := by
  subst h
  congr 1
  funext ⟨x, hx⟩
  exact hg x hx hx

/-- Satisfaction of a CRPQ only depends on its output tuple and on the endpoints and
languages of its atoms. -/
theorem satisfies_of_corr {L₁ L₂ : Type} (l₁ : L₁ → Language ℕ) (l₂ : L₂ → Language ℕ)
    (γ₁ : CRPQ L₁) (γ₂ : CRPQ L₂) (ho : γ₁.outputs = γ₂.outputs)
    (h21 : ∀ t ∈ γ₂.atoms, ∃ s ∈ γ₁.atoms, s.1 = t.1 ∧ s.2.2 = t.2.2 ∧ l₁ s.2.1 = l₂ t.2.1)
    {N : ℕ} (E : Fin N → ℕ → Fin N → Prop) (u : List (Fin N)) :
    γ₁.Satisfies l₁ E u → γ₂.Satisfies l₂ E u := by
  rintro ⟨f, hu, hat⟩
  have hv : ∀ x, γ₂.IsVar x → γ₁.IsVar x := by
    rintro x (hx | ⟨t, ht, hx⟩)
    · exact Or.inl (ho ▸ hx)
    · obtain ⟨s, hs, h1, h2, -⟩ := h21 t ht
      refine Or.inr ⟨s, hs, ?_⟩
      rcases hx with hx | hx
      · exact Or.inl (h1.trans hx)
      · exact Or.inr (h2.trans hx)
  refine ⟨fun x => f ⟨x.1, hv x.1 x.2⟩, ?_, ?_⟩
  · rw [hu]
    exact attach_map_congr ho _ _ fun _ _ _ => rfl
  · rintro ⟨t, ht⟩ -
    obtain ⟨s, hs, h1, h2, hl⟩ := h21 t ht
    obtain ⟨w, hw, hp⟩ := hat ⟨s, hs⟩ (List.mem_attach _ _)
    refine ⟨w, hl ▸ hw, ?_⟩
    have e1 : f ⟨s.1, Or.inr ⟨s, hs, Or.inl rfl⟩⟩ =
        f ⟨t.1, hv _ (Or.inr ⟨t, ht, Or.inl rfl⟩)⟩ := congrArg f (Subtype.ext h1)
    have e2 : f ⟨s.2.2, Or.inr ⟨s, hs, Or.inr rfl⟩⟩ =
        f ⟨t.2.2, hv _ (Or.inr ⟨t, ht, Or.inr rfl⟩)⟩ := congrArg f (Subtype.ext h2)
    simp only at hp
    rw [e1, e2] at hp
    exact hp

theorem SimC.satisfies {γ γ' : CRPQ SRE} (h : SimC γ γ') {N : ℕ}
    (E : Fin N → ℕ → Fin N → Prop) (u : List (Fin N)) :
    γ.Satisfies SRE.lang E u → γ'.Satisfies SRE.lang E u :=
  satisfies_of_corr _ _ γ γ' h.1 (fun t ht =>
    let ⟨s, hs, hst⟩ := h.2.2 t ht
    ⟨s, hs, hst.1, hst.2.1, forall₂_simF_lang hst.2.2⟩) E u

theorem SimI.satisfies {i j : Instance} (h : SimI i j) {N : ℕ}
    (E : Fin N → ℕ → Fin N → Prop) (u : List (Fin N)) :
    i.query.Satisfies SRE.lang E u → j.query.Satisfies SRE.lang E u := by
  rintro ⟨γ, hγ, hs⟩
  obtain ⟨γ', hγ', hc⟩ := h.2.2.2.1 γ hγ
  exact ⟨γ', hγ', hc.satisfies E u hs⟩

theorem SimI.wellFormed {i j : Instance} (h : SimI i j) :
    i.query.WellFormed (SRE.IsOver i.alphabet) → j.query.WellFormed (SRE.IsOver j.alphabet) := by
  intro hw γ' hγ'
  obtain ⟨γ, hγ, hc⟩ := h.2.2.2.2 γ' hγ'
  obtain ⟨hl, ha⟩ := hw γ hγ
  refine ⟨hc.1 ▸ h.2.2.1 ▸ hl, fun t' ht' => ?_⟩
  obtain ⟨t, ht, hst⟩ := hc.2.2 t' ht'
  exact h.1 ▸ (forall₂_simF_over hst.2.2).mp (ha t ht)

theorem SimI.isYes {i j : Instance} (h : SimI i j) : IsYes i → IsYes j := by
  rintro ⟨hw, Δ, hΔr, hΔw, hΔk, hΔe⟩
  refine ⟨h.wellFormed hw, Δ, hΔr.trans h.2.2.1, h.1 ▸ hΔw, h.2.1 ▸ hΔk, ?_⟩
  intro N E hE u
  rw [← h.1] at hE
  exact ⟨fun hj => (hΔe N E hE u).mp (h.symm.satisfies E u hj),
    fun hd => h.satisfies E u ((hΔe N E hE u).mpr hd)⟩

theorem SimI.isYes_iff {i j : Instance} (h : SimI i j) : IsYes i ↔ IsYes j :=
  ⟨h.isYes, h.symm.isYes⟩

/-! ## Capping the arity and the bound -/

/-- An SRE factor as a regular expression: `a⁺ = a a*`, and a sum of letters. -/
def factorRE : SREFactor → RegularExpression ℕ
  | .plus a => .comp (.char a) (.star (.char a))
  | .alt as => as.foldr (fun a r => .plus (.char a) r) .zero

/-- An SRE as a regular expression: the concatenation of its factors. -/
def sreRE (s : SRE) : RegularExpression ℕ :=
  s.foldr (fun f r => .comp (factorRE f) r) .epsilon

theorem mem_char {a : ℕ} {w : List ℕ} :
    w ∈ (RegularExpression.char a).matches' ↔ w = [a] := by
  rw [RegularExpression.matches'_char]; rfl

theorem mem_kstar_char {a : ℕ} {w : List ℕ} :
    w ∈ KStar.kstar (RegularExpression.char a).matches' ↔ ∃ n, w = List.replicate n a := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.length, ?_⟩
    induction S with
    | nil => rfl
    | cons y S ih =>
      rw [mem_char.mp (hS y List.mem_cons_self), List.flatten_cons,
        ih fun z hz => hS z (List.mem_cons_of_mem _ hz)]
      rfl
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n [a], ?_, fun y hy => ?_⟩
    · induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih]; rfl
    · rw [List.eq_of_mem_replicate hy]; exact mem_char.mpr rfl

theorem factorRE_matches (f : SREFactor) : (factorRE f).matches' = f.lang := by
  cases f with
  | plus a =>
    ext w
    change w ∈ (RegularExpression.char a).matches' *
      KStar.kstar (RegularExpression.char a).matches' ↔ ∃ n, 1 ≤ n ∧ w = List.replicate n a
    rw [Language.mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨n, rfl⟩ := mem_kstar_char.mp hy
      rw [mem_char.mp hx]
      exact ⟨n + 1, by omega, by simp [List.replicate_succ]⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨[a], mem_char.mpr rfl, List.replicate m a, mem_kstar_char.mpr ⟨m, rfl⟩,
        by simp [List.replicate_succ]⟩
  | alt as =>
    ext w
    change w ∈ (factorRE (.alt as)).matches' ↔ ∃ a ∈ as, w = [a]
    induction as with
    | nil =>
      exact iff_of_false (Language.notMem_zero w) (by simp)
    | cons a as ih =>
      change w ∈ (RegularExpression.char a).matches' + (factorRE (.alt as)).matches' ↔ _
      rw [Language.mem_add, mem_char, ih]
      simp

theorem sreRE_matches (s : SRE) : (sreRE s).matches' = SRE.lang s := by
  induction s with
  | nil => rfl
  | cons f s ih =>
    change (factorRE f).matches' * (sreRE s).matches' = _
    rw [ih, factorRE_matches]
    simp [SRE.lang]

theorem reIsOver_sreRE {A : Finset ℕ} {s : SRE} (h : s.IsOver A) : reIsOver A (sreRE s) := by
  have hf := ((sre_isOver_iff A s).mp h).2
  clear h
  induction s with
  | nil => trivial
  | cons f s ih =>
    refine ⟨?_, ih fun g hg => hf g (List.mem_cons_of_mem _ hg)⟩
    have hf0 := hf f List.mem_cons_self
    cases f with
    | plus a => exact ⟨hf0, hf0⟩
    | alt as =>
      have hall := hf0.2
      clear hf0 hf ih
      induction as with
      | nil => trivial
      | cons a as ih =>
        exact ⟨hall a List.mem_cons_self, ih fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩

/-- A UCRPQ(SRE) as a UCRPQ with regular expressions. -/
def toRE (Γ : UCRPQ SRE) : UCRPQ (RegularExpression ℕ) :=
  ⟨Γ.arity, Γ.disjuncts.map fun γ => ⟨γ.outputs, γ.atoms.map fun t => (t.1, sreRE t.2.1, t.2.2)⟩⟩

theorem isYes_of_wf {i : Instance} (hw : i.query.WellFormed (SRE.IsOver i.alphabet))
    (hk : ∀ γ ∈ i.query.disjuncts, γ.atoms.length ≤ i.k) : IsYes i := by
  refine ⟨hw, toRE i.query, rfl, ?_, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hδ
    obtain ⟨hl, ha⟩ := hw γ hγ
    refine ⟨hl, fun t ht => ?_⟩
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact reIsOver_sreRE (ha t0 ht0)
  · intro δ hδ
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hδ
    simpa using hk γ hγ
  · intro N E _ u
    constructor
    · rintro ⟨γ, hγ, hs⟩
      refine ⟨_, List.mem_map_of_mem hγ, satisfies_of_corr _ _ γ
        ⟨γ.outputs, γ.atoms.map fun t => (t.1, sreRE t.2.1, t.2.2)⟩ rfl ?_ E u hs⟩
      intro t ht
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
      exact ⟨t0, ht0, rfl, rfl, (sreRE_matches _).symm⟩
    · rintro ⟨δ, hδ, hs⟩
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hδ
      refine ⟨γ, hγ, satisfies_of_corr _ _
        ⟨γ.outputs, γ.atoms.map fun t => (t.1, sreRE t.2.1, t.2.2)⟩ γ rfl ?_ E u hs⟩
      intro t ht
      exact ⟨(t.1, sreRE t.2.1, t.2.2), List.mem_map_of_mem ht, rfl, rfl, sreRE_matches _⟩

/-- Total length of the output tuples of the disjuncts. -/
def outTotal (i : Instance) : ℕ := (i.query.disjuncts.map fun γ => γ.outputs.length).sum

/-- Total number of atoms of the disjuncts. -/
def atomTotal (i : Instance) : ℕ := (i.query.disjuncts.map fun γ => γ.atoms.length).sum

/-- The arity, capped at one more than the total length of the output tuples. -/
def arityCap (i : Instance) : ℕ := min i.query.arity (outTotal i + 1)

/-- The bound `k`, capped at the total number of atoms. -/
def kCap (i : Instance) : ℕ := min i.k (atomTotal i)

/-- The instance with its arity and its bound capped. -/
def capped (i : Instance) : Instance := ⟨i.alphabet, ⟨arityCap i, i.query.disjuncts⟩, kCap i⟩

theorem isYes_nil' (A : Finset ℕ) (r k : ℕ) : IsYes ⟨A, ⟨r, []⟩, k⟩ :=
  isYes_of_wf (fun _ h => by simp at h) (fun _ h => by simp at h)

theorem le_sum_map {α : Type} {l : List α} (g : α → ℕ) {x : α} (h : x ∈ l) :
    g x ≤ (l.map g).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem isYes_kcap (A : Finset ℕ) (r : ℕ) (ds : List (CRPQ SRE)) (k : ℕ) :
    IsYes ⟨A, ⟨r, ds⟩, min k (ds.map fun γ => γ.atoms.length).sum⟩ ↔ IsYes ⟨A, ⟨r, ds⟩, k⟩ := by
  rcases le_total k (ds.map fun γ => γ.atoms.length).sum with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    constructor <;> intro hy <;> refine isYes_of_wf hy.1 fun γ hγ => ?_
    · exact (le_sum_map (fun γ : CRPQ SRE => γ.atoms.length) hγ).trans h
    · exact le_sum_map (fun γ : CRPQ SRE => γ.atoms.length) hγ

theorem isYes_aritycap (A : Finset ℕ) (r : ℕ) (ds : List (CRPQ SRE)) (k : ℕ) :
    IsYes ⟨A, ⟨min r ((ds.map fun γ => γ.outputs.length).sum + 1), ds⟩, k⟩ ↔
      IsYes ⟨A, ⟨r, ds⟩, k⟩ := by
  by_cases hr : r ≤ (ds.map fun γ => γ.outputs.length).sum + 1
  · rw [min_eq_left hr]
  rw [min_eq_right (by omega)]
  rcases ds with _ | ⟨γ, ds'⟩
  · exact iff_of_true (isYes_nil' _ _ _) (isYes_nil' _ _ _)
  · have hγ := le_sum_map (fun γ : CRPQ SRE => γ.outputs.length) (List.mem_cons_self (a := γ) (l := ds'))
    refine iff_of_false (fun hy => ?_) (fun hy => ?_)
    · have := (hy.1 γ List.mem_cons_self).1
      simp only at this hγ
      omega
    · have := (hy.1 γ List.mem_cons_self).1
      simp only at this hγ hr
      omega

theorem isYes_capped (i : Instance) : IsYes (capped i) ↔ IsYes i := by
  obtain ⟨A, ⟨r, ds⟩, k⟩ := i
  exact (isYes_kcap A _ ds k).trans (isYes_aritycap A r ds k)

/-! ## Reading an instance off a finite structure

The reader works on any finite type `M` with decidable equality, given the relations as
Boolean functions `rel` and a list `enum` of the elements (used to list disjuncts, atoms and
letter occurrences). -/

section Read

variable {M : Type} [Fintype M] [DecidableEq M]
  (rel : ∀ {n : ℕ}, L.Relations n → (Fin n → M) → Bool) (enum : List M)

/-- A unary relation, read off `rel`. -/
def r1 (R : L.Relations 1) (x : M) : Bool := rel R ![x]

/-- A binary relation, read off `rel`. -/
def r2 (R : L.Relations 2) (x y : M) : Bool := rel R ![x, y]

/-- A ternary relation, read off `rel`. -/
def r3 (R : L.Relations 3) (x y z : M) : Bool := rel R ![x, y, z]

/-- The number of positions. -/
def rP : ℕ := (Finset.univ.filter fun x => r1 rel uqPos x).card

/-- The rank of an element: the number of positions strictly before it. -/
def rRank (x : M) : ℕ :=
  (Finset.univ.filter fun y => r1 rel uqPos y && r2 rel uqPosLt y x).card

/-- `x` is a position of rank `j`. -/
def rAt (j : ℕ) (x : M) : Bool := r1 rel uqPos x && rRank rel x == j

/-- The number whose bit `j` (for `j` below the number of positions) is `1` exactly when
`b` holds at some position of rank `j`. -/
def rName (b : M → Bool) : ℕ :=
  ∑ j ∈ Finset.range (rP rel), if ∃ p, rAt rel j p = true ∧ b p = true then 2 ^ j else 0

/-- The output tuple of a disjunct `d`: for each rank `j` at which `d` has an output entry,
the variable written at that entry. -/
def rOutputs (d : M) : List ℕ :=
  (List.range (rP rel)).filterMap fun j =>
    if ∃ p, rAt rel j p = true ∧ r2 rel uqOutHas d p = true then
      some (rName rel fun q => decide (∃ p, rAt rel j p = true ∧ r3 rel uqOutBit d p q = true))
    else none

/-- The factor at rank `j` of the SRE of atom `a`, if any: `b⁺` if `plusAt` holds there,
otherwise a sum of the letters of the occurrences attached there if `altAt` holds. -/
def rFactor (a : M) (j : ℕ) : Option SREFactor :=
  if ∃ p, rAt rel j p = true ∧ r2 rel uqPlusAt a p = true then
    some (.plus (rName rel fun q =>
      decide (∃ p, rAt rel j p = true ∧ r3 rel uqPlusBit a p q = true)))
  else if ∃ p, rAt rel j p = true ∧ r2 rel uqAltAt a p = true then
    some (.alt ((enum.filter fun o =>
      decide (∃ p, rAt rel j p = true ∧ r3 rel uqAltOcc o a p = true)).map
        fun o => rName rel (r2 rel uqBit o)))
  else none

/-- The SRE of an atom: its factors, by increasing rank. -/
def rSRE (a : M) : SRE := (List.range (rP rel)).filterMap (rFactor rel enum a)

/-- An atom: its source variable, its SRE and its target variable. -/
def rAtom (a : M) : ℕ × SRE × ℕ :=
  (rName rel (r2 rel uqSrcBit a), rSRE rel enum a, rName rel (r2 rel uqTgtBit a))

/-- A disjunct: its output tuple and its atoms. -/
def rCRPQ (d : M) : CRPQ SRE :=
  ⟨rOutputs rel d, (enum.filter fun a => r2 rel uqAtomOf a d).map (rAtom rel enum)⟩

/-- The instance read off a finite structure: the alphabet is the set of numbers written on
the letters, the arity and the bound are the numbers of elements marked by `arityMark` and
`kMark`, and the disjuncts are read off the elements marked by `disj`. -/
def readOn : Instance where
  alphabet := (Finset.univ.filter fun x => r1 rel uqLetter x).image fun x => rName rel (r2 rel uqBit x)
  query :=
    { arity := (Finset.univ.filter fun x => r1 rel uqArityMark x).card
      disjuncts := (enum.filter fun d => r1 rel uqDisj d).map (rCRPQ rel enum) }
  k := (Finset.univ.filter fun x => r1 rel uqKMark x).card

end Read

/-- The instance read off a presented finite structure (the decoder). -/
def read (S : FinPresentation L) : Instance :=
  readOn (M := Fin S.card) S.relBool (List.finRange S.card)

/-! ### Invariance of the reader -/

theorem card_filter_inv {M M' : Type} [Fintype M] [Fintype M'] (π : M ≃ M') (p : M → Bool)
    (p' : M' → Bool) (h : ∀ x, p' (π x) = p x) :
    (Finset.univ.filter fun x => p' x).card = (Finset.univ.filter fun x => p x).card :=
  (Finset.card_equiv π fun x => by simp [h]).symm

theorem exists_inv {M M' : Type} (π : M ≃ M') (Q : M → Prop) (Q' : M' → Prop)
    (h : ∀ x, Q' (π x) ↔ Q x) : (∃ x, Q' x) ↔ ∃ x, Q x :=
  ⟨fun ⟨x', hx⟩ => ⟨π.symm x', (h _).mp (by simpa using hx)⟩, fun ⟨x, hx⟩ => ⟨π x, (h x).mpr hx⟩⟩

theorem mem_filter_map {M α : Type} {l : List M} (hl : ∀ x, x ∈ l) (q : M → Bool) (g : M → α)
    (y : α) : y ∈ (l.filter q).map g ↔ ∃ x, q x = true ∧ g x = y := by
  simp [hl]

theorem forall₂_filterMap {α β : Type} (R : α → β → Prop) (f : ℕ → Option α) (g : ℕ → Option β)
    (l : List ℕ) (h : ∀ j ∈ l, Option.Rel R (f j) (g j)) :
    List.Forall₂ R (l.filterMap f) (l.filterMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons j l ih =>
    have ih' := ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj')
    rw [List.filterMap_cons, List.filterMap_cons]
    have hj := h j List.mem_cons_self
    cases hf : f j <;> cases hg : g j <;> rw [hf, hg] at hj <;> cases hj
    · exact ih'
    · exact List.Forall₂.cons ‹_› ih'


section Invariance

set_option linter.unusedSectionVars false

variable {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M']
  {rel : ∀ {n : ℕ}, L.Relations n → (Fin n → M) → Bool} {enum : List M}
  {rel' : ∀ {n : ℕ}, L.Relations n → (Fin n → M') → Bool} {enum' : List M'}
  (π : M ≃ M') (hrel : ∀ (n : ℕ) (R : L.Relations n) (x : Fin n → M), rel' R (π ∘ x) = rel R x)
  (henum : ∀ x, x ∈ enum) (henum' : ∀ x, x ∈ enum')
include hrel

theorem r1_inv (R : L.Relations 1) (x : M) : r1 rel' R (π x) = r1 rel R x := by
  show rel' R ![π x] = rel R ![x]
  rw [← hrel]; congr 1; ext i; fin_cases i; rfl

theorem r2_inv (R : L.Relations 2) (x y : M) : r2 rel' R (π x) (π y) = r2 rel R x y := by
  show rel' R ![π x, π y] = rel R ![x, y]
  rw [← hrel]; congr 1; ext i; fin_cases i <;> rfl

theorem r3_inv (R : L.Relations 3) (x y z : M) :
    r3 rel' R (π x) (π y) (π z) = r3 rel R x y z := by
  show rel' R ![π x, π y, π z] = rel R ![x, y, z]
  rw [← hrel]; congr 1; ext i; fin_cases i <;> rfl


theorem rP_inv : rP rel' = rP rel :=
  card_filter_inv π _ _ fun x => r1_inv π hrel _ x

theorem rRank_inv (x : M) : rRank rel' (π x) = rRank rel x :=
  card_filter_inv π _ _ fun y => by rw [r1_inv π hrel, r2_inv π hrel]

theorem rAt_inv (j : ℕ) (x : M) : rAt rel' j (π x) = rAt rel j x := by
  unfold rAt; rw [r1_inv π hrel, rRank_inv π hrel]

theorem exAt_inv (j : ℕ) (b : M → Bool) (b' : M' → Bool) (hb : ∀ x, b' (π x) = b x) :
    (∃ p, rAt rel' j p = true ∧ b' p = true) ↔ ∃ p, rAt rel j p = true ∧ b p = true :=
  exists_inv π _ _ fun x => by rw [rAt_inv π hrel, hb]

theorem rName_inv (b : M → Bool) (b' : M' → Bool) (hb : ∀ x, b' (π x) = b x) :
    rName rel' b' = rName rel b := by
  unfold rName
  rw [rP_inv π hrel]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [exAt_inv π hrel j b b' hb]


theorem rOutputs_inv (d : M) : rOutputs rel' (π d) = rOutputs rel d := by
  unfold rOutputs
  rw [rP_inv π hrel]
  congr 1
  funext j
  have h1 := exAt_inv π hrel j _ _ fun x => r2_inv π hrel uqOutHas d x
  have h2 : (rName rel' fun q => decide (∃ p, rAt rel' j p = true ∧ r3 rel' uqOutBit (π d) p q = true)) =
      rName rel fun q => decide (∃ p, rAt rel j p = true ∧ r3 rel uqOutBit d p q = true) :=
    rName_inv π hrel _ _ fun q => by
      simp only [decide_eq_decide]
      exact exAt_inv π hrel j _ _ fun p => r3_inv π hrel uqOutBit d p q
  rw [h2]
  split_ifs with ha hb hb <;> first | rfl | exact absurd (h1.mp ha) hb | exact absurd (h1.mpr hb) ha

include henum henum' in
theorem rSRE_inv (a : M) : List.Forall₂ SimF (rSRE rel enum a) (rSRE rel' enum' (π a)) := by
  unfold rSRE
  rw [rP_inv π hrel]
  refine forall₂_filterMap _ _ _ _ fun j _ => ?_
  unfold rFactor
  have h1 := exAt_inv π hrel j _ _ fun x => r2_inv π hrel uqPlusAt a x
  have h2 := exAt_inv π hrel j _ _ fun x => r2_inv π hrel uqAltAt a x
  by_cases ha : ∃ p, rAt rel j p = true ∧ r2 rel uqPlusAt a p = true
  · rw [ite_eq_left ha, ite_eq_left (h1.mpr ha)]
    refine Option.Rel.some ?_
    simp only [SimF]
    exact (rName_inv π hrel _ _ fun q => by
      simp only [decide_eq_decide]
      exact exAt_inv π hrel j _ _ fun p => r3_inv π hrel uqPlusBit a p q).symm
  rw [ite_eq_right ha, ite_eq_right fun h => ha (h1.mp h)]
  by_cases hb : ∃ p, rAt rel j p = true ∧ r2 rel uqAltAt a p = true
  · rw [ite_eq_left hb, ite_eq_left (h2.mpr hb)]
    refine Option.Rel.some ?_
    simp only [SimF]
    intro y
    rw [mem_filter_map henum, mem_filter_map henum']
    refine (exists_inv π _ _ fun o => ?_).symm
    simp only [decide_eq_true_eq]
    rw [rName_inv π hrel _ _ fun p => r2_inv π hrel uqBit o p]
    exact and_congr (exAt_inv π hrel j _ _ fun p => r3_inv π hrel uqAltOcc o a p) Iff.rfl
  rw [ite_eq_right hb, ite_eq_right fun h => hb (h2.mp h)]
  exact Option.Rel.none

include henum henum' in
theorem rAtom_inv (a : M) : SimA (rAtom rel enum a) (rAtom rel' enum' (π a)) :=
  ⟨(rName_inv π hrel _ _ fun q => r2_inv π hrel uqSrcBit a q).symm,
    (rName_inv π hrel _ _ fun q => r2_inv π hrel uqTgtBit a q).symm, rSRE_inv π hrel henum henum' a⟩

include henum henum' in
theorem rCRPQ_inv (d : M) : SimC (rCRPQ rel enum d) (rCRPQ rel' enum' (π d)) := by
  refine ⟨(rOutputs_inv π hrel d).symm, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := (mem_filter_map henum _ _ t).mp ht
    refine ⟨_, (mem_filter_map henum' _ _ _).mpr ⟨π a, ?_, rfl⟩, rAtom_inv π hrel henum henum' a⟩
    rw [r2_inv π hrel]; exact ha
  · intro t' ht'
    obtain ⟨a', ha', rfl⟩ := (mem_filter_map henum' _ _ t').mp ht'
    refine ⟨_, (mem_filter_map henum _ _ _).mpr ⟨π.symm a', ?_, rfl⟩, ?_⟩
    · rw [← r2_inv π hrel]; simpa using ha'
    · simpa using rAtom_inv π hrel henum henum' (π.symm a')

include henum henum' in
theorem readOn_inv : SimI (readOn rel enum) (readOn rel' enum') := by
  refine ⟨?_, card_filter_inv π _ _ (fun x => r1_inv π hrel _ x) |>.symm,
    card_filter_inv π _ _ (fun x => r1_inv π hrel _ x) |>.symm, ?_, ?_⟩
  · ext y
    simp only [readOn, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine (exists_inv π _ _ fun x => ?_).symm
    rw [r1_inv π hrel, rName_inv π hrel _ _ fun p => r2_inv π hrel uqBit x p]
  · intro γ hγ
    obtain ⟨d, hd, rfl⟩ := (mem_filter_map henum _ _ γ).mp hγ
    refine ⟨_, (mem_filter_map henum' _ _ _).mpr ⟨π d, ?_, rfl⟩, rCRPQ_inv π hrel henum henum' d⟩
    rw [r1_inv π hrel]; exact hd
  · intro γ' hγ'
    obtain ⟨d', hd', rfl⟩ := (mem_filter_map henum' _ _ γ').mp hγ'
    refine ⟨_, (mem_filter_map henum _ _ _).mpr ⟨π.symm d', ?_, rfl⟩, ?_⟩
    · rw [← r1_inv π hrel]; simpa using hd'
    · simpa using rCRPQ_inv π hrel henum henum' (π.symm d')

end Invariance

/-! ## The encoding -/

/-- The atoms of an instance, indexed by their disjunct and their place in it. -/
abbrev AIdx (i : Instance) : Type :=
  Σ d : Fin i.query.disjuncts.length, Fin i.query.disjuncts[d].atoms.length

/-- The atom with a given index. -/
def atomAt (i : Instance) (x : AIdx i) : ℕ × SRE × ℕ := i.query.disjuncts[x.1].atoms[x.2]

/-- The letters of a sum factor (none for a factor `a⁺`). -/
def altLetters : SREFactor → List ℕ
  | .plus _ => []
  | .alt as => as

/-- The letter occurrences in the sum factors of the SREs of an instance, indexed by their
atom, their factor and their place in the factor. -/
abbrev OIdx (i : Instance) : Type :=
  Σ x : AIdx i, Σ f : Fin (atomAt i x).2.1.length, Fin (altLetters (atomAt i x).2.1[f]).length

/-- The letter of a letter occurrence. -/
def occLetter (i : Instance) (o : OIdx i) : ℕ := (altLetters (atomAt i o.1).2.1[o.2.1])[o.2.2]

/-- The largest element of a list of numbers (`0` for the empty list). -/
def lmax (l : List ℕ) : ℕ := l.foldr max 0

theorem le_lmax {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ lmax l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [lmax, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem lmax_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) : lmax l ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    simp only [lmax, List.foldr_cons] at ih ⊢
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The length of ruler needed by an SRE factor: the binary length of its letters. -/
def factorNeed : SREFactor → ℕ
  | .plus a => bits a
  | .alt as => lmax (as.map bits)

/-- The length of ruler needed by an atom: the binary length of its variables and letters,
and the number of factors of its SRE. -/
def atomNeed (t : ℕ × SRE × ℕ) : ℕ :=
  max (max (bits t.1) (bits t.2.2)) (max t.2.1.length (lmax (t.2.1.map factorNeed)))

/-- The length of ruler needed by a CRPQ: the length of its output tuple, the binary length
of its output variables, and what its atoms need. -/
def crpqNeed (γ : CRPQ SRE) : ℕ :=
  max γ.outputs.length (max (lmax (γ.outputs.map bits)) (lmax (γ.atoms.map atomNeed)))

/-- The number of positions of the ruler: enough for the capped arity and bound, for every
output tuple and every SRE, and for the binary representation of every number of the
instance. -/
def rulerLen (i : Instance) : ℕ :=
  max (max (max (arityCap i) (kCap i)) (max (bits i.query.arity) (bits i.k)))
    (max (i.alphabet.sup bits) (lmax (i.query.disjuncts.map crpqNeed)))

/-- The universe of the encoding of an instance: the positions of the ruler, the letters of
the alphabet, the disjuncts, the atoms, and the letter occurrences in sum factors. -/
abbrev U (i : Instance) : Type :=
  Fin (rulerLen i) ⊕ {a // a ∈ i.alphabet} ⊕ Fin i.query.disjuncts.length ⊕ AIdx i ⊕ OIdx i

set_option synthInstance.maxSize 1024 in
instance instDecidableEqU (i : Instance) : DecidableEq (U i) := inferInstance

set_option synthInstance.maxSize 1024 in
instance instFintypeU (i : Instance) : Fintype (U i) := inferInstance

section Encoder

variable (i : Instance)

/-- `pos`: the positions of the ruler. -/
def ePos : U i → Bool
  | .inl _ => true
  | _ => false

/-- `posLt`: the order of the ruler. -/
def ePosLt : U i → U i → Bool
  | .inl j, .inl j' => decide (j < j')
  | _, _ => false

/-- `arityMark`: the positions below the capped arity. -/
def eArity : U i → Bool
  | .inl j => decide (j.1 < arityCap i)
  | _ => false

/-- `kMark`: the positions below the capped bound. -/
def eK : U i → Bool
  | .inl j => decide (j.1 < kCap i)
  | _ => false

/-- `letter`: the letters of the alphabet. -/
def eLetter : U i → Bool
  | .inr (.inl _) => true
  | _ => false

/-- `bit`: the binary representation of the letter of an alphabet element or of a letter
occurrence. -/
def eBit : U i → U i → Bool
  | .inr (.inl a), .inl j => a.1.testBit j
  | .inr (.inr (.inr (.inr o))), .inl j => (occLetter i o).testBit j
  | _, _ => false

/-- `disj`: the disjuncts. -/
def eDisj : U i → Bool
  | .inr (.inr (.inl _)) => true
  | _ => false

/-- `outHas`: the positions of the entries of each output tuple. -/
def eOutHas : U i → U i → Bool
  | .inr (.inr (.inl d)), .inl j => decide (j.1 < i.query.disjuncts[d].outputs.length)
  | _, _ => false

/-- `outBit`: the binary representation of the entries of each output tuple. -/
def eOutBit : U i → U i → U i → Bool
  | .inr (.inr (.inl d)), .inl j, .inl j' =>
    (i.query.disjuncts[d].outputs[j.1]?).any fun v => v.testBit j'
  | _, _, _ => false

/-- `atomOf`: the atoms of each disjunct. -/
def eAtomOf : U i → U i → Bool
  | .inr (.inr (.inr (.inl x))), .inr (.inr (.inl d)) => decide (x.1 = d)
  | _, _ => false

/-- `srcBit`: the binary representation of the source variable of each atom. -/
def eSrcBit : U i → U i → Bool
  | .inr (.inr (.inr (.inl x))), .inl j => (atomAt i x).1.testBit j
  | _, _ => false

/-- `tgtBit`: the binary representation of the target variable of each atom. -/
def eTgtBit : U i → U i → Bool
  | .inr (.inr (.inr (.inl x))), .inl j => (atomAt i x).2.2.testBit j
  | _, _ => false

/-- `plusAt`: the positions of the factors `b⁺` of the SRE of each atom. -/
def ePlusAt : U i → U i → Bool
  | .inr (.inr (.inr (.inl x))), .inl j =>
    match (atomAt i x).2.1[j.1]? with
    | some (.plus _) => true
    | _ => false
  | _, _ => false

/-- `plusBit`: the binary representation of the letter of each factor `b⁺`. -/
def ePlusBit : U i → U i → U i → Bool
  | .inr (.inr (.inr (.inl x))), .inl j, .inl j' =>
    match (atomAt i x).2.1[j.1]? with
    | some (.plus b) => b.testBit j'
    | _ => false
  | _, _, _ => false

/-- `altAt`: the positions of the sum factors of the SRE of each atom. -/
def eAltAt : U i → U i → Bool
  | .inr (.inr (.inr (.inl x))), .inl j =>
    match (atomAt i x).2.1[j.1]? with
    | some (.alt _) => true
    | _ => false
  | _, _ => false

/-- `altOcc`: each letter occurrence, attached to its atom and the position of its factor. -/
def eAltOcc : U i → U i → U i → Bool
  | .inr (.inr (.inr (.inr o))), .inr (.inr (.inr (.inl x))), .inl j =>
    decide (o.1 = x ∧ o.2.1.1 = j.1)
  | _, _, _ => false

/-- The encoder: the relations of the structure encoding an instance. -/
def encRel : ∀ {n : ℕ}, L.Relations n → (Fin n → U i) → Bool
  | _, .pos, x => ePos i (x 0)
  | _, .posLt, x => ePosLt i (x 0) (x 1)
  | _, .arityMark, x => eArity i (x 0)
  | _, .kMark, x => eK i (x 0)
  | _, .letter, x => eLetter i (x 0)
  | _, .bit, x => eBit i (x 0) (x 1)
  | _, .disj, x => eDisj i (x 0)
  | _, .outHas, x => eOutHas i (x 0) (x 1)
  | _, .outBit, x => eOutBit i (x 0) (x 1) (x 2)
  | _, .atomOf, x => eAtomOf i (x 0) (x 1)
  | _, .srcBit, x => eSrcBit i (x 0) (x 1)
  | _, .tgtBit, x => eTgtBit i (x 0) (x 1)
  | _, .plusAt, x => ePlusAt i (x 0) (x 1)
  | _, .plusBit, x => ePlusBit i (x 0) (x 1) (x 2)
  | _, .altAt, x => eAltAt i (x 0) (x 1)
  | _, .altOcc, x => eAltOcc i (x 0) (x 1) (x 2)

end Encoder

/-! ### Reading an encoded instance back -/

theorem sum_testBit : ∀ (P n : ℕ), n < 2 ^ P →
    ∑ j ∈ Finset.range P, (if n.testBit j = true then 2 ^ j else 0) = n
  | 0, n, h => by simp at h; simp [h]
  | P + 1, n, h => by
    rw [Finset.sum_range_succ']
    have ih := sum_testBit P (n / 2) (by rw [pow_succ] at h; omega)
    have h2 : ∀ j, (if n.testBit (j + 1) = true then 2 ^ (j + 1) else 0) =
        (if (n / 2).testBit j = true then 2 ^ j else 0) * 2 := by
      intro j; rw [Nat.testBit_add_one]; split_ifs <;> simp [pow_succ]
    simp only [h2, ← Finset.sum_mul, ih, Nat.testBit_zero, pow_zero]
    split_ifs with hb <;> simp at hb <;> omega

theorem card_fin_lt (P c : ℕ) (h : c ≤ P) :
    (Finset.univ.filter fun j : Fin P => j.1 < c).card = c := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun j : Fin P => j.1 < c).map Fin.valEmbedding = Finset.range c := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hn; exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [this, Finset.card_range]

theorem filterMap_range_getElem {α : Type} (l : List α) (P : ℕ) (h : l.length ≤ P) :
    (List.range P).filterMap (fun j => l[j]?) = l := by
  induction l generalizing P with
  | nil => simp
  | cons a l ih =>
    obtain ⟨P, rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by simp at h; omega⟩
    rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero]
    congr 1
    exact ih P (by simp at h; omega)

theorem forall₂_filterMap_range {α β : Type} (R : α → β → Prop) (f : ℕ → Option α) (l : List β)
    (P : ℕ) (hl : l.length ≤ P) (h : ∀ j < P, Option.Rel R (f j) l[j]?) :
    List.Forall₂ R ((List.range P).filterMap f) l := by
  have := forall₂_filterMap R f (fun j => l[j]?) (List.range P)
    fun j hj => h j (List.mem_range.mp hj)
  rwa [filterMap_range_getElem l P hl] at this

section EncRead

variable (i : Instance)

theorem rulerLen_ge_crpq {γ : CRPQ SRE} (h : γ ∈ i.query.disjuncts) : crpqNeed γ ≤ rulerLen i :=
  (le_lmax (List.mem_map_of_mem h)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem rulerLen_ge_alpha {a : ℕ} (h : a ∈ i.alphabet) : bits a ≤ rulerLen i :=
  (Finset.le_sup (f := bits) h).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem rulerLen_ge_arity : arityCap i ≤ rulerLen i :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem rulerLen_ge_k : kCap i ≤ rulerLen i :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem rulerLen_ge_atom (x : AIdx i) : atomNeed (atomAt i x) ≤ rulerLen i :=
  (le_lmax (List.mem_map_of_mem (List.getElem_mem x.2.2))).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      (rulerLen_ge_crpq i (List.getElem_mem x.1.2))))

theorem atomNeed_ge_factor {t : ℕ × SRE × ℕ} {f : SREFactor} (h : f ∈ t.2.1) :
    factorNeed f ≤ atomNeed t :=
  (le_lmax (List.mem_map_of_mem h)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem factorNeed_ge {f : SREFactor} {a : ℕ} (h : a ∈ altLetters f) : bits a ≤ factorNeed f := by
  cases f with
  | plus b => simp [altLetters] at h
  | alt as => exact le_lmax (List.mem_map_of_mem h)

theorem r1_pos_enc (x : U i) : r1 (encRel i) uqPos x = ePos i x := rfl

theorem rP_enc : rP (encRel i) = rulerLen i := by
  unfold rP
  have : (Finset.univ.filter fun x : U i => r1 (encRel i) uqPos x) =
      Finset.univ.map Function.Embedding.inl := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    cases x <;> simp [r1_pos_enc, ePos]
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem rRank_enc (j : Fin (rulerLen i)) : rRank (encRel i) (.inl j) = j.1 := by
  unfold rRank
  have : (Finset.univ.filter fun y : U i => r1 (encRel i) uqPos y &&
      r2 (encRel i) uqPosLt y (.inl j)) =
      (Finset.univ.filter fun j' : Fin (rulerLen i) => j'.1 < j.1).map Function.Embedding.inl := by
    ext y
    cases y with
    | inl j' =>
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Function.Embedding.inl_apply,
        Sum.inl.injEq, exists_eq_right]
      show decide (j' < j) = true ↔ j'.1 < j.1
      rw [decide_eq_true_iff]; rfl
    | inr y =>
      rw [Finset.mem_filter, Finset.mem_map]
      simp [r1_pos_enc, ePos]
  rw [this, Finset.card_map, card_fin_lt _ _ j.2.le]

theorem rAt_enc (jj : ℕ) (x : U i) :
    rAt (encRel i) jj x = true ↔ ∃ j : Fin (rulerLen i), x = .inl j ∧ j.1 = jj := by
  cases x with
  | inl j => simp [rAt, r1_pos_enc, ePos, rRank_enc]
  | inr y => simp [rAt, r1_pos_enc, ePos]

theorem exAt_enc (jj : ℕ) (b : U i → Bool) :
    (∃ p, rAt (encRel i) jj p = true ∧ b p = true) ↔
      ∃ h : jj < rulerLen i, b (.inl ⟨jj, h⟩) = true := by
  constructor
  · rintro ⟨p, hp, hb⟩
    obtain ⟨j, rfl, rfl⟩ := (rAt_enc i _ p).mp hp
    exact ⟨j.2, hb⟩
  · rintro ⟨h, hb⟩
    exact ⟨_, (rAt_enc i _ _).mpr ⟨_, rfl, rfl⟩, hb⟩

theorem rName_enc (b : U i → Bool) (n : ℕ)
    (hb : ∀ j : Fin (rulerLen i), b (.inl j) = n.testBit j) (hn : bits n ≤ rulerLen i) :
    rName (encRel i) b = n := by
  unfold rName
  rw [rP_enc]
  have hlt : n < 2 ^ rulerLen i :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self one_lt_two n) (Nat.pow_le_pow_right two_pos hn)
  conv_rhs => rw [← sum_testBit (rulerLen i) n hlt]
  refine Finset.sum_congr rfl fun jj hjj => ?_
  have hjj' := Finset.mem_range.mp hjj
  refine if_congr ((exAt_enc i jj b).trans ⟨fun ⟨h, h'⟩ => ?_, fun h' => ⟨hjj', ?_⟩⟩) rfl rfl
  · rwa [hb] at h'
  · rw [hb]; exact h'

theorem rOutputs_enc (d : Fin i.query.disjuncts.length) :
    rOutputs (encRel i) (.inr (.inr (.inl d))) = i.query.disjuncts[d].outputs := by
  have hγ := rulerLen_ge_crpq i (List.getElem_mem d.2)
  have hlen : i.query.disjuncts[d].outputs.length ≤ rulerLen i := (le_max_left _ _).trans hγ
  unfold rOutputs
  rw [rP_enc]
  conv_rhs => rw [← filterMap_range_getElem _ _ hlen]
  refine List.filterMap_congr fun jj hjj => ?_
  have hjj' := List.mem_range.mp hjj
  have hc : (∃ p, rAt (encRel i) jj p = true ∧ r2 (encRel i) uqOutHas (.inr (.inr (.inl d))) p = true) ↔
      jj < i.query.disjuncts[d].outputs.length := by
    rw [exAt_enc]
    exact ⟨fun ⟨_, h⟩ => of_decide_eq_true h, fun h => ⟨hjj', decide_eq_true h⟩⟩
  by_cases hl : jj < i.query.disjuncts[d].outputs.length
  · rw [ite_eq_left (hc.mpr hl), List.getElem?_eq_getElem hl]
    congr 1
    refine rName_enc i _ _ (fun j' => ?_) ?_
    · have : (∃ p, rAt (encRel i) jj p = true ∧
          r3 (encRel i) uqOutBit (.inr (.inr (.inl d))) p (.inl j') = true) ↔
          (i.query.disjuncts[d].outputs[jj]).testBit j' = true := by
        rw [exAt_enc]
        refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hjj', ?_⟩⟩
        · change ((i.query.disjuncts[d].outputs[jj]?).any fun v => v.testBit j') = true at h
          rwa [List.getElem?_eq_getElem hl] at h
        · change ((i.query.disjuncts[d].outputs[jj]?).any fun v => v.testBit j') = true
          rwa [List.getElem?_eq_getElem hl]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
    · exact (le_lmax (List.mem_map_of_mem (List.getElem_mem hl))).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans hγ))
  · rw [ite_eq_right fun h => hl (hc.mp h), List.getElem?_eq_none (by omega)]

theorem occLetter_bits (o : OIdx i) : bits (occLetter i o) ≤ rulerLen i :=
  (factorNeed_ge (List.getElem_mem _)).trans
    ((atomNeed_ge_factor (List.getElem_mem _)).trans (rulerLen_ge_atom i o.1))

theorem rSRE_enc {enum : List (U i)} (henum : ∀ x, x ∈ enum) (x : AIdx i) :
    List.Forall₂ SimF (rSRE (encRel i) enum (.inr (.inr (.inr (.inl x))))) (atomAt i x).2.1 := by
  have hA := rulerLen_ge_atom i x
  have hlen : (atomAt i x).2.1.length ≤ rulerLen i :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  unfold rSRE
  rw [rP_enc]
  refine forall₂_filterMap_range _ _ _ _ hlen fun jj hjj => ?_
  unfold rFactor
  have hplus : (∃ p, rAt (encRel i) jj p = true ∧
      r2 (encRel i) uqPlusAt (.inr (.inr (.inr (.inl x)))) p = true) ↔
      (match (atomAt i x).2.1[jj]? with
        | some (.plus _) => true
        | _ => false) = true := by
    rw [exAt_enc]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hjj, h⟩⟩
  have halt : (∃ p, rAt (encRel i) jj p = true ∧
      r2 (encRel i) uqAltAt (.inr (.inr (.inr (.inl x)))) p = true) ↔
      (match (atomAt i x).2.1[jj]? with
        | some (.alt _) => true
        | _ => false) = true := by
    rw [exAt_enc]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hjj, h⟩⟩
  rcases hs : (atomAt i x).2.1[jj]? with _ | f
  · rw [hs] at hplus halt
    rw [ite_eq_right fun h => absurd (hplus.mp h) (by simp),
      ite_eq_right fun h => absurd (halt.mp h) (by simp)]
    exact Option.Rel.none
  have hjl : jj < (atomAt i x).2.1.length := (List.getElem?_eq_some_iff.mp hs).1
  have hf : (atomAt i x).2.1[jj] = f := (List.getElem?_eq_some_iff.mp hs).2
  have hfmem : f ∈ (atomAt i x).2.1 := hf ▸ List.getElem_mem hjl
  rw [hs] at hplus halt
  cases f with
  | plus b =>
    rw [ite_eq_left (hplus.mpr rfl)]
    refine Option.Rel.some ?_
    show rName (encRel i) _ = b
    refine rName_enc i _ _ (fun j' => ?_) ((atomNeed_ge_factor hfmem).trans hA)
    have : (∃ p, rAt (encRel i) jj p = true ∧
        r3 (encRel i) uqPlusBit (.inr (.inr (.inr (.inl x)))) p (.inl j') = true) ↔
        b.testBit j' = true := by
      rw [exAt_enc]
      refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hjj, ?_⟩⟩
      · change (match (atomAt i x).2.1[jj]? with
          | some (.plus b) => b.testBit j'
          | _ => false) = true at h
        rwa [hs] at h
      · change (match (atomAt i x).2.1[jj]? with
          | some (.plus b) => b.testBit j'
          | _ => false) = true
        rwa [hs]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
  | alt as =>
    rw [ite_eq_right fun h => absurd (hplus.mp h) (by simp), ite_eq_left (halt.mpr rfl)]
    refine Option.Rel.some ?_
    intro y
    rw [mem_filter_map henum]
    constructor
    · rintro ⟨o, ho, rfl⟩
      rw [decide_eq_true_iff, exAt_enc] at ho
      obtain ⟨_, ho⟩ := ho
      rcases o with o | o | o | o | ⟨x', f', l⟩
      iterate 4 (· simp [r3, encRel, eAltOcc] at ho)
      change decide (x' = x ∧ f'.1 = jj) = true at ho
      obtain ⟨rfl, hf'⟩ := of_decide_eq_true ho
      rw [rName_enc i _ (occLetter i ⟨x', f', l⟩) (fun _ => rfl) (occLetter_bits i _)]
      have hm : occLetter i ⟨x', f', l⟩ ∈ altLetters (atomAt i x').2.1[f'] := List.getElem_mem _
      have hff : (atomAt i x').2.1[f'] = .alt as := by
        rw [← hf]; subst hf'; rfl
      rw [hff] at hm
      exact hm
    · intro hy
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
      have key : ∀ g : SREFactor, g = .alt as →
          ∃ l : Fin (altLetters g).length, (altLetters g)[l] = as[m] := by
        rintro g rfl; exact ⟨⟨m, hm⟩, rfl⟩
      obtain ⟨l, hl⟩ := key _ hf
      refine ⟨.inr (.inr (.inr (.inr ⟨x, ⟨jj, hjl⟩, l⟩))), ?_, ?_⟩
      · rw [decide_eq_true_iff, exAt_enc]
        exact ⟨hjj, decide_eq_true ⟨rfl, rfl⟩⟩
      · rw [rName_enc i _ (occLetter i ⟨x, ⟨jj, hjl⟩, l⟩) (fun _ => rfl) (occLetter_bits i _)]
        exact hl

theorem rAtom_enc {enum : List (U i)} (henum : ∀ x, x ∈ enum) (x : AIdx i) :
    SimA (rAtom (encRel i) enum (.inr (.inr (.inr (.inl x))))) (atomAt i x) := by
  have hA := rulerLen_ge_atom i x
  refine ⟨rName_enc i _ _ (fun _ => rfl) ?_, rName_enc i _ _ (fun _ => rfl) ?_,
    rSRE_enc i henum x⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans hA)

theorem rCRPQ_enc {enum : List (U i)} (henum : ∀ x, x ∈ enum) (d : Fin i.query.disjuncts.length) :
    SimC (rCRPQ (encRel i) enum (.inr (.inr (.inl d)))) i.query.disjuncts[d] := by
  refine ⟨rOutputs_enc i d, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := (mem_filter_map henum _ _ t).mp ht
    rcases a with a | a | a | ⟨d', ai⟩ | a
    iterate 3 (· simp [r2, encRel, eAtomOf] at ha)
    swap
    · simp [r2, encRel, eAtomOf] at ha
    change decide (d' = d) = true at ha
    obtain rfl := of_decide_eq_true ha
    exact ⟨_, List.getElem_mem ai.2, rAtom_enc i henum ⟨d', ai⟩⟩
  · intro t' ht'
    obtain ⟨ai, hai, rfl⟩ := List.mem_iff_getElem.mp ht'
    exact ⟨_, (mem_filter_map henum _ _ _).mpr ⟨.inr (.inr (.inr (.inl ⟨d, ⟨ai, hai⟩⟩))),
      decide_eq_true rfl, rfl⟩, rAtom_enc i henum ⟨d, ⟨ai, hai⟩⟩⟩

theorem card_marks_enc (c : ℕ) (hc : c ≤ rulerLen i) (m : U i → Bool)
    (hm : ∀ x, m x = true ↔ ∃ j : Fin (rulerLen i), x = .inl j ∧ j.1 < c) :
    (Finset.univ.filter fun x => m x).card = c := by
  have : (Finset.univ.filter fun x => m x) =
      (Finset.univ.filter fun j : Fin (rulerLen i) => j.1 < c).map Function.Embedding.inl := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map, hm]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, Function.Embedding.inl_apply]
    exact ⟨fun ⟨j, h1, h2⟩ => ⟨j, h2, h1.symm⟩, fun ⟨j, h1, h2⟩ => ⟨j, h2.symm, h1⟩⟩
  rw [this, Finset.card_map, card_fin_lt _ _ hc]

theorem readOn_enc {enum : List (U i)} (henum : ∀ x, x ∈ enum) :
    SimI (readOn (encRel i) enum) (capped i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext y
    simp only [readOn, capped, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with x | ⟨a, ha⟩ | x
      · simp [r1, encRel, eLetter] at hx
      swap
      · simp [r1, encRel, eLetter] at hx
      rw [rName_enc i _ a (fun _ => rfl) (rulerLen_ge_alpha i ha)]
      exact ha
    · intro hy
      exact ⟨.inr (.inl ⟨y, hy⟩), rfl, rName_enc i _ y (fun _ => rfl) (rulerLen_ge_alpha i hy)⟩
  · refine card_marks_enc i _ (rulerLen_ge_k i) _ fun x => ?_
    rcases x with j | y
    · exact ⟨fun h => ⟨j, rfl, of_decide_eq_true h⟩, fun ⟨j', h1, h2⟩ => by
        cases h1; exact decide_eq_true h2⟩
    · simp [r1, encRel, eK]
  · refine card_marks_enc i _ (rulerLen_ge_arity i) _ fun x => ?_
    rcases x with j | y
    · exact ⟨fun h => ⟨j, rfl, of_decide_eq_true h⟩, fun ⟨j', h1, h2⟩ => by
        cases h1; exact decide_eq_true h2⟩
    · simp [r1, encRel, eArity]
  · intro γ hγ
    obtain ⟨d, hd, rfl⟩ := (mem_filter_map henum _ _ γ).mp hγ
    rcases d with d | d | d | d
    iterate 2 (· simp [r1, encRel, eDisj] at hd)
    swap
    · simp [r1, encRel, eDisj] at hd
    exact ⟨_, List.getElem_mem d.2, rCRPQ_enc i henum d⟩
  · intro γ' hγ'
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hγ'
    exact ⟨_, (mem_filter_map henum _ _ _).mpr ⟨.inr (.inr (.inl ⟨d, hd⟩)), rfl, rfl⟩,
      rCRPQ_enc i henum ⟨d, hd⟩⟩

end EncRead

/-! ## The problem on finite structures -/

open Classical in
/-- A structure presented on `Fin n` through a numbering `e` of its elements. -/
noncomputable def presOf (M : Type) [L.Structure M] {n : ℕ} (e : M ≃ Fin n) : FinPresentation L :=
  ⟨n, fun R x => decide (RelMap R (e.symm ∘ x))⟩

/-- Relabelling the elements of a presented structure does not change the answer for the
instance read off it. -/
theorem read_inv (S S' : FinPresentation L) (π : Fin S.card ≃ Fin S'.card)
    (h : ∀ (n : ℕ) (R : L.Relations n) (x : Fin n → Fin S.card), S'.relBool R (π ∘ x) = S.relBool R x) :
    IsYes (read S) ↔ IsYes (read S') :=
  (readOn_inv π h (fun x => List.mem_finRange x) (fun x => List.mem_finRange x)).isYes_iff

/-- The problem on a structure: for a numbering of its elements, the instance read off it is
a yes-instance. -/
def Holds (M : Type) [L.Structure M] : Prop :=
  ∃ (n : ℕ) (e : M ≃ Fin n), IsYes (read (presOf M e))

theorem holds_iso {A B : Type} [L.Structure A] [L.Structure B] (φ : A ≃[L] B) :
    Holds A → Holds B := by
  rintro ⟨n, e, h⟩
  refine ⟨n, φ.toEquiv.symm.trans e,
    (read_inv (presOf A e) (presOf B (φ.toEquiv.symm.trans e)) (Equiv.refl _) ?_).mp h⟩
  intro m R x
  simp only [presOf]
  rw [decide_eq_decide]
  exact φ.map_rel R (e.symm ∘ x)

/-- The minimization problem for UCRPQ(SRE), on finite structures. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun φ => ⟨holds_iso φ, holds_iso φ.symm⟩

/-- The well-formedness condition: the positions are strictly linearly ordered by `posLt`. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ x, uqPos(x) → ¬ uqPosLt(x, x)) ⊓
  ((fo% ∀ x y z, ((((uqPos(x) ∧ uqPos(y)) ∧ uqPos(z)) ∧ uqPosLt(x, y)) ∧ uqPosLt(y, z)) →
      uqPosLt(x, z)) ⊓
    (fo% ∀ x y, (uqPos(x) ∧ uqPos(y)) → (x ≐ y ∨ uqPosLt(x, y) ∨ uqPosLt(y, x))))

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [L.Structure A] :
    A ⊨ wfSentence ↔
      (∀ x : A, RelMap uqPos ![x] → ¬ RelMap uqPosLt ![x, x]) ∧
      (∀ x y z : A, RelMap uqPos ![x] → RelMap uqPos ![y] → RelMap uqPos ![z] →
        RelMap uqPosLt ![x, y] → RelMap uqPosLt ![y, z] → RelMap uqPosLt ![x, z]) ∧
      (∀ x y : A, RelMap uqPos ![x] → RelMap uqPos ![y] →
        x = y ∨ RelMap uqPosLt ![x, y] ∨ RelMap uqPosLt ![y, x]) := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_not,
    Formula.realize_equal, Formula.realize_sup, Term.realize_var, Sum.elim_inr]
  refine and_congr ⟨fun h x => h ![x], fun h i => h (i 0)⟩ (and_congr
    ⟨fun h x y z h1 h2 h3 h4 h5 => h ![x, y, z] ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩,
      fun h i ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => h _ _ _ h1 h2 h3 h4 h5⟩
    ⟨fun h x y h1 h2 => h ![x, y] ⟨h1, h2⟩, fun h i ⟨h1, h2⟩ => h _ _ h1 h2⟩)

/-! ## Size bounds of the encoding -/

theorem sum_fin_getElem {α : Type} (l : List α) (g : α → ℕ) :
    ∑ j : Fin l.length, g l[j] = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact (Fin.sum_univ_succ (n := l.length) fun j => g (a :: l)[j]).trans (by simp)

/-- The number of letter occurrences in the sum factors of an atom. -/
def occA (t : ℕ × SRE × ℕ) : ℕ := (t.2.1.map fun f => (altLetters f).length).sum

/-- The number of letter occurrences in the sum factors of a CRPQ. -/
def occC (γ : CRPQ SRE) : ℕ := (γ.atoms.map occA).sum

theorem card_U (i : Instance) :
    Fintype.card (U i) = rulerLen i + i.alphabet.card + i.query.disjuncts.length + atomTotal i +
      (i.query.disjuncts.map occC).sum := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_sigma]
  have h1 : ∑ d : Fin i.query.disjuncts.length, i.query.disjuncts[d].atoms.length = atomTotal i :=
    sum_fin_getElem i.query.disjuncts fun γ => γ.atoms.length
  have h2 : ∑ x : AIdx i, ∑ f : Fin (atomAt i x).2.1.length,
      (altLetters (atomAt i x).2.1[f]).length = (i.query.disjuncts.map occC).sum := by
    simp only [sum_fin_getElem _ fun f => (altLetters f).length]
    rw [Fintype.sum_sigma]
    simp only [atomAt]
    simp only [sum_fin_getElem _ fun (t : ℕ × SRE × ℕ) =>
      (t.2.1.map fun f => (altLetters f).length).sum]
    exact sum_fin_getElem i.query.disjuncts occC
  rw [h1, h2]
  omega

theorem bits_pos (n : ℕ) : 1 ≤ bits n := by unfold bits; omega

theorem map_sum_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem length_le_sum {α : Type} (l : List α) (f : α → ℕ) (h : ∀ x ∈ l, 1 ≤ f x) :
    l.length ≤ (l.map f).sum := by
  simpa using map_sum_le l (fun _ => 1) f h

theorem sum_le_length_mul {α : Type} (l : List α) (f : α → ℕ) (b : ℕ) (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  simpa using map_sum_le l f (fun _ => b) h

theorem lmax_le_sum (l : List ℕ) : lmax l ≤ l.sum :=
  lmax_le fun _ hx => List.le_sum_of_mem hx

theorem lmax_map_le_sum {α : Type} (l : List α) (f : α → ℕ) : lmax (l.map f) ≤ (l.map f).sum :=
  lmax_le_sum _

theorem factor_size_ge (f : SREFactor) : 1 + (altLetters f).length + factorNeed f ≤ f.size := by
  cases f with
  | plus a => simp [altLetters, factorNeed, SREFactor.size]
  | alt as =>
    have := lmax_map_le_sum as bits
    simp only [altLetters, factorNeed, SREFactor.size]
    omega

theorem factor_size_le (f : SREFactor) (P : ℕ) (h : factorNeed f ≤ P) :
    f.size ≤ (P + 1) * (1 + (altLetters f).length) := by
  cases f with
  | plus a =>
    simp only [factorNeed] at h
    simp only [SREFactor.size, altLetters, List.length_nil]
    omega
  | alt as =>
    simp only [factorNeed] at h
    have hs := sum_le_length_mul as bits P fun a ha => (le_lmax (List.mem_map_of_mem ha)).trans h
    simp only [SREFactor.size, altLetters]
    nlinarith

/-- The number of letter occurrences in the sum factors of an SRE. -/
def occS (s : SRE) : ℕ := (s.map fun f => (altLetters f).length).sum

theorem sre_size_ge (s : SRE) :
    1 + s.length + occS s + lmax (s.map factorNeed) ≤ SRE.size s := by
  have h1 := map_sum_le s (fun f => 1 + (altLetters f).length + factorNeed f) SREFactor.size
    fun f _ => factor_size_ge f
  have h2 := lmax_map_le_sum s factorNeed
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1
  unfold SRE.size occS
  omega

theorem sre_size_le (s : SRE) (P : ℕ) (h : ∀ f ∈ s, factorNeed f ≤ P) :
    SRE.size s ≤ 1 + (P + 1) * (s.length + occS s) := by
  have h1 := map_sum_le s SREFactor.size (fun f => (P + 1) * (1 + (altLetters f).length))
    fun f hf => factor_size_le f P (h f hf)
  rw [List.sum_map_mul_left] at h1
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1
  unfold SRE.size occS
  omega

/-- The contribution of an atom to the size of its CRPQ. -/
def atomTerm (t : ℕ × SRE × ℕ) : ℕ := bits t.1 + SRE.size t.2.1 + bits t.2.2

theorem atomTerm_ge (t : ℕ × SRE × ℕ) : 1 + occA t + atomNeed t ≤ atomTerm t := by
  have := sre_size_ge t.2.1
  unfold atomTerm atomNeed occA
  unfold occS at this
  omega

theorem atomTerm_le (t : ℕ × SRE × ℕ) (P : ℕ) (h : atomNeed t ≤ P) :
    atomTerm t ≤ 2 * P + 1 + (P + 1) * (P + occA t) := by
  unfold atomNeed at h
  have hl : t.2.1.length ≤ P := by omega
  have := sre_size_le t.2.1 P fun f hf => (le_lmax (List.mem_map_of_mem hf)).trans (by omega)
  have h2 : (P + 1) * (t.2.1.length + occS t.2.1) ≤ (P + 1) * (P + occA t) :=
    Nat.mul_le_mul_left _ (by unfold occA; unfold occS; omega)
  unfold atomTerm
  omega

theorem crpq_size_eq (γ : CRPQ SRE) :
    CRPQ.size γ = 1 + (γ.outputs.map bits).sum + (γ.atoms.map atomTerm).sum := rfl

theorem crpq_size_ge (γ : CRPQ SRE) :
    1 + γ.atoms.length + occC γ + crpqNeed γ ≤ CRPQ.size γ := by
  rw [crpq_size_eq]
  have h1 := map_sum_le γ.atoms (fun t => 1 + occA t + atomNeed t) atomTerm fun t _ => atomTerm_ge t
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1
  have h2 := lmax_map_le_sum γ.atoms atomNeed
  have h3 := lmax_map_le_sum γ.outputs bits
  have h4 := length_le_sum γ.outputs bits fun x _ => bits_pos x
  unfold crpqNeed occC
  have : max γ.outputs.length (max (lmax (γ.outputs.map bits)) (lmax (γ.atoms.map atomNeed))) ≤
      (γ.outputs.map bits).sum + lmax (γ.atoms.map atomNeed) := by
    refine max_le (by omega) (max_le (by omega) (by omega))
  omega

theorem crpq_size_le (γ : CRPQ SRE) (P : ℕ) (h : crpqNeed γ ≤ P) :
    CRPQ.size γ ≤ 1 + P * P + γ.atoms.length * (2 * P + 1 + (P + 1) * P) + (P + 1) * occC γ := by
  rw [crpq_size_eq]
  unfold crpqNeed at h
  have h1 := sum_le_length_mul γ.outputs bits P
    fun x hx => (le_lmax (List.mem_map_of_mem hx)).trans (by omega)
  have h1' : γ.outputs.length * P ≤ P * P := Nat.mul_le_mul_right _ (by omega)
  have h2 := map_sum_le γ.atoms atomTerm (fun t => 2 * P + 1 + (P + 1) * (P + occA t))
    fun t ht => atomTerm_le t P ((le_lmax (List.mem_map_of_mem ht)).trans (by omega))
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
    List.sum_map_mul_left] at h2
  unfold occC
  nlinarith

theorem size_eq (i : Instance) : Problem.size i = (∑ a ∈ i.alphabet, bits a) + i.alphabet.card +
    bits i.query.arity + (i.query.disjuncts.map CRPQ.size).sum + bits i.k := rfl

theorem crpq_size_pos (γ : CRPQ SRE) : 1 ≤ CRPQ.size γ := by
  have := crpq_size_ge γ; omega

theorem out_le_size (γ : CRPQ SRE) : γ.outputs.length ≤ CRPQ.size γ := by
  have := crpq_size_ge γ
  have : γ.outputs.length ≤ crpqNeed γ := le_max_left _ _
  omega

theorem rulerLen_le_size (i : Instance) : rulerLen i ≤ Problem.size i := by
  rw [size_eq]
  have hout : outTotal i ≤ (i.query.disjuncts.map CRPQ.size).sum :=
    map_sum_le _ _ _ fun γ _ => out_le_size γ
  have hat : atomTotal i ≤ (i.query.disjuncts.map CRPQ.size).sum :=
    map_sum_le _ _ _ fun γ _ => by have := crpq_size_ge γ; omega
  have hk := bits_pos i.k
  have hA : i.alphabet.sup bits ≤ ∑ a ∈ i.alphabet, bits a :=
    Finset.sup_le fun a ha => Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
  have hC : lmax (i.query.disjuncts.map crpqNeed) ≤ (i.query.disjuncts.map CRPQ.size).sum :=
    lmax_le fun x hx => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
      have := crpq_size_ge γ
      have := le_sum_map CRPQ.size hγ
      omega
  have h1 : arityCap i ≤ outTotal i + 1 := min_le_right _ _
  have h2 : kCap i ≤ atomTotal i := min_le_right _ _
  unfold rulerLen
  refine max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))
    (max_le (by omega) (by omega))

/-- The length of the ruler is at most the size of the instance. -/
theorem Bound.rulerLen_le (i : Instance) : rulerLen i ≤ Problem.size i :=
  rulerLen_le_size i

theorem card_le_size (i : Instance) : Fintype.card (U i) ≤ 5 * Problem.size i := by
  rw [card_U]
  have h0 := rulerLen_le_size i
  rw [size_eq] at h0 ⊢
  have hm : i.query.disjuncts.length ≤ (i.query.disjuncts.map CRPQ.size).sum :=
    length_le_sum _ _ fun γ _ => crpq_size_pos γ
  have hat : atomTotal i ≤ (i.query.disjuncts.map CRPQ.size).sum :=
    map_sum_le _ _ _ fun γ _ => by have := crpq_size_ge γ; omega
  have hocc : (i.query.disjuncts.map occC).sum ≤ (i.query.disjuncts.map CRPQ.size).sum :=
    map_sum_le _ _ _ fun γ _ => by have := crpq_size_ge γ; omega
  omega

theorem size_le_card (i : Instance) : Problem.size i ≤ 11 * (Fintype.card (U i) + 1) ^ 3 := by
  rw [card_U, size_eq]
  set P := rulerLen i with hP
  have hr : bits i.query.arity ≤ P :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hk : bits i.k ≤ P :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hA : ∑ a ∈ i.alphabet, bits a ≤ i.alphabet.card * P := by
    have := Finset.sum_le_card_nsmul i.alphabet bits P fun a ha => rulerLen_ge_alpha i ha
    simpa using this
  have hS := map_sum_le i.query.disjuncts CRPQ.size
    (fun γ => 1 + P * P + γ.atoms.length * (2 * P + 1 + (P + 1) * P) + (P + 1) * occC γ)
    fun γ hγ => crpq_size_le γ P (rulerLen_ge_crpq i hγ)
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
    List.sum_map_mul_left, List.sum_map_mul_right] at hS
  have hT : (i.query.disjuncts.map fun γ => γ.atoms.length).sum = atomTotal i := rfl
  rw [hT] at hS
  set a := i.alphabet.card
  set m := i.query.disjuncts.length
  set T := atomTotal i
  set O := (i.query.disjuncts.map occC).sum
  set C := P + a + m + T + O + 1 with hC
  have hPC : P ≤ C := by omega
  have haC : a ≤ C := by omega
  have hmC : m ≤ C := by omega
  have hTC : T ≤ C := by omega
  have hOC : O ≤ C := by omega
  have h1C : 1 ≤ C := by omega
  have e1 : a * P ≤ C * C := Nat.mul_le_mul haC hPC
  have e2 : m * (1 + P * P) ≤ C * (C * C + C * C) :=
    Nat.mul_le_mul hmC (Nat.add_le_add (Nat.one_le_iff_ne_zero.mpr (by positivity) |>.trans
      (Nat.le_mul_self C) |>.trans le_rfl) (Nat.mul_le_mul hPC hPC))
  have e3 : T * (2 * P + 1 + (P + 1) * P) ≤ C * (C * C + C * C + C * C + C * C) := by
    refine Nat.mul_le_mul hTC ?_
    have : (P + 1) * P ≤ C * C + C * C := by nlinarith
    nlinarith
  have e4 : (P + 1) * O ≤ (C + C) * C := Nat.mul_le_mul (by omega) hOC
  have e5 : C * C ≤ C ^ 3 := by nlinarith
  have e6 : C ≤ C ^ 3 := by nlinarith
  nlinarith

/-- The encoding of the instances of the minimization problem. The ruler, the binary
representations and the capped unary numbers are described in the module docstring. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := U
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R x => encRel i R x
  card_le := ⟨5, 1, fun i => by
    rw [Nat.card_eq_fintype_card, pow_one]
    exact (card_le_size i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  le_card := ⟨11, 3, fun i => by
    rw [Nat.card_eq_fintype_card]
    exact size_le_card i⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ## Faithfulness and decoding -/

theorem read_encoding (i : Instance) {n : ℕ} (e : encoding.Univ i ≃ Fin n) :
    IsYes (read (presOf (encoding.Univ i) e)) ↔ IsYes i := by
  have h1 := readOn_inv (rel := encRel i) (enum := (Finset.univ : Finset (U i)).toList)
    (rel' := (presOf (encoding.Univ i) e).relBool) (enum' := List.finRange n) e
    (fun m R x => by
      apply Bool.eq_iff_iff.mpr
      have key : RelMap R (e.symm ∘ (e ∘ x)) ↔ encRel i R x = true := by
        have hx : e.symm ∘ (e ∘ x) = x := funext fun j => e.symm_apply_apply (x j)
        rw [hx]; exact Iff.rfl
      exact ⟨fun h => key.mp (@of_decide_eq_true _ (Classical.propDecidable _) h),
        fun h => @decide_eq_true _ (Classical.propDecidable _) (key.mpr h)⟩)
    (fun x => Finset.mem_toList.mpr (Finset.mem_univ x)) (fun x => List.mem_finRange x)
  exact h1.symm.isYes_iff.trans ((readOn_enc i
    (fun x => Finset.mem_toList.mpr (Finset.mem_univ x))).isYes_iff.trans (isYes_capped i))

theorem wf_encoding (i : Instance) : wellFormed (encoding.Univ i) := by
  refine realize_wfSentence.mpr ⟨?_, ?_, ?_⟩
  · intro x hx hlt
    change ePos i x = true at hx
    change ePosLt i x x = true at hlt
    rcases x with j | y
    · exact absurd (of_decide_eq_true hlt) (lt_irrefl j)
    · simp [ePos] at hx
  · intro x y z hx hy hz hxy hyz
    change ePos i x = true at hx
    change ePos i y = true at hy
    change ePos i z = true at hz
    change ePosLt i x y = true at hxy
    change ePosLt i y z = true at hyz
    change ePosLt i x z = true
    rcases x with x | x
    · rcases y with y | y
      · rcases z with z | z
        · exact decide_eq_true ((of_decide_eq_true hxy).trans (of_decide_eq_true hyz))
        · simp [ePos] at hz
      · simp [ePos] at hy
    · simp [ePos] at hx
  · intro x y hx hy
    change ePos i x = true at hx
    change ePos i y = true at hy
    change x = y ∨ ePosLt i x y = true ∨ ePosLt i y x = true
    rcases x with x | x
    · rcases y with y | y
      · rcases lt_trichotomy x y with h | rfl | h
        · exact Or.inr (Or.inl (decide_eq_true h))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (decide_eq_true h))
      · simp [ePos] at hy
    · simp [ePos] at hx

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro i
  rw [DecisionProblem.min_holds]
  constructor
  · intro h
    exact ⟨wf_encoding i, Fintype.card (U i), Fintype.equivFin _, (read_encoding i _).mpr h⟩
  · rintro ⟨-, n, e, h⟩
    exact (read_encoding i e).mp h

theorem read_pres (S : FinPresentation L) {n : ℕ} (e : Fin S.card ≃ Fin n) :
    IsYes (read S) ↔ IsYes (read (presOf (Fin S.card) e)) :=
  read_inv S (presOf (Fin S.card) e) e fun m R x => by
    apply Bool.eq_iff_iff.mpr
    have key : RelMap R (e.symm ∘ (e ∘ x)) ↔ S.relBool R x = true := by
      have hx : e.symm ∘ (e ∘ x) = x := funext fun j => e.symm_apply_apply (x j)
      rw [hx]; exact Iff.rfl
    exact ⟨fun h => key.mp (@of_decide_eq_true _ (Classical.propDecidable _) h),
      fun h => @decide_eq_true _ (Classical.propDecidable _) (key.mpr h)⟩

/-- The decoding of presented structures into instances: every presented structure is read
by `read`. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec S := some (read S)
  sound S j hj := by
    rw [Option.mem_def, Option.some.injEq] at hj
    subst hj
    constructor
    · intro h
      exact ⟨S.card, Equiv.refl _, (read_pres S _).mp h⟩
    · rintro ⟨n, e, h⟩
      exact (read_pres S e).mpr h
  total _ _ _ := rfl

end Spec

/-- Theorem 5.5: the minimization problem for UCRPQ(SRE) is Π^p_2-complete. -/
def MainStatement : Prop := DescriptiveComplexity.ComplexityClass.Complete (DescriptiveComplexity.PiP 2) (Spec.wellFormed ⊓ Spec.problem)
