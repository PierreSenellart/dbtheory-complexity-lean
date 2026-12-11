import Proof.Poly
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-!
# Membership in NP

A certificate is the contingency set, selected among the facts of the instance. It is checked by
computing, for each word of the fixed language, the nodes from which a walk labeled by the word
starts in the remaining facts.
-/

namespace Res

open Problem Cslib.Complexity Turing.MultiTapeTM

/-- The nodes from which a walk labeled by `w` starts, for `w ≠ []`. -/
def tails (R : List Fact) : List ℕ → List ℕ
  | [] => []
  | c :: w => (R.filter (fun f => decide (f.2.1 = c) &&
      (w.isEmpty || (tails R w).any (fun y => decide (y = f.2.2))))).map (fun f => f.1)

theorem mem_tails (R : List Fact) : ∀ (w : List ℕ), w ≠ [] → ∀ v,
    v ∈ tails R w ↔ WalkFrom R.toFinset v w
  | [] => fun h => absurd rfl h
  | c :: w => fun _ v => by
    simp only [tails, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, WalkFrom, List.mem_toFinset]
    constructor
    · rintro ⟨⟨a, b, u⟩, ⟨hf, rfl, hw⟩, rfl⟩
      refine ⟨u, hf, ?_⟩
      rcases hw with rfl | ⟨y, hy, rfl⟩
      · trivial
      · exact (mem_tails R w (by rintro rfl; simp [tails] at hy) y).1 hy
    · rintro ⟨u, hf, hw⟩
      refine ⟨(v, c, u), ⟨hf, rfl, ?_⟩, rfl⟩
      by_cases hwn : w = []
      · exact Or.inl hwn
      · exact Or.inr ⟨u, (mem_tails R w hwn u).2 hw, rfl⟩

/-- Whether some walk is labeled by `w`. -/
def hasWalkB (R : List Fact) (w : List ℕ) : Bool := w.isEmpty || !(tails R w).isEmpty

theorem hasWalkB_iff (R : List Fact) (w : List ℕ) : hasWalkB R w = true ↔ HasWalk R.toFinset w := by
  unfold hasWalkB HasWalk
  by_cases hw : w = []
  · subst hw; simp [WalkFrom]
  · have h1 : w.isEmpty = false := by simpa using hw
    rw [h1, Bool.false_or, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨v, (mem_tails R w hw v).1 hv⟩
    · rintro ⟨v, hv⟩ hnil
      have := (mem_tails R w hw v).2 hv
      rw [hnil] at this
      simp at this

/-- Equality of facts, componentwise. -/
def eqB (f g : Fact) : Bool := decide (f.1 = g.1) && decide (f.2.1 = g.2.1) && decide (f.2.2 = g.2.2)

theorem eqB_iff (f g : Fact) : eqB f g = true ↔ f = g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp [eqB, and_assoc]

/-- The check of a certificate: its size, the labels, and the absence of walks labeled by the
words of the language in the remaining facts. -/
def checkP (Sig : List ℕ) (Ls : List (List ℕ)) (q : (List Fact × ℕ) × List Fact) : Bool :=
  decide (q.2.length ≤ q.1.2) && q.1.1.all (fun f => Sig.any (fun a => decide (a = f.2.1))) &&
    Ls.all (fun w => !(hasWalkB (q.1.1.filter (fun f => !(q.2.any (fun g => eqB g f)))) w))

/-! ### Correctness of the check -/

theorem checkP_iff (P : Param) (I : Instance) (l : List Fact) (hl : l.Nodup)
    (hsub : ∀ v ∈ l, v ∈ Spec.sortedFacts I.db) :
    checkP P.alphabet.toList P.lang.toList ((Spec.sortedFacts I.db, I.k), l) = true ↔
      (∀ f ∈ I.db, f.2.1 ∈ P.alphabet) ∧ ¬ Satisfies (I.db \ l.toFinset) P.lang ∧
        l.toFinset.card ≤ I.k := by
  have hrem : ((Spec.sortedFacts I.db).filter (fun f => !(l.any (fun g => eqB g f)))).toFinset =
      I.db \ l.toFinset := by
    ext f
    simp only [List.mem_toFinset, List.mem_filter, Spec.mem_sortedFacts, Bool.not_eq_true',
      List.any_eq_false, eqB_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 f h rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun g hg hgf => h2 (hgf ▸ hg)⟩
  simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Finset.mem_toList, Bool.not_eq_true', Spec.mem_sortedFacts]
  rw [List.toFinset_card_of_nodup hl, Satisfies]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun f hf => ?_, ?_, h1⟩
    · obtain ⟨a, ha, rfl⟩ := h2 f hf; exact ha
    · rintro ⟨w, hw, hwalk⟩
      have := h3 w hw
      rw [← hrem, ← hasWalkB_iff] at hwalk
      rw [hwalk] at this
      exact Bool.noConfusion this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h3, fun f hf => ⟨f.2.1, h1 f hf, rfl⟩⟩, fun w hw => ?_⟩
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    exact h2 ⟨w, hw, by rw [← hrem, ← hasWalkB_iff]; exact hc⟩

/-! ### Certificates -/

theorem eqB_poly : ComputableInPolyTime (fun p : Fact × Fact => eqB p.1 p.2)
    (encPair Spec.encFact Spec.encFact) encBool := by
  unfold eqB Spec.encFact
  fun_prop

@[fun_prop] theorem eqB_poly' {α : Type} {enc : α ↪ List Bool} {f g : α → Fact}
    (hf : ComputableInPolyTime f enc Spec.encFact) (hg : ComputableInPolyTime g enc Spec.encFact) :
    ComputableInPolyTime (fun a => eqB (f a) (g a)) enc encBool :=
  eqB_poly.comp (hf.prod hg)

set_option maxHeartbeats 2000000 in
theorem tails_poly {γ : Type} {encIn : γ ↪ List Bool} {R : γ → List Fact}
    (hR : ComputableInPolyTime R encIn (encList Spec.encFact)) :
    ∀ w : List ℕ, ComputableInPolyTime (fun x => tails (R x) w) encIn (encList encNat)
  | [] => ComputableInPolyTime.const []
  | c :: w => by
    have ih := tails_poly hR w
    have ih' : ComputableInPolyTime (fun p : γ × Fact => tails (R p.1) w)
        (encPair encIn Spec.encFact) (encList encNat) := ih.comp (ComputableInPolyTime.fst _ _)
    have htest : ComputableInPolyTime (fun p : γ × Fact => decide (p.2.2.1 = c) &&
        (w.isEmpty || (tails (R p.1) w).any (fun y => decide (y = p.2.2.2))))
        (encPair encIn Spec.encFact) encBool := by
      unfold Spec.encFact at *
      fun_prop
    have hf := ComputableInPolyTime.filterWithInput (test := fun x f => decide (f.2.1 = c) &&
        (w.isEmpty || (tails (R x) w).any (fun y => decide (y = f.2.2)))) hR htest
    have hfst : ComputableInPolyTime (fun f : Fact => f.1) Spec.encFact encNat := by
      unfold Spec.encFact; fun_prop
    exact ComputableInPolyTime.mapWith (f := fun p : γ × Fact => p.2.1)
      (hfst.comp (ComputableInPolyTime.snd _ _)) ComputableInPolyTime.id' hf

set_option maxHeartbeats 4000000 in
theorem checkP_poly (Sig : List ℕ) (Ls : List (List ℕ)) :
    ComputableInPolyTime (checkP Sig Ls)
      (encPair (encPair (encList Spec.encFact) encNat) (encList Spec.encFact)) encBool := by
  have hrem : ComputableInPolyTime
      (fun q : (List Fact × ℕ) × List Fact => q.1.1.filter (fun f => !(q.2.any (fun g => eqB g f))))
      (encPair (encPair (encList Spec.encFact) encNat) (encList Spec.encFact))
      (encList Spec.encFact) := by
    fun_prop
  have hw : ∀ w ∈ Ls, ComputableInPolyTime (fun q : (List Fact × ℕ) × List Fact =>
      !(hasWalkB (q.1.1.filter (fun f => !(q.2.any (fun g => eqB g f)))) w))
      (encPair (encPair (encList Spec.encFact) encNat) (encList Spec.encFact)) encBool := by
    intro w _
    have := tails_poly hrem w
    unfold hasWalkB
    fun_prop
  have hall := ComputableInPolyTime.allConst Ls hw
  have hlab : ComputableInPolyTime (fun q : (List Fact × ℕ) × List Fact =>
      q.1.1.all (fun f => Sig.any (fun a => decide (a = f.2.1))))
      (encPair (encPair (encList Spec.encFact) encNat) (encList Spec.encFact)) encBool := by
    have hi : ∀ i ∈ Sig, ComputableInPolyTime
        (fun p : ((List Fact × ℕ) × List Fact) × Fact => decide (i = p.2.2.1))
        (encPair (encPair (encPair (encList Spec.encFact) encNat) (encList Spec.encFact))
          Spec.encFact) encBool := by
      intro i _
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.const (encOut := encNat) i)
        (by unfold Spec.encFact; fun_prop)
    have ha := ComputableInPolyTime.anyConst Sig hi
    have hl : ComputableInPolyTime (fun q : (List Fact × ℕ) × List Fact => q.1.1)
        (encPair (encPair (encList Spec.encFact) encNat) (encList Spec.encFact))
        (encList Spec.encFact) := by fun_prop
    exact ComputableInPolyTime.allWith ha ComputableInPolyTime.id' hl
  have hlen : ComputableInPolyTime (fun q : (List Fact × ℕ) × List Fact =>
      decide (q.2.length ≤ q.1.2))
      (encPair (encPair (encList Spec.encFact) encNat) (encList Spec.encFact)) encBool := by
    fun_prop
  unfold checkP
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlen hlab) hall

/-- Transporting a certificate along a change of input encoding that is definitionally a
composition. -/
theorem poly_transport {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {out : γ ↪ List Bool} (e : α → β) (he : ∀ a, encA a = encB (e a)) {f : β → γ}
    (h : ComputableInPolyTime f encB out) : ComputableInPolyTime (fun a => f (e a)) encA out := by
  obtain ⟨t, s, ht, hs, k, St, hf, tm, htm⟩ := h
  refine ⟨t, s, ht, hs, k, St, hf, tm, fun a => ?_⟩
  have := htm (e a)
  simp only at this
  rw [← he a] at this
  exact this

/-- **Membership in NP.** -/
theorem mem_NP (P : Param) : {i | IsYes P i} ∈ NP Spec.enc := by
  have hvs : ComputableInPolyTime (fun I : Instance => Spec.sortedFacts I.db) Spec.enc
      (encList Spec.encFact) :=
    poly_transport (fun I => Spec.toPair I) (fun _ => rfl)
      (ComputableInPolyTime.fst (encList Spec.encFact) encNat)
  have hcheck : ComputableInPolyTime
      (fun q : Instance × List Fact => checkP P.alphabet.toList P.lang.toList
        ((Spec.sortedFacts q.1.db, q.1.k), q.2))
      (encWithEntries Spec.enc Spec.encFact) encBool :=
    poly_transport (fun q : Instance × List Fact => ((Spec.sortedFacts q.1.db, q.1.k), q.2))
      (fun _ => rfl) (checkP_poly _ _)
  have h := mem_NP_of_subsetWitness hvs hcheck
    (P := fun I S => (∀ f ∈ I.db, f.2.1 ∈ P.alphabet) ∧ ¬ Satisfies (I.db \ S) P.lang ∧
      S.card ≤ I.k)
    (fun I l hl hsub => checkP_iff P I l hl hsub)
  convert h using 1
  ext I
  simp only [Set.mem_setOf_eq, IsYes, IsContingencySet, Spec.mem_sortedFacts]
  constructor
  · rintro ⟨h1, S, ⟨h2, h3⟩, h4⟩
    exact ⟨S, fun v hv => h2 hv, h1, h3, h4⟩
  · rintro ⟨S, h2, h1, h3, h4⟩
    exact ⟨h1, S, ⟨fun v hv => h2 v hv, h3⟩, h4⟩

end Res
