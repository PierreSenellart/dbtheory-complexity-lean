import Proof.UpperPieces

/-!
# Encodings and computable versions of the witness predicates
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Upper

open Problem Turing.MultiTapeTM Cslib.Complexity

def decAtom : Decoder Spec.encAtom := Decoder.pair Decoder.nat (Decoder.list Decoder.nat)

abbrev encW1 : W1 ↪ List Bool :=
  encPair (encList Spec.encAtom) (encPair (encList Spec.encAtom) encMap)

def decW1 : Decoder encW1 :=
  Decoder.pair (Decoder.list decAtom) (Decoder.pair (Decoder.list decAtom) decMap)

abbrev W2 := List Atom × List Atom

abbrev encW2 : W2 ↪ List Bool := encPair (encList Spec.encAtom) (encList Spec.encAtom)

def decW2 : Decoder encW2 := Decoder.pair (Decoder.list decAtom) (Decoder.list decAtom)

abbrev A1 := Instance × W1

abbrev encA1 : A1 ↪ List Bool := encPair Spec.encInstance encW1

abbrev A2 := A1 × W2

abbrev encA2 : A2 ↪ List Bool := encPair encA1 encW2

/-! ## Symmetric differences -/

def symmCard (A B : List Atom) : ℕ :=
  ((A.eraseDupsBy fun a b => decide (a = b)).filter (fun α => !B.contains α)).length +
    ((B.eraseDupsBy fun a b => decide (a = b)).filter (fun β => !A.contains β)).length

theorem card_filter_eraseDups (A B : List Atom) :
    ((A.eraseDupsBy fun a b => decide (a = b)).filter (fun α => !B.contains α)).length =
      (A.toFinset \ B.toFinset).card := by
  have hnd : ((A.eraseDupsBy fun a b => decide (a = b)).filter (fun α => !B.contains α)).Nodup :=
    (List.nodup_eraseDupsBy_eq A).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext α
  simp [List.mem_eraseDupsBy_eq]

theorem symmCard_eq (A B : List Atom) :
    symmCard A B = (symmDiff A.toFinset B.toFinset).card := by
  rw [symmCard, card_filter_eraseDups, card_filter_eraseDups, symmDiff_def, Finset.sup_eq_union,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

@[fun_prop] theorem symmCard_pt : ComputableInPolyTime (fun p : W2 => symmCard p.1 p.2)
    encW2 encNat := by
  unfold symmCard
  polytime

@[fun_prop] theorem symmCard_comp {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → List Atom}
    (hf : ComputableInPolyTime f encIn (encList Spec.encAtom))
    (hg : ComputableInPolyTime g encIn (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => symmCard (f x) (g x)) encIn encNat :=
  symmCard_pt.comp (hf.prod hg)

/-- The image of the second core under the renaming. -/
def renamed (w : W1) : List Atom := w.2.1.map fun α => (α.1, α.2.map (lookupD w.2.2))

@[fun_prop] theorem renamed_pt : ComputableInPolyTime renamed encW1 (encList Spec.encAtom) := by
  unfold renamed Spec.encAtom
  polytime

def valB (w : W1) : ℕ := symmCard w.1 (renamed w)

theorem valB_eq (w : W1) : valB w = val w := by
  rw [valB, symmCard_eq, val, renamed]
  congr 2
  ext α
  simp [renameAtom]

@[fun_prop] theorem valB_pt : ComputableInPolyTime valB encW1 encNat := by
  unfold valB
  fun_prop

/-! ## The renaming conditions -/

def dom1B (x : Instance) (w : W1) : List ℕ := w.2.1.flatMap (·.2) ++ x.candidate.answer

def injPair (R : List (ℕ × ℕ)) (a b : ℕ) : Bool := !(lookupD R a == lookupD R b) || (a == b)

def injB (x : Instance) (w : W1) : Bool :=
  (dom1B x w).all fun a => (dom1B x w).all fun b => injPair w.2.2 a b

def mapB (x : Instance) (w : W1) : Bool :=
  decide (x.candidate.answer.map (lookupD w.2.2) = x.query.answer)

theorem injB_iff (x : Instance) (w : W1) :
    injB x w = true ↔ Set.InjOn (lookupD w.2.2) {v | v ∈ dom1 x w} := by
  have hd : dom1B x w = dom1 x w := rfl
  simp only [injB, injPair, hd, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    beq_iff_eq, Set.InjOn, Set.mem_setOf_eq]
  constructor
  · intro h a ha b hb he
    exact (h a ha b hb).resolve_left (not_not.mpr he)
  · intro h a ha b hb
    by_cases he : lookupD w.2.2 a = lookupD w.2.2 b
    · exact Or.inr (h ha hb he)
    · exact Or.inl he

theorem mapB_iff (x : Instance) (w : W1) :
    mapB x w = true ↔ x.candidate.answer.map (lookupD w.2.2) = x.query.answer := by
  simp [mapB]

theorem injPair_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ × ℕ => injPair p.1 p.2.1 p.2.2)
    (encPair encMap (encPair encNat encNat)) encBool := by
  unfold injPair
  polytime

@[fun_prop] theorem injPair_comp {γ : Type} {encIn : γ ↪ List Bool} {R : γ → List (ℕ × ℕ)}
    {f g : γ → ℕ} (hR : ComputableInPolyTime R encIn encMap)
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => injPair (R x) (f x) (g x)) encIn encBool :=
  injPair_pt.comp (hR.prod (hf.prod hg))

@[fun_prop] theorem dom1B_pt : ComputableInPolyTime (fun y : A1 => dom1B y.1 y.2) encA1
    (encList encNat) := by
  unfold dom1B
  polytime

theorem injB_pt : ComputableInPolyTime (fun y : A1 => injB y.1 y.2) encA1 encBool := by
  unfold injB
  polytime

theorem mapB_pt : ComputableInPolyTime (fun y : A1 => mapB y.1 y.2) encA1 encBool := by
  unfold mapB
  polytime

end Upper
