import Proof.SortBits

/-!
# Encodings of tuples, facts and databases given by lists

Word-level descriptions of `Spec.encTuple`, `Spec.encFact` and `Spec.encDatabase` on finite sets
given by lists, and their polynomial-time computability.
-/

open Turing.MultiTapeTM ComputableInPolyTime

namespace Proof

/-- The encoding of the tuple whose graph is the set of pairs of `ps`. -/
def tupleWord (ps : List (ℕ × ℕ)) : List Bool :=
  encList encBits (sortDedupBits (ps.map Spec.encEntry))

/-- The encoding of the fact `(i, ps.toFinset)`. -/
def factWord (i : ℕ) (ps : List (ℕ × ℕ)) : List Bool :=
  frame (encNat i) ++ tupleWord ps

/-- The encoding of the database whose facts have the encodings in `ws`. -/
def dbWord (ws : List (List Bool)) : List Bool := encList encBits (sortDedupBits ws)

theorem encTuple_toFinset (ps : List (ℕ × ℕ)) : Spec.encTuple ps.toFinset = tupleWord ps :=
  encFinsetBy_toFinset _ ps

theorem encFact_toFinset (i : ℕ) (ps : List (ℕ × ℕ)) :
    Spec.encFact (i, ps.toFinset) = factWord i ps := by
  rw [factWord, ← encTuple_toFinset]
  rfl

theorem encDatabase_toFinset (l : List Problem.Fact) :
    Spec.encDatabase l.toFinset = dbWord (l.map Spec.encFact) :=
  encFinsetBy_toFinset _ l

theorem computableInPolyTime_encList_bits :
    ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
      (encList encBits) encBits := of_eq fun _ => rfl

theorem computableInPolyTime_dbWord :
    ComputableInPolyTime dbWord (encList encBits) encBits :=
  computableInPolyTime_encList_bits.comp computableInPolyTime_sortDedupBits

theorem computableInPolyTime_encEntry :
    ComputableInPolyTime (fun p : ℕ × ℕ => Spec.encEntry p) (encPair encNat encNat) encBits :=
  of_eq fun _ => rfl

theorem computableInPolyTime_tupleWord :
    ComputableInPolyTime tupleWord (encList (encPair encNat encNat)) encBits := by
  unfold tupleWord
  exact computableInPolyTime_encList_bits.comp (computableInPolyTime_sortDedupBits.comp
    (mapWithInput (f := fun _ p => Spec.encEntry p) id'
      (computableInPolyTime_encEntry.comp (snd _ _))))

theorem computableInPolyTime_factWord :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => factWord p.1 p.2)
      (encPair encNat (encList (encPair encNat encNat))) encBits := by
  unfold factWord
  exact bitsAppend ((bitsFrame encNat).comp (fst _ _))
    (computableInPolyTime_tupleWord.comp (snd _ _))

end Proof
