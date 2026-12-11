import Proof.HardInterp

/-!
# The reduction from Clique: the interpreted structure reads as an instance

For a finite linearly ordered marked graph `A` with minimum `m` and an injective naming
`nm : A → ℕ` of its vertices, the interpreted structure is well formed (`clean_map`) and
reads (`readsWith_map`) as the instance `inst` whose queries are described in
`Proof.HardInterp`.
-/

namespace Proof.Hard

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

local notation "𝕄" => interp.Map A

/-- The number of a relation-symbol tag. -/
def relNum : HT → ℕ
  | .rE => 0
  | .rN => 1
  | .rS => 2
  | _ => 0

section Basic

variable {m : A} (hm : ∀ a, m ≤ a)
include hm

omit [Language.markedGraph.Structure A] in
theorem canon_iff (w : Fin 2 → A) : Canon w ↔ w = fun _ => m := by
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact le_antisymm (h0 m) (hm _)
    · exact le_antisymm (h1 m) (hm _)
  · rintro rfl
    exact ⟨hm, hm⟩

omit hm in
theorem rank_pos0 (w : Fin 2 → A) : rank (A := 𝕄) (HT.pos0, w) = 0 := by
  unfold rank
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨⟨t, w'⟩, -, h⟩
  rw [lt_iff] at h
  exact absurd h.2.1 (by decide)

theorem rank_pos1 : rank (A := 𝕄) (HT.pos1, fun _ => m) = 1 := by
  unfold rank
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨(HT.pos0, fun _ => m), (isPos_iff _ _).mpr ⟨rfl, (canon_iff hm _).mpr rfl⟩,
    (lt_iff _ _ _ _).mpr ⟨rfl, rfl, (canon_iff hm _).mpr rfl, (canon_iff hm _).mpr rfl⟩⟩, ?_⟩
  rintro ⟨⟨t, w⟩, -, h⟩
  rw [lt_iff] at h
  obtain ⟨rfl, -, hc, -⟩ := h
  rw [canon_iff hm] at hc
  subst hc
  rfl

end Basic

section Reads

variable (nm : A → ℕ)

/-- The naming of variables and relation symbols. -/
def ν (x : 𝕄) : ℕ := if x.1 = .var then nm (x.2 0) else relNum x.1

variable {m : A} (hm : ∀ a, m ≤ a) {nm}
include hm


theorem listReads_arg (t : HT) (ht : t.isAtom) (w : Fin 2 → A) (hnm : Function.Injective nm) :
    ListReads (ν nm) (Arg (A := 𝕄) (t, w)) [nm (w 0), nm (w 1)] := by
  refine ⟨fun p x => ?_, fun j hj => ?_⟩
  · obtain ⟨tp, wp⟩ := p
    obtain ⟨tx, wx⟩ := x
    rw [arg_iff, isPos_iff, isVar_iff]
    by_cases hc : Canon wp
    · have hwp := (canon_iff hm wp).mp hc
      subst hwp
      by_cases htx : tx = .var
      · subst htx
        cases tp <;> simp [HT.isPos, rank_pos0, rank_pos1 hm, ht, hc, ν, hnm.eq_iff, eq_comm]
      · simp [htx]
    · simp [hc]
  · have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl
    · refine ⟨(HT.pos0, fun _ => m), (HT.var, fun _ => w 0), ?_, rank_pos0 _⟩
      rw [arg_iff]
      simp [ht, (canon_iff hm _).mpr rfl]
    · refine ⟨(HT.pos1, fun _ => m), (HT.var, fun _ => w 1), ?_, rank_pos1 hm⟩
      rw [arg_iff]
      simp [ht, (canon_iff hm _).mpr rfl]

theorem atomReads_of (t : HT) (ht : t.isAtom) (w : Fin 2 → A) (T : HT) (hT : T.isRel)
    (hrel : ∀ tr wr, RelOf (A := 𝕄) (t, w) (tr, wr) ↔ Canon wr ∧ tr = T)
    (hnm : Function.Injective nm) :
    AtomReads (ν nm) (t, w) ⟨relNum T, [nm (w 0), nm (w 1)]⟩ := by
  refine ⟨fun r => ?_, ⟨(T, fun _ => m), (hrel _ _).mpr ⟨(canon_iff hm _).mpr rfl, rfl⟩⟩,
    listReads_arg hm t ht w hnm⟩
  obtain ⟨tr, wr⟩ := r
  rw [hrel, isRel_iff]
  simp only [ν]
  cases T <;> cases tr <;> simp_all [HT.isRel, relNum]

end Reads

end Proof.Hard
