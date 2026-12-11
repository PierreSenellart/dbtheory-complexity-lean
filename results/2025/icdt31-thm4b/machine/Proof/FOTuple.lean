import Proof.FOAtom

/-!
# Tuple elements and the binary digits of the timestamps
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO
  Turing.MultiTapeTM

/-! ### The tuple -/

/-- The elements of the tuple, as blocks. -/
def eBlocks (i : Instance) : List (List Tok) := i.tuple.map numToks

/-- The position of the element `t` of the tuple. -/
noncomputable def eStart (i : Instance) (t : ℕ) : ℕ := posS i + 1 + bstart (eBlocks i) t

theorem partC_eq (i : Instance) : partC i = sepJoin (eBlocks i) Tok.eE := rfl

theorem toks_getElem_C (i : Instance) (q : ℕ) :
    (toks i)[posS i + 1 + q]? = (partC i ++ Tok.eT :: partE i)[q]? := by
  have := toks_getElem_B i ((partB i).length + 1 + q)
  rw [if_neg (by omega), if_neg (by omega),
    show (partB i).length + 1 + q - (partB i).length - 1 = q by omega] at this
  rw [← this]; congr 1; simp [posS]; omega

theorem eStart_tuple (i : Instance) : eStart i i.tuple.length = posT i := by
  simp [eStart, posT, partC_eq, length_sepJoin, eBlocks]

theorem toks_eT_at (i : Instance) : (toks i)[posT i]? = some Tok.eT := by
  rw [show posT i = posS i + 1 + (partC i).length by simp [posT], toks_getElem_C]; simp

theorem toks_elem (i : Instance) {t : ℕ} (ht : t < i.tuple.length) {d : ℕ}
    (hd : d < (i.tuple.getD t 0).bits.length) :
    (toks i)[eStart i t + d]? = some (Tok.b ((i.tuple.getD t 0).bits.getD d false)) := by
  have ht' : t < (eBlocks i).length := by simpa [eBlocks] using ht
  have hE : (eBlocks i).getD t [] = numToks (i.tuple.getD t 0) := by
    simp [eBlocks, List.getD_eq_getElem?_getD, ht]
  have hlt := bstart_length_le (eBlocks i) ht'
  rw [hE] at hlt
  have hd' : d < (numToks (i.tuple.getD t 0)).length := by simpa [numToks] using hd
  rw [eStart, Nat.add_assoc, toks_getElem_C, List.getElem?_append_left (by
    rw [partC_eq, length_sepJoin]; omega), partC_eq,
    getElem?_sepJoin_block' _ _ ht' (by rwa [hE]), hE]
  have key : ∀ (l : List Bool) d, d < l.length → (l.map Tok.b)[d]? = some (Tok.b (l.getD d false)) :=
    fun l d h => by simp [List.getD_eq_getElem?_getD, h]
  exact key _ _ hd

theorem toks_elem_end (i : Instance) {t : ℕ} (ht : t < i.tuple.length) :
    (toks i)[eStart i t + (i.tuple.getD t 0).bits.length]? = some Tok.eE := by
  have ht' : t < (eBlocks i).length := by simpa [eBlocks] using ht
  have hE : (eBlocks i).getD t [] = numToks (i.tuple.getD t 0) := by
    simp [eBlocks, List.getD_eq_getElem?_getD, ht]
  have hlt := bstart_length_le (eBlocks i) ht'
  rw [hE] at hlt
  have hlen : (numToks (i.tuple.getD t 0)).length = (i.tuple.getD t 0).bits.length := by
    simp [numToks]
  rw [eStart, Nat.add_assoc, toks_getElem_C, List.getElem?_append_left (by
    rw [partC_eq, length_sepJoin]; omega), partC_eq, ← hlen, ← hE,
    getElem?_sepJoin_sep' _ _ ht']

theorem runAt_elem (i : Instance) {t : ℕ} (ht : t < i.tuple.length) :
    runAt (toks i) (eStart i t) = (i.tuple.getD t 0).bits := by
  refine runAt_eq_of _ _ _ (fun d hd => ?_) (fun x => ?_)
  · rw [toks_elem i ht hd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; rfl
  · rw [toks_elem_end i ht]; simp

theorem eStart_succ (i : Instance) {t : ℕ} (ht : t < i.tuple.length) :
    eStart i (t + 1) = eStart i t + (i.tuple.getD t 0).bits.length + 1 := by
  have ht' : t < (eBlocks i).length := by simpa [eBlocks] using ht
  have hE : (eBlocks i).getD t [] = numToks (i.tuple.getD t 0) := by
    simp [eBlocks, List.getD_eq_getElem?_getD, ht]
  unfold eStart; rw [bstart_succ' _ ht', hE]; simp [numToks]; omega

theorem eStart_le_posT (i : Instance) {t : ℕ} (ht : t ≤ i.tuple.length) : eStart i t ≤ posT i := by
  rw [← eStart_tuple]; unfold eStart
  have := bstart_mono (eBlocks i) (show t ≤ (eBlocks i).length by simpa [eBlocks] using ht)
  simp only [eBlocks, List.length_map] at this ⊢; omega

variable {M : Ordered.Structure tokLang} {i : Instance}

theorem elemPos_iff (hM : RepW M (toks i)) : ∀ (t : ℕ) (f : M),
    ElemPos M t f ↔ t ≤ i.tuple.length ∧ f.val = eStart i t := by
  have hT := posT_lt_size hM
  intro t
  induction t with
  | zero =>
    intro f
    simp only [ElemPos, hM.2, toks_eS, Nat.zero_le, true_and]
    constructor
    · rintro ⟨s, hs, hf⟩; simp [eStart, hf, hs]
    · intro hf; exact ⟨⟨posS i, by simp [posT] at hT; omega⟩, rfl, by simp [eStart] at hf; simp [hf]⟩
  | succ t ih =>
    intro f
    simp only [ElemPos]
    constructor
    · rintro ⟨f', e, hf', hre, hE, hfe⟩
      obtain ⟨ht, hf'⟩ := (ih f').1 hf'
      rw [runEnd_iff hM, hf'] at hre
      rw [hM.2] at hE
      rcases Nat.lt_or_ge t i.tuple.length with h | h
      · rw [runAt_elem i h] at hre
        refine ⟨h, ?_⟩
        rw [eStart_succ i h]; omega
      · have ht' : t = i.tuple.length := by omega
        subst ht'
        rw [eStart_tuple] at hre hf'
        have : runAt (toks i) (posT i) = [] := runAt_eq_of _ _ _ (fun d hd => by simp at hd)
          (fun x => by simp [toks_eT_at])
        rw [this] at hre
        simp only [List.length_nil, Nat.add_zero] at hre
        rw [hre, toks_eT_at] at hE; cases hE
    · rintro ⟨ht, hf⟩
      have ht' : t < i.tuple.length := by omega
      have h1 := eStart_le_posT i (t := t + 1) ht
      have e := eStart_succ i ht'
      refine ⟨⟨eStart i t, by omega⟩, ⟨eStart i t + (i.tuple.getD t 0).bits.length, by omega⟩,
        (ih _).2 ⟨by omega, rfl⟩, (runEnd_iff hM _ _).2 (by simp [runAt_elem i ht']),
        by rw [hM.2]; exact toks_elem_end i ht', by simp only; omega⟩

end Proof
