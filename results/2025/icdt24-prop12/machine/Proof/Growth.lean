import Proof.Arith
import Proof.CheckCost

/-!
# Growth bounds for the folds of the verifier
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

theorem lookup_cases (E : List Entry) (l : List Bool) :
    lookup E l = [] ∨ ∃ e ∈ E, lookup E l = e.2 := by
  unfold lookup
  generalize hF : (E.filter fun e => e.1 == l) = F
  cases F with
  | nil => left; rfl
  | cons e rest =>
    right
    have he : e ∈ E := (List.mem_filter.1 (hF ▸ List.mem_cons_self)).1
    exact ⟨e, he, rfl⟩

theorem lookup_len (E : List Entry) (l : List Bool) :
    (encList (encList encTTok) (lookup E l)).length ≤ (encList encE E).length := by
  rcases lookup_cases E l with h | ⟨e, he, h⟩
  · rw [h]; simp
  · rw [h]
    have := length_le_encList_of_mem encE he
    have h2 : (encE e).length = 2 * e.1.length + 1 + (encList (encList encTTok) e.2).length := by
      simp [encE]
    omega

theorem headD_len (L : List (List TTok)) :
    (encList encTTok (L.headD [(0, 0)])).length ≤ (encList (encList encTTok) L).length + 3 := by
  cases L with
  | nil => simp [frame]
  | cons a L =>
    simp only [List.headD_cons, length_encList_cons]
    omega

theorem nodeLabel_len (E : List Entry) (l : List Bool) :
    (encNat (nodeLabel E l)).length ≤ (encList encE E).length + l.length := by
  unfold nodeLabel
  split
  · have h1 := lookup_len E l
    set L := lookup E l
    have h2 : (encNat (((L.headD []).headD (0, 0)).1)).length ≤
        (encList (encList encTTok) L).length := by
      cases L with
      | nil => simp
      | cons a L =>
        cases a with
        | nil => simp
        | cons t a =>
          simp only [List.headD_cons, length_encList_cons, encTTok, encPair_apply,
            List.length_append, length_frame]
          omega
    omega
  · have := length_encNat_ofBits_le (l.drop 2)
    simp only [List.length_drop] at this
    omega

theorem buildTree_growth (lab : ℕ) (st : Stack) (k : ℕ) :
    (encList (encList (encList encTTok)) ([buildTree lab (st.take k)] :: st.drop k)).length ≤
      (encList (encList (encList encTTok)) st).length + 16 * Nat.size lab + 40 := by
  have hst : st = st.take k ++ st.drop k := (List.take_append_drop k st).symm
  generalize st.take k = K at hst ⊢
  generalize st.drop k = R at hst ⊢
  subst hst
  rw [length_encList_append, length_encList_cons, length_encList_cons, encList_nil,
    List.length_nil, buildTree, length_encList_cons, encPair_apply, List.length_append,
    length_frame, length_encNat', length_encNat']
  dsimp only
  have h1 := length_encList_flatten encTTok K.flatten
  have h2 := length_encList' (encList encTTok) K.flatten
  have h3 := length_encList_flatten (encList encTTok) K
  have h4 := length_encList' (encList (encList encTTok)) K
  have h5 := four_size_le K.flatten.length
  omega

theorem istep_growth (E : List Entry) (st : Stack) (tok : PTok) :
    (encList (encList (encList encTTok)) (istep E st tok)).length ≤
      (encList (encList (encList encTTok)) st).length +
        16 * ((encList encE E).length + tok.1.length) + 60 := by
  unfold istep
  split
  · have := lookup_len E tok.1
    simp only [length_encList_cons]
    omega
  split
  · have h1 := lookup_len E tok.1
    have h2 := headD_len (lookup E tok.1)
    simp only [length_encList_cons, encList_nil, List.length_nil]
    omega
  · have h1 := nodeLabel_len E tok.1
    have h2 := buildTree_growth (nodeLabel E tok.1) st tok.2
    rw [length_encNat'] at h1
    rw [takeB_eq, dropB_eq]
    omega

theorem vstep_growth (s : ℕ × Bool) (k : ℕ) :
    (encPair encNat encBool (vstep s k)).length ≤
      (encPair encNat encBool s).length + 2 * (encNat k).length + 2 := by
  simp only [vstep, encPair_apply, List.length_append, length_frame, length_encNat']
  have h1 := size_add_le (s.1 - 1) k
  have h2 : Nat.size (s.1 - 1) ≤ Nat.size s.1 := size_mono (by omega)
  have h3 : (encBool (s.2 && decide (0 < s.1))).length = (encBool s.2).length := rfl
  omega

end Proof
