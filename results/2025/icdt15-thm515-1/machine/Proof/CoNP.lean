import Proof.WitSize
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# The universal part of the verifier is in coNP
-/

namespace Memb

open Turing.MultiTapeTM ComputableInPolyTime Problem Cslib.Complexity

abbrev Cert := ℕ × List (ℕ × ℕ)
abbrev encCert : Cert ↪ List Bool := encPair encUnary encMap

def certDecoder : Decoder encCert := .pair .unary (.list (.pair .nat .nat))

def noEx : DataExample := ⟨[], []⟩

/-- Refutations of the coNP part: a non-surjective endomorphism of `C₁` (tag `0`) or of `J`
(tag `1`), or a homomorphism from `J` to the negative example number `t - 2`. -/
def ccheck (q : (Instance × Wit) × Cert) : Bool :=
  if decide (q.2.1 = 0) then
    isHomB q.1.2.1 q.1.1.query.answer q.1.2.1 q.1.1.query.answer q.2.2 && notSurjB q.1.2.1 q.2.2
  else if decide (q.2.1 = 1) then
    isHomB q.1.2.2.1 q.1.1.query.answer q.1.2.2.1 q.1.1.query.answer q.2.2 &&
      notSurjB q.1.2.2.1 q.2.2
  else
    decide (q.2.1 - 2 < q.1.1.neg.length) &&
      isHomB q.1.2.2.1 q.1.1.query.answer (q.1.1.neg.getD (q.2.1 - 2) noEx).facts
        (q.1.1.neg.getD (q.2.1 - 2) noEx).tuple q.2.2

abbrev encIW : Instance × Wit ↪ List Bool := encPair Spec.enc encWit

theorem ccheck_pt : ComputableInPolyTime ccheck (encPair encIW encCert) encBool := by
  have hx : ComputableInPolyTime (fun q : (Instance × Wit) × Cert => q.1.1)
      (encPair encIW encCert) Spec.enc := by polytime
  have hC : ComputableInPolyTime (fun q : (Instance × Wit) × Cert => q.1.2.1)
      (encPair encIW encCert) (encList Spec.encAtom) := by polytime
  have hJ : ComputableInPolyTime (fun q : (Instance × Wit) × Cert => q.1.2.2.1)
      (encPair encIW encCert) (encList Spec.encAtom) := by polytime
  have ht : ComputableInPolyTime (fun q : (Instance × Wit) × Cert => q.2.1)
      (encPair encIW encCert) encUnary := by polytime
  have hm : ComputableInPolyTime (fun q : (Instance × Wit) × Cert => q.2.2)
      (encPair encIW encCert) encMap := by polytime
  have ha := answer_pt.comp hx
  have hn := neg_pt.comp hx
  have hi : ComputableInPolyTime (fun q : (Instance × Wit) × Cert => q.2.1 - 2)
      (encPair encIW encCert) encUnary := unary_sub' ht (const 2)
  have he : ComputableInPolyTime (fun q : (Instance × Wit) × Cert =>
      q.1.1.neg.getD (q.2.1 - 2) noEx) (encPair encIW encCert) Spec.encDataExample :=
    listGetDWithInput hn hi noEx
  have c0 : ComputableInPolyTime (fun q : (Instance × Wit) × Cert => decide (q.2.1 = 0))
      (encPair encIW encCert) encBool := decide_eq' ht (const 0)
  have c1 : ComputableInPolyTime (fun q : (Instance × Wit) × Cert => decide (q.2.1 = 1))
      (encPair encIW encCert) encBool := decide_eq' ht (const 1)
  have c2 : ComputableInPolyTime (fun q : (Instance × Wit) × Cert =>
      decide (q.2.1 - 2 < q.1.1.neg.length)) (encPair encIW encCert) encBool :=
    unary_lt.comp (hi.prod (by polytime))
  have b0 := bool_and' (isHomB_pt' hC ha hC ha hm) (notSurjB_pt.comp (hC.prod hm))
  have b1 := bool_and' (isHomB_pt' hJ ha hJ ha hm) (notSurjB_pt.comp (hJ.prod hm))
  have b2 := bool_and' c2 (isHomB_pt' hJ ha (Spec.encDataExample_facts_polyTime he)
    (Spec.encDataExample_tuple_polyTime he) hm)
  unfold ccheck
  exact ite c0 b0 (ite c1 b1 b2)

theorem not_isCore_of {I : List Atom} {a : List ℕ} {m : List (ℕ × ℕ)}
    (hm : isHomB I a I a m = true) (hs : notSurjB I m = true) : ¬ IsCore I.toFinset a := by
  intro hc
  obtain ⟨v, hv, hns⟩ := notSurjB_iff.1 hs
  obtain ⟨u, hu, he⟩ := hc _ (isHomB_iff.1 hm) v hv
  exact hns u hu he

theorem ccheck_sound {p : Instance × Wit} {c : Cert} (h : ccheck (p, c) = true) :
    ¬ CoPart p.1 p.2 := by
  rintro ⟨h0, h1, h2⟩
  unfold ccheck at h
  split_ifs at h with ht0 ht1
  · rw [Bool.and_eq_true] at h
    exact not_isCore_of h.1 h.2 h0
  · rw [Bool.and_eq_true] at h
    exact not_isCore_of h.1 h.2 h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlt, hh⟩ := h
    have hmem : p.1.neg.getD (c.1 - 2) noEx ∈ p.1.neg := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    exact h2 _ hmem ⟨_, isHomB_iff.1 hh⟩

theorem length_adomL_le_enc (I : List Atom) :
    (adomL I).length ≤ (encList Spec.encAtom I).length := by
  induction I with
  | nil => simp [adomL]
  | cons f I ih =>
    simp only [adomL, List.flatMap_cons, List.length_append, encList_cons, length_frame] at ih ⊢
    have := arity_le f
    omega

theorem size_le_adomL_enc {I : List Atom} {u : ℕ} (hu : u ∈ adomL I) :
    u.size ≤ (encList Spec.encAtom I).length := by
  obtain ⟨f, hf, huf⟩ := mem_adomL.1 hu
  have := size_le_of_mem_atom huf
  have := length_le_encList_of_mem Spec.encAtom hf
  omega

theorem length_le_encList_nat (l : List ℕ) : l.length ≤ (encList encNat l).length :=
  length_le_encList' _ _

theorem size_le_encList_nat {l : List ℕ} {u : ℕ} (hu : u ∈ l) : u.size ≤ (encList encNat l).length := by
  have := length_le_encList_of_mem encNat hu
  rw [Spec.length_encNat] at this; omega

noncomputable def cPoly : Polynomial ℕ := 20 * (Polynomial.X + 1) ^ 2

theorem cPoly_eval (n : ℕ) : cPoly.eval n = 20 * (n + 1) ^ 2 := by simp [cPoly]

theorem cert_size {t L : ℕ} {m : List (ℕ × ℕ)} (ht : t ≤ L) (hm : m.length ≤ 2 * L)
    (hp : ∀ p ∈ m, p.1.size ≤ L ∧ p.2.size ≤ L) : (encCert (t, m)).length ≤ 20 * (L + 1) ^ 2 := by
  simp only [encCert, encPair_apply, List.length_append, length_frame, encUnary_apply,
    List.length_replicate]
  have := encList_le (encPair encNat encNat) m (3 * L + 1) fun p hp' =>
    encPairNat_le p L (hp p hp').1 (hp p hp').2
  have h2 := Nat.mul_le_mul_right (2 * (3 * L + 1) + 1) hm
  have e : 20 * (L + 1) ^ 2 = 20 * L ^ 2 + 40 * L + 20 := by ring
  have e3 : (encMap m).length = (encList (encPair encNat encNat) m).length := rfl
  have e2 : 2 * L * (2 * (3 * L + 1) + 1) = 12 * L ^ 2 + 6 * L := by ring
  omega

theorem ccheck_complete {p : Instance × Wit} (h : ¬ CoPart p.1 p.2) :
    ∃ c : Cert, ccheck (p, c) = true ∧ (encCert c).length ≤ cPoly.eval (encIW p).length := by
  obtain ⟨x, W⟩ := p
  rw [cPoly_eval]
  set L := (encIW (x, W)).length with hL
  have hLx : (Spec.enc x).length + 1 ≤ L := by
    simp only [hL, encIW, encPair_apply, List.length_append, length_frame]; omega
  have hL1 : 1 ≤ L := by omega
  replace hLx : (Spec.enc x).length ≤ L - 1 := by omega
  have hLW : (encWit W).length ≤ L := by
    simp only [hL, encIW, encPair_apply, List.length_append, length_frame]; omega
  have hW1 : (encList Spec.encAtom W.1).length ≤ L := by
    refine le_trans ?_ hLW
    simp only [encWit, encPair_apply, List.length_append, length_frame]; omega
  have hW2 : (encList Spec.encAtom W.2.1).length ≤ L := by
    refine le_trans ?_ hLW
    simp only [encWit, encPair_apply, List.length_append, length_frame]; omega
  have hA : (encList encNat x.query.answer).length ≤ L := (answer_le x).trans (by omega)
  have hAl := length_le_encList_nat x.query.answer
  -- the three cases
  simp only [CoPart, not_and_or, not_forall, not_not] at h
  rcases h with h | h | ⟨e, he, hhom⟩
  · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := not_isCore_iff.1 h
    refine ⟨(0, m), by simp [ccheck, hm1, hm2], cert_size (by omega) ?_ fun q hq => ?_⟩
    · rw [hm3, List.length_append]
      have := length_adomL_le_enc W.1; omega
    · have hs : ∀ u ∈ adomL W.1 ++ x.query.answer, u.size ≤ L := by
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact (size_le_adomL_enc hu).trans hW1
        · exact (size_le_encList_nat hu).trans hA
      exact ⟨hs _ (hm4 q hq).1, hs _ (hm4 q hq).2⟩
  · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := not_isCore_iff.1 h
    refine ⟨(1, m), by simp [ccheck, hm1, hm2], cert_size (by omega) ?_ fun q hq => ?_⟩
    · rw [hm3, List.length_append]
      have := length_adomL_le_enc W.2.1; omega
    · have hs : ∀ u ∈ adomL W.2.1 ++ x.query.answer, u.size ≤ L := by
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact (size_le_adomL_enc hu).trans hW2
        · exact (size_le_encList_nat hu).trans hA
      exact ⟨hs _ (hm4 q hq).1, hs _ (hm4 q hq).2⟩
  · obtain ⟨m, hm1, hm3, hm4⟩ := homTo_iff.1 hhom
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hnegl : x.neg.length ≤ L - 1 :=
      (length_le_encList' _ _).trans ((neg_le x).trans hLx)
    have hex : x.neg[i] ∈ x.pos ++ x.neg := List.mem_append_right _ (List.getElem_mem hi)
    refine ⟨(i + 2, m), ?_, cert_size (by omega) ?_ fun q hq => ?_⟩
    · have e0 : decide (i + 2 = 0) = false := by simp
      have e1 : decide (i + 2 = 1) = false := by simp
      have e2 : i + 2 - 2 = i := by omega
      simp only [ccheck, e0, e1, e2, Bool.false_eq_true, ↓reduceIte, decide_eq_true hi,
        Bool.true_and, List.getD_eq_getElem _ _ hi]
      exact hm1
    · rw [hm3, List.length_append]
      have := length_adomL_le_enc W.2.1; omega
    · constructor
      · rcases List.mem_append.1 (hm4 q hq).1 with hu | hu
        · exact (size_le_adomL_enc hu).trans hW2
        · exact (size_le_encList_nat hu).trans hA
      · rcases List.mem_append.1 (hm4 q hq).2 with hu | hu
        · obtain ⟨f, hf, huf⟩ := mem_adomL.1 hu
          exact (size_le_of_mem_atom huf).trans ((atom_le x (.inr ⟨_, hex, hf⟩)).trans
            (by omega))
        · exact (size_le_encList_nat hu).trans ((tuple_le x hex).trans (by omega))

theorem coPart_mem_coNP : {p : Instance × Wit | CoPart p.1 p.2} ∈ coNP encIW := by
  rw [mem_coNP]
  exact mem_NP_of_check (p := cPoly) certDecoder ccheck_pt
    (fun p c h => ccheck_sound h) (fun p hp => ccheck_complete hp)

end Memb
