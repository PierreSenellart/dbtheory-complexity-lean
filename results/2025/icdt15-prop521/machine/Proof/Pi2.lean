import Proof.Wf
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-!
# Membership in `Π₂ᵖ`

`sdi-dist(q, q') ≤ 1/k` iff the input is well formed and, for every assignment `h`, the image
test holds in both directions: if `h(q)` has fewer than `k` facts then `h(head q)` is an answer
of `q'` on `h(q)` (and symmetrically). The universal block guesses `h` (values below the number
of variable occurrences, which loses nothing up to renaming); the existential block guesses the
homomorphism from `q'` into `h(q)` as indices into the variables of `q`.
This is the paper's argument ("co-guessing an instance with fewer than k facts and testing that
q and q' disagree on it"), with the instance taken to be an image `h(q)`.
-/

namespace Proof

open Problem Turing.MultiTapeTM ComputableInPolyTime Spec Cslib.Complexity

/-- The values encoded by a certificate word: a framed list of unary numbers. -/
def decW (w : List Bool) : List ℕ := (Decoder.list Decoder.unary).decode (unframe w)

/-- The assignment encoded by a certificate word. -/
def hOf (x : Instance) (w : List Bool) : ℕ → ℕ := look (vars x.q) (decW w)

/-- The length of the universal certificates. -/
def Nlen (x : Instance) : ℕ := 2 * ((vars x.q).length * (2 * (vars x.q).length + 1)) + 1

/-- The pairs of an instance and a universal certificate passing the image test. -/
def Cset : Set (Instance × List Bool) := {p | Pgood p.1.q p.1.q' p.1.k (hOf p.1 p.2)}

/-- The image test in the direction from `q` to `q'`. -/
def Agree1 : Set Instance := {x | ∀ h, Pgood x.q x.q' x.k h}

theorem sum_le_of_lt {M : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a < M) →
    (l.map fun a => 2 * a + 1).sum ≤ l.length * (2 * M + 1)
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have h2 := sum_le_of_lt l fun b hb => h b (by simp [hb])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem length_encList_unary (l : List ℕ) :
    (encList encUnary l).length = (l.map fun a => 2 * a + 1).sum := by
  rw [length_encList]
  simp

theorem agree1_eq : Agree1 = {x | ∀ w : List Bool, w.length = Nlen x → (x, w) ∈ Cset} := by
  ext x
  simp only [Agree1, Cset, Set.mem_ofPred_eq]
  constructor
  · intro H w _
    exact H _
  · intro H
    refine forall_pgood_of_small fun hl hlen hsmall => ?_
    let e := encList encUnary hl
    have hle : (frame e).length ≤ Nlen x := by
      rw [length_frame, Nlen]
      have := sum_le_of_lt hl hsmall
      rw [hlen] at this
      have he : e.length = (hl.map fun a => 2 * a + 1).sum := length_encList_unary hl
      omega
    have hw := H (frame e ++ List.replicate (Nlen x - (frame e).length) false)
      (by rw [List.length_append, List.length_replicate]; omega)
    have hdec : decW (frame e ++ List.replicate (Nlen x - (frame e).length) false) = hl := by
      rw [decW, unframe_frame_append, Decoder.decode_enc]
    rwa [hOf, hdec] at hw

/-! ### The existential block -/

/-- The check of the existential certificate `jl` for a pair `(x, w)`. -/
def checkF (p : (Instance × List Bool) × List ℕ) : Bool :=
  !(decide (cardF p.1.1.q (hOf p.1.1 p.1.2) < p.1.1.k)) || chk p.1.1.q p.1.1.q' (hOf p.1.1 p.1.2) p.2

theorem polyTime_decW : ComputableInPolyTime decW encBits (encList encUnary) :=
  (Decoder.list Decoder.unary).computableInPolyTime.comp ComputableInPolyTime.unframe

theorem polyTime_checkF :
    ComputableInPolyTime checkF (encPair (encPair Spec.enc encBits) (encList encUnary)) encBool := by
  have hx : ComputableInPolyTime (fun p : (Instance × List Bool) × List ℕ => p.1.1)
      (encPair (encPair Spec.enc encBits) (encList encUnary)) Spec.enc := (fst _ _).fst'
  have hq : ComputableInPolyTime (fun p : (Instance × List Bool) × List ℕ => p.1.1.q)
      (encPair (encPair Spec.enc encBits) (encList encUnary)) encCQ := encInstance_q_polyTime hx
  have hq' : ComputableInPolyTime (fun p : (Instance × List Bool) × List ℕ => p.1.1.q')
      (encPair (encPair Spec.enc encBits) (encList encUnary)) encCQ := encInstance_q'_polyTime hx
  have hk : ComputableInPolyTime (fun p : (Instance × List Bool) × List ℕ => p.1.1.k)
      (encPair (encPair Spec.enc encBits) (encList encUnary)) encUnary := encInstance_k_polyTime hx
  have hhl : ComputableInPolyTime (fun p : (Instance × List Bool) × List ℕ => decW p.1.2)
      (encPair (encPair Spec.enc encBits) (encList encUnary)) (encList encUnary) :=
    polyTime_decW.comp (fst _ _).snd'
  unfold checkF hOf
  exact bool_or' (bool_not.comp (unary_lt' (polyTime_cardF
      (par := fun p : (Instance × List Bool) × List ℕ => (vars p.1.1.q, decW p.1.2))
      (q := fun p : (Instance × List Bool) × List ℕ => p.1.1.q)
      ((polyTime_vars.comp hq).prod hhl) hq) hk))
    (polyTime_chk hq hq' hhl (snd _ _))

theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem vars_le_encCQ (q : CQ) : (vars q).length ≤ (encCQ q).length := by
  rw [length_encCQ, vars, List.length_append, List.length_flatMap]
  have h1 := length_le_encList encNat q.head
  have h2 : (q.body.map fun α => α.args.length).sum ≤ (encList encAtom q.body).length := by
    rw [length_encList]
    induction q.body with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := length_le_encList encNat a.args
      have := length_encAtom a
      omega
  omega

theorem vars_le_enc (x : Instance) :
    (vars x.q).length ≤ (Spec.enc x).length ∧ (vars x.q').length ≤ (Spec.enc x).length := by
  have h1 := vars_le_encCQ x.q
  have h2 := vars_le_encCQ x.q'
  have := length_enc x
  constructor <;> omega

theorem cset_mem_NP : Cset ∈ NP (encPair Spec.enc encBits) := by
  refine mem_NP_of_check (Decoder.list Decoder.unary) (check := checkF)
    (p := Polynomial.X * (2 * Polynomial.X + 1)) polyTime_checkF ?_ ?_
  · rintro ⟨x, w⟩ jl hc
    simp only [checkF, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    intro hcard
    rcases hc with hc | hc
    · exact absurd (cardF_eq _ _ ▸ hcard) hc
    · exact chk_sound hc
  · rintro ⟨x, w⟩ hP
    by_cases hcard : (img x.q (hOf x w)).card < x.k
    · obtain ⟨jl, hjl, hlen, hle⟩ := chk_complete (hP hcard)
      simp only at hlen hle
      refine ⟨jl, by simp [checkF, hjl], ?_⟩
      have hb := vars_le_enc x
      have hL : (Spec.enc x).length + 1 ≤ (encPair Spec.enc encBits (x, w)).length := by
        simp
        omega
      have hs := sum_le_of_lt (M := (vars x.q).length + 1) jl fun j hj => by
        have := hle j hj
        omega
      rw [length_encList_unary]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      set L := (encPair Spec.enc encBits (x, w)).length
      have h1 : jl.length ≤ L := by omega
      have h2 : 2 * ((vars x.q).length + 1) + 1 ≤ 2 * L + 1 := by omega
      calc (jl.map fun a => 2 * a + 1).sum ≤ jl.length * (2 * ((vars x.q).length + 1) + 1) := hs
        _ ≤ L * (2 * L + 1) := Nat.mul_le_mul h1 h2
    · refine ⟨[], ?_, by simp⟩
      simp [checkF, ← cardF_eq] at hcard ⊢
      exact Or.inl hcard

end Proof

namespace Proof

open Problem Turing.MultiTapeTM ComputableInPolyTime Spec Cslib.Complexity

theorem cset_mem_PiP : Cset ∈ PiP 2 (encPair Spec.enc encBits) := by
  have h : Cset ∈ SigmaP 1 (encPair Spec.enc encBits) := by
    rw [SigmaP_one]
    exact cset_mem_NP
  exact SigmaP_subset_PiP_succ 1 h

theorem polyTime_Nlen : ComputableInPolyTime Nlen Spec.enc encUnary := by
  have hM : ComputableInPolyTime (fun x : Instance => (vars x.q).length) Spec.enc encUnary :=
    (length_list encNat).comp (polyTime_vars.comp (encInstance_q_polyTime id'))
  unfold Nlen
  exact unary_add' (unary_mul' (const 2) (unary_mul' hM
    (unary_add' (unary_mul' (const 2) hM) (const 1)))) (const 1)

theorem agree1_mem : Agree1 ∈ PiP 2 Spec.enc := by
  rw [agree1_eq]
  exact mem_PiP_of_forall_length (by norm_num) polyTime_Nlen cset_mem_PiP

/-- Exchanging the two queries. -/
def swapI (x : Instance) : Instance := ⟨x.q', x.q, x.k⟩

theorem polyTime_swapI : ComputableInPolyTime swapI Spec.enc Spec.enc :=
  encInstance_mk_polyTime (encInstance_q'_polyTime id') (encInstance_q_polyTime id')
    (encInstance_k_polyTime id')

theorem agree2_mem : {x : Instance | ∀ h, Pgood x.q' x.q x.k h} ∈ PiP 2 Spec.enc :=
  PolyTimeReducible.mem_PiP ⟨swapI, polyTime_swapI, fun _ => Iff.rfl⟩ agree1_mem

theorem wf_mem : {x : Instance | WellFormed x.q x.q'} ∈ PiP 2 Spec.enc := by
  have h : {x : Instance | WellFormed x.q x.q'} ∈ PiP 0 Spec.enc := by
    rw [PiP_zero]
    exact ⟨wfB, polyTime_wfB, fun x => (wfB_iff x).symm⟩
  exact PiP_mono (Nat.zero_le 2) h

/-- **Membership in `Π₂ᵖ`** of testing `sdi-dist(q, q') ≤ 1/k`. -/
theorem mem_PiP2 : {i | IsYes i} ∈ PiP 2 Spec.enc := by
  have heq : {i | IsYes i} = {x : Instance | WellFormed x.q x.q'} ∩
      (Agree1 ∩ {x : Instance | ∀ h, Pgood x.q' x.q x.k h}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isYes_iff, agree_iff, Agree1]
  rw [heq]
  exact inter_mem_PiP wf_mem (inter_mem_PiP agree1_mem agree2_mem)

end Proof
