import Proof.VerPoly2

/-!
# Evaluation of token streams in polynomial time
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard

section Fold

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem length_encList_bool_cons (b : Bool) (l : List Bool) :
    (encList encBool (b :: l)).length = (encList encBool l).length + 3 := by
  rw [encList_cons, List.length_append]
  have : (frame (encBool b)).length = 3 := by cases b <;> rfl
  omega

theorem length_encList_bool_tail (l : List Bool) :
    (encList encBool l.tail).length ≤ (encList encBool l).length := by
  cases l with
  | nil => simp
  | cons b l => rw [List.tail_cons, length_encList_bool_cons]; omega

theorem p_stepC {f : γ → ℕ × Cmp × ℕ × ℕ → Bool}
    (hf : ComputableInPolyTime (fun p : γ × (ℕ × Cmp × ℕ × ℕ) => f p.1 p.2)
      (encPair encIn encAtom) encBool) :
    ComputableInPolyTime (fun p : (γ × List Bool) × CTok => stepC (f p.1.1) p.1.2 p.2)
      (encPair (encPair encIn (encList encBool)) encCTok) (encList encBool) := by
  unfold stepC
  have hst : ComputableInPolyTime (fun q : (γ × List Bool) × Unit => q.1.2)
      (encPair (encPair encIn (encList encBool)) encUnit) (encList encBool) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have h0 : ComputableInPolyTime (fun q : (γ × List Bool) × Unit => true :: q.1.2)
      (encPair (encPair encIn (encList encBool)) encUnit) (encList encBool) := by fun_prop
  have h1 : ComputableInPolyTime (fun q : (γ × List Bool) × (ℕ × Cmp × ℕ × ℕ) =>
      f q.1.1 q.2 :: q.1.2) (encPair (encPair encIn (encList encBool)) encAtom)
      (encList encBool) := by
    have : ComputableInPolyTime (fun q : (γ × List Bool) × (ℕ × Cmp × ℕ × ℕ) => f q.1.1 q.2)
        (encPair (encPair encIn (encList encBool)) encAtom) encBool :=
      hf.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
    have h2 : ComputableInPolyTime (fun q : (γ × List Bool) × (ℕ × Cmp × ℕ × ℕ) => q.1.2)
        (encPair (encPair encIn (encList encBool)) encAtom) (encList encBool) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.cons encBool).comp (this.prod h2)
  have h2 : ComputableInPolyTime (fun q : (γ × List Bool) × Unit =>
      (q.1.2.headD false && q.1.2.tail.headD false) :: q.1.2.tail.tail)
      (encPair (encPair encIn (encList encBool)) encUnit) (encList encBool) := by fun_prop
  have h3 : ComputableInPolyTime (fun q : (γ × List Bool) × Unit =>
      (q.1.2.headD false || q.1.2.tail.headD false) :: q.1.2.tail.tail)
      (encPair (encPair encIn (encList encBool)) encUnit) (encList encBool) := by fun_prop
  exact encCTok_elim_polyTime h0 h1 h2 h3

theorem p_evalCT {f : γ → ℕ × Cmp × ℕ × ℕ → Bool} {toks : γ → List CTok}
    (hf : ComputableInPolyTime (fun p : γ × (ℕ × Cmp × ℕ × ℕ) => f p.1 p.2)
      (encPair encIn encAtom) encBool)
    (ht : ComputableInPolyTime toks encIn (encList encCTok)) :
    ComputableInPolyTime (fun x => evalCT (f x) (toks x)) encIn encBool := by
  unfold evalCT
  have hfold : ComputableInPolyTime (fun x => ((toks x).reverse.foldl (stepC (f x)) []))
      encIn (encList encBool) :=
    ComputableInPolyTime.foldlWithInput_of_bounded_growth (growth := fun _ => 3)
      (ComputableInPolyTime.const _)
      ⟨(ComputableInPolyTime.listReverse encCTok).comp ht, p_stepC hf, inferInstance,
        inferInstance⟩
      ⟨PolyBounded.const 3, fun x st t _ => by
        unfold stepC
        cases t <;> simp only [encCTok_elim, encCTok_toSum, Sum.elim_inl, Sum.elim_inr,
          length_encList_bool_cons] <;>
          first | omega | (have h1 := length_encList_bool_tail st; have h2 :=
            length_encList_bool_tail st.tail; omega)⟩
  exact (ComputableInPolyTime.headD (encA := encBool) false).comp hfold

theorem p_stepP {f : γ → ℕ → Bool} {g : γ → ℕ × Cmp × ℤ × ℕ → Bool}
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encNat) encBool)
    (hg : ComputableInPolyTime (fun p : γ × (ℕ × Cmp × ℤ × ℕ) => g p.1 p.2)
      (encPair encIn encAttr) encBool) :
    ComputableInPolyTime (fun p : (γ × List Bool) × PTok => stepP (f p.1.1) (g p.1.1) p.1.2 p.2)
      (encPair (encPair encIn (encList encBool)) encPTok) (encList encBool) := by
  unfold stepP
  have h0 : ComputableInPolyTime (fun q : (γ × List Bool) × Unit => true :: q.1.2)
      (encPair (encPair encIn (encList encBool)) encUnit) (encList encBool) := by fun_prop
  have h1 : ComputableInPolyTime (fun q : (γ × List Bool) × ℕ => f q.1.1 q.2 :: q.1.2)
      (encPair (encPair encIn (encList encBool)) encNat) (encList encBool) := by
    have : ComputableInPolyTime (fun q : (γ × List Bool) × ℕ => f q.1.1 q.2)
        (encPair (encPair encIn (encList encBool)) encNat) encBool :=
      hf.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
    have h2 : ComputableInPolyTime (fun q : (γ × List Bool) × ℕ => q.1.2)
        (encPair (encPair encIn (encList encBool)) encNat) (encList encBool) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.cons encBool).comp (this.prod h2)
  have h2 : ComputableInPolyTime (fun q : (γ × List Bool) × (ℕ × Cmp × ℤ × ℕ) =>
      g q.1.1 q.2 :: q.1.2) (encPair (encPair encIn (encList encBool)) encAttr)
      (encList encBool) := by
    have : ComputableInPolyTime (fun q : (γ × List Bool) × (ℕ × Cmp × ℤ × ℕ) => g q.1.1 q.2)
        (encPair (encPair encIn (encList encBool)) encAttr) encBool :=
      hg.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
    have h2 : ComputableInPolyTime (fun q : (γ × List Bool) × (ℕ × Cmp × ℤ × ℕ) => q.1.2)
        (encPair (encPair encIn (encList encBool)) encAttr) (encList encBool) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.cons encBool).comp (this.prod h2)
  have h3 : ComputableInPolyTime (fun q : (γ × List Bool) × Unit =>
      (q.1.2.headD false && q.1.2.tail.headD false) :: q.1.2.tail.tail)
      (encPair (encPair encIn (encList encBool)) encUnit) (encList encBool) := by fun_prop
  have h4 : ComputableInPolyTime (fun q : (γ × List Bool) × Unit =>
      (!q.1.2.headD false) :: q.1.2.tail)
      (encPair (encPair encIn (encList encBool)) encUnit) (encList encBool) := by fun_prop
  exact encPTok_elim_polyTime h0 h1 h2 h3 h4

theorem p_evalPT {f : γ → ℕ → Bool} {g : γ → ℕ × Cmp × ℤ × ℕ → Bool} {toks : γ → List PTok}
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encNat) encBool)
    (hg : ComputableInPolyTime (fun p : γ × (ℕ × Cmp × ℤ × ℕ) => g p.1 p.2)
      (encPair encIn encAttr) encBool)
    (ht : ComputableInPolyTime toks encIn (encList encPTok)) :
    ComputableInPolyTime (fun x => evalPT (f x) (g x) (toks x)) encIn encBool := by
  unfold evalPT
  have hfold : ComputableInPolyTime (fun x => ((toks x).reverse.foldl (stepP (f x) (g x)) []))
      encIn (encList encBool) :=
    ComputableInPolyTime.foldlWithInput_of_bounded_growth (growth := fun _ => 3)
      (ComputableInPolyTime.const _)
      ⟨(ComputableInPolyTime.listReverse encPTok).comp ht, p_stepP hf hg, inferInstance,
        inferInstance⟩
      ⟨PolyBounded.const 3, fun x st t _ => by
        unfold stepP
        cases t <;> simp only [encPTok_elim, encPTok_toSum, Sum.elim_inl, Sum.elim_inr,
          length_encList_bool_cons] <;>
          first | omega | (have h1 := length_encList_bool_tail st; have h2 :=
            length_encList_bool_tail st.tail; omega)⟩
  exact (ComputableInPolyTime.headD (encA := encBool) false).comp hfold

end Fold

end Memb
