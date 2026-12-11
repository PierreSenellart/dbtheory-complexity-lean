import Proof.Reduction
import Spec
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Membership
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# The hardness reduction is polynomial-time
-/

namespace Hard

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Problem

theorem vid_pt {γ : Type} {enc : γ ↪ List Bool} {L : γ → List ℕ} {v : γ → ℕ}
    (hL : ComputableInPolyTime L enc (encList encNat)) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => vid (L x) (v x)) enc encNat := by
  unfold vid
  have := idxOf (α := ℕ) encNat
  have h2 := unary_to_binary.comp (this.comp (hL.prod hv))
  polytime

theorem node_pt {γ : Type} {enc : γ ↪ List Bool} {j : γ → ℕ}
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => node (j x)) enc encNat := by
  unfold node
  have := unary_to_binary.comp hj
  polytime

theorem kindIs_pt (k' : QBF.Kind) :
    ComputableInPolyTime (fun k => kindIs k k') TQBF.encKind encBool :=
  of_finite _

abbrev encState : List ℕ × List Atom ↪ List Bool := encPair (encList encNat) (encList Spec.encAtom)

abbrev EncIn := (encPair (encPair (encList encNat) encState) (encPair TQBF.encToken encUnary))
abbrev In := (List ℕ × (List ℕ × List Atom)) × (Tok × ℕ)

theorem step_pt : ComputableInPolyTime (fun p : In => step p.1.1 p.1.2 p.2) EncIn encState := by
  have hk (k' : QBF.Kind) : ComputableInPolyTime (fun p : In => kindIs p.2.1.1 k') EncIn encBool :=
    (kindIs_pt k').comp (by polytime)
  have hn : ComputableInPolyTime (fun p : In => node p.2.2) EncIn encNat :=
    node_pt (by polytime)
  have hv : ComputableInPolyTime (fun p : In => vid p.1.1 p.2.1.2) EncIn encNat :=
    vid_pt (by polytime) (by polytime)
  have hst : ComputableInPolyTime (fun p : In => p.1.2.1) EncIn (encList encNat) := by polytime
  have hat : ComputableInPolyTime (fun p : In => p.1.2.2) EncIn (encList Spec.encAtom) := by
    polytime
  have h0 : ComputableInPolyTime (fun p : In => p.1.2.1.headD 0) EncIn encNat := by polytime
  have h1 : ComputableInPolyTime (fun p : In => p.1.2.1.tail.headD 0) EncIn encNat := by polytime
  have b1 : ComputableInPolyTime (fun p : In => (vid p.1.1 p.2.1.2 :: p.1.2.1, p.1.2.2)) EncIn
      encState := by
    polytime
  have b2 (c : ℕ) : ComputableInPolyTime
      (fun p : In => (node p.2.2 :: p.1.2.1, p.1.2.2 ++ [(c, [node p.2.2])])) EncIn encState := by
    polytime
  have b4 : ComputableInPolyTime (fun p : In => (node p.2.2 :: p.1.2.1.tail,
      p.1.2.2 ++ [(5, [p.1.2.1.headD 0, node p.2.2])])) EncIn encState := by
    polytime
  have b5 (c : ℕ) : ComputableInPolyTime (fun p : In => (node p.2.2 :: p.1.2.1.tail.tail,
      p.1.2.2 ++ [(c, [p.1.2.1.headD 0, p.1.2.1.tail.headD 0, node p.2.2])])) EncIn encState := by
    polytime
  unfold step
  exact ite (hk _) b1 (ite (hk _) (b2 3) (ite (hk _) (b2 4) (ite (hk _) b4 (ite (hk _) (b5 6)
    (ite (hk _) (b5 7) (by polytime))))))

/-! ### Size of the scan states -/

/-- Invariant of the scan after `i` steps: at most `i` stack entries and atoms, all small. -/
def Good (Bv i : ℕ) (s : List ℕ × List Atom) : Prop :=
  s.1.length ≤ i ∧ (∀ x ∈ s.1, x < Bv) ∧ s.2.length ≤ i ∧
    ∀ f ∈ s.2, f.1 ≤ 7 ∧ f.2.length ≤ 3 ∧ ∀ x ∈ f.2, x < Bv

theorem good_step {L : List ℕ} {Bv i : ℕ} {s : List ℕ × List Atom} {e : Tok × ℕ}
    (hs : Good Bv i s) (hBv : 0 < Bv) (hL : 2 * L.length < Bv) (he : node e.2 < Bv) :
    Good Bv (i + 1) (step L s e) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hvid : vid L e.1.2 < Bv := by
    have := List.idxOf_le_length (a := e.1.2) (l := L)
    unfold vid; omega
  have hh0 : s.1.headD 0 < Bv := by
    cases h : s.1 with
    | nil => simpa using hBv
    | cons x xs => simpa [h] using h2 x (by simp [h])
  have hh1 : s.1.tail.headD 0 < Bv := by
    cases h : s.1 with
    | nil => simpa using hBv
    | cons x xs =>
      cases xs with
      | nil => simpa using hBv
      | cons y ys => simpa using h2 y (by simp [h])
  have htl : ∀ x ∈ s.1.tail, x < Bv := fun x hx => h2 x (List.mem_of_mem_tail hx)
  have htl2 : ∀ x ∈ s.1.tail.tail, x < Bv := fun x hx =>
    h2 x (List.mem_of_mem_tail (List.mem_of_mem_tail hx))
  unfold step
  split_ifs
  · refine ⟨by simp; omega, ?_, by simp; omega, h4⟩
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exacts [hvid, h2 x hx]
  all_goals first
    | (refine ⟨by simp; omega, ?_, by simp; omega, ?_⟩
       · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
         · exact he
         · first | exact h2 x hx | exact htl x hx | exact htl2 x hx
       · intro f hf; simp only [List.mem_append, List.mem_singleton] at hf
         rcases hf with hf | rfl
         · exact h4 f hf
         · refine ⟨by simp, by simp, ?_⟩
           intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
           rcases hx with rfl | rfl | rfl <;> assumption)
    | (refine ⟨by simp; omega, ?_, by simp; omega, ?_⟩
       · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
         · exact he
         · exact htl x hx
       · intro f hf; simp only [List.mem_append, List.mem_singleton] at hf
         rcases hf with hf | rfl
         · exact h4 f hf
         · refine ⟨by simp, by simp, ?_⟩
           intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
           rcases hx with rfl | rfl <;> assumption)
    | exact ⟨by omega, h2, by omega, h4⟩

theorem good_foldl {L : List ℕ} {Bv : ℕ} (hBv : 0 < Bv) (hL : 2 * L.length < Bv)
    (l : List (Tok × ℕ)) (hl : ∀ e ∈ l, node e.2 < Bv) (i : ℕ) (s : List ℕ × List Atom)
    (hs : Good Bv i s) : Good Bv (i + l.length) (l.foldl (step L) s) := by
  induction l generalizing i s with
  | nil => simpa using hs
  | cons e l ih =>
    rw [List.foldl_cons, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (fun e he => hl e (by simp [he])) _ _
      (good_step hs hBv hL (hl e (by simp)))

theorem size_le_self' (n : ℕ) : n.size ≤ n := Nat.size_le.2 (Nat.lt_two_pow_self)

theorem length_encList_le_of_mem {α : Type} (e : α ↪ List Bool) (k : ℕ) (l : List α)
    (h : ∀ a ∈ l, 2 * (e a).length + 1 ≤ k) : (encList e l).length ≤ l.length * k := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    nlinarith

theorem good_length {Bv i : ℕ} {s : List ℕ × List Atom} (hs : Good Bv i s) :
    (encState s).length ≤ i * (16 * Bv + 39) + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hst : (encList encNat s.1).length ≤ s.1.length * (2 * Bv + 1) :=
    length_encList_le_of_mem _ _ _ fun x hx => by
      have := size_le_self' x; have := h2 x hx; rw [Spec.length_encNat]; omega
  have hat : (encList Spec.encAtom s.2).length ≤ s.2.length * (12 * Bv + 37) := by
    refine length_encList_le_of_mem _ _ _ fun f hf => ?_
    obtain ⟨g1, g2, g3⟩ := h4 f hf
    rw [Spec.length_encAtom]
    have ha : (encList encNat f.2).length ≤ f.2.length * (2 * Bv + 1) :=
      length_encList_le_of_mem _ _ _ fun x hx => by
        have := size_le_self' x; have := g3 x hx; rw [Spec.length_encNat]; omega
    have := size_le_self' f.1
    have : f.2.length * (2 * Bv + 1) ≤ 3 * (2 * Bv + 1) := Nat.mul_le_mul_right _ g2
    omega
  simp only [encState, encPair_apply, List.length_append, length_frame]
  have e1 : s.1.length * (2 * Bv + 1) ≤ i * (2 * Bv + 1) := Nat.mul_le_mul_right _ h1
  have e2 : s.2.length * (12 * Bv + 37) ≤ i * (12 * Bv + 37) := Nat.mul_le_mul_right _ h3
  nlinarith

/-- The tokens of the matrix. -/
theorem tokens_pt : ComputableInPolyTime (fun a : PrenexQBF => a.matrix.tokens) encPrenexQBF
    (encList TQBF.encToken) :=
  TQBF.computableInPolyTime_tokens.comp (encPrenexQBF_matrix_polyTime .id')

theorem vars_pt : ComputableInPolyTime vars encPrenexQBF (encList encNat) := by
  unfold vars
  polytime

theorem zl_pt : ComputableInPolyTime (fun a : PrenexQBF => a.matrix.tokens.reverse.zipIdx 0)
    encPrenexQBF (encList (encPair TQBF.encToken encUnary)) :=
  (zipIdx TQBF.encToken).comp ((listReverse TQBF.encToken).comp tokens_pt)

theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem gadRes_pt : ComputableInPolyTime gadRes encPrenexQBF encState := by
  have hT := tokens_pt.polyBounded_length
  have hV := vars_pt.polyBounded_length
  let T := fun a : PrenexQBF => (encList TQBF.encToken a.matrix.tokens).length
  let V := fun a : PrenexQBF => (encList encNat (vars a)).length
  have hB : PolyBounded (fun a => (encPrenexQBF a).length)
      (fun a => (T a + 1) * (16 * (2 * (V a + T a) + 2) + 39) + 1) := by
    have := ((hT.add (.const 1)).mul ((PolyBounded.const 16).mul
      (((PolyBounded.const 2).mul (hV.add hT)).add (.const 2)) |>.add (.const 39))).add (.const 1)
    exact this
  have h := foldlWith (par := vars) (list := fun a => a.matrix.tokens.reverse.zipIdx 0)
    (init := fun _ => (([] : List ℕ), ([] : List Atom))) (step := step)
    vars_pt zl_pt (const _) step_pt hB (fun a i hi => by
      have hn := length_le_encList TQBF.encToken a.matrix.tokens
      have hL := length_le_encList encNat (vars a)
      have hg := good_foldl (L := vars a) (Bv := 2 * ((vars a).length + a.matrix.tokens.length) + 2)
        (by omega) (by omega) ((a.matrix.tokens.reverse.zipIdx 0).take i) (fun e he => ?_) 0
        ([], []) (by simp [Good])
      · have := good_length hg
        simp only [Nat.zero_add, List.length_take, List.length_zipIdx, List.length_reverse] at this
        refine this.trans ?_
        have hmin : min i a.matrix.tokens.length ≤ T a + 1 := by
          simp only [T]; omega
        have : 16 * (2 * ((vars a).length + a.matrix.tokens.length) + 2) + 39 ≤
            16 * (2 * (V a + T a) + 2) + 39 := by simp only [V, T]; omega
        have := Nat.mul_le_mul hmin this
        omega
      · have := List.mem_of_mem_take he
        have hlt := (List.mem_zipIdx this).2.1
        simp only [List.length_reverse, Nat.zero_add] at hlt
        unfold node
        omega)
  exact h

theorem blk0_pt : ComputableInPolyTime blk0 encPrenexQBF (encList encNat) := by
  unfold blk0; polytime

theorem blk1_pt : ComputableInPolyTime blk1 encPrenexQBF (encList encNat) := by
  unfold blk1; polytime

theorem evars_pt : ComputableInPolyTime evars encPrenexQBF (encList encNat) := by
  have h0 := blk0_pt
  have h1 := blk1_pt
  unfold evars
  polytime

theorem bnd_pt : ComputableInPolyTime bnd encPrenexQBF encUnary := by
  have := vars_pt
  have := tokens_pt
  unfold bnd
  polytime

theorem choiceAtoms_pt : ComputableInPolyTime choiceAtoms encPrenexQBF (encList Spec.encAtom) := by
  have h0 := evars_pt
  have h1 := vars_pt
  have hv : ComputableInPolyTime (fun p : PrenexQBF × ℕ => vid (vars p.1) p.2)
      (encPair encPrenexQBF encNat) encNat := vid_pt (vars_pt.comp (by polytime)) (by polytime)
  unfold choiceAtoms
  polytime

theorem idAtoms_pt {γ : Type} {enc : γ ↪ List Bool} {M : γ → ℕ}
    (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun x => idAtoms (M x)) enc (encList Spec.encAtom) := by
  have hu : ComputableInPolyTime (fun u : ℕ => ((8 + u : ℕ), [u])) encUnary Spec.encAtom := by
    have := unary_to_binary
    polytime
  unfold idAtoms
  exact (map hu).comp (range.comp hM)

theorem idFacts_pt {γ : Type} {enc : γ ↪ List Bool} {M : γ → ℕ}
    (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun x => idFacts (M x)) enc (encList Spec.encAtom) := by
  have hu : ComputableInPolyTime (fun u : ℕ => [((8 + u : ℕ), [0]), ((8 + u : ℕ), [1])])
      encUnary (encList Spec.encAtom) := by
    have := unary_to_binary
    polytime
  unfold idFacts
  exact (flatten _).comp ((map hu).comp (range.comp hM))

theorem body_pt : ComputableInPolyTime body encPrenexQBF (encList Spec.encAtom) := by
  have h1 := gadRes_pt
  have h2 := choiceAtoms_pt
  have h3 := idAtoms_pt bnd_pt
  unfold body
  polytime

theorem red_pt : ComputableInPolyTime red encPrenexQBF Spec.enc := by
  have h1 := body_pt
  have h2 := bnd_pt
  have h3 := evars_pt
  have hs : ComputableInPolyTime (fun a => schemaOf (bnd a)) encPrenexQBF (encList encNat) := by
    unfold schemaOf; polytime
  have hq : ComputableInPolyTime (fun a => (CQ.mk [] (body a))) encPrenexQBF Spec.encCQ :=
    Spec.encCQ_mk_polyTime (const []) h1
  have hp : ComputableInPolyTime (fun a => [posEx (bnd a)]) encPrenexQBF
      (encList Spec.encDataExample) := by
    have := idFacts_pt bnd_pt
    have : ComputableInPolyTime (fun a => posEx (bnd a)) encPrenexQBF Spec.encDataExample :=
      Spec.encDataExample_mk_polyTime (by polytime) (const [])
    polytime
  have hn : ComputableInPolyTime (fun a => [negEx (bnd a)]) encPrenexQBF
      (encList Spec.encDataExample) := by
    have := idFacts_pt bnd_pt
    have : ComputableInPolyTime (fun a => negEx (bnd a)) encPrenexQBF Spec.encDataExample :=
      Spec.encDataExample_mk_polyTime (by polytime) (const [])
    polytime
  have hb : ComputableInPolyTime (fun a => (evars a).length) encPrenexQBF encUnary := by
    polytime
  unfold red
  exact Spec.encInstance_mk_polyTime hs hq hp hn hb

end Hard
