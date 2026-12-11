import Spec
import Proof.HardMain
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# The hardness reduction runs in polynomial time
-/

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity Problem

namespace Hard

attribute [fun_prop] Spec.encInstance_mk_polyTime Spec.encCQ_mk_polyTime Spec.encExample_mk_polyTime

theorem tokens_pt : ComputableInPolyTime (fun φ : QBF ℕ => φ.tokens) encQBF (encList TQBF.encToken) :=
  ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' (fun _ => rfl)

@[fun_prop] theorem toks_pt : ComputableInPolyTime toks encPrenexQBF (encList TQBF.encToken) := by
  unfold toks
  have := tokens_pt
  fun_prop

@[fun_prop] theorem Xs_pt : ComputableInPolyTime Xs encPrenexQBF (encList encNat) :=
  ComputableInPolyTime.listHeadDWithInput (encPrenexQBF_blocks_polyTime ComputableInPolyTime.id') (ComputableInPolyTime.const [])

@[fun_prop] theorem Ys_pt : ComputableInPolyTime Ys encPrenexQBF (encList encNat) :=
  ComputableInPolyTime.listHeadDWithInput ((ComputableInPolyTime.listTail _).comp (encPrenexQBF_blocks_polyTime ComputableInPolyTime.id')) (ComputableInPolyTime.const [])

@[fun_prop] theorem Xp_pt : ComputableInPolyTime Xp encPrenexQBF (encList encNat) := by
  unfold Xp
  polytime

@[fun_prop] theorem kindTuples_pt : ComputableInPolyTime kindTuples TQBF.encKind (encList (encList encNat)) := by
  polytime

@[fun_prop] theorem kindArity_pt : ComputableInPolyTime kindArity TQBF.encKind encUnary := by
  polytime

@[fun_prop] theorem bNodes_pt : ComputableInPolyTime (fun a => bNodes (toks a)) encPrenexQBF (encList Spec.encAtom) := by
  unfold bNodes symS
  polytime

@[fun_prop] theorem table_pt : ComputableInPolyTime table encPrenexQBF (encList (encPair encNat encUnary)) := by
  unfold table symS symT symF
  polytime

@[fun_prop] theorem popCount_pt : ComputableInPolyTime popCount TQBF.encKind encUnary := by
  polytime

@[fun_prop] theorem argsOf_pt : ComputableInPolyTime (fun p : (QBF.Kind × ℕ) × ℕ × ℕ × ℕ => argsOf p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
   (encPair TQBF.encToken (encPair encNat (encPair encNat encNat))) (encList encNat) := by
  unfold argsOf nd
  polytime

@[fun_prop] theorem argsOf_comp {γ : Type} {encIn : γ ↪ List Bool} {k : γ → QBF.Kind}
    {v i s0 s1 : γ → ℕ} (hk : ComputableInPolyTime k encIn TQBF.encKind)
    (hv : ComputableInPolyTime v encIn encNat) (hi : ComputableInPolyTime i encIn encNat)
    (hs0 : ComputableInPolyTime s0 encIn encNat) (hs1 : ComputableInPolyTime s1 encIn encNat) :
    ComputableInPolyTime (fun x => argsOf (k x) (v x) (i x) (s0 x) (s1 x)) encIn (encList encNat) :=
  argsOf_pt.comp ((hk.prod hv).prod (hi.prod (hs0.prod hs1)))

def hd0 (s : List ℕ) : ℕ := s.headD 0
def hd1 (s : List ℕ) : ℕ := s.tail.headD 0

@[fun_prop] theorem hd0_pt : ComputableInPolyTime hd0 (encList encNat) encNat :=
  ComputableInPolyTime.headD (encA := encNat) 0
@[fun_prop] theorem hd1_pt : ComputableInPolyTime hd1 (encList encNat) encNat :=
  (ComputableInPolyTime.headD (encA := encNat) 0).comp (ComputableInPolyTime.listTail encNat)

def mn (a b : ℕ) : ℕ := if a ≤ b then a else b

@[fun_prop] theorem mn_comp {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => mn (f x) (g x)) encIn encNat := by
  unfold mn
  polytime

def gstep2 (N : ℕ) (st : List ℕ × List Atom) (t : (QBF.Kind × ℕ) × ℕ) : List ℕ × List Atom :=
  (t.2 :: st.1.drop (popCount t.1.1),
    (3 * t.2 + 3, argsOf t.1.1 t.1.2 t.2 (mn (hd0 st.1) N) (mn (hd1 st.1) N)) :: st.2)

theorem gstep_eq : gstep = gstep2 := by
  funext N st t; simp [gstep, gstep2, mn, min_def, hd0, hd1, symS]

theorem gstep_pt : ComputableInPolyTime
    (fun p : (List (QBF.Kind × ℕ) × (List ℕ × List Atom)) × ((QBF.Kind × ℕ) × ℕ) => gstep p.1.1.length p.1.2 p.2)
    (encPair (encPair (encList TQBF.encToken) (encPair (encList encNat) (encList Spec.encAtom))) (encPair TQBF.encToken encUnary))
    (encPair (encList encNat) (encList Spec.encAtom)) := by
  rw [gstep_eq]
  unfold gstep2
  polytime


/-! ## The stack fold -/

theorem len_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

theorem len_encNat_le (n : ℕ) : (encNat n).length ≤ n := by
  rw [len_encNat]; exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem len_encNat_2v3 (v : ℕ) : (encNat (2 * v + 3)).length ≤ (encNat v).length + 2 := by
  rw [len_encNat, len_encNat]
  apply Nat.size_le.mpr
  have := Nat.lt_size_self v
  have h1 : 1 ≤ 2 ^ v.size := Nat.one_le_two_pow
  rw [pow_add]; omega

theorem len_encList_drop {α : Type} (e : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList e (l.drop k)).length ≤ (encList e l).length := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [length_encList, length_encList, List.map_append, List.sum_append]
  omega

theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem elem_le_encList {α : Type} (e : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  rw [length_encList]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (e a).length + 1) h)
  omega

theorem argsOf_len (k : QBF.Kind) (v i s0 s1 B : ℕ) (hv : (encNat v).length ≤ B) (hi : i ≤ B)
    (hs0 : s0 ≤ B) (hs1 : s1 ≤ B) :
    (encList encNat (argsOf k v i s0 s1)).length ≤ 12 * B + 15 := by
  have hnd : ∀ x ≤ B, (encNat (nd x)).length ≤ 2 * B + 2 := fun x hx =>
    (len_encNat_le _).trans (by simp only [nd]; omega)
  have h0 : (encNat 0).length = 0 := by simp [len_encNat]
  have hev := len_encNat_2v3 v
  unfold argsOf
  split_ifs
  · simp only [length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hnd i hi; omega
  · simp only [length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hnd i hi; omega
  · simp only [length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hnd i hi; have := hnd s0 hs0; have := hnd s1 hs1; omega
  · simp only [length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hnd i hi; have := hnd s0 hs0; omega

theorem gstep_growth (T : List (QBF.Kind × ℕ)) (st : List ℕ × List Atom)
    (t : (QBF.Kind × ℕ) × ℕ) (ht : t ∈ T.zipIdx.reverse) :
    (encPair (encList encNat) (encList Spec.encAtom) (gstep T.length st t)).length ≤
      (encPair (encList encNat) (encList Spec.encAtom) st).length +
        50 * ((encList TQBF.encToken T).length + 1) := by
  set L := (encList TQBF.encToken T).length
  rw [List.mem_reverse] at ht
  obtain ⟨hlt, ht1⟩ := List.mem_zipIdx' ht
  have hmem : t.1 ∈ T := by rw [ht1]; exact List.getElem_mem _
  have hN : T.length ≤ L := length_le_encList _ _
  have htok := elem_le_encList TQBF.encToken hmem
  have hv : (encNat t.1.2).length ≤ L := by
    refine le_trans ?_ htok
    simp only [TQBF.encToken, length_encPair]; omega
  have hargs := argsOf_len t.1.1 t.1.2 t.2 (min (st.1.headD 0) T.length)
    (min (st.1.tail.headD 0) T.length) L hv (by omega) (by omega) (by omega)
  have hsym : (encNat (symS t.2)).length ≤ 3 * L + 3 :=
    (len_encNat_le _).trans (by simp only [symS]; omega)
  have hidx : (encNat t.2).length ≤ L := (len_encNat_le _).trans (by omega)
  have hdrop := len_encList_drop encNat st.1 (popCount t.1.1)
  simp only [gstep, length_encPair, encList_cons, List.length_append, length_frame,
    Spec.encAtom]
  omega

theorem gadgetFold_pt : ComputableInPolyTime
    (fun T : List (QBF.Kind × ℕ) => T.zipIdx.reverse.foldl (gstep T.length) ([], []))
    (encList TQBF.encToken) (encPair (encList encNat) (encList Spec.encAtom)) := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encPair TQBF.encToken encUnary)
    (encL := encList (encPair TQBF.encToken encUnary))
    (ComputableInPolyTime.const _) ⟨by polytime, gstep_pt, inferInstance, inferInstance⟩
    (growth := fun T => 50 * ((encList TQBF.encToken T).length + 1)) ⟨?_, ?_⟩
  · exact PolyBounded.of_forall_le 50 1 (fun T => by simp)
  · intro T st t ht
    exact gstep_growth T st t ht

@[fun_prop] theorem gadget_pt : ComputableInPolyTime (fun a => gadgetOf (toks a)) encPrenexQBF
    (encList Spec.encAtom) := by
  have h := gadgetFold_pt.comp toks_pt
  exact (ComputableInPolyTime.snd _ _).comp h

@[fun_prop] theorem classes_pt : ComputableInPolyTime classes encPrenexQBF (encList (encList encNat)) := by
  unfold classes symS symT symF
  polytime

@[fun_prop] theorem posFacts_pt : ComputableInPolyTime posFacts encPrenexQBF (encList Spec.encAtom) := by
  unfold posFacts rootFact dumT dumF litT litF symT symF nd ev u dd
  polytime

@[fun_prop] theorem bFacts_pt : ComputableInPolyTime bFacts encPrenexQBF (encList Spec.encAtom) := by
  unfold bFacts bFixed bLits symT symF
  polytime

@[fun_prop] theorem zeroAtom_comp {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ × ℕ}
    (hf : ComputableInPolyTime f encIn (encPair encNat encUnary)) :
    ComputableInPolyTime (fun x => zeroAtom (f x)) encIn Spec.encAtom := by
  unfold zeroAtom
  polytime

@[fun_prop] theorem qmax_pt : ComputableInPolyTime qmax encPrenexQBF Spec.encCQ := by
  unfold qmax
  polytime

@[fun_prop] theorem cand_pt : ComputableInPolyTime cand encPrenexQBF Spec.encCQ := by
  unfold cand rootFact dumT dumF litT symT nd ev u dd
  polytime

theorem negs_pt : ComputableInPolyTime
    (fun a => (⟨bFacts a, []⟩ : DataExample) ::
      (classes a).map (fun K => (⟨nFacts a K, []⟩ : DataExample)))
    encPrenexQBF (encList Spec.encExample) := by
  unfold nFacts
  polytime

theorem red_pt : ComputableInPolyTime red encPrenexQBF Spec.enc := by
  have := negs_pt
  unfold red Spec.enc
  polytime

end Hard
