import Proof.Tokens
import Proof.Def
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure

/-!
# From encoded instances to token structures, in logarithmic space

The token structure of an instance has universe `{0, …, |toks| + P - 1}` and one unary relation
per token kind, true at the positions of the tokens of that kind. It is computed from `Spec.enc`
by finite-state transducers. An FO(TC)-definable property of token structures is therefore a
problem in `NL` with respect to `Spec.enc`.
-/

namespace Proof

open Problem Turing.MultiTapeTM FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered

/-! ### Token kinds -/

/-- The index of a token kind. -/
def Tok.idx : Tok → Fin 9
  | .b false => 0
  | .b true => 1
  | .eL => 2
  | .eS => 3
  | .eT => 4
  | .eSl => 5
  | .eA => 6
  | .eF => 7
  | .eE => 8

/-- The token kind of an index. -/
def Tok.ofIdx (i : Fin 9) : Tok :=
  match i with
  | 0 => .b false
  | 1 => .b true
  | 2 => .eL
  | 3 => .eS
  | 4 => .eT
  | 5 => .eSl
  | 6 => .eA
  | 7 => .eF
  | 8 => .eE

theorem Tok.ofIdx_idx (t : Tok) : Tok.ofIdx t.idx = t := by
  rcases t with (_ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem Tok.idx_ofIdx (i : Fin 9) : (Tok.ofIdx i).idx = i := by
  fin_cases i <;> rfl

/-! ### The language of token structures -/

/-- One unary relation per token kind. -/
def tokLang : FirstOrder.Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := fun n => match n with
    | 1 => Tok
    | _ => Empty

instance (n : ℕ) : IsEmpty (tokLang.Functions n) := (inferInstance : IsEmpty Empty)

instance : tokLang.IsRelational := fun n => (inferInstance : IsEmpty Empty)

/-- The relation symbol of a token kind. -/
def tokRel (t : Tok) : tokLang.Relations 1 := t

/-- The vocabulary: the table of the token kind of index `i` comes `i`-th. -/
def tokVoc : Vocabulary tokLang where
  count := 9
  symbol :=
    { toFun := fun i => ⟨1, tokRel (Tok.ofIdx i)⟩
      invFun := fun r => match r with
        | ⟨1, t⟩ => Tok.idx t
        | ⟨0, t⟩ => (t : Empty).elim
        | ⟨_ + 2, t⟩ => (t : Empty).elim
      left_inv := fun i => Tok.idx_ofIdx i
      right_inv := fun r => by
        rcases r with ⟨_ | _ | n, t⟩
        · exact (t : Empty).elim
        · exact Sigma.ext rfl (heq_of_eq (Tok.ofIdx_idx t))
        · exact (t : Empty).elim }

/-! ### The token structure of an instance -/

/-- The table of a token kind, padded with `P` positions. -/
noncomputable def tokTable (P : ℕ) (i : Instance) (x : Tok) : List Bool :=
  (toks i).map (fun t => decide (t = x)) ++ List.replicate P false

/-- The token structure of an instance, encoded. -/
noncomputable def tokStruct (P : ℕ) (i : Instance) : EncodedStructure :=
  ((toks i).length + P, (List.finRange 9).map fun j => tokTable P i (Tok.ofIdx j))

theorem tokStruct_wellFormed (P : ℕ) (i : Instance) : tokVoc.WellFormed (tokStruct P i) := by
  refine ⟨by simp [tokStruct, tokVoc], fun j => ?_⟩
  have hg : ∀ (f : Fin 9 → List Bool) (j : Fin 9), ((List.finRange 9).map f).getD j.val [] = f j :=
    fun f j => by simp
  have := hg (fun j => tokTable P i (Tok.ofIdx j)) j
  simp only [tokStruct]
  rw [this]
  simp only [tokTable, List.length_append, List.length_map, List.length_replicate]
  exact (pow_one _).symm

/-- The token at a position of an ordered token structure. -/
def TokAt (M : Ordered.Structure tokLang) (x : Tok) (p : M) : Prop :=
  Structure.RelMap (L := tokLang) (M := M) (tokRel x) ![p]

theorem tokAt_decoded (P : ℕ) (hP : 2 ≤ P) (i : Instance) (x : Tok)
    (p : Fin (tokStruct P i).1) :
    TokAt (decoded tokVoc (tokStruct P i) (by simp [tokStruct]; omega)) x p ↔
      (toks i)[p.val]? = some x := by
  change (tokVoc.table (tokStruct P i) ⟨1, tokRel x⟩).getD (tupleIndex ![p]) false = true ↔ _
  have ht : tupleIndex ![p] = p.val := by
    rw [tupleIndex_apply, Fin.sum_univ_one]; simp
  rw [ht]
  have hg : ∀ (f : Fin 9 → List Bool) (j : Fin 9), ((List.finRange 9).map f).getD j.val [] = f j :=
    fun f j => by simp
  simp only [Vocabulary.table, Vocabulary.index, tokStruct]
  rw [show (tokVoc.symbol.symm ⟨1, tokRel x⟩ : ℕ) = (x.idx : ℕ) from rfl, hg, Tok.ofIdx_idx]
  simp only [tokTable, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_map]
  split_ifs with h
  · rw [List.length_map] at h
    rw [List.getElem?_eq_getElem h]
    simp
  · rw [List.length_map] at h
    have h' : (toks i)[p.val]? = none := List.getElem?_eq_none (by omega)
    rw [h']
    simp only [List.length_map, List.getElem?_replicate]
    split_ifs <;> simp

/-! ### Logarithmic space -/

/-- The transducer marking the tokens of kind `x`. -/
def tokTrans (x : Tok) : Transducer Bool QTop where
  q₀ := topInit
  step q b := ((topStep q b).1, (topStep q b).2.toList.map fun t => decide (t = x))
  final _ := []
  length_step_le q a := by
    rcases (topStep q a).2 with _ | t <;> simp
  length_final_le _ := by simp

theorem run_tokTrans (x : Tok) (q : QTop) (w : List Bool) :
    (tokTrans x).run q w = (runD topStep q w).map fun t => decide (t = x) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons, runD_cons, List.map_append]
    exact congrArg₂ _ rfl (ih _)

/-- The transducer counting the tokens in unary. -/
def lenTrans : Transducer Bool QTop where
  q₀ := topInit
  step q b := ((topStep q b).1, (topStep q b).2.toList.map fun _ => true)
  final _ := []
  length_step_le q a := by
    rcases (topStep q a).2 with _ | t <;> simp
  length_final_le _ := by simp

theorem run_lenTrans (q : QTop) (w : List Bool) :
    lenTrans.run q w = (runD topStep q w).map fun _ => true := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons, runD_cons, List.map_append]
    exact congrArg₂ _ rfl (ih _)

theorem computableInLogSpace_tokStruct (P : ℕ) :
    ComputableInLogSpace (tokStruct P) Spec.enc encStructure := by
  have hlen : ComputableInLogSpace (fun i => (toks i).length) Spec.enc encUnary :=
    lenTrans.computableInLogSpace fun i => by
      rw [encUnary_apply, run_lenTrans]
      change _ = (runD topStep topInit (Spec.enc i)).map fun _ => true
      rw [runD_enc, List.map_const']
  have htab : ∀ x, ComputableInLogSpace (fun i => tokTable P i x) Spec.enc encBits := fun x =>
    ComputableInLogSpace.bitsAppend
      ((tokTrans x).computableInLogSpace (encOut := encBits) fun i => by
        rw [encBits_apply, run_tokTrans]
        change _ = (runD topStep topInit (Spec.enc i)).map _
        rw [runD_enc])
      (ComputableInLogSpace.const _)
  have hlist : ∀ l : List (Fin 9), ComputableInLogSpace
      (fun i => l.map fun j => tokTable P i (Tok.ofIdx j)) Spec.enc (encList encBits) := by
    intro l
    induction l with
    | nil => exact ComputableInLogSpace.const []
    | cons j l ih => exact ComputableInLogSpace.listCons (htab _) ih
  exact ComputableInLogSpace.pair
    (ComputableInLogSpace.unaryAdd hlen (ComputableInLogSpace.const P)) (hlist _)

/-! ### FO(TC)-definable properties of token structures are in `NL` -/

/-- **Membership in `NL`** of a problem on instances, from an FO(TC) definition of it on the token
structures. -/
theorem mem_NL_of_def {A : Set Instance} (P : ℕ) (hP : 2 ≤ P)
    {Φ : Ordered.Structure tokLang → Prop} (hΦ : FO.Def tokLang Empty fun M _ => Φ M)
    (hA : ∀ i, i ∈ A ↔ Φ (decoded tokVoc (tokStruct P i) (by simp [tokStruct]; omega))) :
    A ∈ Cslib.Complexity.NL Spec.enc := by
  obtain ⟨φ, hφ⟩ := hΦ
  let K : Query tokLang := {M | Φ M}
  have hK : TCDefinable K := ⟨φ, fun M => by
    change Φ M ↔ _
    exact (hφ M Empty.elim).symm⟩
  refine Cslib.Complexity.LogSpaceReducible.mem_NL ⟨tokStruct P, computableInLogSpace_tokStruct P,
    fun i => ?_⟩ (hK.encodedLanguage_mem_NL tokVoc)
  rw [hA i]
  change _ ↔ tokVoc.WellFormed (tokStruct P i) ∧ ∃ hn, decoded tokVoc (tokStruct P i) hn ∈ K
  exact ⟨fun h => ⟨tokStruct_wellFormed P i, _, h⟩, fun ⟨_, _, h⟩ => h⟩

end Proof
