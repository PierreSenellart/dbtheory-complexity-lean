import Proof.Struct
import Proof.TokSem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# The token structure is computed in logarithmic space
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open Turing Turing.MultiTapeTM Cslib.Logic

namespace PGQ

variable {S : List ℕ} {n : ℕ}

section Transducer

variable {σ : Type} {K : ℕ}

/-- A transducer from a token machine, emitting one bit per token. -/
def mkT (f : σ → Bool → σ × List (Tok K)) (fin : σ → Tok K) (s₀ : σ)
    (hf : ∀ s b, (f s b).2.length ≤ 1) (out : Tok K → Bool) : Transducer Bool σ where
  q₀ := s₀
  step s b := ((f s b).1, (f s b).2.map out)
  final s := [out (fin s)]
  length_step_le s b := by simp only [List.length_map]; have := hf s b; omega
  length_final_le s := by simp

theorem mkT_run (f : σ → Bool → σ × List (Tok K)) (fin : σ → Tok K) (s₀ : σ)
    (hf : ∀ s b, (f s b).2.length ≤ 1) (out : Tok K → Bool) (s : σ) (w : List Bool) :
    (mkT f fin s₀ hf out).run s w = ((runF f s w).2 ++ [fin (runF f s w).1]).map out := by
  induction w generalizing s with
  | nil => simp [mkT, runF]
  | cons b w ih =>
    rw [Transducer.run_cons, ih]
    simp [mkT, runF, List.map_append]

end Transducer

theorem up2_length_le {K : ℕ} : ∀ s b, ((up2 S (K := K)) s b).2.length ≤ 1 :=
  upOf_length_le _ _ (upOf_length_le _ _ (upOf_length_le _ _ (fun _ _ => by simp [down5])
    (fun _ => by simp [endNum])) (fun _ => by simp [endTup])) (fun _ => by simp [endRel])

theorem upc_length_le {K : ℕ} : ∀ s b, ((upc (K := K)) s b).2.length ≤ 1 :=
  upOf_length_le _ _ (fun _ _ => by simp) (fun _ => by simp)

variable (S n) in
/-- The tokens of the database part. -/
def dbTok (D : List (Finset (List ℕ))) : List (Tok (bound S n)) :=
  (runF (up2 S) init2 (Spec.encDb D)).2 ++ [finDb S (runF (up2 S) init2 (Spec.encDb D)).1]

variable (S n) in
/-- The tokens of the candidate part. -/
def cTok (t : List ℕ) : List (Tok (bound S n)) :=
  (runF upc (false, 0) (Spec.encTuple t)).2 ++ [finC n (runF upc (false, 0) (Spec.encTuple t)).1]

theorem W_eq (i : Problem.Instance) : W S n i = dbTok S n i.db ++ cTok S n i.tuple := by
  rw [W, dbTok, cTok, runF_up2_out, finDb_eq, runF_upc_out, finC_eq, allItems_eq]
  simp [word, List.map_append, List.flatten_append, Item.block]

theorem logspace_dbTok (out : Tok (bound S n) → Bool) :
    ComputableInLogSpace (fun D => (dbTok S n D).map out) Spec.encDb encBits :=
  (mkT (up2 S) (finDb S) init2 up2_length_le out).computableInLogSpace fun D => by
    rw [encBits_apply, mkT_run]; rfl

theorem logspace_cTok (out : Tok (bound S n) → Bool) :
    ComputableInLogSpace (fun t => (cTok S n t).map out) Spec.encTuple encBits :=
  (mkT upc (finC n) (false, 0) upc_length_le out).computableInLogSpace fun t => by
    rw [encBits_apply, mkT_run]; rfl

theorem logspace_db : ComputableInLogSpace (fun i : Problem.Instance => i.db) Spec.enc Spec.encDb :=
  ComputableInLogSpace.of_unframe fun i => by
    change _ = unframe (frame (Spec.encDb i.db) ++ Spec.encTuple i.tuple)
    rw [unframe_frame_append]

theorem logspace_tuple :
    ComputableInLogSpace (fun i : Problem.Instance => i.tuple) Spec.enc Spec.encTuple :=
  ComputableInLogSpace.of_dropFrame fun i => by
    change _ = dropFrame (frame (Spec.encDb i.db) ++ Spec.encTuple i.tuple)
    rw [dropFrame_frame_append]

theorem logspace_table (out : Tok (bound S n) → Bool) :
    ComputableInLogSpace (fun i => (W S n i).map out) Spec.enc encBits := by
  have h := ComputableInLogSpace.bitsAppend ((logspace_dbTok (S := S) (n := n) out).comp logspace_db)
    ((logspace_cTok (S := S) (n := n) out).comp logspace_tuple)
  refine h.congr_fun fun i => ?_
  simp [W_eq]

theorem logspace_dbLen :
    ComputableInLogSpace (fun D => (dbTok S n D).length) Spec.encDb encUnary :=
  (mkT (K := bound S n) (up2 S) (finDb S) init2 up2_length_le (fun _ => true)).computableInLogSpace
    fun D => by
    rw [mkT_run]
    simp [dbTok, List.map_const', mkT, List.replicate_succ']

theorem logspace_cLen :
    ComputableInLogSpace (fun t => (cTok S n t).length) Spec.encTuple encUnary :=
  (mkT (K := bound S n) upc (finC n) (false, 0) upc_length_le (fun _ => true)).computableInLogSpace
    fun t => by
    rw [mkT_run]
    simp [cTok, List.map_const', mkT, List.replicate_succ']

theorem logspace_length :
    ComputableInLogSpace (fun i => (W S n i).length) Spec.enc encUnary :=
  (ComputableInLogSpace.unaryAdd ((logspace_dbLen (S := S) (n := n)).comp logspace_db)
    ((logspace_cLen (S := S) (n := n)).comp logspace_tuple)).congr_fun fun i => by
    simp [W_eq]

theorem logspace_mapList {α τ : Type} {enc : α ↪ List Bool} {F : α → τ → List Bool}
    (hF : ∀ t, ComputableInLogSpace (fun a => F a t) enc encBits) :
    ∀ l : List τ, ComputableInLogSpace (fun a => l.map (F a)) enc (encList encBits)
  | [] => ComputableInLogSpace.const []
  | t :: l => (ComputableInLogSpace.listCons (hF t) (logspace_mapList hF l)).congr_fun
      fun a => by simp

theorem logspace_g : ComputableInLogSpace (g S n) Spec.enc encStructure := by
  have ht := logspace_mapList (enc := Spec.enc) (F := fun i k => tokTable S n i
      ((Fintype.equivFin (Tok (bound S n))).symm k))
    (fun k => logspace_table (S := S) (n := n) _) (List.finRange (Fintype.card (Tok (bound S n))))
  refine (ComputableInLogSpace.pair (logspace_length (S := S) (n := n)) ht).congr_fun fun i => ?_
  simp only [g, List.ofFn_eq_map]

end PGQ
