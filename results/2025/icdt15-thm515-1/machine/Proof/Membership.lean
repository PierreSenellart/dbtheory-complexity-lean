import Proof.CoNP
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.PH.Closure

/-!
# edit-dist-bounded-fitting-existence is in `Σ₂`
-/

namespace Memb

open Turing.MultiTapeTM ComputableInPolyTime Problem Cslib.Complexity

def atomDecoder : Decoder Spec.encAtom := .pair .nat (.list .nat)

def witDecoder : Decoder encWit :=
  .pair (.list atomDecoder) (.pair (.list atomDecoder)
    (.pair (.list (.pair .nat .nat)) (.list (.list (.pair .nat .nat)))))

def Sset : Set (Instance × Wit) :=
  {p | pcheck p.1 p.2 = true} ∩ {p | CoPart p.1 p.2}

theorem Sset_mem : Sset ∈ PiP 1 encIW := by
  refine inter_mem_PiP ?_ ?_
  · refine PiP_mono (enc := encIW) (Nat.zero_le 1) ?_
    show _ ∈ PiP 0 encIW
    rw [PiP_zero]
    exact ⟨fun p => pcheck p.1 p.2, pcheck_pt, fun _ => Iff.rfl⟩
  · rw [PiP_one_eq_coNP]
    exact coPart_mem_coNP

def decW (w : List Bool) : Wit := witDecoder.decode (unframe w)

def Cset : Set (Instance × List Bool) :=
  {q | frame (encWit (decW q.2)) ++ dropFrame q.2 = q.2} ∩ {q | (q.1, decW q.2) ∈ Sset}

theorem decW_pt : ComputableInPolyTime (fun q : Instance × List Bool => decW q.2)
    (encPair Spec.enc encBits) encWit :=
  witDecoder.computableInPolyTime.comp (unframe.comp (snd _ _))

theorem Cset_mem : Cset ∈ SigmaP 2 (encPair Spec.enc encBits) := by
  apply PiP_subset_SigmaP_succ 1
  refine inter_mem_PiP ?_ ?_
  · refine PiP_mono (enc := encPair Spec.enc encBits) (Nat.zero_le 1) ?_
    show _ ∈ PiP 0 _
    rw [PiP_zero]
    refine ⟨fun q => decide (frame (encWit (decW q.2)) ++ dropFrame q.2 = q.2), ?_,
      fun _ => (decide_eq_true_iff).symm⟩
    exact decide_eq' (bitsAppend ((bitsFrame encWit).comp decW_pt)
      (dropFrame.comp (snd _ _))) (snd _ _)
  · exact PolyTimeReducible.mem_PiP ⟨fun q => (q.1, decW q.2), (fst _ _).prod decW_pt,
      fun _ => Iff.rfl⟩ Sset_mem

noncomputable def Nlen (x : Instance) : ℕ := 2 * witPoly.eval (Spec.enc x).length + 1

theorem Nlen_pt : ComputableInPolyTime Nlen Spec.enc encUnary := by
  have h := (unary_eval witPoly).comp (encoding_length Spec.enc)
  unfold Nlen
  exact unary_add.comp ((unary_mul.comp ((const 2).prod h)).prod (const 1))

theorem isYes_iff (x : Instance) :
    IsYes x ↔ ∃ w : List Bool, w.length = Nlen x ∧ (x, w) ∈ Cset := by
  constructor
  · intro hy
    obtain ⟨W, hgood, hsmall⟩ := complete hy
    have hsz := small_size hy.1 hsmall
    refine ⟨frame (encWit W) ++ List.replicate (Nlen x - (2 * (encWit W).length + 1)) false,
      ?_, ?_, ?_⟩
    · simp only [List.length_append, length_frame, List.length_replicate, Nlen]
      omega
    · show frame (encWit (decW _)) ++ dropFrame _ = _
      simp only [decW]
      rw [unframe_frame_append, witDecoder.decode_enc, dropFrame_frame_append]
    · show (x, decW _) ∈ Sset
      simp only [decW]
      rw [unframe_frame_append, witDecoder.decode_enc]
      exact ⟨hgood.1, hgood.2⟩
  · rintro ⟨w, -, -, hS⟩
    exact sound ⟨hS.1, hS.2⟩

theorem mem_SigmaP2 : {i | IsYes i} ∈ SigmaP 2 Spec.enc := by
  have h := mem_SigmaP_of_exists_length (by norm_num) Nlen_pt Cset_mem
  convert h using 1
  ext x
  exact isYes_iff x

end Memb
