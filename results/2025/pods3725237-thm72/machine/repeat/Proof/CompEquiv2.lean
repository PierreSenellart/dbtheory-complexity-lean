import Proof.CompEquiv

/-!
# Class equivalences, and the computed chains against the specified ones
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-! ## Classes -/

theorem ce_false : CE (k := k) (Q := Q) n pFalse [] :=
  CE_of allCodes_nil (fun s _ => by simp [pFalse])

theorem ce_bits : CE (k := k) (Q := Q) n IsBit cBits :=
  CE_of allCodes_cBits (fun s _ => code_mem_cBits s)

theorem ce_bit (b : Bool) : CE (k := k) (Q := Q) n (fun s => s = .bit b) (cBit b) :=
  CE_of (allCodes_cBit b) (fun s _ => code_mem_cBit s b)

theorem ce_start : CE (k := k) (Q := Q) n (fun s => s = .start) cStart :=
  CE_of allCodes_cStart (fun s _ => code_mem_cStart s)

theorem ce_content (c : Content k) : CE (k := k) (Q := Q) n (fun s => s = .content c) [3 + cIdx c] :=
  CE_of (allCodes_content c) (fun s _ => code_mem_content s c)

theorem ce_cont : CE (k := k) (Q := Q) n IsContent (cCont k) :=
  CE_of (allCodes_contsC _) (fun s _ => by
    rw [cCont, code_mem_contsC]; cases s <;> simp [IsContent])

theorem ce_hdr : CE (k := k) (Q := Q) n IsHeader (cHdr k Q n) :=
  CE_of (allCodes_hdrsC _) (fun s hs => by
    rw [cHdr, code_mem_hdrsC n s hs]; cases s <;> simp [IsHeader])

theorem ce_delim : CE (k := k) (Q := Q) n IsDelim (cDelim k Q n) :=
  CE_of (allCodes_cStart.append (allCodes_hdrsC _)) (fun s hs => by
    rw [cDelim, List.mem_append, code_mem_cStart, cHdr, code_mem_hdrsC n s hs]
    cases s <;> simp [IsDelim, IsStart, IsHeader])

theorem ce_inner : CE (k := k) (Q := Q) n IsInner (cInner k) :=
  CE_of (allCodes_cBits.append (allCodes_contsC _)) (fun s hs => by
    rw [cInner, List.mem_append, code_mem_cBits, cCont, code_mem_contsC]
    cases s <;> simp [IsInner, IsBit, IsContent])

theorem ce_nonContent : CE (k := k) (Q := Q) n (fun s => ¬ IsContent s) (cBits ++ cStart ++ cHdr k Q n) :=
  CE_of ((allCodes_cBits.append allCodes_cStart).append (allCodes_hdrsC _)) (fun s hs => by
    rw [List.mem_append, List.mem_append, code_mem_cBits, code_mem_cStart, cHdr,
      code_mem_hdrsC n s hs]
    cases s <;> simp [IsBit, IsContent])

theorem ce_nonBit : CE (k := k) (Q := Q) n (fun s => ¬ IsBit s) (cStart ++ cCont k ++ cHdr k Q n) :=
  CE_of ((allCodes_cStart.append (allCodes_contsC _)).append (allCodes_hdrsC _)) (fun s hs => by
    rw [List.mem_append, List.mem_append, code_mem_cStart, cCont, code_mem_contsC, cHdr,
      code_mem_hdrsC n s hs]
    cases s <;> simp [IsBit])

theorem ce_bitOrStart : CE (k := k) (Q := Q) n (fun s => IsBit s ∨ IsStart s) (cBits ++ cStart) :=
  CE_of (allCodes_cBits.append allCodes_cStart) (fun s hs => by
    rw [List.mem_append, code_mem_cBits, code_mem_cStart]
    cases s <;> simp [IsBit, IsStart])

theorem ce_pX : CE (k := k) (Q := Q) n (fun s => IsBit s ∨ s = .content blank0)
    (cBits ++ [3 + cIdx (blank0 : Content k)]) :=
  CE_of (allCodes_cBits.append (allCodes_content _)) (fun s hs => by
    rw [List.mem_append, code_mem_cBits, code_mem_content])

theorem ce_pY : CE (k := k) (Q := Q) n (fun s => IsBit s ∨ IsContent s ∨ IsHeader s) (cBits ++ cCont k ++ cHdr k Q n) :=
  CE_of ((allCodes_cBits.append (allCodes_contsC _)).append (allCodes_hdrsC _)) (fun s hs => by
    rw [List.mem_append, List.mem_append, code_mem_cBits, cCont, code_mem_contsC, cHdr,
      code_mem_hdrsC n s hs]
    cases s <;> simp [IsBit, IsContent, IsHeader])

theorem ce_hdrExact (h : Hdr k Q) (hv : h.ip < n + 2) :
    CE (k := k) (Q := Q) n (fun s => s = .header h) [hcode k Q h.ip (hcIdx h.core)] :=
  CE_of (fun a ha => by
    simp only [List.mem_singleton] at ha
    exact ⟨.header h, hv, ha.symm⟩) (fun s _ => code_mem_hcode s h)

theorem ce_acc : CE (k := k) (Q := Q) n IsAcc (hdrsC k Q n (coresC k Q (fun c => c.1 = none ∧ c.2.1 = .one true))) :=
  CE_of (allCodes_hdrsC _) (fun s hs => by
    rw [code_mem_hdrsC n s hs]
    simp only [IsAcc, Hdr.core])

theorem ce_readC (i : Fin k) (σ : Option Bool) :
    CE (k := k) (Q := Q) n (fun s => ∃ c : Content k, s = .content c ∧ (c i).2 = true ∧ (c i).1 = σ)
      (contsC k (fun c => (c i).2 = true ∧ (c i).1 = σ)) :=
  CE_of (allCodes_contsC _) (fun s _ => code_mem_contsC s _)

theorem ce_readH (i : Fin k) (σ : Option Bool) :
    CE (k := k) (Q := Q) n (fun s => ∃ h : Hdr k Q, s = .header h ∧ h.reads i ≠ σ)
      (hdrsC k Q n (coresC k Q (fun c => c.2.2 i ≠ σ))) :=
  CE_of (allCodes_hdrsC _) (fun s hs => code_mem_hdrsC n s hs _)

section Machine

variable (M : MultiTapeTM k Bool Q) (x : List Bool)

theorem soIdx_inj {p p' : Option Q × OutView} (h : soIdx Q p = soIdx Q p') : p = p' :=
  (Fintype.equivFin _).injective (Fin.ext h)

theorem hstep_ofCore (core : HdrCore k Q) {ip : ℕ} (hip : ip < x.length + 2) :
    hstep M x (Hdr.ofCore core ip) =
      ((hstepCore M core (inputAt x ip)).1.1,
        moveInputPosNat x.length ip (hstepCore M core (inputAt x ip)).2,
        (hstepCore M core (inputAt x ip)).1.2) := by
  obtain ⟨st, o, r⟩ := core
  rcases st with _ | q
  · simp only [hstep, hstepCore, Hdr.ofCore]
    congr 1
    rw [← mvNat_eq hip]; simp [mvNat]
  · rfl

theorem ce_badHdr (core : HdrCore k Q) {ip : ℕ} (hip : ip < x.length + 2) :
    CE (k := k) (Q := Q) x.length
      (fun s => ∃ h' : Hdr k Q, s = .header h' ∧
        (h'.state, h'.ip, h'.out) ≠ hstep M x (Hdr.ofCore core ip))
      (badHdrC k Q x.length
        (sel3 (inIdx x ip) (mvNat x.length ip (mv1 M core 0)) (mvNat x.length ip (mv1 M core 1))
          (mvNat x.length ip (mv1 M core 2)))
        (sel3 (inIdx x ip) (so1 M core 0) (so1 M core 1) (so1 M core 2))) := by
  have hi := inIdx_le x ip
  rw [sel3_of (fun i => mvNat x.length ip (mv1 M core i)) hi,
    sel3_of (fun i => so1 M core i) hi]
  refine CE_of allCodes_badHdrC (fun s hs => ?_)
  rw [code_mem_badHdrC _ _ _ s hs, hstep_ofCore M x core hip]
  simp only [mv1, so1, inOf_inIdx, mvNat_eq hip]
  constructor
  · rintro ⟨h, rfl, hne⟩
    refine ⟨h, rfl, fun he => hne ?_⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    refine ⟨e2, ?_⟩
    rw [e1, e3]
  · rintro ⟨h, rfl, hne⟩
    refine ⟨h, rfl, fun ⟨e1, e2⟩ => hne ?_⟩
    have := soIdx_inj e2
    rw [this, e1]

theorem ce_badUpd (core : HdrCore k Q) (ip : ℕ) (L : Option (Content k)) (cv : Content k)
    (R : Option (Content k)) :
    CE (k := k) (Q := Q) x.length
      (fun s => ∃ c' : Content k, s = .content c' ∧ c' ≠ upd M x (Hdr.ofCore core ip) L cv R)
      (sel3 (inIdx x ip) (badUpd M core L cv R 0) (badUpd M core L cv R 1)
        (badUpd M core L cv R 2)) := by
  rw [sel3_of (fun i => badUpd M core L cv R i) (inIdx_le x ip)]
  refine CE_of (allCodes_contsC _) (fun s _ => ?_)
  rw [badUpd, code_mem_contsC, inOf_inIdx, upd_ofCore]

end Machine

end PartB
