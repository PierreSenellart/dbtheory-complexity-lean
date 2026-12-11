# Plan of the proof of `MainStatement` (EXPTIME-hardness)

Source problem: `ATMAcceptSpace` (library, `atmAcceptSpace_EXPTIME_hard`).
We build `ATMAcceptSpace ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem)` and compose
(hardness is cofinality; need composition lemma of relativized ordered reductions).

## The full-ded t2 built from an ATM on a finite ordered universe A (m0 = min A)

Constants: `el a` (a ∈ A), specials `sp s` (modes top/cfg/ini/g1/g2, cases
acc/exi/uni/ini/g1/g2, bits b0/b1).
W-atoms: W(mode, state, head, cells p∈A in the order of A).
TOP fact: W(top, m0, m0, m0…).  Goal a := W(ini, m0, m0, m0…) (only if wfS ∧ blocksSplitS hold).

Rule body (u = head vars, s = v* vars, w_i = per triple i=(τ,q',s') with Tr τ ∧ Dst τ q' ∧ Write τ s'):
 W(s); W(w_i) ∀ i ok;
 CaseT(K, uM, uQ); KF(K, sM, gX, gU); EQ(uH, p, E_p) ∀p;
 Upd(1, E_p, Sr, uC_p, Sr) ∀p [E_p → Sr = uC_p]; Upd(1, E_p, uC_p, Sw, Nx_p) ∀p;
 SVq(K, m0, Qd, sQ); SVh(K, m0, Hd, sH); SVc(K, p, Nx_p, sC_p) ∀p;
 AI(gX, T, uQ, Sr, gX); StOK(gX, T, Qd, Sw); MB(T, uH, Hd, bX); A2(gX, bX, gX);
 per i: AI(gU, τ, uQ, Sr, a_i); MB(τ, uH, H_i, bm_i); A2(a_i, bm_i, f_i); MI(f_i, wM_i);
        Upd(f_i, 0, q', q', wQ_i); Upd(f_i, 0, H_i, H_i, wH_i); Upd(f_i, E_p, uC_p, s', wC_ip) ∀p.
Head: W(u) ∨ goal.

Tables: Upd(f,e,x,s,z): z = f ? (e ? s : x) : m0.  EQ(x,y,e): e = [x=y].
 CaseT rows (acc,cfg,q|Acc q) (exi,cfg,q|Blk0 q) (uni,cfg,q|Blk1 q) (ini,ini,_) (g1,g1,_) (g2,g2,_).
 KF(K,sM,gX,gU): acc:(top,0,0) exi:(cfg,1,0) uni:(cfg,1,1) ini:(cfg,0,0) g1:(top,0,0) g2:(g1,0,0).
 SV_sel(K,p,x,z): acc,g1: z=m0; exi,uni: z=x; ini: Start z / MinPos z / InitTape p z; g2: any.
 AI(g,τ,q,S,b): b = g∧Src τ q∧Read τ S.  StOK(g,τ,q',s'): g → Tr τ∧Dst τ q'∧Write τ s'.
 MB(τ,h,h',b): b=1∧Move τ h h'  or  b=0 ∧ ¬∃h'' Move τ h h''.  A2: and.  MI(f,m): (1,cfg),(0,top).

Good set: TOP; (cfg,c) with AltWin c; (ini,_) iff accepts; (g1,_); (g2,_).
Yes: every model ⊇ facts contains goal ⇒ unique minimal model ⇒ one-bounded.
No: M0 = facts ∪ Good is least model, contains W(g2,m0..) not one-step (needs W(g1) first).

## Files
 Proof/Data.lean   : tags (Spc, VN, PredT, BT, AT), column specs, row predicates, atomOf, inst N.
 Proof/Sem*.lean   : IsYes (inst N) ↔ ATMAcceptSpace, for N injective on valid names.
 Proof/FO*.lean    : the interpretation (dim 4, tags OT = atm a | pos a j | bp b), WF, Represents.
 Proof.lean        : main.

## Progress
- DONE (compiles, no sorry): Data, Ded, SemBasic, SemFacts, SemBody, SemRows, SemMach,
  SemComplete, SemSound, SemMain.  Key result `Proof.isYes_inst_iff` (SemMain.lean):
  for `N` injective (∀ b c b' c', N b c = N b' c' → b = b' ∧ c = c'),
  `IsYes (inst M m0 (WellFormed ∧ BlocksSplit) N) ↔ (WellFormed ∧ BlocksSplit) ∧ AltAcceptsSpace true`.
- DONE: FO layer (FOBasic, FOInterp, FORank, FONames, FORep, FOWF, FOMain) and `main`.
  `scripts/check.sh` prints CHECK PASSED; `main` uses only propext, Classical.choice, Quot.sound.
