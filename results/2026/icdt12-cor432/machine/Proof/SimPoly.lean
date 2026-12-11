import Proof.SimDefs

namespace ProofSim

open Problem Turing Turing.MultiTapeTM Spec ProofDL

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {γ : Type} {eg : γ ↪ List Bool}

theorem cert_vblk0 : ComputableInPolyTime (fun p : ℕ × ℕ => vblk p.1 p.2)
    (encPair encUnary encUnary) (encList encNat) := by
  unfold vblk; polytime

@[fun_prop]
theorem cert_vblk {b l : γ → ℕ} (hb : ComputableInPolyTime b eg encUnary)
    (hl : ComputableInPolyTime l eg encUnary) :
    ComputableInPolyTime (fun a => vblk (b a) (l a)) eg (encList encNat) :=
  cert_vblk0.comp (g := fun a => (b a, l a)) (by fun_prop)

@[fun_prop]
theorem cert_tms {f : γ → List ℕ} (hf : ComputableInPolyTime f eg (encList encNat)) :
    ComputableInPolyTime (fun a => tms (f a)) eg (encList encTerm) := by
  unfold tms; polytime

@[fun_prop]
theorem cert_eqc {v c : γ → ℕ} (hv : ComputableInPolyTime v eg encNat)
    (hc : ComputableInPolyTime c eg encNat) :
    ComputableInPolyTime (fun a => eqc (v a) (c a)) eg encLiteral := by
  unfold eqc; polytime

@[fun_prop]
theorem cert_eqv {u v : γ → ℕ} (hu : ComputableInPolyTime u eg encNat)
    (hv : ComputableInPolyTime v eg encNat) :
    ComputableInPolyTime (fun a => eqv (u a) (v a)) eg encLiteral := by
  unfold eqv; polytime

theorem cert_arityF (s : FSym k State) :
    ComputableInPolyTime (fun m : ℕ => arityF m s) encUnary encUnary := by
  cases s <;> simp only [arityF] <;> polytime

@[fun_prop]
theorem cert_symF (s : FSym k State) {m : γ → ℕ} (hm : ComputableInPolyTime m eg encUnary) :
    ComputableInPolyTime (fun a => symF (m a) s) eg encIdb := by
  have := (cert_arityF s).comp hm
  unfold symF; polytime

@[fun_prop]
theorem cert_atomF (s : FSym k State) {m : γ → ℕ} {vs : γ → List ℕ}
    (hm : ComputableInPolyTime m eg encUnary) (hv : ComputableInPolyTime vs eg (encList encNat)) :
    ComputableInPolyTime (fun a => atomF (m a) s (vs a)) eg encLiteral := by
  unfold atomF; polytime

@[fun_prop]
theorem cert_symInp {m j : γ → ℕ} (hm : ComputableInPolyTime m eg encUnary)
    (hj : ComputableInPolyTime j eg encUnary) :
    ComputableInPolyTime (fun a => symInp k State (m a) (j a)) eg encIdb := by
  unfold symInp; polytime

@[fun_prop]
theorem cert_atomI {m j : γ → ℕ} {vs : γ → List ℕ}
    (hm : ComputableInPolyTime m eg encUnary) (hj : ComputableInPolyTime j eg encUnary)
    (hv : ComputableInPolyTime vs eg (encList encNat)) :
    ComputableInPolyTime (fun a => atomI k State (m a) (j a) (vs a)) eg encLiteral := by
  unfold atomI; polytime

theorem cert_helperRules : ComputableInPolyTime (helperRules k State) encUnary (encList encRule) := by
  unfold helperRules bitRules zeroRule succRules diffRules allRule offRule bitAtom
  polytime


theorem cert_loopRules : ComputableInPolyTime (loopRules k State) encUnary (encList encRule) := by
  unfold loopRules
  exact ComputableInPolyTime.mapConst _ (fun s _ => by
    have := cert_arityF s
    polytime)

theorem cert_inpLoopRules : ComputableInPolyTime (fun p : ℕ × ℕ => inpLoopRules k State p.1 p.2)
    (encPair encUnary encUnary) (encList encRule) := by
  unfold inpLoopRules vT
  polytime

theorem cert_tsuccAtom : ComputableInPolyTime (tsuccAtom k State) encUnary encLiteral := by
  unfold tsuccAtom vT vT'
  polytime

@[fun_prop]
theorem cert_tsuccAtom' {m : γ → ℕ} (hm : ComputableInPolyTime m eg encUnary) :
    ComputableInPolyTime (fun a => tsuccAtom k State (m a)) eg encLiteral :=
  cert_tsuccAtom.comp hm

theorem cert_mvLits (d : SignType) :
    ComputableInPolyTime (fun m => mvLits k State m d) encUnary (encList encLiteral) := by
  cases d <;> simp only [mvLits, vC, vC'] <;> polytime


/-- `moveInputPosNat` in natural-number arithmetic. -/
def mvN (n j : ℕ) : SignType → ℕ
  | .zero => min (n + 1) j
  | .pos => min (n + 1) (j + 1)
  | .neg => min (n + 1) (j - 1)

theorem moveInputPosNat_eq (n j : ℕ) (d : SignType) : moveInputPosNat n j d = mvN n j d := by
  rcases d with _ | _ | _ <;> simp only [moveInputPosNat, mvN, SignType.zero_eq_zero,
    SignType.neg_eq_neg_one, SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one,
    SignType.coe_one] <;> omega

theorem cert_mvN (d : SignType) : ComputableInPolyTime (fun p : ℕ × ℕ => mvN p.1 p.2 d)
    (encPair encUnary encUnary) encUnary := by
  cases d <;> simp only [mvN] <;> polytime

theorem cert_sitRules (tm : MultiTapeTM k Bool State) (σ : Situation k State) :
    ComputableInPolyTime (fun p : ℕ × ℕ => sitRules tm p.1 p.2 σ)
      (encPair encUnary encUnary) (encList encRule) := by
  have h1 := cert_mvN (tm.actionOf σ).inputTape
  unfold sitRules vT vT' vC vC'
  simp only [moveInputPosNat_eq]
  have h3 : ∀ i : Fin k, ComputableInPolyTime (fun m => mvLits k State m ((tm.actionOf σ).workTapes i).2)
      encUnary (encList encLiteral) := fun i => cert_mvLits _
  polytime


theorem cert_tapeRules : ComputableInPolyTime (tapeRules k State) encUnary (encList encRule) := by
  unfold tapeRules vT vT' vC vC'
  polytime

theorem cert_inputAt : ComputableInPolyTime (fun p : List Bool × ℕ => inputAt p.1 p.2)
    (encPair encBits encUnary) (encOption encBool) := by
  have : ∀ p : List Bool × ℕ, inputAt p.1 p.2 =
      if p.2 = 0 then none else if p.2 - 1 < p.1.length then some (p.1.getD (p.2 - 1) false)
      else none := by
    intro p
    simp only [inputAt]
    split_ifs with h1 h2
    · rfl
    · rw [List.getElem?_eq_getElem h2, List.getD_eq_getElem]
    · rw [List.getElem?_eq_none (by omega)]
  simp only [this]
  polytime

@[fun_prop]
theorem cert_symInr {m : γ → ℕ} {o : γ → Option Bool} (hm : ComputableInPolyTime m eg encUnary)
    (ho : ComputableInPolyTime o eg (encOption encBool)) :
    ComputableInPolyTime (fun a => symF (k := k) (State := State) (m a) (.inr (o a))) eg encIdb := by
  have hc : ComputableInPolyTime (fun o : Option Bool => fcode (k := k) (State := State) (.inr o))
      (encOption encBool) encNat := ComputableInPolyTime.of_finite _
  have : ∀ a, symF (k := k) (State := State) (m a) (.inr (o a)) =
      ⟨fcode (k := k) (State := State) (.inr (o a)), m a⟩ := fun a => rfl
  simp only [this]
  have := hc.comp ho
  polytime

theorem cert_ctrlRules (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (fun p : ℕ × List Bool => ctrlRules tm p.1 p.2)
      (encPair encUnary encBits) (encList encRule) := by
  have hia := cert_inputAt
  unfold ctrlRules vT vT'
  polytime


theorem cert_simInst (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (fun p : ℕ × List Bool => simInst tm p.1 p.2)
      (encPair encUnary encBits) Spec.enc := by
  have h1 : ComputableInPolyTime (fun p : ℕ × List Bool => helperRules k State p.1)
      (encPair encUnary encBits) (encList encRule) := cert_helperRules.comp (by fun_prop)
  have h2 : ComputableInPolyTime (fun p : ℕ × List Bool => loopRules k State p.1)
      (encPair encUnary encBits) (encList encRule) := cert_loopRules.comp (by fun_prop)
  have h3 : ComputableInPolyTime (fun p : ℕ × List Bool => inpLoopRules k State p.1 p.2.length)
      (encPair encUnary encBits) (encList encRule) :=
    cert_inpLoopRules.comp (g := fun p : ℕ × List Bool => (p.1, p.2.length)) (by fun_prop)
  have h4 : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (Finset.univ : Finset (Situation k State)).toList.flatMap (sitRules tm p.1 p.2.length))
      (encPair encUnary encBits) (encList encRule) :=
    ComputableInPolyTime.flatMapConst _ (fun σ _ =>
      (cert_sitRules tm σ).comp (g := fun p : ℕ × List Bool => (p.1, p.2.length)) (by fun_prop))
  have h5 : ComputableInPolyTime (fun p : ℕ × List Bool => tapeRules k State p.1)
      (encPair encUnary encBits) (encList encRule) := cert_tapeRules.comp (by fun_prop)
  have h6 := cert_ctrlRules tm
  have hacc : ComputableInPolyTime (fun p : ℕ × List Bool => symF (k := k) (State := State) p.1 .acc)
      (encPair encUnary encBits) encIdb := cert_symF _ (by fun_prop)
  unfold simInst simProg simRules
  polytime

end ProofSim
