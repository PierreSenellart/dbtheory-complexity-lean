import Proof.Unbounded
import Proof.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# The reduction from an arbitrary problem in `PSPACE`

A problem in `PSPACE` (here: the complement of the given one) is decided by a machine `ntm`
within polynomial space; it accepts exactly when the accepting code is reachable from the code of
its initial view within `2 ^ W` steps along the edge test of codes of `W` bits
(`Turing.MultiTapeNTM.savitchDecide_eq_true_iff`). One step or none of that test is decided by a
polynomial-time machine `tmV` (`Cslib.Complexity.TQBF.computableInPolyTime_edgeTest`), whose
Cook–Levin tableau is the CNF of the blocks of our program. This replaces the paper's direct
encoding of the computation of the space-bounded machine by local windows.
-/

namespace Proof

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Logic.PL Relation

variable {α : Type} (enc : α ↪ List Bool) {k : ℕ} {State : Type} [Finite State]
  (ntm : MultiTapeNTM k Bool State) (c d : ℕ)
  {kV : ℕ} {StateV : Type} [Fintype StateV] [DecidableEq StateV]
  (tmV : MultiTapeTM kV Bool StateV) (cV dV : ℕ)

/-- The tableau of the machine testing one step or none on the instance `a`. -/
noncomputable def tabOf (a : α) : CNF (CookLevin.Var kV StateV) :=
  CookLevin.tableau tmV (frame (enc a)) (2 * ntm.viewCodeWidth c d (enc a))
    (TQBF.edgeTime enc ntm c d cV dV a)

/-- **The reduction.** -/
noncomputable def reduce (a : α) : Problem.Instance :=
  inst (ntm.viewCodeWidth c d (enc a))
    (MultiTapeNTM.viewCode (ntm.codeWidth c d (enc a)) (ntm.initView (enc a)))
    ((tabOf enc ntm c d tmV cV dV a).relabel CookLevin.Var.index)

theorem computableInPolyTime_reduce :
    ComputableInPolyTime (reduce enc ntm c d tmV cV dV) enc Spec.enc := by
  have hW0 := MultiTapeNTM.computableInPolyTime_codeWidth (ntm := ntm) (enc := enc) c d
  have h2 : ComputableInPolyTime (fun _ : α => 2) enc encUnary := ComputableInPolyTime.const _
  have hW : ComputableInPolyTime (fun a => ntm.viewCodeWidth c d (enc a)) enc encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' h2 hW0) h2
  have hinit := ntm.computableInPolyTime_viewCode_initView (word := enc) hW0 (.of_eq fun _ => rfl)
  have htab := CookLevin.computableInPolyTime_tableau tmV
  have hframe := ComputableInPolyTime.bitsFrame enc
  have hl : ComputableInPolyTime (fun a => (enc a).length) enc encUnary := by fun_prop
  have hT : ComputableInPolyTime (TQBF.edgeTime enc ntm c d cV dV) enc encUnary := by
    have hs := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' h2 hl) (ComputableInPolyTime.unary_mul' h2 hW)) h2
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const _)
      ((ComputableInPolyTime.unary_pow dV).comp hs)
  have hq : ComputableInPolyTime (fun a => (frame (enc a), 2 * ntm.viewCodeWidth c d (enc a),
      TQBF.edgeTime enc ntm c d cV dV a)) enc (encPair encBits (encPair encUnary encUnary)) :=
    hframe.prod ((ComputableInPolyTime.unary_mul' h2 hW).prod hT)
  have htab'' := htab.comp hq
  have htab' : ComputableInPolyTime (tabOf enc ntm c d tmV cV dV) enc
      (encCNFOver CookLevin.encVar) := by
    unfold tabOf
    exact htab''
  have hidx : ComputableInPolyTime (CookLevin.Var.index (k := kV) (State := StateV))
      CookLevin.encVar encUnary := ComputableInPolyTime.of_eq fun _ => rfl
  have hcls : ComputableInPolyTime
      (fun a => (tabOf enc ntm c d tmV cV dV a).relabel CookLevin.Var.index) enc encCls :=
    (CNF.computableInPolyTime_relabel hidx).comp htab'
  exact cipt_inst hW hinit hcls

variable {enc ntm c d tmV cV dV}

omit [DecidableEq StateV] in
/-- The relabelled tableau: satisfied by an assignment of indices exactly when the tableau is
satisfied by the composed assignment. -/
theorem clauses_iff (tab : CNF (CookLevin.Var kV StateV)) (τ : ℕ → Bool) :
    (∀ cl ∈ tab.relabel CookLevin.Var.index, ∃ l ∈ cl, τ l.1 = l.2) ↔
      tab.eval (fun v => τ v.index) = true := by
  simp only [CNF.relabel, Clause.relabel, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true,
    Literal.eval, beq_iff_eq, Prod.map, id]
  constructor
  · intro h cl hcl
    obtain ⟨l, ⟨l', hl', rfl⟩, h⟩ := h cl hcl
    exact ⟨l', hl', h⟩
  · intro h cl hcl
    obtain ⟨l', hl', h⟩ := h cl hcl
    exact ⟨_, ⟨l', hl', rfl⟩, h⟩

omit [DecidableEq StateV] in
theorem certWord_eq (τ : ℕ → Bool) (W : ℕ) :
    CookLevin.certWord (k := kV) (State := StateV) (fun v => τ v.index) (2 * W) =
      certW W τ 0 ++ certW W τ W := by
  simp only [CookLevin.certWord, certW, two_mul, List.range_add, List.map_append, List.map_map,
    zero_add]
  rfl

section Correct

variable {sV : α × List Bool → ℕ}
  (htm : tmV.ComputesFunTidilyInTimeAndSpace (encPair enc encBits) encBool (TQBF.edgeTest enc ntm c d)
    (fun x => cV * ((encPair enc encBits x).length + 1) ^ dV) sV)
  {a : α} {s : ℕ} (hs : ntm.RunsInSpace (enc a) s) (hsc : s ≤ c * ((enc a).length + 1) ^ d)

/-- The relation of the code graph on words of `W` bits. -/
def codeStep (W : ℕ) (u v : List Bool) : Prop :=
  u.length = W ∧ v.length = W ∧ ntm.codeEdge u v = true

include htm in
/-- **The tableau decides one step or none.** -/
theorem tab_iff {u v : List Bool} (hu : u.length = ntm.viewCodeWidth c d (enc a))
    (hv : v.length = ntm.viewCodeWidth c d (enc a)) :
    (∃ σ, CookLevin.certWord σ (2 * ntm.viewCodeWidth c d (enc a)) = u ++ v ∧
      (tabOf enc ntm c d tmV cV dV a).eval σ = true) ↔
      ReflGen (codeStep (ntm := ntm) (ntm.viewCodeWidth c d (enc a))) u v := by
  set w := ntm.viewCodeWidth c d (enc a) with hw_def
  set z := u ++ v
  have hz : z.length = 2 * w := by simp only [z, List.length_append, hu, hv]; omega
  have hrun := (htm (a, z)).runFrom_initCfg
  have hlen : (encPair enc encBits (a, z)).length = 2 * (enc a).length + 2 * w + 1 := by
    rw [length_encPair, encBits_apply, hz]
    dsimp only
    omega
  dsimp only at hrun
  rw [hlen, encPair_apply, encBits_apply] at hrun
  rw [tabOf, ← hz, CookLevin.exists_eval_tableau_iff,
    show TQBF.edgeTime enc ntm c d cV dV a = cV * (2 * (enc a).length + 2 * w + 1 + 1) ^ dV by
      rw [TQBF.edgeTime, ← hw_def]]
  rw [hrun.2]
  simp only [encBool_apply, List.cons.injEq, and_true, TQBF.edgeTest]
  have htake : z.take w = u := List.take_left' hu
  have hdrop : z.drop w = v := List.drop_left' hu
  rw [← hw_def, htake, hdrop]
  simp only [Reachability.reach, Bool.or_eq_true, decide_eq_true_eq, reflGen_iff, codeStep, hu,
    hv, true_and]
  exact ⟨fun h => h.2.imp (fun h => h.symm) id, fun h => ⟨hrun.1, h.imp (fun h => h.symm) id⟩⟩

include hs hsc in
/-- **Acceptance is an accepting run of at most `2 ^ W` steps.** -/
theorem accepts_iff :
    ntm.Accepts (enc a) ↔
      RelatesWithinSteps (codeStep (ntm := ntm) (ntm.viewCodeWidth c d (enc a)))
        (MultiTapeNTM.viewCode (ntm.codeWidth c d (enc a)) (ntm.initView (enc a)))
        (List.replicate (ntm.viewCodeWidth c d (enc a)) true) (2 ^ ntm.viewCodeWidth c d (enc a)) := by
  have hsrc : (MultiTapeNTM.viewCode (ntm.codeWidth c d (enc a)) (ntm.initView (enc a))).length =
      ntm.viewCodeWidth c d (enc a) :=
    MultiTapeNTM.length_viewCode (Nat.le_add_right _ _)
  rw [← MultiTapeNTM.savitchDecide_eq_true_iff hs hsc, MultiTapeNTM.savitchDecide,
    Reachability.savitch_eq, Reachability.reach_iff hsrc
      (by simp [MultiTapeNTM.viewCodeWidth, MultiTapeNTM.acceptCode])]
  rfl

include htm hs hsc in
theorem reduce_mem_iff :
    reduce enc ntm c d tmV cV dV a ∈ {i | Problem.IsYes i} ↔ ¬ ntm.Accepts (enc a) := by
  set W := ntm.viewCodeWidth c d (enc a) with hW
  have hinit : (MultiTapeNTM.viewCode (ntm.codeWidth c d (enc a)) (ntm.initView (enc a))).length =
      W := MultiTapeNTM.length_viewCode (Nat.le_add_right _ _)
  have hsound : ∀ τ : ℕ → Bool,
      (∀ cl ∈ (tabOf enc ntm c d tmV cV dV a).relabel CookLevin.Var.index, ∃ l ∈ cl, τ l.1 = l.2) →
      ReflGen (codeStep (ntm := ntm) W) (certW W τ 0) (certW W τ W) := by
    intro τ hτ
    refine (tab_iff htm (by simp only [certW, List.length_map, List.length_range]; exact hW)
      (by simp only [certW, List.length_map, List.length_range]; exact hW)).1
      ⟨fun v => τ v.index, certWord_eq τ W, (clauses_iff _ τ).1 hτ⟩
  have hcomplete : ∀ u v, u.length = W → v.length = W → ReflGen (codeStep (ntm := ntm) W) u v →
      ∃ τ : ℕ → Bool, (∀ cl ∈ (tabOf enc ntm c d tmV cV dV a).relabel CookLevin.Var.index,
        ∃ l ∈ cl, τ l.1 = l.2) ∧ certW W τ 0 = u ∧ certW W τ W = v := by
    classical
    intro u v hu hv h
    obtain ⟨σ, hcert, hev⟩ := (tab_iff htm hu hv).2 h
    let τ : ℕ → Bool := fun n =>
      if hn : ∃ v : CookLevin.Var kV StateV, v.index = n then σ hn.choose else false
    have hτ : ∀ v : CookLevin.Var kV StateV, τ v.index = σ v := fun v => by
      have hn : ∃ v' : CookLevin.Var kV StateV, v'.index = v.index := ⟨v, rfl⟩
      simp only [τ, hn, dite_true]
      rw [CookLevin.Var.index_injective hn.choose_spec]
    have hσ : (fun v : CookLevin.Var kV StateV => τ v.index) = σ := funext hτ
    refine ⟨τ, (clauses_iff _ τ).2 (by rw [hσ]; exact hev), ?_⟩
    have := certWord_eq (kV := kV) (StateV := StateV) τ W
    rw [hσ, hcert] at this
    have hl : (certW W τ 0).length = u.length := by simp [certW, hu]
    exact ⟨(List.append_inj this.symm hl).1, (List.append_inj this.symm hl).2⟩
  have hlen : ∀ u v, codeStep (ntm := ntm) W u v → u.length = W → v.length = W :=
    fun u v h _ => h.2.1
  show Problem.WellFormed _ ∧ Problem.Bounded _ _ ↔ _
  rw [accepts_iff hs hsc]
  constructor
  · rintro ⟨-, hb⟩ hacc
    exact not_bounded _ hcomplete hlen hinit hacc hb
  · intro hnot
    exact ⟨wellFormed_inst, bounded_of_not _ hsound hnot hinit⟩

end Correct

end Proof
