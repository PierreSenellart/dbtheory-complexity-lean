import Proof.Mem.Moves
import Proof.Mem.Rank
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Foundations.Data.BitString.Enumeration

/-!
# Completeness of the game: a derivation wins the game
-/

open Problem ProofBasic

namespace Mem

variable {n : ℕ} {I : Instance}

/-- A goal endpoint named by some move. -/
def Enc (n : ℕ) (I : Instance) (G : Option Fact) : Prop :=
  ∃ x : List Bool, x.length = blockLen n ∧ decodeFact n I x = G

/-- One step of a chain: a legal step whose other facts are won with `f0` rounds, to a named
target. -/
def E (n : ℕ) (I : Instance) (f0 : ℕ) (F G : Option Fact) : Prop :=
  ∃ fa, F = some fa ∧ Enc n I G ∧ ∃ x : List Bool, x.length = blockLen n ∧
    stepOk n I fa G x = true ∧ ∀ s ∈ stepSide n I x, WinB n I f0 (levels n, some s, none)

theorem winB_succ : ∀ {f : ℕ} {g : Goal}, WinB n I f g → WinB n I (f + 1) g
  | 0, _, h => absurd h id
  | f + 1, _, ⟨x, hx, h⟩ => ⟨x, hx, fun y hy => (h y hy).imp id fun h' => ⟨h'.1, winB_succ h'.2⟩⟩

theorem winB_mono {f f' : ℕ} {g : Goal} (h : WinB n I f g) (hf : f ≤ f') : WinB n I f' g := by
  induction hf with
  | refl => exact h
  | step _ ih => exact winB_succ ih

theorem winB_level0 {f0 : ℕ} {F G : Option Fact} (h : Relation.ReflGen (E n I f0) F G) :
    WinB n I (f0 + 1) (0, F, G) := by
  by_cases hFG : F = G
  · refine ⟨List.replicate (blockLen n) false, by simp, fun y _ => Or.inl ?_⟩
    simp [next, hFG]
  · rcases h with _ | ⟨fa, rfl, -, x, hx, hok, hside⟩
    · exact absurd rfl hFG
    refine ⟨x, hx, fun y _ => ?_⟩
    by_cases hlt : num (width n) y 0 < (stepSide n I x).length
    · refine Or.inr ⟨by simp [next, hFG, hok, hlt], ?_⟩
      simp only [next, hFG, hok, hlt, if_true, if_false, Option.elim_some]
      exact hside _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _)
    · exact Or.inl (by simp [next, hFG, hok, hlt])

theorem enc_of_reach {f0 : ℕ} {F G : Option Fact} (h : Relation.ReflTransGen (E n I f0) F G)
    (hF : Enc n I F) : Enc n I G := by
  induction h with
  | refl => exact hF
  | tail _ hstep _ => obtain ⟨_, -, hG, -⟩ := hstep; exact hG

/-- **Savitch's recursion**: a chain of at most `2 ^ k` steps wins at level `k`. -/
theorem winB_savitch {f0 : ℕ} : ∀ (k : ℕ) (F G : Option Fact), Enc n I F →
    Relation.RelatesWithinSteps (E n I f0) F G (2 ^ k) → WinB n I (f0 + 1 + k) (k, F, G)
  | 0, F, G, _, h => by
    rw [pow_zero, Relation.RelatesWithinSteps.one_iff] at h
    exact winB_level0 h
  | k + 1, F, G, hF, h => by
    obtain ⟨M, h1, h2⟩ := Relation.RelatesWithinSteps.two_pow_succ_iff.1 h
    obtain ⟨x, hx, hxM⟩ := enc_of_reach h1.reflTransGen hF
    have hM : Enc n I M := ⟨x, hx, hxM⟩
    refine ⟨x, hx, fun y _ => Or.inr ?_⟩
    by_cases hy : y.headD false = true
    · simp only [next, Nat.add_one_ne_zero, if_false, hy, if_true, Nat.add_sub_cancel, hxM]
      exact ⟨by trivial, winB_savitch k M G hM h2⟩
    · simp only [next, Nat.add_one_ne_zero, if_false, hy, Nat.add_sub_cancel, hxM]
      exact ⟨by trivial, winB_savitch k F M hF h1⟩

/-- At most `2 ^ blockLen n` endpoints are named by moves. -/
theorem encard_reach_le {f0 : ℕ} {F : Option Fact} (hF : Enc n I F) :
    {G | Relation.ReflTransGen (E n I f0) F G}.encard ≤ 2 ^ blockLen n := by
  classical
  have hsub : {G | Relation.ReflTransGen (E n I f0) F G} ⊆
      ((((Cslib.BitString.enumList (blockLen n)).map (decodeFact n I)).toFinset : Finset _) :
        Set (Option Fact)) := by
    intro G hG
    obtain ⟨x, hx, rfl⟩ := enc_of_reach hG hF
    simp [Cslib.BitString.mem_enumList]
    exact ⟨x, hx, rfl⟩
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  have := List.toFinset_card_le ((Cslib.BitString.enumList (blockLen n)).map (decodeFact n I))
  simp only [List.length_map, Cslib.BitString.length_enumList] at this
  exact_mod_cast this

/-- **A chain wins at the top level.** -/
theorem winB_of_chain {f0 : ℕ} {F : Option Fact} (hF : Enc n I F)
    (h : Relation.ReflTransGen (E n I f0) F none) :
    WinB n I (f0 + 1 + levels n) (levels n, F, none) := by
  refine winB_savitch _ F none hF ?_
  have hpos : 1 ≤ 2 ^ blockLen n := Nat.one_le_two_pow
  obtain ⟨m, hm, hr⟩ := h.relatesWithinSteps_of_encard_le (N := 2 ^ blockLen n - 1)
    ((encard_reach_le hF).trans (by norm_cast; omega))
  exact ⟨m, by unfold levels; omega, hr⟩

/-! ### Chains of a derivation -/

section Chain

variable (hWF : I.program.WellFormedBoolean) (hLin : I.program.Linear) (hI : Fits n I)
include hWF hI

theorem headArgs_sub {r : Rule} (hr : r ∈ I.program.rules) : ∀ v ∈ r.headArgs, v ∈ r.bodyVars :=
  fun v hv => by
    obtain ⟨φ, hφ, hvφ⟩ := (hWF.2.2 r hr).2.2.1 v hv
    exact mem_bodyVars.2 ⟨φ, hφ, hvφ⟩

/-- **A derived fact is named by a move.** -/
theorem enc_of_derives {R : ℕ} {t : List Word} (h : Derives I.program I.word R t) :
    Enc n I (some (R, t)) := by
  obtain ⟨r, hr, θ, rfl, rfl, -, hv, -⟩ := derives_iff.1 h
  obtain ⟨ri, hri, rfl⟩ := List.getElem_of_mem hr
  exact decodeFact_factMove hI hri θ fun v hv' => hv v (headArgs_sub hWF hI hr v hv')

include hLin

/-- **A derivation is a chain**: from a derived fact of rank `ρ + 1`, if all derived facts of rank
at most `ρ` are won with `f0` rounds, a chain of steps leads to the end. -/
theorem chain_of_derives {ρ f0 : ℕ}
    (hlow : ∀ R t, Derives I.program I.word R t → rank I.program R ≤ ρ →
      WinB n I f0 (levels n, some (R, t), none)) :
    ∀ {R : ℕ} {t : List Word}, Derives I.program I.word R t → rank I.program R = ρ + 1 →
      Relation.ReflTransGen (E n I f0) (some (R, t)) none := by
  intro R t h
  induction h with
  | rule r θ hr hu hv he hf hd ih =>
    intro hrank
    obtain ⟨ri, hri, rfl⟩ := List.getElem_of_mem hr
    set r := I.program.rules[ri]
    have hH : r.headRel ∈ syms I.program := head_mem_syms hr
    have hcalls : ∀ R' ys', Atom.rel R' ys' ∈ r.body → I.program.Calls r.headRel R' :=
      fun R' ys' h' => ⟨r, hr, rfl, ys', h'⟩
    have hlow' : ∀ R' ys', Atom.rel R' ys' ∈ r.body →
        ¬I.program.MutuallyRecursive r.headRel R' →
          WinB n I f0 (levels n, some (R', ys'.map θ), none) := fun R' ys' h' hnm =>
      hlow _ _ (hd R' ys' h') (by have := rank_lt hH (hcalls R' ys' h') hnm; omega)
    have hheq : ∀ x α, Atom.eq x α ∈ r.body → θ x = applySubst θ α := fun x α h' => (he x α h').1
    by_cases hex : ∃ d, ∃ hd : d < r.body.length, ∃ R1 ys1, r.body[d] = .rel R1 ys1 ∧
        I.program.MutuallyRecursive r.headRel R1
    · obtain ⟨d, hdl, R1, ys1, hdR, hmut⟩ := hex
      obtain ⟨hok, hside⟩ := stepOk_complete hI hri hu hv hheq (headArgs_sub hWF hI hr)
        (G := some (R1, ys1.map θ)) (d := d) (Or.inr ⟨R1, ys1, hdl, hdR, rfl⟩)
      have hmem1 : Atom.rel R1 ys1 ∈ r.body := hdR ▸ List.getElem_mem hdl
      refine Relation.ReflTransGen.head ⟨_, rfl, enc_of_derives hWF hI (hd _ _ hmem1),
        _, length_stepMove hI hri (by have := hI.body _ hr; omega) θ, hok, fun s hs => ?_⟩
        (ih R1 ys1 hmem1 (by rw [rank_eq hmut]; exact hrank))
      obtain ⟨k, hk, hkd, R', ys', hkR, rfl⟩ := hside s hs
      refine hlow' R' ys' (hkR ▸ List.getElem_mem hk) fun hm' => hkd ?_
      exact hLin r hr k d hk hdl (by rw [hkR]; exact hm') (by rw [hdR]; exact hmut)
    · obtain ⟨hok, hside⟩ := stepOk_complete hI hri hu hv hheq (headArgs_sub hWF hI hr)
        (G := none) (d := r.body.length) (Or.inl ⟨rfl, rfl⟩)
      refine Relation.ReflTransGen.single ⟨_, rfl,
        ⟨_, by simp, decodeFact_none hI⟩, _,
        length_stepMove hI hri (hI.body _ hr) θ, hok, fun s hs => ?_⟩
      obtain ⟨k, hk, -, R', ys', hkR, rfl⟩ := hside s hs
      exact hlow' R' ys' (hkR ▸ List.getElem_mem hk) fun hm' => hex ⟨k, hk, R', ys', hkR, hm'⟩

/-- **Completeness by rank.** -/
theorem winB_of_derives : ∀ (ρ : ℕ) {R : ℕ} {t : List Word}, Derives I.program I.word R t →
    rank I.program R ≤ ρ → WinB n I (ρ * (levels n + 2)) (levels n, some (R, t), none)
  | 0, R, t, h, hrank => by
    obtain ⟨r, hr, -, rfl, -⟩ := derives_iff.1 h
    have := rank_pos (head_mem_syms (P := I.program) hr)
    omega
  | ρ + 1, R, t, h, hrank => by
    by_cases hlt : rank I.program R ≤ ρ
    · exact winB_mono (winB_of_derives ρ h hlt) (Nat.mul_le_mul_right _ (by omega))
    · have hc := chain_of_derives hWF hLin hI
        (fun R' t' h' hr' => winB_of_derives ρ h' hr') h (by omega)
      exact winB_mono (winB_of_chain (enc_of_derives hWF hI h) hc) (by ring_nf; omega)

end Chain

end Mem
