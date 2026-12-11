import Proof.L2.PathA
import Proof.Rainworm.Proof.Correct

/-!
# (A2): a rainworm with arbitrarily long slime trails finitely leads to the red spider
(Section VIII.D of the paper)
-/

set_option linter.unusedSectionVars false

namespace L2

open Green Rainworm RSym

/-- **(A2)** -/
theorem finLeads2_of {Δ : Instance} {T : List GRule} (hM : ∀ i ∈ Δ, ruleOf i ∈ T)
    (hI : initRule ∈ T) (hgrid : ∀ r ∈ gridRules, r ∈ T)
    (hlong : ∀ K, ∃ w, RW.Reach Δ initial w ∧ ∀ j ≤ 2 * K, w[j]? = some (blab j)) :
    FinLeads2 T := by
  intro V _ G hsat ⟨a, b, hab⟩
  have hR : ∀ i ∈ Δ, (ruleOf i).Sat G := fun i hi => hsat _ (hM i hi)
  have hpath : ∀ K, ∃ q : ℕ → V, q 0 = a ∧ ABPath G q (2 * K + 1) := by
    intro K
    obtain ⟨w, hw, hpre⟩ := hlong K
    obtain ⟨q, hq0, -, hq⟩ := path_fun (path_of_reach hR (hsat _ hI) hab hw)
    refine ⟨q, hq0, fun j hj => ?_⟩
    have hj' := hpre j (by omega)
    obtain ⟨hjl, hjw⟩ := List.getElem?_eq_some_iff.1 hj'
    have := hq j hjl
    rwa [hjw] at this
  choose q hq0 hq using hpath
  obtain ⟨K1, K2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun K : ℕ => q (K + 1) (2 * (K + 1) + 1))
  exact pattern12_of_paths (fun r hr => hsat r (hgrid r hr)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (hq (K1 + 1)) (hq (K2 + 1)) (by rw [hq0, hq0]) heq

/-! ## Long trails for the rainworms simulating Turing machines -/

theorem trail_length (n : ℕ) : (RW.trail n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [RW.trail, ih]

theorem trail_get (n k : ℕ) (hk : k < n) : (RW.trail n)[k]? = some (RW.bet (!k.bodd)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [RW.trail]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [List.getElem?_append_left (by rw [trail_length]; exact h)]; exact ih h
    · rw [List.getElem?_append_right (by rw [trail_length]), trail_length]; simp

theorem cfg_prefix (cs : List ℕ) (K : ℕ) (hK : 2 * K ≤ cs.length) :
    ∀ j ≤ 2 * K, (RW.cfg cs)[j]? = some (blab j) := by
  intro j hj
  simp only [RW.cfg]
  rcases j with _ | j
  · rfl
  · have e : [alpha] ++ RW.trail cs.length ++ [RW.gam (!cs.length.bodd)] ++
        RW.enc cs.length.bodd cs ++ [eta0] =
        alpha :: (RW.trail cs.length ++ ([RW.gam (!cs.length.bodd)] ++
        RW.enc cs.length.bodd cs ++ [eta0])) := by simp
    rw [e, List.getElem?_cons_succ, List.getElem?_append_left (by rw [trail_length]; omega),
      trail_get _ _ (by omega)]
    simp only [blab]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [if_pos h]
      have : j.bodd = false := by
        have := Nat.mod_two_of_bodd j; cases hb : j.bodd <;> simp_all
      simp [this, RW.bet]
    · rw [if_neg (by omega)]
      have : j.bodd = true := by
        have := Nat.mod_two_of_bodd j; cases hb : j.bodd <;> simp_all
      simp [this, RW.bet]

section Family

open Turing RW.Sim RW.Sim.Letter

variable {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ] [Inhabited Γ] [Fintype Λ] [DecidableEq Λ]
  [Inhabited Λ]

variable (M : TM0.Machine Γ Λ) (l : List Γ)

theorem long_trails (hh : ¬ TM0.Halts M l) :
    ∀ K, ∃ w, RW.Reach (delta M l) initial w ∧ ∀ j ≤ 2 * K, w[j]? = some (blab j) := by
  have key : ∀ m, ∃ C cs, StateTransition.Reaches (TM0.step M) (TM0.init l) C ∧ Rel cs C ∧
      m ≤ cs.length ∧ RW.Reach (delta M l) initial (RW.cfg ((cs.map cell).map cL)) := by
    intro m
    induction m with
    | zero => exact ⟨_, _, Relation.ReflTransGen.refl, rel_init l, by omega, reach_fin M l⟩
    | succ m ih =>
      obtain ⟨C, cs, hC, hR, hm, hr⟩ := ih
      cases hs : TM0.step M C with
      | none => exact absurd ⟨C, hC, hs⟩ hh
      | some C' =>
        obtain ⟨cs', hc, hR'⟩ := (sim M cs C hR).2 C' hs
        have hcyc : RW.cycle (mach M l) (cs.map cell) = some (cs'.map cell) := by
          rw [cycle_cells M l cs C hR, hc]; rfl
        have := reach_cycle M l (lok_cells M l cs) hcyc
        have hlen := RW.cycle_length (mach M l) hcyc
        simp only [List.length_map] at hlen
        exact ⟨C', cs', hC.tail (by simp [hs]), hR', by omega, hr.trans this.to_reflTransGen⟩
  intro K
  obtain ⟨C, cs, -, -, hm, hr⟩ := key (2 * K)
  exact ⟨_, hr, cfg_prefix _ K (by simpa using hm)⟩

end Family

end L2
