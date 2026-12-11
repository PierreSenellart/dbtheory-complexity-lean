import Proof.Reduction
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Complexity.CookLevin.Completeness

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Thm57

theorem encCNF_polyTime : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

attribute [local fun_prop] encCNF_polyTime

theorem key_polyTime : ComputableInPolyTime key encCNF encNat := by
  unfold key; polytime

attribute [local fun_prop] key_polyTime

theorem redTup_polyTime : ComputableInPolyTime
    (fun φ => (redL φ, 4 * NN (key φ), 4 * NN (key φ), 1))
    encCNF (encPair (encList encNat) (encPair encNat (encPair encNat encNat))) := by
  unfold redL NN; polytime

end Thm57

namespace Thm57

theorem transfer {α β γ : Type} {f : α → β} {g : α → γ} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} (h : ComputableInPolyTime f encA encB)
    (hfg : ∀ a, encC (g a) = encB (f a)) : ComputableInPolyTime g encA encC := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, St, hfin, tm, fun a => by rw [hfg]; exact htm a⟩

theorem red_polyTime : ComputableInPolyTime red encCNF Spec.enc := by
  refine transfer redTup_polyTime fun φ => ?_
  rw [Spec.enc_apply]
  simp only [Spec.encFields, red]
  show frame (Spec.encFinsetNat (redS φ)) ++ _ = frame (encList encNat (redL φ)) ++ _
  rw [Spec.encFinsetNat_apply, redL_sorted]

end Thm57
