import Spec
import Proof.Final
import Proof.TransComp

/-!
# Theorem 1: CQfDP is undecidable

Reduction from the halting problem: `c ↦ Trans.tr (cqRed c)`, the CQfDP.3 instance of
Theorem 5 read as a CQfDP instance (equivalence CQfDP ⇔ CQfDP.3, `Trans.isYes_tr_iff`).
-/

namespace Main1

open Spider Green

theorem head_mem (s : ℕ) (nm : Names) (oU oL : Option ℕ) :
    (⟨rH, [.var nm.head, .var nm.tail, .var nm.ant]⟩ : CQ3.Atom) ∈ spBody s nm oU oL := by
  simp [spBody]

theorem tl_mem {s j : ℕ} (hj : j < s) (nm : Names) (oU oL : Option ℕ) :
    (⟨rTL j, [.var nm.head, .var (nm.kl j)]⟩ : CQ3.Atom) ∈ spBody s nm oU oL := by
  simp only [spBody, List.mem_cons, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨j, hj, by simp [legAtoms]⟩

theorem tu_mem {s j : ℕ} (hj : j < s) (nm : Names) (oU oL : Option ℕ) :
    (⟨rTU j, [.var nm.head, .var (nm.ku j)]⟩ : CQ3.Atom) ∈ spBody s nm oU oL := by
  simp only [spBody, List.mem_cons, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨j, hj, by simp [legAtoms]⟩

theorem kneeFree_ok {s : ℕ} (nm : Names) (f : Q1) (hf : f.Bnd s) (oU oL : Option ℕ) :
    ∀ x ∈ kneeFree nm f, ∃ a ∈ spBody s nm oU oL, CQ3.Term.var x ∈ a.args := by
  obtain ⟨I, J⟩ := f
  obtain ⟨hI, hJ⟩ := hf
  intro x hx
  simp only [kneeFree, List.mem_append] at hx
  rcases hx with hx | hx
  · cases J with
    | none => simp at hx
    | some j =>
      simp only [List.mem_singleton] at hx
      exact ⟨_, tl_mem (j := j) hJ nm oU oL, by simp [hx]⟩
  · cases I with
    | none => simp at hx
    | some i =>
      simp only [List.mem_singleton] at hx
      exact ⟨_, tu_mem (j := i) hI nm oU oL, by simp [hx]⟩

theorem query_ok {s : ℕ} (ρ : Rule) (hρ : ρ.Bnd s) : Trans.FreeOK (query s ρ) := by
  obtain ⟨amp, f1, f2⟩ := ρ
  obtain ⟨h1, h2⟩ := hρ
  intro x hx
  simp only [query, List.mem_append] at hx
  have k1 := kneeFree_ok (nmC 0) f1 h1 f1.I f1.J
  have k2 := kneeFree_ok (nm1 amp) f2 h2 f2.I f2.J
  have hd1 := head_mem s (nmC 0) f1.I f1.J
  have hd2 := head_mem s (nm1 amp) f2.I f2.J
  simp only [query, List.mem_append]
  rcases hx with (hx | hx) | hx
  · cases amp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl
    · exact ⟨_, Or.inl hd1, by simp [nmC]⟩
    · exact ⟨_, Or.inr hd2, by simp [nm1, nmC]⟩
    · exact ⟨_, Or.inl hd1, by simp [nmC]⟩
    · exact ⟨_, Or.inr hd2, by simp [nm1, nmC]⟩
  · obtain ⟨a, ha, hxa⟩ := k1 x hx
    exact ⟨a, Or.inl ha, hxa⟩
  · obtain ⟨a, ha, hxa⟩ := k2 x hx
    exact ⟨a, Or.inr ha, hxa⟩

theorem instOK_instOf (T : List GRule) : Trans.InstOK (instOf T) := by
  refine ⟨fun q hq => ?_, fun x hx => by simp [instOf, inst, query0] at hx⟩
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hq
  exact query_ok ρ (bnd_precompile T ρ hρ)

theorem instOK_cqRed (c : Nat.Partrec.Code) : Trans.InstOK (cqRed c) := instOK_instOf _

theorem red1_iff (c : Nat.Partrec.Code) :
    Problem.IsYes (Trans.tr (cqRed c)) ↔ ¬ (c.eval 0).Dom :=
  (Trans.isYes_tr_iff _ (instOK_cqRed c)).trans (cqRed_iff c)

attribute [local instance] Spec.primcodable CQ3Spec.primcodable

theorem computable_red1 : Computable fun c => Trans.tr (cqRed c) :=
  Trans.primrec_tr.to_comp.comp computable_cqRed

theorem main_thm1 : MainStatement := by
  intro h
  have hn : ComputablePred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun c => Trans.tr (cqRed c), computable_red1, fun c => (red1_iff c).symm⟩ h
  exact ComputablePred.halting_problem 0 (hn.not.of_eq fun _ => not_not)

end Main1
