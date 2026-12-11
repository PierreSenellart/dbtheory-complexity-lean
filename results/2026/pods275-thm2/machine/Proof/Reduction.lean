import Proof.Model
import Proof.Names

/-!
# Correctness of the reduction: `ψ` is finitely satisfiable iff `T ψ` is a no-instance
-/

open Problem Cslib.Logic.FO

namespace Red

open Classical

theorem goodOf_ground (ψ : RawFormula) : Ground (goodOf ψ) := by
  intro a ha t ht x
  simp only [goodOf, good, List.mem_cons, List.mem_map] at ha
  rcases ha with rfl | rfl | ⟨b, -, rfl⟩
  · simp at ht; rcases ht with rfl | rfl <;> simp
  · simp at ht; rcases ht with rfl | rfl <;> simp
  · simp only [venusAtom, List.mem_map] at ht
    obtain ⟨_, _, rfl⟩ := ht
    simp

/-- The ground part of the small disjuncts holds. -/
def GH (D : Str) (ψ : RawFormula) : Prop :=
  ∀ a ∈ goodOf ψ ++ planet Term.mars, a.Holds D (fun _ => D.venus)

theorem eval_small_sum (D : Str) (ψ : RawFormula) :
    UCQ.eval D (small ψ) = if GH D ψ then cntL D (Um D) (srcSmall ψ) else 0 := by
  have hsc := src_scoped ψ
  unfold UCQ.eval small cntL
  rw [List.map_map]
  have : ∀ p ∈ srcSmall ψ, (CQ.eval D ∘ fun p : CQ × ℕ =>
      goodOf ψ ++ planet Term.mars ++ relat Term.mars p.1 p.2) p =
      if GH D ψ then cnt D (Um D) p.1 p.2 else 0 := by
    intro p hp
    simp only [Function.comp]
    rw [eval_small D _ (goodOf_ground ψ) p.1 p.2 (hsc p (List.mem_append.2 (Or.inl hp)))]
    unfold GH
    split_ifs <;> rfl
  rw [List.map_congr_left this]
  split_ifs
  · rfl
  · simp

theorem cnt_nil_one (D : Str) (U : D.Dom → Prop) : cnt D U [] 1 = Nat.card {a // U a} := by
  unfold cnt Asg
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => by simp))]
  exact Nat.card_congr (Equiv.funUnique (Fin 1) _)

theorem cntL_small (D : Str) (U : D.Dom → Prop) (ψ : RawFormula) :
    cntL D U (srcSmall ψ) = 2 * cntL D U (srcB ψ) + 2 * Nat.card {a // U a} := by
  simp only [srcSmall, cntL_append]
  simp only [cntL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt_nil_one]
  ring

theorem cntL_big (D : Str) (U : D.Dom → Prop) (ψ : RawFormula) :
    cntL D U (srcBig ψ) = 2 * cntL D U (srcA ψ) := by
  simp only [srcBig, cntL_append]; ring

theorem holds_venus_of_good {D : Str} {ψ : RawFormula} (hg : GH D ψ) :
    ∀ p ∈ srcBig ψ, ∀ a ∈ p.1, a.Holds D (fun _ => D.venus) := by
  intro p hp a ha
  have hmem : venusAtom a ∈ goodOf ψ := by
    simp only [goodOf, good, List.mem_cons, List.mem_map, List.mem_flatMap]
    exact Or.inr (Or.inr ⟨a, ⟨p, List.mem_append.2 (Or.inr hp), ha⟩, rfl⟩)
  have h := hg _ (List.mem_append.2 (Or.inl hmem))
  have hs := src_scoped ψ p (List.mem_append.2 (Or.inr hp)) a ha
  unfold Atom.Holds venusAtom at h
  have e : (a.args.map fun _ => Term.venus).map (Term.eval D fun _ => D.venus) =
      a.args.map (Term.eval D fun _ => D.venus) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    obtain ⟨i, -, rfl⟩ := hs t ht
    rfl
  unfold Atom.Holds
  rw [e] at h
  exact h

theorem holds_two' {D : Str} {g : ℕ → D.Dom} {n : ℕ} {t₁ t₂ : Term}
    (h : (⟨n, [t₁, t₂]⟩ : Atom).Holds D g) : D.rel n [t₁.eval D g, t₂.eval D g] :=
  holds_two.1 h

/-- If `ψ` has no finite model, `T ψ` is a yes-instance. -/
theorem forward (ψ : RawFormula) (hψ : ¬ ψ.FinSat) : IsYes (T ψ) := by
  refine ⟨by simp [T, small, srcSmall], wellFormed ψ, fun D hD => ?_⟩
  show UCQ.eval D (small ψ) ≤ CQ.eval D (big ψ)
  rw [eval_small_sum]
  split_ifs with gh
  · have hV := holds_two' (gh ⟨nV, [Term.venus, Term.venus]⟩ (by simp [goodOf, good]))
    have hR := holds_two' (gh ⟨nR, [Term.venus, Term.venus]⟩ (by simp [goodOf, good]))
    have hm1 := holds_two' (gh ⟨nR, [Term.venus, Term.mars]⟩ (by simp [planet]))
    have hm2 := holds_two' (gh ⟨nR, [Term.mars, Term.venus]⟩ (by simp [planet]))
    simp only [Term.eval] at hV hR hm1 hm2
    have hlb := le_eval_cqize D hD (srcBig ψ)
      (fun p hp => src_scoped ψ p (List.mem_append.2 (Or.inr hp))) hR hV hm1 hm2
      (holds_venus_of_good gh)
    have hbad : ∀ z : {a // Um D a}, ∃ p ∈ allPieces ψ, Bad D (Um D) p z := by
      intro z
      by_contra h
      simp only [not_exists, not_and] at h
      exact hψ (decode z ψ h)
    have hcard := card_le_viol_of_bad D (Um D) _ hbad
    have hid := total_identity D (Um D) (allPieces ψ)
    rw [cntL_small]
    unfold big
    rw [cntL_big] at hlb
    unfold srcA srcB at *
    omega
  · exact Nat.zero_le _

/-- If `ψ` has a finite model, `T ψ` is a no-instance. -/
theorem backward (ψ : RawFormula) (hψ : ψ.FinSat) : ¬ IsYes (T ψ) := by
  obtain ⟨M, hM, hne, I, v, hv⟩ := hψ
  rintro ⟨-, -, H⟩
  have hsm := H (mr I) (mr_nontrivial I)
  have gh : GH (mr I) ψ := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · simp only [goodOf, good, List.mem_cons, List.mem_map, List.mem_flatMap] at ha
      rcases ha with rfl | rfl | ⟨b, ⟨q, hq, hb⟩, rfl⟩
      · rw [holds_two, mr_rel_V]; simp [Term.eval]
      · rw [holds_two, mr_rel_R]; simp [Term.eval]
      · have hn := src_named ψ q hq b hb
        unfold Atom.Holds venusAtom
        rw [List.map_map]
        convert mr_ground_sigma I hn.1 hn.2.1 b.args.length using 2
        simp [Function.comp_def, Term.eval, List.map_const']
    · simp only [planet, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [holds_two, mr_rel_R]; simp [Term.eval]
      · rw [holds_two, mr_rel_R]; simp [Term.eval]
  change UCQ.eval (mr I) (small ψ) ≤ CQ.eval (mr I) (big ψ) at hsm
  rw [eval_small_sum, if_pos gh] at hsm
  have hub := eval_cqize_le (mr I) (srcBig ψ)
    (fun p hp => src_scoped ψ p (List.mem_append.2 (Or.inr hp)))
    (fun u h1 h2 => by
      rw [mr_rel_R] at h1
      simp at h1
      rcases h1 with rfl | rfl
      · left; rfl
      · right; rfl)
    (by rw [mr_rel_R]; simp)
    (fun u h => by
      rw [mr_rel_V] at h
      simp at h
      exact h)
  have hid := total_identity (mr I) (Um (mr I)) (allPieces ψ)
  have hV0 : ((allPieces ψ).map (viol (mr I) (Um (mr I)))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact viol_all_zero ψ v hv p hp
  have hcard : 1 ≤ Nat.card {a // Um (mr I) a} := by
    have : Nonempty {a // Um (mr I) a} := ⟨ofM I dflt⟩
    exact Nat.card_pos
  rw [cntL_small] at hsm
  unfold big at hsm
  rw [cntL_big] at hub
  unfold srcA srcB at *
  omega

theorem reduction (ψ : RawFormula) : ψ.FinSat ↔ ¬ IsYes (T ψ) :=
  ⟨backward ψ, fun h => by_contra fun h' => h (forward ψ h')⟩

end Red
