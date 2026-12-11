import Proof.Root
import Proof.Dist
import Proof.Member
import Proof.Children

/-!
# The fixed part: the schema and the ultrametric admit an implicit ultrametric tree

This assembles the machines Root, Children, Member and Dist into the fixed part `theParam`
of the problem.
-/

namespace Proof

open Turing Problem

theorem outputsInTime_mono {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {o : Option (List (tm.Γ tm.k₁))}
    {m m' : ℕ} (h : Nonempty (TM2OutputsInTime tm l o m)) (hm : m ≤ m') :
    Nonempty (TM2OutputsInTime tm l o m') := by
  obtain ⟨⟨e, he⟩⟩ := h
  exact ⟨⟨e, he.trans hm⟩⟩

/-- The polynomial bounding Root, Children and Member. -/
noncomputable def treePoly : Polynomial ℕ := Polynomial.C 20 * Polynomial.X + Polynomial.C 20

theorem treePoly_eval (x : ℕ) : treePoly.eval x = 20 * x + 20 := by
  simp [treePoly]

theorem chProg_noPop (l : CL) : NoPop K5.out (chProg l) := by
  cases l <;> simp [chProg, NoPop]

theorem isBall_nonempty {n : ℕ} {cls : List Clause} {id : List Bool}
    (h : IsBall uD (semOf n cls) (Bw (semOf n cls) id)) : (Bw (semOf n cls) id).Nonempty := by
  obtain ⟨a, ha, r, hr⟩ := h
  refine ⟨a, ?_⟩
  rw [hr]
  simp [ball, ha, uD]

theorem admits_tree : AdmitsImplicitUltrametricTree reprs sem uD := by
  refine ⟨idBall, Root, Children, Member, treePoly, ?_⟩
  rintro I ⟨n, cls, hv, rfl⟩
  refine ⟨⟨[], outputsInTime_mono (root_outputs _) (by rw [treePoly_eval]; omega), ?_⟩, ?_⟩
  · simp [idBall, Bw_nil]
  intro id hball
  rw [idBall, sem_encode hv] at hball
  have hne := isBall_nonempty hball
  have hid := Bw_semOf_length hne
  refine ⟨?_, ?_⟩
  · -- Children
    obtain ⟨T, v, so, sa, sb, sc, hT, hrun, hitems⟩ := children_run hv id hid
    have hx : (pairWord (encode n cls) id).map Children.inputAlphabet.symm =
        pairWord (encode n cls) id := List.map_id _
    have hinit : initList Children.tm ((pairWord (encode n cls) id).map
        Children.inputAlphabet.symm) = chInit (encode n cls) id := by
      refine initList_eq _ _ _ rfl rfl ?_ ?_
      · rw [hx]; rfl
      · intro k hk; cases k <;> first | rfl | exact absurd rfl hk
    have hrunAt : runAt Children.tm ((pairWord (encode n cls) id).map
        Children.inputAlphabet.symm) T = some (ccfg none v [] so sa sb sc) := by
      unfold runAt
      rw [hinit]
      exact hrun
    have hhalt : IsHalted (tm := Children.tm) (ccfg none v [] so sa sb sc) := rfl
    have hitems' : itemsAt Children (ccfg none v [] so sa sb sc) = childrenOut n cls id := by
      unfold itemsAt outputWord
      rw [← hitems]
      congr 1
      exact List.map_id _
    refine ⟨fun t c c' h h' => outputWord_prefix Children.tm chProg_noPop _ t c c' h h',
      delay_of_halt Children.tm _ T _ _ hrunAt hhalt
        (by rw [treePoly_eval]; exact hT) _, T, _, hrunAt, hhalt, ?_⟩
    have hfun : idBall (encode n cls) = Bw (semOf n cls) := by
      funext w; rw [idBall, sem_encode hv]
    rw [hitems', hfun, sem_encode hv]
    exact childrenOut_spec hne
  · -- Member
    obtain ⟨out, hout, hval⟩ := member_spec hv id hid
    refine ⟨out, outputsInTime_mono hout (by rw [treePoly_eval]; omega), ?_⟩
    rw [hval, idBall, sem_encode hv]
    exact member_mem hne

/-- The polynomial bounding Dist. -/
noncomputable def distPoly : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 4

theorem u_polyTime : IsPolyTimeComputableOn Set.univ uD := by
  refine ⟨Dist, distPoly, fun a _ b _ => ?_⟩
  obtain ⟨out, h, rest⟩ := dist_spec a b
  exact ⟨out, outputsInTime_mono h (by simp [distPoly]), rest⟩

theorem sem_nonempty' : ∀ I ∈ reprs, (sem I).Nonempty := by
  rintro I ⟨n, cls, hv, rfl⟩
  rw [sem_encode hv]
  exact semOf_nonempty n cls

/-- The fixed part of the construction. -/
noncomputable def theParam : Param where
  U := Set.univ
  reprs := reprs
  sem := sem
  u := uD
  U_infinite := Set.infinite_univ
  u_ultrametric := uD_isUltrametric
  sem_subset := fun _ _ => Set.subset_univ _
  sem_nonempty := sem_nonempty'
  u_polyTime := u_polyTime
  admits_tree := admits_tree

end Proof
