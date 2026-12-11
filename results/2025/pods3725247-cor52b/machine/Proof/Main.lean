import Spec
import Proof.SATPart
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Corollary 5.2 (second item)
-/

namespace Proof

open Problem Cslib.Logic.PL Turing.MultiTapeTM Cslib.Complexity

/-! ## The setup from a strong cycle -/

theorem exists_setup {keys : KeySpec} {q : Query} (sjf : q.SelfJoinFree)
    (h : HasStrongCycle keys q) : Nonempty (Setup keys q) := by
  classical
  obtain ⟨iF, iG, ⟨⟨hne, y, hy, hyatt⟩, hstrong⟩, ⟨_, k, hk, hkatt⟩⟩ := exists_strong_two_cycle h
  obtain ⟨x₁, hx₁, hnx₁, hrx⟩ := attacks_iff.1 hyatt
  obtain ⟨z₁, hz₁, hnz₁, hrz⟩ := attacks_iff.1 hkatt
  have hny : ¬ Plus keys q iF y := rtg_end hnx₁ hrx
  have hnk : ¬ Plus keys q iG k := rtg_end hnz₁ hrz
  let X : ℕ → Prop := fun u => InClosure (fdsAll keys q) (keyVars keys q[iF]) u
  let cat : ℕ → Bool × Bool × Bool := fun u =>
    (decide (¬ X u), decide (¬ Plus keys q iG u), decide (¬ Plus keys q iF u))
  have c1 : ∀ u, (cat u).1 = false ↔ X u := by intro u; simp [cat]
  have c2 : ∀ u, (cat u).2.1 = false ↔ Plus keys q iG u := by intro u; simp [cat]
  have c3 : ∀ u, (cat u).2.2 = false ↔ Plus keys q iF u := by intro u; simp [cat]
  have c2' : (fun u => (cat u).2.1 = true) = fun u => ¬ Plus keys q iG u := by
    funext u; simp [cat]
  have c3' : (fun u => (cat u).2.2 = true) = fun u => ¬ Plus keys q iF u := by
    funext u; simp [cat]
  have hrel : q[iF].rel ≠ q[iG].rel := by
    intro he
    apply hne
    have hnd : (q.map Atom.rel).Nodup := sjf
    have := (hnd.getElem_inj_iff (i := iF.1) (j := iG.1) (hi := by simp) (hj := by simp)).1
      (by simpa using he)
    exact Fin.ext this
  refine ⟨{
    F := q[iF]
    G := q[iG]
    hF := List.getElem_mem _
    hG := List.getElem_mem _
    hFG := hrel
    cat := cat
    keyF_C := fun y hy => (c1 y).2 (.base hy)
    keyF_S := fun y hy => (c3 y).2 (.base hy)
    keyF_V := ⟨k, hk, by simpa [cat] using hnk⟩
    argsF_C := fun u hu => (c1 u).2
      (.step (atomFD_mem_fdsAll (List.getElem_mem _)) (fun y hy => .base hy) hu)
    argsF_S := ⟨x₁, nonKeyVars_sub_args hx₁, by simpa [cat] using hnx₁⟩
    keyG_V := fun y hy => (c2 y).2 (.base hy)
    keyG_C := by
      simp only [not_forall] at hstrong
      obtain ⟨y', hy', hny'⟩ := hstrong
      exact ⟨y', hy', by simpa [cat, X] using hny'⟩
    argsG_V := ⟨z₁, nonKeyVars_sub_args hz₁, by simpa [cat] using hnz₁⟩
    argsG_S := ⟨y, keyVars_sub_args hy, by simpa [cat] using hny⟩
    clos_C := fun H hH hkey u hu => (c1 u).2
      (.step (atomFD_mem_fdsAll hH) (fun y hy => (c1 y).1 (hkey y hy)) hu)
    clos_V := fun H hH hHG hkey u hu => (c2 u).2
      (.step (atomFD_mem_fdsWithout hH iG hHG) (fun y hy => (c2 y).1 (hkey y hy)) hu)
    clos_S := fun H hH hHF hkey u hu => (c3 u).2
      (.step (atomFD_mem_fdsWithout hH iF hHF) (fun y hy => (c3 y).1 (hkey y hy)) hu)
    pathS := ⟨x₁, nonKeyVars_sub_args hx₁, y, keyVars_sub_args hy,
      by simpa [cat] using hnx₁, by rw [c3']; exact hrx⟩
    pathV := ⟨z₁, nonKeyVars_sub_args hz₁, k, keyVars_sub_args hk,
      by simpa [cat] using hnz₁, by rw [c2']; exact hrz⟩ }⟩

/-! ## Yes-instances -/

namespace Setup

variable {keys : KeySpec} {q : Query} (S : Setup keys q)

theorem valid {M : ℕ} (hM : 1 ≤ M) {T : List Trip} (hT : T ≠ []) : Valid q (S.db M T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, _, a, ha, rfl⟩ := (S.mem_db_facts (M := M)).1 hf
    exact ⟨a, ha, rfl, by simp⟩
  · apply List.Nodup.map_on _ (List.nodup_eraseDupsBy_eq _)
    intro x hx y hy hxy
    obtain ⟨t, _, a, _, rfl⟩ := (S.mem_db_facts (M := M)).1 hx
    obtain ⟨t', _, b, _, rfl⟩ := (S.mem_db_facts (M := M)).1 hy
    simp only [Prod.mk.injEq] at hxy
    simp only [ann, hxy.1, hxy.2]
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hT
    refine ⟨_, (S.mem_db_facts (M := M)).2 ⟨t, ht, S.F, S.hF, rfl⟩, ?_⟩
    simp only [ann, if_true]
    omega

theorem dvd_F {M : ℕ} (hM : 1 ≤ M) {T : List Trip} {D' : BagDB}
    (hR : IsRepair keys q (S.db M T).toDB D') (tup : List ℕ) : M ∣ D' S.F.rel tup := by
  classical
  by_cases h : D' S.F.rel tup = 0
  · rw [h]; exact dvd_zero _
  · obtain ⟨h1, h2⟩ := repair_sub hR h
    rw [h2]
    have hin := (S.toDB_ne_zero hM).1 h1
    rw [toDB_eq, if_pos hin, if_pos rfl]

end Setup

theorem isYes_iff (P : Param) (S : Setup P.keys P.q) {M : ℕ} (hM1 : 1 ≤ M) (hMε : P.ε < M)
    {T : List Trip} (hT : T ≠ []) :
    IsYes P (S.db M T) ↔
      ∃ D', IsRepair P.keys P.q (S.db M T).toDB D' ∧ valueOn P.q (S.db M T) D' = 0 := by
  have hV := S.valid hM1 hT
  constructor
  · rintro ⟨hv, h0⟩
    obtain ⟨D', hR, hval, _⟩ := P.solve_admissible _ hv
    exact ⟨D', hR, by rw [← hval, h0]⟩
  · rintro ⟨D', hR, h0⟩
    refine ⟨hV, ?_⟩
    have hmca : mCA P.keys P.q (S.db M T) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨D', hR, h0.symm⟩)
    obtain ⟨D'', hR'', hval, hle⟩ := P.solve_admissible _ hV
    rw [hmca] at hle
    simp only [Nat.cast_zero, zero_add, div_one] at hle
    have hlt : P.solve (S.db M T) < M := by
      have : (P.solve (S.db M T) : ℝ) < M := lt_of_le_of_lt hle hMε
      exact_mod_cast this
    have hdvd : M ∣ P.solve (S.db M T) := by
      rw [hval]
      exact dvd_value S.hF (S.dvd_F hM1 hR'')
    exact Nat.eq_zero_of_dvd_of_lt hdvd hlt

/-! ## The reduction -/

def factsOf (A : List (ℕ × List (Bool × Bool × Bool) × ℕ)) (T : List Trip) :
    List (ℕ × List ℕ × ℕ) :=
  T.flatMap fun t => A.map fun d => (d.1, d.2.1.map (fun b => code b t), d.2.2)

def reduceWith (A : List (ℕ × List (Bool × Bool × Bool) × ℕ)) (φ : CNF ℕ) : Instance :=
  ⟨(factsOf A (triplesOf (pre φ))).eraseDupsBy (fun a b => decide (a = b))⟩

theorem reduceWith_polyTime (A : List (ℕ × List (Bool × Bool × Bool) × ℕ)) :
    ComputableInPolyTime (reduceWith A) encCNF Spec.enc := by
  have h1 : ComputableInPolyTime pre (encList (encList (encPair encNat encBool)))
      (encList (encList (encPair encNat encBool))) := by
    unfold pre
    polytime
  have h2 : ComputableInPolyTime triplesOf (encList (encList (encPair encNat encBool)))
      (encList (encPair encNat (encPair encNat encNat))) := by
    unfold triplesOf gadget
    polytime
  have h3 : ComputableInPolyTime (factsOf A) (encList (encPair encNat (encPair encNat encNat)))
      (encList Spec.encFact) := by
    unfold factsOf code
    polytime
  have h4 : ComputableInPolyTime
      (fun l : List (ℕ × List ℕ × ℕ) => l.eraseDupsBy (fun a b => decide (a = b)))
      (encList Spec.encFact) (encList Spec.encFact) := by
    polytime
  have h5 := Spec.enc_mk_polyTime (h4.comp (h3.comp (h2.comp h1)))
  exact h5

theorem db_eq (P : Param) (S : Setup P.keys P.q) (M : ℕ) (φ : CNF ℕ) :
    S.db M (triplesOf (pre φ)) =
      reduceWith (P.q.map fun a => (a.rel, a.args.map S.cat, S.ann M a)) φ := by
  unfold Setup.db reduceWith factsOf Setup.factsRaw
  simp only [List.map_map, Function.comp_def]
  rfl

theorem main' : MainStatement := by
  intro P
  obtain ⟨S⟩ := exists_setup P.selfJoinFree P.strongCycle
  set M : ℕ := ⌊P.ε⌋₊ + 1 with hMdef
  have hM1 : 1 ≤ M := by omega
  have hMε : P.ε < M := by
    rw [hMdef]
    push_cast
    exact Nat.lt_floor_add_one P.ε
  refine CookLevin.SAT_npHard.trans ⟨reduceWith
    (P.q.map fun a => (a.rel, a.args.map S.cat, S.ann M a)),
    reduceWith_polyTime _, fun φ => ?_⟩
  rw [← db_eq P S M φ]
  show φ.Satisfiable ↔ IsYes P (S.db M (triplesOf (pre φ)))
  rw [isYes_iff P S hM1 hMε (triplesOf_ne_nil _), ← sat_pre, msat_iff (pre_ne_nil φ)]
  constructor
  · rintro ⟨α, hα⟩
    exact S.falsifying_of_msat P.selfJoinFree hM1 (tripsOK _) hα
  · rintro ⟨D', hR, h0⟩
    exact S.msat_of_falsifying P.selfJoinFree hM1 (tripsOK _) hR h0

end Proof
