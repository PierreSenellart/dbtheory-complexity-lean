import Proof.Construction

/-!
# If PCP has a solution, EqSat terminates on every E-graph
-/

set_option linter.unusedSimpArgs false

namespace Proof

open Problem Cslib.PostCorrespondence

variable {P : List Dom}

/-- Once `goal` is in the support, the next E-graph is the full relation. -/
theorem ico_eq_top_of_goal {Q : Pat → Pat → Prop} (hQ : GroundRel (sigOf P.length) Q)
    (hg : Q goalP goalP) :
    ico (sigOf P.length) (rulesOf P) Q = TopRel (sigOf P.length) := by
  have hR := rulesOf_wf P
  have hI := isPCR_ico hR hQ
  funext a b
  apply propext
  constructor
  · intro h
    refine ico_le (isPCR_top _) (fun a b h => hQ a b h) ?_ a b h
    intro r hr s hs _
    exact ⟨Pat.groundWF_subst hs (hR r hr).1, Pat.groundWF_subst hs (hR r hr).2.1⟩
  · rintro ⟨ha, hb⟩
    have key : ∀ t, t.GroundWF (sigOf P.length) →
        ico (sigOf P.length) (rulesOf P) Q t goalP := by
      intro t ht
      induction ht with
      | app f ts hf hlen hts ih =>
        have hf' : f < P.length + 6 := by simpa using hf
        have hmem : rgoal f ∈ rulesOf P :=
          mem_rulesOf.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hf', rfl⟩))))
        have h1 := ico_rule (sig := sigOf P.length) (P := Q) hmem (s := fun _ => epsP) (fun _ => free_epsP.groundWF)
          (by simpa [rgoal] using hg)
        simp only [rgoal, subst_goalP, Pat.subst_app, List.map_replicate] at h1
        have h2 := hI.congr f (List.replicate (arity f) goalP) ts
          (by rw [hlen, sigOf_getElem]; simp) (by
            intro i h₁ h₂
            simp only [List.getElem_replicate]
            exact hI.symm _ _ (ih _ (List.getElem_mem h₂))) (hI.right h1)
        exact hI.symm _ _ (hI.trans _ _ _ h1 h2)
    exact hI.trans _ _ _ (key a ha) (hI.symm _ _ (key b hb))

variable {G : FinAutomaton} (hG : G.OverSig (sigOf P.length))
include hG

local notation "It" => icoIter (sigOf P.length) (rulesOf P) G

theorem terminates_of_goal {m : ℕ} (h : It m goalP goalP) :
    EqSatTerminates (sigOf P.length) (rulesOf P) G := by
  have hR := rulesOf_wf P
  have h1 : It (m + 1) = TopRel (sigOf P.length) :=
    ico_eq_top_of_goal (groundRel_icoIter hR hG m) h
  refine ⟨m + 1, ?_⟩
  rw [icoIter_succ, h1]
  exact ico_eq_top_of_goal (isPCR_top _).groundRel ⟨groundWF_goalP, groundWF_goalP⟩

theorem k_chain {m : ℕ} (h : It m (.app 1 [epsP, epsP]) (.app 1 [epsP, epsP])) :
    ∀ J : List ℕ, (∀ j ∈ J, j < P.length) → It (m + J.length) (kTerm P J) (kTerm P J) := by
  have hR := rulesOf_wf P
  intro J
  induction J with
  | nil => intro _; simpa [kTerm] using h
  | cons j J ih =>
    intro hJ
    have hj : j < P.length := hJ j (by simp)
    have hJ' : ∀ j' ∈ J, j' < P.length := fun j' h' => hJ j' (List.mem_cons_of_mem _ h')
    have hmem : r1 j (dom P j) ∈ rulesOf P := mem_rulesOf.mpr (Or.inl ⟨j, hj, Or.inl rfl⟩)
    have := icoIter_rule hR hG hmem
      (s := sub3 (idxP J) (wordP (tp P J) epsP) epsP)
      (sub3_ground (free_idxP hJ').groundWF (free_wordP free_epsP).groundWF
        free_epsP.groundWF free_epsP.groundWF)
      (by simpa [r1, kTerm] using ih hJ')
    simpa [r1, kTerm, wordP_append, Nat.add_assoc] using this

theorem r_start {m j : ℕ} {J : List ℕ} (hj : j < P.length) (hJ : ∀ j' ∈ J, j' < P.length)
    (h : It m (kTerm P (j :: J)) (kTerm P (j :: J))) :
    It (m + 1) (.app 2 [idxP (j :: J), wordP (tp P (j :: J)) epsP])
      (.app 2 [idxP (j :: J), wordP (tp P (j :: J)) epsP]) := by
  have hR := rulesOf_wf P
  have hmem : r2 j ∈ rulesOf P := mem_rulesOf.mpr (Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩)
  have := icoIter_rule hR hG hmem
    (s := sub3 (idxP J) (wordP (tp P (j :: J)) epsP) epsP)
    (sub3_ground (free_idxP hJ).groundWF (free_wordP free_epsP).groundWF
      free_epsP.groundWF free_epsP.groundWF)
    (by simpa [r2, kTerm] using h)
  simpa [r2] using this

theorem r_chain : ∀ J : List ℕ, (∀ j ∈ J, j < P.length) → ∀ (m : ℕ) (J' : List ℕ)
    (w : List Bool), (∀ j ∈ J', j < P.length) →
    It m (.app 2 [idxP (J ++ J'), wordP (bt P J ++ w) epsP])
      (.app 2 [idxP (J ++ J'), wordP (bt P J ++ w) epsP]) →
    It (m + J.length) (.app 2 [idxP J', wordP w epsP]) (.app 2 [idxP J', wordP w epsP]) := by
  have hR := rulesOf_wf P
  intro J
  induction J with
  | nil => intro _ m J' w _ h; simpa using h
  | cons j J ih =>
    intro hJ m J' w hJ' h
    have hj : j < P.length := hJ j (by simp)
    have hJ0 : ∀ j' ∈ J, j' < P.length := fun j' h' => hJ j' (List.mem_cons_of_mem _ h')
    have hmem : r3 j (dom P j) ∈ rulesOf P :=
      mem_rulesOf.mpr (Or.inl ⟨j, hj, Or.inr (Or.inr rfl)⟩)
    have hJJ : ∀ j' ∈ J ++ J', j' < P.length := by
      intro j' h'
      rcases List.mem_append.mp h' with h' | h'
      · exact hJ0 j' h'
      · exact hJ' j' h'
    have := icoIter_rule hR hG hmem
      (s := sub3 (idxP (J ++ J')) epsP (wordP (bt P J ++ w) epsP))
      (sub3_ground (free_idxP hJJ).groundWF free_epsP.groundWF
        (free_wordP free_epsP).groundWF free_epsP.groundWF)
      (by simpa [r3, wordP_append] using h)
    have := ih hJ0 (m + 1) J' w hJ' (by simpa [r3] using this)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem terminates_of_keps (hsol : Solvable P) {m : ℕ}
    (h : It m (.app 1 [epsP, epsP]) (.app 1 [epsP, epsP])) :
    EqSatTerminates (sigOf P.length) (rulesOf P) G := by
  have hR := rulesOf_wf P
  obtain ⟨I, hne, hI, heq⟩ := (solvable_iff P).mp hsol
  obtain ⟨j, J, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hj : j < P.length := hI j (by simp)
  have hJ : ∀ j' ∈ J, j' < P.length := fun j' h' => hI j' (List.mem_cons_of_mem _ h')
  have h1 := r_start hG hj hJ (k_chain hG h _ hI)
  rw [heq] at h1
  have h2 := r_chain hG (j :: J) hI _ [] [] (by simp) (by simpa using h1)
  have hmem : r4 ∈ rulesOf P := mem_rulesOf.mpr (Or.inr (Or.inl rfl))
  have h3 := icoIter_rule hR hG hmem (s := fun _ => epsP) (fun _ => free_epsP.groundWF)
    (by simpa [r4] using h2)
  exact terminates_of_goal hG (by simpa [r4] using h3)

theorem keps_of_kr {m f : ℕ} (hf : f = 1 ∨ f = 2) {a b : Pat}
    (h : It m (.app f [a, b]) (.app f [a, b])) :
    It (m + 1) (.app 1 [epsP, epsP]) (.app 1 [epsP, epsP]) := by
  have hR := rulesOf_wf P
  obtain ⟨hgr, -⟩ := groundRel_icoIter hR hG m _ _ h
  obtain ⟨-, -, hargs⟩ := Pat.groundWF_app_iff.mp hgr
  have hs := sub3_ground (hargs a (by simp)) (hargs b (by simp)) free_epsP.groundWF
    free_epsP.groundWF
  rcases hf with rfl | rfl
  · have hmem : rst1 ∈ rulesOf P := mem_rulesOf.mpr (Or.inr (Or.inr (Or.inl rfl)))
    simpa [rst1] using icoIter_rule hR hG hmem hs (by simpa [rst1] using h)
  · have hmem : rst2 ∈ rulesOf P := mem_rulesOf.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    simpa [rst2] using icoIter_rule hR hG hmem hs (by simpa [rst2] using h)

omit hG in
theorem positive (hsol : Solvable P) (G : FinAutomaton) (hG : G.IsEGraph (sigOf P.length)) :
    EqSatTerminates (sigOf P.length) (rulesOf P) G := by
  have hR := rulesOf_wf P
  have hO := hG.1
  by_cases hm : ∃ r ∈ rulesOf P, ∃ s : ℕ → Pat, (∀ x, (s x).GroundWF (sigOf P.length)) ∧
      icoIter (sigOf P.length) (rulesOf P) G 1 (r.lhs.subst s) (r.lhs.subst s)
  · obtain ⟨r, hr, s, -, hl⟩ := hm
    rcases mem_rulesOf.mp hr with ⟨j, hj, rfl | rfl | rfl⟩ | rfl | rfl | rfl | ⟨f, hf, rfl⟩
    · exact terminates_of_keps hO hsol (keps_of_kr hO (Or.inl rfl) (by simpa [r1] using hl))
    · exact terminates_of_keps hO hsol (keps_of_kr hO (Or.inl rfl) (by simpa [r2] using hl))
    · exact terminates_of_keps hO hsol (keps_of_kr hO (Or.inr rfl) (by simpa [r3] using hl))
    · exact terminates_of_keps hO hsol (keps_of_kr hO (Or.inr rfl) (by simpa [r4] using hl))
    · exact terminates_of_keps hO hsol (keps_of_kr hO (Or.inl rfl) (by simpa [rst1] using hl))
    · exact terminates_of_keps hO hsol (keps_of_kr hO (Or.inr rfl) (by simpa [rst2] using hl))
    · exact terminates_of_goal hO (by simpa [rgoal] using hl)
  · exact ⟨1, ico_eq_self_of_noMatch (isPCR_icoIter_succ hR hO 0) hm⟩

end Proof
