import Proof.SchemaWF

/-! # Semantics of the schema: stages -/

namespace Proof

open Problem

namespace Sch

variable {Λ : Type} {S : Sch Λ} {P : List Rule} (D : Database)

variable (S) in
def Nx (e e' : ℕ) : Prop := (⟨S.nN, [e, e']⟩ : Atom) ∈ D

variable (S) in
def Lb (e : ℕ) (ℓ : Λ) : Prop := (⟨S.q ℓ, [e]⟩ : Atom) ∈ D

variable (S) in
def IsPath (e : ℕ → ℕ) : Prop := ∀ i < S.W, Nx S D (e i) (e (i + 1))

variable (S) in
def WinErr (d : ℕ) : Prop :=
  ∃ e, e 0 = d ∧ IsPath S D e ∧ ∃ a b c d', S.Err a b c d' ∧ Lb S D (e 0) a ∧
    Lb S D (e 1) b ∧ Lb S D (e 2) c ∧ Lb S D (e S.W) d'

variable (S) in
def InitE (d : ℕ) : Prop :=
  ∃ e, e 0 = d ∧ IsPath S D e ∧ ∃ i < S.W, ∃ ℓ, S.InitErr i ℓ ∧ Lb S D (e i) ℓ

/-- An assignment realizing a path. -/
noncomputable def asg (S : Sch Λ) (e : ℕ → ℕ) (v : ℕ) : ℕ :=
  open Classical in
  if h : ∃ i, i ≤ S.W ∧ S.x i = v then e (Nat.find h) else 0

theorem asg_x (hS : S.Good P) (e : ℕ → ℕ) {i : ℕ} (hi : i ≤ S.W) : asg S e (S.x i) = e i := by
  classical
  have h : ∃ j, j ≤ S.W ∧ S.x j = S.x i := ⟨i, hi, rfl⟩
  rw [asg, dif_pos h]
  have := Nat.find_spec h
  rw [hS.hx _ _ this.1 hi this.2]

variable {D}

theorem path_mem_iff (hS : S.Good P) (hD : IsDatabaseOver P D) (ν : ℕ → ℕ) (k : ℕ) :
    (∀ b ∈ S.path, ground ν b ∈ (↑D ∪ stage P D k : Set Atom)) ↔
      IsPath S D (fun i => ν (S.x i)) := by
  constructor
  · intro h i hi
    have := h _ ((hS.hpath _).mpr ⟨i, hi, rfl⟩)
    rcases this with h | h
    · exact h
    · exfalso
      by_cases hsm : ∀ r ∈ P, RuleSafe r ∧ RuleMonadic r
      · have := (stage_shape hsm hD k _ h).1
        rw [hS.isIDB] at this
        exact this.elim hS.hNG hS.hNF
      · apply hsm; intro r hr
        have := (hS.wellFormed).2.1 r hr
        exact ⟨this.1, this.2.1⟩
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := (hS.hpath b).mp hb
    exact Or.inl (h i hi)

theorem safeMonadic (hS : S.Good P) : ∀ r ∈ P, RuleSafe r ∧ RuleMonadic r := fun r hr =>
  ⟨(hS.wellFormed.2.1 r hr).1, (hS.wellFormed.2.1 r hr).2.1⟩

theorem unary_mem_iff (hS : S.Good P) (hD : IsDatabaseOver P D) (k : ℕ) (ℓ : Λ) (e : ℕ) :
    (⟨S.q ℓ, [e]⟩ : Atom) ∈ (↑D ∪ stage P D k : Set Atom) ↔ Lb S D e ℓ := by
  constructor
  · rintro (h | h)
    · exact h
    · have := (stage_shape (safeMonadic hS) hD k _ h).1
      rw [hS.isIDB] at this
      exact absurd this (by simp only; exact fun h => h.elim (hS.hqG ℓ) (hS.hqF ℓ))
  · exact Or.inl

theorem F_mem_iff (hS : S.Good P) (hD : IsDatabaseOver P D) (k : ℕ) (e : ℕ) :
    (⟨S.nF, [e]⟩ : Atom) ∈ (↑D ∪ stage P D k : Set Atom) ↔ (⟨S.nF, [e]⟩ : Atom) ∈ stage P D k := by
  constructor
  · rintro (h | h)
    · have := (hD _ h).1.2
      exact absurd ((hS.isIDB _).mpr (Or.inr rfl)) this
    · exact h
  · exact Or.inr

theorem F_stage_iff (hS : S.Good P) (hD : IsDatabaseOver P D) (k : ℕ) (d : ℕ) :
    (⟨S.nF, [d]⟩ : Atom) ∈ stage P D (k + 1) ↔
      ∃ e, e 0 = d ∧ IsPath S D e ∧
        ((∃ ℓ, Lb S D d ℓ ∧ (⟨S.nF, [e 1]⟩ : Atom) ∈ stage P D k) ∨
          ∃ a b c d', S.Err a b c d' ∧ Lb S D (e 0) a ∧ Lb S D (e 1) b ∧ Lb S D (e 2) c ∧
            Lb S D (e S.W) d') := by
  have hW := hS.hW
  constructor
  · rintro ⟨r, hr, ν, hb, hhead⟩
    obtain ⟨_, tail, hr', -⟩ := hS.shape hr
    have hbody : r.body = S.path ++ tail := by rw [hr']
    have hpath := (path_mem_iff hS hD ν k).mp fun b h => hb b (hbody ▸ List.mem_append_left _ h)
    have htail : ∀ b, b ∈ r.body → ground ν b ∈ (↑D ∪ stage P D k : Set Atom) := hb
    rcases (hS.hP r).mp hr with rfl | ⟨ℓ, rfl⟩ | ⟨i, ℓ, -, -, rfl⟩ | ⟨a, b, c, d', herr, rfl⟩
    · simp only [gfR, ground, List.map_cons, List.map_nil, Atom.mk.injEq] at hhead
      exact absurd hhead.1 hS.hGF.symm
    · have hd : d = ν (S.x 0) := by simpa [chR, ground] using hhead
      subst hd
      refine ⟨_, rfl, hpath, Or.inl ⟨ℓ, ?_, ?_⟩⟩
      · have := htail ⟨S.q ℓ, [S.x 0]⟩ (by simp [chR])
        exact (unary_mem_iff hS hD k ℓ _).mp this
      · have := htail ⟨S.nF, [S.x 1]⟩ (by simp [chR])
        exact (F_mem_iff hS hD k _).mp this
    · simp only [inR, ground, List.map_cons, List.map_nil, Atom.mk.injEq] at hhead
      exact absurd hhead.1 hS.hGF.symm
    · have hd : d = ν (S.x 0) := by simpa [wiR, ground] using hhead
      subst hd
      refine ⟨_, rfl, hpath, Or.inr ⟨a, b, c, d', herr, ?_, ?_, ?_, ?_⟩⟩
      · exact (unary_mem_iff hS hD k _ _).mp (htail ⟨S.q a, [S.x 0]⟩ (by simp [wiR]))
      · exact (unary_mem_iff hS hD k _ _).mp (htail ⟨S.q b, [S.x 1]⟩ (by simp [wiR]))
      · exact (unary_mem_iff hS hD k _ _).mp (htail ⟨S.q c, [S.x 2]⟩ (by simp [wiR]))
      · exact (unary_mem_iff hS hD k _ _).mp (htail ⟨S.q d', [S.x S.W]⟩ (by simp [wiR]))
  · rintro ⟨e, rfl, hpath, ⟨ℓ, hl, hF⟩ | ⟨a, b, c, d', herr, ha, hb, hc, hd⟩⟩
    · refine ⟨S.chR ℓ, (hS.hP _).mpr (Or.inr (Or.inl ⟨ℓ, rfl⟩)), asg S e, ?_, ?_⟩
      · intro b hbm
        simp only [chR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbm
        rcases hbm with hbm | rfl | rfl
        · obtain ⟨i, hi, rfl⟩ := (hS.hpath b).mp hbm
          refine Or.inl ?_
          simp only [ground, List.map_cons, List.map_nil]
          rw [asg_x hS e (by omega), asg_x hS e (by omega)]
          exact hpath i hi
        · refine Or.inl ?_
          simp only [ground, List.map_cons, List.map_nil]
          rw [asg_x hS e (by omega)]
          exact hl
        · refine Or.inr ?_
          simp only [ground, List.map_cons, List.map_nil]
          rw [asg_x hS e (by omega)]
          exact hF
      · simp only [chR, ground, List.map_cons, List.map_nil]
        rw [asg_x hS e (by omega)]
    · refine ⟨S.wiR a b c d', (hS.hP _).mpr (Or.inr (Or.inr (Or.inr ⟨a, b, c, d', herr, rfl⟩))),
        asg S e, ?_, ?_⟩
      · intro b' hbm
        simp only [wiR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbm
        refine Or.inl ?_
        rcases hbm with hbm | rfl | rfl | rfl | rfl
        · obtain ⟨i, hi, rfl⟩ := (hS.hpath b').mp hbm
          simp only [ground, List.map_cons, List.map_nil]
          rw [asg_x hS e (by omega), asg_x hS e (by omega)]
          exact hpath i hi
        all_goals simp only [ground, List.map_cons, List.map_nil]
        · rw [asg_x hS e (by omega)]; exact ha
        · rw [asg_x hS e (by omega)]; exact hb
        · rw [asg_x hS e (by omega)]; exact hc
        · rw [asg_x hS e (le_refl _)]; exact hd
      · simp only [wiR, ground, List.map_cons, List.map_nil]
        rw [asg_x hS e (by omega)]

theorem G_stage_iff (hS : S.Good P) (hD : IsDatabaseOver P D) (k : ℕ) (d : ℕ) :
    (⟨S.nG, [d]⟩ : Atom) ∈ stage P D (k + 1) ↔
      ∃ e, e 0 = d ∧ IsPath S D e ∧
        ((⟨S.nF, [d]⟩ : Atom) ∈ stage P D k ∨ ∃ i < S.W, ∃ ℓ, S.InitErr i ℓ ∧ Lb S D (e i) ℓ) := by
  have hW := hS.hW
  constructor
  · rintro ⟨r, hr, ν, hb, hhead⟩
    obtain ⟨_, tail, hr', -⟩ := hS.shape hr
    have hbody : r.body = S.path ++ tail := by rw [hr']
    have hpath := (path_mem_iff hS hD ν k).mp fun b h => hb b (hbody ▸ List.mem_append_left _ h)
    have htail : ∀ b, b ∈ r.body → ground ν b ∈ (↑D ∪ stage P D k : Set Atom) := hb
    rcases (hS.hP r).mp hr with rfl | ⟨ℓ, rfl⟩ | ⟨i, ℓ, hi, herr, rfl⟩ | ⟨a, b, c, d', herr, rfl⟩
    · have hd : d = ν (S.x 0) := by simpa [gfR, ground] using hhead
      subst hd
      refine ⟨_, rfl, hpath, Or.inl ?_⟩
      exact (F_mem_iff hS hD k _).mp (htail ⟨S.nF, [S.x 0]⟩ (by simp [gfR]))
    · simp only [chR, ground, List.map_cons, List.map_nil, Atom.mk.injEq] at hhead
      exact absurd hhead.1 hS.hGF
    · have hd : d = ν (S.x 0) := by simpa [inR, ground] using hhead
      subst hd
      refine ⟨_, rfl, hpath, Or.inr ⟨i, hi, ℓ, herr, ?_⟩⟩
      exact (unary_mem_iff hS hD k _ _).mp (htail ⟨S.q ℓ, [S.x i]⟩ (by simp [inR]))
    · simp only [wiR, ground, List.map_cons, List.map_nil, Atom.mk.injEq] at hhead
      exact absurd hhead.1 hS.hGF
  · rintro ⟨e, rfl, hpath, hF | ⟨i, hi, ℓ, herr, hl⟩⟩
    · refine ⟨S.gfR, (hS.hP _).mpr (Or.inl rfl), asg S e, ?_, ?_⟩
      · intro b hbm
        simp only [gfR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbm
        rcases hbm with hbm | rfl
        · obtain ⟨i, hi, rfl⟩ := (hS.hpath b).mp hbm
          refine Or.inl ?_
          simp only [ground, List.map_cons, List.map_nil]
          rw [asg_x hS e (by omega), asg_x hS e (by omega)]
          exact hpath i hi
        · refine Or.inr ?_
          simp only [ground, List.map_cons, List.map_nil]
          rw [asg_x hS e (by omega)]
          exact hF
      · simp only [gfR, ground, List.map_cons, List.map_nil]
        rw [asg_x hS e (by omega)]
    · refine ⟨S.inR i ℓ, (hS.hP _).mpr (Or.inr (Or.inr (Or.inl ⟨i, ℓ, hi, herr, rfl⟩))),
        asg S e, ?_, ?_⟩
      · intro b hbm
        simp only [inR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbm
        refine Or.inl ?_
        rcases hbm with hbm | rfl
        · obtain ⟨i, hi, rfl⟩ := (hS.hpath b).mp hbm
          simp only [ground, List.map_cons, List.map_nil]
          rw [asg_x hS e (by omega), asg_x hS e (by omega)]
          exact hpath i hi
        · simp only [ground, List.map_cons, List.map_nil]
          rw [asg_x hS e (by omega)]
          exact hl
      · simp only [inR, ground, List.map_cons, List.map_nil]
        rw [asg_x hS e (by omega)]

end Sch

end Proof
