import Proof.Defs

/-!
# The answers of the constructed databases on a coalition
-/

namespace Proof

open Problem

theorem mag_mod_four : ∀ l : Lab, mag l % 4 =
    match l with
    | .vert _ _ => 1 | .priv _ _ _ => 2 | .exoP _ => 3 | .exoN _ => 3 | .fresh => 0 := by
  intro l; cases l <;> simp [mag]

theorem mag_pos (l : Lab) : 0 < mag l := by cases l <;> simp [mag]

theorem val_injective (vpos : Bool) : Function.Injective (val vpos) := by
  intro l l' h
  have hm : mag l = mag l' ∧ pos vpos l = pos vpos l' := by
    have h1 := mag_pos l; have h2 := mag_pos l'
    unfold val at h
    split_ifs at h with ha hb hb
    · exact ⟨by exact_mod_cast h, by simp_all⟩
    · exfalso; have : (0 : ℚ) < mag l := by exact_mod_cast h1
      have : (0 : ℚ) < mag l' := by exact_mod_cast h2
      linarith
    · exfalso; have : (0 : ℚ) < mag l := by exact_mod_cast h1
      have : (0 : ℚ) < mag l' := by exact_mod_cast h2
      linarith
    · exact ⟨by exact_mod_cast neg_injective h, by simp_all⟩
  obtain ⟨hm, hp⟩ := hm
  have h4 := mag_mod_four l; have h4' := mag_mod_four l'
  cases l <;> cases l' <;> simp only [mag, pos] at hm hp h4 h4' ⊢ <;>
    first
    | omega
    | simp_all

theorem yv_injective : Function.Injective yv := by
  intro e e' h
  simp only [yv, Nat.cast_inj] at h
  have := Nat.pair_eq_pair.mp (by omega : Nat.pair e.1 e.2 = Nat.pair e'.1 e'.2)
  exact Prod.ext this.1 this.2

theorem yv_ne_zero (e : ℕ × ℕ) : yv e ≠ 0 := by
  simp only [yv]; exact_mod_cast (by omega : Nat.pair e.1 e.2 + 2 ≠ 0)

theorem yv_ne_one (e : ℕ × ℕ) : yv e ≠ 1 := by
  simp only [yv]; exact_mod_cast (by omega : Nat.pair e.1 e.2 + 2 ≠ 1)

theorem mem_answers {D : Finset Fact} {a : ℚ} :
    a ∈ answers D ↔ ∃ b, Fact.R a b ∈ D ∧ Fact.S b ∈ D := by
  unfold answers
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨g, hg, ha⟩
    cases g with
    | R a' b =>
      simp only at ha
      split_ifs at ha with hb
      · simp only [Finset.mem_singleton] at ha; subst ha; exact ⟨b, hg, hb⟩
      · simp at ha
    | S b => simp at ha
  · rintro ⟨b, h1, h2⟩
    exact ⟨_, h1, by simp [h2]⟩

/-- The edges of a table as a finite set. -/
def edgesF (A : List (List Bool)) : Finset (ℕ × ℕ) := (edgesL A).toFinset

theorem mem_edgesL {A : List (List Bool)} {e : ℕ × ℕ} :
    e ∈ edgesL A ↔ e.1 < A.length ∧ e.2 < A.length ∧ (A.getD e.1 []).getD e.2 false = true := by
  obtain ⟨i, j⟩ := e
  simp only [edgesL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi, j', ⟨hj, hA⟩, rfl, rfl⟩; exact ⟨hi, hj, hA⟩
  · rintro ⟨hi, hj, hA⟩; exact ⟨i, hi, j, ⟨hj, hA⟩, rfl, rfl⟩

theorem mem_edgesF {A : List (List Bool)} {e : ℕ × ℕ} :
    e ∈ edgesF A ↔ e.1 < A.length ∧ e.2 < A.length ∧ (A.getD e.1 []).getD e.2 false = true := by
  simp [edgesF, mem_edgesL]

/-- The coalition of the edge facts of `C`, plus the distinguished fact when `hf`. -/
def coal (C : Finset (ℕ × ℕ)) (hf : Bool) : Finset Fact :=
  C.image (fun e => Fact.S (yv e)) ∪ (if hf then {Fact.S 1} else ∅)

/-- The vertices covered by a set of edges: left vertex `i`, right vertex `n + j`. -/
def vset (n : ℕ) (C : Finset (ℕ × ℕ)) : Finset ℕ :=
  C.image Prod.fst ∪ C.image (fun e => n + e.2)

/-- The labels of the answers on the coalition `coal C hf`. -/
def labs (c : Cfg) (n : ℕ) (C : Finset (ℕ × ℕ)) (hf : Bool) : Finset Lab :=
  (Finset.range c.oP).image Lab.exoP ∪ (Finset.range c.oN).image Lab.exoN ∪
    (if hf then {Lab.fresh} else ∅) ∪
    (vset n C ×ˢ Finset.range c.K).image (fun p => Lab.vert p.1 p.2) ∪
    (C ×ˢ Finset.range c.Z).image (fun p => Lab.priv p.1.1 p.1.2 p.2)

theorem mem_exoL {c : Cfg} {A : List (List Bool)} {a b : ℚ} :
    Fact.R a b ∈ exoL c A ↔
      (b = 0 ∧ ((∃ l < c.oP, a = val c.vpos (.exoP l)) ∨ (∃ l < c.oN, a = val c.vpos (.exoN l)))) ∨
      (b = 1 ∧ a = 4) ∨
      ∃ e ∈ edgesL A, b = yv e ∧
        ((∃ k < c.K, a = val c.vpos (.vert e.1 k) ∨ a = val c.vpos (.vert (A.length + e.2) k)) ∨
          ∃ k < c.Z, a = val c.vpos (.priv e.1 e.2 k)) := by
  simp only [exoL, edgeFacts, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_flatMap, List.not_mem_nil, Fact.R.injEq, reduceCtorEq, false_or, or_false]
  constructor
  · rintro (((⟨l, hl, h1, h2⟩ | ⟨l, hl, h1, h2⟩) | ⟨h1, h2⟩) | ⟨e, he, h⟩)
    · exact Or.inl ⟨h2.symm, Or.inl ⟨l, hl, h1.symm⟩⟩
    · exact Or.inl ⟨h2.symm, Or.inr ⟨l, hl, h1.symm⟩⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · rcases h with ⟨k, hk, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨k, hk, h1, h2⟩
      · exact Or.inr (Or.inr ⟨e, he, h2, Or.inl ⟨k, hk, Or.inl h1⟩⟩)
      · exact Or.inr (Or.inr ⟨e, he, h2, Or.inl ⟨k, hk, Or.inr h1⟩⟩)
      · exact Or.inr (Or.inr ⟨e, he, h2.symm, Or.inr ⟨k, hk, h1.symm⟩⟩)
  · rintro (⟨h1, (⟨l, hl, h2⟩ | ⟨l, hl, h2⟩)⟩ | ⟨h1, h2⟩ | ⟨e, he, h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨l, hl, h2.symm, h1.symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨l, hl, h2.symm, h1.symm⟩))
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · refine Or.inr ⟨e, he, ?_⟩
      rcases h2 with ⟨k, hk, (h2 | h2)⟩ | ⟨k, hk, h2⟩
      · exact Or.inl ⟨k, hk, Or.inl ⟨h2, h1⟩⟩
      · exact Or.inl ⟨k, hk, Or.inr ⟨h2, h1⟩⟩
      · exact Or.inr ⟨k, hk, h2.symm, h1.symm⟩

theorem S_mem_exoL {c : Cfg} {A : List (List Bool)} {b : ℚ} :
    Fact.S b ∈ exoL c A ↔ b = 0 := by
  simp [exoL, edgeFacts, eq_comm]

theorem R_not_mem_coal {C : Finset (ℕ × ℕ)} {hf : Bool} {a b : ℚ} :
    Fact.R a b ∉ coal C hf := by
  unfold coal; cases hf <;> simp

theorem S_mem_coal {C : Finset (ℕ × ℕ)} {hf : Bool} {b : ℚ} :
    Fact.S b ∈ coal C hf ↔ (∃ e ∈ C, yv e = b) ∨ (hf = true ∧ b = 1) := by
  unfold coal; cases hf <;> simp [eq_comm, or_comm]

/-- **The answers on a coalition.** -/
theorem answers_coal (c : Cfg) (A : List (List Bool)) {C : Finset (ℕ × ℕ)}
    (hC : C ⊆ edgesF A) (hf : Bool) :
    answers (coal C hf ∪ (exoL c A).toFinset) = (labs c A.length C hf).image (val c.vpos) := by
  ext a
  rw [mem_answers]
  simp only [Finset.mem_union, R_not_mem_coal, false_or, List.mem_toFinset, mem_exoL,
    S_mem_coal, S_mem_exoL, Finset.mem_image, labs, Finset.mem_range, Finset.mem_product, vset]
  constructor
  · rintro ⟨b, hR, hS⟩
    rcases hR with ⟨rfl, (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)⟩ | ⟨rfl, rfl⟩ | ⟨e, he, rfl, h⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl ⟨l, hl, rfl⟩))), rfl⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))), rfl⟩
    · rcases hS with (⟨e, _, he⟩ | ⟨rfl, _⟩) | h
      · exact absurd he (yv_ne_one e)
      · exact ⟨Lab.fresh, Or.inl (Or.inl (Or.inr (by simp))), by simp [val, pos, mag]⟩
      · norm_num at h
    · have heC : e ∈ C := by
        rcases hS with (⟨e', he', h'⟩ | ⟨_, h'⟩) | h'
        · rwa [yv_injective h'] at he'
        · exact absurd h' (yv_ne_one e)
        · exact absurd h' (yv_ne_zero e)
      rcases h with ⟨k, hk, (rfl | rfl)⟩ | ⟨k, hk, rfl⟩
      · exact ⟨_, Or.inl (Or.inr ⟨(e.1, k), ⟨Or.inl ⟨e, heC, rfl⟩, hk⟩, rfl⟩), rfl⟩
      · exact ⟨_, Or.inl (Or.inr ⟨(A.length + e.2, k), ⟨Or.inr ⟨e, heC, rfl⟩, hk⟩, rfl⟩), rfl⟩
      · exact ⟨_, Or.inr ⟨(e, k), ⟨heC, hk⟩, rfl⟩, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    rcases hl with (((⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) | hl) | ⟨⟨v, k⟩, ⟨hv, hk⟩, rfl⟩) |
      ⟨⟨e, k⟩, ⟨he, hk⟩, rfl⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inl ⟨l, hl, rfl⟩⟩, Or.inr rfl⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inr ⟨l, hl, rfl⟩⟩, Or.inr rfl⟩
    · cases hf <;> simp at hl
      subst hl
      exact ⟨1, Or.inr (Or.inl ⟨rfl, by simp [val, pos, mag]⟩), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
    · rcases hv with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · have he' : e ∈ edgesL A := by simpa [edgesF] using hC he
        exact ⟨yv e, Or.inr (Or.inr ⟨e, he', rfl, Or.inl ⟨k, hk, Or.inl rfl⟩⟩),
          Or.inl (Or.inl ⟨e, he, rfl⟩)⟩
      · have he' : e ∈ edgesL A := by simpa [edgesF] using hC he
        exact ⟨yv e, Or.inr (Or.inr ⟨e, he', rfl, Or.inl ⟨k, hk, Or.inr rfl⟩⟩),
          Or.inl (Or.inl ⟨e, he, rfl⟩)⟩
    · have he' : e ∈ edgesL A := by simpa [edgesF] using hC he
      exact ⟨yv e, Or.inr (Or.inr ⟨e, he', rfl, Or.inr ⟨k, hk, rfl⟩⟩),
        Or.inl (Or.inl ⟨e, he, rfl⟩)⟩

end Proof
