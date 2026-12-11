import Proof.Hard.Defs

/-!
# Injectivity of the names used by the hardness reduction
-/

namespace Hard

open Problem

theorem nm_un_inj {i j : ℕ} {l l' : List Bool} (h : nm (un i ++ l) = nm (un j ++ l')) :
    i = j ∧ l = l' := un_append_inj (nm_inj h)

theorem nm_un_ne {i j : ℕ} {l l' : List Bool} (hij : i ≠ j) : nm (un i ++ l) ≠ nm (un j ++ l') :=
  fun h => hij (nm_un_inj h).1

theorem nm_un_ne' {i j : ℕ} {l : List Bool} (hij : i ≠ j) : nm (un i ++ l) ≠ nm (un j) := by
  intro h
  have := nm_un_ne (l := l) (l' := []) hij
  rw [List.append_nil] at this
  exact this h

theorem nm_un_inj₁ {i j : ℕ} (h : nm (un i) = nm (un j)) : i = j := un_inj (nm_inj h)

variable {A : Type}

namespace QData

variable (D : QData A)

/-- Standing hypotheses on the data: `as` lists every element exactly once and `rk` is
injective. -/
structure Good : Prop where
  nodup : D.as.Nodup
  mem : ∀ a, a ∈ D.as
  rk_inj : Function.Injective D.rk

variable {D}

theorem un_rk_inj (hD : D.Good) {a b : A} {l l' : List Bool}
    (h : un (D.rk a) ++ l = un (D.rk b) ++ l') : a = b ∧ l = l' := by
  have := un_append_inj h
  exact ⟨hD.rk_inj this.1, this.2⟩

theorem nm2_inj (hD : D.Good) {i j : ℕ} {a b : A}
    (h : nm (un i ++ un (D.rk a)) = nm (un j ++ un (D.rk b))) : i = j ∧ a = b := by
  have h1 := nm_un_inj h
  refine ⟨h1.1, ?_⟩
  have := un_rk_inj hD (l := []) (l' := []) (by simpa using h1.2)
  exact this.1

theorem nm3_inj (hD : D.Good) {i j : ℕ} {a b a' b' : A}
    (h : nm (un i ++ un (D.rk a) ++ un (D.rk a')) = nm (un j ++ un (D.rk b) ++ un (D.rk b'))) :
    i = j ∧ a = b ∧ a' = b' := by
  rw [List.append_assoc, List.append_assoc] at h
  have h1 := nm_un_inj h
  have h2 := un_rk_inj hD h1.2
  have h3 := un_rk_inj hD (l := []) (l' := []) (by simpa using h2.2)
  exact ⟨h1.1, h2.1, h3.1⟩

theorem nm2_ne_nm3 {i j : ℕ} (a b c : A) (hij : i ≠ j) :
    nm (un i ++ un (D.rk a)) ≠ nm (un j ++ un (D.rk b) ++ un (D.rk c)) := by
  rw [List.append_assoc]; exact nm_un_ne hij

/-! ### Symbols -/

theorem sT_inj (hD : D.Good) {x y : A} (h : D.sT x = D.sT y) : x = y := (nm2_inj hD h).2
theorem sF_inj (hD : D.Good) {x y : A} (h : D.sF x = D.sF y) : x = y := (nm2_inj hD h).2
theorem sK_inj (hD : D.Good) {x y : A} (h : D.sK x = D.sK y) : x = y := (nm2_inj hD h).2

theorem sE_inj (hD : D.Good) {b b' : Bool} {c x c' x' : A} (h : D.sE b c x = D.sE b' c' x') :
    b = b' ∧ c = c' ∧ x = x' := by
  have := nm3_inj hD h
  refine ⟨?_, this.2.1, this.2.2⟩
  cases b <;> cases b' <;> simp_all

theorem sT_ne_sF (x y : A) : D.sT x ≠ D.sF y := nm_un_ne (by decide)
theorem sT_ne_sK (x y : A) : D.sT x ≠ D.sK y := nm_un_ne (by decide)
theorem sF_ne_sK (x y : A) : D.sF x ≠ D.sK y := nm_un_ne (by decide)
theorem sT_ne_sE (b : Bool) (x c y : A) : D.sT x ≠ D.sE b c y := by
  unfold sT sE; apply nm2_ne_nm3; cases b <;> decide
theorem sF_ne_sE (b : Bool) (x c y : A) : D.sF x ≠ D.sE b c y := by
  unfold sF sE; apply nm2_ne_nm3; cases b <;> decide
theorem sK_ne_sE (b : Bool) (x c y : A) : D.sK x ≠ D.sE b c y := by
  unfold sK sE; apply nm2_ne_nm3; cases b <;> decide

theorem sR_ne_sT (x : A) : sR ≠ D.sT x := (nm_un_ne' (by decide)).symm
theorem sR_ne_sF (x : A) : sR ≠ D.sF x := (nm_un_ne' (by decide)).symm
theorem sR_ne_sK (x : A) : sR ≠ D.sK x := (nm_un_ne' (by decide)).symm
theorem sR_ne_sE (b : Bool) (c x : A) : sR ≠ D.sE b c x := by
  unfold sR sE; rw [List.append_assoc]; refine (nm_un_ne' ?_).symm; cases b <;> decide

theorem sR_not_mem_symsOf (κ : Cls A) : sR ∉ D.symsOf κ := by
  cases κ <;> simp [symsOf, sR_ne_sT, sR_ne_sF, sR_ne_sK, sR_ne_sE]

/-- A symbol determines its class. -/
theorem symsOf_inj (hD : D.Good) {κ κ' : Cls A} {s : ℕ} (h : s ∈ D.symsOf κ)
    (h' : s ∈ D.symsOf κ') : κ = κ' := by
  cases κ with
  | K c =>
    simp only [symsOf, List.mem_singleton] at h; subst h
    cases κ' with
    | K c' => simp only [symsOf, List.mem_singleton] at h'; rw [sK_inj hD h']
    | E b c' x' =>
      simp only [symsOf, List.mem_singleton] at h'; exact absurd h' (sK_ne_sE _ _ _ _)
    | X x' =>
      simp only [symsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h'
      rcases h' with h' | h'
      · exact absurd h'.symm (sT_ne_sK _ _)
      · exact absurd h'.symm (sF_ne_sK _ _)
  | E b c x =>
    simp only [symsOf, List.mem_singleton] at h; subst h
    cases κ' with
    | K c' => simp only [symsOf, List.mem_singleton] at h'; exact absurd h'.symm (sK_ne_sE _ _ _ _)
    | E b' c' x' =>
      simp only [symsOf, List.mem_singleton] at h'
      obtain ⟨rfl, rfl, rfl⟩ := sE_inj hD h'; rfl
    | X x' =>
      simp only [symsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h'
      rcases h' with h' | h'
      · exact absurd h'.symm (sT_ne_sE _ _ _ _)
      · exact absurd h'.symm (sF_ne_sE _ _ _ _)
  | X x =>
    simp only [symsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    cases κ' with
    | K c' =>
      simp only [symsOf, List.mem_singleton] at h'; subst h'
      rcases h with h | h
      · exact absurd h.symm (sT_ne_sK _ _)
      · exact absurd h.symm (sF_ne_sK _ _)
    | E b' c' x' =>
      simp only [symsOf, List.mem_singleton] at h'; subst h'
      rcases h with h | h
      · exact absurd h.symm (sT_ne_sE _ _ _ _)
      · exact absurd h.symm (sF_ne_sE _ _ _ _)
    | X x' =>
      simp only [symsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h'
      rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h'
      · rw [sT_inj hD h']
      · exact absurd h' (sT_ne_sF _ _)
      · exact absurd h'.symm (sT_ne_sF _ _)
      · rw [sF_inj hD h']

end QData

end Hard
