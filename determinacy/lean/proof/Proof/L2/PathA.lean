import Proof.L2.GridA

/-!
# Reachable configurations are read by paths of every model of `T_M` (Lemma 25 of the paper)
-/

set_option linter.unusedSectionVars false

namespace L2

open Green Rainworm RSym

section Path

variable {V : Type} (G : GG V)

/-- A path in the parity glasses reading a word. -/
inductive Path : V → List RSym → V → Prop
  | nil (u : V) : Path u [] u
  | cons {x : RSym} {u u' v : V} {w : List RSym} : EdgePG G x u u' → Path u' w v → Path u (x :: w) v

variable {G}

theorem path_append {u v : V} {w1 w2 : List RSym} :
    Path G u (w1 ++ w2) v ↔ ∃ z, Path G u w1 z ∧ Path G z w2 v := by
  induction w1 generalizing u with
  | nil =>
    constructor
    · intro h; exact ⟨u, .nil u, h⟩
    · rintro ⟨z, h1, h2⟩; cases h1; exact h2
  | cons x w1 ih =>
    constructor
    · intro h
      cases h with
      | cons he hp =>
        obtain ⟨z, h1, h2⟩ := ih.1 hp
        exact ⟨z, .cons he h1, h2⟩
    · rintro ⟨z, h1, h2⟩
      cases h1 with
      | cons he hp => exact .cons he (ih.2 ⟨z, hp, h2⟩)

theorem path_two {u v : V} {x y : RSym} :
    Path G u [x, y] v ↔ ∃ z, EdgePG G x u z ∧ EdgePG G y z v := by
  constructor
  · intro h
    cases h with
    | cons h1 h2 => cases h2 with
      | cons h3 h4 => cases h4; exact ⟨_, h1, h3⟩
  · rintro ⟨z, h1, h2⟩; exact .cons h1 (.cons h2 (.nil _))

theorem path_one {u v : V} {x : RSym} : Path G u [x] v ↔ EdgePG G x u v := by
  constructor
  · intro h
    cases h with
    | cons h1 h2 => cases h2; exact h1
  · intro h; exact .cons h (.nil _)

theorem path_fun {u v : V} {w : List RSym} (h : Path G u w v) :
    ∃ q : ℕ → V, q 0 = u ∧ q w.length = v ∧
      ∀ j (hj : j < w.length), EdgePG G w[j] (q j) (q (j + 1)) := by
  induction h with
  | nil u => exact ⟨fun _ => u, rfl, rfl, fun j hj => by simp at hj⟩
  | @cons x u u' v w he _ ih =>
    obtain ⟨q, h0, h1, h2⟩ := ih
    refine ⟨fun j => if j = 0 then u else q (j - 1), by simp, by simpa using h1, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa [h0] using he
    · simp only [List.length_cons] at hj
      simpa using h2 j (by omega)

end Path

/-! ## Words whose end symbols are at the end -/

/-- The symbols that may only occur last: `η₁₁, η₀, η₁, ω₀`. -/
def isEnd : RSym → Bool
  | eta11 | eta0 | eta1 | omega0 => true
  | _ => false

/-- A word whose end symbols occur only at its last position. -/
def EndOK (w : List RSym) : Prop := ∃ u x, w = u ++ [x] ∧ ∀ y ∈ u, isEnd y = false

theorem endOK_initial : EndOK initial := ⟨[alpha], eta11, rfl, by simp [isEnd]⟩

theorem instr_rhs_dropLast (i : Instr) : ∃ r x, i.rhs = r ++ [x] ∧ ∀ y ∈ r, isEnd y = false := by
  cases i <;> exact ⟨[_], _, rfl, by simp [isEnd]⟩

theorem instr_lhs_dropLast (i : Instr) : ∃ r x, i.lhs = r ++ [x] ∧ ∀ y ∈ r, isEnd y = false := by
  cases i
  · exact ⟨[], _, rfl, by simp⟩
  · exact ⟨[], _, rfl, by simp⟩
  · exact ⟨[], _, rfl, by simp⟩
  all_goals exact ⟨[_], _, rfl, by simp [isEnd]⟩

theorem instr_noEnd (i : Instr) (h : ∀ y ∈ i.lhs, isEnd y = false) : ∀ y ∈ i.rhs, isEnd y = false := by
  cases i <;> simp_all [isEnd, Instr.lhs, Instr.rhs]

theorem endOK_step {Δ : Instance} {w v : List RSym} (hw : EndOK w) (h : Step Δ w v) : EndOK v := by
  obtain ⟨i, -, w1, w2, rfl, rfl⟩ := h
  obtain ⟨u, x, hux, hu⟩ := hw
  rcases List.eq_nil_or_concat w2 with rfl | ⟨w2', z, rfl⟩
  · obtain ⟨l, y, hl, hly⟩ := instr_lhs_dropLast i
    obtain ⟨r, y', hr, hry⟩ := instr_rhs_dropLast i
    rw [hl, List.append_nil, ← List.append_assoc] at hux
    obtain ⟨hu', -⟩ := List.append_inj' hux rfl
    refine ⟨w1 ++ r, y', by rw [hr]; simp, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact hu t (by rw [← hu']; exact List.mem_append_left _ ht)
    · exact hry t ht
  · simp only [List.concat_eq_append] at hux ⊢
    have e : w1 ++ i.lhs ++ (w2' ++ [z]) = (w1 ++ i.lhs ++ w2') ++ [z] := by simp
    rw [e] at hux
    obtain ⟨hu', -⟩ := List.append_inj' hux rfl
    have hl : ∀ y ∈ i.lhs, isEnd y = false := fun y hy => hu y (by rw [← hu']; simp [hy])
    refine ⟨w1 ++ i.rhs ++ w2', z, by simp, fun t ht => ?_⟩
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact hu t (by rw [← hu']; simp [ht])
    · exact instr_noEnd i hl t ht
    · exact hu t (by rw [← hu']; simp [ht])

theorem endOK_reach {Δ : Instance} {w : List RSym} (h : RW.Reach Δ initial w) : EndOK w := by
  induction h with
  | refl => exact endOK_initial
  | tail _ hs ih => exact endOK_step ih hs

theorem endOK_end {w1 w2 : List RSym} {x : RSym} (h : EndOK (w1 ++ [x] ++ w2)) (hx : isEnd x = true) :
    w2 = [] := by
  obtain ⟨u, y, hu, hy⟩ := h
  rcases List.eq_nil_or_concat w2 with rfl | ⟨w2', z, rfl⟩
  · rfl
  · exfalso
    simp only [List.concat_eq_append] at hu
    have e : w1 ++ [x] ++ (w2' ++ [z]) = (w1 ++ [x] ++ w2') ++ [z] := by simp
    rw [e] at hu
    obtain ⟨hu', -⟩ := List.append_inj' hu rfl
    have := hy x (by rw [← hu']; simp)
    rw [hx] at this; cases this

/-! ## The rainworm rules in a model -/

/-- The end vertex of the path of a word: `a` if its last symbol is odd, `b` otherwise. -/
def endv {V : Type} (a b : V) (w : List RSym) : V :=
  match w.getLast? with
  | some x => if par x then a else b
  | none => a

theorem endv_append_ne {V : Type} (a b : V) (w1 w2 : List RSym) (h : w2 ≠ []) :
    endv a b (w1 ++ w2) = endv a b w2 := by
  simp [endv, List.getLast?_append, List.getLast?_eq_none_iff, h]
  rcases List.eq_nil_or_concat w2 with rfl | ⟨w', z, rfl⟩
  · exact absurd rfl h
  · simp

theorem endv_concat {V : Type} (a b : V) (w : List RSym) (x : RSym) :
    endv a b (w ++ [x]) = if par x then a else b := by
  simp [endv]

variable {V : Type} {G : GG V}

theorem edge_ed (x : RSym) (u v : V) : EdgePG G x u v ↔ G (some (rlab x)) (ed (!par x) v u).1 (ed (!par x) v u).2 :=
  Iff.rfl

/-- **(A2-RW)** -/
theorem path_of_reach {Δ : Instance} (hR : ∀ i ∈ Δ, (ruleOf i).Sat G) (hI : initRule.Sat G)
    {a b : V} (hab : G none a b) {w : List RSym} (hw : RW.Reach Δ initial w) :
    Path G a w (endv a b w) := by
  induction hw with
  | refl =>
    obtain ⟨y, h1, h2⟩ := (hI a a).1 ⟨b, hab, hab⟩
    exact .cons h1 (.cons h2 (.nil _))
  | @tail w v hr hs ih =>
    have hok := endOK_reach hr
    obtain ⟨i, hi, w1, w2, rfl, rfl⟩ := hs
    have hsat := hR i hi
    cases hi2 : two i
    · -- one-letter left hand sides
      cases i
      case d1 =>
        have h2 : w2 = [] := endOK_end hok rfl
        subst h2
        simp only [Instr.lhs, Instr.rhs, List.append_nil] at ih ⊢
        rw [endv_concat] at ih
        obtain ⟨z, hp, he⟩ := path_append.1 ih
        rw [path_one] at he
        obtain ⟨x', g1, g2⟩ := (hsat z b).1 ⟨a, he, hab⟩
        rw [endv_append_ne _ _ _ _ (by simp), show [gamma1, eta0] = [gamma1] ++ [eta0] from rfl,
          endv_concat]
        exact path_append.2 ⟨z, hp, path_two.2 ⟨x', g1, g2⟩⟩
      case d2 c =>
        have h2 : w2 = [] := endOK_end hok rfl
        subst h2
        simp only [Instr.lhs, Instr.rhs, List.append_nil] at ih ⊢
        rw [endv_concat] at ih
        obtain ⟨z, hp, he⟩ := path_append.1 ih
        rw [path_one] at he
        obtain ⟨y, g1, g2⟩ := (hsat z a).1 ⟨b, he, hab⟩
        rw [endv_append_ne _ _ _ _ (by simp), show [a0 c, eta1] = [a0 c] ++ [eta1] from rfl,
          endv_concat]
        exact path_append.2 ⟨z, hp, path_two.2 ⟨y, g1, g2⟩⟩
      case d3 c =>
        have h2 : w2 = [] := endOK_end hok rfl
        subst h2
        simp only [Instr.lhs, Instr.rhs, List.append_nil] at ih ⊢
        rw [endv_concat] at ih
        obtain ⟨z, hp, he⟩ := path_append.1 ih
        rw [path_one] at he
        obtain ⟨x', g1, g2⟩ := (hsat z b).1 ⟨a, he, hab⟩
        rw [endv_append_ne _ _ _ _ (by simp), show [qL1 c, omega0] = [qL1 c] ++ [omega0] from rfl,
          endv_concat]
        exact path_append.2 ⟨z, hp, path_two.2 ⟨x', g1, g2⟩⟩
      all_goals simp [two] at hi2
    · -- two-letter rules
      obtain ⟨x, y, x', y', hl, hr, hru, px, py, py'⟩ := ruleOf_two hi2
      rw [hru] at hsat
      rw [hl] at ih; rw [hr]
      have hend : endv a b (w1 ++ [x, y] ++ w2) = endv a b (w1 ++ [x', y'] ++ w2) := by
        rcases List.eq_nil_or_concat w2 with rfl | ⟨w', z, rfl⟩
        · simp only [List.append_nil]
          rw [show w1 ++ [x, y] = (w1 ++ [x]) ++ [y] by simp,
            show w1 ++ [x', y'] = (w1 ++ [x']) ++ [y'] by simp, endv_concat, endv_concat, py']
        · rw [endv_append_ne _ _ _ _ (by simp), endv_append_ne _ _ _ _ (by simp)]
      rw [← hend]
      obtain ⟨z1, p1, p2⟩ := path_append.1 ih
      obtain ⟨z2, p3, p4⟩ := path_append.1 p1
      obtain ⟨m, e1, e2⟩ := path_two.1 p4
      have e2' : G (some (rlab y)) (ed (!par x) m z1).1 (ed (!par x) m z1).2 := by
        have := e2
        simp only [EdgePG, py] at this
        rw [ed_flip] at this
        simpa using this
      obtain ⟨m', k1, k2⟩ := (hsat z2 z1).1 ⟨m, e1, e2'⟩
      simp only [tw] at k1 k2
      refine path_append.2 ⟨z1, path_append.2 ⟨z2, p3, path_two.2 ⟨m', ?_, ?_⟩⟩, p2⟩
      · simpa [EdgePG, px] using k1
      · simp only [EdgePG, py', py]
        rw [ed_flip]
        simpa using k2

end L2
