import Proof.GameBound
import Proof.GameWF

/-!
# Reachable positions: invariant, length bound and termination
-/

namespace ProofDL

open Problem Turing.MultiTapeTM Turing.MultiTapeATM Spec

/-- The initial position: lost on inputs violating the restrictions of `IsYes`. -/
def initPos (q : Param) (x : Problem.Instance) : List Bool :=
  if wfB q x then posWord false (x, c0 q.schema x, .inl ((x.query.ans, x.tuple, none), []))
  else [false]

def PhaseOK (sch : Schema) (x0 : Problem.Instance) (c : ℕ) : Phase → Prop
  | .inl (g, buf) => GoodGoal sch x0 g ∧ buf.length < max (Bsz sch x0) 1
  | .inr (ps, buf) => (∀ g ∈ ps, GoodGoal sch x0 g) ∧ ps.length ≤ (enc x0).length ∧
      buf.length < ps.length ∧ c ≠ 0

def InvPos (sch : Schema) (x0 : Problem.Instance) (r : Rest) : Prop :=
  r.1 = x0 ∧ r.2.1 ≤ c0 sch x0 ∧ PhaseOK sch x0 r.2.1 r.2.2

/-- The potential of a position, decreasing along every move. -/
def pot (sch : Schema) (r : Rest) : ℕ :=
  match r.2.2 with
  | .inl (_, buf) => r.2.1 * (max (Bsz sch r.1) 1 + (enc r.1).length + 2) +
      (max (Bsz sch r.1) 1 - buf.length) + (enc r.1).length + 1
  | .inr (ps, buf) => r.2.1 * (max (Bsz sch r.1) 1 + (enc r.1).length + 2) +
      (ps.length - buf.length)

theorem pot_pos {sch : Schema} {x0 : Problem.Instance} {r : Rest} (h : InvPos sch x0 r) :
    0 < pot sch r := by
  obtain ⟨x, c, ph⟩ := r
  rcases ph with ⟨g, buf⟩ | ⟨ps, buf⟩
  · simp [pot]
  · obtain ⟨-, -, -, -, hb, -⟩ := h
    simp only [pot]; omega

theorem step_inv (sch : Schema) (x0 : Problem.Instance) (r : Rest) (hr : InvPos sch x0 r)
    (b : Bool) : Fpos sch (b, r) = [true] ∨ Fpos sch (b, r) = [false] ∨
      ∃ r', Fpos sch (b, r) = posWord false r' ∧ InvPos sch x0 r' ∧ pot sch r' < pot sch r := by
  obtain ⟨x, c, ph⟩ := r
  obtain ⟨hx, hc, hph⟩ := hr
  simp only at hx hc
  subst hx
  rcases ph with ⟨g, buf⟩ | ⟨ps, buf⟩
  · obtain ⟨hg, hbuf⟩ := hph
    by_cases hlt : (buf ++ [b]).length < Bsz sch x
    · right; right
      refine ⟨(x, c, .inl (g, buf ++ [b])), by simp only [Fpos, Sum.elim_inl, hlt, ↓reduceIte],
        ⟨rfl, hc, hg, by simp only [List.length_append, List.length_singleton] at hlt ⊢; omega⟩, ?_⟩
      simp only [pot, List.length_append, List.length_singleton]
      simp only [List.length_append, List.length_singleton] at hlt
      omega
    · simp only [Fpos, Sum.elim_inl, hlt, ↓reduceIte]
      unfold stepE
      cases hrule : decRule x (buf ++ [b]) with
      | none => right; left; rfl
      | some r0 =>
        simp only [Option.elim_some]
        split_ifs with hv he hc0
        · left; rfl
        · right; left; rfl
        · right; right
          have hrm := decRule_mem hrule
          have hne : premsOf r0 (decNu x (buf ++ [b])) (decP sch x (buf ++ [b])) ≠ [] := by
            simpa using he
          have hpos := List.length_pos_iff.mpr hne
          have hle := prems_length_le (sch := sch) hrm (buf ++ [b])
          refine ⟨_, rfl, ⟨rfl, hc, prems_good hrm (buf ++ [b]), hle, by simpa using hpos, hc0⟩,
            ?_⟩
          simp only [pot, List.length_nil, Nat.sub_zero]
          omega
        · right; left; rfl
  · obtain ⟨hg, hpl, hbuf, hc0⟩ := hph
    simp only at hc0
    by_cases hlt : (buf ++ [b]).length < ps.length
    · right; right
      refine ⟨(x, c, .inr (ps, buf ++ [b])), by simp only [Fpos, Sum.elim_inr, hlt, ↓reduceIte],
        ⟨rfl, hc, hg, hpl, hlt, hc0⟩, ?_⟩
      simp only [pot, List.length_append, List.length_singleton]
      simp only [List.length_append, List.length_singleton] at hlt
      omega
    · simp only [Fpos, Sum.elim_inr, hlt, ↓reduceIte]
      unfold stepU
      cases hj : ps[firstTrue (buf ++ [b])]? with
      | none => left; rfl
      | some g =>
        right; right
        refine ⟨(x, c - 1, .inl (g, [])), rfl, ⟨rfl, show c - 1 ≤ c0 sch x by omega,
          hg g (List.mem_of_getElem? hj), by simp⟩, ?_⟩
        simp only [pot, List.length_nil, Nat.sub_zero]
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have : 1 ≤ ps.length - buf.length := by omega
        nlinarith

theorem initPos_inv (q : Param) (x0 : Problem.Instance) :
    initPos q x0 = [false] ∨ ∃ r, initPos q x0 = posWord false r ∧ InvPos q.schema x0 r := by
  unfold initPos
  split_ifs
  · right
    exact ⟨_, rfl, rfl, le_rfl, root_good q.schema x0, by simp⟩
  · left; rfl

theorem Uw_posWord (sch : Schema) (b : Bool) (r : Rest) : Uw sch (posWord b r) = Fpos sch (b, r) :=
  Uw_encPos sch (b, r)

theorem reach_inv (q : Param) (x0 : Problem.Instance) {w : List Bool}
    (h : WordGame.Reach (Uw q.schema) (initPos q x0) w) :
    w = [true] ∨ w = [false] ∨ ∃ r, w = posWord false r ∧ InvPos q.schema x0 r := by
  induction h with
  | start =>
    rcases initPos_inv q x0 with h | ⟨r, h, hr⟩
    · right; left; exact h
    · right; right; exact ⟨r, h, hr⟩
  | @move u x rr b _ ih =>
    rcases ih with h | h | ⟨r, h, hr⟩
    · simp at h
    · simp at h
    · simp only [posWord, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show r.2.2.isRight :: b :: encRest r = posWord b r from rfl, Uw_posWord]
      rcases step_inv q.schema x0 r hr b with h | h | ⟨r', h, hr', -⟩
      · left; exact h
      · right; left; exact h
      · right; right; exact ⟨r', h, hr'⟩

/-! ### Length bound -/

/-- The length bound for positions. -/
def ellPos (sch : Schema) (x : Problem.Instance) : ℕ :=
  6 + 2 * (enc x).length + 2 * (ellG sch x + 2) + 2 * ellG sch x +
    2 * ((enc x).length * (2 * ellG sch x + 1)) + 3 * (max (Bsz sch x) 1 + (enc x).length)

theorem size_le_c0 {sch : Schema} {x : Problem.Instance} {c : ℕ} (hc : c ≤ c0 sch x) :
    c.size ≤ ellG sch x + 2 := by
  have h1 : c.size ≤ (c0 sch x).size := Nat.size_le_size hc
  have h2 : (c0 sch x).size = ellG sch x + 2 := by
    simp only [c0]
    rw [Nat.size_pow]
  omega

theorem encList_encBool_length (buf : List Bool) : (encList encBool buf).length = 3 * buf.length := by
  rw [length_encList]
  have : (fun a : Bool => 2 * (encBool a).length + 1) = fun _ => 3 := by
    funext a; simp
  rw [this]
  induction buf with
  | nil => simp
  | cons b buf ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

theorem posWord_len {sch : Schema} {x0 : Problem.Instance} {r : Rest} (hr : InvPos sch x0 r)
    (b : Bool) : (posWord b r).length ≤ ellPos sch x0 := by
  obtain ⟨x, c, ph⟩ := r
  obtain ⟨hx, hc, hph⟩ := hr
  simp only at hx hc
  subst hx
  have hcs := size_le_c0 hc
  simp only [posWord, List.length_cons, encRest, length_encPair, length_encNat]
  rcases ph with ⟨g, buf⟩ | ⟨ps, buf⟩
  · obtain ⟨hg, hbuf⟩ := hph
    have := goal_len hg
    simp only [encPhase, encSum_inl, List.length_cons, length_encPair, encList_encBool_length,
      ellPos]
    omega
  · obtain ⟨hg, hpl, hbuf, -⟩ := hph
    have h1 : (encList encGoal ps).length ≤ ps.length * (2 * ellG sch x + 1) :=
      encList_le_of_bound encGoal ps _ fun g hg' => goal_len (hg g hg')
    have h2 : ps.length * (2 * ellG sch x + 1) ≤ (enc x).length * (2 * ellG sch x + 1) :=
      Nat.mul_le_mul_right _ hpl
    simp only [encPhase, encSum_inr, List.length_cons, length_encPair, encList_encBool_length,
      ellPos]
    omega

theorem reach_len (q : Param) (x0 : Problem.Instance) {w : List Bool}
    (h : WordGame.Reach (Uw q.schema) (initPos q x0) w) : w.length ≤ ellPos q.schema x0 := by
  rcases reach_inv q x0 h with rfl | rfl | ⟨r, rfl, hr⟩
  · simp [ellPos]; omega
  · simp [ellPos]; omega
  · exact posWord_len hr false

/-! ### Termination -/

noncomputable def potW (sch : Schema) (w : List Bool) : ℕ := by
  classical
  exact if h : ∃ p : Pos, encPos p = w then pot sch h.choose.2 else 0

theorem potW_posWord (sch : Schema) (b : Bool) (r : Rest) : potW sch (posWord b r) = pot sch r := by
  classical
  have h : ∃ p : Pos, encPos p = posWord b r := ⟨(b, r), rfl⟩
  unfold potW
  rw [dif_pos h, show h.choose = (b, r) from encPos.injective h.choose_spec]

theorem potW_single (sch : Schema) (a : Bool) : potW sch [a] = 0 := by
  classical
  unfold potW
  rw [dif_neg]
  rintro ⟨p, hp⟩
  simp [encPos_apply, posWord] at hp

theorem ends (q : Param) (x0 : Problem.Instance) :
    ∃ n, WordGame.Ends (Uw q.schema) n (initPos q x0) := by
  refine ⟨_, WordGame.Ends.of_potential (potW q.schema) fun u x rr hreach b => ?_⟩
  rcases reach_inv q x0 hreach with h | h | ⟨r, h, hr⟩
  · simp at h
  · simp at h
  · simp only [posWord, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [show r.2.2.isRight :: b :: encRest r = posWord b r from rfl, Uw_posWord,
      show r.2.2.isRight :: false :: encRest r = posWord false r from rfl, potW_posWord]
    rcases step_inv q.schema x0 r hr b with h | h | ⟨r', h, hr', hlt⟩
    · rw [h, potW_single]; exact pot_pos hr
    · rw [h, potW_single]; exact pot_pos hr
    · rw [h, potW_posWord]; exact hlt

end ProofDL
