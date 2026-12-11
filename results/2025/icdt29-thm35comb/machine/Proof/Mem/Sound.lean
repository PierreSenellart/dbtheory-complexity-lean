import Proof.Mem.Game

/-!
# Soundness of the game: a won game is a derivation
-/

open Problem ProofBasic

namespace Mem

/-- A fact holds, `none` always holds. -/
def DerivOpt (P : Program) (w : Word) : Option Fact → Prop
  | none => True
  | some f => Derives P w f.1 f.2

theorem applyS_eq (w : Word) (u : ℕ) (bv ns : List ℕ) (α : Pattern) :
    applyS w u bv ns α = applySubst (substV w u bv ns) α := by
  unfold applyS applySubst
  congr 1; funext s; cases s <;> rfl

theorem substV_univ (w : Word) (u : ℕ) (bv ns : List ℕ) : substV w u bv ns u = w := by
  simp [substV]

theorem mem_sideFacts {w : Word} {u : ℕ} {bv ns : List ℕ} {body : List Atom} {d k : ℕ}
    (hk : k < body.length) (hkd : k ≠ d) {R : ℕ} {ys : List ℕ} (h : body[k] = .rel R ys) :
    (R, ys.map (substV w u bv ns)) ∈ sideFacts w u bv ns body d := by
  unfold sideFacts
  refine List.mem_flatMap.2 ⟨(body[k], k), List.mem_zipIdx_iff_getElem?.2 (by simp [hk]), ?_⟩
  simp only [hkd, if_false, h, relFact, atomView, Sum.elim_inr, List.mem_singleton]

/-- **A legal step is a rule application**: if the facts of the other relation atoms and the
target hold, the source holds. -/
theorem stepOk_sound {n : ℕ} {I : Instance} {f : Fact} {G : Option Fact} {x : List Bool}
    (hok : stepOk n I f G x = true)
    (hside : ∀ s ∈ stepSide n I x, Derives I.program I.word s.1 s.2)
    (hG : DerivOpt I.program I.word G) : Derives I.program I.word f.1 f.2 := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hri, hhead⟩, hargs⟩, heq⟩, hdes⟩ := hok
  set r := moveRule n I x with hr
  set θ := substV I.word I.program.univ r.bodyVars (moveVals n x) with hθ
  have hrmem : r ∈ I.program.rules := by
    rw [hr, moveRule, List.getD_eq_getElem _ _ hri]; exact List.getElem_mem _
  obtain ⟨R0, t0⟩ := f
  dsimp only at hhead hargs ⊢
  rw [← hhead, ← hargs]
  refine Derives.rule r θ hrmem (substV_univ _ _ _ _) (fun x _ => substV_infix _ _ _ _ _)
    (fun y α hy => ?_) (fun _ _ _ y _ => substV_infix _ _ _ _ _) (fun R ys hR => ?_)
  · have h := heq _ hy
    simp only [eqOk, atomView, Sum.elim_inl, decide_eq_true_eq] at h
    rw [applyS_eq] at h
    exact ⟨h, substV_infix _ _ _ _ _, h ▸ substV_infix _ _ _ _ _⟩
  · obtain ⟨k, hk, hkR⟩ := List.mem_iff_getElem.1 hR
    by_cases hkd : k = moveDesig n x
    · subst hkd
      cases G with
      | none =>
        simp only [desigOk, Option.elim_none, decide_eq_true_eq] at hdes
        omega
      | some g =>
        simp only [desigOk, Option.elim_some, decide_eq_true_eq] at hdes
        rw [List.getD_eq_getElem _ _ hk, hkR] at hdes
        simp only [relFact, atomView, Sum.elim_inr, List.cons.injEq, and_true] at hdes
        rw [← hdes] at hG
        exact hG
    · exact hside _ (mem_sideFacts hk hkd hkR)

/-! ### Moves of the universal player -/

/-- A block of `W` bits whose first `true` bit is at position `s`. -/
def ind (W s : ℕ) : List Bool := List.replicate s false ++ true :: List.replicate (W - s - 1) false

theorem length_ind {W s : ℕ} (h : s < W) : (ind W s).length = W := by
  simp [ind]; omega

theorem idxOf_ind (W s : ℕ) : (ind W s).idxOf true = s := by
  rw [ind, List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self]
  simp

/-- A move whose first number is `s`. -/
def moveNum (n s : ℕ) : List Bool := ind (width n) s ++ List.replicate (blockLen n - width n) false

theorem width_le_blockLen (n : ℕ) : width n ≤ blockLen n := by
  unfold blockLen slots; nlinarith

theorem length_moveNum {n s : ℕ} (h : s < width n) : (moveNum n s).length = blockLen n := by
  have := width_le_blockLen n
  simp [moveNum, length_ind h]; omega

theorem num_moveNum {n s : ℕ} (h : s < width n) : num (width n) (moveNum n s) 0 = s := by
  rw [num, Nat.mul_zero, List.drop_zero, moveNum, List.take_left' (length_ind h), idxOf_ind]

theorem blockLen_pos (n : ℕ) : 0 < blockLen n := by
  unfold blockLen width slots; positivity

theorem length_replicate_blockLen (n : ℕ) (b : Bool) :
    (b :: List.replicate (blockLen n - 1) false).length = blockLen n := by
  have := blockLen_pos n; simp; omega

/-- **Soundness of the game.** -/
theorem winB_sound (n : ℕ) (I : Instance) (hnW : ∀ s, s ≤ n → s < width n) :
    ∀ f g, WinB n I f g → n ≥ I.program.rules.length → (∀ x, (stepSide n I x).length ≤ n) →
      DerivOpt I.program I.word g.2.2 → DerivOpt I.program I.word g.2.1
  | 0, _, h, _, _ => absurd h id
  | f + 1, (k, F, G), ⟨x, hx, hwin⟩, hrl, hsl => by
    have hsound := winB_sound n I hnW f
    -- the universal moves
    have hwin' (y : List Bool) (hy : y.length = blockLen n) (hnone : (next n I (k, F, G) x y).1 ≠ some true) :
        WinB n I f (next n I (k, F, G) x y).2 := by
      rcases hwin y hy with h | ⟨-, h⟩
      · exact absurd h hnone
      · exact h
    by_cases hk : k = 0
    · subst hk
      by_cases hFG : F = G
      · subst hFG; exact id
      · cases F with
        | none => intro _; trivial
        | some fa =>
          have hy0 := hwin _ (length_replicate_blockLen n false)
          by_cases hok : stepOk n I fa G x = true
          · intro hG
            refine stepOk_sound hok (fun s hs => ?_) hG
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
            have hjW : j < width n := hnW j (by have := hsl x; omega)
            have h := hwin' _ (length_moveNum hjW) (by
              simp [next, hFG, hok, num_moveNum hjW, hj])
            simp only [next, hFG, hok, num_moveNum hjW, hj, if_true, if_false,
              Option.elim_some] at h
            have := hsound _ h hrl hsl trivial
            simpa [DerivOpt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this
          · exfalso
            simp [next, hFG, hok] at hy0
    · intro hG
      have h1 := hwin' _ (length_replicate_blockLen n true) (by simp [next, hk])
      have h0 := hwin' _ (length_replicate_blockLen n false) (by simp [next, hk])
      simp only [next, hk, if_false, List.headD_cons, if_true, Bool.false_eq_true] at h1 h0
      exact hsound (k - 1, F, decodeFact n I x) h0 hrl hsl
        (hsound (k - 1, decodeFact n I x, G) h1 hrl hsl hG)

end Mem
