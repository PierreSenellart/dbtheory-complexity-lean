import Proof.Skip

/-! # Factors of encoded words are aligned on blocks -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} (es : List B)

theorem cellWord_length (c : B → Bool × Bool) : (cellWord es c).length = es.length := by
  simp [cellWord]

theorem blkWord_length (b : Blk B) : (blkWord es b).length = es.length + 1 := by
  simp [blkWord, cellWord_length]

theorem isStart_startL (h : Bool) : isStart (startL h) = true := by cases h <;> decide

theorem cellWord_noStart (c : B → Bool × Bool) : ∀ ℓ ∈ cellWord es c, isStart ℓ = false := by
  intro ℓ hℓ
  simp only [cellWord, List.mem_map] at hℓ
  obtain ⟨y, -, rfl⟩ := hℓ
  generalize (c y).1 = b; generalize (c y).2 = m
  cases b <;> cases m <;> decide

theorem cellWord_inj (hes : ∀ x, x ∈ es) {c c' : B → Bool × Bool}
    (h : cellWord es c = cellWord es c') : c = c' := by
  funext y
  have := List.map_inj_left.mp h y (hes y)
  have h1 := congrArg bitOf this
  have h2 := congrArg markOf this
  simp only [bitOf_cellL, markOf_cellL] at h1 h2
  exact Prod.ext h1 h2

theorem startL_inj {h h' : Bool} (e : startL h = startL h') : h = h' := by
  cases h <;> cases h' <;> simp_all [startL, LH, LD]

theorem no_start_split {x y p q : List (Fin 8)} {S : Fin 8} (hx : ∀ ℓ ∈ x, isStart ℓ = false)
    (hS : isStart S = true) (h : x ++ y = p ++ S :: q) : ∃ p', p = x ++ p' ∧ y = p' ++ S :: q := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact ⟨a', h1, h2⟩
  · rcases c' with _ | ⟨ℓ, c'⟩
    · simp only [List.append_nil, List.nil_append] at h1 h2
      exact ⟨[], by simp [h1], by simp [h2]⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      have : S ∈ x := by rw [h1]; simp
      simp [hx S this] at hS

/-- Start letters of a block word are only at block boundaries. -/
theorem align_prefix (tail : List (Fin 8)) (htail : ∀ ℓ ∈ tail, isStart ℓ = false) :
    ∀ (blks : List (Blk B)) (p : List (Fin 8)) (S : Fin 8) (y : List (Fin 8)),
      isStart S = true → blksWord es blks ++ tail = p ++ S :: y →
      ∃ k < blks.length, p = blksWord es (blks.take k)
  | [], p, S, y, hS, h => by
    exfalso
    simp only [blksWord_nil, List.nil_append] at h
    have : S ∈ tail := by rw [h]; simp
    simp [htail S this] at hS
  | b :: bs, p, S, y, hS, h => by
    rcases p with _ | ⟨ℓ0, p'⟩
    · exact ⟨0, by simp, by simp⟩
    · simp only [blksWord_cons, blkWord, List.cons_append, List.cons.injEq, List.append_assoc] at h
      obtain ⟨h0, h⟩ := h
      obtain ⟨p'', hp, h2⟩ := no_start_split (cellWord_noStart es b.2) hS h
      obtain ⟨k, hk, hp''⟩ := align_prefix tail htail bs p'' S y hS h2
      subst hp hp''
      exact ⟨k + 1, by simp; omega, by simp [blkWord, h0]⟩

/-- Reading one block off an aligned word. -/
theorem align_block (hes : ∀ x, x ∈ es) (tail : List (Fin 8)) (b : Blk B) (bs : List (Blk B))
    (S : Fin 8) (c : B → Bool × Bool) (r : List (Fin 8))
    (h : blksWord es (b :: bs) ++ tail = S :: (cellWord es c ++ r)) :
    startL b.1 = S ∧ b.2 = c ∧ r = blksWord es bs ++ tail := by
  simp only [blksWord_cons, blkWord, List.cons_append, List.cons.injEq, List.append_assoc] at h
  obtain ⟨h0, h⟩ := h
  have := List.append_inj h (by rw [cellWord_length, cellWord_length])
  exact ⟨h0, cellWord_inj es hes this.1, this.2.symm⟩

end Proof
