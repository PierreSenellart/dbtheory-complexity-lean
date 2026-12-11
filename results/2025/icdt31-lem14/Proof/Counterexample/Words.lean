import Proof.Counterexample.Query

/-!
# The counterexample query is vertically unbounded

For every `k`, the word `w_k = {B₂}^{k+1} {⊥, B₁}` (with `B₁`, `B₂` the bodies of `r₁`, `r₂`) is
in `Accept(π, G)`: `D_{w_k}` contains `R(X, Y₁)` and `P()` at time `0`. Its only prefix of
height `k` is `{B₂}^k`, whose database has no `P()` atom, so it is not accepted.
-/

namespace Counterexample

open Problem

def B1 : Body := (0, [atR, atP])
def B2 : Body := (0, [atR, atG])

theorem bodies_eq : prog.bodies = [B1, B2] := rfl

theorem not_vertical_B1 : ¬ IsVerticalBody prog B1 := by
  rintro ⟨-, a, ha, hI, -⟩
  simp only [B1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rw [isIDB_iff] at hI
  rcases ha with rfl | rfl <;> simp [atR, atP] at hI

theorem vertical_B2 : IsVerticalBody prog B2 :=
  ⟨by simp [bodies_eq], atG, by simp [B2], (isIDB_iff _).2 rfl, by simp [atG, B2]⟩

theorem vertical_eq {B : Body} (h : IsVerticalBody prog B) : B = B2 := by
  have hB := h.1
  rw [bodies_eq] at hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · exact absurd h not_vertical_B1
  · rfl

theorem horizontal_B1 : IsHorizontalBody prog B1 := ⟨by simp [bodies_eq], not_vertical_B1⟩

def V : Letter := {Sym.body B2}
def H : Letter := {Sym.bot, Sym.body B1}

theorem vLetter_V : VLetter prog V := ⟨B2, vertical_B2, rfl⟩

theorem not_vLetter_H : ¬ VLetter prog H := by
  rintro ⟨B, -, hB⟩
  have : Sym.bot ∈ ({Sym.body B} : Letter) := hB ▸ (by simp [H])
  simp at this

theorem hLetter_H : HLetter prog H := by
  intro s hs
  simp only [H, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨B1, rfl, horizontal_B1⟩)

@[simp] theorem isV_V : isV prog V = true := by simp [isV, vLetter_V]
@[simp] theorem isV_H : isV prog H = false := by simp [isV, not_vLetter_H]

theorem idbAtom_B2 : idbAtom? prog B2 = some atG := by
  simp [idbAtom?, B2, List.find?, isIDB_iff, atR, atG]

theorem vNext_snd (i j : ℕ) (Λ : Letter) (a : Obj) (t : ℤ) : (vNext prog i j Λ a t).2 = t := by
  unfold vNext
  split_ifs with h
  · obtain ⟨hv, -⟩ := Classical.choose_spec h
    generalize Classical.choose h = B at hv ⊢
    obtain rfl := vertical_eq hv
    rw [idbAtom_B2]
    simp
  · rfl

theorem placeV_time (i : ℕ) : ∀ (seg : List Letter) (j : ℕ) (a : Obj) (t : ℤ),
    (placeV prog i j seg a t).2.2 = t
  | [], _, _, _ => rfl
  | Λ :: rest, j, a, t => by
    simp only [placeV]
    rw [placeV_time i rest, vNext_snd]

theorem placeV_letter (i : ℕ) : ∀ (seg : List Letter) (j : ℕ) (a : Obj) (t : ℤ),
    ∀ p ∈ (placeV prog i j seg a t).1, p.letter ∈ seg
  | [], _, _, _, p, hp => by simp [placeV] at hp
  | Λ :: rest, j, a, t, p, hp => by
    simp only [placeV, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact List.mem_cons_of_mem _ (placeV_letter i rest _ _ _ p hp)

theorem place_letter : ∀ (segs : List (List Letter)) (i : ℕ) (a : Obj) (t : ℤ),
    ∀ p ∈ place prog i segs a t, ∃ seg ∈ segs, p.letter ∈ seg
  | [], _, _, _, p, hp => by simp [place] at hp
  | seg :: rest, i, a, t, p, hp => by
    simp only [place] at hp
    split_ifs at hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact ⟨seg, by simp, placeV_letter i seg 0 a t p hp⟩
      · obtain ⟨s, hs, h⟩ := place_letter rest _ _ _ p hp
        exact ⟨s, List.mem_cons_of_mem _ hs, h⟩
    · rcases List.mem_append.1 hp with hp | hp
      · rw [List.mem_mapIdx] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        exact ⟨seg, by simp, List.getElem_mem hj⟩
      · obtain ⟨s, hs, h⟩ := place_letter rest _ _ _ p hp
        exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

theorem blocks_flatten {β : Type} (p : β → Bool) : ∀ l : List β, (blocks p l).flatten = l
  | [] => rfl
  | a :: as => by
    have ih := blocks_flatten p as
    simp only [blocks]
    split
    · next h => rw [h] at ih; simp_all
    · next rest h => rw [h] at ih; simp_all
    · next b bs rest h =>
      rw [h] at ih
      split_ifs <;> simp_all

theorem letter_of_place {w : Word} {p : Placement} (hp : p ∈ place prog 0 (segments prog w) none 0) :
    p.letter ∈ w := by
  obtain ⟨seg, hseg, hl⟩ := place_letter _ 0 none 0 p hp
  rw [← blocks_flatten (isV prog) w]
  exact List.mem_flatten.2 ⟨seg, hseg, hl⟩

/-- A word all of whose letters are `V` has no `P()` atom. -/
theorem no_P {w : Word} (hw : ∀ Λ ∈ w, Λ = V) (t : ℤ) : ¬ wordDB prog w t 2 [] := by
  rintro ⟨p, hp, B, hB, a, ha, -, -, hR, -⟩
  have := hw _ (letter_of_place hp)
  rw [this] at hB
  simp only [V, Finset.mem_singleton, Sym.body.injEq] at hB
  subst hB
  simp only [B2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [atR, atG] at hR

theorem not_accept {w : Word} (hw : ∀ Λ ∈ w, Λ = V) : ¬ Accept query w := by
  rintro ⟨-, -, hCA⟩
  exact no_P hw 0 ((certainAnswer_iff _ 0 none).1 hCA).2

/-! ## The accepted words -/

def word (k : ℕ) : Word := List.replicate (k + 1) V ++ [H]

theorem blocks_rep {β : Type} (p : β → Bool) (a b : β) (ha : p a = true) (hb : p b = false) :
    ∀ n, blocks p (List.replicate (n + 1) a ++ [b]) = [List.replicate (n + 1) a, [b]]
  | 0 => by simp [blocks, ha, hb]
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append, blocks, blocks_rep p a b ha hb n]
    simp [List.replicate_succ]

theorem segments_word (k : ℕ) : segments prog (word k) = [List.replicate (k + 1) V, [H]] :=
  blocks_rep _ _ _ isV_V isV_H k

theorem segIsV_rep (k : ℕ) : segIsV prog (List.replicate (k + 1) V) = true := by
  simp [segIsV, List.all_replicate]

theorem segIsV_H : segIsV prog [H] = false := by simp [segIsV]

theorem botIdx_H : botIdx [H] = 0 := by
  simp [botIdx, List.findIdx_cons, H]

theorem place_word (k : ℕ) : place prog 0 (segments prog (word k)) none 0 =
    (placeV prog 0 0 (List.replicate (k + 1) V) none 0).1 ++
      [⟨1, 0, H, (placeV prog 0 0 (List.replicate (k + 1) V) none 0).2.1, 0⟩] := by
  rw [segments_word]
  simp only [place, segIsV_rep, ite_true, segIsV_H, Bool.false_eq_true, ite_false, botIdx_H,
    placeV_time]
  simp

theorem placeV_head (k : ℕ) :
    (⟨0, 0, V, none, 0⟩ : Placement) ∈ (placeV prog 0 0 (List.replicate (k + 1) V) none 0).1 := by
  rw [List.replicate_succ]
  simp [placeV]

theorem wordDB_R (k : ℕ) : wordDB prog (word k) 0 1 [none, some (0, 0, B2, 1)] := by
  refine ⟨⟨0, 0, V, none, 0⟩, ?_, B2, by simp [V], atR, by simp [B2], by simp [isIDB_iff, atR],
    by simp, rfl, ?_⟩
  · rw [place_word]
    exact List.mem_append_left _ (placeV_head k)
  · simp [atR, B2]

theorem wordDB_P (k : ℕ) : wordDB prog (word k) 0 2 [] := by
  refine ⟨⟨1, 0, H, (placeV prog 0 0 (List.replicate (k + 1) V) none 0).2.1, 0⟩, ?_, B1,
    by simp [H], atP, by simp [B1], by simp [isIDB_iff, atP], by simp, rfl, ?_⟩
  · rw [place_word]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · simp [atP]

theorem mem_word {k : ℕ} {Λ : Letter} (h : Λ ∈ word k) : Λ = V ∨ Λ = H := by
  simp only [word, List.mem_append, List.mem_replicate, List.mem_singleton] at h
  rcases h with ⟨-, rfl⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem correct_word (k : ℕ) : Correct prog (word k) := by
  refine ⟨fun Λ hΛ => ?_, ?_⟩
  · rcases mem_word hΛ with rfl | rfl
    · exact Or.inl vLetter_V
    · exact Or.inr hLetter_H
  · intro i seg hi hv
    rw [segments_word] at hi
    match i, hi with
    | 0, hi =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [segIsV_rep] at hv
      exact absurd hv (by simp)
    | 1, hi =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨fun _ => ?_, fun h => by rw [segments_word] at h; simp at h⟩
      simp [countSym, H]
    | n + 2, hi => simp at hi

theorem accept_word (k : ℕ) : Accept query (word k) := by
  refine ⟨correct_word k, ⟨0, 1, _, wordDB_R k, by simp⟩, ?_⟩
  exact (certainAnswer_iff _ 0 none).2 ⟨⟨_, wordDB_R k⟩, wordDB_P k⟩

theorem height_rep (n : ℕ) : height prog (List.replicate n V) = n := by
  simp [height, List.countP_replicate]

theorem height_word (k : ℕ) : height prog (word k) = k + 1 := by
  simp [word, height, List.countP_append, List.countP_replicate]

theorem overOmega_word (k : ℕ) : OverOmega prog (word k) := by
  intro Λ hΛ B hB
  rw [bodies_eq]
  rcases mem_word hΛ with rfl | rfl
  · simp only [V, Finset.mem_singleton, Sym.body.injEq] at hB
    simp [hB]
  · simp only [H, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
      Sym.body.injEq] at hB
    simp [hB]

theorem verticallyUnbounded : VerticallyUnbounded query := by
  intro k
  refine ⟨word k, overOmega_word k, accept_word k, ?_, ?_⟩
  · change k < height prog (word k)
    rw [height_word]; omega
  intro w' hw' hh
  change height prog w' = k at hh
  rcases (List.prefix_concat_iff).1 hw' with rfl | hw'
  · have := height_word k
    rw [word] at this
    omega
  · apply not_accept
    intro Λ hΛ
    exact List.eq_of_mem_replicate (hw'.subset hΛ)

end Counterexample
