import Proof.Words

/-!
# Parsing a word without format error

A word `▷ m ◁` (with no `▷`, `◁`, poison letter inside) none of whose prefixes
`▷ x` has `x` in `Proof.ESem` is the encoding of nonempty rows of cells.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

/-- Decoding a block letter. -/
def decBl : Lt → Bool × Bool
  | .bl b m => (b, m)
  | _ => (false, false)

theorem bl_decBl {x : Lt} (h : x.isBl) : Lt.bl (decBl x).1 (decBl x).2 = x := by
  cases x <;> simp_all [Lt.isBl, decBl]

theorem blk_of_bl {es : List A} (hnd : es.Nodup) (P : List Lt) (hP : ∀ a ∈ P, a.isBl)
    (hlen : P.length ≤ es.length) : ∃ β : Cell A, P = blkw (es.take P.length) β := by
  classical
  refine ⟨fun a => decBl (P.getD (es.idxOf a) .start), ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [blkw, List.getElem_map, List.getElem_take]
    have hi : i < es.length := by omega
    rw [List.Nodup.idxOf_getElem hnd i hi]
    rw [List.getD_eq_getElem _ _ h1]
    exact (bl_decBl (hP _ (List.getElem_mem h1))).symm

theorem isBlB_iff (x : Lt) : x.isBlB = true ↔ x.isBl := by
  cases x <;> simp [Lt.isBlB, Lt.isBl]

section

variable [LinearOrder A] {es : List A} (hes : IsEs es) (hN : 0 < es.length)
  {u : List Lt} {m : List Lt} (hu : u = .start :: m ++ [.stop]) (hm : ∀ a ∈ m, kInner a = true)
  (hE : ∀ x s, u = .start :: x ++ s → ¬ESem es x)

include hu hm

theorem suffix_shape {x0 S : List Lt} (h : u = .start :: x0 ++ S) (hS : S ≠ []) :
    ∃ S0, S = S0 ++ [.stop] ∧ ∀ a ∈ S0, kInner a = true := by
  rw [hu] at h
  simp only [List.cons_append, List.cons.injEq, true_and] at h
  obtain ⟨S0, hS0⟩ : ∃ S0, S = S0 ++ [S.getLast hS] := ⟨S.dropLast, (List.dropLast_append_getLast hS).symm⟩
  have hlast : S.getLast hS = .stop := by
    have := congrArg (fun l => l.getLast?) h
    simp only [List.getLast?_append, List.getLast?_singleton] at this
    rw [List.getLast?_eq_getLast hS] at this
    simpa using this.symm
  rw [hlast] at hS0
  refine ⟨S0, hS0, fun a ha => hm a ?_⟩
  rw [hS0, ← List.append_assoc] at h
  have := List.append_inj_left' h rfl
  rw [this]
  exact List.mem_append_right _ ha

include hes hN hE

theorem parse_row (n : ℕ) : ∀ S x0, S.length = n → u = .start :: x0 ++ .cel :: S →
    ∃ r : List (Cell A), r ≠ [] ∧ ∃ S', .cel :: S = rowW es r ++ S' ∧
      (S' = [.stop] ∨ ∃ S'', S' = .sep :: S'') := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S x0 hn hux
  have hS : S ≠ [] := by
    rintro rfl
    obtain ⟨S0, h1, -⟩ := suffix_shape hu hm (x0 := x0) (S := [.cel]) (by simpa using hux)
      (by simp)
    rcases S0 with _ | ⟨a, S0⟩
    · simp at h1
    · have := congrArg List.length h1; simp at this
  obtain ⟨S0, hS0, hS0k⟩ := suffix_shape hu hm (x0 := x0 ++ [.cel]) (S := S) (by simpa using hux) hS
  set P := S.takeWhile Lt.isBlB with hPdef
  set R := S.dropWhile Lt.isBlB with hRdef
  have hPR : S = P ++ R := (List.takeWhile_append_dropWhile).symm
  have hPbl : ∀ a ∈ P, a.isBl := fun a ha => (isBlB_iff a).mp (List.mem_takeWhile_imp ha)
  have hstop : Lt.stop ∈ S := by rw [hS0]; simp
  obtain ⟨y, R', hR⟩ : ∃ y R', R = y :: R' := by
    rcases hR : R with _ | ⟨y, R'⟩
    · exfalso
      rw [hR, List.append_nil] at hPR
      rw [hPR] at hstop
      exact (by simpa [Lt.isBl] using hPbl _ hstop)
    · exact ⟨y, R', rfl⟩
  have hy : ¬y.isBl := by
    have hne : S.dropWhile Lt.isBlB ≠ [] := by rw [← hRdef, hR]; simp
    have := List.head_dropWhile_not Lt.isBlB hne
    simp only [← hRdef, hR, List.head_cons] at this
    rw [← isBlB_iff, this]; simp
  have hS' : S = P ++ y :: R' := by rw [hPR, hR]
  -- an error at the cell starting here
  have herr : ∀ z rest, CSem es z → S = z ++ rest → False := by
    intro z rest hz hzS
    apply hE (x0 ++ .cel :: z) rest
    · rw [hux, hzS]; simp
    · exact Or.inr (Or.inl ⟨x0, .cel :: z, rfl, Or.inr ⟨z, hz, rfl⟩⟩)
  rcases Nat.lt_trichotomy P.length es.length with hlt | heq | hgt
  · -- too short
    obtain ⟨β, hβ⟩ := blk_of_bl hes.nodup P hPbl hlt.le
    exact absurd (herr (P ++ [y]) R' (Or.inl ⟨P.length, hlt, β, y, hy, by rw [← hβ]⟩)
      (by rw [hS']; simp)) id
  · obtain ⟨β, hβ⟩ := blk_of_bl hes.nodup P hPbl heq.le
    rw [heq, List.take_length] at hβ
    -- `y` is the letter after the block
    have hyS : y = .stop ∧ R' = [] ∨ y ∈ S0 := by
      rcases R' with _ | ⟨y', R''⟩
      · have : (P ++ [y]).getLast? = (S0 ++ [Lt.stop]).getLast? := by rw [← hS0, hS']
        simp at this
        exact Or.inl ⟨this, rfl⟩
      · right
        have h1 : P ++ y :: y' :: R'' = S0 ++ [.stop] := by rw [← hS0, hS']
        have hlen := congrArg List.length h1
        simp at hlen
        have h2 : (P ++ y :: y' :: R'')[P.length]'(by simp) = y := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp
        have h3 : (S0 ++ [Lt.stop])[P.length]'(by simp; omega) = y := by
          rw [← h2]; congr 1; exact h1.symm
        rw [List.getElem_append_left (by omega)] at h3
        rw [← h3]; exact List.getElem_mem _
    rcases hyS with ⟨rfl, rfl⟩ | hyS0
    · exact ⟨[β], by simp, [.stop], by rw [hS', hβ]; simp, Or.inl rfl⟩
    · have hk := hS0k y hyS0
      have hyc : y = .sep ∨ y = .cel := by
        rcases y with _ | _ | _ | _ | _ | _ | ⟨b, mm⟩
        · simp [kInner] at hk
        · simp [kInner] at hk
        · left; rfl
        · right; rfl
        · simp [kInner] at hk
        · simp [kInner] at hk
        · exact absurd trivial hy
      rcases hyc with rfl | rfl
      · exact ⟨[β], by simp, .sep :: R', by rw [hS', hβ]; simp, Or.inr ⟨R', rfl⟩⟩
      · have hlen : R'.length < n := by rw [← hn, hS']; simp; omega
        obtain ⟨r', hr', S', hS'', hS'''⟩ := ih R'.length hlen R' (x0 ++ .cel :: P) rfl
          (by rw [hux, hS']; simp)
        refine ⟨β :: r', by simp, S', ?_, hS'''⟩
        rw [hS', hβ, rowW_cons, hS'']
        simp
  · -- too long
    have hPN : P = P.take es.length ++ P[es.length] :: P.drop (es.length + 1) := by
      rw [← List.drop_eq_getElem_cons hgt, List.take_append_drop]
    obtain ⟨β, hβ⟩ := blk_of_bl hes.nodup (P.take es.length)
      (fun a ha => hPbl a (List.mem_of_mem_take ha)) (by simp)
    have hlen' : (P.take es.length).length = es.length := by simp; omega
    rw [hlen', List.take_length] at hβ
    obtain ⟨b, mm, hb⟩ : ∃ b mm, P[es.length] = .bl b mm := by
      have := hPbl _ (List.getElem_mem hgt)
      revert this
      cases P[es.length] <;> simp [Lt.isBl]
    refine absurd (herr (P.take es.length ++ [P[es.length] ]) (P.drop (es.length + 1) ++ y :: R')
      (Or.inr (Or.inr (Or.inl ⟨β, b, mm, by rw [hβ, hb]⟩))) ?_) id
    rw [hS']
    nth_rewrite 1 [hPN]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem parse_rows (n : ℕ) : ∀ S x0, S.length = n → u = .start :: x0 ++ S →
    (x0 = [] ∨ ∃ x1, x0 = x1 ++ [.sep]) →
    ∃ rows : List (List (Cell A)), rows ≠ [] ∧ (∀ r ∈ rows, r ≠ []) ∧ S = tl es rows := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S x0 hn hux hx0
  rcases S with _ | ⟨y, S1⟩
  · exfalso
    rw [hu] at hux
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_nil] at hux
    have := congrArg List.getLast? hux
    simp at this
    rcases hx0 with rfl | ⟨x1, rfl⟩
    · simp at this
    · simp at this
  by_cases hyc : y = .cel
  · subst hyc
    obtain ⟨r, hr, S', hS', hS''⟩ := parse_row hes hN hu hm hE S1.length S1 x0 rfl hux
    rcases hS'' with rfl | ⟨S'', rfl⟩
    · exact ⟨[r], by simp, by simpa using hr, by rw [hS']; simp [tl]⟩
    · have hlen : S''.length < n := by
        rw [← hn, hS']; simp
        have : 0 < (rowW es r).length := by
          rcases r with _ | ⟨β, r⟩
          · exact absurd rfl hr
          · simp
        omega
      obtain ⟨rows, hrows, hrows', hS⟩ := ih S''.length hlen S'' (x0 ++ rowW es r ++ [.sep]) rfl
        (by rw [hux, hS']; simp) (Or.inr ⟨_, rfl⟩)
      refine ⟨r :: rows, by simp, ?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hr
        · exact hrows' r' hr'
      · rw [hS', hS]
        rcases rows with _ | ⟨r1, rows⟩
        · exact absurd rfl hrows
        · simp [tl]
  · exfalso
    apply hE (x0 ++ [y]) S1
    · rw [hux]; simp
    · rcases hx0 with rfl | ⟨x1, rfl⟩
      · exact Or.inl (Or.inl ⟨y, hyc, rfl⟩)
      · exact Or.inr (Or.inl ⟨x1, [.sep, y], by simp, Or.inl ⟨[y], Or.inl ⟨y, hyc, rfl⟩, rfl⟩⟩)

/-- **The parse.** -/
theorem parse : ∃ rows : List (List (Cell A)), rows ≠ [] ∧ (∀ r ∈ rows, r ≠ []) ∧
    u = .start :: tl es rows := by
  obtain ⟨rows, h1, h2, h3⟩ := parse_rows hes hN hu hm hE _ (m ++ [.stop]) [] rfl
    (by rw [hu]; simp) (Or.inl rfl)
  exact ⟨rows, h1, h2, by rw [hu, ← h3]; simp⟩

end

end Proof
