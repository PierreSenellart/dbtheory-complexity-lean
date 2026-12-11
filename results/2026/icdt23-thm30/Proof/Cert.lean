import Proof.Crit2

/-!
# Certificates for the criterion

The unification closure `Conn` is not first-order. A certificate guesses it as a relation
`E` together with a strict total order `O` on the slots such that every slot that is not the
`O`-least of its `E`-class has an `O`-smaller generator-neighbour in its class: then `E` is
contained in `Conn`. Conversely `Conn` itself, with a breadth-first order, is such a
certificate. The homomorphism is guessed as a relation `H`.
-/

namespace Problem

namespace Pres

variable {X J : Type} (P : Pres X J) {m : ℕ} (s : Fin m → X) (nb : X)

theorem gen_symm {u v : Slot m X J} (h : P.Gen s nb u v) : P.Gen s nb v u := by
  obtain ⟨hu, hv, h⟩ := h
  refine ⟨hv, hu, ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨i, h1, h2, h3, h4, h5⟩ | ⟨i, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1.symm, h2.symm, h2 ▸ h3⟩
  · exact Or.inr (Or.inl ⟨h2 ▸ h1, h2.symm⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨i, h1, h2, h3, h4, h5.symm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, h1, h2, h3, h4, h5.symm⟩))

theorem gen_valid_left {u v : Slot m X J} (h : P.Gen s nb u v) : P.svalid u := h.1

theorem gen_valid_right {u v : Slot m X J} (h : P.Gen s nb u v) : P.svalid v := h.2.1

/-- Axioms of a certificate closure `E` with its order `O`. -/
def CAx (E O : Slot m X J → Slot m X J → Prop) : Prop :=
  (∀ u v, P.svalid u → P.svalid v → E u v → E v u) ∧
  (∀ u v w, P.svalid u → P.svalid v → P.svalid w → E u v → E v w → E u w) ∧
  (∀ u, P.svalid u → ¬O u u) ∧
  (∀ u v w, P.svalid u → P.svalid v → P.svalid w → O u v → O v w → O u w) ∧
  (∀ u v, P.svalid u → P.svalid v → O u v ∨ u = v ∨ O v u) ∧
  (∀ u v, P.svalid u → P.svalid v → E v u → O v u →
    ∃ w, P.Gen s nb w u ∧ E w u ∧ O w u)

/-- A certificate closure links two distinct constants. -/
def Links (E : Slot m X J → Slot m X J → Prop) : Prop :=
  ∃ u v, P.svalid u ∧ P.svalid v ∧ E u v ∧ ¬(P.stm u).IsVar ∧ ¬(P.stm v).IsVar ∧
    P.stm u ≠ P.stm v

/-- The head is in the body, modulo a certificate closure. -/
def HIBE (E : Slot m X J → Slot m X J → Prop) : Prop :=
  ∃ c x', P.Body s c x' ∧ P.SPA x' nb ∧ ∀ j, P.valid nb j → E (c, x', j) (none, nb, j)

/-- A homomorphism, guessed as a relation, modulo a certificate closure. -/
def HomE (E : Slot m X J → Slot m X J → Prop) (H : X → Option (Fin m) → X → Prop) : Prop :=
  (∀ x, P.isP x → ∃ c x', P.Body s c x' ∧ H x c x') ∧
  (∀ x c x', P.isP x → H x c x' → P.Body s c x' → P.SPA x x') ∧
  (∀ x c x' y d y' j j', P.isP x → P.isP y → H x c x' → P.Body s c x' → H y d y' →
    P.Body s d y' → P.valid x j → P.valid y j' → (P.tm x j).IsVar → P.tm x j = P.tm y j' →
    E (c, x', j) (d, y', j')) ∧
  (∀ x c x' j, P.isP x → H x c x' → P.Body s c x' → P.valid x j → ¬(P.tm x j).IsVar →
    E (c, x', j) (none, x, j)) ∧
  (∀ x c x' j j', P.isP x → H x c x' → P.Body s c x' → P.valid x j → P.valid nb j' →
    (P.tm x j).IsVar → P.tm x j = P.tm nb j' → E (c, x', j) (none, nb, j'))

/-- The certificate of the criterion for one tuple. -/
def CertCrit (E O : Slot m X J → Slot m X J → Prop) (H : X → Option (Fin m) → X → Prop) :
    Prop :=
  (∃ i, ¬P.SPA (s i) nb) ∨ (P.CAx s nb E O ∧ (P.Links E ∨ P.HIBE s nb E ∨ P.HomE s nb E H))

/-! ### Soundness -/

variable {P s nb}

theorem conn_of_CAx [Finite X] [Finite J] {E O : Slot m X J → Slot m X J → Prop}
    (h : P.CAx s nb E O) {u v : Slot m X J} (hu : P.svalid u) (hv : P.svalid v)
    (huv : E u v) : P.Conn s nb u v := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite J
  obtain ⟨hsymm, htrans, hirr, hOt, htot, hwit⟩ := h
  let rk : Slot m X J → ℕ := fun w =>
    (Finset.univ.filter fun w' => P.svalid w' ∧ O w' w).card
  have hrk : ∀ a b, P.svalid a → P.svalid b → O a b → rk a < rk b := by
    intro a b ha hb hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha, hab⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        exact fun _ => hirr a ha
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨hc.1, hOt c a b hc.1 ha hb hc.2 hab⟩
  have key : ∀ n, ∀ a b, P.svalid a → P.svalid b → rk a + rk b ≤ n → E a b →
      P.Conn s nb a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b ha hb hn hab
      rcases htot a b ha hb with hO | rfl | hO
      · obtain ⟨b', hg, hE, hO'⟩ := hwit b a hb ha hab hO
        have hb' : P.svalid b' := P.gen_valid_left s nb hg
        have hlt := hrk b' b hb' hb hO'
        have hab' : E a b' := htrans a b b' ha hb hb' hab (hsymm b' b hb' hb hE)
        exact P.conn_trans (ih (rk a + rk b') (by omega) a b' ha hb' le_rfl hab')
          (P.conn_of_gen hg)
      · exact P.conn_refl s nb a
      · have hba := hsymm a b ha hb hab
        obtain ⟨a', hg, hE, hO'⟩ := hwit a b ha hb hba hO
        have ha' : P.svalid a' := P.gen_valid_left s nb hg
        have hlt := hrk a' a ha' ha hO'
        have hba' : E b a' := htrans b a a' hb ha ha' hba (hsymm a' a ha' ha hE)
        exact P.conn_symm (P.conn_trans (ih (rk b + rk a') (by omega) b a' hb ha' le_rfl hba')
          (P.conn_of_gen hg))
  exact key _ u v hu hv le_rfl huv

theorem certCrit_sound [Finite X] [Finite J] {E O : Slot m X J → Slot m X J → Prop}
    {H : X → Option (Fin m) → X → Prop} (h : P.CertCrit s nb E O H) :
    ¬P.Consistent s nb ∨ P.HIB s nb ∨ P.HomF s nb := by
  classical
  rcases h with ⟨i, hi⟩ | ⟨hax, hl | hh | hh⟩
  · exact Or.inl fun hc => hi (hc.1 i)
  · left
    rintro ⟨-, hc⟩
    obtain ⟨u, v, hu, hv, he, hnu, hnv, hne⟩ := hl
    exact hne (hc u v hu hv (conn_of_CAx hax hu hv he) hnu hnv)
  · right; left
    obtain ⟨c, x', hb, hspa, hE⟩ := hh
    refine ⟨c, x', hb, hspa, fun j hj => ?_⟩
    exact conn_of_CAx hax ((P.valid_of_SPA hspa).mpr hj) hj (hE j hj)
  · right; right
    obtain ⟨htot, hspa, hvar, hconst, hnb⟩ := hh
    let f : X → Option (Fin m) × X := fun x =>
      if hx : P.isP x then (Classical.choose (htot x hx),
        Classical.choose (Classical.choose_spec (htot x hx))) else (none, x)
    have hf : ∀ x, P.isP x → P.Body s (f x).1 (f x).2 ∧ H x (f x).1 (f x).2 := by
      intro x hx
      simp only [f, dif_pos hx]
      exact Classical.choose_spec (Classical.choose_spec (htot x hx))
    have hfs : ∀ x, P.isP x → P.SPA x (f x).2 :=
      fun x hx => hspa x _ _ hx (hf x hx).2 (hf x hx).1
    refine ⟨f, fun x hx => ⟨(hf x hx).1, hfs x hx⟩, ?_, ?_, ?_⟩
    · intro x j y j' hx hy hj hj' hv he
      exact conn_of_CAx hax ((P.valid_of_SPA (hfs x hx)).mp hj)
        ((P.valid_of_SPA (hfs y hy)).mp hj')
        (hvar x _ _ y _ _ j j' hx hy (hf x hx).2 (hf x hx).1 (hf y hy).2 (hf y hy).1 hj hj' hv he)
    · intro x j hx hj hv
      exact conn_of_CAx hax ((P.valid_of_SPA (hfs x hx)).mp hj) hj
        (hconst x _ _ j hx (hf x hx).2 (hf x hx).1 hj hv)
    · intro x j j' hx hj hj' hv he
      exact conn_of_CAx hax ((P.valid_of_SPA (hfs x hx)).mp hj) hj'
        (hnb x _ _ j j' hx (hf x hx).2 (hf x hx).1 hj hj' hv he)

/-! ### Completeness: the closure itself, with a breadth-first order -/

variable (P s nb) in
/-- Reachability in exactly `n` generator steps. -/
def ReachN : ℕ → Slot m X J → Slot m X J → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, ReachN n a c ∧ P.Gen s nb c b

theorem reachN_of_conn {a b : Slot m X J} (h : P.Conn s nb a b) : ∃ n, P.ReachN s nb n a b := by
  have hrev : ∀ {a b}, Relation.ReflTransGen (P.Gen s nb) a b →
      Relation.ReflTransGen (P.Gen s nb) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (P.gen_symm s nb hbc) ih
  have h' : Relation.ReflTransGen (P.Gen s nb) a b := by
    induction h with
    | rel x y h => exact Relation.ReflTransGen.single h
    | refl => exact Relation.ReflTransGen.refl
    | symm x y _ ih => exact hrev ih
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  clear h
  induction h' with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, hbc⟩

theorem conn_of_reachN {n : ℕ} {a b : Slot m X J} (h : P.ReachN s nb n a b) :
    P.Conn s nb a b := by
  induction n generalizing b with
  | zero => cases h; exact P.conn_refl s nb a
  | succ n ih =>
    obtain ⟨c, hc, hg⟩ := h
    exact P.conn_trans (ih hc) (P.conn_of_gen hg)

theorem exists_order [Finite X] [Finite J] :
    ∃ O : Slot m X J → Slot m X J → Prop, P.CAx s nb (P.Conn s nb) O := by
  classical
  let code : Slot m X J → ℕ := fun u => (Finite.equivFin (Slot m X J) u : ℕ)
  have hcode : Function.Injective code := fun a b h =>
    (Finite.equivFin _).injective (Fin.ext h)
  let rc : Slot m X J → ℕ := fun u => sInf {n | ∃ r, P.Conn s nb u r ∧ code r = n}
  have hrc_mem : ∀ u, ∃ r, P.Conn s nb u r ∧ code r = rc u := fun u =>
    Nat.sInf_mem (s := {n | ∃ r, P.Conn s nb u r ∧ code r = n})
      ⟨code u, u, P.conn_refl s nb u, rfl⟩
  have hrc_congr : ∀ u v, P.Conn s nb u v → rc u = rc v := by
    intro u v huv
    simp only [rc]
    congr 1
    ext n
    exact ⟨fun ⟨r, hr, he⟩ => ⟨r, P.conn_trans (P.conn_symm huv) hr, he⟩,
      fun ⟨r, hr, he⟩ => ⟨r, P.conn_trans huv hr, he⟩⟩
  let d : Slot m X J → ℕ := fun u =>
    sInf {n | ∃ r, P.Conn s nb u r ∧ code r = rc u ∧ P.ReachN s nb n r u}
  have hd_mem : ∀ u, ∃ r, P.Conn s nb u r ∧ code r = rc u ∧ P.ReachN s nb (d u) r u := by
    intro u
    obtain ⟨r, hr, he⟩ := hrc_mem u
    obtain ⟨n, hn⟩ := reachN_of_conn (P.conn_symm hr)
    exact Nat.sInf_mem (s := {n | ∃ r, P.Conn s nb u r ∧ code r = rc u ∧ P.ReachN s nb n r u})
      ⟨n, r, hr, he, hn⟩
  have hd_le : ∀ u r n, P.Conn s nb u r → code r = rc u → P.ReachN s nb n r u → d u ≤ n :=
    fun u r n h1 h2 h3 =>
      Nat.sInf_le (s := {n | ∃ r, P.Conn s nb u r ∧ code r = rc u ∧ P.ReachN s nb n r u})
        ⟨r, h1, h2, h3⟩
  let key : Slot m X J → ℕ ×ₗ ℕ ×ₗ ℕ := fun u => toLex (rc u, toLex (d u, code u))
  have hkey : Function.Injective key := by
    intro a b h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    exact hcode h.2.2
  refine ⟨fun u v => key u < key v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u v _ _ h => P.conn_symm h
  · exact fun u v w _ _ _ h h' => P.conn_trans h h'
  · exact fun u _ => lt_irrefl _
  · exact fun u v w _ _ _ h h' => lt_trans h h'
  · intro u v _ _
    rcases lt_trichotomy (key u) (key v) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hkey h))
    · exact Or.inr (Or.inr h)
  · intro u v hu hv hvu hO
    have hrcuv : rc v = rc u := hrc_congr v u hvu
    obtain ⟨r, hr, hre, hrn⟩ := hd_mem u
    -- `d u` is positive
    cases hdu : d u with
    | zero =>
      exfalso
      rw [hdu] at hrn
      change r = u at hrn
      subst hrn
      have hdv : d v = 0 ∧ code v < code r := by
        have h1 := hO
        simp only [key, Prod.Lex.toLex_lt_toLex, hrcuv, hdu] at h1
        omega
      obtain ⟨r', hr', hre', hrn'⟩ := hd_mem v
      rw [hdv.1] at hrn'
      change r' = v at hrn'
      subst hrn'
      have : code r' = code r := by rw [hre', hre, hrcuv]
      omega
    | succ n =>
      rw [hdu] at hrn
      obtain ⟨w, hw, hg⟩ := hrn
      have hwu : P.Conn s nb w u := P.conn_of_gen hg
      refine ⟨w, hg, hwu, ?_⟩
      have hrcw : rc w = rc u := hrc_congr w u hwu
      have hdw : d w ≤ n :=
        hd_le w r n (P.conn_trans hwu hr) (by rw [hrcw]; exact hre) hw
      simp only [key, Prod.Lex.toLex_lt_toLex, hrcw, hdu]
      exact Or.inr ⟨trivial, Or.inl (by omega)⟩

theorem certCrit_complete [Finite X] [Finite J]
    (h : P.Consistent s nb → P.HIB s nb ∨ P.HomF s nb) :
    ∃ E O H, P.CertCrit s nb E O H := by
  classical
  by_cases hspa : ∀ i, P.SPA (s i) nb
  · obtain ⟨O, hO⟩ := exists_order (P := P) (s := s) (nb := nb)
    by_cases hc : P.Consistent s nb
    · rcases h hc with ⟨c, x', hb, hs, hE⟩ | ⟨f, hf1, hf2, hf3, hf4⟩
      · exact ⟨P.Conn s nb, O, fun _ _ _ => False, Or.inr ⟨hO, Or.inr (Or.inl
          ⟨c, x', hb, hs, hE⟩)⟩⟩
      · refine ⟨P.Conn s nb, O, fun x c x' => f x = (c, x'), Or.inr ⟨hO, Or.inr (Or.inr
          ⟨fun x hx => ⟨_, _, (hf1 x hx).1, rfl⟩, ?_, ?_, ?_, ?_⟩)⟩⟩
        · intro x c x' hx hH _; rw [← show (f x).2 = x' by rw [hH]]; exact (hf1 x hx).2
        · intro x c x' y d y' j j' hx hy hH _ hH' _ hj hj' hv he
          have := hf2 x j y j' hx hy hj hj' hv he
          rwa [hH, hH'] at this
        · intro x c x' j hx hH _ hj hv
          have := hf3 x j hx hj hv
          rwa [hH] at this
        · intro x c x' j j' hx hH _ hj hj' hv he
          have := hf4 x j j' hx hj hj' hv he
          rwa [hH] at this
    · refine ⟨P.Conn s nb, O, fun _ _ _ => False, Or.inr ⟨hO, Or.inl ?_⟩⟩
      by_contra hl
      apply hc
      refine ⟨hspa, fun u v hu hv huv hnu hnv => ?_⟩
      by_contra hne
      exact hl ⟨u, v, hu, hv, huv, hnu, hnv, hne⟩
  · push Not at hspa
    exact ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, Or.inl hspa⟩

/-! ### Certificates of non-unifiability -/

variable (P) in
/-- A certificate that `x` does not unify with `nb`. -/
def CertU (x nb : X) (E O : Slot 1 X J → Slot 1 X J → Prop) : Prop :=
  ¬P.SPA x nb ∨ (P.CAx ![x] nb E O ∧ P.Links E)

theorem certU_iff [Finite X] [Finite J] (x nb : X) :
    (∃ E O, P.CertU x nb E O) ↔ ¬CanUnify (P.atm x) (P.atm nb) := by
  classical
  rw [← P.consistent1_iff]
  constructor
  · rintro ⟨E, O, h | ⟨hax, u, v, hu, hv, he, hnu, hnv, hne⟩⟩ hc
    · exact h (hc.1 0)
    · exact hne (hc.2 u v hu hv (conn_of_CAx hax hu hv he) hnu hnv)
  · intro hc
    by_cases hspa : P.SPA x nb
    · obtain ⟨O, hO⟩ := exists_order (P := P) (s := ![x]) (nb := nb)
      refine ⟨P.Conn ![x] nb, O, Or.inr ⟨hO, ?_⟩⟩
      by_contra hl
      apply hc
      refine ⟨fun i => by fin_cases i; exact hspa, fun u v hu hv huv hnu hnv => ?_⟩
      by_contra hne
      exact hl ⟨u, v, hu, hv, huv, hnu, hnv, hne⟩
    · exact ⟨fun _ _ => False, fun _ _ => False, Or.inl hspa⟩

end Pres

end Problem
