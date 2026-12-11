import Proof.Key

/-!
# Correctness of the closure test, of lookups, and of the well-formedness test
-/

open Problem

namespace Proof

variable {α β : Type}

theorem forall₂_iff_getElem' {R : α → β → Prop} {l₁ : List α} {l₂ : List β} :
    List.Forall₂ R l₁ l₂ ↔ l₁.length = l₂.length ∧ ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length),
      R l₁[i] l₂[i] := by
  rw [List.forall₂_iff_get]
  simp

theorem forall₂_mem_iff_zip {w : List ℕ} {Ss : List (List ℕ)} :
    List.Forall₂ (fun v S => v ∈ S) w Ss ↔
      w.length = Ss.length ∧ (w.zip Ss).all (fun p => decide (p.1 ∈ p.2)) = true := by
  rw [List.forall₂_iff_zip]
  simp only [List.all_eq_true, decide_eq_true_eq, Prod.forall]

theorem mem_tset {Ss : List (List ℕ)} {e : REx} {f : PF} (hS : Ss.length = f.2.length) {a : Atom} :
    a ∈ tset Ss e f ↔ a ∈ e.1 ∧ a.rel = f.1 ∧ List.Forall₂ (fun v S => v ∈ S) a.args Ss := by
  rw [forall₂_mem_iff_zip, hS]
  simp [tset, List.mem_filter]

theorem forall₂_getD {w : List ℕ} {Ss : List (List ℕ)} :
    List.Forall₂ (fun v S => v ∈ S) w Ss ↔
      w.length = Ss.length ∧ ∀ i < Ss.length, w.getD i 0 ∈ Ss.getD i [] := by
  rw [forall₂_iff_getElem']
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega : i < w.length), Option.getD_some]
    exact h i (by omega) hi
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i h1 h2 => ?_⟩
    have := h i h2
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] using this

theorem list_ext_getD {u v : List ℕ} (hl : u.length = v.length)
    (h : ∀ i < u.length, u.getD i 0 = v.getD i 0) : u = v := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- **The closure test.** For nonempty value sets, the test accepts iff every atom with relation
symbol `f.1` and values from the sets is a fact of `e`. -/
theorem closureOK_iff (Ss : List (List ℕ)) (e : REx) (f : PF) (hS : Ss.length = f.2.length)
    (hne : ∀ S ∈ Ss, S ≠ []) :
    closureOK Ss (tset Ss e f) = true ↔
      ∀ w, List.Forall₂ (fun v S => v ∈ S) w Ss → (⟨f.1, w⟩ : Atom) ∈ e.1 := by
  set T := tset Ss e f with hT
  have hmemT := fun a => @mem_tset Ss e f hS a
  simp only [closureOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hTne, hclos⟩ w hw
    obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil T hTne
    -- move from `a0` to `w` one coordinate at a time
    have hstep : ∀ i ≤ Ss.length, ∃ b ∈ T, ∀ i' < Ss.length,
        b.args.getD i' 0 = if i' < i then w.getD i' 0 else a0.args.getD i' 0 := by
      intro i
      induction i with
      | zero => intro _; exact ⟨a0, ha0, fun i' _ => by simp⟩
      | succ i ih =>
        intro hi
        obtain ⟨b, hb, hbv⟩ := ih (by omega)
        have hwi : w.getD i 0 ∈ Ss.getD i [] := (forall₂_getD.1 hw).2 i (by omega)
        have hzip : (Ss.getD i [], i) ∈ Ss.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < Ss.length)]
        obtain ⟨b', hb', hb'v⟩ := hclos b hb _ hzip _ hwi
        refine ⟨b', hb', fun i' hi' => ?_⟩
        have hb'len : b'.args.length = Ss.length := ((hmemT b').1 hb').2.2.length_eq
        have := hb'v (b'.args.getD i' 0, i') (by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i' < b'.args.length)])
        simp only at this
        by_cases hii : i' = i
        · subst hii
          rw [if_pos rfl] at this
          simp only [decide_eq_true_eq] at this
          rw [this, if_pos (by omega)]
        · rw [if_neg hii] at this
          simp only [decide_eq_true_eq] at this
          rw [this, hbv i' hi']
          by_cases hlt : i' < i
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
    obtain ⟨b, hb, hbv⟩ := hstep Ss.length le_rfl
    obtain ⟨hbe, hbrel, hbS⟩ := (hmemT b).1 hb
    have hargs : b.args = w := by
      apply list_ext_getD (by rw [hbS.length_eq, hw.length_eq])
      intro i hi
      rw [hbv i (by rw [← hbS.length_eq]; exact hi), if_pos (by rw [← hbS.length_eq]; exact hi)]
    have : b = ⟨f.1, w⟩ := by cases b; simp_all
    rw [← this]; exact hbe
  · intro hall
    refine ⟨?_, ?_⟩
    · intro hnil
      have hw0 : List.Forall₂ (fun v S => v ∈ S) (Ss.map (fun S => S.headD 0)) Ss := by
        rw [List.forall₂_map_left_iff, List.forall₂_same]
        intro S hS'
        obtain ⟨s, l, rfl⟩ := List.exists_cons_of_ne_nil (hne S hS')
        simp
      have := (hmemT ⟨f.1, Ss.map (fun S => S.headD 0)⟩).2 ⟨hall _ hw0, rfl, hw0⟩
      rw [← hT, hnil] at this
      simp at this
    · intro a ha Sj hSj s hs
      obtain ⟨hae, harel, haS⟩ := (hmemT a).1 ha
      rw [List.mem_zipIdx_iff_getElem?] at hSj
      obtain ⟨hj, hSj⟩ := List.getElem?_eq_some_iff.1 hSj
      have hset : List.Forall₂ (fun v S => v ∈ S) (a.args.set Sj.2 s) Ss := by
        rw [forall₂_getD] at haS ⊢
        refine ⟨by simp [haS.1], fun i hi => ?_⟩
        by_cases hij : i = Sj.2
        · have h1 : (a.args.set Sj.2 s).getD i 0 = s := by
            subst hij
            have : Sj.2 < a.args.length := by omega
            simp [List.getD_eq_getElem?_getD, this]
          have h2 : Ss.getD i [] = Sj.1 := by
            subst hij
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hSj]
          rw [h1, h2]; exact hs
        · have h1 : (a.args.set Sj.2 s).getD i 0 = a.args.getD i 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij)]
          rw [h1]
          exact haS.2 i hi
      refine ⟨⟨f.1, a.args.set Sj.2 s⟩, (hmemT _).2 ⟨hall _ hset, rfl, hset⟩, ?_⟩
      intro vi hvi
      rw [List.mem_zipIdx_iff_getElem?] at hvi
      obtain ⟨hvi1, hvi2⟩ := List.getElem?_eq_some_iff.1 hvi
      by_cases hij : vi.2 = Sj.2
      · rw [if_pos hij]
        simp only [decide_eq_true_eq]
        rw [← hvi2]
        simp [hij]
      · rw [if_neg hij]
        simp only [decide_eq_true_eq]
        rw [← hvi2]
        simp only [List.getElem_set_ne (Ne.symm hij)]
        rw [List.getD_eq_getElem _ _ (by simpa using hvi1)]

theorem factOK_iff (h : List ℕ → ℕ) (pi : List (List ℕ)) (e : REx) (f : PF) :
    factOK h pi e f = true ↔
      ∀ w, List.Forall₂ (fun v c => v ∈ Sset h pi e.2 c) w f.2 → (⟨f.1, w⟩ : Atom) ∈ e.1 := by
  unfold factOK
  rw [closureOK_iff _ e f (by simp) (by
    intro S hS
    simp only [List.mem_map] at hS
    obtain ⟨c, -, rfl⟩ := hS
    simp [Sset])]
  simp only [List.forall₂_map_right_iff]

theorem all_factOK_iff (h : List ℕ → ℕ) (pi : List (List ℕ)) (e : REx) (Pi : List PF) :
    Pi.all (factOK h pi e) = true ↔ GoodH h pi e Pi := by
  simp only [List.all_eq_true, factOK_iff, GoodH]

/-! ### Lookups -/

theorem lookup_map (A : List (List ℕ)) (h : List ℕ → ℕ) {c : List ℕ} (hc : c ∈ A) :
    lookup (A.map (fun c => (c, h c))) c = h c := by
  induction A with
  | nil => simp at hc
  | cons a A ih =>
    by_cases hac : a = c
    · subst hac; simp [lookup]
    · have hc' : c ∈ A := by
        rcases List.mem_cons.1 hc with h' | h'
        · exact absurd h'.symm hac
        · exact h'
      have := ih hc'
      simp only [lookup, List.map_cons, List.find?_cons, List.find?_map] at this ⊢
      simpa [hac, Function.comp_def] using this

theorem goodH_congr {h h' : List ℕ → ℕ} {pi : List (List ℕ)} {ρ : REx} {Pi : List PF}
    (hh : ∀ f ∈ Pi, ∀ c ∈ f.2, h c = h' c) (hg : GoodH h pi ρ Pi) : GoodH h' pi ρ Pi := by
  intro f hf w hw
  apply hg f hf w
  rw [forall₂_iff_getElem'] at hw ⊢
  refine ⟨hw.1, fun i h1 h2 => ?_⟩
  have := hw.2 i h1 h2
  simp only [Sset] at this ⊢
  rwa [hh f hf _ (List.getElem_mem h2)]

theorem goodH_value {h : List ℕ → ℕ} {pi : List (List ℕ)} {ρ : REx} {Pi : List PF}
    (hg : GoodH h pi ρ Pi) {f : PF} (hf : f ∈ Pi) {c : List ℕ} (hc : c ∈ f.2) :
    ∃ a ∈ ρ.1, h c ∈ a.args := by
  refine ⟨⟨f.1, f.2.map h⟩, hg f hf _ ?_, List.mem_map_of_mem hc⟩
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  intro c _
  exact List.mem_cons_self

/-! ### Well-formedness -/

theorem wfB_iff (r : RInst) : wfB r = true ↔ (cook r).WellFormed := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
  unfold Instance.WellFormed CQ.Safe
  rw [List.nodup_iff_count_eq_one]
  simp only [cook, List.mem_toFinset, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, toEx]
  have hA : ∀ α, α ∈ (cook r).Atoms ↔ α ∈ allAtoms r := fun α => cook_atoms
  simp only [cook] at hA
  simp only [hA]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, h4, fun α hα β hβ hrel => ?_⟩
    rcases h5 α hα β hβ with h | h
    · simp only [beq_eq_false_iff_ne] at h; exact absurd hrel h
    · exact h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun α hα β hβ => ?_⟩
    by_cases hrel : α.rel = β.rel
    · exact Or.inr (h5 α hα β hβ hrel)
    · left; simpa using hrel

end Proof
