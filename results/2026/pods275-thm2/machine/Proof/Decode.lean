import Proof.Atoms

/-!
# Decoding: a slice without violations gives a finite model
-/

open Problem Cslib.Logic.FO

namespace Red

open Classical

theorem realize_foldr_ex {M : Type*} (I : ℕ → List M → Prop) (ψ : RawFormula) :
    ∀ (l : List ℕ) (v : ℕ → M), (l.foldr (fun i φ => RawFormula.ex i φ) ψ).Realize I v ↔
      ∃ w : ℕ → M, (∀ k, k ∉ l → w k = v k) ∧ ψ.Realize I w
  | [], v => by
    simp only [List.foldr_nil, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · intro h; exact ⟨v, fun _ => rfl, h⟩
    · rintro ⟨w, hw, h⟩
      have : w = v := funext hw
      rwa [this] at h
  | i :: l, v => by
    simp only [List.foldr_cons, RawFormula.realize_ex, realize_foldr_ex I ψ l, List.mem_cons,
      not_or]
    constructor
    · rintro ⟨m, w, hw, h⟩
      refine ⟨w, fun k hk => ?_, h⟩
      rw [hw k hk.2, Function.update_of_ne hk.1]
    · rintro ⟨w, hw, h⟩
      refine ⟨w i, w, fun k hk => ?_, h⟩
      by_cases e : k = i
      · subst e; simp
      · rw [Function.update_of_ne e]; exact hw k ⟨e, hk⟩

theorem realize_clo {M : Type*} (I : ℕ → List M → Prop) (ψ : RawFormula) (v : ℕ → M) :
    (clo ψ).Realize I v ↔ ∃ w : ℕ → M, ψ.Realize I w := by
  unfold clo
  rw [realize_foldr_ex]
  constructor
  · rintro ⟨w, -, h⟩; exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    refine ⟨fun k => if k < ψ.varBound then w k else v k, fun k hk => ?_, ?_⟩
    · rw [List.mem_range] at hk; simp [hk]
    · refine (RawFormula.realize_congr_var ψ fun k hk => ?_).2 h
      simp [hk]

variable {D : Str} {U : D.Dom → Prop} (z0 : {a // U a})

theorem nb0 {P : CQ} {K : ℕ} (hb : ¬ Bad D U (.p0 P K) z0) (hK : 0 < K)
    (hs : Scoped P K) (σ : ℕ → {a // U a}) (h0 : σ 0 = z0) :
    ¬ ∀ a ∈ P, a.Holds D (fun x => (σ x).1) := by
  intro hP
  apply hb
  exact ⟨fun i => σ i, ⟨hK, h0⟩, fun a ha =>
    (holds_ext_iff (hs a ha) fun i h => rfl).2 (hP a ha)⟩

theorem nb1 {P : CQ} {X : Atom} {K : ℕ} (hb : ¬ Bad D U (.p1 P X K) z0) (hK : 0 < K)
    (hs : Scoped (P ++ [X]) K) (σ : ℕ → {a // U a}) (h0 : σ 0 = z0)
    (hP : ∀ a ∈ P, a.Holds D (fun x => (σ x).1)) : X.Holds D (fun x => (σ x).1) := by
  by_contra hX
  apply hb
  refine ⟨fun i => σ i, ⟨hK, h0⟩, fun a ha => ?_, ?_⟩
  · exact (holds_ext_iff (hs a (List.mem_append.2 (Or.inl ha))) fun i h => rfl).2 (hP a ha)
  · intro hX'
    exact hX ((holds_ext_iff (hs X (by simp)) fun i h => rfl).1 hX')

theorem nb2 {P : CQ} {X Y : Atom} {K : ℕ} (hb : ¬ Bad D U (.p2 P X Y K) z0) (hK : 0 < K)
    (hs : Scoped (P ++ [X, Y]) K) (σ : ℕ → {a // U a}) (h0 : σ 0 = z0)
    (hP : ∀ a ∈ P, a.Holds D (fun x => (σ x).1)) :
    X.Holds D (fun x => (σ x).1) ∨ Y.Holds D (fun x => (σ x).1) := by
  by_contra hXY
  rw [not_or] at hXY
  apply hb
  refine ⟨fun i => σ i, ⟨hK, h0⟩, fun a ha => ?_, ?_, ?_⟩
  · exact (holds_ext_iff (hs a (List.mem_append.2 (Or.inl ha))) fun i h => rfl).2 (hP a ha)
  · intro hX'
    exact hXY.1 ((holds_ext_iff (hs X (by simp)) fun i h => rfl).1 hX')
  · intro hY'
    exact hXY.2 ((holds_ext_iff (hs Y (by simp)) fun i h => rfl).1 hY')

theorem nbdeg {s n : ℕ} (hb : ¬ Bad D U (.deg s n) z0) (hn : 0 < n)
    (h : Fin n → {a // U a}) (h0 : h ⟨0, hn⟩ = z0) :
    ∃ u : {a // U a}, D.rel s (List.ofFn (fun i => (h i).1) ++ [u.1]) ∧
      ∀ u' : {a // U a}, D.rel s (List.ofFn (fun i => (h i).1) ++ [u'.1]) → u' = u := by
  have h1 : degCount D U s n h = 1 := by
    by_contra hne
    exact hb ⟨h, ⟨hn, h0⟩, hne⟩
  unfold degCount at h1
  rw [Nat.card_eq_one_iff_unique] at h1
  obtain ⟨hsub, ⟨u⟩⟩ := h1
  exact ⟨u.1, u.2, fun u' hu' => congrArg Subtype.val (Subsingleton.elim ⟨u', hu'⟩ u)⟩

/-- The decoded interpretation of the source relation symbols. -/
def Idec (r : ℕ) (l : List {a // U a}) : Prop :=
  D.rel (nP r l.length) (z0.1 :: l.map Subtype.val)

theorem update_val {σ : ℕ → {a // U a}} {k : ℕ} {m : {a // U a}} :
    (fun x => (Function.update σ k m x).1) = Function.update (fun x => (σ x).1) k m.1 := by
  funext x
  by_cases h : x = k
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem decode_claim (N : ℕ) (hE : ∀ a b : {a // U a}, D.rel nE [z0.1, a.1, b.1] ↔ a = b) :
    ∀ θ : RawFormula, θ.varBound ≤ N → (∀ p ∈ pieces N θ, ¬ Bad D U p z0) →
      ∀ σ : ℕ → {a // U a}, σ 0 = z0 →
        ((atT N θ.toNat).Holds D (fun x => (σ x).1) ↔
          θ.Realize (Idec z0) (fun k => σ (k + 1))) := by
  intro θ
  induction θ with
  | falsum =>
    intro hθ hnb σ h0
    have hp := own_scoped _ hθ
    simp only [own, List.mem_singleton, forall_eq, PScoped] at hp
    have hb := hnb (.p0 [atT N 0] (N + 1)) (by simp [pieces, own])
    simp only [RawFormula.realize_falsum, iff_false]
    intro h
    exact nb0 z0 hb (by omega) hp σ h0 (by simpa [RawFormula.toNat] using h)
  | equal i j =>
    intro hθ hnb σ h0
    have hp := own_scoped _ hθ
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PScoped] at hp
    have hb1 := hnb (.p1 [atT N (RawFormula.equal i j).toNat] (atE i j) (N + 1))
      (by simp [pieces, own])
    have hb2 := hnb (.p1 [atE i j] (atT N (RawFormula.equal i j).toNat) (N + 1))
      (by simp [pieces, own])
    simp only [RawFormula.realize_equal]
    have e : (atE i j).Holds D (fun x => (σ x).1) ↔ σ (i + 1) = σ (j + 1) := by
      rw [holds_atE, h0]; exact hE _ _
    constructor
    · intro hT
      exact e.1 (nb1 z0 hb1 (by omega) hp.1 σ h0 (by simpa using hT))
    · intro hv
      exact nb1 z0 hb2 (by omega) hp.2 σ h0 (by simpa using e.2 hv)
  | rel r args =>
    intro hθ hnb σ h0
    have hp := own_scoped _ hθ
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PScoped] at hp
    have hb1 := hnb (.p1 [atT N (RawFormula.rel r args).toNat] (atP r args) (N + 1))
      (by simp [pieces, own])
    have hb2 := hnb (.p1 [atP r args] (atT N (RawFormula.rel r args).toNat) (N + 1))
      (by simp [pieces, own])
    have e : (atP r args).Holds D (fun x => (σ x).1) ↔
        (RawFormula.rel r args).Realize (Idec z0) (fun k => σ (k + 1)) := by
      rw [holds_atP, RawFormula.realize_rel, Idec, h0]
      simp [List.map_map, Function.comp_def]
    constructor
    · intro hT
      exact e.1 (nb1 z0 hb1 (by omega) hp.1 σ h0 (by simpa using hT))
    · intro hv
      exact nb1 z0 hb2 (by omega) hp.2 σ h0 (by simpa using e.2 hv)
  | imp φ χ ih1 ih2 =>
    intro hθ hnb σ h0
    have hθ' := hθ
    simp only [RawFormula.varBound] at hθ'
    have hp := own_scoped _ hθ
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PScoped] at hp
    have hb1 := hnb (.p1 [atT N (RawFormula.imp φ χ).toNat, atT N φ.toNat] (atT N χ.toNat)
      (N + 1)) (by simp [pieces, own])
    have hb2 := hnb (.p1 [atT N χ.toNat] (atT N (RawFormula.imp φ χ).toNat) (N + 1))
      (by simp [pieces, own])
    have hb3 := hnb (.p2 [] (atT N (RawFormula.imp φ χ).toNat) (atT N φ.toNat) (N + 1))
      (by simp [pieces, own])
    have i1 := ih1 (by omega) (fun p hp => hnb p (by simp [pieces, hp])) σ h0
    have i2 := ih2 (by omega) (fun p hp => hnb p (by simp [pieces, hp])) σ h0
    simp only [RawFormula.realize_imp, ← i1, ← i2]
    constructor
    · intro hT hT1
      exact nb1 z0 hb1 (by omega) hp.1 σ h0 (by simp [hT, hT1])
    · intro himp
      rcases nb2 z0 hb3 (by omega) hp.2.2 σ h0 (by simp) with h | h
      · exact h
      · exact nb1 z0 hb2 (by omega) hp.2.1 σ h0 (by simpa using himp h)
  | all i φ ih =>
    intro hθ hnb σ h0
    have hθ' := hθ
    simp only [RawFormula.varBound] at hθ'
    have hp := own_scoped _ hθ
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PScoped] at hp
    have hb1 := hnb (.p1 [atT N (RawFormula.all i φ).toNat] (atTSub N φ.toNat i) (N + 2))
      (by simp [pieces, own])
    have hb2 := hnb (.p1 [atS N (RawFormula.all i φ).toNat, atTSub N φ.toNat i]
      (atT N (RawFormula.all i φ).toNat) (N + 2)) (by simp [pieces, own])
    have hb3 := hnb (.deg (nS (RawFormula.all i φ).toNat) (N + 1)) (by simp [pieces, own])
    have ih' := fun σ h0 => ih (by omega) (fun p hp => hnb p (by simp [pieces, hp])) σ h0
    set c := (RawFormula.all i φ).toNat
    -- moving `y`
    have hTy : ∀ m : {a // U a}, (atT N c).Holds D (fun x => (Function.update σ (N + 1) m x).1)
        ↔ (atT N c).Holds D (fun x => (σ x).1) := by
      intro m
      rw [holds_atT, holds_atT, range_map_congr]
      intro k hk
      rw [Function.update_of_ne (by omega)]
    have hsub : ∀ m : {a // U a},
        (atTSub N φ.toNat i).Holds D (fun x => (Function.update σ (N + 1) m x).1) ↔
          (atT N φ.toNat).Holds D (fun x => (Function.update σ (i + 1) m x).1) := by
      intro m
      rw [holds_atTSub, holds_atT, range_map_congr]
      intro k hk
      by_cases e : k = i + 1
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne (by omega),
          Function.update_of_ne e]
    have hv : ∀ m : {a // U a}, (fun k => Function.update σ (i + 1) m (k + 1)) =
        Function.update (fun k => σ (k + 1)) i m := by
      intro m
      funext k
      by_cases e : k = i
      · subst e; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne e]
    have h0' : ∀ m : {a // U a}, Function.update σ (i + 1) m 0 = z0 := by
      intro m; rw [Function.update_of_ne (by omega)]; exact h0
    have h0'' : ∀ m : {a // U a}, Function.update σ (N + 1) m 0 = z0 := by
      intro m; rw [Function.update_of_ne (by omega)]; exact h0
    simp only [RawFormula.realize_all]
    constructor
    · intro hT m
      have := nb1 z0 hb1 (by omega) hp.1 (Function.update σ (N + 1) m) (h0'' m)
        (by simpa [hTy m] using hT)
      rw [hsub m] at this
      rw [← hv m]
      exact (ih' _ (h0' m)).1 this
    · intro hall
      by_contra hT
      obtain ⟨b, hb, -⟩ := nbdeg z0 hb3 (by omega) (fun k => σ k) h0
      have hS : (atS N c).Holds D (fun x => (Function.update σ (N + 1) b x).1) := by
        rw [holds_atS]
        have e1 : (List.range (N + 1)).map (fun x => (Function.update σ (N + 1) b x).1) =
            List.ofFn (fun k : Fin (N + 1) => (σ k).1) := by
          rw [map_range_eq_ofFn]
          congr 1; funext k
          rw [Function.update_of_ne (by omega)]
        rw [e1]
        simpa using hb
      have hn : ¬ (atTSub N φ.toNat i).Holds D (fun x => (Function.update σ (N + 1) b x).1) := by
        intro hsb
        exact hT ((hTy b).1 (nb1 z0 hb2 (by omega) hp.2.1 _ (h0'' b) (by simp [hS, hsb])))
      rw [hsub b] at hn
      have := hall b
      rw [← hv b] at this
      exact hn ((ih' _ (h0' b)).2 this)

theorem decode (ψ : RawFormula) (H : ∀ p ∈ allPieces ψ, ¬ Bad D U p z0) : ψ.FinSat := by
  have hgoal := H (.p1 [] (atT (NN ψ) (clo ψ).toNat) (NN ψ + 1)) (by simp [allPieces])
  have hEr := H (.p1 [] atErefl 2) (by simp [allPieces])
  have hEd := H (.deg nE 2) (by simp [allPieces])
  have hE : ∀ a b : {a // U a}, D.rel nE [z0.1, a.1, b.1] ↔ a = b := by
    intro a b
    have href : ∀ a : {a // U a}, D.rel nE [z0.1, a.1, a.1] := by
      intro a
      have := nb1 z0 hEr (by omega) (by
          refine scoped_append.2 ⟨scoped_nil _, scoped_cons.2 ⟨?_, scoped_nil _⟩⟩
          intro t ht
          simp only [atErefl, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩)
        (fun k => if k = 0 then z0 else a) (by simp) (by simp)
      rw [holds_atErefl] at this
      simpa using this
    obtain ⟨u, -, hu⟩ := nbdeg z0 hEd (by omega) ![z0, a] rfl
    have ha := hu a (by simpa using href a)
    constructor
    · intro hb
      have := hu b (by simpa using hb)
      rw [this, ha]
    · rintro rfl; exact href a
  have hclaim := decode_claim z0 (NN ψ) hE (clo ψ) le_rfl
    (fun p hp => H p (by simp [allPieces, hp])) (fun _ => z0) rfl
  have hT := nb1 z0 hgoal (by omega) (scoped_append.2 ⟨scoped_nil _,
    scoped_cons.2 ⟨atT_scoped le_rfl, scoped_nil _⟩⟩) (fun _ => z0) rfl (by simp)
  have := (realize_clo _ _ _).1 (hclaim.1 hT)
  obtain ⟨w, hw⟩ := this
  exact ⟨{a // U a}, inferInstance, ⟨z0⟩, Idec z0, w, hw⟩

end Red
