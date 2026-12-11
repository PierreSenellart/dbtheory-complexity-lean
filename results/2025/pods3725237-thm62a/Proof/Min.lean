import Spec

/-!
# Minimization to a single atom versus containment

The core of Theorem 6.2 of the paper (Claims E.1 and E.2), for the query

  δ() = x —K→ y ∧ x —A*→ x' ∧ ⋀ⱼ x' —Lⱼ→ y' ∧ y' —A*→ y,

stated for any concrete CRPQ `γ` whose semantics is that of `δ`: under the side conditions
of Proposition 6.1, `γ` is equivalent to a CRPQ with at most one atom iff every word of `K`
has a factor in `⋂ⱼ Lⱼ`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Min

open Problem

variable {n : ℕ}

theorem path_append (G : GraphDB n) :
    ∀ (u v : List ℕ) (a c : G.V), G.Path a (u ++ v) c ↔ ∃ b, G.Path a u b ∧ G.Path b v c
  | [], v, a, c => by simp [GraphDB.Path]
  | x :: u, v, a, c => by
    simp only [List.cons_append, GraphDB.Path]
    constructor
    · rintro ⟨t, he, hp⟩
      obtain ⟨b, h1, h2⟩ := (path_append G u v t c).mp hp
      exact ⟨b, ⟨t, he, h1⟩, h2⟩
    · rintro ⟨b, ⟨t, he, h1⟩, h2⟩
      exact ⟨t, he, (path_append G u v t c).mpr ⟨b, h1, h2⟩⟩

/-- `w` has a factor satisfying `P`. -/
def HasFactor (P : List ℕ → Prop) (w : List ℕ) : Prop := ∃ v, v <:+: w ∧ P v

theorem HasFactor.of_infix {P : List ℕ → Prop} {v w : List ℕ} (h : HasFactor P v)
    (hvw : v <:+: w) : HasFactor P w :=
  let ⟨x, hx, hP⟩ := h; ⟨x, hx.trans hvw, hP⟩

/-- The semantics of the query `δ` on a graph database. -/
def Q (G : GraphDB n) (K : List ℕ → Prop) {J : Type} (L : J → List ℕ → Prop) : Prop :=
  ∃ a a' b' b : G.V, (∃ w, K w ∧ G.Path a w b) ∧ (∃ w, G.Path a w a') ∧
    (∀ j, ∃ w, L j w ∧ G.Path a' w b') ∧ (∃ w, G.Path b' w b)

/-! ### Some graph databases -/

/-- The empty database. -/
def emptyDB (n : ℕ) : GraphDB n where
  V := Empty
  E _ _ _ := False
  label_lt _ _ _ h := h.elim

/-- The database with one node and no edge. -/
def unitDB (n : ℕ) : GraphDB n where
  V := Unit
  E _ _ _ := False
  label_lt _ _ _ h := h.elim

theorem unitDB_path : ∀ (w : List ℕ) (a b : (unitDB n).V), (unitDB n).Path a w b → w = []
  | [], _, _, _ => rfl
  | _ :: _, _, _, ⟨_, h, _⟩ => h.elim

/-- The simple path labelled by `w`. -/
def pathDB (w : List ℕ) (hw : ∀ c ∈ w, c < n) : GraphDB n where
  V := Fin (w.length + 1)
  E i c j := j.val = i.val + 1 ∧ ∃ h : i.val < w.length, w[i.val] = c
  label_lt := by
    rintro i c j ⟨-, h, rfl⟩
    exact hw _ (List.getElem_mem h)

theorem pathDB_path (w : List ℕ) (hw : ∀ c ∈ w, c < n) :
    ∀ (v : List ℕ) (i j : (pathDB w hw).V), (pathDB w hw).Path i v j →
      i.val + v.length = j.val ∧ v = (w.drop i.val).take v.length
  | [], i, j, h => by
    simp only [GraphDB.Path] at h
    subst h
    simp
  | c :: v, i, j, ⟨t, ⟨ht, hlt, hc⟩, hp⟩ => by
    obtain ⟨h1, h2⟩ := pathDB_path w hw v t j hp
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    rw [List.drop_eq_getElem_cons hlt, List.length_cons, List.take_succ_cons, hc, ← ht, ← h2]

theorem pathDB_full (w : List ℕ) (hw : ∀ c ∈ w, c < n) :
    ∀ k (hk : k ≤ w.length), (pathDB w hw).Path (⟨k, by omega⟩ : Fin (w.length + 1))
      (w.drop k) (⟨w.length, by omega⟩ : Fin (w.length + 1)) := by
  intro k hk
  induction h : w.length - k generalizing k with
  | zero =>
    have hk' : k = w.length := by omega
    subst hk'
    simp only [List.drop_length, GraphDB.Path]
    rfl
  | succ m ih =>
    have hlt : k < w.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    exact ⟨⟨k + 1, by omega⟩, ⟨rfl, hlt, rfl⟩, ih (k + 1) (by omega) (by omega)⟩

/-! ### The database of parallel paths -/

section Par

variable {ι : Type} [Finite ι] (wd : ι → List ℕ) (N : ℕ)

/-- The node at position `k` of branch `i`: the source for `k = 0`, the target at the end
of the branch, an inner node otherwise. -/
def rep (i : ι) (k : ℕ) : Bool ⊕ (ι × Fin N) :=
  if k = 0 then Sum.inl false
  else if k = (wd i).length then Sum.inl true
  else if h : k < N then Sum.inr (i, ⟨k, h⟩) else Sum.inl false

/-- Parallel paths labelled by the words `wd i`, from a common source to a common target. -/
def parDB (hw : ∀ i, ∀ c ∈ wd i, c < n) : GraphDB n where
  V := Bool ⊕ (ι × Fin N)
  E u c v := ∃ i k, ∃ hk : k < (wd i).length, rep wd N i k = u ∧ rep wd N i (k + 1) = v ∧
    (wd i)[k] = c
  label_lt := by
    rintro u c v ⟨i, k, hk, -, -, rfl⟩
    exact hw i _ (List.getElem_mem hk)

variable {wd N}

/-- A rank strictly increasing along edges. -/
def rank : Bool ⊕ (ι × Fin N) → ℕ
  | Sum.inl false => 0
  | Sum.inl true => N
  | Sum.inr (_, k) => k.val

variable (hN : ∀ i, (wd i).length < N) (hw : ∀ i, ∀ c ∈ wd i, c < n)
include hN

theorem rank_rep_le (i : ι) (k : ℕ) (hk : k < (wd i).length) : rank (rep wd N i k) ≤ k := by
  have := hN i
  unfold rep
  by_cases h1 : k = 0
  · simp [h1, rank]
  · have h2 : k ≠ (wd i).length := by omega
    have h3 : k < N := by omega
    simp [h1, h2, h3, rank]

theorem lt_rank_rep (i : ι) (k : ℕ) (hk : k < (wd i).length) : k < rank (rep wd N i (k + 1)) := by
  have := hN i
  unfold rep
  by_cases h2 : k + 1 = (wd i).length
  · rw [if_neg (by omega : k + 1 ≠ 0), if_pos h2]
    simp only [rank]
    omega
  · have h3 : k + 1 < N := by omega
    simp [h2, h3, rank]

theorem parDB_rank : ∀ (m : List ℕ) (u v : (parDB wd N hw).V), (parDB wd N hw).Path u m v →
    rank u + m.length ≤ rank v
  | [], u, v, h => by
    simp only [GraphDB.Path] at h
    subst h
    simp
  | c :: m, u, v, ⟨t, ⟨i, k, hk, hu, ht, _⟩, hp⟩ => by
    have h1 := parDB_rank m t v hp
    have h2 := rank_rep_le hN i k hk
    have h3 := lt_rank_rep hN i k hk
    rw [hu] at h2
    rw [ht] at h3
    simp only [List.length_cons]
    omega

theorem parDB_acyclic (m : List ℕ) (u : (parDB wd N hw).V) (h : (parDB wd N hw).Path u m u) :
    m = [] := by
  have := parDB_rank hN hw m u u h
  exact List.eq_nil_of_length_eq_zero (by omega)

omit hN in
theorem rep_ne_true (i : ι) (k : ℕ) (hk : k < (wd i).length) :
    rep wd N i k ≠ Sum.inl true := by
  unfold rep
  split_ifs <;> simp_all

theorem parDB_path : ∀ (m : List ℕ) (u v : (parDB wd N hw).V), (parDB wd N hw).Path u m v →
    m ≠ [] → ∃ i k, rep wd N i k = u ∧ k + m.length ≤ (wd i).length ∧
      m = ((wd i).drop k).take m.length
  | [], _, _, _, h => absurd rfl h
  | c :: m, u, v, ⟨t, ⟨i, k, hk, hu, ht, hc⟩, hp⟩, _ => by
    by_cases hm : m = []
    · subst hm
      refine ⟨i, k, hu, by simpa using hk, ?_⟩
      rw [List.drop_eq_getElem_cons hk, hc]
      simp
    · obtain ⟨i', k', ht', hk', hm'⟩ := parDB_path m t v hp hm
      have hpos : 0 < m.length := List.length_pos_of_ne_nil hm
      have hk'lt : k' < (wd i').length := by omega
      -- the node `t` is an inner node of both branches
      have key : i' = i ∧ k' = k + 1 := by
        have e : rep wd N i' k' = rep wd N i (k + 1) := ht'.trans ht.symm
        have hN1 := hN i
        have hN2 := hN i'
        have hr : rep wd N i (k + 1) = Sum.inl true ∨
            ∃ h : k + 1 < N, rep wd N i (k + 1) = Sum.inr (i, ⟨k + 1, h⟩) := by
          unfold rep
          by_cases h2 : k + 1 = (wd i).length
          · left
            rw [if_neg (by omega : k + 1 ≠ 0), if_pos h2]
          · right
            refine ⟨by omega, ?_⟩
            rw [if_neg (by omega : k + 1 ≠ 0), if_neg h2, dif_pos (by omega)]
        have hl : rep wd N i' k' = Sum.inl false ∨
            ∃ h : k' < N, rep wd N i' k' = Sum.inr (i', ⟨k', h⟩) := by
          unfold rep
          by_cases h0 : k' = 0
          · left
            rw [if_pos h0]
          · right
            refine ⟨by omega, ?_⟩
            rw [if_neg h0, if_neg (by omega), dif_pos (by omega)]
        rcases hl with hl | ⟨_, hl⟩ <;> rcases hr with hr | ⟨_, hr⟩ <;> rw [hl, hr] at e
        · simp at e
        · simp at e
        · simp at e
        · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at e
          exact e
      obtain ⟨rfl, rfl⟩ := key
      refine ⟨i', k, hu, by simp only [List.length_cons]; omega, ?_⟩
      rw [List.drop_eq_getElem_cons hk, List.length_cons, List.take_succ_cons, hc, ← hm']

omit hN in
theorem parDB_full (i : ι) (hne : wd i ≠ []) : ∀ k (hk : k ≤ (wd i).length), 0 < k →
    (parDB wd N hw).Path (rep wd N i k) ((wd i).drop k) (Sum.inl true) := by
  intro k hk _
  induction h : (wd i).length - k generalizing k with
  | zero =>
    have hk' : k = (wd i).length := by omega
    subst hk'
    simp only [List.drop_length, GraphDB.Path]
    unfold rep
    have : (wd i).length ≠ 0 := by simpa using hne
    simp [this]
    rfl
  | succ m ih =>
    have hlt : k < (wd i).length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    exact ⟨rep wd N i (k + 1), ⟨i, k, hlt, rfl, rfl, rfl⟩, ih (k + 1) (by omega) (by omega)
      (by omega)⟩

omit hN in
theorem parDB_full0 (i : ι) (hne : wd i ≠ []) :
    (parDB wd N hw).Path (Sum.inl false) (wd i) (Sum.inl true) := by
  obtain ⟨c, w, hcw⟩ := List.exists_cons_of_ne_nil hne
  have hlt : 0 < (wd i).length := by simp [hcw]
  have h0 : rep wd N i 0 = Sum.inl false := by simp [rep]
  have := parDB_full (N := N) hw i hne 1 (by omega) (by omega)
  rw [hcw] at this ⊢
  refine ⟨rep wd N i 1, ⟨i, 0, hlt, h0, rfl, ?_⟩, ?_⟩
  · simp [hcw]
  · simpa using this

end Par

/-! ### Satisfaction of queries with at most one atom -/

theorem sat_nil (G : GraphDB n) (u : List G.V) :
    CRPQ.Satisfies G ⟨[], []⟩ u ↔ u = [] := by
  constructor
  · rintro ⟨f, h, -⟩
    exact (List.forall₂_nil_left_iff.mp h)
  · rintro rfl
    exact ⟨fun _ => none, List.Forall₂.nil, by simp⟩

theorem sat_single (x y : ℕ) (M : NFA) (G : GraphDB n) (u : List G.V) :
    CRPQ.Satisfies G ⟨[], [⟨x, M, y⟩]⟩ u ↔
      u = [] ∧ ∃ a b : G.V, (x = y → a = b) ∧ ∃ w, M.Accepts w ∧ G.Path a w b := by
  constructor
  · rintro ⟨f, h, hat⟩
    obtain ⟨a, b, ha, hb, w, hw, hp⟩ := hat ⟨x, M, y⟩ (by simp)
    refine ⟨List.forall₂_nil_left_iff.mp h, a, b, fun hxy => ?_, w, hw, hp⟩
    simp only at ha hb
    rw [hxy] at ha
    exact Option.some_injective _ (ha.symm.trans hb)
  · rintro ⟨rfl, a, b, hab, w, hw, hp⟩
    refine ⟨fun v => if v = x then some a else if v = y then some b else none,
      List.Forall₂.nil, ?_⟩
    intro at_ hat
    simp only [List.mem_singleton] at hat
    subst hat
    refine ⟨a, b, by simp, ?_, w, hw, hp⟩
    by_cases hxy : y = x
    · simp [hxy, hab hxy.symm]
    · simp [hxy]

/-! ### The main equivalence -/

theorem isYes_iff {J : Type} [Finite J] (γ : CRPQ) (hγ : γ.WellFormed n)
    (hout : γ.outputs = []) (MK : NFA) (hMK : MK.WellFormed n) (L : J → List ℕ → Prop)
    (hsat : ∀ (G : GraphDB n) (u : List G.V), γ.Satisfies G u ↔ u = [] ∧ Q G MK.Accepts L)
    (hK0 : ¬ MK.Accepts []) (hKne : ∃ w, MK.Accepts w) (hL0 : ∀ j, ¬ L j [])
    (hL2 : ∀ i, ∃ v, L i v ∧ (∀ c ∈ v, c < n) ∧ ¬ HasFactor (fun x => ∀ j, L j x) v) :
    IsYes ⟨n, γ, 1⟩ ↔ ∀ w, MK.Accepts w → HasFactor (fun x => ∀ j, L j x) w := by
  have hKl : ∀ w, MK.Accepts w → ∀ c ∈ w, c < n := by
    rintro w ⟨p, -, q, -, hr⟩
    exact Spec.run_letters hMK w p q hr
  constructor
  · rintro ⟨-, ζ, hζwf, hk, ⟨hlen, h1⟩, ⟨-, h2⟩⟩
    have hζout : ζ.outputs = [] := by
      rw [hout] at hlen
      exact List.eq_nil_of_length_eq_zero hlen.symm
    have hE : ∀ G : GraphDB n, Q G MK.Accepts L ↔ ζ.Satisfies G [] := by
      intro G
      exact ⟨fun h => h1 G [] ((hsat G []).mpr ⟨rfl, h⟩), fun h => ((hsat G []).mp (h2 G [] h)).2⟩
    obtain ⟨ζo, ζa⟩ := ζ
    simp only at hζout
    subst hζout
    -- the atoms of ζ
    match ζa, hk, hζwf, hE with
    | [], _, _, hE =>
      exfalso
      obtain ⟨a, -⟩ := (hE (emptyDB n)).mpr ((sat_nil _ _).mpr rfl)
      exact a.elim
    | [⟨x, M, y⟩], _, hζwf, hE =>
      have hM : M.WellFormed n := hζwf ⟨x, M, y⟩ (by simp)
      have hMl : ∀ w, M.Accepts w → ∀ c ∈ w, c < n := by
        rintro w ⟨p, -, q, -, hr⟩
        exact Spec.run_letters hM w p q hr
      have hE' : ∀ G : GraphDB n, Q G MK.Accepts L ↔
          ∃ a b : G.V, (x = y → a = b) ∧ ∃ w, M.Accepts w ∧ G.Path a w b := by
        intro G
        rw [hE G, sat_single]
        simp
      choose v hvL hvl hvf using hL2
      -- the database of parallel paths for a word of K
      have hpar : ∀ w, MK.Accepts w → ∃ (N : ℕ) (hN : ∀ i, ((Option.elim · w v) i).length < N)
          (hw : ∀ i, ∀ c ∈ (Option.elim · w v) i, c < n),
          Q (parDB (Option.elim · w v) N hw) MK.Accepts L := by
        intro w hw
        obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Option J => ((Option.elim · w v) i).length
        have hwl : ∀ i, ∀ c ∈ (Option.elim · w v) i, c < n := by
          rintro (_ | j)
          · exact hKl w hw
          · exact hvl j
        have hne : ∀ i, (Option.elim · w v) i ≠ [] := by
          rintro (_ | j) hc
          · simp only [Option.elim] at hc
            exact hK0 (hc ▸ hw)
          · simp only [Option.elim] at hc
            exact hL0 j (hc ▸ hvL j)
        refine ⟨_ + 1, fun i => Nat.lt_succ_of_le (hi₀ i), hwl, ?_⟩
        refine ⟨Sum.inl false, Sum.inl false, Sum.inl true, Sum.inl true,
          ⟨w, hw, parDB_full0 hwl none (hne none)⟩, ⟨[], rfl⟩,
          fun j => ⟨v j, hvL j, parDB_full0 hwl (some j) (hne (some j))⟩, ⟨[], rfl⟩⟩
      obtain ⟨w₀, hw₀⟩ := hKne
      by_cases hxy : x = y
      · exfalso
        obtain ⟨N, hN, hwl, hQ⟩ := hpar w₀ hw₀
        obtain ⟨a, b, hab, m, hm, hp⟩ := (hE' _).mp hQ
        rw [← hab hxy] at hp
        have hm0 := parDB_acyclic hN hwl m a hp
        subst hm0
        obtain ⟨a, -, -, b, ⟨w, hw, hp⟩, -⟩ :=
          (hE' (unitDB n)).mpr ⟨(), (), fun _ => rfl, [], hm, rfl⟩
        rw [unitDB_path w a b hp] at hw
        exact hK0 hw
      · -- every word of `M` has a factor in all the `Lⱼ`
        have h3 : ∀ m, M.Accepts m → HasFactor (fun x => ∀ j, L j x) m := by
          intro m hm
          obtain ⟨a, a', b', b, -, -, hL, -⟩ := (hE' (pathDB m (hMl m hm))).mpr
            ⟨⟨0, by omega⟩, ⟨m.length, by omega⟩, fun h => absurd h hxy, m, hm,
              by simpa using pathDB_full m (hMl m hm) 0 (by omega)⟩
          refine ⟨(m.drop a'.val).take (b'.val - a'.val),
            (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix, fun j => ?_⟩
          obtain ⟨wj, hwj, hpj⟩ := hL j
          obtain ⟨e1, e2⟩ := pathDB_path m (hMl m hm) wj a' b' hpj
          have : wj.length = b'.val - a'.val := by omega
          rw [this] at e2
          rw [← e2]
          exact hwj
        intro w hw
        obtain ⟨N, hN, hwl, hQ⟩ := hpar w hw
        obtain ⟨a, b, -, m, hm, hp⟩ := (hE' _).mp hQ
        by_cases hm0 : m = []
        · subst hm0
          obtain ⟨x0, hx0, hL⟩ := h3 [] hm
          rw [List.infix_nil.mp hx0] at hL
          exact ⟨[], List.nil_infix, hL⟩
        · obtain ⟨i, k, -, hk, hmk⟩ := parDB_path hN hwl m a b hp hm0
          have hinf : m <:+: (Option.elim · w v) i := by
            rw [hmk]
            exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
          rcases i with _ | j
          · exact (h3 m hm).of_infix hinf
          · exact absurd ((h3 m hm).of_infix hinf) (hvf j)
  · intro hcont
    refine ⟨hγ, ⟨[], [⟨0, MK, 1⟩]⟩, ?_, by simp [CRPQ.numAtoms], ?_, ?_⟩
    · intro at_ hat
      simp only [List.mem_singleton] at hat
      subst hat
      exact hMK
    · refine ⟨by simp [hout], fun G u hu => ?_⟩
      obtain ⟨rfl, a, -, -, b, hK, -⟩ := (hsat G u).mp hu
      exact (sat_single _ _ _ G []).mpr ⟨rfl, a, b, by simp, hK⟩
    · refine ⟨by simp [hout], fun G u hu => ?_⟩
      obtain ⟨rfl, a, b, -, w, hw, hp⟩ := (sat_single _ _ _ G u).mp hu
      refine (hsat G []).mpr ⟨rfl, ?_⟩
      obtain ⟨f, ⟨s, t, rfl⟩, hf⟩ := hcont w hw
      obtain ⟨a', hs, hrest⟩ := (path_append G s (f ++ t) a b).mp (by simpa using hp)
      obtain ⟨b', hf', ht⟩ := (path_append G f t a' b).mp hrest
      exact ⟨a, a', b', b, ⟨_, hw, hp⟩, ⟨s, hs⟩, fun j => ⟨f, hf j, hf'⟩, ⟨t, ht⟩⟩

end Min
