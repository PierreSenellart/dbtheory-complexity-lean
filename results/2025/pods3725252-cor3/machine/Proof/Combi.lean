import Proof.Defs

/-!
# Combinatorics of the reduction (Lemmas 1–3 of the paper)

Throughout, `Vs` is a duplicate-free list of variables and the block of a symbol `s` is the
variable `s / 4`. A common subsequence of `S0 Vs` and of the clause strings decomposes into its
blocks `blk X y`.
-/

open Cslib.Logic.PL

namespace MCSRed

/-! ### Basic facts about symbols -/

theorem mem_pr {s y : ℕ} : s ∈ pr y ↔ s = 4 * y ∨ s = 4 * y + 2 := by simp [pr]

theorem div_of_mem_pr {s y : ℕ} (h : s ∈ pr y) : s / 4 = y := by
  rcases mem_pr.1 h with rfl | rfl <;> omega

theorem div_mem_of_mem_flatMap {s : ℕ} {l : List ℕ} (h : s ∈ l.flatMap pr) : s / 4 ∈ l := by
  obtain ⟨y, hy, hs⟩ := List.mem_flatMap.1 h
  rwa [div_of_mem_pr hs]

theorem lit_cases (c : Clause ℕ) (y : ℕ) :
    lit c y = [] ∨ lit c y = [4 * y] ∨ lit c y = [4 * y + 2] := by
  unfold lit; split_ifs <;> simp

theorem length_lit_le (c : Clause ℕ) (y : ℕ) : (lit c y).length ≤ 1 := by
  rcases lit_cases c y with h | h | h <;> rw [h] <;> simp

theorem lit_eq_nil {c : Clause ℕ} {y : ℕ} (h1 : (y, true) ∉ c) (h2 : (y, false) ∉ c) :
    lit c y = [] := by
  simp [lit, h1, h2]

theorem lit_eq_P {c : Clause ℕ} {y : ℕ} : lit c y = [4 * y] ↔ (y, true) ∈ c := by
  unfold lit; split_ifs <;> simp_all

theorem lit_eq_N {c : Clause ℕ} {y : ℕ} :
    lit c y = [4 * y + 2] ↔ (y, true) ∉ c ∧ (y, false) ∈ c := by
  unfold lit; split_ifs <;> simp_all

theorem length_pr (y : ℕ) : (pr y).length = 2 := rfl

theorem pr_ne_nil (y : ℕ) : pr y ≠ [] := by simp [pr]

theorem length_S0 : ∀ Vs : List ℕ, (S0 Vs).length = 2 * Vs.length
  | [] => rfl
  | a :: l => by
    have := length_S0 l
    simp only [S0, List.flatMap_cons, List.length_append, length_pr, List.length_cons] at *
    omega

theorem even_of_mem_pr {s y : ℕ} (h : s ∈ pr y) : s % 2 = 0 := by
  rcases mem_pr.1 h with rfl | rfl <;> omega

theorem even_of_mem_S0 {s : ℕ} {Vs : List ℕ} (h : s ∈ S0 Vs) : s % 2 = 0 := by
  obtain ⟨y, _, hs⟩ := List.mem_flatMap.1 h
  exact even_of_mem_pr hs

theorem even_of_mem_R {s : ℕ} {Vs : List ℕ} (h : s ∈ R Vs) : s % 2 = 0 := by
  obtain ⟨y, _, hs⟩ := List.mem_flatMap.1 h
  exact even_of_mem_pr hs

theorem even_of_mem_lit {s : ℕ} {c : Clause ℕ} {y : ℕ} (h : s ∈ lit c y) : s % 2 = 0 := by
  rcases lit_cases c y with h' | h' | h' <;> rw [h'] at h <;> simp at h <;> omega

theorem even_of_mem_clauseStr {s : ℕ} {Vs : List ℕ} {c : Clause ℕ} (h : s ∈ clauseStr Vs c) :
    s % 2 = 0 := by
  unfold clauseStr at h
  rcases List.mem_append.1 h with h | h
  · exact even_of_mem_lit h
  · obtain ⟨y, _, hs⟩ := List.mem_flatMap.1 h
    rcases List.mem_append.1 hs with hs | hs
    · exact even_of_mem_R hs
    · exact even_of_mem_lit hs

/-! ### Generic sublist lemmas -/

theorem sublist_of_cons_sublist_append {x : ℕ} {W T : List ℕ} :
    ∀ {U : List ℕ}, x ∉ U → (x :: W).Sublist (U ++ T) → (x :: W).Sublist T
  | [], _, h => h
  | u :: U, hx, h => by
    rw [List.cons_append, List.sublist_cons_iff] at h
    rcases h with h | ⟨r, hr, _⟩
    · exact sublist_of_cons_sublist_append (fun h' => hx (List.mem_cons_of_mem _ h')) h
    · exact absurd (List.mem_cons.2 (Or.inl (List.cons.inj hr).1)) hx

theorem sublist_of_sublist_cons_of_not_mem {a : ℕ} {X T : List ℕ} (ha : a ∉ X)
    (h : X.Sublist (a :: T)) : X.Sublist T := by
  rcases List.sublist_cons_iff.1 h with h | ⟨r, rfl, _⟩
  · exact h
  · exact absurd (List.mem_cons_self) ha

theorem flatMap_sublist_flatMap {α : Type} {f g : α → List ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).Sublist (g a)) → (l.flatMap f).Sublist (l.flatMap g)
  | [], _ => List.Sublist.slnil
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append
      (flatMap_sublist_flatMap fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- A list of at most `|l₂|` words, each a subsequence of `T`, is a subsequence of `T^{|l₂|}`. -/
theorem flatMap_sublist_rep {α β : Type} {f : α → List ℕ} {T : List ℕ} :
    ∀ {l₁ : List α} {l₂ : List β}, (∀ a ∈ l₁, (f a).Sublist T) → l₁.length ≤ l₂.length →
      (l₁.flatMap f).Sublist (l₂.flatMap fun _ => T)
  | [], _, _, _ => List.nil_sublist _
  | _ :: _, [], _, h => by simp at h
  | a :: l₁, _ :: l₂, hf, hl => by
    simp only [List.flatMap_cons]
    exact (hf a List.mem_cons_self).append
      (flatMap_sublist_rep (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (by simpa using hl))

theorem flatMap_ite_eq {k : ℕ → List ℕ} {y : ℕ} :
    ∀ {Vs : List ℕ}, Vs.Nodup → y ∈ Vs →
      Vs.flatMap (fun y' => if y' = y then k y' else []) = k y
  | [], _, h => by simp at h
  | a :: l, hnd, hy => by
    rw [List.flatMap_cons]
    rw [List.nodup_cons] at hnd
    by_cases ha : a = y
    · subst ha
      rw [if_pos rfl, List.flatMap_eq_nil_iff.2, List.append_nil]
      intro b hb
      rw [if_neg]
      exact fun h => hnd.1 (by rw [← h]; exact hb)
    · rw [if_neg ha, List.nil_append]
      exact flatMap_ite_eq hnd.2 ((List.mem_cons.1 hy).resolve_left (Ne.symm ha))

/-! ### Blocks -/

/-- The symbols of `X` belonging to the block of variable `y`. -/
def blk (X : List ℕ) (y : ℕ) : List ℕ := X.filter (fun s => s / 4 = y)

theorem blk_flatMap {Vs : List ℕ} (hnd : Vs.Nodup) {h : ℕ → List ℕ}
    (hh : ∀ y ∈ Vs, ∀ s ∈ h y, s / 4 = y) {y : ℕ} (hy : y ∈ Vs) :
    blk (Vs.flatMap h) y = h y := by
  unfold blk
  rw [List.filter_flatMap]
  rw [List.flatMap_congr (g := fun y' => if y' = y then h y' else []) ?_]
  · exact flatMap_ite_eq hnd hy
  intro y' hy'
  split_ifs with hyy
  · subst hyy
    exact List.filter_eq_self.2 fun s hs => by simpa using hh y' hy' s hs
  · exact List.filter_eq_nil_iff.2 fun s hs => by simpa [hh y' hy' s hs] using hyy

/-- A subsequence of `S0 Vs` is the concatenation of its blocks, each a subsequence of the
corresponding pair. -/
theorem decomp : ∀ {Vs : List ℕ}, Vs.Nodup → ∀ {X : List ℕ}, X.Sublist (S0 Vs) →
    X = Vs.flatMap (blk X) ∧ ∀ y, (blk X y).Sublist (pr y)
  | [], _, X, hX => by
    simp only [S0, List.flatMap_nil, List.sublist_nil] at hX
    subst hX
    exact ⟨rfl, fun y => by simp [blk]⟩
  | y :: rest, hnd, X, hX => by
    rw [List.nodup_cons] at hnd
    simp only [S0, List.flatMap_cons] at hX
    obtain ⟨A, B, rfl, hA, hB⟩ := List.sublist_append_iff.1 hX
    obtain ⟨ihB, ihB'⟩ := decomp hnd.2 (X := B) hB
    have hAy : ∀ s ∈ A, s / 4 = y := fun s hs => div_of_mem_pr (hA.subset hs)
    have hBy : ∀ s ∈ B, s / 4 ∈ rest := fun s hs => div_mem_of_mem_flatMap (hB.subset hs)
    have hblkA : ∀ y', blk A y' = if y' = y then A else [] := by
      intro y'
      split_ifs with h
      · subst h; exact List.filter_eq_self.2 fun s hs => by simpa using hAy s hs
      · exact List.filter_eq_nil_iff.2 fun s hs => by simpa [hAy s hs] using Ne.symm h
    have hblkB : blk B y = [] :=
      List.filter_eq_nil_iff.2 fun s hs => by
        simp only [decide_eq_true_eq]
        intro h; exact hnd.1 (h ▸ hBy s hs)
    have happ : ∀ y', blk (A ++ B) y' = blk A y' ++ blk B y' := fun y' => List.filter_append ..
    refine ⟨?_, fun y' => ?_⟩
    · rw [List.flatMap_cons, happ, hblkA, if_pos rfl, hblkB, List.append_nil]
      congr 1
      rw [List.flatMap_congr (g := blk B) (fun y' hy' => ?_), ← ihB]
      rw [happ, hblkA, if_neg (show y' ≠ y from fun h => hnd.1 (h ▸ hy')), List.nil_append]
    · rw [happ, hblkA]
      split_ifs with h
      · subst h; rw [hblkB, List.append_nil]; exact hA
      · rw [List.nil_append]; exact ihB' y'

/-! ### The core lemma (the common argument of Lemmas 1 and 2) -/

/-- The suffix of a clause string starting at the block of `y`. -/
def B (Vs : List ℕ) (c : Clause ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: rest => lit c y ++ rest.flatMap (fun y' => R Vs ++ lit c y')

theorem step {y : ℕ} {gy ly Rhi M Xr : List ℕ} (hne : gy ≠ []) (hsub : gy.Sublist (pr y))
    (hly : ly = [] ∨ ly = [4 * y] ∨ ly = [4 * y + 2]) (hneq : gy ≠ ly)
    (hR : ∀ s ∈ Rhi, s / 4 ≠ y) (h : (gy ++ Xr).Sublist (ly ++ (Rhi ++ (pr y ++ M)))) :
    Xr.Sublist (pr y ++ M) := by
  obtain ⟨x, gy', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : x / 4 = y := div_of_mem_pr (hsub.subset List.mem_cons_self)
  have hxR : x ∉ Rhi := fun h => hR x h hx
  by_cases hxl : x ∈ ly
  · have hly' : ly = [x] := by
      rcases hly with rfl | rfl | rfl <;> simp_all
    subst hly'
    have hgy' : gy' ≠ [] := by rintro rfl; exact hneq rfl
    have hlen : (pr y).length ≤ (x :: gy').length := by
      obtain ⟨w, gy'', rfl⟩ := List.exists_cons_of_ne_nil hgy'
      simp [length_pr]
    have heq := hsub.eq_of_length_le hlen
    simp only [pr, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [List.cons_append, List.nil_append,
      List.cons_sublist_cons] at h
    have h2 := sublist_of_cons_sublist_append (x := 4 * y + 2) (U := Rhi)
      (fun h => hR _ h (by omega)) h
    simp only [pr, List.cons_append] at h2
    rcases List.sublist_cons_iff.1 h2 with h3 | ⟨r, hr, _⟩
    · rw [List.cons_sublist_cons] at h3
      exact h3.trans (List.sublist_append_right _ _)
    · rw [List.cons.injEq] at hr; omega
  · have h1 := sublist_of_cons_sublist_append hxl (by simpa using h)
    have h2 := sublist_of_cons_sublist_append hxR h1
    have hW : (gy' ++ Xr).Sublist (pr y ++ M) := by
      simp only [pr, List.cons_append] at h2 ⊢
      rcases List.sublist_cons_iff.1 h2 with h3 | ⟨r, hr, h3⟩
      · exact (List.sublist_of_cons_sublist h3).cons _
      · rw [List.cons.injEq] at hr
        rw [hr.2]; exact h3.cons _
    exact (List.sublist_append_right _ _).trans hW

theorem core_aux {Vs : List ℕ} (hVs : Vs.Nodup) (c : Clause ℕ) (g : ℕ → List ℕ) :
    ∀ (ys pre U : List ℕ), pre ++ ys = Vs → ys ≠ [] →
      (∀ y ∈ ys, g y ≠ [] ∧ (g y).Sublist (pr y) ∧ g y ≠ lit c y) →
      (∀ s ∈ U, s / 4 ∉ ys) → ¬ (ys.flatMap g).Sublist (U ++ B Vs c ys)
  | [], _, _, _, hne, _, _, _ => hne rfl
  | y :: rest, pre, U, hpre, _, hg, hU, h => by
    obtain ⟨hne, hsub, hneq⟩ := hg y List.mem_cons_self
    obtain ⟨x, gy', hgx⟩ := List.exists_cons_of_ne_nil hne
    have hx : x / 4 = y := div_of_mem_pr (hsub.subset (by rw [hgx]; exact List.mem_cons_self))
    have hxU : x ∉ U := fun h => hU x h (by rw [hx]; exact List.mem_cons_self)
    rw [List.flatMap_cons, hgx, List.cons_append] at h
    have h1 := sublist_of_cons_sublist_append hxU h
    rw [← List.cons_append, ← hgx] at h1
    have hnd : (pre ++ y :: rest).Nodup := hpre ▸ hVs
    have hyrest : y ∉ rest := (List.nodup_cons.1 (List.Nodup.of_append_right hnd)).1
    match rest, hyrest, hnd, hpre, hg, h1 with
    | [], _, _, _, _, h1 =>
      simp only [B, List.flatMap_nil, List.append_nil] at h1
      exact hneq (h1.eq_of_length_le (by
        have := length_lit_le c y
        have : (g y).length ≠ 0 := by simpa using hne
        omega))
    | y' :: rest', hyrest, hnd, hpre, hg, h1 =>
      have hR : R Vs = (y' :: rest').reverse.flatMap pr ++ (pr y ++ pre.reverse.flatMap pr) := by
        rw [← hpre]; simp [R]
      have h1' : (g y ++ (y' :: rest').flatMap g).Sublist
          (lit c y ++ ((y' :: rest').reverse.flatMap pr ++
            (pr y ++ (pre.reverse.flatMap pr ++ B Vs c (y' :: rest'))))) := by
        have e : B Vs c (y :: y' :: rest') = lit c y ++ ((y' :: rest').reverse.flatMap pr ++
            (pr y ++ (pre.reverse.flatMap pr ++ B Vs c (y' :: rest')))) := by
          simp only [B, List.flatMap_cons, hR, List.append_assoc]
        rw [← e]; exact h1
      have h2 := step hne hsub (lit_cases c y) hneq (fun s hs hsy => by
        have := div_mem_of_mem_flatMap hs
        rw [hsy, List.mem_reverse] at this
        exact hyrest this) h1'
      rw [← List.append_assoc] at h2
      refine core_aux hVs c g (y' :: rest') (pre ++ [y]) (pr y ++ pre.reverse.flatMap pr)
        (by rw [← hpre]; simp) (List.cons_ne_nil _ _)
        (fun z hz => hg z (List.mem_cons_of_mem _ hz)) ?_ h2
      intro s hs hsr
      rcases List.mem_append.1 hs with hs | hs
      · rw [div_of_mem_pr hs] at hsr; exact hyrest hsr
      · have := div_mem_of_mem_flatMap hs
        rw [List.mem_reverse] at this
        exact List.disjoint_of_nodup_append hnd this (List.mem_cons_of_mem _ hsr)

/-- **Core lemma.** If a string made of one nonempty block per variable is a subsequence of the
string of clause `c`, then some block is exactly the literal of `c` on that variable. -/
theorem core {Vs : List ℕ} (hVs : Vs.Nodup) (hne : Vs ≠ []) (c : Clause ℕ) (g : ℕ → List ℕ)
    (hg : ∀ y ∈ Vs, g y ≠ [] ∧ (g y).Sublist (pr y))
    (h : (Vs.flatMap g).Sublist (clauseStr Vs c)) : ∃ y ∈ Vs, g y = lit c y := by
  by_contra hc
  push Not at hc
  obtain ⟨y1, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact core_aux hVs c g (y1 :: rest) [] [] rfl hne
    (fun y hy => ⟨(hg y hy).1, (hg y hy).2, hc y hy⟩) (by simp) h

/-! ### Common subsequences -/

/-- `X` is a common subsequence of `S0` and of the clause strings (without prefixes). -/
def CS (Vs : List ℕ) (ψ : CNF ℕ) (X : List ℕ) : Prop :=
  X.Sublist (S0 Vs) ∧ ∀ c ∈ ψ, X.Sublist (clauseStr Vs c)

/-- `Z_y`: `S0` with the block of `y` removed. -/
def Z (Vs : List ℕ) (y : ℕ) : List ℕ := Vs.flatMap (fun y' => if y' = y then [] else pr y')

theorem div_ne_of_mem_Z {Vs : List ℕ} {y s : ℕ} (h : s ∈ Z Vs y) : s / 4 ≠ y := by
  obtain ⟨y', _, hs⟩ := List.mem_flatMap.1 h
  split_ifs at hs with hy
  · simp at hs
  · rw [div_of_mem_pr hs]; exact hy

theorem pr_sublist_R {Vs : List ℕ} {y : ℕ} (hy : y ∈ Vs) : (pr y).Sublist (R Vs) := by
  unfold R
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map.2 ⟨y, List.mem_reverse.2 hy, rfl⟩)

theorem rep_sublist_clauseStr (y1 : ℕ) (rest : List ℕ) (c : Clause ℕ) :
    (rest.flatMap fun _ => R (y1 :: rest)).Sublist (clauseStr (y1 :: rest) c) := by
  unfold clauseStr
  simp only [List.headD_cons, List.tail_cons]
  exact (flatMap_sublist_flatMap fun _ _ => List.sublist_append_left _ _).trans
    (List.sublist_append_right _ _)

theorem Z_eq_filter (Vs : List ℕ) (y : ℕ) :
    Z Vs y = (Vs.filter (fun y' => y' ≠ y)).flatMap pr := by
  unfold Z
  induction Vs with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = y
    · simp [h, ih]
    · simp [h, ih]

/-- `Z_y` is a common subsequence (first part of Lemma 1). -/
theorem Z_CS {Vs : List ℕ} (ψ : CNF ℕ) {y : ℕ} (hy : y ∈ Vs) : CS Vs ψ (Z Vs y) := by
  refine ⟨flatMap_sublist_flatMap fun y' _ => ?_, fun c _ => ?_⟩
  · split_ifs
    · exact List.nil_sublist _
    · exact List.Sublist.refl _
  · obtain ⟨y1, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hy)
    refine List.Sublist.trans ?_ (rep_sublist_clauseStr y1 rest c)
    rw [Z_eq_filter]
    refine flatMap_sublist_rep (fun a ha => pr_sublist_R (List.mem_of_mem_filter ha)) ?_
    have : (List.filter (fun y' => decide (y' ≠ y)) (y1 :: rest)).length < (y1 :: rest).length :=
      List.length_filter_lt_length_iff_exists.2 ⟨y, hy, by simp⟩
    simp only [List.length_cons] at this
    omega

/-- **Lemma 1.** If some clause avoids `y`, then `Z_y` is a maximal common subsequence. -/
theorem Z_max {Vs : List ℕ} (hVs : Vs.Nodup) {ψ : CNF ℕ} {y : ℕ} (hy : y ∈ Vs)
    (havoid : ∃ c ∈ ψ, lit c y = []) {W : List ℕ} (hW : CS Vs ψ W)
    (hZW : (Z Vs y).Sublist W) : W = Z Vs y := by
  have hne : Vs ≠ [] := List.ne_nil_of_mem hy
  obtain ⟨hWd, hWb⟩ := decomp hVs hW.1
  have hZb : ∀ y' ∈ Vs, blk (Z Vs y) y' = if y' = y then [] else pr y' := by
    intro y' hy'
    refine blk_flatMap hVs (fun y'' _ s hs => ?_) hy'
    split_ifs at hs
    · simp at hs
    · exact div_of_mem_pr hs
  have hfull : ∀ y' ∈ Vs, y' ≠ y → blk W y' = pr y' := by
    intro y' hy' hne'
    have := hZW.filter (fun s => s / 4 = y')
    change (blk (Z Vs y) y').Sublist (blk W y') at this
    rw [hZb y' hy', if_neg hne'] at this
    exact (hWb y').antisymm this
  by_cases hb : blk W y = []
  · rw [hWd]
    unfold Z
    refine List.flatMap_congr fun y' hy' => ?_
    split_ifs with h
    · subst h; exact hb
    · exact hfull y' hy' h
  · obtain ⟨c, hc, hlit⟩ := havoid
    have h := hW.2 c hc
    rw [hWd] at h
    obtain ⟨y'', hy'', heq⟩ := core hVs hne c (blk W) (fun y' hy' => ⟨by
      by_cases h' : y' = y
      · subst h'; exact hb
      · rw [hfull y' hy' h']; exact pr_ne_nil y', hWb y'⟩) h
    by_cases h' : y'' = y
    · subst h'; exact absurd (heq.trans hlit) hb
    · rw [hfull y'' hy'' h'] at heq
      have := length_lit_le c y''
      rw [← heq, length_pr] at this
      omega

/-- **Lemma 3, second half** (with Lemma 2): a common subsequence contained in no `Z_y` yields a
satisfying assignment. -/
theorem sat_of_CS {Vs : List ℕ} (hVs : Vs.Nodup) (hne : Vs ≠ []) {ψ : CNF ℕ} {X : List ℕ}
    (hX : CS Vs ψ X) (hZ : ∀ y ∈ Vs, ¬ X.Sublist (Z Vs y)) :
    ∃ σ : ℕ → Bool, ∀ c ∈ ψ, Clause.eval σ c = true := by
  obtain ⟨hXd, hXb⟩ := decomp hVs hX.1
  have hblk : ∀ y ∈ Vs, blk X y ≠ [] := by
    intro y hy h0
    apply hZ y hy
    rw [hXd]
    refine flatMap_sublist_flatMap fun y' _ => ?_
    split_ifs with h
    · subst h; rw [h0]
    · exact hXb y'
  let g : ℕ → List ℕ := fun y => if 4 * y ∈ X then [4 * y] else [4 * y + 2]
  have hgX : ∀ y ∈ Vs, (g y).Sublist (blk X y) := by
    intro y hy
    simp only [g]
    split_ifs with h
    · exact List.singleton_sublist.2 (List.mem_filter.2 ⟨h, by simp⟩)
    · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ (hblk y hy)
      have hs' := (hXb y).subset hs
      have hsX : s ∈ X := (List.mem_filter.1 hs).1
      rcases mem_pr.1 hs' with rfl | rfl
      · exact absurd hsX h
      · exact List.singleton_sublist.2 hs
  have hgsub : (Vs.flatMap g).Sublist X := by
    rw [hXd]; exact flatMap_sublist_flatMap hgX
  refine ⟨fun y => decide (4 * y ∈ X), fun c hc => ?_⟩
  obtain ⟨y, hy, heq⟩ := core hVs hne c g (fun y _ => ⟨by simp only [g]; split_ifs <;> simp,
    by simp only [g, pr]; split_ifs <;> simp⟩) (hgsub.trans (hX.2 c hc))
  unfold Clause.eval
  rw [List.any_eq_true]
  by_cases hX4 : 4 * y ∈ X
  · have hg : g y = [4 * y] := if_pos hX4
    rw [hg, eq_comm, lit_eq_P] at heq
    exact ⟨(y, true), heq, by simp [Literal.eval, hX4]⟩
  · have hg : g y = [4 * y + 2] := if_neg hX4
    rw [hg, eq_comm, lit_eq_N] at heq
    exact ⟨(y, false), heq.2, by simp [Literal.eval, hX4]⟩

/-- Embedding a one-symbol-per-block string into a clause string, matching the block of `y`
with the literal of the clause. -/
theorem embed {y1 : ℕ} {rest : List ℕ} {c : Clause ℕ} {g : ℕ → List ℕ} {y : ℕ}
    (hy : y ∈ y1 :: rest) (hg : ∀ y' ∈ y1 :: rest, (g y').Sublist (R (y1 :: rest)))
    (hgy : g y = lit c y) :
    ((y1 :: rest).flatMap g).Sublist (clauseStr (y1 :: rest) c) := by
  set Vs := y1 :: rest with hVs
  rcases List.mem_cons.1 hy with rfl | hy'
  · rw [hVs, List.flatMap_cons]
    unfold clauseStr
    rw [List.headD_cons, List.tail_cons, ← hgy]
    exact (List.Sublist.refl _).append (flatMap_sublist_flatMap fun y' hy' =>
      (hg y' (List.mem_cons_of_mem _ hy')).trans (List.sublist_append_left _ _))
  · obtain ⟨pre', post, hrest⟩ := List.append_of_mem hy'
    have e1 : Vs.flatMap g = (y1 :: pre').flatMap g ++ (g y ++ post.flatMap g) := by
      rw [hVs, hrest]; simp
    have e2 : clauseStr Vs c = (lit c y1 ++ (pre'.flatMap fun y' => R Vs ++ lit c y') ++ R Vs) ++
        (lit c y ++ post.flatMap fun y' => R Vs ++ lit c y') := by
      unfold clauseStr
      rw [hVs, List.headD_cons, List.tail_cons, ← hVs, hrest]
      simp
    rw [e1, e2]
    refine List.Sublist.append ?_ (List.Sublist.append (by rw [hgy]) ?_)
    · refine List.Sublist.trans (l₂ := (pre' ++ [y]).flatMap fun _ => R Vs) ?_ ?_
      · exact flatMap_sublist_rep (fun a ha => hg a (by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hrest ▸ List.mem_append_left _ ha))) (by simp)
      · rw [List.flatMap_append, List.flatMap_singleton]
        refine List.Sublist.append ?_ (List.Sublist.refl _)
        exact (flatMap_sublist_flatMap fun _ _ => List.sublist_append_left _ _).trans
          (List.sublist_append_right _ _)
    · exact flatMap_sublist_flatMap fun y' hy'' =>
        (hg y' (List.mem_cons_of_mem _ (hrest ▸ List.mem_append_right _
          (List.mem_cons_of_mem _ hy'')))).trans (List.sublist_append_left _ _)

/-- **Lemma 3, first half**: a satisfying assignment yields a common subsequence contained in
no `Z_y`. -/
theorem CS_of_sat {Vs : List ℕ} (hne : Vs ≠ []) {ψ : CNF ℕ}
    (hdist : ∀ c ∈ ψ, ∀ y, ¬ ((y, true) ∈ c ∧ (y, false) ∈ c))
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ Vs) {σ : ℕ → Bool}
    (hσ : ∀ c ∈ ψ, Clause.eval σ c = true) :
    ∃ X, CS Vs ψ X ∧ ∀ y ∈ Vs, ¬ X.Sublist (Z Vs y) := by
  let g : ℕ → List ℕ := fun y => if σ y then [4 * y] else [4 * y + 2]
  have hgpr : ∀ y, (g y).Sublist (pr y) := fun y => by simp only [g, pr]; split_ifs <;> simp
  refine ⟨Vs.flatMap g, ⟨flatMap_sublist_flatMap fun y _ => hgpr y, fun c hc => ?_⟩, ?_⟩
  · have := hσ c hc
    unfold Clause.eval at this
    obtain ⟨⟨y, b⟩, hl, hev⟩ := List.any_eq_true.1 this
    simp only [Literal.eval, beq_iff_eq] at hev
    have hy : y ∈ Vs := hvars c hc _ hl
    obtain ⟨y1, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine embed hy (fun y' hy' => (hgpr y').trans (pr_sublist_R hy')) ?_
    simp only [g, lit]
    cases b
    · have h1 : (y, true) ∉ c := fun h => hdist c hc y ⟨h, hl⟩
      simp [hev, h1, hl]
    · simp [hev, hl]
  · intro y hy hsub
    have hmem : (if σ y then 4 * y else 4 * y + 2) ∈ Vs.flatMap g :=
      List.mem_flatMap.2 ⟨y, hy, by simp only [g]; split_ifs <;> simp⟩
    have := div_ne_of_mem_Z (hsub.subset hmem)
    split_ifs at this <;> omega

/-- Every common subsequence extends to a maximal one. -/
theorem exists_max (P : List ℕ → Prop) (N : ℕ) (hN : ∀ Y, P Y → Y.length ≤ N) :
    ∀ k X, N - X.length = k → P X → ∃ Y, P Y ∧ X.Sublist Y ∧ ∀ W, P W → Y.Sublist W → W = Y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X hk hX
    by_cases hmax : ∀ W, P W → X.Sublist W → W = X
    · exact ⟨X, hX, List.Sublist.refl _, hmax⟩
    · push Not at hmax
      obtain ⟨W, hW, hXW, hne⟩ := hmax
      have hlt : X.length < W.length := by
        by_contra hle
        exact hne (hXW.eq_of_length_le (by omega)).symm
      have := hN W hW
      obtain ⟨Y, hY, hWY, hYm⟩ := ih (N - W.length) (by omega) W rfl hW
      exact ⟨Y, hY, hXW.trans hWY, hYm⟩

end MCSRed
