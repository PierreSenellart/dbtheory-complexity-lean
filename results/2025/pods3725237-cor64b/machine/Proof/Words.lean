import Proof.Regex
import Proof.Game
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Reduction

/-!
# The languages of the reduction

For a formula `∃ x₀ ∀ y₀ ⋯ ∃ x_{n-1} ∀ y_{n-1}, ψ` with `m` clauses, words are sequences of
blocks of length `2n + 1`: the letters `0`/`1` for `x₀ y₀ ⋯ x_{n-1} y_{n-1}`, then a marker
`j + 2` naming a clause `j < m`. `L1RE` is the set of sequences of blocks whose last block has
all its `x`'s set; `ErrRE` is a union of local patterns describing all the ways in which a
sequence of blocks fails to encode a winning strategy of the universal player.
-/

namespace CRPQMin

open Cslib.Logic.PL Cslib.Complexity

set_option linter.deprecated false

/-! ### Definitions -/

def bitsL : List ℕ := [0, 1]
def marksL (m : ℕ) : List ℕ := (List.range m).map (· + 2)
def alphaL (m : ℕ) : List ℕ := bitsL ++ marksL m

def anySp (n m p : ℕ) : List ℕ := if p < 2 * n then bitsL else marksL m
def lastSp (n m p : ℕ) : List ℕ := if p < 2 * n ∧ p % 2 = 0 then [1] else anySp n m p
def twoSp (n : ℕ) (sp1 sp2 : ℕ → List ℕ) (p : ℕ) : List ℕ :=
  if p < 2 * n + 1 then sp1 p else sp2 (p - (2 * n + 1))

def e0Sp (n m i p : ℕ) : List ℕ := if p = 2 * i then [1] else anySp n m p
def e1Sp1 (n m i j b p : ℕ) : List ℕ :=
  if p = 2 * i then [b] else if p = 2 * j then [0] else anySp n m p
def e1Sp2 (n m i b p : ℕ) : List ℕ := if p = 2 * i then [1 - b] else anySp n m p
def e2Sp1 (n m i b p : ℕ) : List ℕ :=
  if p = 2 * i then [b] else if p < 2 * n ∧ p % 2 = 0 ∧ 2 * i < p then [1] else anySp n m p
def e2Sp2 (n m i b p : ℕ) : List ℕ := if p = 2 * i then [b] else anySp n m p
def e3Sp1 (n m i j b p : ℕ) : List ℕ :=
  if p = 2 * i + 1 then [b] else if p = 2 * j then [0] else anySp n m p
def e3Sp2 (n m i b p : ℕ) : List ℕ := if p = 2 * i + 1 then [1 - b] else anySp n m p
def e4Sp (n m j q s p : ℕ) : List ℕ :=
  if p = 2 * n then [j + 2] else if p = q then [s] else anySp n m p

def sigmaStar (m : ℕ) : RegularExpression ℕ := .star (charsRE (alphaL m))
def blkRE (n m : ℕ) : RegularExpression ℕ := patRE (2 * n + 1) (anySp n m)
def L1RE (n m : ℕ) : RegularExpression ℕ :=
  .comp (.star (blkRE n m)) (patRE (2 * n + 1) (lastSp n m))

def startErrs (n m : ℕ) : List (RegularExpression ℕ) :=
  (List.range n).map fun i => patRE (2 * n + 1) (e0Sp n m i)

def midErrs (n m : ℕ) (xs : List ℕ) (ψ : CNF ℕ) : List (RegularExpression ℕ) :=
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j =>
      if i < j then bitsL.flatMap fun b =>
        [patRE (2 * (2 * n + 1)) (twoSp n (e1Sp1 n m i j b) (e1Sp2 n m i b)),
          patRE (2 * (2 * n + 1)) (twoSp n (e3Sp1 n m i j b) (e3Sp2 n m i b))]
      else []) ++
  ((List.range n).flatMap fun i => bitsL.map fun b =>
      patRE (2 * (2 * n + 1)) (twoSp n (e2Sp1 n m i b) (e2Sp2 n m i b))) ++
  ((List.range m).flatMap fun j => (ψ.getD j []).map fun l =>
      patRE (2 * n + 1) (e4Sp n m j (GeneralizedGeography.lastIdx xs l.1) l.2.toNat))

def ErrRE (n m : ℕ) (xs : List ℕ) (ψ : CNF ℕ) : RegularExpression ℕ :=
  sumRE ((startErrs n m).map (fun r => .comp r (sigmaStar m)) ++
    (midErrs n m xs ψ).map (fun r => .comp (.comp (.star (blkRE n m)) r) (sigmaStar m)))

/-! ### Structure of words made of blocks -/

/-- A block. -/
abbrev Valid (n m : ℕ) (u : List ℕ) : Prop := PMatch (2 * n + 1) (anySp n m) u

theorem mem_sigmaStar {m : ℕ} {w : List ℕ} : w ∈ (sigmaStar m).matches' ↔ ∀ a ∈ w, a ∈ alphaL m := by
  rw [sigmaStar, mem_star]
  constructor
  · rintro ⟨L, rfl, hL⟩ a ha
    obtain ⟨y, hy, hay⟩ := List.mem_flatten.1 ha
    obtain ⟨b, hb, rfl⟩ := mem_charsRE.1 (hL y hy)
    simp only [List.mem_singleton] at hay
    exact hay ▸ hb
  · intro h
    refine ⟨w.map fun a => [a], ?_, fun y hy => ?_⟩
    · clear h
      induction w with
      | nil => rfl
      | cons a w ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact mem_charsRE.2 ⟨a, h a ha, rfl⟩

theorem anySp_sub {n m p a : ℕ} (h : a ∈ anySp n m p) : a ∈ alphaL m := by
  unfold anySp at h; unfold alphaL; split_ifs at h <;> simp [h]

theorem Valid.letters {n m : ℕ} {u : List ℕ} (h : Valid n m u) : ∀ a ∈ u, a ∈ alphaL m := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
  have := h.2 p (by rw [h.1] at hp; exact hp)
  rw [List.getD_eq_getElem _ _ hp] at this
  exact anySp_sub this

theorem flatten_prefix {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∀ (bs cs : List (List ℕ)) (r : List ℕ), (∀ b ∈ bs, b.length = ℓ) → (∀ c ∈ cs, c.length = ℓ) →
      bs.flatten = cs.flatten ++ r → cs = bs.take cs.length ∧ r = (bs.drop cs.length).flatten
  | bs, [], r, _, _, h => by simp at h; simp [h]
  | [], c :: cs, r, _, hc, h => by
    have := hc c (by simp)
    have h' := congrArg List.length h
    simp at h'
    omega
  | b :: bs, c :: cs, r, hb, hc, h => by
    simp only [List.flatten_cons, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := List.append_inj h (by rw [hb b (by simp), hc c (by simp)])
    obtain ⟨h3, h4⟩ := flatten_prefix hℓ bs cs r (fun x hx => hb x (by simp [hx]))
      (fun x hx => hc x (by simp [hx])) h2
    exact ⟨by simp [← h3], by simpa using h4⟩

theorem flatten_letters {m : ℕ} {bs : List (List ℕ)} (n : ℕ) (hbs : ∀ u ∈ bs, Valid n m u) :
    ∀ a ∈ bs.flatten, a ∈ alphaL m := by
  intro a ha
  obtain ⟨u, hu, hau⟩ := List.mem_flatten.1 ha
  exact (hbs u hu).letters a hau

/-- A middle pattern occurs in a word made of blocks exactly when it occurs at the start of a
block. -/
theorem mem_mid {n m : ℕ} {bs : List (List ℕ)} (hbs : ∀ u ∈ bs, Valid n m u)
    (R : RegularExpression ℕ) :
    bs.flatten ∈ (RegularExpression.comp (.comp (.star (blkRE n m)) R) (sigmaStar m)).matches' ↔
      ∃ k ≤ bs.length, ∃ v ∈ R.matches', ∃ t, (bs.drop k).flatten = v ++ t := by
  constructor
  · intro h
    obtain ⟨a, ha, t, -, hat⟩ := mem_comp.1 h
    obtain ⟨c, hc, v, hv, rfl⟩ := mem_comp.1 ha
    obtain ⟨cs, rfl, hcs⟩ := mem_star.1 hc
    have hcs' : ∀ x ∈ cs, x.length = 2 * n + 1 := fun x hx => (mem_patRE.1 (hcs x hx)).1
    obtain ⟨h1, h2⟩ := flatten_prefix (by omega) bs cs (v ++ t)
      (fun x hx => (hbs x hx).1) hcs' (by rw [← hat]; simp)
    refine ⟨cs.length, ?_, v, hv, t, h2.symm⟩
    have := congrArg List.length h1
    simp at this; omega
  · rintro ⟨k, -, v, hv, t, h⟩
    refine mem_comp.2 ⟨(bs.take k).flatten ++ v, mem_comp.2 ⟨(bs.take k).flatten,
      mem_star.2 ⟨bs.take k, rfl, fun y hy => mem_patRE.2 (hbs y (List.mem_of_mem_take hy))⟩,
      v, hv, rfl⟩, t, ?_, ?_⟩
    · rw [mem_sigmaStar]
      intro a ha
      have : a ∈ (bs.drop k).flatten := by rw [h]; simp [ha]
      exact flatten_letters n (fun u hu => hbs u (List.mem_of_mem_drop hu)) a this
    · rw [List.append_assoc, ← h, ← List.flatten_append, List.take_append_drop]

theorem getD_append_left {u u' : List ℕ} {p : ℕ} (h : p < u.length) :
    (u ++ u').getD p 0 = u.getD p 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h,
    List.getElem_append_left h]

theorem getD_append_right {u u' : List ℕ} {p : ℕ} (h : u.length ≤ p) :
    (u ++ u').getD p 0 = u'.getD (p - u.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem pmatch_one {n : ℕ} {sp : ℕ → List ℕ} {u t : List ℕ} (hu : u.length = 2 * n + 1) :
    (∃ v, PMatch (2 * n + 1) sp v ∧ ∃ t', u ++ t = v ++ t') ↔ PMatch (2 * n + 1) sp u := by
  constructor
  · rintro ⟨v, hv, t', h⟩
    obtain ⟨rfl, -⟩ := List.append_inj h (by rw [hu, hv.1])
    exact hv
  · intro h; exact ⟨u, h, t, rfl⟩

theorem pmatch_two {n : ℕ} {sp1 sp2 : ℕ → List ℕ} {u u' : List ℕ} (hu : u.length = 2 * n + 1)
    (hu' : u'.length = 2 * n + 1) :
    PMatch (2 * (2 * n + 1)) (twoSp n sp1 sp2) (u ++ u') ↔
      PMatch (2 * n + 1) sp1 u ∧ PMatch (2 * n + 1) sp2 u' := by
  unfold PMatch twoSp
  constructor
  · rintro ⟨-, h⟩
    refine ⟨⟨hu, fun p hp => ?_⟩, ⟨hu', fun p hp => ?_⟩⟩
    · have := h p (by omega)
      rwa [if_pos hp, getD_append_left (by omega)] at this
    · have := h (p + (2 * n + 1)) (by omega)
      rwa [if_neg (by omega), getD_append_right (by omega), hu,
        show p + (2 * n + 1) - (2 * n + 1) = p by omega] at this
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    refine ⟨by simp [hu, hu']; ring, fun p hp => ?_⟩
    split_ifs with hp'
    · rw [getD_append_left (by omega)]; exact h1 p hp'
    · rw [getD_append_right (by omega), hu]; exact h2 _ (by omega)

theorem drop_flatten_eq {bs : List (List ℕ)} {k : ℕ} (hk : k < bs.length) :
    (bs.drop k).flatten = bs.getD k [] ++ (bs.drop (k + 1)).flatten := by
  rw [List.drop_eq_getElem_cons hk, List.flatten_cons, List.getD_eq_getElem _ _ hk]

/-- One-block pattern. -/
theorem mem_mid_one {n m : ℕ} {bs : List (List ℕ)} (hbs : ∀ u ∈ bs, Valid n m u)
    (sp : ℕ → List ℕ) :
    bs.flatten ∈ (RegularExpression.comp (.comp (.star (blkRE n m)) (patRE (2 * n + 1) sp))
      (sigmaStar m)).matches' ↔ ∃ k < bs.length, PMatch (2 * n + 1) sp (bs.getD k []) := by
  rw [mem_mid hbs]
  simp only [mem_patRE]
  constructor
  · rintro ⟨k, hk, v, hv, t, h⟩
    rcases Nat.lt_or_ge k bs.length with hk' | hk'
    · refine ⟨k, hk', ?_⟩
      rw [drop_flatten_eq hk'] at h
      have hlen : (bs.getD k []).length = 2 * n + 1 := by
        rw [List.getD_eq_getElem _ _ hk']; exact (hbs _ (List.getElem_mem hk')).1
      exact (pmatch_one hlen).1 ⟨v, hv, t, h⟩
    · rw [List.drop_of_length_le hk'] at h
      have := congrArg List.length h
      simp [hv.1] at this
      omega
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk.le, bs.getD k [], h, _, drop_flatten_eq hk⟩

/-- Two-block pattern. -/
theorem mem_mid_two {n m : ℕ} {bs : List (List ℕ)} (hbs : ∀ u ∈ bs, Valid n m u)
    (sp1 sp2 : ℕ → List ℕ) :
    bs.flatten ∈ (RegularExpression.comp (.comp (.star (blkRE n m))
      (patRE (2 * (2 * n + 1)) (twoSp n sp1 sp2))) (sigmaStar m)).matches' ↔
      ∃ k, k + 1 < bs.length ∧ PMatch (2 * n + 1) sp1 (bs.getD k []) ∧
        PMatch (2 * n + 1) sp2 (bs.getD (k + 1) []) := by
  rw [mem_mid hbs]
  simp only [mem_patRE]
  have hlen : ∀ k < bs.length, (bs.getD k []).length = 2 * n + 1 := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact (hbs _ (List.getElem_mem hk)).1
  constructor
  · rintro ⟨k, hk, v, hv, t, h⟩
    rcases Nat.lt_or_ge (k + 1) bs.length with hk' | hk'
    · refine ⟨k, hk', ?_⟩
      rw [drop_flatten_eq (by omega), drop_flatten_eq hk', ← List.append_assoc] at h
      obtain ⟨rfl, -⟩ := List.append_inj h (by
        rw [List.length_append, hlen k (by omega), hlen (k + 1) hk', hv.1]; ring)
      exact (pmatch_two (hlen k (by omega)) (hlen (k + 1) hk')).1 hv
    · exfalso
      have := congrArg List.length h
      simp only [List.length_append, hv.1] at this
      rcases Nat.lt_or_ge k bs.length with hk2 | hk2
      · rw [drop_flatten_eq hk2, List.drop_of_length_le (by omega), List.length_append,
          hlen k hk2] at this
        simp at this; omega
      · rw [List.drop_of_length_le hk2] at this
        simp at this
        omega
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨k, by omega, bs.getD k [] ++ bs.getD (k + 1) [],
      (pmatch_two (hlen k (by omega)) (hlen (k + 1) hk)).2 ⟨h1, h2⟩, (bs.drop (k + 2)).flatten, ?_⟩
    rw [drop_flatten_eq (by omega), drop_flatten_eq hk, List.append_assoc]

/-- Start pattern. -/
theorem mem_start {n m : ℕ} {bs : List (List ℕ)} (hbs : ∀ u ∈ bs, Valid n m u) (hne : bs ≠ [])
    (sp : ℕ → List ℕ) :
    bs.flatten ∈ (RegularExpression.comp (patRE (2 * n + 1) sp) (sigmaStar m)).matches' ↔
      PMatch (2 * n + 1) sp (bs.getD 0 []) := by
  have h0 : 0 < bs.length := List.length_pos_iff.2 hne
  have hlen : (bs.getD 0 []).length = 2 * n + 1 := by
    rw [List.getD_eq_getElem _ _ h0]; exact (hbs _ (List.getElem_mem h0)).1
  rw [mem_comp]
  simp only [mem_patRE]
  constructor
  · rintro ⟨v, hv, t, -, h⟩
    rw [← List.drop_zero (l := bs), drop_flatten_eq h0] at h
    exact (pmatch_one hlen).1 ⟨v, hv, t, h.symm⟩
  · intro h
    refine ⟨_, h, (bs.drop 1).flatten, ?_, ?_⟩
    · rw [mem_sigmaStar]
      exact flatten_letters n (fun u hu => hbs u (List.mem_of_mem_drop hu))
    · rw [← drop_flatten_eq h0, List.drop_zero]

theorem mem_L1RE {n m : ℕ} {w : List ℕ} :
    w ∈ (L1RE n m).matches' ↔ ∃ bs u, (∀ b ∈ bs, Valid n m b) ∧ PMatch (2 * n + 1) (lastSp n m) u ∧
      w = (bs ++ [u]).flatten := by
  rw [L1RE, mem_comp]
  simp only [mem_star, mem_patRE, blkRE]
  constructor
  · rintro ⟨_, ⟨bs, rfl, hbs⟩, u, hu, rfl⟩
    exact ⟨bs, u, hbs, hu, by simp⟩
  · rintro ⟨bs, u, hbs, hu, rfl⟩
    exact ⟨_, ⟨bs, rfl, hbs⟩, u, hu, by simp⟩

theorem lastSp_valid {n m : ℕ} {u : List ℕ} (h : PMatch (2 * n + 1) (lastSp n m) u) :
    Valid n m u := by
  refine ⟨h.1, fun p hp => ?_⟩
  have := h.2 p hp
  unfold lastSp at this
  split_ifs at this with hc
  · unfold anySp bitsL; rw [if_pos hc.1]; simp at this; simp [this]
  · exact this

end CRPQMin
