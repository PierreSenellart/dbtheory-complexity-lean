import Proof.Answers

/-!
# Embedding a two-variable pattern database into a self-join-free CQ

Two distinguished variables `x ≠ y`; every other variable is mapped to `0`. Each atom `a` of the
query receives a finite set `K a` of keys `(u, v)`; the key is normalized, its first component is
`0` when `x` does not occur in `a`, its second component when `y` does not occur in `a`. The
database has the facts `a(asg u v)` for `(u, v) ∈ K a`.
-/

namespace Problem

/-- The assignment sending `x` to `u`, `y` to `v`, and every other variable to `0`. -/
def asg (x y : ℕ) (u v : ℤ) : ℕ → ℤ := fun z => if z = x then u else if z = y then v else 0

theorem asg_x (x y : ℕ) (u v : ℤ) : asg x y u v x = u := by simp [asg]

theorem asg_y {x y : ℕ} (hxy : x ≠ y) (u v : ℤ) : asg x y u v y = v := by
  simp [asg, Ne.symm hxy]

theorem asg_other {x y z : ℕ} (hx : z ≠ x) (hy : z ≠ y) (u v : ℤ) : asg x y u v z = 0 := by
  simp [asg, hx, hy]

/-- The normalized key of the atom `a` for the values `u, v`. -/
def keyOf (x y : ℕ) (a : Atom) (u v : ℤ) : ℤ × ℤ :=
  (if x ∈ a.vars then u else 0, if y ∈ a.vars then v else 0)

theorem Atom.mem_vars_iff {a : Atom} {v : ℕ} : v ∈ a.vars ↔ Term.var v ∈ a.args := by
  unfold Atom.vars
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, htv⟩
    cases t with
    | var w => simp only [Term.var?, Option.some.injEq] at htv; subst htv; exact ht
    | const c => simp [Term.var?] at htv
  · intro h; exact ⟨_, h, rfl⟩

theorem Atom.eq_of_ground_eq {a : Atom} {h₁ h₂ : ℕ → ℤ} (h : a.ground h₁ = a.ground h₂)
    {v : ℕ} (hv : v ∈ a.vars) : h₁ v = h₂ v := by
  rw [Atom.mem_vars_iff] at hv
  unfold Atom.ground at h
  have h2 := (Prod.mk.inj h).2
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  have := congrArg (fun l => l[i]?) h2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hiv, Option.map_some,
    Option.some.injEq] at this
  simpa [Term.eval] using this

section Embed

variable (Q : CQ) (x y : ℕ)

/-- The database of the key sets `K`. -/
def embedDB (K : Atom → Finset (ℤ × ℤ)) : Finset Fact :=
  Q.body.biUnion fun a => (K a).image fun p => a.ground (asg x y p.1 p.2)

/-- The key sets are normalized. -/
def KeysNormal (K : Atom → Finset (ℤ × ℤ)) : Prop :=
  ∀ a ∈ Q.body, ∀ p ∈ K a, keyOf x y a p.1 p.2 = p

variable {Q x y}

theorem ground_asg_eq_iff {a : Atom} (hxy : x ≠ y) {p q : ℤ × ℤ}
    (hp : keyOf x y a p.1 p.2 = p) (hq : keyOf x y a q.1 q.2 = q) :
    a.ground (asg x y p.1 p.2) = a.ground (asg x y q.1 q.2) ↔ p = q := by
  constructor
  · intro h
    rw [← hp, ← hq]
    unfold keyOf
    congr 1
    · split_ifs with hx
      · have := Atom.eq_of_ground_eq h hx; simpa [asg_x] using this
      · rfl
    · split_ifs with hy
      · have := Atom.eq_of_ground_eq h hy; simpa [asg_y hxy] using this
      · rfl
  · rintro rfl; rfl

theorem ground_eq_asg_of_key {a : Atom} (hxy : x ≠ y) {h : ℕ → ℤ}
    (h0 : ∀ z ∈ a.vars, z ≠ x → z ≠ y → h z = 0) :
    a.ground h = a.ground (asg x y (keyOf x y a (h x) (h y)).1 (keyOf x y a (h x) (h y)).2) := by
  apply CQ.Atom.ground_congr
  intro z hz
  unfold keyOf
  by_cases hzx : z = x
  · subst hzx; simp [asg_x, hz]
  · by_cases hzy : z = y
    · subst hzy; simp [asg_y hxy, hz]
    · rw [asg_other hzx hzy, h0 z hz hzx hzy]

theorem isHom_embedDB_iff (hsj : Q.SelfJoinFree) (hxy : x ≠ y) {K : Atom → Finset (ℤ × ℤ)}
    (hK : KeysNormal Q x y K) (h : ℕ → ℤ) :
    Q.IsHom (embedDB Q x y K) h ↔
      (∀ a ∈ Q.body, ∀ z ∈ a.vars, z ≠ x → z ≠ y → h z = 0) ∧
        ∀ a ∈ Q.body, keyOf x y a (h x) (h y) ∈ K a := by
  unfold CQ.IsHom embedDB
  constructor
  · intro hh
    have key : ∀ a ∈ Q.body, ∃ p ∈ K a, a.ground h = a.ground (asg x y p.1 p.2) := by
      intro a ha
      obtain ⟨b, hb, hfb⟩ := Finset.mem_biUnion.1 (hh a ha)
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 hfb
      have hab : a = b := hsj a ha b hb (by
        have := congrArg Prod.fst hpe; simp [Atom.ground] at this; exact this.symm)
      subst hab
      exact ⟨p, hp, hpe.symm⟩
    constructor
    · intro a ha z hz hzx hzy
      obtain ⟨p, _, hpe⟩ := key a ha
      rw [Atom.eq_of_ground_eq hpe hz, asg_other hzx hzy]
    · intro a ha
      obtain ⟨p, hp, hpe⟩ := key a ha
      have hn := hK a ha p hp
      convert hp using 1
      rw [← hn]
      unfold keyOf
      congr 1
      · split_ifs with hx
        · rw [Atom.eq_of_ground_eq hpe hx, asg_x]
        · rfl
      · split_ifs with hy
        · rw [Atom.eq_of_ground_eq hpe hy, asg_y hxy]
        · rfl
  · rintro ⟨h0, hk⟩ a ha
    rw [Finset.mem_biUnion]
    refine ⟨a, ha, Finset.mem_image.2 ⟨_, hk a ha, ?_⟩⟩
    exact (ground_eq_asg_of_key hxy (h0 a ha)).symm

theorem mem_answers_embedDB_iff (hQ : Q.Safe) (hsj : Q.SelfJoinFree) (hxy : x ≠ y)
    {K : Atom → Finset (ℤ × ℤ)} (hK : KeysNormal Q x y K) (t : Fin Q.head.length → ℤ) :
    t ∈ Q.answers (embedDB Q x y K) ↔
      ∃ u v : ℤ, (∀ a ∈ Q.body, keyOf x y a u v ∈ K a) ∧ Q.headImage (asg x y u v) = t := by
  rw [CQ.mem_answers_iff Q hQ]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [isHom_embedDB_iff hsj hxy hK] at hh
    refine ⟨h x, h y, hh.2, ?_⟩
    apply CQ.headImage_congr
    intro z hz
    obtain ⟨a, ha, hza⟩ := CQ.exists_atom_of_mem_vars Q hQ hz
    by_cases hzx : z = x
    · subst hzx; rw [asg_x]
    · by_cases hzy : z = y
      · subst hzy; rw [asg_y hxy]
      · rw [asg_other hzx hzy, hh.1 a ha z hza hzx hzy]
  · rintro ⟨u, v, hk, rfl⟩
    refine ⟨asg x y u v, ?_, rfl⟩
    rw [isHom_embedDB_iff hsj hxy hK]
    refine ⟨fun a _ z _ hzx hzy => asg_other hzx hzy u v, ?_⟩
    intro a ha
    simpa [asg_x, asg_y hxy] using hk a ha

end Embed

end Problem
