import Proof.Membership

/-!
# The target of the hardness reduction

For a graph `(V, E)` with a linear order on `V`, the structure `NE V E` encodes the instance

* `q() :- R(a,b), R(b,a), R(a,c), R(c,a), R(b,c), R(c,b), R(x_u, x_v)` for every edge `(u,v)`,
* `q'() :- R(a,b), R(b,a), R(a,c), R(c,a), R(b,c), R(c,b)`,
* `k = 7`.

Both queries are Boolean; `q ⊆ q'` always, and `q' ⊆ q` iff the graph is 3-colorable. Since
the canonical instance of `q'` has six facts, `sdi-dist(q, q') ≤ 1/7` iff `q ≡ q'` iff the
graph is 3-colorable.

Variables `a, b, c` write `1, 2, 3` (digits at the positions `p₀, p₁`), the variable `x_u`
writes `2 ^ (2 + rank of u)` (digit at the position `p_u`), and the relation symbol writes `0`.
-/

set_option linter.unusedSectionVars false

open FirstOrder Language Structure Spec Problem DescriptiveComplexity

namespace Proof

/-- The six ordered pairs of distinct colors. -/
def triPair : Fin 6 → Fin 3 × Fin 3 := ![(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]

/-- The argument at position `p` of the `i`-th triangle atom. -/
def tri (i : Fin 6) (p : Fin 2) : Fin 3 := if p = 0 then (triPair i).1 else (triPair i).2

theorem tri_ne (i : Fin 6) : tri i 0 ≠ tri i 1 := by revert i; decide

theorem exists_tri {l l' : Fin 3} (h : l ≠ l') : ∃ i, tri i 0 = l ∧ tri i 1 = l' := by
  revert l l'; decide

/-- The binary digits of the names of `a, b, c`: `1, 2, 3`. -/
def bitTab (l : Fin 3) (p : Fin 2) : Prop := Nat.testBit (l.val + 1) p.val = true

instance (l : Fin 3) (p : Fin 2) : Decidable (bitTab l p) := by unfold bitTab; infer_instance

/-- The elements of the target structure. -/
inductive NE (V : Type) (E : V → V → Prop) where
  | triL (i : Fin 6)
  | edge (u v : V) (h : E u v)
  | triR (i : Fin 6)
  | va (l : Fin 3)
  | vx (u : V)
  | rel
  | pa (p : Fin 2)
  | px (u : V)
  | unit (i : Fin 7)

namespace NE

variable {V : Type} {E : V → V → Prop}

/-- Atoms of `q`. -/
def atomL : NE V E → Prop
  | triL _ => True
  | edge .. => True
  | _ => False

/-- Atoms of `q'`. -/
def atomR : NE V E → Prop
  | triR _ => True
  | _ => False

/-- Variables. -/
def isVar : NE V E → Prop
  | va _ => True
  | vx _ => True
  | _ => False

/-- Relation symbols. -/
def isRel : NE V E → Prop
  | rel => True
  | _ => False

/-- Positions. -/
def isPos : NE V E → Prop
  | pa _ => True
  | px _ => True
  | _ => False

/-- Units. -/
def isUnit : NE V E → Prop
  | unit _ => True
  | _ => False

/-- The order on positions. -/
def lt [LT V] : NE V E → NE V E → Prop
  | pa i, pa j => i < j
  | pa _, px _ => True
  | px u, px v => u < v
  | _, _ => False

/-- Binary digits. -/
def bit : NE V E → NE V E → Prop
  | va l, pa p => bitTab l p
  | vx u, px v => u = v
  | _, _ => False

/-- The relation symbol of the atoms. -/
def atomRel : NE V E → NE V E → Prop
  | triL _, rel => True
  | edge .., rel => True
  | triR _, rel => True
  | _, _ => False

/-- The arguments of the atoms. -/
def arg : NE V E → NE V E → NE V E → Prop
  | triL i, pa p, va l => tri i p = l
  | triR i, pa p, va l => tri i p = l
  | edge u v _, pa p, vx z => z = if p = 0 then u else v
  | _, _, _ => False

instance [LT V] : Spec.L.Structure (NE V E) where
  funMap f := isEmptyElim f
  RelMap := fun {n} R xs => match n, R with
    | _, .atomL => atomL (xs 0)
    | _, .atomR => atomR (xs 0)
    | _, .var => isVar (xs 0)
    | _, .rel => isRel (xs 0)
    | _, .pos => isPos (xs 0)
    | _, .unit => isUnit (xs 0)
    | _, .lt => lt (xs 0) (xs 1)
    | _, .bit => bit (xs 0) (xs 1)
    | _, .headL => False
    | _, .headR => False
    | _, .atomRel => atomRel (xs 0) (xs 1)
    | _, .arg => arg (xs 0) (xs 1) (xs 2)

end NE

open NE

section Gadget

variable {V : Type} [LinearOrder V] {E : V → V → Prop}

@[simp] theorem ne_atomL (x : NE V E) : AtomL x ↔ x.atomL := Iff.rfl
@[simp] theorem ne_atomR (x : NE V E) : AtomR x ↔ x.atomR := Iff.rfl
@[simp] theorem ne_isVar (x : NE V E) : IsVar x ↔ x.isVar := Iff.rfl
@[simp] theorem ne_isRel (x : NE V E) : IsRel x ↔ x.isRel := Iff.rfl
@[simp] theorem ne_isPos (x : NE V E) : IsPos x ↔ x.isPos := Iff.rfl
@[simp] theorem ne_isUnit (x : NE V E) : Spec.IsUnit x ↔ x.isUnit := Iff.rfl
@[simp] theorem ne_lt (x y : NE V E) : Lt x y ↔ x.lt y := Iff.rfl
@[simp] theorem ne_bit (x y : NE V E) : Bit x y ↔ x.bit y := Iff.rfl
@[simp] theorem ne_headL (x y : NE V E) : HeadL x y ↔ False := Iff.rfl
@[simp] theorem ne_headR (x y : NE V E) : HeadR x y ↔ False := Iff.rfl
@[simp] theorem ne_atomRel (x y : NE V E) : AtomRel x y ↔ x.atomRel y := Iff.rfl
@[simp] theorem ne_arg (x y z : NE V E) : Arg x y z ↔ x.arg y z := Iff.rfl

/-! ### Well-formedness -/

theorem ne_wfSorts : WFSorts (NE V E) := by
  intro x
  cases x <;> simp [atomL, atomR, isVar, isRel, isPos, NE.isUnit]

theorem ne_wfOrder : WFOrder (NE V E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only [ne_lt, ne_isPos] at h ⊢
    cases x <;> cases y <;> simp_all [lt, isPos]
  · intro x
    simp only [ne_lt]
    cases x <;> simp [lt]
  · intro x y z h1 h2
    simp only [ne_lt] at h1 h2 ⊢
    cases x <;> cases y <;> cases z <;> simp_all [lt]
    · exact lt_trans h1 h2
    · exact lt_trans h1 h2
  · intro x y hx hy
    simp only [ne_isPos] at hx hy
    simp only [ne_lt]
    cases x <;> cases y <;> simp_all [lt, isPos]
    all_goals exact em _

theorem ne_wfBits : WFBits (NE V E) := by
  intro x j h
  simp only [ne_bit, ne_isVar, ne_isRel, ne_isPos] at h ⊢
  cases x <;> cases j <;> simp_all [bit, isVar, isRel, isPos]

theorem ne_wfAtomRel : WFAtomRel (NE V E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a r h
    simp only [ne_atomRel, ne_atomL, ne_atomR, ne_isRel] at h ⊢
    cases a <;> cases r <;> simp_all [atomRel, atomL, atomR, isRel]
  · intro a h
    refine ⟨rel, ?_⟩
    simp only [ne_atomRel, ne_atomL, ne_atomR] at h ⊢
    cases a <;> simp_all [atomRel, atomL, atomR]
  · intro a r r' h h'
    simp only [ne_atomRel] at h h'
    cases a <;> cases r <;> cases r' <;> simp_all [atomRel]

theorem ne_wfArgs1 : ∀ a j v : NE V E, Arg a j v → (AtomL a ∨ AtomR a) ∧ IsPos j ∧ IsVar v := by
  intro a j v h
  simp only [ne_arg, ne_atomL, ne_atomR, ne_isPos, ne_isVar] at h ⊢
  cases a <;> cases j <;> cases v <;> simp_all [arg, atomL, atomR, isPos, isVar]

theorem ne_wfArgs2 : ∀ a j v w : NE V E, Arg a j v → Arg a j w → v = w := by
  intro a j v w h h'
  simp only [ne_arg] at h h'
  cases a <;> cases j <;> cases v <;> cases w <;> simp_all [arg]

theorem ne_wfArgs3 : ∀ a j j' v : NE V E, Arg a j v → Lt j' j → ∃ w, Arg a j' w := by
  intro a j j' v h hlt
  simp only [ne_arg, ne_lt] at h hlt ⊢
  cases a <;> cases j <;> cases j' <;> cases v <;> simp_all [arg, lt]
  all_goals first
    | exact ⟨va _, rfl⟩
    | exact ⟨vx _, rfl⟩

theorem ne_wfNames : WFNames (NE V E) := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy h
    simp only [ne_isVar, ne_bit] at hx hy h
    cases x <;> cases y <;> simp_all [isVar]
    · rename_i l l'
      have h0 := h (pa 0)
      have h1 := h (pa 1)
      simp only [bit] at h0 h1
      clear h
      revert l l' h0 h1
      decide
    · rename_i l u
      have h0 := h (pa 0)
      have h1 := h (pa 1)
      simp only [bit] at h0 h1
      clear h
      revert l h0 h1
      decide
    · rename_i u l
      have h0 := h (pa 0)
      have h1 := h (pa 1)
      simp only [bit] at h0 h1
      clear h
      revert l h0 h1
      decide
    · rename_i u u'
      have := (h (px u)).1
      simpa [bit, eq_comm] using this
  · intro x y hx hy _
    simp only [ne_isRel] at hx hy
    cases x <;> cases y <;> simp_all [isRel]

theorem ne_wf : WF (NE V E) :=
  ⟨ne_wfSorts, ne_wfOrder, ne_wfBits,
    ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩,
    ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩,
    ne_wfAtomRel, ⟨ne_wfArgs1, ne_wfArgs2, ne_wfArgs3⟩, ne_wfNames⟩

instance : Nonempty (NE V E) := ⟨rel⟩

/-! ### Semantics -/

theorem argPos {a : NE V E} (ha : a.atomL ∨ a.atomR) (j : NE V E) :
    (∃ v, Arg a j v) ↔ ∃ p, j = pa p := by
  simp only [ne_arg]
  constructor
  · rintro ⟨v, hv⟩
    cases a <;> cases j <;> cases v <;> simp_all [arg]
  · rintro ⟨p, rfl⟩
    cases a <;> simp_all [atomL, atomR]
    · exact ⟨va _, rfl⟩
    · exact ⟨vx _, rfl⟩
    · exact ⟨va _, rfl⟩

theorem ne_wff : WFF (NE V E) := by
  refine ⟨?_, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ => by simp⟩
  intro a b r ha hb j
  have ha' := (ne_wfAtomRel.1 a r ha).1
  have hb' := (ne_wfAtomRel.1 b r hb).1
  rw [argPos (a := a) ha' j, argPos (a := b) hb' j]

theorem match_tri {G H : NE V E → NE V E → Prop} {a b : NE V E} (ha : a.atomL ∨ a.atomR)
    (hb : b.atomL ∨ b.atomR)
    (hval : ∀ p v w y z, Arg a (pa p) v → Arg b (pa p) w → G v y → H w z → y = z) :
    Match G H a b := by
  refine ⟨⟨rel, ?_, ?_⟩, fun j => by rw [argPos ha j, argPos hb j], ?_⟩
  · cases a <;> simp_all [atomL, atomR, atomRel]
  · cases b <;> simp_all [atomL, atomR, atomRel]
  · intro j v w y z hv hw hg hh
    obtain ⟨p, rfl⟩ := (argPos ha j).1 ⟨v, hv⟩
    exact hval p v w y z hv hw hg hh

theorem dirL_of_col (c : V → Fin 3) (hc : ∀ u v, E u v → c u ≠ c v) :
    DirR (fun a : NE V E => AtomL a) (fun a => AtomR a) (fun j v => HeadL j v)
      (fun j v => HeadR j v) := by
  intro H F hH _
  let h := funOf H
  have hs := funOf_spec hH
  let g : NE V E → NE V E := fun x => match x with
    | va l => h (va l)
    | vx u => h (va (c u))
    | x => x
  refine ⟨Gr g, funR_gr g, ?_, ⟨fun j => by simp, fun _ _ _ _ _ h => h.elim⟩⟩
  intro a ha
  cases a with
  | triL i =>
    refine ⟨triR i, trivial, match_tri (Or.inl trivial) (Or.inr trivial) ?_⟩
    intro p v w y z hv hw hg hh
    obtain ⟨l, rfl⟩ : ∃ l, v = va l := by cases v <;> simp_all [arg]
    obtain ⟨l', rfl⟩ : ∃ l, w = va l := by cases w <;> simp_all [arg]
    have hl : l = l' := hv.symm.trans hw
    subst hl
    have := (hs (va l) trivial z).1 hh
    simp only [Gr] at this hg
    rw [← hg, ← this]
  | edge u v huv =>
    obtain ⟨i, hi0, hi1⟩ := exists_tri (hc u v huv)
    refine ⟨triR i, trivial, match_tri (Or.inl trivial) (Or.inr trivial) ?_⟩
    intro p x w y z hx hw hg hh
    obtain ⟨t, rfl⟩ : ∃ t, x = vx t := by cases x <;> simp_all [arg]
    obtain ⟨l, rfl⟩ : ∃ l, w = va l := by cases w <;> simp_all [arg]
    have := (hs (va l) trivial z).1 hh
    simp only [Gr] at this hg
    rw [← hg, ← this]
    change h (va (c t)) = h (va l)
    have hx' : t = if p = 0 then u else v := hx
    have hw' : tri i p = l := hw
    congr 2
    rw [← hw', hx']
    fin_cases p <;> simp_all
  | _ => exact ha.elim

theorem dirR_ne :
    DirR (fun a : NE V E => AtomR a) (fun a => AtomL a) (fun j v => HeadR j v)
      (fun j v => HeadL j v) := by
  intro H F hH _
  refine ⟨H, hH, ?_, ⟨fun j => by simp, fun _ _ _ _ _ h => h.elim⟩⟩
  intro a ha
  cases a with
  | triR i =>
    refine ⟨triL i, trivial, match_tri (Or.inr trivial) (Or.inl trivial) ?_⟩
    intro p v w y z hv hw hg hh
    obtain ⟨l, rfl⟩ : ∃ l, v = va l := by cases v <;> simp_all [arg]
    obtain ⟨l', rfl⟩ : ∃ l, w = va l := by cases w <;> simp_all [arg]
    have hl : l = l' := hv.symm.trans hw
    subst hl
    exact hH.2 _ _ _ hg hh
  | _ => exact ha.elim

theorem col_of_dirL
    (d : DirR (fun a : NE V E => AtomL a) (fun a => AtomR a) (fun j v => HeadL j v)
      (fun j v => HeadR j v)) :
    ∃ c : V → Fin 3, ∀ u v, E u v → c u ≠ c v := by
  classical
  let H : NE V E → NE V E → Prop := fun x y => x = y
  let F : NE V E → NE V E → Prop := fun b u => ∃ i : Fin 6, b = triR i ∧ u = unit i.castSucc
  have hH : FunR H := ⟨fun x _ => ⟨x, rfl⟩, fun _ _ _ h h' => h.symm.trans h'⟩
  have hS : SmallR (fun a : NE V E => AtomR a) H F := by
    refine ⟨?_, ?_, ⟨unit (Fin.last 6), trivial, ?_⟩, ?_⟩
    · intro b hb
      cases b with
      | triR i => exact ⟨_, i, rfl, rfl⟩
      | _ => exact hb.elim
    · rintro b u u' ⟨i, rfl, rfl⟩ ⟨i', h, rfl⟩
      cases h
      rfl
    · rintro b u - ⟨i, rfl, rfl⟩
      refine ⟨trivial, fun h => ?_⟩
      exact Fin.castSucc_ne_last i (NE.unit.inj h)
    · rintro b b' u - - ⟨i, rfl, rfl⟩ ⟨i', rfl, h⟩
      have : i = i' := Fin.castSucc_injective _ (NE.unit.inj h)
      subst this
      refine match_tri (Or.inr trivial) (Or.inr trivial) ?_
      intro p v w y z hv hw hg hh
      rw [← hg, ← hh]
      exact ne_wfArgs2 _ _ _ _ hv hw
  obtain ⟨G, hG, hatoms, -⟩ := d H F hH hS
  have key : ∀ u v (huv : E u v), ∃ i, G (vx u) (va (tri i 0)) ∧ G (vx v) (va (tri i 1)) := by
    intro u v huv
    obtain ⟨b, hb, hm⟩ := hatoms (edge u v huv) trivial
    cases b with
    | triR i =>
      refine ⟨i, ?_, ?_⟩
      · obtain ⟨y, hy⟩ := hG.1 (vx u) trivial
        have := hm.2.2 (pa 0) (vx u) (va (tri i 0)) y _ (by simp [arg]) (by simp [arg]) hy rfl
        rwa [this] at hy
      · obtain ⟨y, hy⟩ := hG.1 (vx v) trivial
        have := hm.2.2 (pa 1) (vx v) (va (tri i 1)) y _ (by simp [arg]) (by simp [arg]) hy rfl
        rwa [this] at hy
    | _ => exact hb.elim
  let c : V → Fin 3 := fun u => if h : ∃ l, G (vx u) (va l) then Classical.choose h else 0
  have hc : ∀ u l, G (vx u) (va l) → c u = l := by
    intro u l hl
    have hex : ∃ l, G (vx u) (va l) := ⟨l, hl⟩
    have := hG.2 _ _ _ (Classical.choose_spec hex) hl
    simp only [c, dite_eq_left hex]
    cases this
    rfl
  refine ⟨c, fun u v huv => ?_⟩
  obtain ⟨i, h0, h1⟩ := key u v huv
  rw [hc u _ h0, hc v _ h1]
  exact tri_ne i

/-- **The semantics of the gadget.** -/
theorem ne_problem_iff [Finite (NE V E)] :
    problem (NE V E) ↔ ∃ c : V → Fin 3, ∀ u v, E u v → c u ≠ c v := by
  rw [problem_iff_dirR ne_wf]
  constructor
  · rintro ⟨-, d, -⟩
    exact col_of_dirL d
  · rintro ⟨c, hc⟩
    exact ⟨ne_wff, dirL_of_col c hc, dirR_ne⟩

end Gadget

end Proof
