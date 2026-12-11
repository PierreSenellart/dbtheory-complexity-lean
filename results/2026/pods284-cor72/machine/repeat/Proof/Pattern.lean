import Proof.Shift

/-!
# A non-hierarchical pattern, and the bipartite databases built on it

A CQ that is not all-hierarchical has variables `x`, `y` and atoms `α_x ∋ x` (without `y`),
`α_y ∋ y` (without `x`) and `α_xy ∋ x, y` (`Pattern`). Following the reduction from
`q_RST() ← R(x), S(x, y), T(y)` to every non-hierarchical self-join-free CQ (Livshits et al., used
in Theorem 3.1 and Lemma E.1 of the paper), we embed bipartite structures in `Q`: the facts of
`α_x` play the role of `R`, those of `α_y` the role of `T`, and every other atom gets one
exogenous fact per edge, obtained by mapping `x, y` to the endpoints and every other variable to
`0` (`BInput.inst`).
-/

namespace Problem

open Finset

/-- A witness that `Q` is not hierarchical with respect to its variables. -/
structure Pattern (Q : CQ) where
  x : ℕ
  y : ℕ
  ax : Atom
  ay : Atom
  axy : Atom
  ax_mem : ax ∈ Q.body
  ay_mem : ay ∈ Q.body
  axy_mem : axy ∈ Q.body
  x_ax : Term.var x ∈ ax.args
  y_ax : Term.var y ∉ ax.args
  y_ay : Term.var y ∈ ay.args
  x_ay : Term.var x ∉ ay.args
  x_axy : Term.var x ∈ axy.args
  y_axy : Term.var y ∈ axy.args

theorem exists_pattern (Q : CQ) (hQ : ¬ Q.AllHierarchical) : Nonempty (Pattern Q) := by
  simp only [CQ.AllHierarchical, CQ.HierarchicalWrt, not_forall, not_or] at hQ
  obtain ⟨x, -, y, -, hxy, hyx, hdis⟩ := hQ
  obtain ⟨ax, hax, hax'⟩ := Set.not_subset.1 hxy
  obtain ⟨ay, hay, hay'⟩ := Set.not_subset.1 hyx
  obtain ⟨axy, hx, hy⟩ := Set.not_disjoint_iff.1 hdis
  simp only [CQ.atomsOf, Set.mem_setOf_eq, not_and] at hax hax' hay hay' hx hy
  exact ⟨⟨x, y, ax, ay, axy, hax.1, hay.1, hx.1, hax.2, hax' hax.1, hay.2, hay' hay.1, hx.2, hy.2⟩⟩

theorem Atom.ground_eq_ground_iff {a : Atom} {h h' : ℕ → Const} :
    a.ground h = a.ground h' ↔ ∀ z, Term.var z ∈ a.args → h z = h' z := by
  constructor
  · intro he z hz
    simp only [Atom.ground, Fact.mk.injEq, true_and] at he
    have := (List.map_inj_left.1 he) _ hz
    simpa [Term.eval] using this
  · exact Atom.ground_congr

namespace Pattern

variable {Q : CQ} (pt : Pattern Q)

theorem x_ne_y : pt.x ≠ pt.y := fun h => pt.y_ax (h ▸ pt.x_ax)

theorem ax_ne_ay : pt.ax ≠ pt.ay := fun h => pt.y_ax (h ▸ pt.y_ay)
theorem axy_ne_ax : pt.axy ≠ pt.ax := fun h => pt.y_ax (h ▸ pt.y_axy)
theorem axy_ne_ay : pt.axy ≠ pt.ay := fun h => pt.x_ay (h ▸ pt.x_axy)

/-- The assignment `x ↦ u`, `y ↦ w`, every other variable `↦ 0`. -/
def g (u w : ℚ) (v : ℕ) : ℚ := if v = pt.x then u else if v = pt.y then w else 0

@[simp] theorem g_x (u w : ℚ) : pt.g u w pt.x = u := by simp [g]
@[simp] theorem g_y (u w : ℚ) : pt.g u w pt.y = w := by simp [g, pt.x_ne_y.symm]
theorem g_other (u w : ℚ) {v : ℕ} (hx : v ≠ pt.x) (hy : v ≠ pt.y) : pt.g u w v = 0 := by
  simp [g, hx, hy]

/-- The fact `R(u)`. -/
def Rf (u : ℚ) : Fact := pt.ax.ground (pt.g u 0)
/-- The fact `T(w)`. -/
def Tf (w : ℚ) : Fact := pt.ay.ground (pt.g 0 w)

theorem ax_ground_g (u w : ℚ) : pt.ax.ground (pt.g u w) = pt.Rf u := by
  refine Atom.ground_congr fun z hz => ?_
  by_cases hzx : z = pt.x
  · subst hzx; simp
  · have hzy : z ≠ pt.y := fun h => pt.y_ax (h ▸ hz)
    rw [g_other _ _ _ hzx hzy, g_other _ _ _ hzx hzy]

theorem ay_ground_g (u w : ℚ) : pt.ay.ground (pt.g u w) = pt.Tf w := by
  refine Atom.ground_congr fun z hz => ?_
  by_cases hzy : z = pt.y
  · subst hzy; simp
  · have hzx : z ≠ pt.x := fun h => pt.x_ay (h ▸ hz)
    rw [g_other _ _ _ hzx hzy, g_other _ _ _ hzx hzy]

theorem Rf_injective : Function.Injective pt.Rf := by
  intro u u' h
  have := (Atom.ground_eq_ground_iff.1 h) pt.x pt.x_ax
  simpa using this

theorem Tf_injective : Function.Injective pt.Tf := by
  intro w w' h
  have := (Atom.ground_eq_ground_iff.1 h) pt.y pt.y_ay
  simpa using this

/-- The atoms other than `α_x` and `α_y`. -/
def others : List Atom := Q.body.filter fun a => decide (a ≠ pt.ax ∧ a ≠ pt.ay)

theorem mem_others {a : Atom} : a ∈ pt.others ↔ a ∈ Q.body ∧ a ≠ pt.ax ∧ a ≠ pt.ay := by
  simp [others]

theorem axy_mem_others : pt.axy ∈ pt.others :=
  pt.mem_others.2 ⟨pt.axy_mem, pt.axy_ne_ax, pt.axy_ne_ay⟩

/-- The exogenous facts of the atoms other than `α_x`, `α_y`, one per edge and atom. -/
def edgeFacts (edges : List (ℚ × ℚ)) : List Fact :=
  pt.others.flatMap fun β => edges.map fun e => β.ground (pt.g e.1 e.2)

theorem mem_edgeFacts {edges : List (ℚ × ℚ)} {F : Fact} :
    F ∈ pt.edgeFacts edges ↔ ∃ β ∈ pt.others, ∃ e ∈ edges, F = β.ground (pt.g e.1 e.2) := by
  simp only [edgeFacts, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨β, hβ, e, he, rfl⟩; exact ⟨β, hβ, e, he, rfl⟩
  · rintro ⟨β, hβ, e, he, rfl⟩; exact ⟨β, hβ, e, he, rfl⟩

end Pattern

/-- The data of a bipartite database: the values of `x` in the endogenous `R`-facts and in the
single exogenous `R`-fact, the values of `y` in the endogenous `T`-facts other than the fact
`f = T(yf)`, and the edges. -/
structure BInput where
  xs : List ℚ
  x0 : ℚ
  ys : List ℚ
  yf : ℚ
  edges : List (ℚ × ℚ)

namespace BInput

variable {Q : CQ} (pt : Pattern Q) (b : BInput)

/-- The database `D` and the fact `f`. -/
def inst : Instance where
  endo := b.xs.map pt.Rf ++ (b.yf :: b.ys).map pt.Tf
  exo := pt.Rf b.x0 :: pt.edgeFacts b.edges
  fact := pt.Tf b.yf

/-- Every fact of the database is a grounding of an atom of `Q` by some `g u w`. -/
theorem exists_ground {F : Fact} (hF : F ∈ (b.inst pt).endo ++ (b.inst pt).exo) :
    ∃ β ∈ Q.body, ∃ u w, F = β.ground (pt.g u w) ∧ (β = pt.ax → u ∈ b.x0 :: b.xs) ∧
      (β = pt.ay → w ∈ b.yf :: b.ys) ∧ (β ≠ pt.ax → β ≠ pt.ay → (u, w) ∈ b.edges) := by
  simp only [inst, List.mem_append, List.mem_map, List.mem_cons] at hF
  rcases hF with (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩) | (rfl | hF)
  · exact ⟨pt.ax, pt.ax_mem, u, 0, (pt.ax_ground_g u 0).symm, fun _ => by simp [hu],
      fun h => absurd h pt.ax_ne_ay, fun h => absurd rfl h⟩
  · refine ⟨pt.ay, pt.ay_mem, 0, w, (pt.ay_ground_g 0 w).symm, fun h => absurd h.symm pt.ax_ne_ay,
      fun _ => ?_, fun _ h => absurd rfl h⟩
    simpa using hw
  · exact ⟨pt.ax, pt.ax_mem, b.x0, 0, (pt.ax_ground_g _ 0).symm, fun _ => by simp,
      fun h => absurd h pt.ax_ne_ay, fun h => absurd rfl h⟩
  · obtain ⟨β, hβ, e, he, rfl⟩ := pt.mem_edgeFacts.1 hF
    have hβ' := pt.mem_others.1 hβ
    exact ⟨β, hβ'.1, e.1, e.2, rfl, fun h => absurd h hβ'.2.1, fun h => absurd h hβ'.2.2,
      fun _ _ => he⟩

/-- The database as a finite set. -/
def db : Finset Fact := ((b.inst pt).endo ++ (b.inst pt).exo).toFinset

/-- **Homomorphisms into a subset of the bipartite database** come from edges. -/
theorem hom_eq {Q' : Param} (hQ : Q'.query = Q) {E : Finset Fact} (hE : E ⊆ b.db pt)
    {h : ℕ → Const} (hh : ∀ a ∈ Q.body, a.ground h ∈ E) :
    ∃ e ∈ b.edges, ∀ z ∈ Q.bodyVars, h z = pt.g e.1 e.2 z := by
  subst hQ
  have hrel : ∀ {a β : Atom}, a ∈ Q'.query.body → β ∈ Q'.query.body →
      ∀ {h' : ℕ → Const}, a.ground h = β.ground h' → a = β ∧ ∀ z, Term.var z ∈ a.args → h z = h' z :=
    fun {a β} ha hβ {h'} he => by
      have hr : a.rel = β.rel := congrArg Fact.rel he
      obtain rfl := Q'.atom_eq_of_rel_eq ha hβ hr
      exact ⟨rfl, Atom.ground_eq_ground_iff.1 he⟩
  have hmem : ∀ a ∈ Q'.query.body, a.ground h ∈ (b.inst pt).endo ++ (b.inst pt).exo :=
    fun a ha => List.mem_toFinset.1 (hE (hh a ha))
  obtain ⟨β, hβ, u, w, he, -, -, hedge⟩ := b.exists_ground pt (hmem _ pt.axy_mem)
  obtain ⟨rfl, hagree⟩ := hrel pt.axy_mem hβ he
  refine ⟨(u, w), hedge pt.axy_ne_ax pt.axy_ne_ay, fun z hz => ?_⟩
  by_cases hzx : z = pt.x
  · subst hzx; simpa using hagree _ pt.x_axy
  by_cases hzy : z = pt.y
  · subst hzy; simpa using hagree _ pt.y_axy
  rw [pt.g_other _ _ hzx hzy]
  obtain ⟨a, ha, hza⟩ := mem_bodyVars_iff.1 hz
  obtain ⟨β', hβ', u', w', he', -⟩ := b.exists_ground pt (hmem a ha)
  obtain ⟨rfl, hagree'⟩ := hrel ha hβ' he'
  rw [hagree' z hza, pt.g_other _ _ hzx hzy]

end BInput

end Problem
