import Proof.Gadget
import Spec
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The database encoding a graph with a gadget

For a graph on `A` (an adjacency predicate `Adj`) and a gadget `G`, the database `Ξ` has
universe `GTag × (Fin 2 → A)`:

* for each vertex `x`, the fact `(s, xx) -a-> (t, xx)`;
* for each edge `v = (v 0, v 1)` (with `v 0 ≠ v 1`), a copy of the gadget whose in-element is
  `(t, v0 v0)`, whose out-element is `(t, v1 v1)`, and whose other nodes are `(node n, v)`.

This is Definition 4.5 of the paper.
-/

namespace Res

open Problem Spec

/-- Tags of the universe of `Ξ`. -/
inductive GTag (V : Type) (c : ℕ) where
  | s
  | t
  | node (v : V)
  | bm
  | bk (j : Fin c)
  deriving DecidableEq

namespace GTag

variable {V : Type} {c : ℕ}

/-- An injection into a sum type, to get finiteness. -/
def toSum : GTag V c → Fin 3 ⊕ V ⊕ Fin c
  | s => .inl 0
  | t => .inl 1
  | node v => .inr (.inl v)
  | bm => .inl 2
  | bk j => .inr (.inr j)

theorem toSum_injective : Function.Injective (toSum (V := V) (c := c)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [toSum]

instance [Finite V] : Finite (GTag V c) := Finite.of_injective _ toSum_injective

instance : Nonempty (GTag V c) := ⟨s⟩

end GTag

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)} (G : Gadget Sg Lg)

namespace Gadget

/-- The nodes of the gadget. -/
def nodes : Finset ℕ := G.D.image Prod.fst ∪ G.D.image (fun f => f.2.2)

/-- The universe of `Ξ`. -/
abbrev M (A : Type) : Type := GTag {n // n ∈ G.nodes} G.c × (Fin 2 → A)

/-- The internal nodes of the gadget. -/
def internal (n : ℕ) : Prop := n ≠ G.sIn ∧ n ≠ G.tIn ∧ n ≠ G.sOut ∧ n ≠ G.tOut

/-- The endpoint fact `F_in`. -/
def Fin_ : Fact := (G.sIn, G.a, G.tIn)
/-- The endpoint fact `F_out`. -/
def Fout : Fact := (G.sOut, G.a, G.tOut)

variable {A : Type} (Adj : A → A → Prop) (Mk : A → Prop)

/-- An (oriented) edge of the graph. -/
def E2 (v : Fin 2 → A) : Prop := v 0 ≠ v 1 ∧ Adj (v 0) (v 1)

/-- The facts of `Ξ`. -/
def XiRel (ℓ : ℕ) : G.M A → G.M A → Prop
  | (.s, v1), (.t, v2) => ℓ = G.a ∧ v1 0 = v1 1 ∧ v2 0 = v2 1 ∧ v1 0 = v2 0
  | (.t, v1), (.node w, v2) => v1 0 = v1 1 ∧ E2 Adj v2 ∧
      (((G.tIn, ℓ, w.1) ∈ G.D ∧ v2 0 = v1 0) ∨ ((G.tOut, ℓ, w.1) ∈ G.D ∧ v2 1 = v1 0))
  | (.node u, v1), (.node w, v2) => (u.1, ℓ, w.1) ∈ G.D ∧ G.internal u.1 ∧ G.internal w.1 ∧
      v1 = v2 ∧ E2 Adj v1
  | _, _ => False

/-- The database `Ξ`. -/
def Xi : Set (ℕ × G.M A × G.M A) := {p | G.XiRel Adj p.1 p.2.1 p.2.2}

/-- The marked elements of the encoding: one per marked vertex, `c` per edge. -/
def BudRel : G.M A → Prop
  | (.bm, v) => v 0 = v 1 ∧ Mk (v 0)
  | (.bk _, v) => E2 Adj v
  | _ => False

/-- The node of `Ξ` that a node of the gadget is mapped to, in the copy of edge `v`. -/
noncomputable def phi (v : Fin 2 → A) (n : ℕ) : G.M A :=
  open Classical in
  if n = G.sIn then (.s, fun _ => v 0) else if n = G.tIn then (.t, fun _ => v 0)
  else if n = G.sOut then (.s, fun _ => v 1) else if n = G.tOut then (.t, fun _ => v 1)
  else if h : n ∈ G.nodes then (.node ⟨n, h⟩, v) else (.bm, v)

/-- The fact of `Ξ` that a fact of the gadget is mapped to. -/
noncomputable def Phi (v : Fin 2 → A) (f : Fact) : ℕ × G.M A × G.M A :=
  (f.2.1, G.phi v f.1, G.phi v f.2.2)

/-- The vertex fact of `x`. -/
def vfact (x : A) : ℕ × G.M A × G.M A := (G.a, (.s, fun _ => x), (.t, fun _ => x))

/-! ### Basic facts on gadgets -/

theorem tail_mem_nodes {f : Fact} (hf : f ∈ G.D) : f.1 ∈ G.nodes :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)

theorem head_mem_nodes {f : Fact} (hf : f ∈ G.D) : f.2.2 ∈ G.nodes :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun f : Fact => f.2.2) hf)

theorem head_internal {f : Fact} (hf : f ∈ G.D) (h1 : f ≠ G.Fin_) (h2 : f ≠ G.Fout) :
    G.internal f.2.2 := by
  refine ⟨G.head_sIn f hf, fun h => h1 (G.head_tIn f hf h), G.head_sOut f hf,
    fun h => h2 (G.head_tOut f hf h)⟩

theorem fin_ne_fout : G.Fin_ ≠ G.Fout := by
  intro h
  exact G.sIn_ne_sOut (congrArg Prod.fst h)

theorem phi_sIn (v : Fin 2 → A) : G.phi v G.sIn = (.s, fun _ => v 0) := by
  simp [phi]

theorem phi_tIn (v : Fin 2 → A) : G.phi v G.tIn = (.t, fun _ => v 0) := by
  simp [phi, G.sIn_ne_tIn.symm]

theorem phi_sOut (v : Fin 2 → A) : G.phi v G.sOut = (.s, fun _ => v 1) := by
  simp [phi, G.sIn_ne_sOut.symm, G.tIn_ne_sOut.symm]

theorem phi_tOut (v : Fin 2 → A) : G.phi v G.tOut = (.t, fun _ => v 1) := by
  simp [phi, G.sIn_ne_tOut.symm, G.tIn_ne_tOut.symm, G.sOut_ne_tOut.symm]

theorem phi_internal (v : Fin 2 → A) {n : ℕ} (hn : G.internal n) (hm : n ∈ G.nodes) :
    G.phi v n = (.node ⟨n, hm⟩, v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hn
  simp [phi, h1, h2, h3, h4, hm]

theorem Phi_fin (v : Fin 2 → A) : G.Phi v G.Fin_ = G.vfact (v 0) := by
  simp [Phi, Fin_, vfact, phi_sIn, phi_tIn]

theorem Phi_fout (v : Fin 2 → A) : G.Phi v G.Fout = G.vfact (v 1) := by
  simp [Phi, Fout, vfact, phi_sOut, phi_tOut]

theorem vfact_mem (x : A) : G.vfact x ∈ G.Xi Adj := by
  simp [vfact, Xi, XiRel]

theorem diag_eq {v : Fin 2 → A} (h : v 0 = v 1) : v = fun _ => v 0 := by
  funext i
  fin_cases i
  · rfl
  · exact h.symm

/-- The image of a gadget fact is a fact of `Ξ`. -/
theorem Phi_mem {v : Fin 2 → A} (hv : E2 Adj v) {f : Fact} (hf : f ∈ G.D) :
    G.Phi v f ∈ G.Xi Adj := by
  by_cases hfin : f = G.Fin_
  · rw [hfin, Phi_fin]
    exact G.vfact_mem Adj _
  by_cases hfout : f = G.Fout
  · rw [hfout, Phi_fout]
    exact G.vfact_mem Adj _
  have hhead := G.head_internal hf hfin hfout
  obtain ⟨n, ℓ, m⟩ := f
  have hm : m ∈ G.nodes := G.head_mem_nodes hf
  have hnm : n ∈ G.nodes := G.tail_mem_nodes hf
  simp only at hhead
  by_cases hs1 : n = G.sIn
  · exact absurd (G.tail_sIn _ hf hs1) hfin
  by_cases hs2 : n = G.sOut
  · exact absurd (G.tail_sOut _ hf hs2) hfout
  by_cases ht1 : n = G.tIn
  · subst ht1
    simp only [Xi, Phi, Set.mem_ofPred_eq, G.phi_tIn, G.phi_internal v hhead hm, XiRel]
    exact ⟨trivial, hv, Or.inl ⟨hf, trivial⟩⟩
  by_cases ht2 : n = G.tOut
  · subst ht2
    simp only [Xi, Phi, Set.mem_ofPred_eq, G.phi_tOut, G.phi_internal v hhead hm, XiRel]
    exact ⟨trivial, hv, Or.inr ⟨hf, trivial⟩⟩
  have hint : G.internal n := ⟨hs1, ht1, hs2, ht2⟩
  simp only [Xi, Phi, Set.mem_ofPred_eq, G.phi_internal v hint hnm, G.phi_internal v hhead hm,
    XiRel]
  exact ⟨hf, hint, hhead, trivial, hv⟩

/-- Walks of the gadget map to walks of `Ξ`. -/
theorem walk_hom {v : Fin 2 → A} {F : Finset Fact} {T : Set (ℕ × G.M A × G.M A)}
    (hT : ∀ f ∈ F, G.Phi v f ∈ T) :
    ∀ {n : ℕ} {w : List ℕ}, WalkFrom F n w → SWalkFrom T (G.phi v n) w
  | _, [], _ => trivial
  | _, _ :: _, ⟨m, hm, hw⟩ => ⟨G.phi v m, hT _ hm, walk_hom hT hw⟩

/-! ### Lifting walks of `Ξ` to the gadget -/

/-- The facts of the copy of edge `v` that survive in `Ξ \ R`. -/
noncomputable def surv (v : Fin 2 → A) (R : Set (ℕ × G.M A × G.M A)) : Finset Fact :=
  open Classical in G.D.filter fun f => G.Phi v f ∉ R

theorem mem_surv {v : Fin 2 → A} {R : Set (ℕ × G.M A × G.M A)} {f : Fact} :
    f ∈ G.surv v R ↔ f ∈ G.D ∧ G.Phi v f ∉ R := by
  classical
  simp [surv]

theorem lift_internal {R : Set (ℕ × G.M A × G.M A)} :
    ∀ (w : List ℕ) {v : Fin 2 → A} {n : ℕ} (_ : G.internal n) (hm : n ∈ G.nodes),
      SWalkFrom (G.Xi Adj \ R) ((.node ⟨n, hm⟩, v) : G.M A) w →
      WalkFrom (G.surv v R) n w
  | [], _, _, _, _, _ => trivial
  | ℓ :: w, v, n, hn, hm, ⟨y, hy, hw⟩ => by
    obtain ⟨hXi, hR⟩ := hy
    rcases y with ⟨ty, vy⟩
    cases ty with
    | node u =>
      simp only [Xi, Set.mem_ofPred_eq, XiRel] at hXi
      obtain ⟨hD, -, hu, rfl, -⟩ := hXi
      refine ⟨u.1, G.mem_surv.mpr ⟨hD, ?_⟩, lift_internal w hu u.2 hw⟩
      simpa [Phi, G.phi_internal v hn hm, G.phi_internal v hu u.2] using hR
    | s => simp [Xi, XiRel] at hXi
    | t => simp [Xi, XiRel] at hXi
    | bm => simp [Xi, XiRel] at hXi
    | bk j => simp [Xi, XiRel] at hXi

theorem lift_t {R : Set (ℕ × G.M A × G.M A)} {v1 : Fin 2 → A} {ℓ : ℕ} {w : List ℕ}
    (hw : SWalkFrom (G.Xi Adj \ R) ((.t, v1) : G.M A) (ℓ :: w)) :
    ∃ v, E2 Adj v ∧ ∃ n, ((n = G.tIn ∧ v 0 = v1 0) ∨ (n = G.tOut ∧ v 1 = v1 0)) ∧
      WalkFrom (G.surv v R) n (ℓ :: w) := by
  obtain ⟨y, ⟨hXi, hR⟩, hw⟩ := hw
  rcases y with ⟨ty, v2⟩
  cases ty with
  | node u =>
    simp only [Xi, Set.mem_ofPred_eq, XiRel] at hXi
    obtain ⟨hdiag, hE, hcase⟩ := hXi
    have hv1 := diag_eq hdiag
    refine ⟨v2, hE, ?_⟩
    rcases hcase with ⟨hD, h0⟩ | ⟨hD, h1⟩
    · have hu : G.internal u.1 := G.head_internal hD
        (fun h => G.sIn_ne_tIn (congrArg Prod.fst h).symm)
        (fun h => G.tIn_ne_sOut (congrArg Prod.fst h))
      refine ⟨G.tIn, Or.inl ⟨rfl, h0⟩, u.1, G.mem_surv.mpr ⟨hD, ?_⟩,
        G.lift_internal Adj w hu u.2 hw⟩
      rw [hv1] at hR
      simpa [Phi, G.phi_tIn, G.phi_internal v2 hu u.2, h0] using hR
    · have hu : G.internal u.1 := G.head_internal hD
        (fun h => G.sIn_ne_tOut (congrArg Prod.fst h).symm)
        (fun h => G.sOut_ne_tOut (congrArg Prod.fst h).symm)
      refine ⟨G.tOut, Or.inr ⟨rfl, h1⟩, u.1, G.mem_surv.mpr ⟨hD, ?_⟩,
        G.lift_internal Adj w hu u.2 hw⟩
      rw [hv1] at hR
      simpa [Phi, G.phi_tOut, G.phi_internal v2 hu u.2, h1] using hR
  | s => simp [Xi, XiRel] at hXi
  | t => simp [Xi, XiRel] at hXi
  | bm => simp [Xi, XiRel] at hXi
  | bk j => simp [Xi, XiRel] at hXi

/-- Every walk of `Ξ \ R` labeled by a word other than `[]` and `[a]` lifts to the surviving
facts of one copy of the gadget. -/
theorem lift {R : Set (ℕ × G.M A × G.M A)} {p : G.M A} {w : List ℕ}
    (hw : SWalkFrom (G.Xi Adj \ R) p w) (h0 : w ≠ []) (h1 : w ≠ [G.a]) :
    ∃ v, E2 Adj v ∧ ∃ n, WalkFrom (G.surv v R) n w := by
  obtain ⟨ℓ, w', rfl⟩ := List.exists_cons_of_ne_nil h0
  rcases p with ⟨tp, v1⟩
  cases tp with
  | s =>
    obtain ⟨y, ⟨hXi, hR⟩, hw'⟩ := hw
    rcases y with ⟨ty, v2⟩
    cases ty with
    | t =>
      simp only [Xi, Set.mem_ofPred_eq, XiRel] at hXi
      obtain ⟨hℓ, hd1, hd2, h12⟩ := hXi
      subst hℓ
      obtain ⟨ℓ', w'', rfl⟩ := List.exists_cons_of_ne_nil (show w' ≠ [] from fun h => h1 (by rw [h]))
      obtain ⟨v, hE, n, hn, hwn⟩ := G.lift_t Adj hw'
      refine ⟨v, hE, ?_⟩
      rw [diag_eq hd1, diag_eq hd2] at hR
      rcases hn with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      · refine ⟨G.sIn, G.tIn, G.mem_surv.mpr ⟨G.fin_mem, ?_⟩, hwn⟩
        have := G.Phi_fin v
        simp only [Fin_] at this
        rw [this]
        simpa [vfact, hv, h12] using hR
      · refine ⟨G.sOut, G.tOut, G.mem_surv.mpr ⟨G.fout_mem, ?_⟩, hwn⟩
        have := G.Phi_fout v
        simp only [Fout] at this
        rw [this]
        simpa [vfact, hv, h12] using hR
    | s => simp [Xi, XiRel] at hXi
    | node u => simp [Xi, XiRel] at hXi
    | bm => simp [Xi, XiRel] at hXi
    | bk j => simp [Xi, XiRel] at hXi
  | t =>
    obtain ⟨v, hE, n, -, hwn⟩ := G.lift_t Adj hw
    exact ⟨v, hE, n, hwn⟩
  | node u =>
    have hw2 := hw
    obtain ⟨y, ⟨hXi, -⟩, -⟩ := hw2
    rcases y with ⟨ty, v2⟩
    cases ty with
    | node u' =>
      simp only [Xi, Set.mem_ofPred_eq, XiRel] at hXi
      obtain ⟨-, hu, -, -, hE⟩ := hXi
      exact ⟨v1, hE, u.1, G.lift_internal Adj _ hu u.2 hw⟩
    | s => simp [Xi, XiRel] at hXi
    | t => simp [Xi, XiRel] at hXi
    | bm => simp [Xi, XiRel] at hXi
    | bk j => simp [Xi, XiRel] at hXi
  | bm =>
    obtain ⟨y, ⟨hXi, -⟩, -⟩ := hw
    simp [Xi, XiRel] at hXi
  | bk j =>
    obtain ⟨y, ⟨hXi, -⟩, -⟩ := hw
    simp [Xi, XiRel] at hXi

include G in
theorem nil_not_mem : ([] : List ℕ) ∉ Lg := fun h =>
  G.safeIn ⟨[], h, 0, trivial⟩

theorem single_not_mem : [G.a] ∉ Lg := fun h => by
  refine G.safeIn ⟨[G.a], h, G.sOut, G.tOut, ?_, trivial⟩
  refine Finset.mem_sdiff.mpr ⟨G.fout_mem, ?_⟩
  rw [Finset.mem_insert, not_or]
  exact ⟨fun h => G.fin_ne_fout h.symm, G.Sin_fout⟩

/-- **Upper bound**: removing the vertex facts of a vertex cover and, in each copy, the
removal set on the side of a covered endpoint, leaves no walk labeled by a word of `Lg`. -/
theorem xi_safe (C : A → Prop) (hC : ∀ x y, x ≠ y → Adj x y → C x ∨ C y)
    (R : Set (ℕ × G.M A × G.M A))
    (hR1 : ∀ x, C x → G.vfact x ∈ R)
    (hR2 : ∀ v, E2 Adj v → C (v 0) → ∀ f ∈ G.Sin, G.Phi v f ∈ R)
    (hR3 : ∀ v, E2 Adj v → ¬ C (v 0) → ∀ f ∈ G.Sout, G.Phi v f ∈ R) :
    ¬ SSatisfies (G.Xi Adj \ R) Lg := by
  rintro ⟨w, hwL, p, hw⟩
  have h0 : w ≠ [] := fun h => G.nil_not_mem (h ▸ hwL)
  have h1 : w ≠ [G.a] := fun h => G.single_not_mem (h ▸ hwL)
  obtain ⟨v, hE, n, hwn⟩ := G.lift Adj hw h0 h1
  by_cases hc : C (v 0)
  · refine G.safeIn ⟨w, hwL, n, walkFrom_mono ?_ hwn⟩
    intro f hf
    obtain ⟨hD, hR⟩ := G.mem_surv.mp hf
    refine Finset.mem_sdiff.mpr ⟨hD, ?_⟩
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h => hR ?_, fun h => hR (hR2 v hE hc f h)⟩
    have := G.Phi_fin v
    simp only [Fin_] at this
    rw [h, this]
    exact hR1 _ hc
  · have hc1 : C (v 1) := (hC _ _ hE.1 hE.2).resolve_left hc
    refine G.safeOut ⟨w, hwL, n, walkFrom_mono ?_ hwn⟩
    intro f hf
    obtain ⟨hD, hR⟩ := G.mem_surv.mp hf
    refine Finset.mem_sdiff.mpr ⟨hD, ?_⟩
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h => hR ?_, fun h => hR (hR3 v hE hc f h)⟩
    have := G.Phi_fout v
    simp only [Fout] at this
    rw [h, this]
    exact hR1 _ hc1

/-! ### Counting -/

section Count

open Classical

variable [Finite A]

noncomputable instance : Fintype A := Fintype.ofFinite A
noncomputable instance instFintypeM : Fintype (G.M A) := Fintype.ofFinite _

/-- The (oriented) edges of the graph. -/
noncomputable def Ed : Finset (Fin 2 → A) := Finset.univ.filter (E2 Adj)

theorem mem_Ed {v : Fin 2 → A} : v ∈ Ed Adj ↔ E2 Adj v := by simp [Ed]

/-- The marked elements, as a finset. -/
noncomputable def BudF : Finset (G.M A) := Finset.univ.filter (G.BudRel Adj Mk)

theorem BudF_card : (G.BudF Adj Mk).card =
    (Finset.univ.filter Mk).card + G.c * (Ed Adj).card := by
  have heq : G.BudF Adj Mk =
      (Finset.univ.filter Mk).image (fun x => ((.bm, fun _ => x) : G.M A)) ∪
        (Finset.univ ×ˢ Ed Adj).image (fun p => ((.bk p.1, p.2) : G.M A)) := by
    ext ⟨tg, v⟩
    simp only [BudF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_product, mem_Ed]
    cases tg with
    | bm =>
      simp only [BudRel]
      constructor
      · rintro ⟨hd, hm⟩
        exact Or.inl ⟨v 0, hm, by rw [← diag_eq hd]⟩
      · rintro (⟨x, hx, he⟩ | ⟨p, -, he⟩)
        · simp only [Prod.mk.injEq] at he
          rw [← he.2]
          exact ⟨rfl, hx⟩
        · simp at he
    | bk j =>
      simp only [BudRel]
      constructor
      · intro h
        exact Or.inr ⟨(j, v), h, rfl⟩
      · rintro (⟨x, hx, he⟩ | ⟨p, hp, he⟩)
        · simp at he
        · simp only [Prod.mk.injEq, GTag.bk.injEq] at he
          rw [← he.2]
          exact hp
    | s => simp [BudRel]
    | t => simp [BudRel]
    | node u => simp [BudRel]
  rw [heq, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  · intro p p' h
    simp only [Prod.mk.injEq, GTag.bk.injEq] at h
    exact Prod.ext h.1 h.2
  · intro x y h
    simp only [Prod.mk.injEq] at h
    exact congrFun h.2 0
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp hx'
    simp at he

theorem bud_ncard : {x : G.M A | G.BudRel Adj Mk x}.ncard =
    {x | Mk x}.ncard + G.c * (Ed Adj).card := by
  have h1 : {x : G.M A | G.BudRel Adj Mk x}.ncard = (G.BudF Adj Mk).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [BudF]
  have h2 : {x | Mk x}.ncard = (Finset.univ.filter Mk).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [h1, h2, BudF_card]

theorem Xi_finite : (G.Xi Adj).Finite := by
  refine Set.Finite.subset ((insert G.a (G.D.image fun f => f.2.1)) ×ˢ
    (Finset.univ : Finset (G.M A × G.M A))).finite_toSet ?_
  rintro ⟨ℓ, p, p'⟩ h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_image, Finset.coe_univ, Set.mem_univ, and_true]
  rcases p with ⟨tp, v1⟩
  rcases p' with ⟨tp', v2⟩
  simp only [Xi, Set.mem_ofPred_eq] at h
  cases tp <;> cases tp' <;> simp only [XiRel] at h
  · exact Or.inl h.1
  · rcases h.2.2 with ⟨hD, -⟩ | ⟨hD, -⟩
    · exact Or.inr ⟨_, hD, rfl⟩
    · exact Or.inr ⟨_, hD, rfl⟩
  · exact Or.inr ⟨_, h.1, rfl⟩

omit [Finite A] in
/-- Some fact of an `Lg`-walk of the copy of edge `v` is removed. -/
theorem hit {R : Set (ℕ × G.M A × G.M A)} (hsafe : ¬ SSatisfies (G.Xi Adj \ R) Lg)
    {v : Fin 2 → A} (hE : E2 Adj v) {F : Finset Fact} (hF : F ⊆ G.D)
    (hw : ∃ n, ∃ w ∈ Lg, WalkFrom F n w) : ∃ f ∈ F, G.Phi v f ∈ R := by
  by_contra hno
  push Not at hno
  obtain ⟨n, w, hwL, hwalk⟩ := hw
  exact hsafe ⟨w, hwL, _, G.walk_hom (T := G.Xi Adj \ R)
    (fun f hf => ⟨G.Phi_mem Adj hE (hF hf), hno f hf⟩) hwalk⟩

/-- The removed internal facts of the copy of edge `v`. -/
noncomputable def IntR (R : Set (ℕ × G.M A × G.M A)) (v : Fin 2 → A) : Finset Fact :=
  G.D.filter fun f => f ≠ G.Fin_ ∧ f ≠ G.Fout ∧ G.Phi v f ∈ R

omit [Finite A] in
theorem IntR_ge {R : Set (ℕ × G.M A × G.M A)} (hsafe : ¬ SSatisfies (G.Xi Adj \ R) Lg)
    {v : Fin 2 → A} (hE : E2 Adj v) : G.c ≤ (G.IntR R v).card := by
  have hch : ∀ j : Fin G.c, ∃ f ∈ G.packB j, G.Phi v f ∈ R :=
    fun j => G.hit Adj hsafe hE (G.packB_sub j) (G.packB_walk j)
  choose f hf hfR using hch
  have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := G.IntR R v) ?_ ?_
  · simpa using this
  · intro j _
    simp only [IntR, Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨G.packB_sub j (hf j), fun h => G.packB_fin j ?_, fun h => G.packB_fout j ?_, hfR j⟩
    · have := hf j
      rw [h] at this
      exact this
    · have := hf j
      rw [h] at this
      exact this
  · intro j _ j' _ hjj
    by_contra hne
    exact Finset.disjoint_left.mp (G.packB_disj j j' hne) (hf j) (hjj ▸ hf j')

omit [Finite A] in
theorem IntR_ge_succ {R : Set (ℕ × G.M A × G.M A)} (hsafe : ¬ SSatisfies (G.Xi Adj \ R) Lg)
    {v : Fin 2 → A} (hE : E2 Adj v) (h0 : G.vfact (v 0) ∉ R) (h1 : G.vfact (v 1) ∉ R) :
    G.c + 1 ≤ (G.IntR R v).card := by
  have hch : ∀ j : Fin (G.c + 1), ∃ f ∈ G.packA j, G.Phi v f ∈ R :=
    fun j => G.hit Adj hsafe hE (G.packA_sub j) (G.packA_walk j)
  choose f hf hfR using hch
  have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := G.IntR R v) ?_ ?_
  · simpa using this
  · intro j _
    simp only [IntR, Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨G.packA_sub j (hf j), fun h => h0 ?_, fun h => h1 ?_, hfR j⟩
    · rw [← G.Phi_fin v, ← h]; exact hfR j
    · rw [← G.Phi_fout v, ← h]; exact hfR j
  · intro j _ j' _ hjj
    by_contra hne
    exact Finset.disjoint_left.mp (G.packA_disj j j' hne) (hf j) (hjj ▸ hf j')

end Count

section Main

open Classical

theorem vfact_injective : Function.Injective (G.vfact (A := A)) := by
  intro x y h
  simp only [vfact, Prod.mk.injEq] at h
  exact congrFun h.2.1.2 0

/-- The tail of an internal fact. -/
theorem tail_cases {f : Fact} (hf : f ∈ G.D) (h1 : f ≠ G.Fin_) (h2 : f ≠ G.Fout) :
    f.1 = G.tIn ∨ f.1 = G.tOut ∨ G.internal f.1 := by
  by_cases a1 : f.1 = G.tIn
  · exact Or.inl a1
  by_cases a2 : f.1 = G.tOut
  · exact Or.inr (Or.inl a2)
  refine Or.inr (Or.inr ⟨fun h => h1 (G.tail_sIn f hf h), a1, fun h => h2 (G.tail_sOut f hf h), a2⟩)

theorem Phi_head {v : Fin 2 → A} {f : Fact} (hf : f ∈ G.D) (h1 : f ≠ G.Fin_) (h2 : f ≠ G.Fout) :
    (G.Phi v f).2.2 = (.node ⟨f.2.2, G.head_mem_nodes hf⟩, v) :=
  G.phi_internal v (G.head_internal hf h1 h2) _

theorem Phi_inj {v v' : Fin 2 → A} (hv : E2 Adj v) {f f' : Fact} (hf : f ∈ G.D) (h1 : f ≠ G.Fin_)
    (h2 : f ≠ G.Fout) (hf' : f' ∈ G.D) (h1' : f' ≠ G.Fin_) (h2' : f' ≠ G.Fout)
    (h : G.Phi v f = G.Phi v' f') : v = v' ∧ f = f' := by
  have hh := congrArg (fun p => p.2.2) h
  rw [G.Phi_head hf h1 h2, G.Phi_head hf' h1' h2'] at hh
  simp only [Prod.mk.injEq, GTag.node.injEq, Subtype.mk.injEq] at hh
  obtain ⟨hhead, rfl⟩ := hh
  refine ⟨rfl, ?_⟩
  have hl : f.2.1 = f'.2.1 := congrArg (fun p => p.1) h
  have ht : G.phi v f.1 = G.phi v f'.1 := congrArg (fun p => p.2.1) h
  have htail : f.1 = f'.1 := by
    have hne : (fun _ : Fin 2 => v 0) ≠ fun _ => v 1 := fun e => hv.1 (congrFun e 0)
    rcases G.tail_cases hf h1 h2 with a | a | a <;>
      rcases G.tail_cases hf' h1' h2' with b | b | b
    · rw [a, b]
    · rw [a, b, G.phi_tIn, G.phi_tOut] at ht
      simp only [Prod.mk.injEq, true_and] at ht
      exact absurd ht hne
    · rw [a, G.phi_tIn, G.phi_internal v b (G.tail_mem_nodes hf')] at ht
      simp at ht
    · rw [a, b, G.phi_tIn, G.phi_tOut] at ht
      simp only [Prod.mk.injEq, true_and] at ht
      exact absurd ht.symm hne
    · rw [a, b]
    · rw [a, G.phi_tOut, G.phi_internal v b (G.tail_mem_nodes hf')] at ht
      simp at ht
    · rw [b, G.phi_tIn, G.phi_internal v a (G.tail_mem_nodes hf)] at ht
      simp at ht
    · rw [b, G.phi_tOut, G.phi_internal v a (G.tail_mem_nodes hf)] at ht
      simp at ht
    · rw [G.phi_internal v a (G.tail_mem_nodes hf),
        G.phi_internal v b (G.tail_mem_nodes hf')] at ht
      simpa using ht
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := f'
  simp only at htail hl hhead
  rw [htail, hl, hhead]

theorem vfact_ne_Phi {v : Fin 2 → A} {f : Fact} (hf : f ∈ G.D) (h1 : f ≠ G.Fin_)
    (h2 : f ≠ G.Fout) (x : A) : G.vfact x ≠ G.Phi v f := by
  intro h
  have hh := congrArg (fun p => p.2.2) h
  rw [G.Phi_head hf h1 h2] at hh
  simp [vfact] at hh

variable [Finite A]

/-- **Lower bound**: a small contingency set of `Ξ` yields a small vertex cover. -/
theorem xi_lower {R : Set (ℕ × G.M A × G.M A)} (hRsub : R ⊆ G.Xi Adj)
    (hsafe : ¬ SSatisfies (G.Xi Adj \ R) Lg)
    (hcard : R.ncard ≤ {x : G.M A | G.BudRel Adj Mk x}.ncard) :
    DescriptiveComplexity.CoverOn Adj Mk := by
  have hRfin : R.Finite := (G.Xi_finite Adj).subset hRsub
  set Rf := hRfin.toFinset with hRf
  have hRcard : R.ncard = Rf.card := Set.ncard_eq_toFinset_card R hRfin
  set VF : Finset A := Finset.univ.filter fun x => G.vfact x ∈ R with hVF
  set Bad : Finset (Fin 2 → A) :=
    (Ed Adj).filter fun v => G.vfact (v 0) ∉ R ∧ G.vfact (v 1) ∉ R with hBad
  refine ⟨fun x => G.vfact x ∈ R ∨ ∃ v ∈ Bad, v 0 = x, ?_, ?_⟩
  · intro x y hxy hadj
    by_cases hx : G.vfact x ∈ R
    · exact Or.inl (Or.inl hx)
    by_cases hy : G.vfact y ∈ R
    · exact Or.inr (Or.inl hy)
    refine Or.inl (Or.inr ⟨![x, y], ?_, rfl⟩)
    simp only [hBad, Finset.mem_filter, mem_Ed]
    exact ⟨⟨hxy, hadj⟩, hx, hy⟩
  · -- counting
    beta_reduce
    have hC : {x | G.vfact x ∈ R ∨ ∃ v ∈ Bad, v 0 = x} = ↑(VF ∪ Bad.image (· 0)) := by
      ext x
      simp [hVF, eq_comm]
    have hCcard : {x | G.vfact x ∈ R ∨ ∃ v ∈ Bad, v 0 = x}.ncard ≤ VF.card + Bad.card := by
      rw [hC, Set.ncard_coe_finset]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    -- the removed facts, counted
    have hkey : VF.card + ∑ v ∈ Ed Adj, (G.IntR R v).card ≤ Rf.card := by
      rw [← Finset.card_sigma]
      have hdisj : Disjoint (VF.image G.vfact)
          (((Ed Adj).sigma fun v => G.IntR R v).image fun p => G.Phi p.1 p.2) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨⟨v, f⟩, hp, he⟩ := Finset.mem_image.mp hy'
        simp only [Finset.mem_sigma, IntR, Finset.mem_filter] at hp
        exact G.vfact_ne_Phi hp.2.1 hp.2.2.1 hp.2.2.2.1 x he.symm
      have hsub : VF.image G.vfact ∪
          (((Ed Adj).sigma fun v => G.IntR R v).image fun p => G.Phi p.1 p.2) ⊆ Rf := by
        intro y hy
        rw [hRf, Set.Finite.mem_toFinset]
        rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          simpa [hVF] using hx
        · obtain ⟨⟨v, f⟩, hp, rfl⟩ := Finset.mem_image.mp hy
          simp only [Finset.mem_sigma, IntR, Finset.mem_filter] at hp
          exact hp.2.2.2.2
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ G.vfact_injective,
        Finset.card_image_of_injOn] at this
      · exact this
      · rintro ⟨v, f⟩ hp ⟨v', f'⟩ hp' he
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, IntR,
          Finset.mem_filter, mem_Ed] at hp hp'
        obtain ⟨rfl, rfl⟩ := G.Phi_inj Adj hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp'.2.1 hp'.2.2.1
          hp'.2.2.2.1 he
        rfl
    have hsum : G.c * (Ed Adj).card + Bad.card ≤ ∑ v ∈ Ed Adj, (G.IntR R v).card := by
      have : ∑ v ∈ Ed Adj, (G.c + if v ∈ Bad then 1 else 0) ≤ ∑ v ∈ Ed Adj, (G.IntR R v).card := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hE := (mem_Ed Adj).mp hv
        split_ifs with hb
        · simp only [hBad, Finset.mem_filter] at hb
          exact G.IntR_ge_succ Adj hsafe hE hb.2.1 hb.2.2
        · simpa using G.IntR_ge Adj hsafe hE
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole] at this
      have hB : ((Ed Adj).filter fun v => v ∈ Bad) = Bad := by
        ext v
        simp only [Finset.mem_filter, hBad]
        tauto
      rw [hB, mul_comm] at this
      simpa using this
    have hbud := G.bud_ncard Adj Mk
    omega

/-- **Upper bound**: a small vertex cover yields a small contingency set of `Ξ`. -/
theorem xi_upper (hcov : DescriptiveComplexity.CoverOn Adj Mk) :
    ∃ R ⊆ G.Xi Adj, ¬ SSatisfies (G.Xi Adj \ R) Lg ∧
      R.ncard ≤ {x : G.M A | G.BudRel Adj Mk x}.ncard := by
  obtain ⟨C, hC, hCcard⟩ := hcov
  set S0 : Finset (ℕ × G.M A × G.M A) := (Finset.univ.filter C).image G.vfact with hS0
  set S1 : Finset (ℕ × G.M A × G.M A) :=
    ((Ed Adj).filter fun v => C (v 0)).biUnion fun v => G.Sin.image (G.Phi v) with hS1
  set S2 : Finset (ℕ × G.M A × G.M A) :=
    ((Ed Adj).filter fun v => ¬ C (v 0)).biUnion fun v => G.Sout.image (G.Phi v) with hS2
  refine ⟨↑(S0 ∪ S1 ∪ S2), ?_, ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      exact G.vfact_mem Adj x
    · obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
      exact G.Phi_mem Adj ((mem_Ed Adj).mp (Finset.mem_filter.mp hv).1) (G.Sin_sub hf)
    · obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
      exact G.Phi_mem Adj ((mem_Ed Adj).mp (Finset.mem_filter.mp hv).1) (G.Sout_sub hf)
  · refine G.xi_safe Adj C hC _ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨x, by simpa using hx, rfl⟩))
    · intro v hv hc f hf
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      refine Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨v, ?_, Finset.mem_image.mpr ⟨f, hf, rfl⟩⟩))
      simp [mem_Ed, hv, hc]
    · intro v hv hc f hf
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      refine Or.inr (Finset.mem_biUnion.mpr ⟨v, ?_, Finset.mem_image.mpr ⟨f, hf, rfl⟩⟩)
      simp [mem_Ed, hv, hc]
  · rw [Set.ncard_coe_finset, G.bud_ncard Adj Mk]
    have h0 : S0.card ≤ {x | C x}.ncard := by
      refine Finset.card_image_le.trans ?_
      rw [← Set.ncard_coe_finset]
      exact le_of_eq (by congr 1; ext x; simp)
    have h1 : S1.card ≤ ((Ed Adj).filter fun v => C (v 0)).card * G.c := by
      refine Finset.card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v _ => Finset.card_image_le.trans G.Sin_card
    have h2 : S2.card ≤ ((Ed Adj).filter fun v => ¬ C (v 0)).card * G.c := by
      refine Finset.card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v _ => Finset.card_image_le.trans G.Sout_card
    have h3 := Finset.card_filter_add_card_filter_not (s := Ed Adj) (fun v => C (v 0))
    have h4 := Finset.card_union_le (S0 ∪ S1) S2
    have h5 := Finset.card_union_le S0 S1
    nlinarith

end Main

end Gadget

end Res
