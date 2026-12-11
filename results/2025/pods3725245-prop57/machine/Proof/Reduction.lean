import Proof.Gadget
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from vertex cover

Given a graph with distinct declared vertices `dv` (`n0` of them) and the list `E` of declared
edges between distinct vertices (`m` of them), we build the database of the gadget layout of the
graph obtained by subdividing every edge `(u, v)` (number `i`) as `u → aᵢ → bᵢ ← v`:

* light vertices: `idx u < n0` for the vertices, `aᵢ = n0 + 2i`, `bᵢ = n0 + 2i + 1`;
* gadget `3i` joins `u` to `aᵢ` (kind `Y`), gadget `3i+1` joins `aᵢ` to `bᵢ` (kind `X`),
  gadget `3i+2` joins `v` to `bᵢ` (kind `Y`);
* `N = n0 + m + 1` copies of each heavy path;
* the threshold is `k + m`.
-/

namespace Proof

open Problem Cslib.Complexity

section Defs

variable (x : VertexCoverInstance)

/-- The distinct declared vertices. -/
def dv : List ℕ := x.graph.distinctVertices
/-- Their number. -/
def n0 : ℕ := (dv x).length
/-- The declared edges between distinct vertices. -/
def edgesE : List (ℕ × ℕ) := (VertexCover.declaredEdges x.graph).filter (fun e => e.1 ≠ e.2)
/-- Their number. -/
def mE : ℕ := (edgesE x).length
/-- Index of a vertex. -/
def idx (u : ℕ) : ℕ := (dv x).idxOf u
/-- Endpoints of edge `i`. -/
def eu (i : ℕ) : ℕ := ((edgesE x).getD i (0, 0)).1
def ev (i : ℕ) : ℕ := ((edgesE x).getD i (0, 0)).2
/-- Subdivision vertices. -/
def aI (i : ℕ) : ℕ := n0 x + 2 * i
def bI (i : ℕ) : ℕ := n0 x + 2 * i + 1
/-- Number of light vertices. -/
def nW : ℕ := n0 x + 2 * mE x
/-- The threshold of the produced instance. -/
def kK : ℕ := x.k + mE x

/-- The layout. -/
def lay : Layout where
  G := 3 * mE x
  N := n0 x + mE x + 1
  src g := if g % 3 = 0 then idx x (eu x (g / 3)) else if g % 3 = 1 then aI x (g / 3)
    else idx x (ev x (g / 3))
  dst g := if g % 3 = 0 then aI x (g / 3) else bI x (g / 3)
  kind g := decide (g % 3 = 1)

end Defs

/-! ### Node and fact numbering -/

def num : Nd → ℕ
  | Nd.s w => Nat.pair 0 w
  | Nd.t w => Nat.pair 1 w
  | Nd.p g j i => Nat.pair 2 (Nat.pair g (Nat.pair j i))
  | Nd.m g j i => Nat.pair 3 (Nat.pair g (Nat.pair j i))
  | Nd.q g j i => Nat.pair 4 (Nat.pair g (Nat.pair j i))

theorem num_inj {A B : Nd} (h : num A = num B) : A = B := by
  cases A <;> cases B <;> simp_all [num, Nat.pair_eq_pair]

def encF {n : ℕ} (F : Nd × Fin n × Nd) : ℕ × ℕ × ℕ := (num F.1, F.2.1.val, num F.2.2)

theorem encF_inj {n : ℕ} {F F' : Nd × Fin n × Nd} (h : encF F = encF F') : F = F' := by
  obtain ⟨A, a, B⟩ := F
  obtain ⟨A', a', B'⟩ := F'
  simp only [encF, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [num_inj h1, num_inj h3, Fin.val_inj.mp h2]

/-! ### Transfer of walks -/

theorem transfer_fwd {n : ℕ} {Dabs : Set (Nd × Fin n × Nd)} {DB : Database}
    (h : ∀ F ∈ Dabs, encF F ∈ DB) :
    ∀ (ω : List (Fin n)) (A : Nd), AW Dabs A ω → HasWalkFrom DB (num A) (ω.map Fin.val) := by
  intro ω
  induction ω with
  | nil => intros; trivial
  | cons a ω ih =>
    rintro A ⟨B, hF, hw⟩
    exact ⟨num B, h _ hF, ih B hw⟩

theorem transfer_back {n : ℕ} {Dabs : Set (Nd × Fin n × Nd)} {DB : Database}
    (h : ∀ y ∈ DB, ∃ F ∈ Dabs, y = encF F) :
    ∀ (ω : List (Fin n)) (A : Nd), HasWalkFrom DB (num A) (ω.map Fin.val) → AW Dabs A ω := by
  intro ω
  induction ω with
  | nil => intros; trivial
  | cons a ω ih =>
    rintro A ⟨v', hv, hw⟩
    obtain ⟨⟨A', a', B'⟩, hF, he⟩ := h _ hv
    simp only [encF, Prod.mk.injEq] at he
    obtain ⟨h1, h2, rfl⟩ := he
    obtain rfl := num_inj h1
    obtain rfl := Fin.val_inj.mp h2
    exact ⟨B', hF, ih B' hw⟩

theorem satisfies_back {n : ℕ} {L : Set (List (Fin n))} (hε : [] ∉ L)
    {Dabs : Set (Nd × Fin n × Nd)} {DB : Database}
    (h : ∀ y ∈ DB, ∃ F ∈ Dabs, y = encF F) (hs : Satisfies L DB) :
    ∃ A ω, ω ∈ L ∧ AW Dabs A ω := by
  obtain ⟨ω, hω, v, hw⟩ := hs
  rcases ω with _ | ⟨a, ω⟩
  · exact absurd hω hε
  · obtain ⟨v', hv, hw'⟩ := hw
    obtain ⟨⟨A', a', B'⟩, hF, he⟩ := h _ hv
    simp only [encF, Prod.mk.injEq] at he
    obtain ⟨rfl, -, -⟩ := he
    exact ⟨A', a :: ω, hω, transfer_back h _ A' ⟨v', hv, hw'⟩⟩

/-! ### The database -/

section DB

variable {n : ℕ} {L : Set (List (Fin n))} (D : GadgetData L) (Λ : Layout)

def copyList (g j : ℕ) : List (Nd × Fin n × Nd) :=
  ((List.range (Pw D Λ g).length).map (factP D Λ g j)) ++
    ((List.range D.μ.length).map (factM D Λ g j)) ++
      ((List.range (Qw D Λ g).length).map (factQ D Λ g j))

def absList (W : ℕ) : List (Nd × Fin n × Nd) :=
  (List.range W).map (light D) ++
    (List.range Λ.G).flatMap fun g => (List.range Λ.N).flatMap fun j => copyList D Λ g j

theorem mem_copyList {g j : ℕ} {F : Nd × Fin n × Nd} :
    F ∈ copyList D Λ g j ↔ InCopy D Λ g j F := by
  simp only [copyList, List.mem_append, List.mem_map, List.mem_range, InCopy]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    · exact Or.inr ⟨i, hi, rfl⟩

theorem mem_absList {W : ℕ} {F : Nd × Fin n × Nd} :
    F ∈ absList D Λ W ↔ (∃ w < W, F = light D w) ∨ IsHeavy D Λ F := by
  simp only [absList, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    mem_copyList, IsHeavy]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨g, hg, j, hj, h⟩)
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨g, hg, j, hj, h⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨g, hg, j, hj, h⟩)
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨g, hg, j, hj, h⟩

/-- The database. -/
def dbOf (W : ℕ) : Database := ((absList D Λ W).map encF).toFinset

theorem mem_dbOf {W : ℕ} {y : ℕ × ℕ × ℕ} :
    y ∈ dbOf D Λ W ↔ ∃ F, ((∃ w < W, F = light D w) ∨ IsHeavy D Λ F) ∧ y = encF F := by
  simp only [dbOf, List.mem_toFinset, List.mem_map, mem_absList]
  constructor
  · rintro ⟨F, hF, rfl⟩; exact ⟨F, hF, rfl⟩
  · rintro ⟨F, hF, rfl⟩; exact ⟨F, hF, rfl⟩

theorem dbOf_labels {W : ℕ} : ∀ f ∈ dbOf D Λ W, f.2.1 < n := by
  intro f hf
  obtain ⟨F, -, rfl⟩ := (mem_dbOf D Λ).mp hf
  exact F.2.1.isLt

end DB

/-! ### Properties of the layout -/

section LayoutProps

variable {x : VertexCoverInstance}

theorem nodup_dv : (dv x).Nodup := Graph.nodup_distinctVertices _

theorem mem_dv {u : ℕ} : u ∈ dv x ↔ u ∈ x.graph.vertices := Graph.mem_distinctVertices

theorem n0_eq : n0 x = x.graph.vertices.toFinset.card := Graph.length_distinctVertices _

theorem mem_edgesE {e : ℕ × ℕ} :
    e ∈ edgesE x ↔ e ∈ x.graph.edges ∧ e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices ∧
      e.1 ≠ e.2 := by
  simp [edgesE, List.mem_filter, VertexCover.mem_declaredEdges, and_assoc]

theorem edge_mem {i : ℕ} (hi : i < mE x) : (eu x i, ev x i) ∈ edgesE x := by
  unfold eu ev
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

theorem eu_mem {i : ℕ} (hi : i < mE x) : eu x i ∈ dv x :=
  mem_dv.mpr (mem_edgesE.mp (edge_mem hi)).2.1

theorem ev_mem {i : ℕ} (hi : i < mE x) : ev x i ∈ dv x :=
  mem_dv.mpr (mem_edgesE.mp (edge_mem hi)).2.2.1

theorem idx_lt {u : ℕ} (hu : u ∈ dv x) : idx x u < n0 x :=
  List.idxOf_lt_length_iff.mpr hu

theorem idx_inj {u v : ℕ} (hu : u ∈ dv x) (h : idx x u = idx x v) : u = v :=
  (List.idxOf_inj hu).mp h

theorem g_div {g : ℕ} (hg : g < (lay x).G) : g / 3 < mE x := by
  simp only [lay] at hg; omega

theorem src_cases {g : ℕ} (hg : g < (lay x).G) :
    (g % 3 ≠ 1 ∧ (lay x).src g < n0 x ∧ (lay x).kind g = false) ∨
      (g % 3 = 1 ∧ (lay x).src g = aI x (g / 3) ∧ (lay x).kind g = true) := by
  have hi := g_div hg
  simp only [lay]
  by_cases h0 : g % 3 = 0
  · left; simp [h0, idx_lt (eu_mem hi)]
  · by_cases h1 : g % 3 = 1
    · right; simp [h1]
    · left; simp [h0, h1, idx_lt (ev_mem hi)]

theorem dst_cases {g : ℕ} (_hg : g < (lay x).G) :
    (g % 3 = 0 ∧ (lay x).dst g = aI x (g / 3) ∧ (lay x).kind g = false) ∨
      (g % 3 ≠ 0 ∧ (lay x).dst g = bI x (g / 3)) := by
  simp only [lay]
  by_cases h0 : g % 3 = 0
  · left; simp [h0]
  · right; simp [h0]

theorem src_lt {g : ℕ} (hg : g < (lay x).G) : (lay x).src g < nW x := by
  have hi := g_div hg
  rcases src_cases hg with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · unfold nW; omega
  · rw [h]; unfold aI nW; omega

theorem dst_lt {g : ℕ} (hg : g < (lay x).G) : (lay x).dst g < nW x := by
  have hi := g_div hg
  rcases dst_cases hg with ⟨-, h, -⟩ | ⟨-, h⟩
  · rw [h]; unfold aI nW; omega
  · rw [h]; unfold bI nW; omega

variable {n : ℕ} {L : Set (List (Fin n))} (D : GadgetData L)

theorem roleOK (w : ℕ) : RoleOK D (lay x) w := by
  intro I O s r hI hO hs hr
  have hP : ∀ g, (lay x).kind g = false → Pw D (lay x) g = D.γ := by
    intro g h; simp [Pw, h]
  have hP' : ∀ g, (lay x).kind g = true → Pw D (lay x) g = D.α := by
    intro g h; simp [Pw, h]
  have hQ : ∀ g, (lay x).kind g = false → Qw D (lay x) g = D.δ := by
    intro g h; simp [Qw, h]
  have hQ' : ∀ g, (lay x).kind g = true → Qw D (lay x) g = D.β := by
    intro g h; simp [Qw, h]
  by_cases hw : w < n0 x
  · -- a vertex of the graph
    have hs' : s <:+ D.γ := by
      rcases hI with ⟨g, hg, hsrc, rfl⟩ | ⟨g, hg, hdst, rfl⟩ | rfl
      · rcases src_cases hg with ⟨-, -, hk⟩ | ⟨-, h, -⟩
        · rwa [hP g hk] at hs
        · rw [hsrc] at h; unfold aI at h; omega
      · rcases dst_cases hg with ⟨-, h, -⟩ | ⟨-, h⟩
        · rw [hdst] at h; unfold aI at h; omega
        · rw [hdst] at h; unfold bI at h; omega
      · rw [List.suffix_nil] at hs; subst hs; exact List.nil_suffix
    have hr' : r <+: D.μ := by
      rcases hO with ⟨g, hg, hsrc, rfl⟩ | ⟨g, hg, hdst, rfl⟩ | rfl
      · exact hr
      · rcases dst_cases hg with ⟨-, h, -⟩ | ⟨-, h⟩
        · rw [hdst] at h; unfold aI at h; omega
        · rw [hdst] at h; unfold bI at h; omega
      · rw [List.prefix_nil] at hr; subst hr; exact List.nil_prefix
    exact D.hO s r hs' hr'
  · by_cases hpar : (w - n0 x) % 2 = 0
    · -- a vertex `aᵢ`
      have hs' : s <:+ D.μ ∨ s <:+ D.α := by
        rcases hI with ⟨g, hg, hsrc, rfl⟩ | ⟨g, hg, hdst, rfl⟩ | rfl
        · rcases src_cases hg with ⟨-, h, -⟩ | ⟨-, -, hk⟩
          · rw [hsrc] at h; omega
          · right; rwa [hP' g hk] at hs
        · left; exact hs
        · rw [List.suffix_nil] at hs; subst hs; exact Or.inl List.nil_suffix
      have hr' : r <+: D.δ ∨ r <+: D.μ := by
        rcases hO with ⟨g, hg, hsrc, rfl⟩ | ⟨g, hg, hdst, rfl⟩ | rfl
        · right; exact hr
        · rcases dst_cases hg with ⟨-, -, hk⟩ | ⟨-, h⟩
          · left; rwa [hQ g hk] at hr
          · rw [hdst] at h; unfold bI at h; omega
        · rw [List.prefix_nil] at hr; subst hr; exact Or.inl List.nil_prefix
      exact D.hA s r hs' hr'
    · -- a vertex `bᵢ`
      have hs' : s <:+ D.μ := by
        rcases hI with ⟨g, hg, hsrc, rfl⟩ | ⟨g, hg, hdst, rfl⟩ | rfl
        · rcases src_cases hg with ⟨-, h, -⟩ | ⟨-, h, -⟩
          · rw [hsrc] at h; omega
          · rw [hsrc] at h; unfold aI at h; omega
        · exact hs
        · rw [List.suffix_nil] at hs; subst hs; exact List.nil_suffix
      have hr' : r <+: D.β ∨ r <+: D.δ := by
        rcases hO with ⟨g, hg, hsrc, rfl⟩ | ⟨g, hg, hdst, rfl⟩ | rfl
        · rcases src_cases hg with ⟨-, h, -⟩ | ⟨-, h, -⟩
          · rw [hsrc] at h; omega
          · rw [hsrc] at h; unfold aI at h; omega
        · rcases dst_cases hg with ⟨-, h, -⟩ | ⟨-, -⟩
          · rw [hdst] at h; unfold aI at h; omega
          · cases hk : (lay x).kind g
            · right; rwa [hQ g hk] at hr
            · left; rwa [hQ' g hk] at hr
        · rw [List.prefix_nil] at hr; subst hr; exact Or.inl List.nil_prefix
      exact D.hB s r hs' hr'

end LayoutProps

/-! ### Correctness -/

section Correct

variable {P : Param} (D : GadgetData P.L)

/-- The produced instance. -/
def redInst (x : VertexCoverInstance) : Instance :=
  if x.k ≤ n0 x then ⟨dbOf D (lay x) (nW x), kK x⟩ else ⟨{(0, P.n, 0)}, 0⟩

/-- The vertex fact of `w`, as a fact of the produced database. -/
def lf (w : ℕ) : ℕ × ℕ × ℕ := encF (light D w)

variable {D}

theorem lf_inj {w w' : ℕ} (h : lf D w = lf D w') : w = w' := by
  have := encF_inj h
  simpa [light] using this

theorem lf_mem {x : VertexCoverInstance} {w : ℕ} (hw : w < nW x) :
    lf D w ∈ dbOf D (lay x) (nW x) :=
  (mem_dbOf D _).mpr ⟨light D w, Or.inl ⟨w, hw, rfl⟩, rfl⟩

theorem word_mem (x : VertexCoverInstance) (g : ℕ) :
    Pw D (lay x) g ++ [D.c] ++ D.μ ++ [D.c] ++ Qw D (lay x) g ∈ P.L := by
  unfold Pw Qw
  split_ifs
  · exact D.hX
  · exact D.hY

/-- Every gadget has an endpoint whose vertex fact is removed. -/
theorem cover_of_yes {x : VertexCoverInstance} (hk : x.k ≤ n0 x) {C : Database}
    (hcard : C.card ≤ kK x)
    (hns : ¬ Satisfies P.L (dbOf D (lay x) (nW x) \ C)) :
    ∀ g < (lay x).G, lf D ((lay x).src g) ∈ C ∨ lf D ((lay x).dst g) ∈ C := by
  intro g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨hs, hd⟩ := hcon
  -- a copy without removed fact
  have hcopy : ∃ j < (lay x).N, ∀ F, InCopy D (lay x) g j F → encF F ∉ C := by
    by_contra hall
    push Not at hall
    have : Nonempty (Nd × Fin P.n × Nd) := ⟨(Nd.s 0, D.c, Nd.s 0)⟩
    choose! F hF using hall
    have := Finset.card_le_card_of_injOn (s := Finset.range (lay x).N) (t := C)
      (fun j => encF (F j)) (fun j hj => (hF j (Finset.mem_range.mp hj)).2) (by
        intro j hj j' hj' he
        have h1 := copyOf_of_inCopy (hF j (Finset.mem_range.mp hj)).1
        have h2 := copyOf_of_inCopy (hF j' (Finset.mem_range.mp hj')).1
        have := encF_inj he
        rw [← h1, ← h2, this])
    simp only [Finset.card_range, lay] at this
    unfold kK at hcard
    omega
  obtain ⟨j, hj, hjC⟩ := hcopy
  apply hns
  let Dabs : Set (Nd × Fin P.n × Nd) := {F | encF F ∈ dbOf D (lay x) (nW x) \ C}
  have hw := match_walk (D' := Dabs) g j (fun F hF => by
      refine Finset.mem_sdiff.mpr ⟨(mem_dbOf D _).mpr ⟨F, Or.inr ⟨g, hg, j, hj, hF⟩, rfl⟩,
        hjC F hF⟩)
    (Finset.mem_sdiff.mpr ⟨lf_mem (src_lt hg), hs⟩)
    (Finset.mem_sdiff.mpr ⟨lf_mem (dst_lt hg), hd⟩)
  exact ⟨_, word_mem x g, _, transfer_fwd (fun F hF => hF) _ _ hw⟩

theorem vc_of_yes {x : VertexCoverInstance} (hk : x.k ≤ n0 x) {C : Database}
    (hC : C ⊆ dbOf D (lay x) (nW x)) (hcard : C.card ≤ kK x)
    (hns : ¬ Satisfies P.L (dbOf D (lay x) (nW x) \ C)) : x ∈ VertexCover := by
  classical
  have hcov := cover_of_yes hk hcard hns
  have hcov0 : ∀ i < mE x, lf D (idx x (eu x i)) ∈ C ∨ lf D (aI x i) ∈ C := by
    intro i hi
    have := hcov (3 * i) (by simp only [lay]; omega)
    simpa [lay, show (3 * i) % 3 = 0 by omega, show 3 * i / 3 = i by omega] using this
  have hcov1 : ∀ i < mE x, lf D (aI x i) ∈ C ∨ lf D (bI x i) ∈ C := by
    intro i hi
    have := hcov (3 * i + 1) (by simp only [lay]; omega)
    simpa [lay, show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega] using this
  have hcov2 : ∀ i < mE x, lf D (idx x (ev x i)) ∈ C ∨ lf D (bI x i) ∈ C := by
    intro i hi
    have := hcov (3 * i + 2) (by simp only [lay]; omega)
    simpa [lay, show (3 * i + 2) % 3 = 2 by omega, show (3 * i + 2) / 3 = i by omega] using this
  let A1 := (dv x).toFinset.filter (fun u => lf D (idx x u) ∈ C)
  let F2 := (Finset.range (mE x)).filter (fun i => lf D (aI x i) ∈ C)
  let F3 := (Finset.range (mE x)).filter (fun i => lf D (bI x i) ∈ C)
  let S := A1 ∪ (F2 ∩ F3).image (eu x)
  -- counting
  have hT : A1.card + F2.card + F3.card ≤ C.card := by
    let T1 := A1.image (fun u => lf D (idx x u))
    let T2 := F2.image (fun i => lf D (aI x i))
    let T3 := F3.image (fun i => lf D (bI x i))
    have c1 : T1.card = A1.card := by
      refine Finset.card_image_of_injOn ?_
      intro u hu v hv h
      have hu' : u ∈ dv x := List.mem_toFinset.mp (Finset.mem_filter.mp hu).1
      exact idx_inj hu' (lf_inj h)
    have c2 : T2.card = F2.card := by
      refine Finset.card_image_of_injOn ?_
      intro i _ j _ h
      have := lf_inj h; unfold aI at this; omega
    have c3 : T3.card = F3.card := by
      refine Finset.card_image_of_injOn ?_
      intro i _ j _ h
      have := lf_inj h; unfold bI at this; omega
    have d12 : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨i, -, he⟩ := Finset.mem_image.mp hy2
      have := lf_inj he
      have := idx_lt (List.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
      unfold aI at *; omega
    have d123 : Disjoint (T1 ∪ T2) T3 := by
      rw [Finset.disjoint_left]
      intro y hy hy3
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy3
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hy
        have := lf_inj he
        have := idx_lt (List.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
        unfold bI at *; omega
      · obtain ⟨i', -, he⟩ := Finset.mem_image.mp hy
        have := lf_inj he
        unfold aI bI at *; omega
    have hsub : T1 ∪ T2 ∪ T3 ⊆ C := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hu).2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hi).2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hi).2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12, c1, c2, c3]
      at this
    exact this
  have hF23 : F2 ∪ F3 = Finset.range (mE x) := by
    ext i
    simp only [F2, F3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro hi
      rcases hcov1 i hi with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
  have hU := Finset.card_union_add_card_inter F2 F3
  rw [hF23, Finset.card_range] at hU
  have hS : S.card ≤ x.k := by
    show (A1 ∪ (F2 ∩ F3).image (eu x)).card ≤ x.k
    have h1 := Finset.card_union_le A1 ((F2 ∩ F3).image (eu x))
    have h2 := Finset.card_image_le (s := F2 ∩ F3) (f := eu x)
    have h3 : C.card ≤ x.k + mE x := hcard
    omega
  rw [mem_VertexCover_iff_exists_card_le]
  refine ⟨by rw [← n0_eq]; exact hk, S, ?_, ?_, hS⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact mem_dv.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact mem_dv.mp (eu_mem (Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_inter.mp hi).1).1))
  · intro u hu v hv hadj
    obtain ⟨hne, he⟩ := (Cslib.Complexity.Graph.toSimpleGraph_adj).mp hadj
    -- the edge, in its listed orientation
    have key : ∀ a b, (a, b) ∈ x.graph.edges → a ∈ x.graph.vertices → b ∈ x.graph.vertices →
        a ≠ b → a ∈ S ∨ b ∈ S := by
      intro a b hab ha hb hne'
      have hE : (a, b) ∈ edgesE x := mem_edgesE.mpr ⟨hab, ha, hb, hne'⟩
      obtain ⟨i, hi, hiE⟩ := List.mem_iff_getElem.mp hE
      have hea : eu x i = a := by unfold eu; rw [List.getD_eq_getElem _ _ hi, hiE]
      have heb : ev x i = b := by unfold ev; rw [List.getD_eq_getElem _ _ hi, hiE]
      have hi' : i < mE x := hi
      have hadv : a ∈ dv x := mem_dv.mpr ha
      have hbdv : b ∈ dv x := mem_dv.mpr hb
      by_cases h2 : lf D (aI x i) ∈ C
      · by_cases h3 : lf D (bI x i) ∈ C
        · left
          refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, ?_, hea⟩))
          simp [F2, F3, hi', h2, h3]
        · right
          have := (hcov2 i hi').resolve_right h3
          rw [heb] at this
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr hbdv, this⟩))
      · left
        have := (hcov0 i hi').resolve_right h2
        rw [hea] at this
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hadv, this⟩))
    rcases he with he | he
    · exact key u v he hu hv hne
    · exact (key v u he hv hu (Ne.symm hne)).symm

theorem yes_of_vc {x : VertexCoverInstance} (hx : x ∈ VertexCover) :
    IsYes P ⟨dbOf D (lay x) (nW x), kK x⟩ := by
  classical
  obtain ⟨-, S, hSV, hScov, hScard⟩ := mem_VertexCover_iff_exists_card_le.mp hx
  set m := mE x
  let R : Finset ℕ := S.image (idx x) ∪
    (Finset.range m).image (fun i => if eu x i ∈ S then bI x i else aI x i)
  let C : Database := R.image (lf D)
  have hRW : ∀ w ∈ R, w < nW x := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have := idx_lt (mem_dv.mpr (hSV u hu)); unfold nW; omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      have := Finset.mem_range.mp hi
      split_ifs <;> simp only [aI, bI, nW] <;> omega
  have hCcard : C.card ≤ kK x := by
    have h4 := Finset.card_image_le (s := Finset.range m)
      (f := fun i => if eu x i ∈ S then bI x i else aI x i)
    rw [Finset.card_range] at h4
    calc C.card ≤ R.card := Finset.card_image_le
      _ ≤ (S.image (idx x)).card +
          ((Finset.range m).image (fun i => if eu x i ∈ S then bI x i else aI x i)).card :=
        Finset.card_union_le _ _
      _ ≤ S.card + m := add_le_add Finset.card_image_le h4
      _ ≤ kK x := by unfold kK; omega
  refine ⟨dbOf_labels D _, C, ?_, hCcard, ?_⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact lf_mem (hRW w hw)
  · let U : Set ℕ := {w | w ∉ R}
    have hind : Indep (lay x) U := by
      intro g hg
      have hi := g_div hg
      simp only [U, Set.mem_setOf_eq, not_not]
      have hR1 : ∀ u ∈ S, idx x u ∈ R := fun u hu =>
        Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hu))
      have hR2 : ∀ i < m, (if eu x i ∈ S then bI x i else aI x i) ∈ R := fun i hi =>
        Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
      simp only [lay]
      have h3 := Nat.mod_lt g (by norm_num : 3 > 0)
      by_cases h0 : g % 3 = 0
      · simp only [h0, if_true]
        by_cases hu : eu x (g / 3) ∈ S
        · exact Or.inl (hR1 _ hu)
        · have := hR2 _ hi; rw [if_neg hu] at this; exact Or.inr this
      · by_cases h1 : g % 3 = 1
        · simp only [h0, h1, if_false, if_true]
          have := hR2 _ hi
          split_ifs at this
          · exact Or.inr this
          · exact Or.inl this
        · simp only [h0, h1, if_false]
          by_cases hu : eu x (g / 3) ∈ S
          · have := hR2 _ hi; rw [if_pos hu] at this; exact Or.inr this
          · left
            have hE := mem_edgesE.mp (edge_mem hi)
            have := hScov _ hE.2.1 _ hE.2.2.1
              (Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨hE.2.2.2, Or.inl hE.1⟩)
            exact hR1 _ (this.resolve_left hu)
    intro hsat
    have hε := nil_not_mem P
    obtain ⟨A, ω, hω, hw⟩ := satisfies_back (Dabs := Dab D (lay x) U) hε (by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨F, hF, rfl⟩ := (mem_dbOf D _).mp hy1
      refine ⟨F, ?_, rfl⟩
      rcases hF with ⟨w, -, rfl⟩ | hF
      · refine Or.inr ⟨w, ?_, rfl⟩
        intro hwR
        exact hy2 (Finset.mem_image_of_mem _ hwR)
      · exact Or.inl hF) hsat
    exact no_walk (fun w => roleOK D w) hind A ω hw hω

/-- **Correctness of the reduction.** -/
theorem redInst_correct (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ IsYes P (redInst D x) := by
  unfold redInst
  split_ifs with hk
  · constructor
    · exact yes_of_vc
    · rintro ⟨-, C, hC, hcard, hns⟩
      exact vc_of_yes hk hC hcard hns
  · constructor
    · intro hx
      exfalso
      have := (mem_VertexCover_iff_exists_card_le.mp hx).1
      rw [← n0_eq] at this
      exact hk this
    · rintro ⟨hlab, -⟩
      have := hlab (0, P.n, 0) (by simp)
      simp at this

end Correct

end Proof
