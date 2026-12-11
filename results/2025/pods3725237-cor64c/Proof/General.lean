import Spec

/-!
# Minimization versus containment for marked CRPQs

A self-contained semantic theorem, specialising Lemma 6.3 and Lemma E.17 of
Figueira, Morvan, Romero to the queries produced by our reduction.

The input query `γ` is a Boolean CRPQ whose atoms are all labelled by a single
disjunction of letters. Its variables are split into the set `V1` (the
variables of `δ₁`) and the others (those of `γ₂`); atoms never cross the split.
Every variable `v ∈ V1` carries a marker self-loop `v —mk v→ v`, whose letter
occurs in no other atom, and two distinct atoms of `δ₁` between the same
variables never share a letter.

Then `γ = δ₁ ∧ γ₂` is equivalent to a (U)CRPQ whose disjuncts have at most
`|atoms(δ₁)|` atoms iff `δ₁ ⊆ γ₂`, which we state combinatorially: for every
choice `ν` of a letter in each atom of `δ₁` (an expansion of `δ₁`) there is a
homomorphism `h` from `γ₂` to that expansion (`Contained`).
-/

namespace PG

open Problem

/-- The letters of an atom whose label is a single disjunction. -/
def lets (α : SREAtom) : List ℕ :=
  match α.label with
  | [.alt as] => as
  | _ => []

/-- The structural hypotheses on the input query. -/
structure Hyp (n : ℕ) (γ : SRECRPQ) (V1 : Finset ℕ) (mk : ℕ → ℕ) : Prop where
  out : γ.outputs = []
  shape : ∀ α ∈ γ.atoms, α.label = [.alt (lets α)] ∧ lets α ≠ [] ∧ ∀ a ∈ lets α, a < n
  endp : ∀ α ∈ γ.atoms, (α.src ∈ V1 ↔ α.tgt ∈ V1)
  loop : ∀ v ∈ V1, (⟨v, [.alt [mk v]], v⟩ : SREAtom) ∈ γ.atoms
  mark : ∀ α ∈ γ.atoms, ∀ v ∈ V1, mk v ∈ lets α → α.src = v ∧ α.tgt = v
  disj : ∀ α ∈ γ.atoms, ∀ β ∈ γ.atoms, α.src ∈ V1 → α.src = β.src → α.tgt = β.tgt →
    ∀ a ∈ lets α, a ∈ lets β → α = β

/-- The (distinct) atoms of `δ₁`. -/
def At1 (γ : SRECRPQ) (V1 : Finset ℕ) : Finset SREAtom :=
  (γ.atoms.filter (fun α => decide (α.src ∈ V1))).toFinset

/-- A choice of a letter in each atom of `δ₁`: an expansion of `δ₁`. -/
def Choice (γ : SRECRPQ) (V1 : Finset ℕ) (ν : SREAtom → ℕ) : Prop :=
  ∀ β ∈ γ.atoms, β.src ∈ V1 → ν β ∈ lets β

/-- A homomorphism from `γ₂` to the expansion `ν` of `δ₁`. -/
def Hom (γ : SRECRPQ) (V1 : Finset ℕ) (ν : SREAtom → ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ α ∈ γ.atoms, α.src ∉ V1 → ∃ β ∈ γ.atoms, β.src ∈ V1 ∧ β.src = h α.src ∧
    β.tgt = h α.tgt ∧ ν β ∈ lets α

/-- `δ₁ ⊆ γ₂`. -/
def Contained (γ : SRECRPQ) (V1 : Finset ℕ) : Prop :=
  ∀ ν, Choice γ V1 ν → ∃ h, Hom γ V1 ν h

/-- The CRPQ `δ₁`. -/
def delta1 (n : ℕ) (γ : SRECRPQ) (V1 : Finset ℕ) : CRPQ n :=
  ⟨[], ((γ.atoms.filter (fun α => decide (α.src ∈ V1))).dedup).map
    fun α => (α.src, sreLang n α.label, α.tgt)⟩

theorem mem_sreLang_alt {n : ℕ} {as : List ℕ} {w : List (Fin n)} :
    w ∈ sreLang n [.alt as] ↔ ∃ c : Fin n, c.val ∈ as ∧ w = [c] := by
  simp only [sreLang, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem path_single {n : ℕ} (G : Database n) (u v : Fin G.N) (c : Fin n) :
    G.Path u [c] v ↔ G.edge u c v := by
  simp [Database.Path]

theorem path_of_nodes {n : ℕ} (G : Database n) (w : List (Fin n)) (p : ℕ → Fin G.N)
    (hp : ∀ r (hr : r < w.length), G.edge (p r) w[r] (p (r + 1))) :
    G.Path (p 0) w (p w.length) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    refine ⟨p 1, hp 0 (by simp), ?_⟩
    have := ih (fun r => p (r + 1)) (fun r hr => by
      have := hp (r + 1) (by simp; omega)
      simpa [Nat.add_assoc] using this)
    simpa [Nat.add_comm] using this

theorem nodes_of_path {n : ℕ} (G : Database n) :
    ∀ (w : List (Fin n)) (u v : Fin G.N), G.Path u w v →
      ∃ p : ℕ → Fin G.N, p 0 = u ∧ p w.length = v ∧
        ∀ r (hr : r < w.length), G.edge (p r) w[r] (p (r + 1))
  | [], u, v, h => ⟨fun _ => u, rfl, h, fun r hr => absurd hr (by simp)⟩
  | a :: w, u, v, ⟨u', he, hp⟩ => by
    obtain ⟨p, h0, hl, hs⟩ := nodes_of_path G w u' v hp
    refine ⟨fun r => if r = 0 then u else p (r - 1), by simp, by simpa using hl, ?_⟩
    intro r hr
    rcases r with _ | r
    · simpa [h0] using he
    · simpa using hs r (by simpa using hr)

theorem ucrpq_sat_single {n : ℕ} (q : CRPQ n) (G : Database n) (t : List (Fin G.N)) :
    UCRPQ.Sat [q] G t ↔ q.Sat G t := by
  simp [UCRPQ.Sat]

section Yes

variable {n : ℕ} {γ : SRECRPQ} {V1 : Finset ℕ} {mk : ℕ → ℕ}

theorem delta1_numAtoms : (delta1 n γ V1).numAtoms = (At1 γ V1).card := by
  simp only [delta1, CRPQ.numAtoms, At1, List.length_map, List.card_toFinset]

/-- If `δ₁ ⊆ γ₂` then `γ ≡ δ₁`. -/
theorem equiv_delta1 (H : Hyp n γ V1 mk) (hc : Contained γ V1) :
    UCRPQ.Equiv [γ.toCRPQ n] [delta1 n γ V1] := by
  classical
  intro G t
  rw [ucrpq_sat_single, ucrpq_sat_single]
  constructor
  · rintro ⟨f, hout, hat⟩
    refine ⟨f, ?_, ?_⟩
    · simpa [SRECRPQ.toCRPQ, H.out, delta1] using hout
    · intro β hβ
      simp only [delta1, List.mem_map, List.mem_dedup, List.mem_filter] at hβ
      obtain ⟨α, ⟨hα, -⟩, rfl⟩ := hβ
      exact hat _ (List.mem_map.mpr ⟨α, hα, rfl⟩)
  · rintro ⟨f, hout, hat⟩
    have hd1 : ∀ β ∈ γ.atoms, β.src ∈ V1 →
        ∃ u v, f β.src = some u ∧ f β.tgt = some v ∧ ∃ c : Fin n, c.val ∈ lets β ∧
          G.edge u c v := by
      intro β hβ hv
      obtain ⟨u, v, hu, hv', w, hw, hp⟩ := hat (β.src, sreLang n β.label, β.tgt) (by
        simp only [delta1, List.mem_map, List.mem_dedup, List.mem_filter]
        exact ⟨β, ⟨hβ, by simpa using hv⟩, rfl⟩)
      rw [(H.shape β hβ).1, mem_sreLang_alt] at hw
      obtain ⟨c, hc, rfl⟩ := hw
      exact ⟨u, v, hu, hv', c, hc, (path_single G u v c).mp hp⟩
    have key : ∀ β : SREAtom, ∃ a : ℕ, β ∈ γ.atoms → β.src ∈ V1 →
        a ∈ lets β ∧ ∃ u v, f β.src = some u ∧ f β.tgt = some v ∧ ∃ c : Fin n, c.val = a ∧
          G.edge u c v := by
      intro β
      by_cases h : β ∈ γ.atoms ∧ β.src ∈ V1
      · obtain ⟨u, v, hu, hv, c, hc, he⟩ := hd1 β h.1 h.2
        exact ⟨c.val, fun _ _ => ⟨hc, u, v, hu, hv, c, rfl, he⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose ν hν using key
    obtain ⟨h, hh⟩ := hc ν (fun β hβ hv => (hν β hβ hv).1)
    refine ⟨fun x => if x ∈ V1 then f x else f (h x), ?_, ?_⟩
    · simpa [SRECRPQ.toCRPQ, H.out, delta1] using hout
    · intro α' hα'
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
      by_cases hs : α.src ∈ V1
      · have ht : α.tgt ∈ V1 := (H.endp α hα).mp hs
        obtain ⟨u, v, hu, hv, c, hc, he⟩ := hd1 α hα hs
        refine ⟨u, v, by simpa [hs] using hu, by simpa [ht] using hv, [c], ?_,
          (path_single G u v c).mpr he⟩
        rw [(H.shape α hα).1, mem_sreLang_alt]
        exact ⟨c, hc, rfl⟩
      · have ht : α.tgt ∉ V1 := fun h' => hs ((H.endp α hα).mpr h')
        obtain ⟨β, hβ, hβv, hsrc, htgt, hlet⟩ := hh α hα hs
        obtain ⟨-, u, v, hu, hv, c, hc, he⟩ := hν β hβ hβv
        refine ⟨u, v, by simpa [hs, ← hsrc] using hu, by simpa [ht, ← htgt] using hv, [c], ?_,
          (path_single G u v c).mpr he⟩
        rw [(H.shape α hα).1, mem_sreLang_alt]
        exact ⟨c, hc ▸ hlet, rfl⟩

end Yes

section No

variable {n : ℕ} {γ : SRECRPQ} {V1 : Finset ℕ} {mk : ℕ → ℕ}

/-- A bound on the variable names of `γ`. -/
def bound (γ : SRECRPQ) : ℕ := γ.atoms.foldr (fun α m => max m (max α.src α.tgt + 1)) 0

theorem lt_bound {γ : SRECRPQ} {α : SREAtom} (hα : α ∈ γ.atoms) :
    α.src < bound γ ∧ α.tgt < bound γ := by
  unfold bound
  generalize γ.atoms = l at hα
  induction l with
  | nil => simp at hα
  | cons β l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hα with rfl | h
    · constructor <;> omega
    · have := ih h; constructor <;> omega

/-- The database `D_ν ⊎ C₂` on the variable names below `bound γ`. -/
def edgeE (γ : SRECRPQ) (V1 : Finset ℕ) (ν : SREAtom → ℕ) (a c b : ℕ) : Prop :=
  (∃ β ∈ γ.atoms, β.src ∈ V1 ∧ β.src = a ∧ β.tgt = b ∧ ν β = c) ∨
    (∃ α ∈ γ.atoms, α.src ∉ V1 ∧ α.src = a ∧ α.tgt = b ∧ c ∈ lets α)

/-- The database `E = D_ν ⊎ C₂`. -/
def dbE (n : ℕ) (γ : SRECRPQ) (V1 : Finset ℕ) (ν : SREAtom → ℕ) : Database n :=
  ⟨bound γ, fun a c b => edgeE γ V1 ν a.val c.val b.val⟩

theorem sat_dbE (H : Hyp n γ V1 mk) (ν : SREAtom → ℕ) (hν : Choice γ V1 ν) :
    (γ.toCRPQ n).Sat (dbE n γ V1 ν) [] := by
  classical
  refine ⟨fun x => if h : x < bound γ then some ⟨x, h⟩ else none, by simp [SRECRPQ.toCRPQ, H.out],
    ?_⟩
  intro α' hα'
  obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
  obtain ⟨hs, ht⟩ := lt_bound hα
  refine ⟨⟨α.src, hs⟩, ⟨α.tgt, ht⟩, by simp [hs], by simp [ht], ?_⟩
  rw [(H.shape α hα).1]
  by_cases hv : α.src ∈ V1
  · have hl := hν α hα hv
    have hn : ν α < n := (H.shape α hα).2.2 _ hl
    refine ⟨[⟨ν α, hn⟩], mem_sreLang_alt.mpr ⟨_, hl, rfl⟩, (path_single _ _ _ _).mpr ?_⟩
    exact Or.inl ⟨α, hα, hv, rfl, rfl, rfl⟩
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (H.shape α hα).2.1
    have hn : a < n := (H.shape α hα).2.2 _ ha
    refine ⟨[⟨a, hn⟩], mem_sreLang_alt.mpr ⟨_, ha, rfl⟩, (path_single _ _ _ _).mpr ?_⟩
    exact Or.inr ⟨α, hα, hv, rfl, rfl, ha⟩

/-- The heart of the argument: if `γ` is equivalent to a UCRPQ whose disjuncts
have at most `|atoms(δ₁)|` atoms, then `δ₁ ⊆ γ₂`. -/
theorem contained_of_equiv (H : Hyp n γ V1 mk) (Δ : UCRPQ n) (har : Δ.HasArity 0)
    (hk : ∀ ζ ∈ Δ, ζ.numAtoms ≤ (At1 γ V1).card) (heq : UCRPQ.Equiv [γ.toCRPQ n] Δ) :
    Contained γ V1 := by
  classical
  intro ν hν
  set E := dbE n γ V1 ν with hE
  set M := bound γ
  -- `Δ` holds on `E`
  obtain ⟨ζ, hζ, fζ, hζout, hζat⟩ :=
    (heq E []).mp ((ucrpq_sat_single _ _ _).mpr (sat_dbE H ν hν))
  have hζo : ζ.outputs = [] := List.eq_nil_of_length_eq_zero (har ζ hζ)
  set L := ζ.atoms.length
  have key : ∀ i : Fin L, ∃ (U V : Fin M) (W : List (Fin n)) (P : ℕ → Fin M),
      fζ (ζ.atoms[i]).1 = some U ∧ fζ (ζ.atoms[i]).2.2 = some V ∧ W ∈ (ζ.atoms[i]).2.1 ∧
      P 0 = U ∧ P W.length = V ∧ ∀ r (hr : r < W.length), E.edge (P r) W[r] (P (r + 1)) := by
    intro i
    obtain ⟨u, v, hu, hv, w, hw, hp⟩ := hζat _ (List.getElem_mem _)
    obtain ⟨p, h0, hl, hs⟩ := nodes_of_path E w u v hp
    exact ⟨u, v, w, p, hu, hv, hw, h0, hl, hs⟩
  choose U V W P hU hV hW hP0 hPl hPs using key
  -- the database `Z`, made of the paths chosen for the atoms of `ζ`
  let T := Fin M ⊕ (Σ i : Fin L, Fin (W i).length)
  let pos : Fin L → ℕ → T := fun i r =>
    if r = 0 then .inl (U i) else if r = (W i).length then .inl (V i)
    else if h : r < (W i).length then .inr ⟨i, ⟨r, h⟩⟩ else .inl (V i)
  let ZE : T → Fin n → T → Prop := fun a c b =>
    ∃ i r, ∃ hr : r < (W i).length, pos i r = a ∧ pos i (r + 1) = b ∧ (W i)[r] = c
  let j : T → Fin M := fun a => match a with
    | .inl e => e
    | .inr ⟨i, r⟩ => P i r.val
  have hj_inl : ∀ g, j (.inl g) = g := fun _ => rfl
  have hj_inr : ∀ i (r : Fin (W i).length), j (.inr ⟨i, r⟩) = P i r.val := fun _ _ => rfl
  have hjpos : ∀ i r, r ≤ (W i).length → j (pos i r) = P i r := by
    intro i r hr
    by_cases h0 : r = 0
    · subst h0; simp [pos, hj_inl, hP0]
    · by_cases hl : r = (W i).length
      · subst hl; simp [pos, hj_inl, h0, hPl]
      · have : r < (W i).length := by omega
        simp [pos, hj_inr, h0, hl, this]
  have hjE : ∀ a c b, ZE a c b → E.edge (j a) c (j b) := by
    rintro a c b ⟨i, r, hr, rfl, rfl, rfl⟩
    rw [hjpos i r hr.le, hjpos i (r + 1) hr]
    exact hPs i r hr
  let e := Fintype.equivFin T
  let Z : Database n := ⟨Fintype.card T, fun a c b => ZE (e.symm a) c (e.symm b)⟩
  -- `ζ`, hence `Δ`, hence `γ`, holds on `Z`
  have hZζ : ζ.Sat Z [] := by
    refine ⟨fun x => (fζ x).map fun u => e (.inl u), by simp [hζo], ?_⟩
    intro α hα
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
    let i' : Fin L := ⟨i, hi⟩
    refine ⟨e (.inl (U i')), e (.inl (V i')),
      by show Option.map _ (fζ (ζ.atoms[i]).1) = _
         rw [show fζ (ζ.atoms[i]).1 = some (U i') from hU i']; rfl,
      by show Option.map _ (fζ (ζ.atoms[i]).2.2) = _
         rw [show fζ (ζ.atoms[i]).2.2 = some (V i') from hV i']; rfl, W i', hW i', ?_⟩
    have hp := path_of_nodes Z (W i') (fun r => e (pos i' r)) (by
      intro r hr
      exact ⟨i', r, hr, by simp, by simp, rfl⟩)
    have h0 : pos i' 0 = .inl (U i') := by simp [pos]
    have hl : pos i' (W i').length = .inl (V i') := by
      by_cases h : (W i').length = 0
      · have : U i' = V i' := by rw [← hP0, ← hPl, h]
        simp [pos, h, this]
      · simp [pos, h]
    simpa [h0, hl] using hp
  have hZγ : (γ.toCRPQ n).Sat Z [] :=
    (ucrpq_sat_single _ _ _).mp ((heq Z []).mpr ⟨ζ, hζ, hZζ⟩)
  obtain ⟨fi, -, hfi⟩ := hZγ
  -- structure of the edges of `Z`
  have pos_inl : ∀ i r g, r ≤ (W i).length → pos i r = .inl g → r = 0 ∨ r = (W i).length := by
    intro i r g hr h
    by_contra hc
    push Not at hc
    have : r < (W i).length := by omega
    simp [pos, hc.1, hc.2, this] at h
  have pos_inr : ∀ i r g, r ≤ (W i).length → pos i r = .inr g → r ≠ 0 ∧ r ≠ (W i).length ∧
      ∃ hr : r < (W i).length, g = ⟨i, ⟨r, hr⟩⟩ := by
    intro i r g hr h
    by_cases h0 : r = 0
    · simp [pos, h0] at h
    by_cases hl : r = (W i).length
    · subst hl
      have : ¬ W i = [] := fun h' => h0 (by simp [h'])
      simp [pos, this] at h
    have hr' : r < (W i).length := by omega
    simp only [pos, h0, hl, hr', ite_false, dite_true] at h
    exact ⟨h0, hl, hr', (Sum.inr_injective h).symm⟩
  have edge_inl : ∀ g c g', ZE (.inl g) c (.inl g') →
      ∃ i : Fin L, (W i).length = 1 ∧ U i = g ∧ V i = g' ∧ W i = [c] := by
    rintro g c g' ⟨i, r, hr, h1, h2, rfl⟩
    have a1 := pos_inl i r g hr.le h1
    have a2 := pos_inl i (r + 1) g' hr h2
    have hr0 : r = 0 := by omega
    have hl : (W i).length = 1 := by omega
    subst hr0
    refine ⟨i, hl, ?_, ?_, ?_⟩
    · have h1' := h1
      simp only [pos, ite_true] at h1'
      exact Sum.inl_injective h1'
    · have : pos i 1 = .inl (V i) := by simp [pos, hl]
      rw [this] at h2
      exact Sum.inl_injective h2
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
      simp [hx]
  have loop_inl : ∀ a c, ZE a c a → ∃ g, a = .inl g := by
    rintro a c ⟨i, r, hr, h1, h2, -⟩
    rcases ha : a with g | g
    · exact ⟨g, rfl⟩
    · rw [ha] at h1 h2
      obtain ⟨-, -, hr1, rfl⟩ := pos_inr i r g hr.le h1
      obtain ⟨-, -, hr2, h⟩ := pos_inr i (r + 1) _ hr h2
      simp at h
  -- markers force `fi v = inl v` for `v ∈ V1`
  have hmark : ∀ v (hv : v ∈ V1), ∃ hM : v < M, fi v = some (e (.inl ⟨v, hM⟩)) := by
    intro v hv
    obtain ⟨a, b, ha, hb, w, hw, hp⟩ := hfi (v, sreLang n [.alt [mk v]], v)
      (List.mem_map.mpr ⟨_, H.loop v hv, rfl⟩)
    rw [ha] at hb
    cases hb
    obtain ⟨c, hc, rfl⟩ := mem_sreLang_alt.mp hw
    have hZ : ZE (e.symm a) c (e.symm a) := (path_single Z a a c).mp hp
    obtain ⟨g, hg⟩ := loop_inl _ _ hZ
    have hEe := hjE _ _ _ hZ
    rw [hg] at hEe
    simp only [List.mem_singleton] at hc
    have hgv : g.val = v := by
      rcases hEe with ⟨β, hβ, hvβ, hs, -, hl⟩ | ⟨α, hα, -, hs, -, hl⟩
      · have := H.mark β hβ v hv (by rw [← hc, ← hl]; exact hν β hβ hvβ)
        rw [hj_inl] at hs
        omega
      · have := H.mark α hα v hv (by rw [← hc]; exact hl)
        rw [hj_inl] at hs
        omega
    refine ⟨hgv ▸ g.isLt, ?_⟩
    rw [ha]
    congr 1
    rw [← e.apply_symm_apply a, hg]
    congr 2
    exact Fin.ext hgv
  -- each atom of `δ₁` is realised by an atom of `ζ` made of a single edge
  have hd1 : ∀ β ∈ γ.atoms, β.src ∈ V1 → ∃ (i : Fin L) (c : Fin n) (hs : β.src < M)
      (ht : β.tgt < M), U i = ⟨β.src, hs⟩ ∧ V i = ⟨β.tgt, ht⟩ ∧ W i = [c] ∧ c.val = ν β := by
    intro β hβ hv
    have hvt : β.tgt ∈ V1 := (H.endp β hβ).mp hv
    obtain ⟨hs, ha⟩ := hmark _ hv
    obtain ⟨ht, hb⟩ := hmark _ hvt
    obtain ⟨a, b, ha', hb', w, hw, hp⟩ := hfi (β.src, sreLang n β.label, β.tgt)
      (List.mem_map.mpr ⟨_, hβ, rfl⟩)
    rw [ha] at ha'; cases ha'
    rw [hb] at hb'; cases hb'
    rw [(H.shape β hβ).1] at hw
    obtain ⟨c, hc, rfl⟩ := mem_sreLang_alt.mp hw
    have hZ : ZE (.inl ⟨β.src, hs⟩) c (.inl ⟨β.tgt, ht⟩) := by
      have := (path_single Z _ _ c).mp hp
      change ZE (e.symm _) c (e.symm _) at this
      simpa using this
    obtain ⟨i, -, hUi, hVi, hWi⟩ := edge_inl _ _ _ hZ
    refine ⟨i, c, hs, ht, hUi, hVi, hWi, ?_⟩
    have hEe := hjE _ _ _ hZ
    rcases hEe with ⟨β', hβ', hv', hs', ht', hl'⟩ | ⟨α, hα, hv', hs', -, -⟩
    · rw [hj_inl] at hs' ht'
      have := H.disj β' hβ' β hβ hv' hs' ht' c.val (by rw [← hl']; exact hν β' hβ' hv') hc
      subst this
      exact hl'.symm
    · rw [hj_inl] at hs'
      exact absurd (hs' ▸ hv) hv'
  choose φ φc φs φt hφU hφV hφW hφν using hd1
  -- counting: `φ` is a bijection from the atoms of `δ₁` onto those of `ζ`
  have hmem1 : ∀ β, β ∈ At1 γ V1 ↔ β ∈ γ.atoms ∧ β.src ∈ V1 := by
    intro β; simp [At1]
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := At1 γ V1) (t := Finset.univ)
    (fun β hβ => φ β ((hmem1 β).mp hβ).1 ((hmem1 β).mp hβ).2) (fun _ _ => Finset.mem_univ _)
    (by
      intro β₁ β₂ h₁ h₂ heqφ
      have h₁' := (hmem1 β₁).mp h₁
      have h₂' := (hmem1 β₂).mp h₂
      have hU' := (hφU β₁ h₁'.1 h₁'.2).symm.trans (heqφ ▸ hφU β₂ h₂'.1 h₂'.2)
      have hV' := (hφV β₁ h₁'.1 h₁'.2).symm.trans (heqφ ▸ hφV β₂ h₂'.1 h₂'.2)
      have hW' := (hφW β₁ h₁'.1 h₁'.2).symm.trans (heqφ ▸ hφW β₂ h₂'.1 h₂'.2)
      simp only [List.cons.injEq, and_true] at hW'
      have hs := congrArg Fin.val hU'
      have ht := congrArg Fin.val hV'
      simp only at hs ht
      have hl₁ : (φc β₁ h₁'.1 h₁'.2).val ∈ lets β₁ := by
        rw [hφν]; exact hν β₁ h₁'.1 h₁'.2
      have hl₂ : (φc β₁ h₁'.1 h₁'.2).val ∈ lets β₂ := by
        rw [hW', hφν]; exact hν β₂ h₂'.1 h₂'.2
      exact H.disj β₁ h₁'.1 β₂ h₂'.1 h₁'.2 hs ht _ hl₁ hl₂)
    (by simpa [L, CRPQ.numAtoms] using hk ζ hζ)
  -- the homomorphism
  refine ⟨fun x => match fi x with
    | some p => (j (e.symm p)).val
    | none => 0, ?_⟩
  intro α hα hv
  obtain ⟨a, b, ha, hb, w, hw, hp⟩ := hfi (α.src, sreLang n α.label, α.tgt)
    (List.mem_map.mpr ⟨_, hα, rfl⟩)
  rw [(H.shape α hα).1] at hw
  obtain ⟨c, hc, rfl⟩ := mem_sreLang_alt.mp hw
  obtain ⟨i, r, hr, h1, h2, hc'⟩ := (path_single Z a b c).mp hp
  obtain ⟨β, hβ, rfl⟩ := hsurj i (Finset.mem_univ _)
  have hβ' := (hmem1 β).mp hβ
  have hl1 := (List.length_eq_one_iff.mpr ⟨_, hφW β hβ'.1 hβ'.2⟩)
  have hr0 : r = 0 := by omega
  subst hr0
  refine ⟨β, hβ'.1, hβ'.2, ?_, ?_, ?_⟩
  · simp only [ha]
    have : e.symm a = .inl (U (φ β hβ'.1 hβ'.2)) := by rw [← h1]; simp [pos]
    rw [this, hφU β hβ'.1 hβ'.2]
  · simp only [hb]
    have : e.symm b = .inl (V (φ β hβ'.1 hβ'.2)) := by rw [← h2]; simp [pos, hl1]
    rw [this, hφV β hβ'.1 hβ'.2]
  · rw [← hφν β hβ'.1 hβ'.2]
    have : (W (φ β hβ'.1 hβ'.2))[0] = φc β hβ'.1 hβ'.2 := by simp [hφW β hβ'.1 hβ'.2]
    rw [← this, hc']
    exact hc

end No

section IsYes

variable {γ : SRECRPQ} {V1 : Finset ℕ} {mk : ℕ → ℕ}

/-- The input is a yes-instance iff `δ₁ ⊆ γ₂`. -/
theorem isYes_iff (q : Param) (I : Instance) (hq : I.query = [γ])
    (H : Hyp I.alphabetSize γ V1 mk) (hk : I.k = (At1 γ V1).card) :
    IsYes q I ↔ Contained γ V1 := by
  have hU : I.ucrpq = [γ.toCRPQ I.alphabetSize] := by simp [Instance.ucrpq, hq]
  have hwf : I.WellFormed 0 := by
    refine ⟨fun γ' hγ' => ?_, fun γ' hγ' => ?_⟩
    · rw [hq, List.mem_singleton] at hγ'
      subst hγ'
      intro α hα
      obtain ⟨hl, hne, hlt⟩ := H.shape α hα
      rw [hl]
      refine ⟨by simp, fun f hf => ?_⟩
      simp only [List.mem_singleton] at hf
      subst hf
      exact ⟨hne, hlt⟩
    · rw [hq, List.mem_singleton] at hγ'
      subst hγ'
      simp [H.out]
  have hreg : (delta1 I.alphabetSize γ V1).IsRegular := by
    intro α hα
    simp only [delta1, List.mem_map] at hα
    obtain ⟨β, -, rfl⟩ := hα
    exact Spec.isRegular_sreLang _ _
  cases q with
  | crpq =>
    simp only [IsYes]
    constructor
    · rintro ⟨γ', hγ', -, δ, -, har, hk', heq⟩
      rw [hq, List.cons.injEq] at hγ'
      obtain ⟨rfl, -⟩ := hγ'
      rw [hU] at heq
      refine contained_of_equiv H [δ] (fun ζ hζ => ?_) (fun ζ hζ => ?_) heq
      · rw [List.mem_singleton] at hζ; subst hζ; simpa [H.out] using har
      · rw [List.mem_singleton] at hζ; subst hζ; omega
    · intro hc
      refine ⟨γ, hq, by simpa [H.out] using hwf, delta1 I.alphabetSize γ V1, hreg,
        by simp [delta1, CRPQ.arity, H.out], by rw [delta1_numAtoms, hk], ?_⟩
      rw [hU]
      exact equiv_delta1 H hc
  | ucrpq =>
    simp only [IsYes]
    constructor
    · rintro ⟨r, hr, Δ, har, -, hk', heq⟩
      have hr0 : r = 0 := by
        have := hr.2 γ (by rw [hq]; simp)
        rw [H.out] at this; simp at this; omega
      subst hr0
      rw [hU] at heq
      exact contained_of_equiv H Δ har (fun ζ hζ => (hk' ζ hζ).trans hk.le) heq
    · intro hc
      refine ⟨0, hwf, [delta1 I.alphabetSize γ V1], ?_, ?_, ?_, ?_⟩
      · intro ζ hζ; rw [List.mem_singleton] at hζ; subst hζ; simp [delta1, CRPQ.arity]
      · intro ζ hζ; rw [List.mem_singleton] at hζ; subst hζ; exact hreg
      · intro ζ hζ; rw [List.mem_singleton] at hζ; subst hζ; rw [delta1_numAtoms, hk]
      · rw [hU]; exact equiv_delta1 H hc

end IsYes

end PG
