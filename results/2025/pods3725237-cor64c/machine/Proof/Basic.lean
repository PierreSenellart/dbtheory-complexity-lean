import Spec

/-!
# A generic criterion for minimization of special CRPQ(SRE) instances

We consider Boolean CRPQs `γ = δ₁ ∧ δ₂` whose atoms are all labelled by a single disjunction
`c₁ + ⋯ + cₘ` of letters, where

* `δ₁` (variables even) has pairwise disjoint letter sets, no letter `0`, and is "bipartite":
  no variable is both the target of an atom and the source of an atom;
* `δ₂` (variables odd) has the letter `0` in every atom.

Then `γ` is equivalent to a (U)CRPQ with at most `‖δ₁‖` atoms iff `δ₁ ⊆ δ₂`, which here is the
statement `Holds`: for every choice of one letter on every atom of `δ₁`, `δ₂` maps
homomorphically to the resulting graph.  This is the core of the "minimization is harder than
containment" argument (Lemma 6.3 of the paper, Claims E.12 and E.13), specialised to this class
of queries.
-/

namespace Proof
open Problem

abbrev Tri := ℕ × List ℕ × ℕ

def toAtom (t : Tri) : SREAtom := ⟨t.1, [.alt t.2.1], t.2.2⟩

def mkCRPQ (d1 d2 : List Tri) : SRECRPQ := ⟨[], (d1 ++ d2).map toAtom⟩

def mkInstance (n : ℕ) (d1 d2 : List Tri) : Instance := ⟨n, [mkCRPQ d1 d2], d1.length⟩

structure Good (n : ℕ) (d1 d2 : List Tri) : Prop where
  ne1 : ∀ a ∈ d1, a.2.1 ≠ []
  lt1 : ∀ a ∈ d1, ∀ c ∈ a.2.1, c < n ∧ c ≠ 0
  hash2 : ∀ a ∈ d2, 0 ∈ a.2.1
  lt2 : ∀ a ∈ d2, ∀ c ∈ a.2.1, c < n
  disj : d1.Pairwise (fun a b => ∀ c ∈ a.2.1, c ∉ b.2.1)
  par1 : ∀ a ∈ d1, a.1 % 2 = 0 ∧ a.2.2 % 2 = 0
  par2 : ∀ a ∈ d2, a.1 % 2 = 1 ∧ a.2.2 % 2 = 1
  bip : ∀ a ∈ d1, ∀ b ∈ d1, a.2.2 ≠ b.1

def HoldsFor (d1 d2 : List Tri) (χ : Tri → ℕ) : Prop :=
  ∃ h : ℕ → ℕ, ∀ d ∈ d2, ∃ a ∈ d1, a.1 = h d.1 ∧ a.2.2 = h d.2.2 ∧ χ a ∈ d.2.1

def Holds (d1 d2 : List Tri) : Prop :=
  ∀ χ : Tri → ℕ, (∀ a ∈ d1, χ a ∈ a.2.1) → HoldsFor d1 d2 χ

/-! ## Basic semantic lemmas -/

def langOf (n : ℕ) (t : Tri) : ℕ × Language (Fin n) × ℕ := (t.1, sreLang n [.alt t.2.1], t.2.2)

theorem mem_sreLang_alt {n : ℕ} {ls : List ℕ} {w : List (Fin n)} :
    w ∈ sreLang n [.alt ls] ↔ ∃ c : Fin n, c.val ∈ ls ∧ w = [c] := by
  unfold sreLang
  simp only [List.map_cons, List.map_nil]
  rw [List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem path_single {n : ℕ} (G : Database n) (u v : Fin G.N) (c : Fin n) :
    G.Path u [c] v ↔ G.edge u c v := by
  simp [Database.Path]

theorem mkCRPQ_toCRPQ (n : ℕ) (d1 d2 : List Tri) :
    (mkCRPQ d1 d2).toCRPQ n = ⟨[], (d1 ++ d2).map (langOf n)⟩ := by
  simp [mkCRPQ, SRECRPQ.toCRPQ, List.map_map, toAtom, Function.comp_def]
  rfl

/-- Satisfaction of an atom `x —L→ y` under the partial assignment `f`. -/
def AtomSat {n : ℕ} (G : Database n) (f : ℕ → Option (Fin G.N)) (α : ℕ × Language (Fin n) × ℕ) :
    Prop :=
  ∃ u v, f α.1 = some u ∧ f α.2.2 = some v ∧ ∃ w ∈ α.2.1, G.Path u w v

theorem atomSat_langOf {n : ℕ} (G : Database n) (f : ℕ → Option (Fin G.N)) (t : Tri) :
    AtomSat G f (langOf n t) ↔
      ∃ u v, f t.1 = some u ∧ f t.2.2 = some v ∧ ∃ c : Fin n, c.val ∈ t.2.1 ∧ G.edge u c v := by
  simp only [AtomSat, langOf, mem_sreLang_alt]
  constructor
  · rintro ⟨u, v, hu, hv, w, ⟨c, hc, rfl⟩, hp⟩
    exact ⟨u, v, hu, hv, c, hc, (path_single G u v c).1 hp⟩
  · rintro ⟨u, v, hu, hv, c, hc, he⟩
    exact ⟨u, v, hu, hv, [c], ⟨c, hc, rfl⟩, (path_single G u v c).2 he⟩

theorem sat_bool {n : ℕ} {q : CRPQ n} (hq : q.outputs = []) (G : Database n)
    (t : List (Fin G.N)) :
    q.Sat G t ↔ t = [] ∧ ∃ f : ℕ → Option (Fin G.N), ∀ α ∈ q.atoms, AtomSat G f α := by
  unfold CRPQ.Sat AtomSat
  rw [hq]
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨?_, f, h⟩
    rcases t with _ | ⟨x, t⟩
    · rfl
    · simp at hf
  · rintro ⟨rfl, f, h⟩
    exact ⟨f, by simp, h⟩

theorem sat_mono_eq {n : ℕ} (q : CRPQ n) (G : Database n) (t : List (Fin G.N)) :
    q.Sat G t ↔ ∃ f : ℕ → Option (Fin G.N), q.outputs.map f = t.map some ∧
      ∀ α ∈ q.atoms, AtomSat G f α := Iff.rfl

/-! ## Regularity of single-letter languages -/

def altDFA (n : ℕ) (ls : List ℕ) : DFA (Fin n) (Fin 3) where
  step s c := if s = 0 ∧ c.val ∈ ls then 1 else 2
  start := 0
  accept := {1}

theorem altDFA_evalFrom_two (n : ℕ) (ls : List ℕ) (w : List (Fin n)) :
    (altDFA n ls).evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [DFA.evalFrom_cons]
    have : (altDFA n ls).step 2 c = 2 := by simp [altDFA]
    rw [this, ih]

theorem altDFA_evalFrom_one (n : ℕ) (ls : List ℕ) (c : Fin n) (w : List (Fin n)) :
    (altDFA n ls).evalFrom 1 (c :: w) = 2 := by
  rw [DFA.evalFrom_cons]
  have : (altDFA n ls).step 1 c = 2 := by simp [altDFA]
  rw [this, altDFA_evalFrom_two]

theorem langOf_isRegular (n : ℕ) (t : Tri) : (langOf n t).2.1.IsRegular := by
  refine ⟨Fin 3, inferInstance, altDFA n t.2.1, ?_⟩
  ext w
  simp only [langOf]
  rw [DFA.mem_accepts, mem_sreLang_alt]
  rcases w with _ | ⟨c, w⟩
  · simp [DFA.eval, DFA.evalFrom, altDFA]
  · simp only [DFA.eval, DFA.evalFrom_cons]
    by_cases hc : c.val ∈ t.2.1
    · have h1 : (altDFA n t.2.1).step (altDFA n t.2.1).start c = 1 := by simp [altDFA, hc]
      rw [h1]
      rcases w with _ | ⟨c', w⟩
      · simp [DFA.evalFrom, altDFA, hc]
      · rw [altDFA_evalFrom_one]
        simp [altDFA]
    · have h1 : (altDFA n t.2.1).step (altDFA n t.2.1).start c = 2 := by simp [altDFA, hc]
      rw [h1, altDFA_evalFrom_two]
      simp only [altDFA, Set.mem_singleton_iff, Fin.reduceEq, false_iff, not_exists, not_and]
      intro c' hc' heq
      simp only [List.cons.injEq] at heq
      exact hc (heq.1 ▸ hc')

/-! ## The target query and the easy direction -/

def target (n : ℕ) (d1 : List Tri) : CRPQ n := ⟨[], d1.map (langOf n)⟩

theorem ucrpq_mkInstance (n : ℕ) (d1 d2 : List Tri) :
    (mkInstance n d1 d2).ucrpq = [⟨[], (d1 ++ d2).map (langOf n)⟩] := by
  simp [Instance.ucrpq, mkInstance, mkCRPQ_toCRPQ]

theorem ucrpq_sat_singleton {n : ℕ} (q : CRPQ n) (G : Database n) (t : List (Fin G.N)) :
    UCRPQ.Sat [q] G t ↔ q.Sat G t := by
  simp [UCRPQ.Sat]

theorem equiv_target {n : ℕ} {d1 d2 : List Tri} (hG : Good n d1 d2) (hH : Holds d1 d2) :
    UCRPQ.Equiv (n := n) (mkInstance n d1 d2).ucrpq [target n d1] := by
  intro G t
  show UCRPQ.Sat (n := n) [(mkCRPQ d1 d2).toCRPQ n] G t ↔ UCRPQ.Sat (n := n) [target n d1] G t
  rw [mkCRPQ_toCRPQ, ucrpq_sat_singleton, ucrpq_sat_singleton, sat_bool rfl, sat_bool rfl]
  refine and_congr_right fun _ => ?_
  simp only [target, List.map_append, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun α hα => hf α (.inl hα)⟩
  · rintro ⟨f1, h1⟩
    have h1' : ∀ a ∈ d1, ∃ u v, f1 a.1 = some u ∧ f1 a.2.2 = some v ∧
        ∃ c : Fin n, c.val ∈ a.2.1 ∧ G.edge u c v := fun a ha =>
      (atomSat_langOf G f1 a).1 (h1 _ ⟨a, ha, rfl⟩)
    have hc : ∀ a : Tri, ∃ c : ℕ, a ∈ d1 → (c ∈ a.2.1 ∧ ∃ u v, f1 a.1 = some u ∧
        f1 a.2.2 = some v ∧ ∃ c' : Fin n, c'.val = c ∧ G.edge u c' v) := by
      intro a
      by_cases ha : a ∈ d1
      · obtain ⟨u, v, hu, hv, c, hcm, he⟩ := h1' a ha
        exact ⟨c.val, fun _ => ⟨hcm, u, v, hu, hv, c, rfl, he⟩⟩
      · exact ⟨0, fun h => absurd h ha⟩
    choose χ hχ using hc
    obtain ⟨h, hh⟩ := hH χ (fun a ha => (hχ a ha).1)
    refine ⟨fun x => if x % 2 = 1 then f1 (h x) else f1 x, ?_⟩
    rintro α (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · rw [atomSat_langOf]
      have hp := hG.par1 a ha
      simp only [hp.1, hp.2, zero_ne_one, ite_false]
      exact h1' a ha
    · rw [atomSat_langOf]
      have hp := hG.par2 a ha
      simp only [hp.1, hp.2, ite_true]
      obtain ⟨b, hb, e1, e2, hcb⟩ := hh a ha
      obtain ⟨_, u, v, hu, hv, c', hc', he⟩ := hχ b hb
      refine ⟨u, v, e1 ▸ hu, e2 ▸ hv, c', hc' ▸ hcb, he⟩

theorem wellFormed_mkInstance {n : ℕ} {d1 d2 : List Tri} (hG : Good n d1 d2) :
    (mkInstance n d1 d2).WellFormed 0 := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [mkInstance, List.mem_singleton] at hq
    subst hq
    intro α hα
    simp only [mkCRPQ, List.map_append, List.mem_append, List.mem_map] at hα
    rcases hα with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨by simp [toAtom], ?_⟩
      intro f hf
      simp only [toAtom, List.mem_singleton] at hf
      subst hf
      exact ⟨hG.ne1 a ha, fun c hc => (hG.lt1 a ha c hc).1⟩
    · refine ⟨by simp [toAtom], ?_⟩
      intro f hf
      simp only [toAtom, List.mem_singleton] at hf
      subst hf
      exact ⟨List.ne_nil_of_mem (hG.hash2 a ha), fun c hc => hG.lt2 a ha c hc⟩
  · intro q hq
    simp only [mkInstance, List.mem_singleton] at hq
    subst hq
    rfl

theorem isYes_of_holds {n : ℕ} {d1 d2 : List Tri} (hG : Good n d1 d2) (hH : Holds d1 d2)
    (q : Param) : IsYes q (mkInstance n d1 d2) := by
  have hE := equiv_target hG hH
  cases q
  · have hreg : (target n d1).IsRegular := by
      intro α hα
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hα
      exact langOf_isRegular n a
    have hnum : (target n d1).numAtoms ≤ d1.length := by simp [target, CRPQ.numAtoms]
    exact ⟨mkCRPQ d1 d2, rfl, wellFormed_mkInstance hG, target n d1, hreg, rfl, hnum, hE⟩
  · have hreg : (target n d1).IsRegular := by
      intro α hα
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hα
      exact langOf_isRegular n a
    have hnum : (target n d1).numAtoms ≤ d1.length := by simp [target, CRPQ.numAtoms]
    refine ⟨0, wellFormed_mkInstance hG, [target n d1], ?_, ?_, ?_, hE⟩
    · intro δ hδ
      obtain rfl := List.mem_singleton.1 hδ
      rfl
    · intro δ hδ
      obtain rfl := List.mem_singleton.1 hδ
      exact hreg
    · intro δ hδ
      obtain rfl := List.mem_singleton.1 hδ
      exact hnum

/-! ## The hard direction -/

def bound (d1 : List Tri) : ℕ := (d1.map fun a => a.1 + a.2.2).sum + 1

theorem lt_bound {d1 : List Tri} {a : Tri} (ha : a ∈ d1) : a.1 < bound d1 ∧ a.2.2 < bound d1 := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Tri => a.1 + a.2.2) ha)
  unfold bound
  omega

/-- The canonical database of `δ₁` for the choice `χ`, plus an extra node with a `0`-loop. -/
def G0 (n : ℕ) (d1 : List Tri) (χ : Tri → ℕ) : Database n where
  N := bound d1 + 1
  edge u c v := (∃ a ∈ d1, a.1 = u.val ∧ a.2.2 = v.val ∧ χ a = c.val) ∨
    (u.val = bound d1 ∧ v.val = bound d1 ∧ c.val = 0)

/-- A path from `u` to `v` labelled `w` going through the edge `x —c→ y`. -/
def PathUses {n : ℕ} (G : Database n) :
    Fin G.N → List (Fin n) → Fin G.N → Fin G.N → Fin n → Fin G.N → Prop
  | _, [], _, _, _, _ => False
  | u, a :: w, v, x, c, y => ∃ u', G.edge u a u' ∧ G.Path u' w v ∧
      ((u = x ∧ a = c ∧ u' = y) ∨ PathUses G u' w v x c y)

theorem path_restrict {n : ℕ} (G : Database n) (E : Fin G.N → Fin n → Fin G.N → Prop)
    {u v : Fin G.N} {w : List (Fin n)} (hp : G.Path u w v)
    (hE : ∀ x c y, PathUses G u w v x c y → E x c y) :
    (⟨G.N, E⟩ : Database n).Path u w v := by
  induction w generalizing u with
  | nil => exact hp
  | cons a w ih =>
    obtain ⟨u', he, hp'⟩ := hp
    exact ⟨u', hE u a u' ⟨u', he, hp', .inl ⟨rfl, rfl, rfl⟩⟩,
      ih hp' fun x c y h => hE x c y ⟨u', he, hp', .inr h⟩⟩

section G0lemmas
variable {n : ℕ} {d1 d2 : List Tri} {χ : Tri → ℕ}

theorem G0_edge_ne {x y : Fin (G0 n d1 χ).N} {c : Fin n} (he : (G0 n d1 χ).edge x c y)
    (hc : c.val ≠ 0) : ∃ a ∈ d1, a.1 = x.val ∧ a.2.2 = y.val ∧ χ a = c.val := by
  rcases he with h | ⟨_, _, h⟩
  · exact h
  · exact absurd h hc

theorem G0_no_in (hG : Good n d1 d2) {p x : Fin (G0 n d1 χ).N} {c : Fin n}
    (he : (G0 n d1 χ).edge p c x) {a : Tri} (ha : a ∈ d1) (hax : a.1 = x.val) : False := by
  rcases he with ⟨b, hb, _, hbx, _⟩ | ⟨_, hx, _⟩
  · exact hG.bip b hb a ha (hbx.trans hax.symm)
  · have := (lt_bound ha).1
    omega

theorem G0_no_out (hG : Good n d1 d2) {y p : Fin (G0 n d1 χ).N} {c : Fin n}
    (he : (G0 n d1 χ).edge y c p) {a : Tri} (ha : a ∈ d1) (hay : a.2.2 = y.val) : False := by
  rcases he with ⟨b, hb, hby, _, _⟩ | ⟨hy, _, _⟩
  · exact hG.bip a ha b hb (hay.trans hby.symm)
  · have := (lt_bound ha).2
    omega

theorem G0_pathUses (hG : Good n d1 d2) {u v x y : Fin (G0 n d1 χ).N} {w : List (Fin n)}
    {c : Fin n} (h : PathUses (G0 n d1 χ) u w v x c y) (hc : c.val ≠ 0) :
    w = [c] ∧ u = x ∧ v = y ∧ (G0 n d1 χ).edge x c y := by
  induction w generalizing u with
  | nil => exact h.elim
  | cons a w ih =>
    obtain ⟨u', he, hp, hor⟩ := h
    rcases hor with ⟨rfl, rfl, rfl⟩ | hrec
    · obtain ⟨b, hb, _, hby, _⟩ := G0_edge_ne he hc
      rcases w with _ | ⟨a', w'⟩
      · exact ⟨rfl, rfl, hp.symm, he⟩
      · obtain ⟨u'', he', _⟩ := hp
        exact (G0_no_out hG he' hb hby).elim
    · obtain ⟨rfl, rfl, rfl, he2⟩ := ih hrec
      obtain ⟨b, hb, hbx, _, _⟩ := G0_edge_ne he2 hc
      exact (G0_no_in hG he hb hbx).elim

theorem sat_G0 (hG : Good n d1 d2) (hχ : ∀ a ∈ d1, χ a ∈ a.2.1) :
    (⟨[], (d1 ++ d2).map (langOf n)⟩ : CRPQ n).Sat (G0 n d1 χ) [] := by
  rw [sat_bool rfl]
  refine ⟨rfl, fun x => if x % 2 = 1 then some ⟨bound d1, Nat.lt_succ_self _⟩ else
    if hx : x < bound d1 + 1 then some ⟨x, hx⟩ else none, ?_⟩
  intro α hα
  simp only [List.map_append, List.mem_append, List.mem_map] at hα
  rcases hα with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [atomSat_langOf]
    have hp := hG.par1 a ha
    have hb := lt_bound ha
    have hcn := hG.lt1 a ha (χ a) (hχ a ha)
    have hN : (G0 n d1 χ).N = bound d1 + 1 := rfl
    refine ⟨⟨a.1, by omega⟩, ⟨a.2.2, by omega⟩, ?_, ?_, ⟨χ a, hcn.1⟩, hχ a ha,
      .inl ⟨a, ha, rfl, rfl, rfl⟩⟩
    · simp only [hp.1, zero_ne_one, ite_false]
      rw [dif_pos (by omega)]
    · simp only [hp.2, zero_ne_one, ite_false]
      rw [dif_pos (by omega)]
  · rw [atomSat_langOf]
    have hp := hG.par2 a ha
    have h0 := hG.hash2 a ha
    refine ⟨⟨bound d1, Nat.lt_succ_self _⟩, ⟨bound d1, Nat.lt_succ_self _⟩, ?_, ?_,
      ⟨0, by have := hG.lt2 a ha 0 h0; omega⟩, h0, .inr ⟨rfl, rfl, rfl⟩⟩
    · simp [hp.1]
    · simp [hp.2]

end G0lemmas

theorem core {n : ℕ} {d1 d2 : List Tri} (hG : Good n d1 d2) {χ : Tri → ℕ}
    (ζ : CRPQ n) (hlen : ζ.atoms.length ≤ d1.length)
    (h0 : ζ.Sat (G0 n d1 χ) [])
    (himp : ∀ G : Database n, ζ.Sat G [] →
      (⟨[], (d1 ++ d2).map (langOf n)⟩ : CRPQ n).Sat G []) :
    HoldsFor d1 d2 χ := by
  obtain ⟨f, hfo, hfa⟩ := h0
  have hpick : ∀ i : Fin ζ.atoms.length, ∃ u v : Fin (G0 n d1 χ).N, ∃ w : List (Fin n),
      f (ζ.atoms[i.1]).1 = some u ∧ f (ζ.atoms[i.1]).2.2 = some v ∧ w ∈ (ζ.atoms[i.1]).2.1 ∧
        (G0 n d1 χ).Path u w v := by
    intro i
    obtain ⟨u, v, hu, hv, w, hw, hp⟩ := hfa _ (List.getElem_mem i.2)
    exact ⟨u, v, w, hu, hv, hw, hp⟩
  choose U V Wd hU hV hW hP using hpick
  let W : Database n := ⟨(G0 n d1 χ).N, fun x c y => ∃ i, PathUses (G0 n d1 χ) (U i) (Wd i) (V i) x c y⟩
  have hWsat : ζ.Sat W [] := by
    refine ⟨f, hfo, fun α hα => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hα
    exact ⟨U ⟨i, hi⟩, V ⟨i, hi⟩, hU ⟨i, hi⟩, hV ⟨i, hi⟩, Wd ⟨i, hi⟩, hW ⟨i, hi⟩,
      path_restrict _ _ (hP ⟨i, hi⟩) fun x c y h => ⟨⟨i, hi⟩, h⟩⟩
  obtain ⟨_, f', hf'⟩ := (sat_bool rfl W []).1 (himp W hWsat)
  -- every atom of `δ₁` is covered by a one-letter atom of `ζ`
  have hcover : ∀ a ∈ d1, ∃ i : ℕ, ∃ hi : i < ζ.atoms.length, ∃ c : Fin n,
      c.val ∈ a.2.1 ∧ Wd ⟨i, hi⟩ = [c] := by
    intro a ha
    obtain ⟨p, q, _, _, c, hc, i, hi⟩ := (atomSat_langOf W f' a).1
      (hf' _ (List.mem_map_of_mem (List.mem_append_left _ ha)))
    obtain ⟨hw, _⟩ := G0_pathUses hG hi (hG.lt1 a ha c hc).2
    exact ⟨i.1, i.2, c, hc, hw⟩
  classical
  let g : Tri → ℕ := fun a => if h : a ∈ d1 then Classical.choose (hcover a h) else 0
  have hg : ∀ a (h : a ∈ d1), ∃ hi : g a < ζ.atoms.length, ∃ c : Fin n,
      c.val ∈ a.2.1 ∧ Wd ⟨g a, hi⟩ = [c] := by
    intro a h
    simp only [g, dif_pos h]
    exact Classical.choose_spec (hcover a h)
  have hsymm : ∀ a ∈ d1, ∀ b ∈ d1, a ≠ b → ∀ c ∈ a.2.1, c ∉ b.2.1 := by
    intro a ha b hb hab
    have : Std.Symm (fun a b : Tri => ∀ c ∈ a.2.1, c ∉ b.2.1) :=
      ⟨fun x y h c hc hc' => h c hc' hc⟩
    exact hG.disj.forall ha hb hab
  have hinj : Set.InjOn g d1.toFinset := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
    obtain ⟨hia, ca, hca, hwa⟩ := hg a ha
    obtain ⟨hib, cb, hcb, hwb⟩ := hg b hb
    have : Wd ⟨g a, hia⟩ = Wd ⟨g b, hib⟩ := by
      congr 1
      exact Fin.ext hab
    rw [hwa, hwb, List.cons.injEq] at this
    by_contra hne
    exact hsymm a ha b hb hne ca hca (this.1 ▸ hcb)
  have hnodup : d1.Nodup := by
    refine hG.disj.imp_of_mem fun {a b} ha _ h hab => ?_
    subst hab
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hG.ne1 a ha)
    exact h c hc hc
  have hsub : d1.toFinset.image g ⊆ Finset.range ζ.atoms.length := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    simp only [List.mem_toFinset] at ha
    exact Finset.mem_range.2 (hg a ha).1
  have hcard : (d1.toFinset.image g).card = d1.length := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup]
  have himage : d1.toFinset.image g = Finset.range ζ.atoms.length :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range]; exact hlen)
  -- hence every atom of `ζ` is a single non-`0` edge
  have hall : ∀ i : Fin ζ.atoms.length, ∃ c : Fin n, c.val ≠ 0 ∧ Wd i = [c] := by
    intro i
    have : i.1 ∈ d1.toFinset.image g := by rw [himage]; exact Finset.mem_range.2 i.2
    obtain ⟨a, ha, hai⟩ := Finset.mem_image.1 this
    simp only [List.mem_toFinset] at ha
    obtain ⟨hia, c, hc, hw⟩ := hg a ha
    refine ⟨c, (hG.lt1 a ha c hc).2, ?_⟩
    have : (⟨g a, hia⟩ : Fin ζ.atoms.length) = i := Fin.ext hai
    rw [← this, hw]
  have hWedge : ∀ x c y, W.edge x c y → ∃ a ∈ d1, a.1 = x.val ∧ a.2.2 = y.val ∧ χ a = c.val := by
    rintro x c y ⟨i, hi⟩
    obtain ⟨c', hc', hw⟩ := hall i
    rw [hw] at hi
    obtain ⟨u', he, _, hor⟩ := hi
    rcases hor with ⟨rfl, rfl, rfl⟩ | hf
    · exact G0_edge_ne he hc'
    · exact hf.elim
  refine ⟨fun x => ((f' x).map Fin.val).getD 0, fun d hd => ?_⟩
  obtain ⟨p, q, hp, hq, c, hc, he⟩ := (atomSat_langOf W f' d).1
    (hf' _ (List.mem_map_of_mem (List.mem_append_right _ hd)))
  obtain ⟨a, ha, h1, h2, h3⟩ := hWedge p c q he
  refine ⟨a, ha, ?_, ?_, h3 ▸ hc⟩
  · simp [hp, h1]
  · simp [hq, h2]

theorem holds_of_isYes {n : ℕ} {d1 d2 : List Tri} (hG : Good n d1 d2) (q : Param)
    (hY : IsYes q (mkInstance n d1 d2)) : Holds d1 d2 := by
  intro χ hχ
  have hsat0 := sat_G0 (n := n) hG hχ
  have hγ : ∀ G : Database n, UCRPQ.Sat (n := n) (mkInstance n d1 d2).ucrpq G [] ↔
      (⟨[], (d1 ++ d2).map (langOf n)⟩ : CRPQ n).Sat G [] := by
    intro G
    show UCRPQ.Sat (n := n) [(mkCRPQ d1 d2).toCRPQ n] G [] ↔ _
    rw [mkCRPQ_toCRPQ, ucrpq_sat_singleton]
  cases q
  · obtain ⟨_, _, _, δ, _, _, hnum, hE⟩ := hY
    refine core (n := n) hG δ hnum ?_ ?_
    · exact (ucrpq_sat_singleton (n := n) δ _ _).1 ((hE _ []).1 ((hγ _).2 hsat0))
    · intro G hδ
      exact (hγ G).1 ((hE G []).2 ((ucrpq_sat_singleton (n := n) δ _ _).2 hδ))
  · obtain ⟨_, _, Δ, _, _, hnum, hE⟩ := hY
    obtain ⟨ζ, hζ, hsat⟩ := (hE _ []).1 ((hγ _).2 hsat0)
    exact core (n := n) hG ζ (hnum ζ hζ) hsat fun G h => (hγ G).1 ((hE G []).2 ⟨ζ, hζ, h⟩)

theorem isYes_iff {n : ℕ} {d1 d2 : List Tri} (hG : Good n d1 d2) (q : Param) :
    IsYes q (mkInstance n d1 d2) ↔ Holds d1 d2 :=
  ⟨holds_of_isYes hG q, fun h => isYes_of_holds hG h q⟩

end Proof
