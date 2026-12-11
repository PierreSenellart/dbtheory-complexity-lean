import Proof.Walk
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# Hardness gadgets (semantic level) and the reduction from vertex cover

A gadget is given by its completed database `D` (a list of facts on local nodes), the two
endpoint facts `Fin = (sin, a, tin)` and `Fout = (sout, a, tout)`, and an odd path of facts
`Fin, mid, Fout` such that (A) every `L`-walk of `D` contains two consecutive facts of the path,
and (B) every two consecutive facts of the path are the only facts of the path in some
`L`-walk, whose other facts are dominated (through `phi`) by one of them.
This is the condensation argument of Proposition 4.11 of the paper.
-/

namespace Res

open Problem Cslib.Complexity

/-! ### Covering consecutive pairs of a list -/

/-- Every two consecutive elements of the list have one in `X`. -/
def Cov (X : Fact → Prop) : List Fact → Prop
  | x :: y :: l => (X x ∨ X y) ∧ Cov X (y :: l)
  | _ => True

theorem cov_iff (X : Fact → Prop) (d : Fact) (l : List Fact) :
    Cov X l ↔ ∀ i, i + 1 < l.length → X (l.getD i d) ∨ X (l.getD (i + 1) d) := by
  induction l with
  | nil => simp [Cov]
  | cons x l ih =>
    cases l with
    | nil => simp [Cov]
    | cons y l =>
      simp only [Cov, List.length_cons]
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        cases i with
        | zero => simpa using h1
        | succ i =>
          have := h2 i (by simp at hi ⊢; omega)
          simpa using this
      · intro h
        refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
        have := h (i + 1) (by simp at hi ⊢; omega)
        simpa using this

theorem Cov.tail {X : Fact → Prop} {x : Fact} {l : List Fact} (h : Cov X (x :: l)) : Cov X l := by
  cases l with
  | nil => trivial
  | cons y l => exact h.2

theorem Cov.left {X : Fact → Prop} {l : List Fact} : ∀ {r : List Fact}, Cov X (l ++ r) → Cov X l := by
  induction l with
  | nil => intro _ _; trivial
  | cons x l ih =>
    intro r h
    cases l with
    | nil => trivial
    | cons y l =>
      exact ⟨h.1, ih h.2⟩

theorem cov_count (X : Fact → Prop) [DecidablePred X] :
    ∀ l : List Fact, Cov X l → l.length / 2 ≤ l.countP (fun x => decide (X x))
  | [] => fun _ => by simp
  | [_] => fun _ => by simp
  | x :: y :: l => fun h => by
    have ih := cov_count X l h.2.tail
    have hxy := h.1
    simp only [List.countP_cons, List.length_cons]
    rcases hxy with hx | hy
    · simp only [hx, decide_true, ite_true]
      split_ifs <;> omega
    · simp only [hy, decide_true, ite_true]
      split_ifs <;> omega

/-- Facts at even positions. -/
def evens : List Fact → List Fact
  | a :: _ :: l => a :: evens l
  | [a] => [a]
  | [] => []

/-- Facts at odd positions. -/
def odds : List Fact → List Fact
  | _ :: b :: l => b :: odds l
  | _ => []

theorem length_evens : ∀ l : List Fact, l.length % 2 = 0 → (evens l).length = l.length / 2
  | [] => fun _ => rfl
  | [_] => fun h => by simp at h
  | _ :: _ :: l => fun h => by
    simp only [evens, List.length_cons] at h ⊢
    rw [length_evens l (by omega)]
    omega

theorem length_odds : ∀ l : List Fact, l.length % 2 = 0 → (odds l).length = l.length / 2
  | [] => fun _ => rfl
  | [_] => fun h => by simp at h
  | _ :: _ :: l => fun h => by
    simp only [odds, List.length_cons] at h ⊢
    rw [length_odds l (by omega)]
    omega

theorem evens_sub : ∀ l : List Fact, ∀ x ∈ evens l, x ∈ l
  | [] => by simp [evens]
  | [_] => by simp [evens]
  | a :: b :: l => by
    intro x hx
    simp only [evens, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · simp [evens_sub l x hx]

theorem odds_sub : ∀ l : List Fact, ∀ x ∈ odds l, x ∈ l
  | [] => by simp [odds]
  | [_] => by simp [odds]
  | a :: b :: l => by
    intro x hx
    simp only [odds, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · simp [odds_sub l x hx]

theorem cov_odds (X : Fact → Prop) (y : Fact) :
    ∀ (mid : List Fact) (x : Fact), mid.length % 2 = 0 → X x → (∀ g ∈ odds mid, X g) →
      Cov X (x :: (mid ++ [y]))
  | [], x => fun _ hx _ => ⟨Or.inl hx, trivial⟩
  | [_], _ => fun h => by simp at h
  | q0 :: q1 :: l, x => fun hl hx hodd => by
    have h1 : X q1 := hodd q1 (by simp [odds])
    have ih := cov_odds X y l q1 (by simp at hl; omega) h1
      (fun g hg => hodd g (by simp [odds, hg]))
    exact ⟨Or.inl hx, Or.inr h1, ih⟩

theorem cov_evens (X : Fact → Prop) (y : Fact) (hy : X y) :
    ∀ (mid : List Fact) (x : Fact), mid.length % 2 = 0 → (∀ g ∈ evens mid, X g) →
      Cov X (x :: (mid ++ [y]))
  | [], x => fun _ _ => ⟨Or.inr hy, trivial⟩
  | [_], _ => fun h => by simp at h
  | q0 :: q1 :: l, x => fun hl hev => by
    have h0 : X q0 := hev q0 (by simp [evens])
    have ih := cov_evens X y hy l q1 (by simp at hl; omega)
      (fun g hg => hev g (by simp [evens, hg]))
    exact ⟨Or.inr h0, Or.inl h0, ih⟩

/-- If neither end is covered, the inner part needs one more element. -/
theorem cov_count_bad (X : Fact → Prop) [DecidablePred X] (x y : Fact) (mid : List Fact)
    (hl : mid.length % 2 = 0) (h : Cov X (x :: (mid ++ [y]))) (hx : ¬ X x) (hy : ¬ X y) :
    mid.length / 2 + 1 ≤ mid.countP (fun g => decide (X g)) := by
  rcases mid with _ | ⟨q0, mid⟩
  · simp only [List.nil_append] at h
    exact absurd h.1 (by tauto)
  · have hq0 : X q0 := h.1.resolve_left hx
    rcases List.eq_nil_or_concat mid with rfl | ⟨mid', q1, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at h hl ⊢
      have hc : Cov X (q0 :: (mid' ++ [q1] ++ [y])) := h.2
      have hq1 : X q1 := by
        have := (cov_iff X y _).1 hc (mid'.length + 1) (by simp)
        simp only [List.append_assoc, List.cons_append, List.singleton_append] at this
        rcases this with h1 | h1
        · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right] using h1
        · exfalso; apply hy
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right] using h1
      have hm : Cov X mid' := by
        have := hc.tail
        rw [List.append_assoc] at this
        exact this.left
      have := cov_count X mid' hm
      simp only [List.length_cons, List.length_append, List.length_nil] at hl ⊢
      simp only [List.countP_cons, List.countP_append, List.countP_nil, hq0, hq1, decide_true,
        ite_true]
      omega

/-! ### Semantic gadgets -/

/-- A (completed) gadget: local facts, endpoint data, the middle of the path, and the
domination map. -/
structure SG where
  D : List Fact
  sin : ℕ
  tin : ℕ
  sout : ℕ
  tout : ℕ
  a : ℕ
  C : ℕ
  mid : List Fact
  phi : Fact → Fact

namespace SG

variable (G : SG)

/-- The endpoint fact on the in-side. -/
def Fin : Fact := (G.sin, G.a, G.tin)
/-- The endpoint fact on the out-side. -/
def Fout : Fact := (G.sout, G.a, G.tout)
/-- The odd path. -/
def path : List Fact := G.Fin :: (G.mid ++ [G.Fout])

/-- Validity of a gadget for the language `L` over the alphabet `Sig`. -/
structure Valid (Sig : Finset ℕ) (L : Finset (List ℕ)) : Prop where
  dist : G.sin ≠ G.tin ∧ G.sin ≠ G.sout ∧ G.sin ≠ G.tout ∧ G.tin ≠ G.sout ∧ G.tin ≠ G.tout ∧
    G.sout ≠ G.tout
  fin_mem : G.Fin ∈ G.D
  fout_mem : G.Fout ∈ G.D
  pre : ∀ f ∈ G.D, f ≠ G.Fin → f ≠ G.Fout →
    f.2.2 ≠ G.sin ∧ f.2.2 ≠ G.tin ∧ f.2.2 ≠ G.sout ∧ f.2.2 ≠ G.tout ∧ f.1 ≠ G.sin ∧
      f.1 ≠ G.sout
  bound : ∀ f ∈ G.D, f.1 < G.C ∧ f.2.2 < G.C
  alpha : ∀ f ∈ G.D, f.2.1 ∈ Sig
  meven : G.mid.length % 2 = 0
  pnodup : G.path.Nodup
  msub : ∀ f ∈ G.mid, f ∈ G.D
  A : ∀ W, IsW W → (∀ f ∈ W, f ∈ G.D) → lbl W ∈ L →
    ∃ i, i + 1 < G.path.length ∧ G.path.getD i default ∈ W ∧ G.path.getD (i + 1) default ∈ W
  B : ∀ i, i + 1 < G.path.length → ∃ W, IsW W ∧ (∀ f ∈ W, f ∈ G.D) ∧ lbl W ∈ L ∧
    ∀ f ∈ W, f = G.path.getD i default ∨ f = G.path.getD (i + 1) default ∨
      (f ∉ G.path ∧ (G.phi f = G.path.getD i default ∨ G.phi f = G.path.getD (i + 1) default))

/-! ### The encoding of a graph -/

/-- Global name of a local node in the copy number `i` for the edge `(u, v)`. -/
def nd (u v i n : ℕ) : ℕ :=
  if n = G.sin then 4 * u else if n = G.tin then 4 * u + 1 else
  if n = G.sout then 4 * v else if n = G.tout then 4 * v + 1 else 4 * (G.C * i + n) + 2

/-- Image of a local fact in a copy. -/
def img (c : (ℕ × ℕ) × ℕ) (f : Fact) : Fact :=
  (G.nd c.1.1 c.1.2 c.2 f.1, f.2.1, G.nd c.1.1 c.1.2 c.2 f.2.2)

/-- The endpoint fact of a vertex. -/
def vF (u : ℕ) : Fact := (4 * u, G.a, 4 * u + 1)

end SG

/-- The declared edges between distinct declared vertices. -/
def fe (gr : Graph) : List (ℕ × ℕ) :=
  gr.edges.filter (fun e => decide (e.1 ≠ e.2) && decide (e.1 ∈ gr.vertices) &&
    decide (e.2 ∈ gr.vertices))

/-- The copies of the gadget: one per declared edge, numbered. -/
def copies (gr : Graph) : List ((ℕ × ℕ) × ℕ) := (fe gr).zipIdx

namespace SG

variable (G : SG)

/-- The database encoding the graph. -/
def xi (gr : Graph) : List Fact :=
  gr.vertices.map G.vF ++ (copies gr).flatMap (fun c => G.D.map (G.img c))

/-- The threshold. -/
def kk (gr : Graph) (k : ℕ) : ℕ := k + (copies gr).length * (G.mid.length / 2)

end SG

/-! ### Basic facts about copies -/

theorem mem_zipIdx_aux {α : Type} : ∀ (l : List α) (k : ℕ) (x : α) (i : ℕ),
    (x, i) ∈ l.zipIdx k → k ≤ i ∧ l[i - k]? = some x
  | [], _, _, _ => by simp
  | y :: l, k, x, i => by
    intro h
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_zipIdx_aux l (k + 1) x i h
      refine ⟨by omega, ?_⟩
      have : i - k = (i - (k + 1)) + 1 := by omega
      rw [this]
      simpa using h2

theorem nodup_zipIdx_aux {α : Type} : ∀ (l : List α) (k : ℕ), (l.zipIdx k).Nodup
  | [], _ => by simp
  | y :: l, k => by
    simp only [List.zipIdx_cons, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_zipIdx_aux l (k + 1)⟩
    have := (mem_zipIdx_aux l (k + 1) y k h).1
    omega

theorem copies_nodup (gr : Graph) : (copies gr).Nodup := nodup_zipIdx_aux _ 0

theorem copies_index {gr : Graph} {c c' : (ℕ × ℕ) × ℕ} (hc : c ∈ copies gr)
    (hc' : c' ∈ copies gr) (h : c.2 = c'.2) : c = c' := by
  obtain ⟨⟨u, v⟩, i⟩ := c
  obtain ⟨⟨u', v'⟩, i'⟩ := c'
  simp only at h
  subst h
  have h1 := (mem_zipIdx_aux _ 0 _ _ hc).2
  have h2 := (mem_zipIdx_aux _ 0 _ _ hc').2
  rw [h1] at h2
  simp only [Option.some.injEq] at h2
  rw [h2]

theorem copies_mem {gr : Graph} {c : (ℕ × ℕ) × ℕ} (hc : c ∈ copies gr) :
    c.1 ∈ fe gr := by
  obtain ⟨⟨u, v⟩, i⟩ := c
  have := (mem_zipIdx_aux _ 0 _ _ hc).2
  exact List.mem_of_getElem? this

theorem mem_fe {gr : Graph} {e : ℕ × ℕ} :
    e ∈ fe gr ↔ e ∈ gr.edges ∧ e.1 ≠ e.2 ∧ e.1 ∈ gr.vertices ∧ e.2 ∈ gr.vertices := by
  simp [fe, and_assoc]

theorem exists_copy {gr : Graph} {e : ℕ × ℕ} (he : e ∈ fe gr) : ∃ i, (e, i) ∈ copies gr := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ⟨i, List.mk_mem_zipIdx_iff_getElem?.2 (by simp [hi])⟩

namespace SG

variable {G : SG} {Sig : Finset ℕ} {L : Finset (List ℕ)}

theorem nodup_getD_ne {l : List Fact} (h : l.Nodup) {i : ℕ} (hi : i + 1 < l.length) (d : Fact) :
    l.getD i d ≠ l.getD (i + 1) d := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
  intro he
  have := (List.Nodup.getElem_inj_iff h).1 he
  omega

theorem img_Fin (hV : G.Valid Sig L) (c : (ℕ × ℕ) × ℕ) : G.img c G.Fin = G.vF c.1.1 := by
  simp [img, Fin, vF, nd, Ne.symm hV.dist.1]

theorem img_Fout (hV : G.Valid Sig L) (c : (ℕ × ℕ) × ℕ) : G.img c G.Fout = G.vF c.1.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hV.dist
  simp [img, Fout, vF, nd, Ne.symm h2, Ne.symm h4, Ne.symm h3, Ne.symm h5, Ne.symm h6]

theorem fin_ne_fout (hV : G.Valid Sig L) : G.Fin ≠ G.Fout := by
  intro h
  simp only [Fin, Fout, Prod.mk.injEq] at h
  exact hV.dist.2.1 h.1

theorem mem_path_of_not {f : Fact} (h : f ∉ G.path) : f ≠ G.Fin ∧ f ≠ G.Fout := by
  constructor <;> rintro rfl <;> exact h (by simp [path])

theorem nd_int (u v i n : ℕ) (h1 : n ≠ G.sin) (h2 : n ≠ G.tin) (h3 : n ≠ G.sout)
    (h4 : n ≠ G.tout) : G.nd u v i n = 4 * (G.C * i + n) + 2 := by
  simp [nd, h1, h2, h3, h4]

theorem nd_mod (u v i n : ℕ) : G.nd u v i n % 4 ≠ 3 := by
  unfold nd; split_ifs <;> omega

/-- Local heads of non-endpoint facts are internal. -/
theorem head_int (hV : G.Valid Sig L) {g : Fact} (hg : g ∈ G.D) (h1 : g ≠ G.Fin)
    (h2 : g ≠ G.Fout) (c : (ℕ × ℕ) × ℕ) :
    (G.img c g).2.2 = 4 * (G.C * c.2 + g.2.2) + 2 := by
  obtain ⟨a1, a2, a3, a4, -, -⟩ := hV.pre g hg h1 h2
  exact nd_int _ _ _ _ a1 a2 a3 a4

theorem div_aux {C i n i' n' : ℕ} (hn : n < C) (hn' : n' < C) (h : C * i + n = C * i' + n') :
    i = i' ∧ n = n' := by
  have hC : 0 < C := by omega
  have e1 : (C * i + n) / C = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hn]; simp
  have e2 : (C * i' + n') / C = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hn']; simp
  have : i = i' := by rw [← e1, ← e2, h]
  subst this
  exact ⟨rfl, by omega⟩

/-- Within one copy, local nodes have distinct global names. -/
theorem nd_inj (hV : G.Valid Sig L) {u v i n n' : ℕ} (huv : u ≠ v) (hn : n < G.C)
    (hn' : n' < G.C) (h : G.nd u v i n = G.nd u v i n') : n = n' := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hV.dist
  unfold nd at h
  generalize G.C * i = z at h
  split_ifs at h <;> omega

theorem img_inj (hV : G.Valid Sig L) {gr : Graph} {c c' : (ℕ × ℕ) × ℕ} (hc : c ∈ copies gr)
    (hc' : c' ∈ copies gr) {g g' : Fact} (hg : g ∈ G.D) (hg' : g' ∈ G.D) (h1 : g' ≠ G.Fin)
    (h2 : g' ≠ G.Fout) (h : G.img c g = G.img c' g') : c = c' ∧ g = g' := by
  have hh := congrArg (fun f => f.2.2) h
  rw [head_int hV hg' h1 h2] at hh
  have hgF : g ≠ G.Fin ∧ g ≠ G.Fout := by
    constructor <;> rintro rfl
    · rw [img_Fin hV] at hh; simp [vF] at hh; omega
    · rw [img_Fout hV] at hh; simp [vF] at hh; omega
  rw [head_int hV hg hgF.1 hgF.2] at hh
  have hb := hV.bound g hg
  have hb' := hV.bound g' hg'
  obtain ⟨hi, hn⟩ := div_aux (i := c.2) (i' := c'.2) hb.2 hb'.2 (by omega)
  have hcc : c = c' := copies_index hc hc' hi
  subst hcc
  refine ⟨rfl, ?_⟩
  have huv : c.1.1 ≠ c.1.2 := ((mem_fe.1 (copies_mem hc)).2.1)
  simp only [img, Prod.mk.injEq] at h
  have e1 := nd_inj hV huv hb.1 hb'.1 h.1
  obtain ⟨g1, g2, g3⟩ := g
  obtain ⟨g1', g2', g3'⟩ := g'
  simp only at e1 hn h ⊢
  rw [e1, hn, h.2.1]

theorem isW_map_img (c : (ℕ × ℕ) × ℕ) : ∀ W : List Fact, IsW W → IsW (W.map (G.img c))
  | [] => fun _ => trivial
  | [_] => fun _ => trivial
  | f :: g :: W => fun h => ⟨by simp [img, h.1], isW_map_img c (g :: W) h.2⟩

theorem lbl_map_img (c : (ℕ × ℕ) × ℕ) (W : List Fact) : lbl (W.map (G.img c)) = lbl W := by
  simp [lbl, img, Function.comp_def]

theorem mem_xi {gr : Graph} {f : Fact} :
    f ∈ G.xi gr ↔ (∃ u ∈ gr.vertices, f = G.vF u) ∨ ∃ c ∈ copies gr, ∃ g ∈ G.D, f = G.img c g := by
  simp only [xi, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨c, hc, g, hg, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨c, hc, g, hg, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨c, hc, g, hg, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨c, hc, g, hg, rfl⟩

/-- A vertex fact followed by a walk of a copy is the image of an endpoint fact. -/
theorem vF_step (hV : G.Valid Sig L) {gr : Graph} {c : (ℕ × ℕ) × ℕ} (hc : c ∈ copies gr)
    {u : ℕ} {g1 : Fact} (hg1 : g1 ∈ G.D) (h : (G.vF u).2.2 = (G.img c g1).1) :
    (G.vF u = G.img c G.Fin ∧ G.Fin.2.2 = g1.1) ∨ (G.vF u = G.img c G.Fout ∧ G.Fout.2.2 = g1.1) := by
  rw [img_Fin hV, img_Fout hV]
  simp only [vF, img, nd] at h
  simp only [vF, Fin, Fout, Prod.mk.injEq, true_and]
  generalize G.C * c.2 = z at h
  split_ifs at h with e1 e2 e3 e4
  · omega
  · left; exact ⟨by omega, e2.symm⟩
  · omega
  · right; exact ⟨by omega, e4.symm⟩
  · omega

/-- **Walks in the encoding** (Claim 4.6): a walk stays in one copy, possibly preceded by the
endpoint fact of a vertex. -/
theorem local_walk (hV : G.Valid Sig L) (gr : Graph) : ∀ W : List Fact, IsW W →
    (∀ f ∈ W, f ∈ G.xi gr) →
    W = [] ∨ (∃ u, W = [G.vF u]) ∨
      ∃ c ∈ copies gr, ∃ W', IsW W' ∧ (∀ f ∈ W', f ∈ G.D) ∧ W = W'.map (G.img c)
  | [] => fun _ _ => Or.inl rfl
  | f :: W => fun hW hsub => by
    have ih := local_walk hV gr W hW.tail (fun g hg => hsub g (by simp [hg]))
    have hf := mem_xi.1 (hsub f (by simp))
    -- generic step for a vertex fact in front of a copy walk
    have vstep : ∀ u c, c ∈ copies gr → ∀ W', IsW W' → (∀ g ∈ W', g ∈ G.D) → W' ≠ [] →
        W = W'.map (G.img c) → f = G.vF u →
        ∃ c ∈ copies gr, ∃ W'', IsW W'' ∧ (∀ g ∈ W'', g ∈ G.D) ∧ f :: W = W''.map (G.img c) := by
      intro u c hc W' hW' hW'D hne hWe hfe
      obtain ⟨g1, W1, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hstep : (G.vF u).2.2 = (G.img c g1).1 := by
        rw [← hfe]
        rw [hWe] at hW
        exact hW.1
      rcases vF_step hV hc (hW'D g1 (by simp)) hstep with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · refine ⟨c, hc, G.Fin :: g1 :: W1, ⟨e2, hW'⟩, ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hV.fin_mem
          · exact hW'D g hg
        · rw [hWe, hfe, e1]; rfl
      · refine ⟨c, hc, G.Fout :: g1 :: W1, ⟨e2, hW'⟩, ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hV.fout_mem
          · exact hW'D g hg
        · rw [hWe, hfe, e1]; rfl
    rcases ih with rfl | ⟨u', rfl⟩ | ⟨c, hc, W', hW', hW'D, hWe⟩
    · rcases hf with ⟨u, -, rfl⟩ | ⟨c, hc, g, hg, rfl⟩
      · exact Or.inr (Or.inl ⟨u, rfl⟩)
      · exact Or.inr (Or.inr ⟨c, hc, [g], trivial, by simpa using hg, rfl⟩)
    · exfalso
      have hstep : f.2.2 = 4 * u' := hW.1
      rcases hf with ⟨u, -, rfl⟩ | ⟨c, hc, g, hg, rfl⟩
      · simp [vF] at hstep; omega
      · by_cases h1 : g = G.Fin
        · subst h1; rw [img_Fin hV] at hstep; simp [vF] at hstep; omega
        by_cases h2 : g = G.Fout
        · subst h2; rw [img_Fout hV] at hstep; simp [vF] at hstep; omega
        rw [head_int hV hg h1 h2] at hstep
        omega
    · rcases W' with _ | ⟨g1, W1⟩
      · simp only [List.map_nil] at hWe
        subst hWe
        rcases hf with ⟨u, -, rfl⟩ | ⟨c, hc, g, hg, rfl⟩
        · exact Or.inr (Or.inl ⟨u, rfl⟩)
        · exact Or.inr (Or.inr ⟨c, hc, [g], trivial, by simpa using hg, rfl⟩)
      right; right
      rcases hf with ⟨u, -, rfl⟩ | ⟨c', hc', g, hg, rfl⟩
      · exact vstep u c hc _ hW' hW'D (by simp) hWe rfl
      · by_cases h1 : g = G.Fin
        · subst h1
          exact vstep _ c hc _ hW' hW'D (by simp) hWe (img_Fin hV c')
        by_cases h2 : g = G.Fout
        · subst h2
          exact vstep _ c hc _ hW' hW'D (by simp) hWe (img_Fout hV c')
        have hstep : (G.img c' g).2.2 = (G.img c g1).1 := by
          rw [hWe] at hW; exact hW.1
        rw [head_int hV hg h1 h2] at hstep
        have hg1 : g1 ∈ G.D := hW'D g1 (by simp)
        have hb := hV.bound g hg
        have hb1 := hV.bound g1 hg1
        -- the tail of g1 is internal
        have hint : g1.1 ≠ G.sin ∧ g1.1 ≠ G.tin ∧ g1.1 ≠ G.sout ∧ g1.1 ≠ G.tout ∧
            G.nd c.1.1 c.1.2 c.2 g1.1 = 4 * (G.C * c.2 + g1.1) + 2 := by
          simp only [img] at hstep
          unfold nd at hstep ⊢
          generalize G.C * c'.2 = z at hstep
          split_ifs at hstep ⊢ <;> first | omega | exact ⟨by assumption, by assumption,
            by assumption, by assumption, rfl⟩
        simp only [img] at hstep
        rw [hint.2.2.2.2] at hstep
        obtain ⟨hi, hn⟩ := div_aux (i := c'.2) (i' := c.2) hb.2 hb1.1 (by omega)
        have hcc : c' = c := copies_index hc' hc hi
        subst hcc
        refine ⟨c', hc, g :: g1 :: W1, ⟨hn, hW'⟩, ?_, by rw [hWe]; rfl⟩
        intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact hg
        · exact hW'D g' hg'

theorem no_short (hV : G.Valid Sig L) : [] ∉ L ∧ [G.a] ∉ L := by
  constructor
  · intro h
    obtain ⟨i, -, hi, -⟩ := hV.A [] trivial (by simp) h
    simp at hi
  · intro h
    obtain ⟨i, hi, h1, h2⟩ := hV.A [G.Fin] trivial (by simpa using hV.fin_mem) (by simpa [Fin] using h)
    simp only [List.mem_singleton] at h1 h2
    exact nodup_getD_ne hV.pnodup hi default (h1.trans h2.symm)

theorem path_sub (hV : G.Valid Sig L) : ∀ f ∈ G.path, f ∈ G.D := by
  intro f hf
  simp only [path, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | hf | rfl
  · exact hV.fin_mem
  · exact hV.msub f hf
  · exact hV.fout_mem

theorem getD_mem_path {i : ℕ} (hi : i < G.path.length) : G.path.getD i default ∈ G.path := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem alpha_xi (hV : G.Valid Sig L) (gr : Graph) : ∀ f ∈ (G.xi gr).toFinset, f.2.1 ∈ Sig := by
  intro f hf
  rcases mem_xi.1 (List.mem_toFinset.1 hf) with ⟨u, -, rfl⟩ | ⟨c, -, g, hg, rfl⟩
  · simpa [vF, Fin] using hV.alpha _ hV.fin_mem
  · exact hV.alpha g hg

/-- **From a vertex cover to a contingency set.** -/
theorem yes_of_cover (hV : G.Valid Sig L) (gr : Graph) (k : ℕ) (S : Finset ℕ)
    (hSV : ∀ u ∈ S, u ∈ gr.vertices) (hS : ∀ c ∈ copies gr, c.1.1 ∈ S ∨ c.1.2 ∈ S)
    (hk : S.card ≤ k) : Yes Sig L (G.xi gr).toFinset (G.kk gr k) := by
  classical
  let sel : (ℕ × ℕ) × ℕ → List Fact := fun c => if c.1.1 ∈ S then odds G.mid else evens G.mid
  let Cset : Finset Fact := S.image G.vF ∪
    (copies gr).toFinset.biUnion (fun c => ((sel c).toFinset).image (G.img c))
  refine ⟨alpha_xi hV gr, Cset, ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      exact List.mem_toFinset.2 (mem_xi.2 (Or.inl ⟨u, hSV u hu, rfl⟩))
    · obtain ⟨c, hc, hf⟩ := Finset.mem_biUnion.1 hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      have hgm : g ∈ G.mid := by
        have := List.mem_toFinset.1 hg
        simp only [sel] at this
        split_ifs at this
        · exact odds_sub _ _ this
        · exact evens_sub _ _ this
      exact List.mem_toFinset.2 (mem_xi.2 (Or.inr ⟨c, List.mem_toFinset.1 hc, g,
        hV.msub g hgm, rfl⟩))
  · rintro ⟨W, hW, hWsub, hWL⟩
    have hWxi : ∀ f ∈ W, f ∈ G.xi gr := fun f hf =>
      List.mem_toFinset.1 (Finset.mem_sdiff.1 (hWsub f hf)).1
    rcases local_walk hV gr W hW hWxi with rfl | ⟨u, rfl⟩ | ⟨c, hc, W', hW', hW'D, rfl⟩
    · exact (no_short hV).1 hWL
    · exact (no_short hV).2 (by simpa [vF] using hWL)
    · rw [lbl_map_img] at hWL
      obtain ⟨i, hi, h1, h2⟩ := hV.A W' hW' hW'D hWL
      let X : Fact → Prop := fun g => G.img c g ∈ Cset
      have hcov : Cov X G.path := by
        have hSc := hS c hc
        by_cases hu : c.1.1 ∈ S
        · apply cov_odds X G.Fout G.mid G.Fin hV.meven
          · show G.img c G.Fin ∈ Cset
            rw [img_Fin hV]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
          · intro g hg
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.2 ⟨c, List.mem_toFinset.2 hc, ?_⟩
            exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 (by simp [sel, hu, hg]))
        · have hv := hSc.resolve_left hu
          apply cov_evens X G.Fout _ G.mid G.Fin hV.meven
          · intro g hg
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.2 ⟨c, List.mem_toFinset.2 hc, ?_⟩
            exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 (by simp [sel, hu, hg]))
          · show G.img c G.Fout ∈ Cset
            rw [img_Fout hV]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
      rcases (cov_iff X default _).1 hcov i hi with h | h
      · exact (Finset.mem_sdiff.1 (hWsub _ (List.mem_map_of_mem h1))).2 h
      · exact (Finset.mem_sdiff.1 (hWsub _ (List.mem_map_of_mem h2))).2 h
  · have h1 : Cset.card ≤ S.card + ∑ c ∈ (copies gr).toFinset, (G.mid.length / 2) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => ?_)
      refine Finset.card_image_le.trans ((List.toFinset_card_le _).trans ?_)
      simp only [sel]
      split_ifs
      · rw [length_odds _ hV.meven]
      · rw [length_evens _ hV.meven]
    rw [Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup (copies_nodup gr)] at h1
    simp only [kk]
    omega

open Classical in
/-- The domination map, lifted to the encoding. -/
noncomputable def psi (G : SG) (gr : Graph) (f : Fact) : Fact :=
  if h : ∃ c ∈ copies gr, ∃ g ∈ G.D, g ∉ G.path ∧ f = G.img c g then
    G.img h.choose (G.phi h.choose_spec.2.choose) else f

theorem psi_nonpath (hV : G.Valid Sig L) {gr : Graph} {c : (ℕ × ℕ) × ℕ} (hc : c ∈ copies gr)
    {g : Fact} (hg : g ∈ G.D) (hgp : g ∉ G.path) : G.psi gr (G.img c g) = G.img c (G.phi g) := by
  have h : ∃ c' ∈ copies gr, ∃ g' ∈ G.D, g' ∉ G.path ∧ G.img c g = G.img c' g' :=
    ⟨c, hc, g, hg, hgp, rfl⟩
  unfold psi
  rw [dif_pos h]
  have hs := h.choose_spec
  have hs2 := hs.2.choose_spec
  obtain ⟨e1, e2⟩ := img_inj hV hc hs.1 hg hs2.1 (mem_path_of_not hs2.2.1).1
    (mem_path_of_not hs2.2.1).2 hs2.2.2
  rw [← e2, ← e1]

theorem psi_path (hV : G.Valid Sig L) {gr : Graph} {c : (ℕ × ℕ) × ℕ} (hc : c ∈ copies gr)
    {g : Fact} (hgp : g ∈ G.path) : G.psi gr (G.img c g) = G.img c g := by
  unfold psi
  rw [dif_neg]
  rintro ⟨c', hc', g', hg', hgp', he⟩
  have hgD := path_sub hV g hgp
  obtain ⟨-, rfl⟩ := img_inj hV hc hc' hgD hg' (mem_path_of_not hgp').1
    (mem_path_of_not hgp').2 he
  exact hgp' hgp

/-- **From a contingency set to a vertex cover.** -/
theorem cover_of_yes (hV : G.Valid Sig L) (gr : Graph) (k : ℕ)
    (hY : Yes Sig L (G.xi gr).toFinset (G.kk gr k)) :
    ∃ S : Finset ℕ, (∀ u ∈ S, u ∈ gr.vertices) ∧ (∀ c ∈ copies gr, c.1.1 ∈ S ∨ c.1.2 ∈ S) ∧
      S.card ≤ k := by
  classical
  obtain ⟨-, Cs, hCsub, hCsat, hCk⟩ := hY
  let C' := Cs.image (G.psi gr)
  have hC'card : C'.card ≤ Cs.card := Finset.card_image_le
  -- every pair of every copy is hit
  have hcov : ∀ c ∈ copies gr, Cov (fun g => G.img c g ∈ C') G.path := by
    intro c hc
    rw [cov_iff _ default]
    intro i hi
    obtain ⟨M, hM, hMD, hML, hMf⟩ := hV.B i hi
    by_contra hno
    push_neg at hno
    apply hCsat
    refine ⟨M.map (G.img c), isW_map_img c M hM, ?_, by rwa [lbl_map_img]⟩
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    refine Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (mem_xi.2 (Or.inr ⟨c, hc, g, hMD g hg,
      rfl⟩)), fun hgC => ?_⟩
    rcases hMf g hg with rfl | rfl | ⟨hgp, hphi⟩
    · apply hno.1
      rw [← psi_path hV hc (getD_mem_path (by omega))]
      exact Finset.mem_image_of_mem _ hgC
    · apply hno.2
      rw [← psi_path hV hc (getD_mem_path hi)]
      exact Finset.mem_image_of_mem _ hgC
    · have := Finset.mem_image_of_mem (G.psi gr) hgC
      rw [psi_nonpath hV hc (hMD g hg) hgp] at this
      rcases hphi with h | h
      · exact hno.1 (h ▸ this)
      · exact hno.2 (h ▸ this)
  -- counting
  let VS := gr.vertices.toFinset.filter (fun u => G.vF u ∈ C')
  let bad : (ℕ × ℕ) × ℕ → Prop := fun c => G.vF c.1.1 ∉ C' ∧ G.vF c.1.2 ∉ C'
  let Bad := (copies gr).toFinset.filter bad
  let A : (ℕ × ℕ) × ℕ → Finset Fact :=
    fun c => (G.mid.filter (fun g => decide (G.img c g ∈ C'))).toFinset.image (G.img c)
  have hmidD : ∀ g ∈ G.mid, g ∈ G.D := hV.msub
  have hmidF : ∀ g ∈ G.mid, g ≠ G.Fin ∧ g ≠ G.Fout := by
    intro g hg
    have hnd := hV.pnodup
    simp only [path, List.nodup_cons, List.mem_append, List.mem_singleton, not_or] at hnd
    constructor
    · rintro rfl; exact hnd.1.1 hg
    · rintro rfl
      exact (List.nodup_append.1 hnd.2).2.2 _ hg _ (by simp) rfl
  have hA : ∀ c ∈ (copies gr).toFinset, G.mid.length / 2 + (if bad c then 1 else 0) ≤ (A c).card := by
    intro c hc
    have hc := List.mem_toFinset.1 hc
    have hinj : (A c).card = G.mid.countP (fun g => decide (G.img c g ∈ C')) := by
      rw [List.countP_eq_length_filter, Finset.card_image_of_injOn, List.toFinset_card_of_nodup]
      · exact (List.Nodup.filter _ (List.nodup_append.1 (List.nodup_cons.1 hV.pnodup).2).1)
      · intro g hg g' hg' he
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hg hg'
        have hg'1 := hmidF g' hg'.1
        exact (img_inj hV hc hc (hmidD g hg.1) (hmidD g' hg'.1) hg'1.1 hg'1.2 he).2
    rw [hinj]
    have hcv := hcov c hc
    have hcm : Cov (fun g => G.img c g ∈ C') G.mid := by
      have := hcv.tail
      exact this.left
    split_ifs with hb
    · have := cov_count_bad (fun g => G.img c g ∈ C') G.Fin G.Fout G.mid hV.meven hcv
        (by rw [img_Fin hV]; exact hb.1) (by rw [img_Fout hV]; exact hb.2)
      exact this
    · have := cov_count (fun g => G.img c g ∈ C') G.mid hcm
      omega
  have hdisj1 : Disjoint (VS.image G.vF) ((copies gr).toFinset.biUnion A) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨c, hc, hf'⟩ := Finset.mem_biUnion.1 hf'
    obtain ⟨g, hg, he⟩ := Finset.mem_image.1 hf'
    simp only [List.mem_toFinset, List.mem_filter] at hg
    have := congrArg (fun f => f.2.2) he
    rw [head_int hV (hmidD g hg.1) (hmidF g hg.1).1 (hmidF g hg.1).2] at this
    simp [vF] at this
    omega
  have hdisj2 : (↑(copies gr).toFinset : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint A := by
    intro c hc c' hc' hne
    simp only [Finset.coe_sort_coe, Finset.mem_coe, List.mem_toFinset] at hc hc'
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨g', hg', he⟩ := Finset.mem_image.1 hf'
    simp only [List.mem_toFinset, List.mem_filter] at hg hg'
    exact hne (img_inj hV hc' hc (hmidD g' hg'.1) (hmidD g hg.1) (hmidF g hg.1).1
      (hmidF g hg.1).2 he).1.symm
  have hsubC : VS.image G.vF ∪ (copies gr).toFinset.biUnion A ⊆ C' := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      exact (Finset.mem_filter.1 hu).2
    · obtain ⟨c, -, hf⟩ := Finset.mem_biUnion.1 hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      simpa using (List.mem_filter.1 (List.mem_toFinset.1 hg)).2
  have hcount := Finset.card_le_card hsubC
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2,
    Finset.card_image_of_injective _ (fun u u' h => by simpa [vF] using h)] at hcount
  have hsumA := Finset.sum_le_sum hA
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    List.toFinset_card_of_nodup (copies_nodup gr), Finset.sum_boole, Nat.cast_id] at hsumA
  have hBad : ((copies gr).toFinset.filter bad).card = Bad.card := rfl
  simp only [kk] at hCk
  refine ⟨VS ∪ Bad.image (fun c => c.1.1), ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · exact List.mem_toFinset.1 (Finset.mem_filter.1 hu).1
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
      exact (mem_fe.1 (copies_mem (List.mem_toFinset.1 (Finset.mem_filter.1 hc).1))).2.2.1
  · intro c hc
    have he := mem_fe.1 (copies_mem hc)
    by_cases h1 : G.vF c.1.1 ∈ C'
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨List.mem_toFinset.2 he.2.2.1, h1⟩))
    by_cases h2 : G.vF c.1.2 ∈ C'
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨List.mem_toFinset.2 he.2.2.2, h2⟩))
    exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨c, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hc, h1, h2⟩, rfl⟩))
  · have := Finset.card_union_le VS (Bad.image (fun c => c.1.1))
    have := (Finset.card_image_le (s := Bad) (f := fun c => c.1.1))
    have hfilt : (Finset.filter (fun c => bad c) (copies gr).toFinset).card = Bad.card := rfl
    omega

/-- **Correctness of the reduction** (Proposition 4.11 and Proposition 4.2). -/
theorem correct (hV : G.Valid Sig L) (x : VertexCoverInstance)
    (hk : x.k ≤ x.graph.vertices.toFinset.card) :
    x ∈ VertexCover ↔ Yes Sig L (G.xi x.graph).toFinset (G.kk x.graph x.k) := by
  rw [mem_VertexCover_iff_exists_card_le]
  constructor
  · rintro ⟨-, S, hSV, hS, hSk⟩
    refine yes_of_cover hV x.graph x.k S hSV (fun c hc => ?_) hSk
    have he := mem_fe.1 (copies_mem hc)
    exact hS _ he.2.2.1 _ he.2.2.2 (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨he.2.1, Or.inl he.1⟩)
  · intro hY
    obtain ⟨S, hSV, hS, hSk⟩ := cover_of_yes hV x.graph x.k hY
    refine ⟨hk, S, hSV, fun u hu v hv huv => ?_, hSk⟩
    obtain ⟨hne, he | he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 huv
    · obtain ⟨i, hi⟩ := exists_copy (mem_fe.2 ⟨he, hne, hu, hv⟩)
      exact hS _ hi
    · obtain ⟨i, hi⟩ := exists_copy (mem_fe.2 ⟨he, Ne.symm hne, hv, hu⟩)
      exact (hS _ hi).symm

end SG

end Res
