import Proof.Gadget

/-!
# Gadgets with word-labelled edges

The gadgets of the paper are drawn with edges labelled by words (Figures 5 and 6): such an
edge stands for a path of facts spelling the word. A `WGadget` is a gadget given this way; its
expansion `WGadget.toGadget` is the gadget of facts. We transfer potentials and walks from the
word level to the expansion, so that the concrete gadgets only need word-level checks.
-/

namespace Proof

open Gadget

/-- A gadget whose edges are labelled by nonempty words. -/
structure WGadget (n : ℕ) where
  /-- Junction nodes. -/
  J : Type
  /-- Word-labelled edges. -/
  W : Type
  [jFin : Finite J]
  [wFin : Finite W]
  /-- Source of an edge. -/
  src : W → Pt J
  /-- Target of an edge. -/
  tgt : W → J
  /-- Label of an edge. -/
  word : W → List (Fin n)
  word_ne : ∀ w, word w ≠ []
  /-- Letter of the endpoint facts. -/
  a : Fin n

attribute [instance] WGadget.jFin WGadget.wFin

namespace WGadget

variable {n : ℕ} (WG : WGadget n)

/-- Points of the junction graph seen in the expansion. -/
def lift {N : Type} (ι : WG.J → N) : Pt WG.J → Pt N
  | .tin => .tin
  | .tout => .tout
  | .int x => .int (ι x)

/-- Internal nodes of the expansion: junctions, and positions inside edges (the position `i`
of the edge `w` is the node before its `i`-th letter; position `0` is unused). -/
abbrev N := WG.J ⊕ (Σ w : WG.W, Fin (WG.word w).length)

/-- Facts of the expansion: the `i`-th letter of the edge `w`. -/
abbrev F := Σ w : WG.W, Fin (WG.word w).length

/-- Source of a fact of the expansion. -/
def fsrc (f : WG.F) : Pt WG.N :=
  if f.2.val = 0 then WG.lift Sum.inl (WG.src f.1) else .int (.inr f)

/-- Target of a fact of the expansion. -/
def ftgt (f : WG.F) : WG.N :=
  if h : f.2.val + 1 = (WG.word f.1).length then .inl (WG.tgt f.1)
  else .inr ⟨f.1, ⟨f.2.val + 1, by have := f.2.2; omega⟩⟩

/-- The expansion of a word gadget. -/
def toGadget : Gadget n where
  N := WG.N
  F := WG.F
  src := WG.fsrc
  tgt := WG.ftgt
  lab f := (WG.word f.1).get f.2
  a := WG.a

/-! ### Potentials -/

/-- Base words at a point, for given base words at the endpoints. -/
def baseAt (base : WG.J → List (List (Fin n))) (bin bout : List (Fin n)) :
    Pt WG.J → List (Fin n) → Prop
  | .tin, b => b = bin
  | .tout, b => b = bout
  | .int x, b => b ∈ base x

/-- Word-level potential conditions for a cut set of edges `I` (all of length one). -/
structure WPot (L : Set (List (Fin n))) (I : Set WG.W) (bin bout : List (Fin n))
    (base : WG.J → List (List (Fin n))) : Prop where
  ne : ∀ x, base x ≠ []
  safe : ∀ x, ∀ b ∈ base x, Proof.Safe L b
  safe_in : Proof.Safe L bin
  safe_out : Proof.Safe L bout
  cut_len : ∀ w ∈ I, (WG.word w).length = 1
  step : ∀ w, w ∉ I → ∀ b, WG.baseAt base bin bout (WG.src w) b →
    ∃ b' ∈ base (WG.tgt w), b ++ WG.word w <:+ b'

/-- The expanded cut set. -/
def cutSet (I : Set WG.W) : Set WG.F := {f | f.1 ∈ I}

/-- The expanded potential. -/
def expPre (base : WG.J → List (List (Fin n))) (bin bout : List (Fin n)) :
    WG.N → List (Fin n) → Prop
  | .inl x, l => ∃ b ∈ base x, l <:+ b
  | .inr f, l => ∃ b, WG.baseAt base bin bout (WG.src f.1) b ∧ l <:+ b ++ (WG.word f.1).take f.2

theorem exists_baseAt {L : Set (List (Fin n))} {I : Set WG.W} {bin bout : List (Fin n)}
    {base : WG.J → List (List (Fin n))} (hP : WG.WPot L I bin bout base) (p : Pt WG.J) :
    ∃ b, WG.baseAt base bin bout p b := by
  cases p with
  | tin => exact ⟨bin, rfl⟩
  | tout => exact ⟨bout, rfl⟩
  | int x =>
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hP.ne x)
    exact ⟨b, hb⟩

theorem safe_baseAt {L : Set (List (Fin n))} {I : Set WG.W} {bin bout : List (Fin n)}
    {base : WG.J → List (List (Fin n))} (hP : WG.WPot L I bin bout base) {p : Pt WG.J}
    {b : List (Fin n)} (hb : WG.baseAt base bin bout p b) : Proof.Safe L b := by
  cases p with
  | tin => rw [hb]; exact hP.safe_in
  | tout => rw [hb]; exact hP.safe_out
  | int x => exact hP.safe x b hb

theorem suffix_take_succ {l b : List (Fin n)} (word : List (Fin n)) (i : ℕ)
    (hi : i < word.length) (h : l <:+ b ++ word.take i) :
    l ++ [word.get ⟨i, hi⟩] <:+ b ++ word.take (i + 1) := by
  have ht : word.take (i + 1) = word.take i ++ [word.get ⟨i, hi⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [ht, ← List.append_assoc, ← List.append_assoc, hc]

/-- Word-level potentials give potentials of the expansion. -/
theorem potOK {L : Set (List (Fin n))} {I : Set WG.W} {bin bout : List (Fin n)}
    {base : WG.J → List (List (Fin n))} (hP : WG.WPot L I bin bout base)
    (Ptin Ptout : List (Fin n) → Prop) (hin : ∀ l, Ptin l ↔ l <:+ bin)
    (hout : ∀ l, Ptout l ↔ l <:+ bout) :
    WG.toGadget.PotOK L (WG.cutSet I) Ptin Ptout (WG.expPre base bin bout) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x with
    | inl x =>
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hP.ne x)
      exact ⟨b, hb, List.nil_suffix⟩
    | inr f =>
      obtain ⟨b, hb⟩ := WG.exists_baseAt hP (WG.src f.1)
      exact ⟨b, hb, List.nil_suffix⟩
  · intro x l hl
    cases x with
    | inl x =>
      obtain ⟨b, hb, hlb⟩ := hl
      exact (hP.safe x b hb).not_mem.elim ∘ fun h => by
        exact absurd h (fun h' => (hP.safe x b hb) l hlb.isInfix h')
    | inr f =>
      obtain ⟨b, hb, hlb⟩ := hl
      by_cases hI : f.1 ∈ I
      · -- an edge of length one: the position is `0`
        have h1 := hP.cut_len f.1 hI
        have h0 : f.2.val = 0 := by have := f.2.2; omega
        rw [h0, List.take_zero, List.append_nil] at hlb
        exact (WG.safe_baseAt hP hb) l hlb.isInfix
      · obtain ⟨b', hb', hsuf⟩ := hP.step f.1 hI b hb
        have hpre : b ++ (WG.word f.1).take f.2 <:+: b' :=
          (List.IsPrefix.isInfix (by
            obtain ⟨c, hc⟩ := (List.take_prefix f.2.val (WG.word f.1))
            exact ⟨c, by rw [List.append_assoc, hc]⟩)).trans hsuf.isInfix
        exact (hP.safe _ b' hb') l (hlb.isInfix.trans hpre)
  · intro f hf l hl
    have hfI : f.1 ∉ I := hf
    -- the potential at the source, uniformly
    have hsrc : ∃ b, WG.baseAt base bin bout (WG.src f.1) b ∧
        l <:+ b ++ (WG.word f.1).take f.2 := by
      change WG.toGadget.preAt (WG.expPre base bin bout) Ptin Ptout (WG.fsrc f) l at hl
      unfold fsrc at hl
      split_ifs at hl with h0
      · rw [h0, List.take_zero]
        simp only [List.append_nil]
        cases hs : WG.src f.1 with
        | tin =>
          rw [hs] at hl
          exact ⟨bin, rfl, (hin l).mp hl⟩
        | tout =>
          rw [hs] at hl
          exact ⟨bout, rfl, (hout l).mp hl⟩
        | int x =>
          rw [hs] at hl
          obtain ⟨b, hb, hlb⟩ := hl
          exact ⟨b, hb, hlb⟩
      · exact hl
    obtain ⟨b, hb, hlb⟩ := hsrc
    have hl' := WGadget.suffix_take_succ (WG.word f.1) f.2 f.2.2 hlb
    change WG.expPre base bin bout (WG.ftgt f) (l ++ [(WG.word f.1).get f.2])
    unfold ftgt
    split_ifs with h
    · obtain ⟨b', hb', hsuf⟩ := hP.step f.1 hfI b hb
      refine ⟨b', hb', hl'.trans ?_⟩
      rw [h, List.take_length]
      exact hsuf
    · exact ⟨b, hb, hl'⟩

/-! ### Walks along edges -/

/-- The node at position `i` of the edge `w`, as a node of the completed expansion. -/
def posNode (w : WG.W) (i : ℕ) : WG.toGadget.CN :=
  if i = 0 then .pt (WG.lift Sum.inl (WG.src w))
  else if h : i < (WG.word w).length then .pt (.int (.inr ⟨w, ⟨i, h⟩⟩))
  else .pt (.int (.inl (WG.tgt w)))

theorem src_fact (w : WG.W) (i : Fin (WG.word w).length) :
    (CF.g (G := WG.toGadget) ⟨w, i⟩).src = WG.posNode w i := by
  simp only [CF.src, posNode, toGadget, fsrc]
  split_ifs with h0 h1
  · rfl
  · rfl
  · exact absurd i.2 h1

theorem tgt_fact (w : WG.W) (i : Fin (WG.word w).length) :
    (CF.g (G := WG.toGadget) ⟨w, i⟩).tgt = WG.posNode w (i + 1) := by
  simp only [CF.tgt, posNode, toGadget, ftgt]
  by_cases h : i.val + 1 = (WG.word w).length
  · rw [dif_pos h, if_neg (by omega), dif_neg (by omega)]
  · rw [dif_neg h, if_neg (by omega), dif_pos (by have := i.2; omega)]

/-- A walk along a whole edge. -/
theorem edge_walk (K : WG.toGadget.CF → Prop) (w : WG.W)
    (hK : ∀ i : Fin (WG.word w).length, K (.g ⟨w, i⟩)) (rest : List (Fin n))
    (hrest : WG.toGadget.GWalk K (.pt (.int (.inl (WG.tgt w)))) rest) :
    WG.toGadget.GWalk K (.pt (WG.lift Sum.inl (WG.src w))) (WG.word w ++ rest) := by
  -- induction on the remaining length
  have key : ∀ k i, i + k = (WG.word w).length →
      WG.toGadget.GWalk K (WG.posNode w i) ((WG.word w).drop i ++ rest) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi' : i = (WG.word w).length := by omega
      subst hi'
      rw [List.drop_length, List.nil_append]
      have hpos : WG.posNode w (WG.word w).length = .pt (.int (.inl (WG.tgt w))) := by
        simp only [posNode]
        have := List.length_pos_iff.mpr (WG.word_ne w)
        rw [if_neg (by omega), dif_neg (by omega)]
      rw [hpos]
      exact hrest
    | succ k ih =>
      intro i hi
      have hlt : i < (WG.word w).length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.cons_append]
      refine ⟨.g ⟨w, ⟨i, hlt⟩⟩, hK _, WG.src_fact w ⟨i, hlt⟩, rfl, ?_⟩
      rw [WG.tgt_fact]
      exact ih (i + 1) (by omega)
  have := key (WG.word w).length 0 (by omega)
  rw [List.drop_zero] at this
  have hpos : WG.posNode w 0 = .pt (WG.lift Sum.inl (WG.src w)) := by simp [posNode]
  rwa [hpos] at this

/-- A chain of consecutive edges starting at `p`. -/
def IsChain : Pt WG.J → List WG.W → Prop
  | _, [] => True
  | p, w :: es => WG.src w = p ∧ IsChain (.int (WG.tgt w)) es

/-- A chain of edges whose facts all satisfy `K` is a walk reading the concatenated words. -/
theorem chain_walk (K : WG.toGadget.CF → Prop) :
    ∀ (es : List WG.W) (p : Pt WG.J), WG.IsChain p es →
      (∀ f : WG.F, f.1 ∈ es → K (.g f)) →
      WG.toGadget.GWalk K (.pt (WG.lift Sum.inl p)) (es.flatMap WG.word)
  | [], _, _, _ => trivial
  | w :: es, p, ⟨hs, hc⟩, hK => by
    rw [List.flatMap_cons]
    have := WG.edge_walk K w (fun i => hK ⟨w, i⟩ (by simp)) (es.flatMap WG.word)
      (chain_walk K es (.int (WG.tgt w)) hc (fun f hf => hK f (by simp [hf])))
    rw [hs] at this
    exact this

/-- Facts of a chain. -/
def chainFacts (es : List WG.W) : Set WG.F := {f | f.1 ∈ es}

/-- Disjoint `L`-chains bound the size of hitting sets. -/
theorem low_of_chains {m : ℕ} (Kc : Set WG.F → WG.toGadget.CF → Prop) (es : Fin m → List WG.W)
    (hdisj : ∀ k k', k ≠ k' → ∀ w, w ∈ es k → w ∉ es k')
    (hwalk : ∀ k (C : Set WG.F), (∀ f ∈ C, f.1 ∉ es k) →
      WG.toGadget.HasLWalk L (Kc C)) :
    ∀ C : Set WG.F, ¬ WG.toGadget.HasLWalk L (Kc C) → m ≤ C.ncard := by
  intro C hC
  have hpick : ∀ k, ∃ f ∈ C, f.1 ∈ es k := by
    intro k
    by_contra h
    push Not at h
    exact hC (hwalk k C h)
  choose φ hφC hφes using hpick
  have hinj : Set.InjOn φ Set.univ := by
    intro k _ k' _ h
    by_contra hne
    exact hdisj k k' hne _ (hφes k) (h ▸ hφes k')
  have := Set.ncard_le_ncard_of_injOn φ (fun k _ => hφC k) hinj (Set.toFinite C)
  simpa using this

theorem lift_inl_ne_inr (p : Pt WG.J) (f : WG.F) :
    WG.lift (N := WG.N) Sum.inl p ≠ .int (.inr f) := by
  cases p <;> simp [lift]

theorem lift_inl_injective : Function.Injective (WG.lift (N := WG.N) Sum.inl) := by
  intro p p' h
  cases p <;> cases p' <;> simp_all [lift]

/-- No two edges with the same endpoints give no two facts with the same endpoints. -/
theorem inj (hpar : ∀ w w', WG.src w = WG.src w' → WG.tgt w = WG.tgt w' → w = w') :
    ∀ f f' : WG.F, WG.fsrc f = WG.fsrc f' → WG.ftgt f = WG.ftgt f' → f = f' := by
  rintro ⟨w, i⟩ ⟨w', i'⟩ hs ht
  simp only [fsrc] at hs
  by_cases hi : i.val = 0 <;> by_cases hi' : i'.val = 0 <;> simp only [hi, hi', if_true,
    if_false] at hs
  · have hsw := WG.lift_inl_injective hs
    simp only [ftgt] at ht
    have hw : w = w' := by
      split_ifs at ht with h1 h2 h2
      all_goals first
        | exact hpar w w' hsw (Sum.inl_injective ht)
        | exact congrArg Sigma.fst (Sum.inr_injective ht)
        | simp at ht
    subst hw
    have : i = i' := Fin.ext (hi.trans hi'.symm)
    subst this
    rfl
  · exact absurd hs (WG.lift_inl_ne_inr _ _)
  · exact absurd hs.symm (WG.lift_inl_ne_inr _ _)
  · have := Sum.inr_injective (Pt.int.inj hs)
    exact this

theorem cutSet_ncard {I : Set WG.W} (hI : ∀ w ∈ I, (WG.word w).length = 1) :
    (WG.cutSet I).ncard ≤ I.ncard := by
  refine Set.ncard_le_ncard_of_injOn Sigma.fst (fun f hf => hf) ?_ (Set.toFinite I)
  rintro ⟨w, i⟩ hf ⟨w', i'⟩ _ h
  simp only at h
  subst h
  have h1 := hI w hf
  exact congrArg (Sigma.mk w) (Fin.ext (by have := i.2; have := i'.2; omega))

theorem suffix_singleton_iff {l : List (Fin n)} {a : Fin n} : l <:+ [a] ↔ l = [] ∨ l = [a] := by
  rw [List.suffix_cons_iff, List.suffix_nil]
  tauto

/-- A chain used in the lower bounds: possibly starting with an endpoint fact (`some true`
for the in-fact, `some false` for the out-fact), then a chain of edges. -/
structure LChain where
  pre : Option Bool
  start : Pt WG.J
  edges : List WG.W

/-- The word read by a chain. -/
def LChain.read (c : WG.LChain) : List (Fin n) :=
  (if c.pre.isSome then [WG.a] else []) ++ c.edges.flatMap WG.word

/-- A chain is valid: consecutive, starting at the endpoint after its endpoint fact. -/
def LChain.Valid (c : WG.LChain) : Prop :=
  WG.IsChain c.start c.edges ∧ (c.pre = some true → c.start = .tin) ∧
    (c.pre = some false → c.start = .tout)

/-- Assembling a good gadget from word-level data. -/
theorem good_of {L : Set (List (Fin n))} {j : ℕ}
    (hpar : ∀ w w', WG.src w = WG.src w' → WG.tgt w = WG.tgt w' → w = w')
    (hnil : [] ∉ L) (hsingle : [WG.a] ∉ L)
    (I₁ : Set WG.W) (base₁ : WG.J → List (List (Fin n))) (hP₁ : WG.WPot L I₁ [] [WG.a] base₁)
    (hI₁ : I₁.ncard ≤ j)
    (I₂ : Set WG.W) (base₂ : WG.J → List (List (Fin n))) (hP₂ : WG.WPot L I₂ [WG.a] [] base₂)
    (hI₂ : I₂.ncard ≤ j)
    (c₁ : Fin j → WG.LChain) (hc₁ : ∀ k, (c₁ k).Valid ∧ (c₁ k).pre = none ∧ (c₁ k).read ∈ L)
    (hd₁ : ∀ k k', k ≠ k' → ∀ w, w ∈ (c₁ k).edges → w ∉ (c₁ k').edges)
    (c₂ : Fin (j + 1) → WG.LChain) (hc₂ : ∀ k, (c₂ k).Valid ∧ (c₂ k).read ∈ L)
    (hd₂ : ∀ k k', k ≠ k' → (∀ w, w ∈ (c₂ k).edges → w ∉ (c₂ k').edges)) :
    WG.toGadget.Good L j := by
  refine ⟨fun f f' hs ht _ => WG.inj hpar f f' hs ht, hnil, hsingle, ?_, ?_, ?_, ?_⟩
  · refine ⟨WG.cutSet I₁, (WG.cutSet_ncard hP₁.cut_len).trans hI₁, WG.expPre base₁ [] [WG.a],
      WG.potOK hP₁ _ _ (fun l => ?_) (fun l => ?_)⟩
    · rw [List.suffix_nil]
    · rw [suffix_singleton_iff]; exact Iff.rfl
  · refine ⟨WG.cutSet I₂, (WG.cutSet_ncard hP₂.cut_len).trans hI₂, WG.expPre base₂ [WG.a] [],
      WG.potOK hP₂ _ _ (fun l => ?_) (fun l => ?_)⟩
    · rw [suffix_singleton_iff]; exact Iff.rfl
    · rw [List.suffix_nil]
  · refine WG.low_of_chains (L := L) (fun C f => ∃ h, f = .g h ∧ h ∉ C) (fun k => (c₁ k).edges)
      hd₁ ?_
    intro k C hC
    obtain ⟨⟨hch, -, -⟩, hpre, hread⟩ := hc₁ k
    refine ⟨.pt (WG.lift Sum.inl (c₁ k).start), (c₁ k).edges.flatMap WG.word, ?_, ?_⟩
    · simpa [LChain.read, hpre] using hread
    · exact WG.chain_walk _ _ _ hch fun f hf => ⟨f, rfl, fun hfC => hC f hfC hf⟩
  · refine WG.low_of_chains (L := L) (fun C f => ∀ h, f = .g h → h ∉ C)
      (fun k => (c₂ k).edges) hd₂ ?_
    intro k C hC
    obtain ⟨⟨hch, hin, hout⟩, hread⟩ := hc₂ k
    have hK : ∀ f : WG.F, f.1 ∈ (c₂ k).edges →
        (fun f => ∀ h, f = CF.g (G := WG.toGadget) h → h ∉ C) (CF.g f) := by
      intro f hf h hh hhC
      cases hh
      exact hC f hhC hf
    have hwalk := WG.chain_walk (fun f => ∀ h, f = CF.g (G := WG.toGadget) h → h ∉ C) _ _ hch hK
    cases hp : (c₂ k).pre with
    | none =>
      refine ⟨.pt (WG.lift Sum.inl (c₂ k).start), (c₂ k).edges.flatMap WG.word, ?_, hwalk⟩
      simpa [LChain.read, hp] using hread
    | some b =>
      cases b with
      | true =>
        have hst := hin hp
        refine ⟨.sin, WG.a :: (c₂ k).edges.flatMap WG.word, ?_, ?_⟩
        · simpa [LChain.read, hp] using hread
        · refine ⟨.fin, (fun h hh => by cases hh), rfl, rfl, ?_⟩
          rw [hst] at hwalk
          exact hwalk
      | false =>
        have hst := hout hp
        refine ⟨.sout, WG.a :: (c₂ k).edges.flatMap WG.word, ?_, ?_⟩
        · simpa [LChain.read, hp] using hread
        · refine ⟨.fout, (fun h hh => by cases hh), rfl, rfl, ?_⟩
          rw [hst] at hwalk
          exact hwalk

end WGadget

end Proof
