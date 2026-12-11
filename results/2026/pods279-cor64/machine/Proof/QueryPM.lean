import Proof.PatternRep

/-!
# Pattern-matching queries are definable over the interface
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Problem

namespace Problem

/-- The view conditions of Definition 5.1 that do not mention the arity. -/
def View.ValidNA (G : View) : Prop :=
  Disjoint G.N G.E ∧ EncodesFun G.E G.N G.src ∧ EncodesFun G.E G.N G.tgt ∧
  (∀ t ∈ G.lab, ∃ x ∈ G.N ∪ G.E, ∃ c, t = x ++ [c]) ∧
  (∀ t ∈ G.prop, ∃ x ∈ G.N ∪ G.E, ∃ c v, t = x ++ [c, v]) ∧
  (∀ x c v v', x ++ [c, v] ∈ G.prop → x ++ [c, v'] ∈ G.prop → v = v')

theorem View.valid_iff (k : ℕ) (G : View) : G.Valid k ↔
    ((∀ t ∈ G.N, t.length = k) ∧ (∀ t ∈ G.E, t.length = k) ∧
      (∀ t ∈ G.src, t.length = 2 * k) ∧ (∀ t ∈ G.tgt, t.length = 2 * k) ∧
      (∀ t ∈ G.lab, t.length = k + 1) ∧ (∀ t ∈ G.prop, t.length = k + 2)) ∧ G.ValidNA := by
  simp only [View.Valid, View.ValidNA]; tauto

end Problem

namespace PGQ

variable {L : FirstOrder.Language.{0, 0}} {ι : Type} {M : ι → Ordered.Structure L}
  {C : ι → Prop} {S : List ℕ} (I : Iface M C S) {k B : ℕ} {G : ι → View}

/-! ### The view conditions -/

variable {I}

theorem take_drop_of_length {t : List ℕ} {a b : ℕ} (h : t.length = a + b) :
    t = t.take a ++ t.drop a ∧ (t.take a).length = a ∧ (t.drop a).length = b := by
  refine ⟨(List.take_append_drop a t).symm, ?_, ?_⟩ <;> simp [h]

theorem Iface.defDisjoint (VD : ViewDef I G k) :
    Def M C (fun i (_ : Empty → Fin (M i).size) => Disjoint (G i).N (G i).E) := by
  refine (Def.allTuples (β := Fin k) (VD.dN.and VD.dE).not).congr fun i hi _ => ?_
  rw [Set.disjoint_left]
  constructor
  · intro h t hN hE
    obtain ⟨hl, had⟩ := VD.arN i hi t hN
    obtain ⟨x, hx, rfl⟩ := I.exists_rep' hi hl had
    exact h x ⟨⟨hx, hN⟩, hx, hE⟩
  · rintro h x ⟨⟨-, hN⟩, -, hE⟩
    exact h hN hE

/-- One half of "encodes a function": the relation is contained in `E × N`. -/
theorem Iface.defEncodes₁ (VD : ViewDef I G k) {R : ∀ i, Set (List ℕ)}
    (dR : Def M C (fun i (x : Fin (2 * k) → Fin (M i).size) => (∀ j, I.num i (x j)) ∧ I.tv i x ∈ R i))
    (arR : ∀ i, C i → ∀ t ∈ R i, t.length = 2 * k ∧ ∀ c ∈ t, c ∈ (I.D i).adom) :
    Def M C (fun i (_ : Empty → Fin (M i).size) =>
      ∀ t ∈ R i, ∃ x ∈ (G i).E, ∃ y ∈ (G i).N, t = x ++ y) := by
  have h := (Def.tupleAppend I (two_mul k) dR (Sum.inl : Fin k → Fin k ⊕ Fin k) Sum.inr).imp
    ((VD.dE.relabel Sum.inl).and (VD.dN.relabel Sum.inr))
  refine (Def.allTuples h).congr fun i hi _ => ?_
  constructor
  · intro h t ht
    obtain ⟨hl, had⟩ := arR i hi t ht
    obtain ⟨e1, hl1, hl2⟩ := take_drop_of_length (hl.trans (two_mul k))
    obtain ⟨x, hx, hxe⟩ := I.exists_rep' hi hl1 fun c hc => had c (List.mem_of_mem_take hc)
    obtain ⟨y, hy, hye⟩ := I.exists_rep' hi hl2 fun c hc => had c (List.mem_of_mem_drop hc)
    have := h (Sum.elim x y) ⟨hx, hy, by
      simp only [Sum.elim_inl, Sum.elim_inr]; rw [show (fun j => x j) = x from rfl,
        show (fun j => y j) = y from rfl, hxe, hye, ← e1]; exact ht⟩
    obtain ⟨⟨-, hE⟩, ⟨-, hN⟩⟩ := this
    refine ⟨_, hE, _, hN, ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    rw [show (fun j => x j) = x from rfl, show (fun j => y j) = y from rfl, hxe, hye, ← e1]
  · rintro h w ⟨hx, hy, hm⟩
    obtain ⟨x', hx', y', hy', he⟩ := h _ hm
    have hlx := (VD.arE i hi x' hx').1
    have := List.append_inj he (by rw [I.length_tv, hlx])
    exact ⟨⟨hx, by rw [Function.comp_def, this.1]; exact hx'⟩,
      ⟨hy, by rw [Function.comp_def, this.2]; exact hy'⟩⟩

/-- The other half of "encodes a function": every edge has exactly one image. -/
theorem Iface.defEncodes₂ (VD : ViewDef I G k) {R : ∀ i, Set (List ℕ)}
    (dR : Def M C (fun i (x : Fin (2 * k) → Fin (M i).size) => (∀ j, I.num i (x j)) ∧ I.tv i x ∈ R i)) :
    Def M C (fun i (_ : Empty → Fin (M i).size) =>
      ∀ x ∈ (G i).E, ∃! y, y ∈ (G i).N ∧ x ++ y ∈ R i) := by
  -- variables: `e` (Sum.inl), then the image `n` (Sum.inr)
  have hex := ((VD.dN.relabel (Sum.inr : Fin k → Fin k ⊕ Fin k)).and
    (Def.tupleAppend I (two_mul k) dR Sum.inl Sum.inr)).exFin
  -- variables: `e` (Sum.inl), then `n`, `n'` (Sum.inr (Sum.inl _), Sum.inr (Sum.inr _))
  let e' : Fin k → Fin k ⊕ (Fin k ⊕ Fin k) := Sum.inl
  let n₁ : Fin k → Fin k ⊕ (Fin k ⊕ Fin k) := fun j => Sum.inr (Sum.inl j)
  let n₂ : Fin k → Fin k ⊕ (Fin k ⊕ Fin k) := fun j => Sum.inr (Sum.inr j)
  have huniq := (((VD.dN.relabel n₁).and (Def.tupleAppend I (two_mul k) dR e' n₁)).and
    ((VD.dN.relabel n₂).and (Def.tupleAppend I (two_mul k) dR e' n₂))).imp
    (I.defTvEq n₁ n₂) |>.allFintype
  refine (Def.allTuples ((VD.dE.imp (hex.and huniq)))).congr fun i hi _ => ?_
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, e', n₁, n₂]
  constructor
  · intro h x hx
    obtain ⟨hl, had⟩ := VD.arE i hi x hx
    obtain ⟨e, he, rfl⟩ := I.exists_rep' hi hl had
    obtain ⟨⟨n, ⟨hn, hnN⟩, -, -, hm⟩, hu⟩ := h e ⟨he, hx⟩
    refine ⟨I.tv i n, ⟨hnN, hm⟩, ?_⟩
    rintro y ⟨hyN, hym⟩
    obtain ⟨hl', had'⟩ := VD.arN i hi y hyN
    obtain ⟨n', hn', rfl⟩ := I.exists_rep' hi hl' had'
    exact ((hu (Sum.elim n' n) ⟨⟨⟨hn', hyN⟩, he, hn', hym⟩, ⟨hn, hnN⟩, he, hn, hm⟩).2.2)
  · intro h e ⟨he, hx⟩
    obtain ⟨y, ⟨hyN, hym⟩, hu⟩ := h _ hx
    obtain ⟨hl', had'⟩ := VD.arN i hi y hyN
    obtain ⟨n, hn, rfl⟩ := I.exists_rep' hi hl' had'
    refine ⟨⟨n, ⟨hn, hyN⟩, he, hn, hym⟩, fun w hw => ?_⟩
    obtain ⟨⟨⟨hw1, hN1⟩, -, -, hm1⟩, ⟨hw2, hN2⟩, -, -, hm2⟩ := hw
    refine ⟨hw1, hw2, ?_⟩
    rw [hu _ ⟨hN1, hm1⟩, hu _ ⟨hN2, hm2⟩]

theorem Iface.defLabOk (VD : ViewDef I G k) :
    Def M C (fun i (_ : Empty → Fin (M i).size) =>
      ∀ t ∈ (G i).lab, ∃ x ∈ (G i).N ∪ (G i).E, ∃ c, t = x ++ [c]) := by
  have h := (Def.tupleAppend I rfl VD.dLab (Sum.inl : Fin k → Fin k ⊕ Fin 1) Sum.inr).imp
    ((VD.dN.relabel Sum.inl).or (VD.dE.relabel Sum.inl))
  refine (Def.allTuples h).congr fun i hi _ => ?_
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h t ht
    obtain ⟨hl, had⟩ := VD.arLab i hi t ht
    obtain ⟨e1, hl1, hl2⟩ := take_drop_of_length hl
    obtain ⟨x, hx, hxe⟩ := I.exists_rep' hi hl1 fun c hc => had c (List.mem_of_mem_take hc)
    obtain ⟨y, hy, hye⟩ := I.exists_rep' hi hl2 fun c hc => had c (List.mem_of_mem_drop hc)
    have hm : I.tv i (fun j => x j) ++ I.tv i (fun j => y j) ∈ (G i).lab := by
      rw [show (fun j => x j) = x from rfl, show (fun j => y j) = y from rfl, hxe, hye, ← e1]
      exact ht
    have := h (Sum.elim x y) ⟨hx, hy, hm⟩
    refine ⟨I.tv i x, ?_, I.val i (y 0), ?_⟩
    · rcases this with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rw [e1, ← hxe, ← hye]; simp [Iface.tv]
  · rintro h w ⟨hx, hy, hm⟩
    obtain ⟨x', hx', c, he⟩ := h _ hm
    have hlx : x'.length = k := by
      rcases hx' with hx' | hx'
      · exact (VD.arN i hi x' hx').1
      · exact (VD.arE i hi x' hx').1
    have := List.append_inj he (by rw [I.length_tv, hlx])
    rw [← this.1] at hx'
    rcases hx' with hx' | hx'
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr ⟨hx, hx'⟩

theorem Iface.defPropOk (VD : ViewDef I G k) :
    Def M C (fun i (_ : Empty → Fin (M i).size) =>
      ∀ t ∈ (G i).prop, ∃ x ∈ (G i).N ∪ (G i).E, ∃ c v, t = x ++ [c, v]) := by
  have h := (Def.tupleAppend I rfl VD.dProp (Sum.inl : Fin k → Fin k ⊕ Fin 2) Sum.inr).imp
    ((VD.dN.relabel Sum.inl).or (VD.dE.relabel Sum.inl))
  refine (Def.allTuples h).congr fun i hi _ => ?_
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h t ht
    obtain ⟨hl, had⟩ := VD.arProp i hi t ht
    obtain ⟨e1, hl1, hl2⟩ := take_drop_of_length hl
    obtain ⟨x, hx, hxe⟩ := I.exists_rep' hi hl1 fun c hc => had c (List.mem_of_mem_take hc)
    obtain ⟨y, hy, hye⟩ := I.exists_rep' hi hl2 fun c hc => had c (List.mem_of_mem_drop hc)
    have hm : I.tv i (fun j => x j) ++ I.tv i (fun j => y j) ∈ (G i).prop := by
      rw [show (fun j => x j) = x from rfl, show (fun j => y j) = y from rfl, hxe, hye, ← e1]
      exact ht
    have := h (Sum.elim x y) ⟨hx, hy, hm⟩
    refine ⟨I.tv i x, ?_, I.val i (y 0), I.val i (y 1), ?_⟩
    · rcases this with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rw [e1, ← hxe, ← hye]; simp [Iface.tv, List.ofFn_succ]
  · rintro h w ⟨hx, hy, hm⟩
    obtain ⟨x', hx', c, v, he⟩ := h _ hm
    have hlx : x'.length = k := by
      rcases hx' with hx' | hx'
      · exact (VD.arN i hi x' hx').1
      · exact (VD.arE i hi x' hx').1
    have := List.append_inj he (by rw [I.length_tv, hlx])
    rw [← this.1] at hx'
    rcases hx' with hx' | hx'
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr ⟨hx, hx'⟩

theorem Iface.defPropFun (VD : ViewDef I G k) :
    Def M C (fun i (_ : Empty → Fin (M i).size) =>
      ∀ x c v v', x ++ [c, v] ∈ (G i).prop → x ++ [c, v'] ∈ (G i).prop → v = v') := by
  -- variables: the identifier (`Sum.inl`), then `c`, `w`, `w'` (`Sum.inr 0, 1, 2`)
  let xV : Fin k → Fin k ⊕ Fin 3 := Sum.inl
  have h := ((Def.tupleAppend I rfl VD.dProp xV ![Sum.inr 0, Sum.inr 1]).and
    (Def.tupleAppend I rfl VD.dProp xV ![Sum.inr 0, Sum.inr 2])).imp
    (I.defEqAt (Sum.inr 1) (Sum.inr 2))
  refine (Def.allTuples h).congr fun i hi _ => ?_
  simp only [Iface.tv_fin2]
  constructor
  · intro h x c v v' h1 h2
    obtain ⟨hl, had⟩ := VD.arProp i hi _ h1
    have hl' : x.length = k := by simpa using hl
    obtain ⟨y, hy, rfl⟩ := I.exists_rep' hi hl' fun a ha => had a (by simp [ha])
    have had' := (VD.arProp i hi _ h2).2
    obtain ⟨pc, hpc, hpcv⟩ := I.adom_rep i hi c (had c (by simp))
    obtain ⟨pv, hpv, hpvv⟩ := I.adom_rep i hi v (had v (by simp))
    obtain ⟨pv', hpv', hpvv'⟩ := I.adom_rep i hi v' (had' v' (by simp))
    have := h (Sum.elim y ![pc, pv, pv']) ⟨⟨hy, fun j => by fin_cases j <;> simp [hpc, hpv], by
        simpa [xV, hpcv, hpvv] using h1⟩,
      ⟨hy, fun j => by fin_cases j <;> simp [hpc, hpv'], by simpa [xV, hpcv, hpvv'] using h2⟩⟩
    simpa [hpvv, hpvv'] using this.2.2
  · rintro h w ⟨⟨hx, hc1, h1⟩, ⟨-, hc2, h2⟩⟩
    exact ⟨hc1 1, hc2 1, h _ _ _ _ h1 h2⟩

theorem Iface.defValidNA (VD : ViewDef I G k) :
    Def M C (fun i (_ : Empty → Fin (M i).size) => (G i).ValidNA) :=
  ((Iface.defDisjoint VD).and (((Iface.defEncodes₁ VD VD.dSrc VD.arSrc).and
    (Iface.defEncodes₂ VD VD.dSrc)).and ((((Iface.defEncodes₁ VD VD.dTgt VD.arTgt).and
    (Iface.defEncodes₂ VD VD.dTgt))).and ((Iface.defLabOk VD).and ((Iface.defPropOk VD).and
    (Iface.defPropFun VD)))))).congr fun i _ _ => by
    simp only [View.ValidNA, EncodesFun]

/-! ### Output patterns -/

variable (I G) in
/-- Matching an output specification, from offset `o` of the output tuple `x`, against the
valuation `v` of a pattern. -/
def Iface.OutP {n : ℕ} (F : Finset ℕ) : List OutItem → ℕ →
    ∀ i, (Fin n → Fin (M i).size) → (PV k B → Fin (M i).size) → Prop
  | [], o => fun _ _ _ => n ≤ o
  | .var y :: Ω, o => fun i x v =>
      (∃ h : y < B ∧ y ∈ F ∧ o + k ≤ n, ∀ c : Fin k,
        I.num i (x ⟨o + c, by omega⟩) ∧ I.num i (v (.inr (⟨y, h.1⟩, c))) ∧
          I.val i (x ⟨o + c, by omega⟩) = I.val i (v (.inr (⟨y, h.1⟩, c)))) ∧
      Iface.OutP F Ω (o + k) i x v
  | .prop y key :: Ω, o => fun i x v =>
      (∃ h : y < B ∧ y ∈ F ∧ o + 1 ≤ n, ∃ cp, (I.num i cp ∧ I.val i cp = key) ∧
        (∀ c, I.num i (v (.inr (⟨y, h.1⟩, c)))) ∧ (∀ j : Fin 2, I.num i (![cp, x ⟨o, by omega⟩] j)) ∧
        I.tv i (fun c => v (.inr (⟨y, h.1⟩, c))) ++ [I.val i cp, I.val i (x ⟨o, by omega⟩)] ∈
          (G i).prop) ∧
      Iface.OutP F Ω (o + 1) i x v

theorem Iface.defOutP (VD : ViewDef I G k) {n : ℕ} (F : Finset ℕ) :
    ∀ (Ω : List OutItem) (o : ℕ), Def M C (fun i (w : Fin n ⊕ PV k B → Fin (M i).size) =>
      I.OutP G F Ω o i (fun j => w (.inl j)) (fun p => w (.inr p)))
  | [], o => Def.ofProp _
  | .var y :: Ω, o => by
    refine Def.and ?_ (Iface.defOutP VD F Ω (o + k))
    by_cases h : y < B ∧ y ∈ F ∧ o + k ≤ n
    · refine (Def.finAll fun c : Fin k => I.defEqAt (Sum.inl ⟨o + c, by omega⟩)
        (Sum.inr (.inr (⟨y, h.1⟩, c)))).congr fun i _ w => ?_
      exact ⟨fun hc => ⟨h, hc⟩, fun ⟨_, hc⟩ => hc⟩
    · exact Def.bot.congr fun i _ w => ⟨False.elim, fun ⟨h', _⟩ => h h'⟩
  | .prop y key :: Ω, o => by
    refine Def.and ?_ (Iface.defOutP VD F Ω (o + 1))
    by_cases h : y < B ∧ y ∈ F ∧ o + 1 ≤ n
    · let α := (Fin n ⊕ PV k B) ⊕ Fin 1
      have h1 := ((I.defConstAt key (Sum.inr 0 : α)).and
        (Def.tupleAppend I (a := k) (b := 2) rfl VD.dProp
          (fun c => (Sum.inl (Sum.inr (.inr (⟨y, h.1⟩, c))) : α))
          ![Sum.inr 0, Sum.inl (Sum.inl ⟨o, by omega⟩)])).exFin
      refine h1.congr fun i _ w => ?_
      simp only [Iface.tv_fin2]
      constructor
      · intro hh
        obtain ⟨cp, hc, h2, h3, h4⟩ := hh
        refine ⟨h, cp 0, hc, h2, fun j => ?_, h4⟩
        have := h3 j
        fin_cases j <;> simpa using this
      · intro hh
        obtain ⟨h', cp, hc, h2, h3, h4⟩ := hh
        refine ⟨![cp], hc, h2, fun j => ?_, by simpa using h4⟩
        have := h3 j
        fin_cases j <;> simpa using this
    · exact Def.bot.congr fun i _ w => ⟨False.elim, fun ⟨h', _⟩ => h h'⟩

theorem exists_cons_flatten_iff {α β : Type*} {P : α → List β → Prop}
    {w : ℕ} (a : α) (hP : ∀ l, P a l → l.length = w) (Ω : List α) (u : List β) :
    (∃ vs, List.Forall₂ P (a :: Ω) vs ∧ u = vs.flatten) ↔
      P a (u.take w) ∧ ∃ vs, List.Forall₂ P Ω vs ∧ u.drop w = vs.flatten := by
  constructor
  · rintro ⟨_ | ⟨l, vs⟩, h, rfl⟩
    · cases h
    · rw [List.forall₂_cons] at h
      have hl := hP l h.1
      refine ⟨?_, vs, h.2, ?_⟩
      · rw [List.flatten_cons, List.take_append_of_le_length (by omega), List.take_of_length_le
          (by omega)]; exact h.1
      · rw [List.flatten_cons, List.drop_append_of_le_length (by omega), List.drop_of_length_le
          (by omega), List.nil_append]
  · rintro ⟨h1, vs, h2, h3⟩
    exact ⟨u.take w :: vs, List.Forall₂.cons h1 h2, by
      rw [List.flatten_cons, ← h3, List.take_append_drop]⟩

theorem Iface.outP_iff (VD : ViewDef I G k) (hk1 : 1 ≤ k) {n : ℕ} {F : Finset ℕ}
    {i : ι} (hi : C i) (x : Fin n → Fin (M i).size) (hx : ∀ j, I.num i (x j))
    (v : PV k B → Fin (M i).size) (hv : ∀ (y : Fin B) c, y.1 ∈ F → I.num i (v (.inr (y, c)))) :
    ∀ (Ω : List OutItem) (o : ℕ), I.OutP G F Ω o i x v ↔
      ∃ vs, List.Forall₂ (OutItem.Val (G i) (I.mu i F v)) Ω vs ∧ (I.tv i x).drop o = vs.flatten
  | [], o => by
    simp only [Iface.OutP, List.forall₂_nil_left_iff, exists_eq_left, List.flatten_nil,
      List.drop_eq_nil_iff, I.length_tv]
  | ω :: Ω, o => by
    have hP : ∀ l, OutItem.Val (G i) (I.mu i F v) ω l → l.length = ω.width k := by
      intro l hl
      cases ω with
      | var y =>
        simp only [OutItem.Val, Iface.mu] at hl
        split_ifs at hl; cases hl; simp [OutItem.width, I.length_tv]
      | prop y key => obtain ⟨_, _, _, _, rfl⟩ := hl; rfl
    rw [exists_cons_flatten_iff ω hP, List.drop_drop]
    cases ω with
    | var y =>
      simp only [Iface.OutP, OutItem.width, Iface.outP_iff VD hk1 hi x hx v hv Ω (o + k)]
      refine and_congr_left' ?_
      simp only [OutItem.Val]
      by_cases hy : y < B ∧ y ∈ F
      · rw [Iface.mu_of_mem hy.1 hy.2, Option.some.injEq]
        by_cases hk : o + k ≤ n
        · have e : ((I.tv i x).drop o).take k =
              I.tv i (fun c : Fin k => x ⟨o + c, by omega⟩) := by
            apply List.ext_getElem (by simp [I.length_tv]; omega)
            intro j h1 h2
            simp [Iface.tv]
          rw [e, Iface.tv_eq_iff]
          constructor
          · rintro ⟨h', h⟩ c; exact (h c).2.2.symm
          · intro h; exact ⟨⟨hy.1, hy.2, hk⟩, fun c => ⟨hx _, hv _ c hy.2, (h c).symm⟩⟩
        · refine ⟨fun ⟨h, _⟩ => absurd h.2.2 hk, fun h => ?_⟩
          have := congrArg List.length h
          simp [I.length_tv] at this; omega
      · have : I.mu i F v y = none := by unfold Iface.mu; rw [dif_neg hy]
        rw [this]
        simp only [reduceCtorEq, iff_false]
        rintro ⟨h, _⟩; exact hy ⟨h.1, h.2.1⟩
    | prop y key =>
      simp only [Iface.OutP, OutItem.width, Iface.outP_iff VD hk1 hi x hx v hv Ω (o + 1)]
      refine and_congr_left' ?_
      simp only [OutItem.Val, View.Prop]
      by_cases h : y < B ∧ y ∈ F ∧ o + 1 ≤ n
      · have e : ((I.tv i x).drop o).take 1 = [I.val i (x ⟨o, by omega⟩)] := by
          apply List.ext_getElem (by simp [I.length_tv]; omega)
          intro j h1 h2
          simp at h2; subst h2; simp [Iface.tv]
        rw [e, Iface.mu_of_mem h.1 h.2.1]
        constructor
        · rintro ⟨h', cp, ⟨-, hcv⟩, -, -, hm⟩
          rw [hcv] at hm
          exact ⟨_, _, rfl, hm, rfl⟩
        · rintro ⟨a, v', ha, hm, hv'⟩
          cases ha
          simp only [List.cons.injEq, and_true] at hv'
          subst hv'
          obtain ⟨cp, hcp, hcv⟩ := I.adom_rep i hi key ((VD.arProp i hi _ hm).2 _ (by simp))
          refine ⟨h, cp, ⟨hcp, hcv⟩, fun c => hv _ c h.2.1, fun j => ?_, by rw [hcv]; exact hm⟩
          fin_cases j
          · exact hcp
          · exact hx _
      · refine ⟨fun ⟨h', _⟩ => absurd h' h, ?_⟩
        rintro ⟨a, v', hmu, -, hl⟩
        exfalso; apply h
        have hs : (I.mu i F v y).isSome := by rw [hmu]; rfl
        rw [Iface.mu_isSome] at hs
        refine ⟨hs.1, hs.2, ?_⟩
        have := congrArg List.length hl
        simp [I.length_tv] at this; omega

end PGQ
