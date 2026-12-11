import Proof.HardPoly

namespace Hard
open Problem Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime TQBF

abbrev encSt : List ℕ × List (QBF.Kind × Atom) ↪ List Bool :=
  encPair (encList encNat) (encList (encPair encKind Spec.encAtom))
abbrev encEl : (QBF.Kind × ℕ) × ℕ ↪ List Bool := encPair encToken encUnary

@[fun_prop] theorem clampN_pt : ComputableInPolyTime (fun x : ℕ × ℕ => clampN x.1 x.2)
    (encPair encNat encNat) encNat := by unfold clampN; polytime

@[fun_prop] theorem second_pt : ComputableInPolyTime second (encList encNat) encNat := by
  have h : ∀ x : List ℕ, second x = x.getD 1 0 := fun x => by
    cases x with
    | nil => rfl
    | cons a l => cases l <;> rfl
  rw [show second = fun x => x.getD 1 0 from funext h]
  exact ComputableInPolyTime.listGetDWithInput (encA := encNat) ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1) 0

theorem stepAt_pt (k : QBF.Kind) :
    ComputableInPolyTime (fun p : (ℕ × (List ℕ × List (QBF.Kind × Atom))) × ((QBF.Kind × ℕ) × ℕ) =>
      stepAt p.1.1 k p.2.1.2 p.2.2 p.1.2) (encPair (encPair encNat encSt) encEl) encSt := by
  cases k <;> simp only [stepAt, relNode] <;> polytime

theorem stepG_pt :
    ComputableInPolyTime (fun p : (ℕ × (List ℕ × List (QBF.Kind × Atom))) × ((QBF.Kind × ℕ) × ℕ) =>
      stepG p.1.1 p.1.2 p.2) (encPair (encPair encNat encSt) encEl) encSt :=
  finite_cases (tagEncoding := encKind)
    (tag := fun p : (ℕ × (List ℕ × List (QBF.Kind × Atom))) × ((QBF.Kind × ℕ) × ℕ) => p.2.1.1)
    (branch := fun k p => stepAt p.1.1 k p.2.1.2 p.2.2 p.1.2) (by fun_prop) stepAt_pt

lemma length_encNat_le_self (m : ℕ) : (encNat m).length ≤ m := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

lemma length_encNat_two_mul_add_one (v : ℕ) : (encNat (2 * v + 1)).length ≤ (encNat v).length + 1 := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
  have := Nat.lt_size_self v
  rw [pow_succ]; omega

lemma length_encList_tail {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l.tail).length ≤ (encList e l).length := by
  cases l <;> simp

lemma length_le_encList_of_mem {α : Type} (e : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

lemma length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [encList_cons, List.length_append, length_frame, List.length_cons]; omega

lemma length_encKind_le (k : QBF.Kind) : (encKind k).length ≤ 7 := by
  cases k <;> simp [encKind, kindIndex]

theorem stepG_growth (x : List (QBF.Kind × ℕ)) (st : List ℕ × List (QBF.Kind × Atom))
    (e : (QBF.Kind × ℕ) × ℕ) (he : e ∈ x.zipIdx.reverse) :
    (encSt (stepG x.length st e)).length ≤
      (encSt st).length + 100 * ((encList encToken x).length + 1) := by
  obtain ⟨⟨k, v⟩, i⟩ := e
  rw [List.mem_reverse] at he
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' he
  have hmem : (k, v) ∈ x := by rw [hx]; exact List.getElem_mem _
  have hv : (encNat v).length ≤ (encList encToken x).length :=
    (length_le_encPair_right encKind encNat (k, v)).trans (length_le_encList_of_mem _ hmem)
  have hn := length_le_encList encToken x
  set N := (encList encToken x).length
  have hi' : i ≤ N := by omega
  have b1 := length_encNat_le_self (4 * i + 4)
  have b2 := length_encNat_le_self (2 * i)
  have b3 := length_encNat_le_self (2 * clampN (st.1.headD 0) x.length)
  have b4 := length_encNat_le_self (2 * clampN (second st.1) x.length)
  have b5 := length_encNat_le_self i
  have b6 := length_encNat_two_mul_add_one v
  have t1 := length_encList_tail encNat st.1
  have t2 := length_encList_tail encNat st.1.tail
  have k1 := length_encKind_le k
  obtain ⟨s, o⟩ := st
  have c1 : clampN (s.headD 0) x.length ≤ x.length := by unfold clampN; split_ifs <;> omega
  have c2 : clampN (second s) x.length ≤ x.length := by unfold clampN; split_ifs <;> omega
  cases k <;>
    simp only [stepG, stepAt, relNode, encSt, length_encPair, encList_cons, List.length_append,
      length_frame, Spec.length_encAtom, encList_nil, List.length_nil, ← encNat_apply] at b1 b2 b3 b4 t1 t2 k1 ⊢
  all_goals omega

theorem gatesFold_pt : ComputableInPolyTime gatesFold (encList encToken)
    (encList (encPair encKind Spec.encAtom)) := by
  have hfold : ComputableInPolyTime
      (fun x : List (QBF.Kind × ℕ) => x.zipIdx.reverse.foldl (stepG x.length) ([], []))
      (encList encToken) encSt :=
    foldlWith_of_bounded_growth (encA := encEl) (encL := encList encEl)
      (par := fun x : List (QBF.Kind × ℕ) => x.length) (list := fun x => x.zipIdx.reverse)
      (step := stepG) (by polytime) (by polytime) (const _) stepG_pt
      (growth := fun x => 100 * ((encList encToken x).length + 1))
      (by
        have : ComputableInPolyTime (fun x : List (QBF.Kind × ℕ) => x) (encList encToken)
          (encList encToken) := ComputableInPolyTime.id'
        exact (PolyBounded.const 100).mul (this.polyBounded_length.add (PolyBounded.const 1)))
      (fun x st e he => stepG_growth x st e he)
  unfold gatesFold
  exact (ComputableInPolyTime.snd _ _).comp hfold

end Hard

namespace Hard
open Problem Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime TQBF

/-! ### The reduction as a function of the gate list -/

def skelG (G : List (QBF.Kind × Atom)) : List Atom := G.map Prod.snd ++ [rootAtom]
def structG (G : List (QBF.Kind × Atom)) (c : ℕ) : List Atom :=
  (skelG G).map (Atom.map (fun t => elem t c))
def P0G (G : List (QBF.Kind × Atom)) (p : PrenexQBF) : DataExample :=
  ⟨structG G 0 ++ (XV p).flatMap (fun v => [forceT v 0, forceF v 0]) ++ gadPos p, []⟩
def PvG (G : List (QBF.Kind × Atom)) (p : PrenexQBF) (v : ℕ) : DataExample :=
  ⟨structG G 0 ++ structG G 1 ++
    (XV p).flatMap (fun u => if u = v then [forceT u 0, forceF u 1]
      else [forceT u 0, forceF u 0, forceT u 1, forceF u 1]) ++ gadPos p, []⟩
def NexG (G : List (QBF.Kind × Atom)) (p : PrenexQBF) : DataExample :=
  ⟨G.flatMap evalFacts ++ [⟨relRoot, [elem 0 1]⟩] ++
    (XV p).flatMap (fun v => [forceT v 1, forceF v 0]) ++ gadNeg p, []⟩
def redG (G : List (QBF.Kind × Atom)) (p : PrenexQBF) : Instance :=
  ⟨emptyQ, P0G G p :: (XV p).map (PvG G p), [NexG G p], candQ p⟩

/-- The computable reduction. -/
def red' (p : PrenexQBF) : Instance := redG (gatesFold p.matrix.tokens) p

lemma redG_gates (p : PrenexQBF) : redG (gates p) p = red p := rfl

lemma red'_eq {p : PrenexQBF} (hqf : p.matrix.QuantifierFree) : red' p = red p := by
  rw [red', gatesFold_eq hqf]; rfl

/-! ### Polynomial time -/

theorem evalFacts_pt : ComputableInPolyTime evalFacts (encPair encKind Spec.encAtom)
    (encList Spec.encAtom) := by
  have h : ∀ k, ComputableInPolyTime (fun x : QBF.Kind × Atom => evalFacts (k, x.2))
      (encPair encKind Spec.encAtom) (encList Spec.encAtom) := by
    intro k
    cases k <;> simp only [evalFacts, elem, bitN] <;> polytime
  exact finite_cases (tagEncoding := encKind) (tag := fun x : QBF.Kind × Atom => x.1)
    (branch := fun k x => evalFacts (k, x.2)) (by fun_prop) h

theorem tokens_pt : ComputableInPolyTime (fun p : PrenexQBF => p.matrix.tokens) encPrenexQBF
    (encList encToken) :=
  (ComputableInPolyTime.of_eq (fun φ : QBF ℕ => (encQBF_apply φ).symm)).comp
    (encPrenexQBF_matrix_polyTime ComputableInPolyTime.id')

@[fun_prop] theorem blockX_pt : ComputableInPolyTime blockX encPrenexQBF (encList encNat) :=
  listGetDWithInput (encA := encList encNat) (encPrenexQBF_blocks_polyTime id') (const 0) []

@[fun_prop] theorem blockY_pt : ComputableInPolyTime blockY encPrenexQBF (encList encNat) :=
  listGetDWithInput (encA := encList encNat) (encPrenexQBF_blocks_polyTime id') (const 1) []

theorem XV_pt : ComputableInPolyTime XV encPrenexQBF (encList encNat) := by
  unfold XV
  polytime

theorem dd_pt : ComputableInPolyTime dd encPrenexQBF encUnary := by
  have := tokens_pt; have := XV_pt
  unfold dd
  polytime

theorem gadPos_pt : ComputableInPolyTime gadPos encPrenexQBF (encList Spec.encAtom) := by
  have := dd_pt
  unfold gadPos relA gad
  polytime

theorem gadNeg_pt : ComputableInPolyTime gadNeg encPrenexQBF (encList Spec.encAtom) := by
  have := dd_pt
  unfold gadNeg relA gad
  polytime
theorem gatesP_pt : ComputableInPolyTime (fun p : PrenexQBF => gatesFold p.matrix.tokens)
    encPrenexQBF (encList (encPair encKind Spec.encAtom)) :=
  gatesFold_pt.comp tokens_pt

theorem structG_pt (c : ℕ) : ComputableInPolyTime (fun p : PrenexQBF => structG (gatesFold p.matrix.tokens) c)
    encPrenexQBF (encList Spec.encAtom) := by
  have := gatesP_pt
  unfold structG skelG rootAtom relRoot Atom.map elem
  polytime

theorem P0G_gen {γ : Type} {enc : γ ↪ List Bool} (A G : γ → List Atom) (X : γ → List ℕ)
    (hA : ComputableInPolyTime A enc (encList Spec.encAtom))
    (hG : ComputableInPolyTime G enc (encList Spec.encAtom))
    (hX : ComputableInPolyTime X enc (encList encNat)) :
    ComputableInPolyTime (fun p => (⟨A p ++ (X p).flatMap (fun v => [forceT v 0, forceF v 0]) ++ G p,
      []⟩ : DataExample)) enc Spec.encDataExample := by
  have hL : ComputableInPolyTime (fun p => A p ++ (X p).flatMap (fun v => [forceT v 0, forceF v 0]) ++ G p)
      enc (encList Spec.encAtom) := by
    unfold forceT forceF relT relF elem
    polytime
  exact Enc.ex_mk.comp (hL.prod (const []))

theorem P0G_pt : ComputableInPolyTime (fun p : PrenexQBF => P0G (gatesFold p.matrix.tokens) p)
    encPrenexQBF Spec.encDataExample :=
  P0G_gen _ _ _ (structG_pt 0) gadPos_pt XV_pt

def pvForce (v u : ℕ) : List Atom :=
  if u = v then [forceT u 0, forceF u 1] else [forceT u 0, forceF u 0, forceT u 1, forceF u 1]

theorem pvForce_pt : ComputableInPolyTime (fun x : ℕ × ℕ => pvForce x.1 x.2)
    (encPair encNat encNat) (encList Spec.encAtom) := by
  unfold pvForce forceT forceF relT relF elem
  polytime

theorem PvG_gen {γ : Type} {enc : γ ↪ List Bool} (A B G : γ → List Atom) (X : γ → List ℕ)
    (v : γ → ℕ)
    (hA : ComputableInPolyTime A enc (encList Spec.encAtom))
    (hB : ComputableInPolyTime B enc (encList Spec.encAtom))
    (hG : ComputableInPolyTime G enc (encList Spec.encAtom))
    (hX : ComputableInPolyTime X enc (encList encNat))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun p => (⟨A p ++ B p ++
      (X p).flatMap (fun u => if u = v p then [forceT u 0, forceF u 1]
        else [forceT u 0, forceF u 0, forceT u 1, forceF u 1]) ++ G p, []⟩ : DataExample))
      enc Spec.encDataExample := by
  have := pvForce_pt
  have hL : ComputableInPolyTime (fun p => A p ++ B p ++
      (X p).flatMap (fun u => pvForce (v p) u) ++ G p) enc (encList Spec.encAtom) := by
    polytime
  exact Enc.ex_mk.comp (hL.prod (const []))

theorem PvG_pt : ComputableInPolyTime (fun x : PrenexQBF × ℕ => PvG (gatesFold x.1.matrix.tokens) x.1 x.2)
    (encPair encPrenexQBF encNat) Spec.encDataExample :=
  PvG_gen _ _ _ _ _ ((structG_pt 0).comp (ComputableInPolyTime.fst encPrenexQBF encNat))
    ((structG_pt 1).comp (ComputableInPolyTime.fst encPrenexQBF encNat))
    (gadPos_pt.comp (ComputableInPolyTime.fst encPrenexQBF encNat))
    (XV_pt.comp (ComputableInPolyTime.fst encPrenexQBF encNat))
    (ComputableInPolyTime.snd encPrenexQBF encNat)

theorem NexG_gen {γ : Type} {enc : γ ↪ List Bool} (Gs : γ → List (QBF.Kind × Atom))
    (G : γ → List Atom) (X : γ → List ℕ)
    (hGs : ComputableInPolyTime Gs enc (encList (encPair encKind Spec.encAtom)))
    (hG : ComputableInPolyTime G enc (encList Spec.encAtom))
    (hX : ComputableInPolyTime X enc (encList encNat)) :
    ComputableInPolyTime (fun p => (⟨(Gs p).flatMap evalFacts ++ [⟨relRoot, [elem 0 1]⟩] ++
      (X p).flatMap (fun v => [forceT v 1, forceF v 0]) ++ G p, []⟩ : DataExample))
      enc Spec.encDataExample := by
  have := evalFacts_pt
  have hL : ComputableInPolyTime (fun p => (Gs p).flatMap evalFacts ++ [⟨relRoot, [elem 0 1]⟩] ++
      (X p).flatMap (fun v => [forceT v 1, forceF v 0]) ++ G p) enc (encList Spec.encAtom) := by
    unfold forceT forceF relT relF elem relRoot
    polytime
  exact Enc.ex_mk.comp (hL.prod (const []))

theorem NexG_pt : ComputableInPolyTime (fun p : PrenexQBF => NexG (gatesFold p.matrix.tokens) p)
    encPrenexQBF Spec.encDataExample :=
  NexG_gen _ _ _ gatesP_pt gadNeg_pt XV_pt

theorem candQ_pt : ComputableInPolyTime candQ encPrenexQBF Spec.encCQ := by
  have := dd_pt
  unfold candQ relA
  polytime

theorem red'_pt : ComputableInPolyTime red' encPrenexQBF Spec.enc := by
  have := P0G_pt; have := PvG_pt; have := NexG_pt; have := candQ_pt; have := XV_pt
  unfold red' redG emptyQ
  polytime

end Hard
