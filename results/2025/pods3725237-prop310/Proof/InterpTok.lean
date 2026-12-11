import Proof.InterpList

/-!
# The token string of the interpreted structure
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The output structure. -/
abbrev Out (A : Type) [Language.wtile.Structure A] [LinearOrder A] := interp.MapRel A

theorem rel_out {n : ℕ} (R : Spec.ucrpqTok.Relations n) (xs : Fin n → Out A) :
    RelMap R xs ↔ (interp.relFormula R fun i => (xs i).1.1).Realize fun p => (xs p.1).1.2 p.2 :=
  Iff.rfl

theorem utLt_iff (b b' : Out A) : UTLt b b' ↔ KeyLt (key b.1.1 b.1.2) (key b'.1.1 b'.1.2) := by
  unfold UTLt
  rw [rel_out]
  simp only [interp, realize_lexF]
  rfl

theorem utPos_iff (b : Out A) : UTPos b ↔ IsLinOrd (WTLe (A := A)) ∧ b.1.1.isPos = true := by
  unfold UTPos; rw [rel_out]; simp only [interp, Formula.realize_inf, realize_linF, realize_boolF]
  rfl

theorem utNum_iff (b : Out A) : UTNum b ↔ IsLinOrd (WTLe (A := A)) ∧ b.1.1.isNum = true := by
  unfold UTNum; rw [rel_out]; simp only [interp, Formula.realize_inf, realize_linF, realize_boolF]
  rfl

theorem utItem_iff (b : Out A) : UTItem b ↔ IsLinOrd (WTLe (A := A)) ∧ b.1.1.isItem = true := by
  unfold UTItem; rw [rel_out]; simp only [interp, Formula.realize_inf, realize_linF, realize_boolF]
  rfl

theorem utClose_iff (b : Out A) : UTClose b ↔ IsLinOrd (WTLe (A := A)) ∧ b.1.1.isClose = true := by
  unfold UTClose; rw [rel_out]; simp only [interp, Formula.realize_inf, realize_linF, realize_boolF]
  rfl

theorem utStop_iff (b : Out A) : UTStop b ↔ IsLinOrd (WTLe (A := A)) ∧ b.1.1.isStop = true := by
  unfold UTStop; rw [rel_out]; simp only [interp, Formula.realize_inf, realize_linF, realize_boolF]
  rfl

theorem utBit_iff (b p : Out A) :
    UTBit b p ↔ IsLinOrd (WTLe (A := A)) ∧ BitSem b.1.1 b.1.2 p.1.1 p.1.2 := by
  unfold UTBit; rw [rel_out]; simp only [interp, Formula.realize_inf, realize_linF, realize_bitTF]
  rfl

/-! ### The sorted list of the output -/

theorem domOf {e : Tag × (Fin 4 → A)} (he : e ∈ lst0 A) : (interp.domFormula e.1).Realize e.2 :=
  (realize_domF e.1 e.2).2 (dom_of_mem he)

/-- An element of the output. -/
def mkOut (e : Tag × (Fin 4 → A)) (h : (interp.domFormula e.1).Realize e.2) : Out A := ⟨e, h⟩

/-- The underlying tagged quadruple. -/
def valOut (b : Out A) : Tag × (Fin 4 → A) := b.1

variable (A) in
/-- The elements of the output, in order. -/
noncomputable def lstB : List (Out A) := (lst0 A).pmap mkOut fun _ he => domOf he

theorem lstB_val : (lstB A).map valOut = lst0 A := by
  unfold lstB
  rw [List.map_pmap]
  exact List.pmap_eq_self.2 fun _ _ => rfl

theorem lstB_pairwise : (lstB A).Pairwise UTLt := by
  unfold lstB
  rw [List.pairwise_pmap]
  refine (lst0_pairwise (A := A)).imp fun {e e'} h _ _ => ?_
  rw [utLt_iff]; exact h

theorem mem_lstB (b : Out A) : b ∈ lstB A := by
  unfold lstB
  rw [List.mem_pmap]
  exact ⟨b.1, mem_of_dom ((realize_domF b.1.1 b.1.2).1 b.2), rfl⟩

theorem utLt_irrefl (b : Out A) : ¬ UTLt b b := by rw [utLt_iff]; exact keyLt_irrefl _

theorem utLt_trans (a b c : Out A) : UTLt a b → UTLt b c → UTLt a c := by
  simp only [utLt_iff]; exact keyLt_trans

theorem holds_out (q : Problem.Param) :
    Holds q (Out A) ↔ ∃ i, parse ((lstB A).filterMap (tokSem (lstB A))) = some i ∧
      Problem.IsYes q i :=
  holds_iff_list q (lstB A) lstB_pairwise mem_lstB utLt_irrefl utLt_trans

/-! ### Codes of identifiers -/

variable (A) in
/-- The identifiers, in order. -/
noncomputable def posPairs : List (Tag × A) := (posElems A).map fun p => (p.1, p.2 0)

variable (A) in
/-- The number naming an identifier: a single bit, at its position. -/
noncomputable def code (q : Tag × A) : ℕ := 2 ^ (posPairs A).idxOf q

theorem bitsVal_false {β : Type} (L : List β) : bitsVal (L.map fun _ => false) = 0 := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    simp only [List.map_cons, bitsVal, List.foldr_cons] at ih ⊢
    rw [ih]; rfl

theorem bitsVal_onehot {β : Type} [DecidableEq β] :
    ∀ (L : List β) (x : β), L.Nodup → x ∈ L →
      bitsVal (L.map fun y => decide (y = x)) = 2 ^ L.idxOf x
  | [], _, _, h => absurd h (by simp)
  | y :: L, x, hnd, hx => by
    rw [List.nodup_cons] at hnd
    by_cases hyx : y = x
    · subst hyx
      have hz : L.map (fun z => decide (z = y)) = L.map fun _ => false :=
        List.map_congr_left fun z hz => by
          simp only [decide_eq_false_iff_not]; rintro rfl; exact hnd.1 hz
      simp only [List.map_cons, decide_true, List.idxOf_cons_self, pow_zero, hz]
      simp only [bitsVal, List.foldr_cons]
      have := bitsVal_false L
      simp only [bitsVal] at this
      rw [this]; rfl
    · have hx' : x ∈ L := (List.mem_cons.1 hx).resolve_left (Ne.symm hyx)
      simp only [List.map_cons, hyx, decide_false, List.idxOf_cons_ne _ hyx]
      have := bitsVal_onehot L x hnd.2 hx'
      simp only [bitsVal, List.foldr_cons] at this ⊢
      rw [this, pow_succ]; simp; ring

theorem posElems_shape {p : Tag × (Fin 4 → A)} (hp : p ∈ posElems A) : p = (p.1, vec (p.2 0)) := by
  simp only [posElems, List.mem_append, List.mem_flatMap, List.mem_map] at hp
  rcases hp with (⟨s, -, a, -, rfl⟩ | ⟨l, -, a, -, rfl⟩) | ⟨v, -, rfl⟩
  · rfl
  · rfl
  · simp only [Prod.mk.injEq, true_and]; funext i; fin_cases i <;> rfl

theorem posPairs_nodup : (posPairs A).Nodup := by
  have hnd : (posElems A).Nodup := posElems_pairwise.imp fun {a b} h he => by
    subst he; exact keyLt_irrefl _ h
  refine hnd.map_on fun p hp p' hp' he => ?_
  rw [posElems_shape hp, posElems_shape hp']
  simp only [Prod.mk.injEq] at he
  rw [he.1, he.2]

theorem mem_posPairs_S {s : STag} {a : A} (h : OkS (s, a)) : ((Tag.posS s), a) ∈ posPairs A := by
  simp only [posPairs, posElems, List.mem_map, List.mem_append, List.mem_flatMap]
  exact ⟨(Tag.posS s, vec a), Or.inl (Or.inl ⟨s, mem_stagList s, a, mem_okListS.2 h, rfl⟩), rfl⟩

theorem mem_posPairs_L {l : LTag} {a : A} (h : OkL (l, a)) : ((Tag.posL l), a) ∈ posPairs A := by
  simp only [posPairs, posElems, List.mem_map, List.mem_append, List.mem_flatMap]
  exact ⟨(Tag.posL l, vec a), Or.inl (Or.inr ⟨l, mem_ltagList l, a, mem_okListL.2 h, rfl⟩), rfl⟩

theorem mem_posPairs_V (v : Fin 4) : ((Tag.posV v), amin A) ∈ posPairs A := by
  simp only [posPairs, posElems, List.mem_map, List.mem_append, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact ⟨(Tag.posV v, mins A), Or.inr ⟨v, rfl⟩, rfl⟩

/-! ### The query read off the output -/

variable (A) in
noncomputable def codeS (s : STag) (a : A) : ℕ := code A ((Tag.posS s), a)
variable (A) in
noncomputable def codeL (l : LTag) (a : A) : ℕ := code A ((Tag.posL l), a)
variable (A) in
noncomputable def codeV (v : Fin 4) : ℕ := code A ((Tag.posV v), amin A)

variable (A) in
/-- The automaton of an atom, as data. -/
noncomputable def nfaData (κ : Kind) (j : A) : Problem.NFAData :=
  ⟨(initList κ).map (fun s => codeS A s (amin A)), (finalList κ).map (fun s => codeS A s (amin A)),
    (transList A κ j).map fun τ => (codeS A τ.1.tags.1 τ.2.1, codeL A τ.1.tags.2.1 τ.2.2.1,
      codeS A τ.1.tags.2.2 τ.2.2.2)⟩

variable (A) in
/-- An atom, as data. -/
noncomputable def atomData (a : Kind × A) : Problem.AtomData :=
  ⟨codeV A (if a.1 = .K then 0 else 2), nfaData A a.1 a.2, codeV A (if a.1 = .K then 1 else 3)⟩

variable (A) in
/-- **The hard query.** -/
noncomputable def ΓA : Problem.Instance := ⟨[⟨[], (atomList A).map (atomData A)⟩]⟩

/-- The token of an element, read on well-formed instances. -/
noncomputable def tokU (e : Tag × (Fin 4 → A)) : Option Tok :=
  if e.1.isPos then none else some <|
    match identOf e.1 with
    | some (t, c) => .num (code A (t, e.2 c))
    | none => if e.1.isItem then .item else if e.1.isClose then .close
      else if e.1.isStop then .stop else .junk

theorem lst0_filter_pos : (lst0 A).filter (fun e => e.1.isPos) = posElems A := by
  unfold lst0
  simp only [List.filter_append]
  have h1 : ((atomList A).flatMap (atomElems A)).filter (fun e => e.1.isPos) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 he
    obtain ⟨pt, h, -⟩ := mem_atomElems ha
    rw [h]; simp [Tag.isPos]
  have h2 : (posElems A).filter (fun e => e.1.isPos) = posElems A := by
    rw [List.filter_eq_self]
    intro e he
    simp only [posElems, List.mem_append, List.mem_flatMap, List.mem_map] at he
    rcases he with (⟨s, -, a, -, rfl⟩ | ⟨l, -, a, -, rfl⟩) | ⟨v, -, rfl⟩ <;> rfl
  rw [h1, h2]
  simp [Tag.isPos]

theorem ident_mem (b : Out A) {t : Tag} {c : Fin 4} (hid : identOf b.1.1 = some (t, c)) :
    (t, b.1.2 c) ∈ posPairs A := by
  obtain ⟨⟨tb, x⟩, hb⟩ := b
  have hd := (realize_domF tb x).1 hb
  simp only at hid ⊢
  rcases tb with _ | ⟨κ, pt⟩ | _ | _ | s | l | v <;> simp only [identOf, reduceCtorEq] at hid
  obtain ⟨hj, hp⟩ := hd
  rcases pt with _ | _ | s | _ | s | _ | ⟨n, sub⟩ | _ | _ <;>
    simp only [identOf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hid
  · obtain ⟨rfl, rfl⟩ := hid
    simp only [PartDom] at hp
    rw [hp.1]; exact mem_posPairs_V _
  · obtain ⟨rfl, rfl⟩ := hid
    simp only [PartDom] at hp
    rw [hp.2.1]; exact mem_posPairs_S (Or.inr rfl)
  · obtain ⟨rfl, rfl⟩ := hid
    simp only [PartDom] at hp
    rw [hp.2.1]; exact mem_posPairs_S (Or.inr rfl)
  · simp only [PartDom] at hp
    obtain ⟨-, h1, h2, h3, -⟩ := hp
    split_ifs at hid <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hid <;>
      obtain ⟨rfl, rfl⟩ := hid
    · exact mem_posPairs_S h1
    · exact mem_posPairs_L h2
    · exact mem_posPairs_S h3
  · obtain ⟨rfl, rfl⟩ := hid
    simp only [PartDom] at hp
    rw [hp.1]; exact mem_posPairs_V _

theorem valSem_eq (hlin : IsLinOrd (WTLe (A := A))) (b : Out A) {t : Tag} {c : Fin 4}
    (hid : identOf b.1.1 = some (t, c)) : valSem (lstB A) b = code A (t, b.1.2 c) := by
  unfold valSem code
  rw [← bitsVal_onehot _ _ posPairs_nodup (ident_mem b hid)]
  apply congrArg bitsVal
  have h1 : ((lstB A).filter fun p => decide (UTPos p)) =
      (lstB A).filter (fun p => (valOut p).1.isPos) :=
    List.filter_congr fun p _ => by simp [utPos_iff, hlin, valOut]
  have hg : (fun p => decide (UTBit b p)) =
      (fun e : Tag × (Fin 4 → A) => decide ((e.1, e.2 0) = (t, b.1.2 c))) ∘ valOut := by
    funext p
    simp only [Function.comp, utBit_iff, hlin, true_and, BitSem, hid, valOut, Prod.mk.injEq]
    exact decide_eq_decide.2 ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  rw [h1, hg, ← List.map_map]
  have h2 : ((lstB A).filter fun p => (valOut p).1.isPos).map valOut =
      ((lstB A).map valOut).filter (fun e => e.1.isPos) := by
    rw [List.filter_map]; rfl
  rw [h2]
  rw [lstB_val, lst0_filter_pos, posPairs, List.map_map]
  rfl

theorem tokSem_eq (hlin : IsLinOrd (WTLe (A := A))) (b : Out A) :
    tokSem (lstB A) b = tokU b.1 := by
  unfold tokSem tokU
  simp only [utPos_iff, utNum_iff, utItem_iff, utClose_iff, utStop_iff, hlin, true_and]
  by_cases hp : b.1.1.isPos = true
  · simp [hp]
  · simp only [hp, if_false, Bool.false_eq_true]
    congr 1
    rcases hid : identOf b.1.1 with _ | ⟨t, c⟩
    · simp [Tag.isNum, hid]
    · simp only [Tag.isNum, hid, Option.isSome_some, if_true]
      rw [valSem_eq hlin b hid]

theorem finRange_four : List.finRange 4 = [0, 1, 2, 3] := by decide

theorem tokU_atom_init (κ : Kind) (s : STag) (j : A) :
    tokU ((Tag.atom κ (.init s)), vec j) = some (Tok.num (codeS A s (amin A))) := by
  simp [tokU, Tag.isPos, identOf, codeS, vec]

theorem tokU_atom_final (κ : Kind) (s : STag) (j : A) :
    tokU ((Tag.atom κ (.final s)), vec j) = some (Tok.num (codeS A s (amin A))) := by
  simp [tokU, Tag.isPos, identOf, codeS, vec]

theorem tokU_trans (κ : Kind) (n : Rule) (j p l r : A) :
    ((List.finRange 4).map fun sub => ((Tag.atom κ (.trans n sub)), ![j, p, l, r])).filterMap tokU =
      Spec.serTrans (codeS A n.tags.1 p, codeL A n.tags.2.1 l, codeS A n.tags.2.2 r) := by
  rw [finRange_four]
  simp [tokU, Tag.isPos, identOf, Tag.isItem, codeS, codeL, Spec.serTrans]

theorem atomElems_tok (a : Kind × A) :
    (atomElems A a).filterMap tokU = Spec.serAtom (atomData A a) := by
  obtain ⟨κ, j⟩ := a
  have hinit : ((initList κ).map fun s => ((Tag.atom κ (.init s)), vec j)).filterMap tokU =
      ((initList κ).map fun s => codeS A s (amin A)).map Tok.num := by
    rw [List.filterMap_map, List.map_map]
    have : tokU ∘ (fun s => ((Tag.atom κ (.init s)), vec j)) =
        some ∘ (Tok.num ∘ fun s => codeS A s (amin A)) :=
      funext fun s => tokU_atom_init κ s j
    rw [this, List.filterMap_eq_map]
  have hfinal : ((finalList κ).map fun s => ((Tag.atom κ (.final s)), vec j)).filterMap tokU =
      ((finalList κ).map fun s => codeS A s (amin A)).map Tok.num := by
    rw [List.filterMap_map, List.map_map]
    have : tokU ∘ (fun s => ((Tag.atom κ (.final s)), vec j)) =
        some ∘ (Tok.num ∘ fun s => codeS A s (amin A)) :=
      funext fun s => tokU_atom_final κ s j
    rw [this, List.filterMap_eq_map]
  have htrans : ((transList A κ j).flatMap fun τ => (List.finRange 4).map fun sub =>
        ((Tag.atom κ (.trans τ.1 sub)), ![j, τ.2.1, τ.2.2.1, τ.2.2.2])).filterMap tokU =
      ((transList A κ j).map fun τ => (codeS A τ.1.tags.1 τ.2.1, codeL A τ.1.tags.2.1 τ.2.2.1,
        codeS A τ.1.tags.2.2 τ.2.2.2)).flatMap Spec.serTrans := by
    rw [List.filterMap_flatMap, List.flatMap_map]
    simp only [tokU_trans]
  simp only [atomElems, List.filterMap_append, hinit, hfinal, htrans]
  simp [tokU, Tag.isPos, identOf, Tag.isItem, Tag.isClose, Tag.isStop, vec, Spec.serAtom,
    Spec.serNFA, Spec.serNums, atomData, nfaData, codeV]

theorem posElems_tok : (posElems A).filterMap tokU = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  simp only [posElems, List.mem_append, List.mem_flatMap, List.mem_map] at he
  rcases he with (⟨s, -, a, -, rfl⟩ | ⟨l, -, a, -, rfl⟩) | ⟨v, -, rfl⟩ <;> rfl

/-- **The token string of the output is that of the hard query.** -/
theorem tokens_eq (hlin : IsLinOrd (WTLe (A := A))) :
    (lstB A).filterMap (tokSem (lstB A)) = Spec.ser (ΓA A) := by
  have : (lstB A).filterMap (tokSem (lstB A)) = (lstB A).filterMap (tokU ∘ valOut) :=
    List.filterMap_congr fun b _ => tokSem_eq hlin b
  rw [this, ← List.filterMap_map, lstB_val, lst0]
  simp only [List.filterMap_append, posElems_tok, List.filterMap_flatMap, atomElems_tok]
  simp [tokU, Tag.isPos, identOf, Tag.isItem, Tag.isClose, Tag.isStop, Spec.ser, Spec.serCRPQ,
    Spec.serNums, ΓA, List.flatMap_map]

end Proof
