import Proof.Good

/-!
# Templates: expressions with chains, and their word specifications
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity Problem
open Spec (Tok numToks listToks)

/-- Binary operators. -/
inductive BinOp
  | union
  | diff
  | prod

/-- The letter of a binary operator. -/
def BinOp.tok : BinOp → Tok
  | .union => .nUnion
  | .diff => .nDiff
  | .prod => .nProd

/-- The expression of a binary operator. -/
def BinOp.mk : BinOp → Expr → Expr → Expr
  | .union => .union
  | .diff => .diff
  | .prod => .prod

theorem etoks_mk (o : BinOp) (a b : Expr) : etoks (o.mk a b) = o.tok :: (etoks a ++ etoks b) := by
  cases o <;> rfl

theorem cl_mk (o : BinOp) (a b : Expr) :
    cl (o.mk a b) = some ((etoks a).length + (etoks b).length) :: (cl a ++ cl b) := by
  cases o <;> rfl

variable {L : FirstOrder.Language.{0, 0}}

/-- Templates. -/
inductive Tm (L : FirstOrder.Language.{0, 0}) : Type
  | fix (e : Expr)
  | bin (o : BinOp) (a b : Tm L)
  | sel (i j : ℕ) (a : Tm L)
  | prj (s : List ℕ) (a : Tm L)
  | tbl (k : ℕ) (ψ : (L.sum Language.order).Formula (Fin k)) (js : List (Fin k)) (term : Tm L)
  | pc (term : Tm L)

/-- The items of a table block after its `∪`. -/
def tblAux (c n : ℕ) {k : ℕ} : List (Fin k) → ℕ → List (Item k)
  | [], _ => [.tok .nConst (.loc (1 + 3 * n))]
  | j :: rest, i => .tok .nProd (.loc (1 + 3 * n)) :: .tok .nDb (.loc (3 + 3 * i)) :: .units j c ::
      tblAux c n rest (i + 1)

/-- The word specification of a template. -/
def Tm.spec (c : ℕ) : Tm L → List (Seg L)
  | .fix e => List.zipWith Seg.fx (etoks e) (cl e)
  | .bin o a b => .fx o.tok (some ((spec c a).length + (spec c b).length)) :: (spec c a ++ spec c b)
  | .sel i j a =>
    .fx .nSelect (some ((numToks .selA i ++ numToks .selB j).length + (spec c a).length)) ::
      ((numToks .selA i ++ numToks .selB j).map (fun t => .fx t none) ++ spec c a)
  | .prj s a =>
    .fx .nProj (some ((listToks .pval .pv s).length + (spec c a).length)) ::
      ((listToks .pval .pv s).map (fun t => .fx t none) ++ spec c a)
  | .tbl k ψ js term =>
    .ch k ψ (.tok .nUnion (.fix (spec c term).length) :: tblAux c js.length js 0) :: spec c term
  | .pc term =>
    .ch 1 ⊤ [.tok .nProd (.fix (spec c term).length), .tok .nDb (.loc 2), .units 0 c] :: spec c term

variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A]

/-- The chain of products `∏_a N_a`, followed by `term`. -/
noncomputable def pcChain (c : ℕ) (term : Expr) : Expr :=
  (tuplesF (A := A) (⊤ : (L.sum Language.order).Formula (Fin 1))).foldr
    (fun ā acc => .prod (.db (c + rank (ā 0))) acc) term

/-- The expression of a template. -/
noncomputable def Tm.inst (c : ℕ) : Tm L → Expr
  | .fix e => e
  | .bin o a b => o.mk (inst c a) (inst c b)
  | .sel i j a => .select i j (inst c a)
  | .prj s a => .proj s (inst c a)
  | .tbl _ ψ js term => tblE (A := A) c ψ js (inst c term)
  | .pc term => pcChain (L := L) A c (inst c term)

/-! ## The word -/

theorem specWord_append (l₁ l₂ : List (Seg L)) :
    specWord A (l₁ ++ l₂) = specWord A l₁ ++ specWord A l₂ := by
  simp [specWord]

theorem specWord_cons (seg : Seg L) (l : List (Seg L)) :
    specWord A (seg :: l) = segWord (A := A) seg ++ specWord A l := by
  simp [specWord]

theorem specWord_fx_map (T : List Tok) :
    specWord A (T.map (fun t => (Seg.fx t none : Seg L))) = T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [List.map_cons, specWord_cons, ih]; rfl

theorem specWord_zipWith (T : List Tok) (C : List (Option ℕ)) (h : C.length = T.length) :
    specWord A (List.zipWith (Seg.fx (L := L)) T C) = T := by
  induction T generalizing C with
  | nil => simp [specWord]
  | cons t T ih =>
    cases C with
    | nil => simp at h
    | cons c C =>
      simp only [List.zipWith_cons_cons]
      rw [specWord_cons, ih C (by simpa using h)]; rfl

theorem etoks_foldr_union {ι : Type} (f : ι → Expr) (term : Expr) (l : List ι) :
    etoks (l.foldr (fun x acc => .union (f x) acc) term) =
      l.flatMap (fun x => .nUnion :: etoks (f x)) ++ etoks term := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [etoks, ih]

theorem etoks_foldr_prod {ι : Type} (f : ι → ℕ) (term : Expr) (l : List ι) :
    etoks (l.foldr (fun x acc => .prod (.db (f x)) acc) term) =
      l.flatMap (fun x => .nProd :: .nDb :: List.replicate (f x) .unit) ++ etoks term := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [etoks, ih]

theorem tblAux_word (c n : ℕ) {k : ℕ} (ā : Fin k → A) :
    ∀ (js : List (Fin k)) (i : ℕ), (tblAux c n js i).flatMap (itemWord ā) = etoks (blockE c js ā)
  | [], _ => rfl
  | j :: rest, i => by
    simp only [tblAux, List.flatMap_cons, itemWord, blockE, List.foldr_cons, etoks]
    rw [show (tblAux c n rest (i + 1)).flatMap (itemWord ā) = etoks (blockE c rest ā) from
      tblAux_word c n ā rest (i + 1)]
    simp [blockE, Nat.add_comm c]

theorem specWord_spec (c : ℕ) : ∀ t : Tm L, specWord A (t.spec c) = etoks (t.inst A c)
  | .fix e => specWord_zipWith A _ _ (length_cl e)
  | .bin o a b => by
    rw [Tm.spec, specWord_cons, specWord_append, specWord_spec c a, specWord_spec c b, Tm.inst,
      etoks_mk]; rfl
  | .sel i j a => by
    rw [Tm.spec, specWord_cons, specWord_append, specWord_fx_map, specWord_spec c a, Tm.inst]
    simp [segWord, etoks]
  | .prj s a => by
    rw [Tm.spec, specWord_cons, specWord_append, specWord_fx_map, specWord_spec c a, Tm.inst]
    simp [segWord, etoks]
  | .tbl k ψ js term => by
    rw [Tm.spec, specWord_cons, specWord_spec c term, Tm.inst, tblE, etoks_foldr_union]
    simp only [segWord, List.flatMap_cons, itemWord, List.singleton_append]
    congr 1
    congr 1; funext ā
    rw [tblAux_word]
  | .pc term => by
    rw [Tm.spec, specWord_cons, specWord_spec c term, Tm.inst, pcChain, etoks_foldr_prod]
    simp only [segWord, List.flatMap_cons, List.flatMap_nil, itemWord, List.append_nil,
      List.singleton_append, List.cons_append, List.nil_append, Nat.add_comm c]

/-! ## Lengths and last elements -/

variable {sp : List (Seg L)} [Nonempty A]

theorem length_itemW (s l : ℕ) {k : ℕ} (ā : Fin k → A) (it : Item k) :
    (itemW sp s l ā it).length = (itemWord ā it).length := by
  cases it with
  | tok t g => rfl
  | units j c => simp [itemW, itemWord, rank]

theorem length_blockW (s : ℕ) {k : ℕ} (ā : Fin k → A) :
    ∀ (items : List (Item k)) (l : ℕ), (blockW sp s ā l items).length = (items.flatMap (itemWord ā)).length
  | [], _ => rfl
  | it :: rest, l => by
    simp [blockW, length_itemW, length_blockW s ā rest (l + 1)]

theorem length_segW (s : ℕ) (seg : Seg L) :
    (segW sp (A := A) s seg).length = (segWord (A := A) seg).length := by
  cases seg with
  | fx t g => rfl
  | ch k ψ items =>
    simp only [segW, segWord, List.length_flatMap, length_blockW]

theorem length_specW (s : ℕ) (segs : List (Seg L)) :
    (specW sp (A := A) s segs).length = (specWord A segs).length := by
  induction segs generalizing s with
  | nil => rfl
  | cons seg rest ih =>
    simp only [specW, List.length_append, ih, specWord_cons, length_segW]

theorem specW_cons (s : ℕ) (seg : Seg L) (l : List (Seg L)) :
    specW sp (A := A) s (seg :: l) = segW sp s seg ++ specW sp (s + 1) l := rfl

theorem spec_ne_nil (c : ℕ) : ∀ t : Tm L, t.spec c ≠ []
  | .fix e => by
    simp only [Tm.spec, ne_eq, List.zipWith_eq_nil_iff, not_or]
    constructor
    · cases e <;> simp [etoks]
    · cases e <;> simp [cl]
  | .bin _ _ _ | .sel _ _ _ | .prj _ _ | .tbl _ _ _ _ | .pc _ => by simp [Tm.spec]

theorem zipWith_fx : ∀ (T : List Tok) (C : List (Option ℕ)),
    ∀ seg ∈ List.zipWith (Seg.fx (L := L)) T C, ∃ t o, seg = .fx t o
  | [], _ => by simp
  | _ :: _, [] => by simp
  | t :: T, c :: C => by
    intro seg hseg
    simp only [List.zipWith_cons_cons, List.mem_cons] at hseg
    rcases hseg with rfl | h
    · exact ⟨t, c, rfl⟩
    · exact zipWith_fx T C seg h

theorem specW_last (c : ℕ) : ∀ (t : Tm L) (s : ℕ), ∃ W' : List (El sp A),
    specW sp s (t.spec c) = W' ++ [(mkTag sp (s + (t.spec c).length - 1) 0 0, canon sp)]
  | .fix e, s => by
    have hfx : ∀ seg ∈ List.zipWith (Seg.fx (L := L)) (etoks e) (cl e), ∃ t o, seg = .fx t o :=
      zipWith_fx _ _
    have hn := spec_ne_nil (L := L) c (.fix e)
    simp only [Tm.spec] at hn ⊢
    rw [specW_fx s _ hfx]
    obtain ⟨n, hn'⟩ : ∃ n, (List.zipWith (Seg.fx (L := L)) (etoks e) (cl e)).length = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.mpr hn)).symm⟩
    rw [hn', List.range_succ, List.map_append]
    exact ⟨List.map (fun i => (mkTag sp (s + i) 0 0, canon sp)) (List.range n), by simp⟩
  | .bin o a b, s => by
    obtain ⟨W', hW'⟩ := specW_last c b (s + 1 + (a.spec c).length)
    have : 0 < (b.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c b)
    refine ⟨segW sp s (Seg.fx o.tok (some ((a.spec c).length + (b.spec c).length))) ++
      specW sp (s + 1) (a.spec c) ++ W', ?_⟩
    rw [Tm.spec, specW_cons, specW_append, hW']
    simp only [List.append_assoc, List.length_cons, List.length_append]
    rw [show s + 1 + (a.spec c).length + (b.spec c).length - 1 =
      s + ((a.spec c).length + (b.spec c).length + 1) - 1 by omega]
  | .sel i j a, s => by
    obtain ⟨W', hW'⟩ := specW_last c a (s + 1 + (numToks .selA i ++ numToks .selB j).length)
    have : 0 < (a.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c a)
    refine ⟨segW sp s (Seg.fx .nSelect (some ((numToks .selA i ++ numToks .selB j).length +
      (a.spec c).length))) ++ specW sp (s + 1) ((numToks .selA i ++ numToks .selB j).map
      (fun t => (Seg.fx t none : Seg L))) ++ W', ?_⟩
    rw [Tm.spec, specW_cons, specW_append, List.length_map, hW']
    simp only [List.append_assoc, List.length_cons, List.length_append, List.length_map]
    rw [show s + 1 + ((numToks .selA i).length + (numToks .selB j).length) + (a.spec c).length - 1 =
      s + ((numToks .selA i).length + (numToks .selB j).length + (a.spec c).length + 1) - 1 by
      omega]
  | .prj l a, s => by
    obtain ⟨W', hW'⟩ := specW_last c a (s + 1 + (listToks .pval .pv l).length)
    have : 0 < (a.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c a)
    refine ⟨segW sp s (Seg.fx .nProj (some ((listToks .pval .pv l).length + (a.spec c).length))) ++
      specW sp (s + 1) ((listToks .pval .pv l).map (fun t => (Seg.fx t none : Seg L))) ++ W', ?_⟩
    rw [Tm.spec, specW_cons, specW_append, List.length_map, hW']
    simp only [List.append_assoc, List.length_cons, List.length_append, List.length_map]
    rw [show s + 1 + (listToks .pval .pv l).length + (a.spec c).length - 1 =
      s + ((listToks .pval .pv l).length + (a.spec c).length + 1) - 1 by omega]
  | .tbl k ψ js term, s => by
    obtain ⟨W', hW'⟩ := specW_last c term (s + 1)
    have : 0 < (term.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c term)
    refine ⟨segW sp s (Seg.ch k ψ (.tok .nUnion (.fix (term.spec c).length) ::
      tblAux c js.length js 0)) ++ W', ?_⟩
    rw [Tm.spec, specW_cons, hW']
    simp only [List.append_assoc, List.length_cons]
    rw [show s + 1 + (term.spec c).length - 1 = s + ((term.spec c).length + 1) - 1 by omega]
  | .pc term, s => by
    obtain ⟨W', hW'⟩ := specW_last c term (s + 1)
    have : 0 < (term.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c term)
    refine ⟨segW sp s (Seg.ch 1 ⊤ [.tok .nProd (.fix (term.spec c).length), .tok .nDb (.loc 2),
      .units 0 c]) ++ W', ?_⟩
    rw [Tm.spec, specW_cons, hW']
    simp only [List.append_assoc, List.length_cons]
    rw [show s + 1 + (term.spec c).length - 1 = s + ((term.spec c).length + 1) - 1 by omega]

end Proof
