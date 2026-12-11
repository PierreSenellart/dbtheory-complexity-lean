import Proof.Templ

/-!
# Close targets of templates follow `cl`
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity Problem
open Spec (Tok numToks listToks)

variable {L : FirstOrder.Language.{0, 0}} {sp : List (Seg L)}
variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem getElem?_cons_end {α : Type} (w x : α) (W V : List α) (h : W = V ++ [x]) :
    (w :: W)[W.length]? = some x := by
  subst h
  rw [List.length_append, List.length_singleton, List.getElem?_cons_succ,
    List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

theorem blockW_cons {s k : ℕ} (ā : Fin k → A) (l : ℕ) (it : Item k) (rest : List (Item k)) :
    blockW sp s ā l (it :: rest) = itemW sp s l ā it ++ blockW sp s ā (l + 1) rest := rfl

theorem itemW_tok {s l k : ℕ} (ā : Fin k → A) (t : Tok) (g : Tgt) :
    itemW sp s l ā (.tok t g) = [(mkTag sp s l 0, pad sp ā (amin A))] := rfl

theorem cl_union (X Y : Expr) :
    cl (.union X Y) = some ((etoks X).length + (etoks Y).length) :: (cl X ++ cl Y) := rfl

theorem cl_prod (X Y : Expr) :
    cl (.prod X Y) = some ((etoks X).length + (etoks Y).length) :: (cl X ++ cl Y) := rfl

theorem getElem?_cons_end' {α : Type} (w x : α) (W₁ W₂ V : List α) (h : W₁ ++ W₂ = V ++ [x]) (n : ℕ)
    (hn : n = W₁.length + W₂.length) : (w :: (W₁ ++ W₂))[n]? = some x := by
  rw [hn, ← List.length_append]; exact getElem?_cons_end w x _ V h

theorem head_drop {s : ℕ} {seg : Seg L} {rest : List (Seg L)} (h : sp.drop s = seg :: rest) :
    sp[s]? = some seg := by
  rw [← List.head?_drop, h]; rfl

theorem drop_succ_of {s : ℕ} {seg : Seg L} {rest : List (Seg L)} (h : sp.drop s = seg :: rest) :
    sp.drop (s + 1) = rest := by
  rw [← List.drop_drop, h]; rfl

theorem drop_add_of {s : ℕ} {l₁ l₂ : List (Seg L)} (h : sp.drop s = l₁ ++ l₂) :
    sp.drop (s + l₁.length) = l₂ := by
  rw [← List.drop_drop, h, List.drop_left]

/-- The elements of a fixed list of segments with no targets have no targets. -/
theorem tgtE_none_fx {s : ℕ} (T : List Tok) {rest : List (Seg L)}
    (h : sp.drop s = T.map (fun t => (Seg.fx t none : Seg L)) ++ rest) :
    ∀ w ∈ specW sp (A := A) s (T.map (fun t => (Seg.fx t none : Seg L))), tgtE sp w = none := by
  rw [specW_fx s _ (by intro seg hseg; obtain ⟨t, -, rfl⟩ := List.mem_map.mp hseg; exact ⟨t, none, rfl⟩)]
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have hi' := List.mem_range.mp hi
  have hs : sp[s + i]? = some (.fx (T[i]'(by simpa using hi')) none) := by
    rw [← List.getElem?_drop, h, List.getElem?_append_left (by simpa using hi')]
    simp
  rw [tgtE_fx hs]; rfl

/-- The units of an item end with its last constant unit. -/
theorem itemW_units_last {s l k : ℕ} (ā : Fin k → A) (j : Fin k) {c : ℕ} (hc : 1 ≤ c) :
    ∃ V, itemW sp s l ā (.units j c) = V ++ [(mkTag sp s l (2 + (c - 1)), pad sp ā (amin A))] := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  refine ⟨((sortedA A).filter (· < ā j)).map (fun b => (mkTag sp s l 1, pad sp ā b)) ++
    (List.range c').map (fun i => (mkTag sp s l (2 + i), pad sp ā (amin A))), ?_⟩
  simp [itemW, List.range_succ]

theorem length_itemW_units {s l k : ℕ} (ā : Fin k → A) (j : Fin k) (c : ℕ) :
    (itemW sp s l ā (.units j c)).length = c + rank (ā j) := by
  simp [itemW, rank]; omega

theorem tgtE_units_all {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) {l : ℕ} {j : Fin k} {c : ℕ} (hit : items[l]? = some (.units j c))
    (ā : Fin k → A) : ∀ w ∈ itemW sp s l ā (.units j c), tgtE sp w = none := by
  intro w hw
  simp only [itemW, List.mem_append, List.mem_map] at hw
  rcases hw with ⟨b, -, rfl⟩ | ⟨i, -, rfl⟩ <;> exact tgtE_units hs hit _ _

theorem tblAux_getElem_last (c n : ℕ) {k : ℕ} :
    ∀ (js : List (Fin k)) (i : ℕ), (tblAux c n js i)[3 * js.length]? = some (.tok .nConst (.loc (1 + 3 * n)))
  | [], _ => rfl
  | _ :: rest, i => by
    rw [List.length_cons, show 3 * (rest.length + 1) = 3 * rest.length + 1 + 1 + 1 by ring]
    exact tblAux_getElem_last c n rest (i + 1)

theorem tblAux_last (c n : ℕ) {k : ℕ} (s : ℕ) (ā : Fin k → A) :
    ∀ (js : List (Fin k)) (i : ℕ), i + js.length = n →
      ∃ V, blockW sp s ā (1 + 3 * i) (tblAux c n js i) = V ++ [(mkTag sp s (1 + 3 * n) 0, pad sp ā (amin A))]
  | [], i, h => ⟨[], by simp at h; subst h; rfl⟩
  | j :: rest, i, h => by
    obtain ⟨V, hV⟩ := tblAux_last c n s ā rest (i + 1) (by simp at h; omega)
    refine ⟨itemW sp s (1 + 3 * i) ā (.tok .nProd (.loc (1 + 3 * n))) ++
      itemW sp s (1 + 3 * i + 1) ā (.tok .nDb (.loc (3 + 3 * i))) ++
      itemW sp s (1 + 3 * i + 1 + 1) ā (.units j c) ++ V, ?_⟩
    simp only [tblAux, blockW]
    rw [show 1 + 3 * i + 1 + 1 + 1 = 1 + 3 * (i + 1) by ring, hV]
    simp

theorem kindAt_tok {k : ℕ} {items : List (Item k)} {l : ℕ} {t : Tok} {g : Tgt}
    (h : items[l]? = some (.tok t g)) : kindAt items l = 0 := by
  simp [kindAt, h]

theorem kindAt_units {k : ℕ} {items : List (Item k)} {l : ℕ} {j : Fin k} {c : ℕ}
    (h : items[l]? = some (.units j c)) : kindAt items l = 2 + (c - 1) := by
  simp [kindAt, h]

theorem cl_db (N : ℕ) : cl (.db N) = some N :: List.replicate N none := rfl

/-- The body of a table block. -/
theorem goodL_tblBody (c : ℕ) (hc : 1 ≤ c) {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)}
    {items : List (Item k)} (hs : sp[s]? = some (.ch k ψ items)) (n : ℕ)
    (hconst : items[1 + 3 * n]? = some (.tok .nConst (.loc (1 + 3 * n)))) (ā : Fin k → A) :
    ∀ (js : List (Fin k)) (i : ℕ), i + js.length = n → items.drop (1 + 3 * i) = tblAux c n js i →
      GoodL sp (cl (blockE c js ā)) (blockW sp s ā (1 + 3 * i) (tblAux c n js i))
  | [], i, hn, hd => by
    simp at hn; subst hn
    have hit : items[1 + 3 * i]? = some (.tok .nConst (.loc (1 + 3 * i))) := by
      rw [← List.head?_drop, hd]; rfl
    simp only [tblAux, blockW, List.append_nil, itemW, blockE, List.foldr_nil]
    refine goodL_cons goodL_nil (by simp [cl]) ?_
    rw [tgtE_tok_loc hs hit, kindAt_tok hit]
    rfl
  | j :: rest, i, hn, hd => by
    have h0 : items[1 + 3 * i]? = some (.tok .nProd (.loc (1 + 3 * n))) := by
      rw [← List.head?_drop, hd]; rfl
    have h1 : items[2 + 3 * i]? = some (.tok .nDb (.loc (3 + 3 * i))) := by
      rw [← List.head?_drop, show 2 + 3 * i = 1 + 3 * i + 1 by ring, ← List.drop_drop, hd]; rfl
    have h2 : items[3 + 3 * i]? = some (.units j c) := by
      rw [← List.head?_drop, show 3 + 3 * i = 1 + 3 * i + 2 by ring, ← List.drop_drop, hd]; rfl
    have hd' : items.drop (1 + 3 * (i + 1)) = tblAux c n rest (i + 1) := by
      rw [show 1 + 3 * (i + 1) = 1 + 3 * i + 3 by ring, ← List.drop_drop, hd]; rfl
    have ih := goodL_tblBody c hc hs n hconst ā rest (i + 1) (by simp at hn; omega) hd'
    obtain ⟨V, hV⟩ := tblAux_last (sp := sp) c n s ā rest (i + 1) (by simp at hn; omega)
    obtain ⟨U, hU⟩ := itemW_units_last (sp := sp) (s := s) (l := 3 + 3 * i) ā j hc
    have hB : blockW sp s ā (1 + 3 * i) (tblAux c n (j :: rest) i) =
        (mkTag sp s (1 + 3 * i) 0, pad sp ā (amin A)) ::
          (((mkTag sp s (2 + 3 * i) 0, pad sp ā (amin A)) :: itemW sp s (3 + 3 * i) ā (.units j c)) ++
            blockW sp s ā (1 + 3 * (i + 1)) (tblAux c n rest (i + 1))) := by
      show itemW sp s (1 + 3 * i) ā _ ++ (itemW sp s (1 + 3 * i + 1) ā _ ++
        (itemW sp s (1 + 3 * i + 1 + 1) ā _ ++ blockW sp s ā (1 + 3 * i + 1 + 1 + 1) _)) = _
      rw [show 1 + 3 * i + 1 + 1 + 1 = 1 + 3 * (i + 1) by ring,
        show 1 + 3 * i + 1 + 1 = 3 + 3 * i by ring, show 1 + 3 * i + 1 = 2 + 3 * i by ring]
      rfl
    rw [hB]
    change GoodL sp (some ((etoks (.db (c + rank (ā j)))).length + (etoks (blockE c rest ā)).length) ::
      (cl (.db (c + rank (ā j))) ++ cl (blockE c rest ā))) _
    have hdb : GoodL sp (cl (.db (c + rank (ā j))))
        ((mkTag sp s (2 + 3 * i) 0, pad sp ā (amin A)) :: itemW sp s (3 + 3 * i) ā (.units j c)) := by
      rw [cl_db]
      refine goodL_cons (goodL_none (tgtE_units_all hs h2 ā) (length_itemW_units ā j c).symm)
        (by simp) ?_
      rw [tgtE_tok_loc hs h1, kindAt_units h2, Option.bind_some, ← length_itemW_units (sp := sp)
        (s := s) (l := 3 + 3 * i) ā j c]
      exact (getElem?_cons_end _ _ _ U hU).symm
    refine goodL_cons (goodL_append hdb ih) ?_ ?_
    · intro d hd
      simp only [Option.some.injEq] at hd
      rw [← hd, List.length_append, length_cl, length_cl]; omega
    · rw [tgtE_tok_loc hs h0, kindAt_tok hconst, Option.bind_some]
      have hlen : (etoks (.db (c + rank (ā j)))).length + (etoks (blockE c rest ā)).length =
          (((mkTag sp s (2 + 3 * i) 0, pad sp ā (amin A)) :: itemW sp s (3 + 3 * i) ā (.units j c)) ++
            blockW sp s ā (1 + 3 * (i + 1)) (tblAux c n rest (i + 1))).length := by
        rw [List.length_append, List.length_cons, length_itemW_units, ih.1, length_cl]
        simp [etoks]
      rw [hlen]
      symm
      apply getElem?_cons_end _ _ _ (((mkTag sp s (2 + 3 * i) 0, pad sp ā (amin A)) ::
        itemW sp s (3 + 3 * i) ā (.units j c)) ++ V)
      rw [hV]; simp


theorem goodL_fix {s : ℕ} (e : Expr) {rest : List (Seg L)}
    (h : sp.drop s = List.zipWith Seg.fx (etoks e) (cl e) ++ rest) :
    GoodL sp (cl e) (specW sp (A := A) s (List.zipWith Seg.fx (etoks e) (cl e))) := by
  have hZ : (List.zipWith (Seg.fx (L := L)) (etoks e) (cl e)).length = (cl e).length := by
    simp [length_cl]
  rw [specW_fx s _ (zipWith_fx _ _), hZ]
  refine ⟨by simp, fun i d hd => by have := cl_bound e i d hd; rw [length_cl]; exact this,
    fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  have hi' : i < (etoks e).length := by rw [← length_cl]; exact hi
  have hs : sp[s + i]? = some (.fx (etoks e)[i] (cl e)[i]) := by
    rw [← List.getElem?_drop, h, List.getElem?_append_left (by rw [hZ]; exact hi),
      List.getElem?_zipWith, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi]
  simp only [List.getElem_map, List.getElem_range]
  rw [tgtE_fx hs, List.getElem?_eq_getElem hi]
  cases hc : (cl e)[i] with
  | none => rfl
  | some d =>
    have hb := cl_bound e i d (by rw [List.getElem?_eq_getElem hi, hc])
    have hb' : i + d < (cl e).length := by rw [length_cl]; exact hb
    simp only [Option.bind_some, Option.join_some]
    rw [List.getElem?_map, List.getElem?_range hb']
    simp [Nat.add_assoc]

theorem goodL_spec (c : ℕ) (hc : 1 ≤ c) : ∀ (t : Tm L) (s : ℕ) (rest : List (Seg L)),
    sp.drop s = t.spec c ++ rest → GoodL sp (cl (t.inst A c)) (specW sp (A := A) s (t.spec c))
  | .fix e, s, rest, h => goodL_fix e h
  | .bin o a b, s, rest, h => by
    have h' := h; simp only [Tm.spec, List.cons_append] at h'
    have hs := head_drop (sp := sp) (s := s) h'
    have h1 : sp.drop (s + 1) = a.spec c ++ (b.spec c ++ rest) := by
      rw [drop_succ_of h', List.append_assoc]
    have h2 : sp.drop (s + 1 + (a.spec c).length) = b.spec c ++ rest := drop_add_of h1
    have iha := goodL_spec c hc a (s + 1) _ h1
    have ihb := goodL_spec c hc b (s + 1 + (a.spec c).length) rest h2
    obtain ⟨W', hW'⟩ := specW_last (sp := sp) (A := A) c b (s + 1 + (a.spec c).length)
    have hpos : 0 < (b.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c b)
    rw [Tm.spec, specW_cons, specW_append, Tm.inst, cl_mk]
    simp only [segW, List.singleton_append]
    refine goodL_cons (goodL_append iha ihb) ?_ ?_
    · intro d hd; simp only [Option.some.injEq] at hd
      rw [← hd, List.length_append, length_cl, length_cl]; omega
    · rw [tgtE_fx hs, Option.bind_some, Option.bind_some]
      have hlast : specW sp (A := A) (s + 1) (a.spec c) ++ specW sp (s + 1 + (a.spec c).length) (b.spec c) =
          (specW sp (s + 1) (a.spec c) ++ W') ++
            [(mkTag sp (s + 1 + (a.spec c).length + (b.spec c).length - 1) 0 0, canon sp)] := by
        rw [hW']; simp
      rw [getElem?_cons_end' _ _ _ _ _ hlast _ (by rw [iha.1, ihb.1, length_cl, length_cl])]
      congr 3; omega
  | .sel i j a, s, rest, h => by
    have h' := h; simp only [Tm.spec, List.cons_append] at h'
    have hs := head_drop (sp := sp) (s := s) h'
    have h1 : sp.drop (s + 1) = (numToks .selA i ++ numToks .selB j).map
        (fun t => (Seg.fx t none : Seg L)) ++ (a.spec c ++ rest) := by
      rw [drop_succ_of h', List.append_assoc]
    have h2 := drop_add_of h1
    rw [List.length_map] at h2
    have iha := goodL_spec c hc a _ rest h2
    obtain ⟨W', hW'⟩ := specW_last (sp := sp) (A := A) c a
      (s + 1 + (numToks .selA i ++ numToks .selB j).length)
    have hpos : 0 < (a.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c a)
    rw [Tm.spec, specW_cons, specW_append, List.length_map, Tm.inst]
    simp only [cl]
    have hbits := goodL_none (sp := sp) (tgtE_none_fx (A := A) _ h1)
      (n := (numToks .selA i).length + (numToks .selB j).length)
      (by rw [length_specW, specWord_fx_map]; simp)
    simp only [segW, List.singleton_append]
    refine goodL_cons (goodL_append hbits iha) ?_ ?_
    · intro d hd; simp only [Option.some.injEq] at hd
      rw [← hd, List.length_append, length_cl]; simp
    · rw [tgtE_fx hs, Option.bind_some, Option.bind_some]
      have hlast : specW sp (A := A) (s + 1) ((numToks .selA i ++ numToks .selB j).map
          (fun t => (Seg.fx t none : Seg L))) ++
          specW sp (s + 1 + (numToks .selA i ++ numToks .selB j).length) (a.spec c) =
          (specW sp (s + 1) ((numToks .selA i ++ numToks .selB j).map
            (fun t => (Seg.fx t none : Seg L))) ++ W') ++
            [(mkTag sp (s + 1 + (numToks .selA i ++ numToks .selB j).length + (a.spec c).length - 1) 0 0,
              canon sp)] := by
        rw [hW']; simp
      rw [getElem?_cons_end' _ _ _ _ _ hlast _
        (by rw [iha.1, hbits.1, length_cl, List.length_replicate])]
      simp only [List.length_append]
      congr 3; omega
  | .prj l a, s, rest, h => by
    have h' := h; simp only [Tm.spec, List.cons_append] at h'
    have hs := head_drop (sp := sp) (s := s) h'
    have h1 : sp.drop (s + 1) = (listToks .pval .pv l).map
        (fun t => (Seg.fx t none : Seg L)) ++ (a.spec c ++ rest) := by
      rw [drop_succ_of h', List.append_assoc]
    have h2 := drop_add_of h1
    rw [List.length_map] at h2
    have iha := goodL_spec c hc a _ rest h2
    obtain ⟨W', hW'⟩ := specW_last (sp := sp) (A := A) c a (s + 1 + (listToks .pval .pv l).length)
    have hpos : 0 < (a.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c a)
    rw [Tm.spec, specW_cons, specW_append, List.length_map, Tm.inst]
    simp only [cl]
    have hbits := goodL_none (sp := sp) (tgtE_none_fx (A := A) _ h1)
      (n := (listToks .pval .pv l).length)
      (by rw [length_specW, specWord_fx_map])
    simp only [segW, List.singleton_append]
    refine goodL_cons (goodL_append hbits iha) ?_ ?_
    · intro d hd; simp only [Option.some.injEq] at hd
      rw [← hd, List.length_append, length_cl]; simp
    · rw [tgtE_fx hs, Option.bind_some, Option.bind_some]
      have hlast : specW sp (A := A) (s + 1) ((listToks .pval .pv l).map
          (fun t => (Seg.fx t none : Seg L))) ++
          specW sp (s + 1 + (listToks .pval .pv l).length) (a.spec c) =
          (specW sp (s + 1) ((listToks .pval .pv l).map (fun t => (Seg.fx t none : Seg L))) ++ W') ++
            [(mkTag sp (s + 1 + (listToks .pval .pv l).length + (a.spec c).length - 1) 0 0,
              canon sp)] := by
        rw [hW']; simp
      rw [getElem?_cons_end' _ _ _ _ _ hlast _
        (by rw [iha.1, hbits.1, length_cl, List.length_replicate])]
      congr 3; omega
  | .tbl k ψ js term, s, rest, h => by
    have h' := h; simp only [Tm.spec, List.cons_append] at h'
    have hs := head_drop (sp := sp) (s := s) h'
    have h1 : sp.drop (s + 1) = term.spec c ++ rest := drop_succ_of h'
    have iht := goodL_spec c hc term (s + 1) rest h1
    obtain ⟨W', hW'⟩ := specW_last (sp := sp) (A := A) c term (s + 1)
    have hpos : 0 < (term.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c term)
    have h0 : (Item.tok .nUnion (.fix (term.spec c).length) :: tblAux c js.length js 0)[0]? =
        some (.tok .nUnion (.fix (term.spec c).length)) := rfl
    have hconst : (Item.tok .nUnion (.fix (term.spec c).length) :: tblAux c js.length js 0)[1 + 3 * js.length]? =
        some (.tok .nConst (.loc (1 + 3 * js.length))) := by
      conv_lhs => rw [show 1 + 3 * js.length = 3 * js.length + 1 by ring, List.getElem?_cons_succ]
      exact tblAux_getElem_last c js.length js 0
    rw [Tm.spec, specW_cons, Tm.inst, tblE]
    simp only [segW]
    have : ∀ l : List (Fin k → A), GoodL sp
        (cl (l.foldr (fun ā acc => .union (blockE c js ā) acc) (term.inst A c)))
        (l.flatMap (fun ā => blockW sp s ā 0 (Item.tok .nUnion (.fix (term.spec c).length) :: tblAux c js.length js 0)) ++ specW sp (s + 1) (term.spec c)) := by
      intro l
      induction l with
      | nil => exact iht
      | cons ā l ih =>
        have hbody := goodL_tblBody c hc hs js.length hconst ā js 0 (by simp) rfl
        simp only [Nat.mul_zero, Nat.add_zero] at hbody
        rw [List.foldr_cons, cl_union, List.flatMap_cons, blockW_cons, itemW_tok, Nat.zero_add]
        simp only [List.singleton_append, List.cons_append, List.append_assoc, List.nil_append]
        refine goodL_cons (goodL_append hbody ih) ?_ ?_
        · intro d hd; simp only [Option.some.injEq] at hd
          rw [← hd, List.length_append, length_cl, length_cl]; omega
        · rw [tgtE_tok_fix hs h0, Option.bind_some]
          have hlast : blockW sp s ā 1 (tblAux c js.length js 0) ++
              (l.flatMap (fun ā => blockW sp s ā 0 (Item.tok .nUnion (.fix (term.spec c).length) ::
                tblAux c js.length js 0)) ++ specW sp (s + 1) (term.spec c)) =
              (blockW sp s ā 1 (tblAux c js.length js 0) ++
                (l.flatMap (fun ā => blockW sp s ā 0 (Item.tok .nUnion (.fix (term.spec c).length) ::
                tblAux c js.length js 0)) ++ W')) ++
                [(mkTag sp (s + 1 + (term.spec c).length - 1) 0 0, canon sp)] := by
            rw [hW']; simp
          rw [getElem?_cons_end' _ _ _ _ _ hlast _ (by rw [hbody.1, ih.1, length_cl, length_cl])]
          congr 3; omega
    exact this _
  | .pc term, s, rest, h => by
    have h' := h; simp only [Tm.spec, List.cons_append] at h'
    have hs := head_drop (sp := sp) (s := s) h'
    have h1 : sp.drop (s + 1) = term.spec c ++ rest := drop_succ_of h'
    have iht := goodL_spec c hc term (s + 1) rest h1
    obtain ⟨W', hW'⟩ := specW_last (sp := sp) (A := A) c term (s + 1)
    have hpos : 0 < (term.spec c).length := List.length_pos_iff.mpr (spec_ne_nil c term)
    have h0 : ([.tok .nProd (.fix (term.spec c).length), .tok .nDb (.loc 2), .units 0 c] :
        List (Item 1))[0]? = some (.tok .nProd (.fix (term.spec c).length)) := rfl
    have h1' : ([.tok .nProd (.fix (term.spec c).length), .tok .nDb (.loc 2), .units 0 c] :
        List (Item 1))[1]? = some (.tok .nDb (.loc 2)) := rfl
    have h2 : ([.tok .nProd (.fix (term.spec c).length), .tok .nDb (.loc 2), .units 0 c] :
        List (Item 1))[2]? = some (.units 0 c) := rfl
    rw [Tm.spec, specW_cons, Tm.inst, pcChain]
    simp only [segW]
    have : ∀ l : List (Fin 1 → A), GoodL sp
        (cl (l.foldr (fun ā acc => .prod (.db (c + rank (ā 0))) acc) (term.inst A c)))
        (l.flatMap (fun ā => blockW sp s ā 0 ([.tok .nProd (.fix (term.spec c).length), .tok .nDb (.loc 2), .units 0 c] : List (Item 1))) ++ specW sp (s + 1) (term.spec c)) := by
      intro l
      induction l with
      | nil => exact iht
      | cons ā l ih =>
        obtain ⟨U, hU⟩ := itemW_units_last (sp := sp) (s := s) (l := 2) ā 0 hc
        have hdb : GoodL sp (cl (.db (c + rank (ā 0))))
            ((mkTag sp s 1 0, pad sp ā (amin A)) :: itemW sp s 2 ā (.units 0 c)) := by
          rw [cl_db]
          refine goodL_cons (goodL_none (tgtE_units_all hs h2 ā) (length_itemW_units ā 0 c).symm)
            (by simp) ?_
          rw [tgtE_tok_loc hs h1', kindAt_units h2, Option.bind_some, ← length_itemW_units (sp := sp)
            (s := s) (l := 2) ā 0 c]
          exact (getElem?_cons_end _ _ _ U hU).symm
        rw [List.foldr_cons, cl_prod, List.flatMap_cons, blockW_cons, itemW_tok, blockW_cons, itemW_tok,
          blockW_cons, show blockW sp s ā (0 + 1 + 1 + 1) ([] : List (Item 1)) = [] from rfl,
          show (0 + 1 + 1 : ℕ) = 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl]
        simp only [List.singleton_append, List.append_nil, List.cons_append, List.append_assoc,
          List.nil_append]
        refine goodL_cons (goodL_append hdb ih) ?_ ?_
        · intro d hd; simp only [Option.some.injEq] at hd
          rw [← hd, List.length_append, length_cl, length_cl]; omega
        · rw [tgtE_tok_fix hs h0, Option.bind_some]
          have hlast : ((mkTag sp s 1 0, pad sp ā (amin A)) :: itemW sp s 2 ā (.units 0 c)) ++
              (l.flatMap (fun ā => blockW sp s ā 0 ([.tok .nProd (.fix (term.spec c).length),
                .tok .nDb (.loc 2), .units 0 c] : List (Item 1))) ++ specW sp (s + 1) (term.spec c)) =
              (((mkTag sp s 1 0, pad sp ā (amin A)) :: itemW sp s 2 ā (.units 0 c)) ++
                (l.flatMap (fun ā => blockW sp s ā 0 ([.tok .nProd (.fix (term.spec c).length),
                .tok .nDb (.loc 2), .units 0 c] : List (Item 1))) ++ W')) ++
                [(mkTag sp (s + 1 + (term.spec c).length - 1) 0 0, canon sp)] := by
            rw [hW']; simp
          have hfin := getElem?_cons_end' (mkTag sp s 0 0, pad sp ā (amin A)) _ _ _ _ hlast _
            (by rw [hdb.1, ih.1, length_cl, length_cl])
          rw [List.cons_append] at hfin
          rw [hfin]
          congr 3; omega
    exact this _

end Proof
