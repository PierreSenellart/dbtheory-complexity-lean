import Proof.Word
import Proof.Constr

/-!
# The enumeration of the interpreted universe
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity
open Spec (Tok)

variable {L : FirstOrder.Language.{0, 0}} (sp : List (Seg L))
variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- A block tuple, padded; the last coordinate is `b`. -/
noncomputable def pad {k : ℕ} (ā : Fin k → A) (b : A) : Fin (dimOf sp) → A := fun i =>
  if h : i.val < k then ā ⟨i.val, h⟩ else if i.val = Kb sp then b else amin A

/-- The elements of an item. -/
noncomputable def itemW (s l : ℕ) {k : ℕ} (ā : Fin k → A) : Item k → List (El sp A)
  | .tok _ _ => [(mkTag sp s l 0, pad sp ā (amin A))]
  | .units j c => ((sortedA A).filter (· < ā j)).map (fun b => (mkTag sp s l 1, pad sp ā b)) ++
      (List.range c).map (fun i => (mkTag sp s l (2 + i), pad sp ā (amin A)))

/-- The elements of a block, items numbered from `l`. -/
noncomputable def blockW (s : ℕ) {k : ℕ} (ā : Fin k → A) : ℕ → List (Item k) → List (El sp A)
  | _, [] => []
  | l, it :: rest => itemW sp s l ā it ++ blockW s ā (l + 1) rest

/-- The elements of a segment. -/
noncomputable def segW (s : ℕ) : Seg L → List (El sp A)
  | .fx _ _ => [(mkTag sp s 0 0, canon sp)]
  | .ch _ ψ items => (tuplesF (A := A) ψ).flatMap fun ā => blockW sp s ā 0 items

/-- The elements of a list of segments, numbered from `s`. -/
noncomputable def specW : ℕ → List (Seg L) → List (El sp A)
  | _, [] => []
  | s, seg :: rest => segW sp s seg ++ specW (s + 1) rest

/-- The letters of an item. -/
def itemWord {k : ℕ} (ā : Fin k → A) : Item k → List Tok
  | .tok t _ => [t]
  | .units j c => List.replicate (rank (ā j) + c) .unit

/-- The letters of a segment. -/
noncomputable def segWord : Seg L → List Tok
  | .fx t _ => [t]
  | .ch _ ψ items => (tuplesF (A := A) ψ).flatMap fun ā => items.flatMap (itemWord ā)

/-- The word of a specification. -/
noncomputable def specWord (A : Type) [L.Structure A] [LinearOrder A] [Fintype A]
    (segs : List (Seg L)) : List Tok :=
  segs.flatMap (segWord (A := A))

theorem specW_append (s : ℕ) (l₁ l₂ : List (Seg L)) :
    specW sp (A := A) s (l₁ ++ l₂) = specW sp s l₁ ++ specW sp (s + l₁.length) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [specW]
  | cons seg rest ih =>
    simp only [List.cons_append, specW, ih, List.append_assoc, List.length_cons]
    congr 3; omega

/-! ## Basic facts about tags and padding -/

variable {sp}

theorem mkTag_eta (τ : Tag sp) : mkTag sp τ.1.val τ.2.1.val τ.2.2.val = τ := by
  simp [mkTag, Fin.ofNat_val_eq_self]

theorem ofNat_lt_k {k : ℕ} (hk : k ≤ Kb sp) (i : Fin k) :
    ((Fin.ofNat (dimOf sp) i.val : Fin (dimOf sp)) : ℕ) = i.val := by
  simp only [Fin.val_ofNat, dimOf]; exact Nat.mod_eq_of_lt (by omega)

theorem pad_ofNat {k : ℕ} (hk : k ≤ Kb sp) (ā : Fin k → A) (b : A) (i : Fin k) :
    pad sp ā b (Fin.ofNat _ i.val) = ā i := by
  simp only [pad, ofNat_lt_k hk i, i.2, ↓reduceDIte]

theorem pad_mid {k : ℕ} (ā : Fin k → A) (b : A) (i : Fin (dimOf sp)) (h1 : k ≤ i.val) (h2 : i.val < Kb sp) :
    pad sp ā b i = amin A := by
  simp only [pad]; rw [dif_neg (by omega), if_neg (by omega)]

theorem pad_last {k : ℕ} (hk : k ≤ Kb sp) (ā : Fin k → A) (b : A) : pad sp ā b (lastI sp) = b := by
  simp only [pad, lastI, Fin.val_last]; rw [dif_neg (by omega)]; simp

theorem pad_val_lt {k : ℕ} (ā : Fin k → A) (b : A) (i : Fin (dimOf sp)) (h : i.val < k) :
    pad sp ā b i = ā ⟨i.val, h⟩ := by
  simp only [pad, dif_pos h]

theorem pad_val_ge {k : ℕ} (ā : Fin k → A) (b : A) (i : Fin (dimOf sp)) (h : k ≤ i.val)
    (h' : i.val ≠ Kb sp) : pad sp ā b i = amin A := by
  simp only [pad, dif_neg (show ¬ i.val < k by omega), if_neg h']

theorem pad_tup_indep {k : ℕ} (ā : Fin k → A) (b b' : A) :
    (fun i => pad sp ā b (tupI sp i)) = (fun i => pad sp ā b' (tupI sp i)) := by
  funext i
  have hi : (tupI sp i).val = i.val := rfl
  by_cases h : i.val < k
  · rw [pad_val_lt _ _ _ (hi ▸ h), pad_val_lt _ _ _ (hi ▸ h)]
  · have := i.2
    rw [pad_val_ge _ _ _ (by omega) (by omega), pad_val_ge _ _ _ (by omega) (by omega)]

theorem pad_lex {k : ℕ} (hk : k ≤ Kb sp) {ā ā' : Fin k → A} (h : LexLt ā ā') (b b' : A) :
    LexLt (fun i => pad sp ā b (tupI sp i)) (fun i => pad sp ā' b' (tupI sp i)) := by
  obtain ⟨i, hi, hlt⟩ := h
  by_cases hik : i.val < Kb sp
  · refine ⟨⟨i.val, hik⟩, fun j hj => ?_, ?_⟩
    · have hj' : j.val < k := by
        have : j.val < i.val := hj
        omega
      show pad sp ā b (tupI sp j) = pad sp ā' b' (tupI sp j)
      rw [pad_val_lt _ _ _ (show (tupI sp j).val < k from hj'),
        pad_val_lt _ _ _ (show (tupI sp j).val < k from hj')]
      exact hi ⟨j.val, hj'⟩ hj
    · show pad sp ā b (tupI sp ⟨i.val, hik⟩) < pad sp ā' b' (tupI sp ⟨i.val, hik⟩)
      rw [pad_val_lt _ _ _ (show (tupI sp ⟨i.val, hik⟩).val < k from i.2),
        pad_val_lt _ _ _ (show (tupI sp ⟨i.val, hik⟩).val < k from i.2)]
      exact hlt
  · exfalso
    exact hik (lt_of_lt_of_le i.2 hk)

theorem canon_eq_pad (k : ℕ) (ā : Fin 0 → A) : canon sp = pad sp ā (amin A) := by
  funext i; simp only [canon, pad]; split_ifs <;> first | rfl | omega

/-! ## The word -/

theorem getElem?_of_drop {segs : List (Seg L)} {s : ℕ} (h : sp.drop s = segs) (i : ℕ) :
    sp[s + i]? = segs[i]? := by
  rw [← h, List.getElem?_drop]

theorem tokOf_itemW {s : ℕ} {k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) (hseg : Seg.ch k ψ items ∈ sp) (ā : Fin k → A) (l : ℕ)
    (it : Item k) (hit : items[l]? = some it) :
    (itemW sp s l ā it).map (fun u => tokOf sp u.1) = itemWord ā it := by
  have hsl : s < sp.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hs; simp at hs
  have hl : l < NL sp := by
    have := nItems_lt hseg
    have : l < items.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hit; simp at hit
    simp only [Seg.nItems] at *; omega
  have hC := sumC_le hseg
  cases it with
  | tok t g =>
    have hv := mkTag_val (sp := sp) hsl hl (κ := 0) (by omega)
    simp [itemW, itemWord, tokOf, hv.1, hv.2.1, hs, hit]
  | units j c =>
    have hc : c ≤ Seg.sumC (Seg.ch k ψ items) := by
      simp only [Seg.sumC]
      apply List.le_sum_of_mem
      exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hit, rfl⟩
    simp only [itemW, itemWord, List.map_append, List.map_map]
    rw [List.replicate_add]
    congr 1
    · rw [← length_filter_sortedA' ā j]
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, fun t ht => ?_⟩
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ht
      have hv := mkTag_val (sp := sp) hsl hl (κ := 1) (by omega)
      simp [tokOf, hv.1, hv.2.1, hs, hit]
    · apply List.eq_replicate_iff.mpr
      refine ⟨by simp, fun t ht => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      have hi' := List.mem_range.mp hi
      have hv := mkTag_val (sp := sp) hsl hl (κ := 2 + i) (by omega)
      simp [tokOf, hv.1, hv.2.1, hs, hit]
where
  length_filter_sortedA' {k : ℕ} (ā : Fin k → A) (j : Fin k) :
      ((sortedA A).filter (· < ā j)).length = rank (ā j) := rfl


theorem seg_mem_of_getElem? {s : ℕ} {seg : Seg L} (h : sp[s]? = some seg) : seg ∈ sp :=
  List.mem_of_getElem? h

theorem lt_length_of_getElem? {α : Type} {l : List α} {s : ℕ} {a : α} (h : l[s]? = some a) :
    s < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; simp at h

theorem map_tok_blockW {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) (ā : Fin k → A) :
    ∀ (rest : List (Item k)) (l0 : ℕ), items.drop l0 = rest →
      (blockW sp s ā l0 rest).map (fun u => tokOf sp u.1) = rest.flatMap (itemWord ā)
  | [], _, _ => rfl
  | it :: rest, l0, h => by
    have h1 : items[l0]? = some it := by
      rw [← List.head?_drop, h]; rfl
    have h2 : items.drop (l0 + 1) = rest := by
      rw [← List.drop_drop, h]; rfl
    simp only [blockW, List.map_append, List.flatMap_cons]
    rw [tokOf_itemW hs (seg_mem_of_getElem? hs) ā l0 it h1, map_tok_blockW hs ā rest (l0 + 1) h2]

theorem map_tok_segW {s : ℕ} {seg : Seg L} (hs : sp[s]? = some seg) :
    (segW sp (A := A) s seg).map (fun u => tokOf sp u.1) = segWord (A := A) seg := by
  cases seg with
  | fx t g =>
    have hv := mkTag_val (sp := sp) (lt_length_of_getElem? hs) (l := 0) (κ := 0) (by simp [NL])
      (by simp [NK])
    simp [segW, segWord, tokOf, hv.1, hs]
  | ch k ψ items =>
    simp only [segW, segWord, List.map_flatMap]
    congr 1; funext ā
    exact map_tok_blockW hs ā items 0 rfl

theorem map_tok_specW : ∀ (s : ℕ) (segs : List (Seg L)), sp.drop s = segs →
    (specW sp (A := A) s segs).map (fun u => tokOf sp u.1) = specWord A segs
  | _, [], _ => rfl
  | s, seg :: rest, h => by
    have h1 : sp[s]? = some seg := by rw [← List.head?_drop, h]; rfl
    have h2 : sp.drop (s + 1) = rest := by rw [← List.drop_drop, h]; rfl
    simp only [specW, List.map_append, specWord, List.flatMap_cons]
    rw [map_tok_segW h1, map_tok_specW (s + 1) rest h2]
    rfl

/-! ## Elements are in the domain -/

theorem domP_itemW {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) {ā : Fin k → A} (hā : ψ.Realize ā) {l : ℕ} {it : Item k}
    (hit : items[l]? = some it) : ∀ u ∈ itemW sp s l ā it, DomP sp u := by
  have hseg := seg_mem_of_getElem? hs
  have hk : k ≤ Kb sp := kOf_le hseg
  have hsl := lt_length_of_getElem? hs
  have hl : l < NL sp := by
    have := nItems_lt hseg; have := lt_length_of_getElem? hit
    simp only [Seg.nItems] at *; omega
  have hC := sumC_le hseg
  have hψ : ∀ b : A, ψ.Realize (fun i : Fin k => pad sp ā b (Fin.ofNat _ i.val)) := by
    intro b; simp only [pad_ofNat hk]; exact hā
  have hmid : ∀ b : A, ∀ i : Fin (dimOf sp), k ≤ i.val → i.val < Kb sp → pad sp ā b i = amin A :=
    fun b i h1 h2 => pad_val_ge _ _ _ h1 (by omega)
  intro u hu
  cases it with
  | tok t g =>
    simp only [itemW, List.mem_singleton] at hu
    subst hu
    have hv := mkTag_val (sp := sp) hsl hl (κ := 0) (by omega)
    simp only [DomP, hv.1, hv.2.1, hv.2.2, hs, hit]
    refine ⟨hψ _, hmid _, ?_⟩
    simp [pad_last hk]
  | units j c =>
    have hc : c ≤ Seg.sumC (Seg.ch k ψ items) := by
      simp only [Seg.sumC]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.mem_of_getElem? hit, rfl⟩)
    simp only [itemW, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_range] at hu
    rcases hu with ⟨b, ⟨-, hb⟩, rfl⟩ | ⟨i, hi, rfl⟩
    · have hv := mkTag_val (sp := sp) hsl hl (κ := 1) (by omega)
      simp only [DomP, hv.1, hv.2.1, hv.2.2, hs, hit]
      refine ⟨hψ _, hmid _, Or.inl ⟨trivial, ?_⟩⟩
      rw [pad_last hk, pad_ofNat hk]; exact hb
    · have hv := mkTag_val (sp := sp) hsl hl (κ := 2 + i) (by omega)
      simp only [DomP, hv.1, hv.2.1, hv.2.2, hs, hit]
      exact ⟨hψ _, hmid _, Or.inr ⟨by omega, by omega, pad_last hk _ _⟩⟩

theorem domP_blockW {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) {ā : Fin k → A} (hā : ψ.Realize ā) :
    ∀ (rest : List (Item k)) (l0 : ℕ), items.drop l0 = rest → ∀ u ∈ blockW sp s ā l0 rest, DomP sp u
  | [], _, _ => by simp [blockW]
  | it :: rest, l0, h => by
    have h1 : items[l0]? = some it := by rw [← List.head?_drop, h]; rfl
    have h2 : items.drop (l0 + 1) = rest := by rw [← List.drop_drop, h]; rfl
    intro u hu
    simp only [blockW, List.mem_append] at hu
    rcases hu with hu | hu
    · exact domP_itemW hs hā h1 u hu
    · exact domP_blockW hs hā rest (l0 + 1) h2 u hu

theorem domP_segW {s : ℕ} {seg : Seg L} (hs : sp[s]? = some seg) :
    ∀ u ∈ segW sp (A := A) s seg, DomP sp u := by
  cases seg with
  | fx t g =>
    intro u hu
    simp only [segW, List.mem_singleton] at hu
    subst hu
    have hv := mkTag_val (sp := sp) (lt_length_of_getElem? hs) (l := 0) (κ := 0) (by simp [NL])
      (by simp [NK])
    simp only [DomP, hv.1, hv.2.1, hv.2.2, hs]
    simp [canon]
  | ch k ψ items =>
    intro u hu
    simp only [segW, List.mem_flatMap] at hu
    obtain ⟨ā, hā, hu⟩ := hu
    exact domP_blockW hs ((mem_tuplesF ψ ā).mp hā) items 0 rfl u hu

theorem domP_specW : ∀ (s : ℕ) (segs : List (Seg L)), sp.drop s = segs →
    ∀ u ∈ specW sp (A := A) s segs, DomP sp u
  | _, [], _ => by simp [specW]
  | s, seg :: rest, h => by
    have h1 : sp[s]? = some seg := by rw [← List.head?_drop, h]; rfl
    have h2 : sp.drop (s + 1) = rest := by rw [← List.drop_drop, h]; rfl
    intro u hu
    simp only [specW, List.mem_append] at hu
    rcases hu with hu | hu
    · exact domP_segW h1 u hu
    · exact domP_specW (s + 1) rest h2 u hu

end Proof
