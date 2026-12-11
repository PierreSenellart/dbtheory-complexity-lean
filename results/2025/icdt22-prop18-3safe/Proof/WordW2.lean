import Proof.WordW

/-!
# The enumeration is complete and sorted
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity
open Spec (Tok)

variable {L : FirstOrder.Language.{0, 0}} {sp : List (Seg L)}
variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-! ## Completeness -/

theorem mem_specW_of_seg : ∀ (s : ℕ) (segs : List (Seg L)), sp.drop s = segs →
    ∀ (i : ℕ) (hi : i < segs.length), ∀ u ∈ segW sp (A := A) (s + i) segs[i], u ∈ specW sp s segs
  | _, [], _, i, hi => by simp at hi
  | s, seg :: rest, h, i, hi => by
    have h2 : sp.drop (s + 1) = rest := by rw [← List.drop_drop, h]; rfl
    intro u hu
    simp only [specW, List.mem_append]
    cases i with
    | zero => exact Or.inl hu
    | succ i =>
      right
      apply mem_specW_of_seg (s + 1) rest h2 i (by simpa using hi)
      simpa [show s + (i + 1) = s + 1 + i by omega] using hu

theorem mem_blockW_of_item {s k : ℕ} (ā : Fin k → A) : ∀ (rest : List (Item k)) (l0 : ℕ)
    (i : ℕ) (hi : i < rest.length), ∀ u ∈ itemW sp s (l0 + i) ā rest[i], u ∈ blockW sp s ā l0 rest
  | [], _, i, hi => by simp at hi
  | it :: rest, l0, i, hi => by
    intro u hu
    simp only [blockW, List.mem_append]
    cases i with
    | zero => exact Or.inl hu
    | succ i =>
      right
      apply mem_blockW_of_item ā rest (l0 + 1) i (by simpa using hi)
      simpa [show l0 + (i + 1) = l0 + 1 + i by omega] using hu

theorem eq_pad {k : ℕ} (hk : k ≤ Kb sp) (x : Fin (dimOf sp) → A)
    (hmid : ∀ i : Fin (dimOf sp), k ≤ i.val → i.val < Kb sp → x i = amin A) :
    x = pad sp (fun i : Fin k => x (Fin.ofNat _ i.val)) (x (lastI sp)) := by
  funext i
  by_cases h1 : i.val < k
  · rw [pad_val_lt _ _ _ h1]
    congr 1
    exact (Fin.ofNat_val_eq_self i).symm
  · by_cases h2 : i.val = Kb sp
    · have : i = lastI sp := Fin.ext (by simp [lastI, h2])
      subst this
      rw [pad_last hk]
    · have := i.2
      rw [pad_val_ge _ _ _ (by omega) h2]
      exact hmid i (by omega) (by simp only [dimOf] at this; omega)

theorem tag_eq_mkTag (τ : Tag sp) {l κ : ℕ} (h1 : τ.2.1.val = l) (h2 : τ.2.2.val = κ) :
    τ = mkTag sp τ.1.val l κ := by
  rw [← h1, ← h2, mkTag_eta]

theorem mem_specW_of_domP (u : El sp A) (hu : DomP sp u) : u ∈ specW sp 0 sp := by
  rcases u with ⟨τ, x⟩
  have hτ := mkTag_eta τ
  unfold DomP at hu
  dsimp only at hu
  cases hs : sp[τ.1.val]? with
  | none => rw [hs] at hu; exact hu.elim
  | some seg =>
    rw [hs] at hu
    have hsl := lt_length_of_getElem? hs
    have hseg : sp[τ.1.val] = seg := by
      rw [List.getElem?_eq_getElem hsl] at hs; exact Option.some.inj hs
    apply mem_specW_of_seg 0 sp rfl τ.1.val hsl
    rw [zero_add, hseg]
    cases seg with
    | fx t g =>
      obtain ⟨h1, h2, h3⟩ := hu
      simp only [segW, List.mem_singleton, Prod.mk.injEq]
      exact ⟨tag_eq_mkTag τ h1 h2, funext h3⟩
    | ch k ψ items =>
      obtain ⟨hψ, hmid, hit⟩ := hu
      have hk : k ≤ Kb sp := kOf_le (seg_mem_of_getElem? hs)
      set ā : Fin k → A := fun i => x (Fin.ofNat _ i.val) with hā
      have hx := eq_pad hk x hmid
      simp only [segW, List.mem_flatMap]
      refine ⟨ā, (mem_tuplesF ψ ā).mpr hψ, ?_⟩
      cases hi : items[τ.2.1.val]? with
      | none => rw [hi] at hit; exact hit.elim
      | some it =>
        rw [hi] at hit
        have hil := lt_length_of_getElem? hi
        have hitem : items[τ.2.1.val] = it := by
          rw [List.getElem?_eq_getElem hil] at hi; exact Option.some.inj hi
        apply mem_blockW_of_item ā items 0 τ.2.1.val hil
        rw [zero_add, hitem]
        cases it with
        | tok t g =>
          obtain ⟨h1, h2⟩ := hit
          simp only [itemW, List.mem_singleton, Prod.mk.injEq]
          refine ⟨tag_eq_mkTag τ rfl h1, ?_⟩
          rw [hx]; congr 1
        | units j c =>
          simp only [itemW, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
            List.mem_range, Prod.mk.injEq]
          rcases hit with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · left
            refine ⟨x (lastI sp), ⟨mem_sortedA _, ?_⟩, (tag_eq_mkTag τ rfl h1).symm, hx.symm⟩
            simpa [ā, pad_ofNat hk] using h2
          · right
            refine ⟨τ.2.2.val - 2, by omega, (tag_eq_mkTag τ rfl (by omega)).symm, ?_⟩
            rw [hx]; congr 1
            exact h3.symm

/-! ## Sortedness -/

theorem segIdx_segW {s : ℕ} (hs : s < sp.length) (seg : Seg L) :
    ∀ u ∈ segW sp (A := A) s seg, u.1.1.val = s := by
  have hv : ∀ l κ, (mkTag sp s l κ).1.val = s := by
    intro l κ; simp only [mkTag, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by simp [NS]; omega)
  intro u hu
  cases seg with
  | fx t g => simp only [segW, List.mem_singleton] at hu; subst hu; exact hv _ _
  | ch k ψ items =>
    simp only [segW, List.mem_flatMap] at hu
    obtain ⟨ā, -, hu⟩ := hu
    have : ∀ (rest : List (Item k)) l0, ∀ u ∈ blockW sp s ā l0 rest, u.1.1.val = s := by
      intro rest
      induction rest with
      | nil => simp [blockW]
      | cons it rest ih =>
        intro l0 u hu
        simp only [blockW, List.mem_append] at hu
        rcases hu with hu | hu
        · cases it with
          | tok t g => simp only [itemW, List.mem_singleton] at hu; subst hu; exact hv _ _
          | units j c =>
            simp only [itemW, List.mem_append, List.mem_map] at hu
            rcases hu with ⟨b, -, rfl⟩ | ⟨i, -, rfl⟩ <;> exact hv _ _
        · exact ih _ u hu
    exact this items 0 u hu

theorem segIdx_specW : ∀ (s : ℕ) (segs : List (Seg L)), sp.drop s = segs →
    ∀ u ∈ specW sp (A := A) s segs, s ≤ u.1.1.val
  | _, [], _ => by simp [specW]
  | s, seg :: rest, h => by
    have h1 : sp[s]? = some seg := by rw [← List.head?_drop, h]; rfl
    have h2 : sp.drop (s + 1) = rest := by rw [← List.drop_drop, h]; rfl
    intro u hu
    simp only [specW, List.mem_append] at hu
    rcases hu with hu | hu
    · exact (segIdx_segW (lt_length_of_getElem? h1) seg u hu).ge
    · have := segIdx_specW (s + 1) rest h2 u hu; omega

/-- Elements of a block: tag `(s, l, κ)` and padded tuple. -/
theorem shape_itemW {s l k : ℕ} (ā : Fin k → A) (it : Item k) :
    ∀ u ∈ itemW sp s l ā it, ∃ κ b, u = (mkTag sp s l κ, pad sp ā b) := by
  intro u hu
  cases it with
  | tok t g => simp only [itemW, List.mem_singleton] at hu; exact ⟨0, _, hu⟩
  | units j c =>
    simp only [itemW, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨b, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact ⟨1, b, rfl⟩
    · exact ⟨2 + i, _, rfl⟩

theorem shape_blockW {s k : ℕ} (ā : Fin k → A) : ∀ (rest : List (Item k)) (l0 : ℕ),
    ∀ u ∈ blockW sp s ā l0 rest, ∃ l κ b, l0 ≤ l ∧ l < l0 + rest.length ∧ u = (mkTag sp s l κ, pad sp ā b)
  | [], _ => by simp [blockW]
  | it :: rest, l0 => by
    intro u hu
    simp only [blockW, List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨κ, b, rfl⟩ := shape_itemW ā it u hu
      exact ⟨l0, κ, b, le_refl _, by simp, rfl⟩
    · obtain ⟨l, κ, b, h1, h2, rfl⟩ := shape_blockW ā rest (l0 + 1) u hu
      exact ⟨l, κ, b, by omega, by simp; omega, rfl⟩

theorem mkTag_fst {s l κ : ℕ} (hs : s < sp.length) : (mkTag sp s l κ).1.val = s := by
  simp only [mkTag, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by simp [NS]; omega)

theorem mkTag_snd {s l κ : ℕ} (hl : l < NL sp) : (mkTag sp s l κ).2.1.val = l := by
  simp only [mkTag, Fin.val_ofNat]; exact Nat.mod_eq_of_lt hl

theorem keyLt_loc {s k l l' κ κ' : ℕ} (hs : s < sp.length) (ā : Fin k → A)
    (b b' : A) (hl : l < NL sp) (hl' : l' < NL sp) (h : l < l') :
    KeyLt sp ((mkTag sp s l κ, pad sp ā b) : El sp A) (mkTag sp s l' κ', pad sp ā b') := by
  right
  refine ⟨by rw [mkTag_fst hs, mkTag_fst hs], Or.inr ⟨pad_tup_indep ā b b', ?_⟩⟩
  rw [mkTag_snd hl, mkTag_snd hl']
  exact Or.inl h

theorem keyLt_same_block {s k l l' κ κ' : ℕ} (hs : s < sp.length) (hk : k ≤ Kb sp) (ā : Fin k → A)
    (b b' : A) (hl : l < NL sp) (hl' : l' < NL sp) (hκ : κ < NK sp) (hκ' : κ' < NK sp)
    (h : l < l' ∨ (l = l' ∧ SlotLt (if κ = 1 then Sum.inl b else Sum.inr κ)
      (if κ' = 1 then Sum.inl b' else Sum.inr κ'))) :
    KeyLt sp ((mkTag sp s l κ, pad sp ā b) : El sp A) (mkTag sp s l' κ', pad sp ā b') := by
  have hv := mkTag_val (sp := sp) hs hl hκ
  have hv' := mkTag_val (sp := sp) hs hl' hκ'
  right
  refine ⟨by rw [hv.1, hv'.1], Or.inr ⟨pad_tup_indep ā b b', ?_⟩⟩
  rw [hv.2.1, hv'.2.1]
  rcases h with h | ⟨rfl, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨rfl, ?_⟩
    simp only [slotV, hv.2.2, hv'.2.2]
    split_ifs at h ⊢ with h1 h2 h2
    · rw [pad_last hk, pad_last hk]; exact h
    · exact h
    · exact h
    · exact h

theorem pairwise_itemW {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) (ā : Fin k → A) {l : ℕ} {it : Item k}
    (hit : items[l]? = some it) : (itemW sp s l ā it).Pairwise (KeyLt sp) := by
  have hseg := seg_mem_of_getElem? hs
  have hk : k ≤ Kb sp := kOf_le hseg
  have hsl := lt_length_of_getElem? hs
  have hl : l < NL sp := by
    have := nItems_lt hseg; have := lt_length_of_getElem? hit
    simp only [Seg.nItems] at *; omega
  have hC := sumC_le hseg
  cases it with
  | tok t g => simp [itemW]
  | units j c =>
    have hc : c ≤ Seg.sumC (Seg.ch k ψ items) := by
      simp only [Seg.sumC]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.mem_of_getElem? hit, rfl⟩)
    simp only [itemW]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (sortedA_lt.filter _).imp fun {b b'} hbb => ?_
      exact keyLt_same_block hsl hk ā b b' hl hl (by omega) (by omega) (Or.inr ⟨rfl, by simpa [SlotLt]⟩)
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_range).imp_of_mem fun {i i'} hi hi' hii => ?_
      have := List.mem_range.mp hi; have := List.mem_range.mp hi' 
      exact keyLt_same_block hsl hk ā _ _ hl hl (by omega) (by omega)
        (Or.inr ⟨rfl, by simp only [show 2 + i ≠ 1 by omega, show 2 + i' ≠ 1 by omega, if_false, SlotLt]; omega⟩)
    · intro u hu v hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      have hi' := List.mem_range.mp hi
      exact keyLt_same_block hsl hk ā _ _ hl hl (by omega) (by omega)
        (Or.inr ⟨rfl, by simp [show 2 + i ≠ 1 by omega, SlotLt]⟩)

theorem pairwise_blockW {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) (ā : Fin k → A) :
    ∀ (rest : List (Item k)) (l0 : ℕ), items.drop l0 = rest → (blockW sp s ā l0 rest).Pairwise (KeyLt sp)
  | [], _, _ => by simp [blockW]
  | it :: rest, l0, h => by
    have h1 : items[l0]? = some it := by rw [← List.head?_drop, h]; rfl
    have h2 : items.drop (l0 + 1) = rest := by rw [← List.drop_drop, h]; rfl
    have hseg := seg_mem_of_getElem? hs
    have hk : k ≤ Kb sp := kOf_le hseg
    have hsl := lt_length_of_getElem? hs
    have hNL : items.length < NL sp := nItems_lt hseg
    have hlen : l0 + rest.length + 1 ≤ items.length := by
      have := congrArg List.length h
      simp only [List.length_drop, List.length_cons] at this
      have := lt_length_of_getElem? h1
      omega
    simp only [blockW]
    rw [List.pairwise_append]
    refine ⟨pairwise_itemW hs ā h1, pairwise_blockW hs ā rest (l0 + 1) h2, ?_⟩
    intro u hu v hv
    obtain ⟨κ, b, rfl⟩ := shape_itemW ā it u hu
    obtain ⟨l, κ', b', hl1, hl2, rfl⟩ := shape_blockW ā rest (l0 + 1) v hv
    exact keyLt_loc hsl ā b b' (by omega) (by omega) (by omega)


theorem pairwise_segW {s : ℕ} {seg : Seg L} (hs : sp[s]? = some seg) :
    (segW sp (A := A) s seg).Pairwise (KeyLt sp) := by
  cases seg with
  | fx t g => simp [segW]
  | ch k ψ items =>
    have hseg := seg_mem_of_getElem? hs
    have hk : k ≤ Kb sp := kOf_le hseg
    have hsl := lt_length_of_getElem? hs
    simp only [segW]
    rw [List.pairwise_flatMap]
    refine ⟨fun ā _ => pairwise_blockW hs ā items 0 rfl, ?_⟩
    have hlex : (tuplesF (A := A) ψ).Pairwise LexLt := (tuplesL_lex k).filter _
    refine hlex.imp fun {ā ā'} h => ?_
    intro u hu v hv
    obtain ⟨l, κ, b, -, -, rfl⟩ := shape_blockW ā items 0 u hu
    obtain ⟨l', κ', b', -, -, rfl⟩ := shape_blockW ā' items 0 v hv
    right
    exact ⟨by rw [mkTag_fst hsl, mkTag_fst hsl], Or.inl (pad_lex hk h b b')⟩

theorem pairwise_specW : ∀ (s : ℕ) (segs : List (Seg L)), sp.drop s = segs →
    (specW sp (A := A) s segs).Pairwise (KeyLt sp)
  | _, [], _ => by simp [specW]
  | s, seg :: rest, h => by
    have h1 : sp[s]? = some seg := by rw [← List.head?_drop, h]; rfl
    have h2 : sp.drop (s + 1) = rest := by rw [← List.drop_drop, h]; rfl
    simp only [specW]
    rw [List.pairwise_append]
    refine ⟨pairwise_segW h1, pairwise_specW (s + 1) rest h2, fun u hu v hv => ?_⟩
    left
    rw [segIdx_segW (lt_length_of_getElem? h1) seg u hu]
    have := segIdx_specW (s + 1) rest h2 v hv
    omega

end Proof
