import Proof.Iso
import Proof.Close

/-!
# Lists of elements whose close targets follow the offsets of `cl`
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity
open Spec (Tok)

variable {L : FirstOrder.Language.{0, 0}} (sp : List (Seg L))
variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The close targets of `Ws` follow the offsets `cs`. -/
def GoodL (cs : List (Option ℕ)) (Ws : List (El sp A)) : Prop :=
  Ws.length = cs.length ∧ (∀ i d, cs[i]? = some (some d) → i + d < cs.length) ∧
    ∀ i (hi : i < Ws.length), tgtE sp Ws[i] = (cs[i]?.join).bind (fun d => Ws[i + d]?)

variable {sp}

theorem goodL_nil : GoodL sp (A := A) [] [] := ⟨rfl, by simp, by simp⟩

theorem goodL_append {C₁ C₂ : List (Option ℕ)} {W₁ W₂ : List (El sp A)} (h₁ : GoodL sp C₁ W₁)
    (h₂ : GoodL sp C₂ W₂) : GoodL sp (C₁ ++ C₂) (W₁ ++ W₂) := by
  obtain ⟨l₁, b₁, t₁⟩ := h₁
  obtain ⟨l₂, b₂, t₂⟩ := h₂
  refine ⟨by simp [l₁, l₂], fun i d h => ?_, fun i hi => ?_⟩
  · by_cases hi : i < C₁.length
    · rw [List.getElem?_append_left hi] at h; have := b₁ i d h; simp; omega
    · rw [List.getElem?_append_right (by omega)] at h; have := b₂ _ d h; simp; omega
  · by_cases hi' : i < W₁.length
    · rw [List.getElem_append_left hi', t₁ i hi', List.getElem?_append_left (by omega)]
      cases hc : C₁[i]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some d =>
          have := b₁ i d hc
          simp only [Option.join_some, Option.bind_some]
          rw [List.getElem?_append_left (by omega)]
    · rw [List.getElem_append_right (by omega), t₂ _ (by simp at hi; omega),
        List.getElem?_append_right (by omega), l₁]
      cases hc : C₂[i - C₁.length]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some d =>
          simp only [Option.join_some, Option.bind_some]
          rw [List.getElem?_append_right (by omega), l₁]
          congr 1; omega

theorem goodL_cons {c : Option ℕ} {C : List (Option ℕ)} {w : El sp A} {W : List (El sp A)}
    (h : GoodL sp C W) (hb : ∀ d, c = some d → d < C.length + 1)
    (hw : tgtE sp w = c.bind (fun d => (w :: W)[d]?)) : GoodL sp (c :: C) (w :: W) := by
  obtain ⟨l, b, t⟩ := h
  refine ⟨by simp [l], fun i d hd => ?_, fun i hi => ?_⟩
  · cases i with
    | zero => have := hb d (by simpa using hd); simp; omega
    | succ i => have := b i d (by simpa using hd); simp; omega
  · cases i with
    | zero => simpa using hw
    | succ i =>
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
      rw [t i (by simpa using hi)]
      cases hc : C[i]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some d =>
          simp only [Option.join_some, Option.bind_some]
          rw [show i + 1 + d = (i + d) + 1 by omega, List.getElem?_cons_succ]

theorem goodL_none {W : List (El sp A)} (h : ∀ w ∈ W, tgtE sp w = none) {n : ℕ} (hn : n = W.length) :
    GoodL sp (List.replicate n none) W := by
  subst hn
  refine ⟨by simp, fun i d hd => ?_, fun i hi => ?_⟩
  · rw [List.getElem?_replicate] at hd; split_ifs at hd <;> simp at hd
  · rw [h _ (List.getElem_mem hi), List.getElem?_replicate, if_pos hi]; rfl

/-! ## Reading the segments -/

theorem tgtE_fx {s : ℕ} {t : Tok} {o : Option ℕ} (hs : sp[s]? = some (.fx t o)) :
    tgtE sp ((mkTag sp s 0 0, canon sp) : El sp A) =
      o.bind (fun d => some (mkTag sp (s + d) 0 0, canon sp)) := by
  have hsl := lt_length_of_getElem? hs
  unfold tgtE tgtOf
  rw [mkTag_fst hsl, hs]
  cases o <;> rfl

theorem tgtE_tok_fix {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) {l d : ℕ} {t : Tok} (hit : items[l]? = some (.tok t (.fix d)))
    (x : Fin (dimOf sp) → A) :
    tgtE sp ((mkTag sp s l 0, x) : El sp A) = some (mkTag sp (s + d) 0 0, canon sp) := by
  have hseg := seg_mem_of_getElem? hs
  have hsl := lt_length_of_getElem? hs
  have hl : l < NL sp := by
    have := nItems_lt hseg; have := lt_length_of_getElem? hit
    simp only [Seg.nItems] at *; omega
  unfold tgtE tgtOf
  rw [mkTag_fst hsl, hs]
  simp only [mkTag_snd hl, hit]

theorem tgtE_tok_loc {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) {l l' : ℕ} {t : Tok} (hit : items[l]? = some (.tok t (.loc l')))
    (x : Fin (dimOf sp) → A) :
    tgtE sp ((mkTag sp s l 0, x) : El sp A) = some (mkTag sp s l' (kindAt items l'), x) := by
  have hseg := seg_mem_of_getElem? hs
  have hsl := lt_length_of_getElem? hs
  have hl : l < NL sp := by
    have := nItems_lt hseg; have := lt_length_of_getElem? hit
    simp only [Seg.nItems] at *; omega
  unfold tgtE tgtOf
  rw [mkTag_fst hsl, hs]
  simp only [mkTag_snd hl, hit]

theorem tgtE_tok_none {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) {l : ℕ} {t : Tok} (hit : items[l]? = some (.tok t .none))
    (x : Fin (dimOf sp) → A) (κ : ℕ) :
    tgtE sp ((mkTag sp s l κ, x) : El sp A) = none := by
  have hseg := seg_mem_of_getElem? hs
  have hsl := lt_length_of_getElem? hs
  have hl : l < NL sp := by
    have := nItems_lt hseg; have := lt_length_of_getElem? hit
    simp only [Seg.nItems] at *; omega
  unfold tgtE tgtOf
  rw [mkTag_fst hsl, hs]
  simp only [mkTag_snd hl, hit]

theorem tgtE_units {s k : ℕ} {ψ : (L.sum Language.order).Formula (Fin k)} {items : List (Item k)}
    (hs : sp[s]? = some (.ch k ψ items)) {l : ℕ} {j : Fin k} {c : ℕ} (hit : items[l]? = some (.units j c))
    (x : Fin (dimOf sp) → A) (κ : ℕ) :
    tgtE sp ((mkTag sp s l κ, x) : El sp A) = none := by
  have hseg := seg_mem_of_getElem? hs
  have hsl := lt_length_of_getElem? hs
  have hl : l < NL sp := by
    have := nItems_lt hseg; have := lt_length_of_getElem? hit
    simp only [Seg.nItems] at *; omega
  unfold tgtE tgtOf
  rw [mkTag_fst hsl, hs]
  simp only [mkTag_snd hl, hit]

/-- Elements of a list of fixed segments. -/
theorem specW_fx (s : ℕ) (segs : List (Seg L)) (h : ∀ seg ∈ segs, ∃ t o, seg = .fx t o) :
    specW sp (A := A) s segs = (List.range segs.length).map (fun i => (mkTag sp (s + i) 0 0, canon sp)) := by
  induction segs generalizing s with
  | nil => rfl
  | cons seg rest ih =>
    obtain ⟨t, o, rfl⟩ := h seg (by simp)
    rw [specW, ih (s + 1) (fun seg hs => h seg (by simp [hs])), List.length_cons, List.range_succ_eq_map]
    simp only [segW, List.map_cons, List.map_map, add_zero, List.singleton_append]
    congr 2
    funext i; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]

end Proof
