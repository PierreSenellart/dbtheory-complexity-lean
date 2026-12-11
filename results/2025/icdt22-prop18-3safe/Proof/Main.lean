import Proof.Final2

/-!
# The reduction and the main theorem
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity Problem
open Spec (Tok numToks listToks)

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {B : SOBlock} (φ : (Lst L B).Sentence)
variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem preSpec_none : ∀ w ∈ specW (specA (L := L) φ) (A := A) 0 (preSpec φ),
    tgtE (specA φ) w = none := by
  set sp := specA (L := L) φ
  set T₁ := listToks .dbEntry .db ([1, 1] ++ (syms φ).map Sigma.fst)
  set chs : List (Seg L) := [.ch 1 ⊤ [.tok .dbEntry .none, .tok (.bit .db true) .none] ]
  set T₂ : List Tok := [.accEntry, .bit .acc true]
  have hP : preSpec (L := L) φ = T₁.map (fun t => .fx t none) ++ (chs ++ T₂.map (fun t => .fx t none)) := by
    simp [preSpec, T₁, chs, T₂]
  have hsp : sp = T₁.map (fun t => (Seg.fx t none : Seg L)) ++ (chs ++ T₂.map (fun t => .fx t none)) ++
      (mainT φ).spec (c0 φ) := by
    rw [← hP]; rfl
  rw [hP, specW_append, specW_append]
  intro w hw
  simp only [List.mem_append] at hw
  rcases hw with hw | hw | hw
  · exact tgtE_none_fx T₁ (by rw [hsp, List.drop_zero, List.append_assoc]) w hw
  · simp only [chs, specW, List.append_nil, List.length_map] at hw
    simp only [segW, List.mem_flatMap] at hw
    obtain ⟨ā, -, hw⟩ := hw
    have hs : sp[T₁.length]? = some (.ch 1 ⊤ [.tok .dbEntry .none, .tok (.bit .db true) .none]) := by
      rw [hsp, List.append_assoc, List.getElem?_append_right (by simp)]
      simp [chs]
    simp only [blockW, List.append_nil, List.mem_append, itemW, List.mem_singleton] at hw
    simp only [Nat.zero_add] at hw
    rcases hw with rfl | rfl
    · exact tgtE_tok_none (A := A) hs (l := 0) (t := .dbEntry) rfl _ _
    · exact tgtE_tok_none (A := A) hs (l := 1) (t := .bit .db true) rfl _ _
  · simp only [List.length_map, List.length_append] at hw
    refine tgtE_none_fx (rest := (mainT φ).spec (c0 φ)) T₂ ?_ w hw
    have : sp = T₁.map (fun t => (Seg.fx t none : Seg L)) ++ (chs ++ (T₂.map (fun t => .fx t none) ++
        (mainT φ).spec (c0 φ))) := by rw [hsp]; simp only [List.append_assoc]
    rw [this, Nat.zero_add, ← List.length_map (f := fun t => (Seg.fx t none : Seg L)) (as := T₁),
      List.drop_append, List.drop_append]
    simp


theorem pre_not_node : ∀ t ∈ specWord A (preSpec (L := L) φ), Spec.isNode t = false := by
  intro t ht
  rw [specWord_preSpec] at ht
  exact Spec.not_isNode_of_isPre (Spec.mem_pre (x := instA φ A) ht)

theorem nodup_specW (sp : List (Seg L)) : (specW sp (A := A) 0 sp).Nodup := by
  unfold List.Nodup
  exact (pairwise_specW 0 sp rfl).imp fun {u v} h huv => by subst huv; exact keyLt_irrefl sp u h

theorem close_ok : ∀ (i j : ℕ) (u v : El (specA (L := L) φ) A) (t : Tok),
    (specW (specA φ) (A := A) 0 (specA φ))[i]? = some u →
    (specW (specA φ) (A := A) 0 (specA φ))[j]? = some v → (Spec.toks (instA φ A))[i]? = some t →
    (tgtE (specA φ) u = some v ↔
      (Spec.isNode t = true ∧ j + 1 = i + Spec.span ((Spec.toks (instA φ A)).drop i))) := by
  set sp := specA (L := L) φ with hspdef
  set W1 := specW sp (A := A) 0 (preSpec φ)
  set W2 := specW sp (A := A) (preSpec (L := L) φ).length ((mainT φ).spec (c0 φ))
  have hW : specW sp (A := A) 0 sp = W1 ++ W2 := by
    show specW sp 0 (preSpec φ ++ (mainT φ).spec (c0 φ)) = _
    rw [specW_append, Nat.zero_add]
  have hlen1 : W1.length = (specWord A (preSpec (L := L) φ)).length := length_specW A 0 _
  have htoks : Spec.toks (instA φ A) = specWord A (preSpec (L := L) φ) ++ etoks (mainE φ A) := by
    rw [toks_instA, specA, specWord_append, specWord_spec, inst_mainT]
  have hgood : GoodL sp (cl (mainE φ A)) W2 := by
    have := goodL_spec (sp := sp) (A := A) (c0 φ) (by unfold c0; omega) (mainT φ)
      (preSpec (L := L) φ).length [] (by
        show (preSpec φ ++ (mainT φ).spec (c0 φ)).drop _ = _
        rw [List.drop_left, List.append_nil])
    rwa [inst_mainT] at this
  have hnd := nodup_specW A sp
  rw [hW] at hnd
  intro i j u v t hu hv ht
  rw [hW] at hu hv
  by_cases hi : i < W1.length
  · rw [List.getElem?_append_left hi] at hu
    have hu' : u ∈ W1 := List.mem_of_getElem? hu
    rw [preSpec_none φ A u hu']
    rw [htoks, List.getElem?_append_left (by rw [← hlen1]; exact hi)] at ht
    rw [pre_not_node φ A t (List.mem_of_getElem? ht)]
    simp
  · obtain ⟨i', rfl⟩ : ∃ i', i = W1.length + i' := ⟨i - W1.length, by omega⟩
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hu
    have hi2 : i' < W2.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hu; simp at hu
    have hie : i' < (etoks (mainE φ A)).length := by rw [← length_cl, ← hgood.1]; exact hi2
    rw [htoks, List.getElem?_append_right (by omega), ← hlen1, Nat.add_sub_cancel_left] at ht
    have htt : t = (etoks (mainE φ A))[i'] := by
      rw [List.getElem?_eq_getElem hie] at ht; exact (Option.some.inj ht).symm
    have hdrop : (Spec.toks (instA φ A)).drop (W1.length + i') = (etoks (mainE φ A) ++ []).drop i' := by
      rw [htoks, hlen1, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.append_nil, Nat.add_sub_cancel_left]
    obtain ⟨hcl1, hcl2⟩ := clAt_etoks (mainE φ A) [] (by simp [Spec.HeadSat]) i' hie
    have htg : tgtE sp u = ((cl (mainE φ A))[i']?.join).bind (fun d => W2[i' + d]?) := by
      have := hgood.2.2 i' hi2
      rw [List.getElem?_eq_getElem hi2] at hu
      rw [← Option.some.inj hu]; exact this
    rw [htg, hdrop, htt]
    constructor
    · intro h
      cases hc : (cl (mainE φ A))[i']? with
      | none => rw [hc] at h; simp at h
      | some o =>
        cases o with
        | none => rw [hc] at h; simp at h
        | some d =>
          rw [hc] at h
          simp only [Option.join_some, Option.bind_some] at h
          refine ⟨hcl1.mpr ⟨d, hc⟩, ?_⟩
          rw [hcl2 d hc]
          have h1 : (W1 ++ W2)[W1.length + (i' + d)]? = some v := by
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h
          have hj : j < (W1 ++ W2).length := by
            by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hv; simp at hv
          have hk : W1.length + (i' + d) < (W1 ++ W2).length := by
            by_contra hc'; rw [List.getElem?_eq_none (by omega)] at h1; simp at h1
          rw [List.getElem?_eq_getElem hj] at hv
          rw [List.getElem?_eq_getElem hk] at h1
          have := (List.Nodup.getElem_inj_iff hnd).mp ((Option.some.inj hv).trans (Option.some.inj h1).symm)
          omega
    · rintro ⟨hnode, hspan⟩
      obtain ⟨d, hd⟩ := hcl1.mp hnode
      rw [hcl2 d hd] at hspan
      rw [hd]
      simp only [Option.join_some, Option.bind_some]
      have : j = W1.length + (i' + d) := by omega
      subst this
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hv
      exact hv

end Proof
