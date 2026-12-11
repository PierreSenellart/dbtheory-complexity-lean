import Proof.Final

/-!
# The word of the produced instance
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity Problem
open Spec (Tok numToks listToks)

theorem maxName_le_of_arity (S : List ℕ) (E : List (ℕ × Finset AccessPattern)) :
    ∀ e : Expr, (arity S E e).isSome → maxName e ≤ S.length + E.length
  | .db R, h => by
    simp only [arity] at h
    have : R < S.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; simp at h
    simp only [maxName]; omega
  | .ext l, h => by
    simp only [arity, Option.isSome_map] at h
    have : l < E.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; simp at h
    simp only [maxName]; omega
  | .const _, _ => by simp [maxName]
  | .union e₁ e₂, h | .diff e₁ e₂, h | .prod e₁ e₂, h => by
    have h1 : (arity S E e₁).isSome := by
      cases h₁ : arity S E e₁ <;> simp_all [arity]
    have h2 : (arity S E e₂).isSome := by
      cases h₂ : arity S E e₂ <;> simp_all [arity]
    simp only [maxName, max_le_iff]
    exact ⟨maxName_le_of_arity S E e₁ h1, maxName_le_of_arity S E e₂ h2⟩
  | .select i j e, h | .proj i e, h => by
    simp only [arity] at h
    cases h₁ : arity S E e <;> simp only [h₁] at h
    · simp at h
    · simp only [maxName]; exact maxName_le_of_arity S E e (by simp [h₁])

theorem flatMap_replicate' {α β : Type} (n : ℕ) (a : α) (f : α → List β) :
    (List.replicate n a).flatMap f = (List.replicate n (f a)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem flatMap_const {α β : Type} (l : List α) (w : List β) :
    l.flatMap (fun _ => w) = (List.replicate l.length w).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {B : SOBlock} (φ : (Lst L B).Sentence)
variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A]

theorem specWord_preSpec : specWord A (preSpec (L := L) φ) =
    listToks .dbEntry .db (schemaA φ A) ++ (instA φ A).accessSchema.flatMap Spec.accToks := by
  simp only [preSpec, specWord_append, specWord_fx_map, specWord_cons]
  have hacc : (instA φ A).accessSchema.flatMap Spec.accToks = [.accEntry, .bit .acc true] := by
    simp [instA, Spec.accToks, Spec.numToks, Spec.bitsOf]
  rw [hacc]
  simp only [schemaA, Spec.listToks, List.flatMap_append]
  simp only [List.append_assoc]
  congr 1
  simp only [segWord, List.flatMap_cons, List.flatMap_nil, itemWord, List.append_nil,
    List.singleton_append, tuplesF_top_one, List.flatMap_map, specWord, List.cons_append,
    List.nil_append]
  rw [flatMap_replicate']
  simp only [Spec.numToks, Spec.bitsOf, sortedA]
  rw [flatMap_const, Finset.length_sort, Finset.card_univ]
  simp

theorem toks_instA : Spec.toks (instA φ A) = specWord A (specA (L := L) φ) := by
  rw [specA, specWord_append, specWord_preSpec, specWord_spec, inst_mainT, Spec.toks]
  have hwf := (wellFormed_instA φ A).2
  have hS := Spec.length_le_listSize (instA φ A).dbSchema
  have hE := Spec.length_le_accessSchemaSize (instA φ A).accessSchema
  have hm := maxName_le_of_arity _ _ _ hwf
  rw [exprToks_eq_etoks _ (instA φ A).expr (by unfold Problem.size; omega)]
  simp only [List.append_assoc]
  rfl

end Proof
