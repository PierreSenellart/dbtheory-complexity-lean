import Proof.Machine
import Proof.Defin
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure

/-!
# The token structure of an instance
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered

namespace PGQ

/-- One unary relation symbol per token. -/
inductive TokRel (K : ℕ) : ℕ → Type where
  | mk (t : Tok K) : TokRel K 1

/-- The vocabulary of token words. -/
def tokLang (K : ℕ) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, TokRel K⟩

instance (K : ℕ) : (tokLang K).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The relation symbols are the tokens. -/
def tokEquiv (K : ℕ) : (Σ m, (tokLang K).Relations m) ≃ Tok K where
  toFun x := match x with | ⟨_, .mk t⟩ => t
  invFun t := ⟨1, .mk t⟩
  left_inv x := by rcases x with ⟨_, ⟨t⟩⟩; rfl
  right_inv t := rfl

/-- The vocabulary enumeration. -/
noncomputable def voc (K : ℕ) : Vocabulary (tokLang K) :=
  ⟨Fintype.card (Tok K), (Fintype.equivFin (Tok K)).symm.trans (tokEquiv K).symm⟩

variable (S : List ℕ) (n : ℕ)

/-- The token word of an instance. -/
def W (i : Problem.Instance) : List (Tok (bound S n)) := word (allItems S n i)

/-- The table of a token. -/
def tokTable (i : Problem.Instance) (t : Tok (bound S n)) : List Bool :=
  (W S n i).map fun t' => decide (t' = t)

/-- The encoded token structure of an instance. -/
noncomputable def g (i : Problem.Instance) : EncodedStructure :=
  ((W S n i).length, List.ofFn fun k : Fin (Fintype.card (Tok (bound S n))) =>
    tokTable S n i ((Fintype.equivFin _).symm k))

theorem two_le_length_W (i : Problem.Instance) : 2 ≤ (W S n i).length := by
  have : ∀ (l₁ l₂ : List (Item (bound S n))) (a b : Item (bound S n)),
      2 ≤ (word (l₁ ++ [a] ++ l₂ ++ [b])).length := by
    intro l₁ l₂ a b
    simp only [word, List.map_append, List.flatten_append, List.length_append, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have := block_length_pos a
    have := block_length_pos b
    omega
  exact this _ _ _ _

theorem wellFormed_g (i : Problem.Instance) : (voc (bound S n)).WellFormed (g S n i) := by
  refine ⟨by simp [g, voc], fun k => ?_⟩
  have hk : k.1 < (g S n i).2.length := by simp only [g, List.length_ofFn]; exact k.2
  rw [List.getD_eq_getElem _ _ hk]
  simp only [g, List.getElem_ofFn, tokTable, List.length_map]
  show (W S n i).length = (W S n i).length ^ 1
  simp

/-- The token structure of an instance, as an ordered structure. -/
noncomputable def tokStruct (i : Problem.Instance) : Ordered.Structure (tokLang (bound S n)) :=
  decoded (voc (bound S n)) (g S n i) (two_le_length_W S n i)

theorem size_tokStruct (i : Problem.Instance) : (tokStruct S n i).size = (W S n i).length := rfl

theorem relMap_tokStruct (i : Problem.Instance) (t : Tok (bound S n))
    (x : Fin 1 → Fin (tokStruct S n i).size) :
    Structure.RelMap (L := tokLang (bound S n)) (M := tokStruct S n i) (TokRel.mk t) x ↔
      (W S n i)[(x 0).1]? = some t := by
  change ((voc (bound S n)).table (g S n i) ⟨1, .mk t⟩).getD (tupleIndex x) false = true ↔ _
  have hidx : tupleIndex x = (x 0).1 := by rw [tupleIndex_apply]; simp
  have hlt : (voc (bound S n)).index ⟨1, .mk t⟩ < (List.ofFn fun k : Fin (Fintype.card (Tok (bound S n))) =>
      tokTable S n i ((Fintype.equivFin _).symm k)).length := by
    simp only [List.length_ofFn]; exact (voc _).index_lt _
  simp only [Vocabulary.table, g]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]
  have e : (Fintype.equivFin (Tok (bound S n))).symm ⟨(voc (bound S n)).index ⟨1, .mk t⟩, by
      simpa using hlt⟩ = t := by
    show (Fintype.equivFin (Tok (bound S n))).symm
      ((Fintype.equivFin (Tok (bound S n))) ((tokEquiv _) ⟨1, .mk t⟩)) = t
    rw [Equiv.symm_apply_apply]; rfl
  rw [e, hidx, tokTable]
  have hx : (x 0).1 < (W S n i).length := (x 0).2
  rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem?_eq_getElem hx]
  simp

end PGQ
