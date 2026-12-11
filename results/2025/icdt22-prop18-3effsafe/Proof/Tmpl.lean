import Proof.Fill
import Proof.PcpMain

/-!
# The template: the tree of the instance, with two holes for the literal
-/

open Problem Spec

namespace Proof

namespace HTree

mutual
/-- The holes of a tree. -/
def holesT : HTree → List (List ℕ)
  | hole => [[]]
  | node _ _ cs => holesL 0 cs
/-- The holes of a list of trees, numbered from `j`. -/
def holesL : ℕ → List HTree → List (List ℕ)
  | _, [] => []
  | j, c :: cs => (holesT c).map (j :: ·) ++ holesL (j + 1) cs
end

theorem mem_holesL (x : List ℕ) : ∀ (cs : List HTree) (j : ℕ),
    x ∈ holesL j cs ↔ ∃ k, ∃ hk : k < cs.length, ∃ q, q ∈ holesT cs[k] ∧ x = (j + k) :: q
  | [], j => by simp [holesL]
  | c :: cs, j => by
    rw [holesL, List.mem_append, mem_holesL x cs (j + 1)]
    constructor
    · rintro (h | ⟨k, hk, q, hq, rfl⟩)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact ⟨0, by simp, q, by simpa using hq, by simp⟩
      · exact ⟨k + 1, by simpa using hk, q, by simpa using hq, by simp; omega⟩
    · rintro ⟨k, hk, q, hq, rfl⟩
      cases k with
      | zero => exact Or.inl (List.mem_map.mpr ⟨q, by simpa using hq, by simp⟩)
      | succ k =>
        exact Or.inr ⟨k, by simpa using hk, q, by simpa using hq, by simp; omega⟩

theorem mem_holesT : ∀ (p : List ℕ) (C : HTree), HoleAt C p ↔ p ∈ holesT C
  | [], hole => by simp [HoleAt, hsub, holesT]
  | [], node l v cs => by
    simp only [HoleAt, hsub, Option.some.injEq, reduceCtorEq, false_iff, holesT, mem_holesL]
    simp
  | k :: p, hole => by simp [HoleAt, hsub, holesT]
  | k :: p, node l v cs => by
    simp only [HoleAt, hsub, holesT, mem_holesL, zero_add, List.cons.injEq]
    constructor
    · intro h
      split_ifs at h with hk
      rw [List.getD_eq_getElem _ _ hk] at h
      exact ⟨k, hk, p, (mem_holesT p _).mp h, rfl, rfl⟩
    · rintro ⟨k', hk', q, hq, e1, e2⟩
      subst e1 e2
      rw [if_pos hk', List.getD_eq_getElem _ _ hk']
      exact (mem_holesT _ _).mpr hq

mutual
theorem holesT_lift : ∀ t : RTree, holesT (lift t) = []
  | .node l v cs => by simp only [lift, holesT]; exact holesL_lift 0 cs
theorem holesL_lift : ∀ (j : ℕ) (cs : List RTree), holesL j (cs.map lift) = []
  | _, [] => rfl
  | j, c :: cs => by simp only [List.map_cons, holesL, holesT_lift c, List.map_nil,
      List.nil_append]; exact holesL_lift (j + 1) cs
end

end HTree

open HTree

/-- The first part of the expression. -/
def Gexpr : Expr := .proj [] (comp 4 8 Psi)
/-- The last part of the expression. -/
def Clexpr : Expr := .proj [] colsE

/-- The template. -/
def C : HTree :=
  node .root 0 [lift (numsT .dbl S0), lift (.node .accl 0 (accS.map xpT)),
    node .prod 0 [lift (exprT (.ext 0)), node .proj 0 [lift (numsT .numl []),
      node .diff 0 [node .diff 0 [lift (exprT Gexpr), node .proj 0 [lift (numsT .numl []),
        node .union 0 [node .diff 0 [lift (exprT (.rel 0)), hole],
          node .diff 0 [hole, lift (exprT (.rel 0))]]]], lift (exprT Clexpr)]]]]

theorem instT_eq (l : List (List ℕ)) : instT (instOf l) = fill (exprT (litE l)) C := by
  simp [instT, instOf, wrap, FE, C, fill, fill_lift, exprT, Gexpr, Clexpr]

/-- The first hole. -/
def h1 : List ℕ := [2, 1, 1, 0, 1, 1, 0, 1]
/-- The second hole. -/
def h2 : List ℕ := [2, 1, 1, 0, 1, 1, 1, 0]

theorem holesT_C : holesT C = [h1, h2] := by
  simp [C, holesT, holesL, holesT_lift, h1, h2]

theorem holeAt_C (p : List ℕ) : HoleAt C p ↔ p = h1 ∨ p = h2 := by
  rw [mem_holesT, holesT_C]; simp

end Proof
