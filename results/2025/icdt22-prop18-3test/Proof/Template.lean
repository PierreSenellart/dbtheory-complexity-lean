import Proof.Model
import Proof.Tree

/-!
# The template tree and the hole fillers

The tree of the instance of an `∃SO[new]` kernel is a fixed *template* (a labelled tree with
holes, `HRT`), whose holes are filled, for an input structure `A`, by *combs*: unions of the
constant tuples of a relation of `A`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-! ## Trees with holes -/

/-- Labelled ordered trees with holes. -/
inductive HRT (H : Type) : Type
  | node (t : Tok) (cs : List (HRT H))
  | hole (h : H)

namespace HRT

variable {H : Type}

mutual
/-- Filling the holes. -/
def fill (g : H → RT) : HRT H → RT
  | .node t cs => .node t (fillL g cs)
  | .hole h => g h
/-- Filling the holes of a list of trees. -/
def fillL (g : H → RT) : List (HRT H) → List RT
  | [] => []
  | c :: cs => fill g c :: fillL g cs
end

theorem fillL_eq (g : H → RT) (cs : List (HRT H)) : fillL g cs = cs.map (fill g) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [fillL, ih]

@[simp] theorem fill_node (g : H → RT) (t : Tok) (cs : List (HRT H)) :
    fill g (.node t cs) = .node t (cs.map (fill g)) := by
  rw [fill, fillL_eq]

mutual
/-- A tree without holes. -/
def ofRT : RT → HRT H
  | .node t cs => .node t (ofRTL cs)
/-- Trees without holes. -/
def ofRTL : List RT → List (HRT H)
  | [] => []
  | c :: cs => ofRT c :: ofRTL cs
end

mutual
theorem fill_ofRT (g : H → RT) : ∀ t : RT, fill g (ofRT t) = t
  | .node t cs => by rw [ofRT, fill, fillL_ofRTL g cs]
theorem fillL_ofRTL (g : H → RT) : ∀ cs : List RT, fillL g (ofRTL cs) = cs
  | [] => rfl
  | c :: cs => by rw [ofRTL, fillL, fill_ofRT g c, fillL_ofRTL g cs]
end

/-- The subtree at an address. -/
def sub : HRT H → List ℕ → Option (HRT H)
  | t, [] => some t
  | .node _ cs, k :: q => cs[k]?.bind fun c => sub c q
  | .hole _, _ :: _ => none

theorem sub_append (t : HRT H) (p : List ℕ) (k : ℕ) :
    sub t (p ++ [k]) = (sub t p).bind (fun s => match s with
      | .node _ cs => cs[k]?
      | .hole _ => none) := by
  induction p generalizing t with
  | nil => cases t <;> simp [sub]
  | cons j p ih =>
    cases t with
    | hole h => simp [sub]
    | node a cs =>
      simp only [List.cons_append, sub]
      cases cs[j]? with
      | none => rfl
      | some c => exact ih c

mutual
/-- The addresses of the nodes and holes of a tree. -/
def paths : HRT H → List (List ℕ)
  | .node _ cs => [] :: pathsL 0 cs
  | .hole _ => [([] : List ℕ)]
/-- The addresses in a list of trees, the first one being numbered `k`. -/
def pathsL : ℕ → List (HRT H) → List (List ℕ)
  | _, [] => []
  | k, c :: cs => (paths c).map (k :: ·) ++ pathsL (k + 1) cs
end

mutual
theorem mem_paths : ∀ (t : HRT H) (p : List ℕ), p ∈ paths t ↔ (sub t p).isSome
  | .node a cs, [] => by simp [paths, sub]
  | .node a cs, k :: q => by
    rw [paths, List.mem_cons, sub, mem_pathsL cs 0 k q]
    simp
  | .hole _, [] => by simp [paths, sub]
  | .hole _, k :: q => by simp [paths, sub]
theorem mem_pathsL : ∀ (cs : List (HRT H)) (j k : ℕ) (q : List ℕ),
    k :: q ∈ pathsL j cs ↔ j ≤ k ∧ (cs[k - j]?.bind fun c => sub c q).isSome
  | [], j, k, q => by simp [pathsL]
  | c :: cs, j, k, q => by
    rw [pathsL, List.mem_append, mem_pathsL cs (j + 1) k q, List.mem_map]
    constructor
    · rintro (⟨r, hr, he⟩ | ⟨hjk, hs⟩)
      · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp he
        simp only [le_refl, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, true_and]
        exact (mem_paths c r).mp hr
      · refine ⟨by omega, ?_⟩
        have : k - j = (k - (j + 1)) + 1 := by omega
        rw [this, List.getElem?_cons_succ]
        exact hs
    · rintro ⟨hjk, hs⟩
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · left
        refine ⟨q, ?_, rfl⟩
        rw [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some] at hs
        exact (mem_paths c q).mpr hs
      · right
        refine ⟨hlt, ?_⟩
        have : k - j = (k - (j + 1)) + 1 := by omega
        rw [this, List.getElem?_cons_succ] at hs
        exact hs
end

/-- The addresses of a tree form a finite type. -/
instance finite_addr (t : HRT H) : Finite {p : List ℕ // (sub t p).isSome} := by
  have : {p : List ℕ // (sub t p).isSome} = {p : List ℕ // p ∈ paths t} := by
    congr; funext p; exact propext (mem_paths t p).symm
  rw [this]
  exact List.finite_toSet _ |>.to_subtype

end HRT

/-! ## Expressions as trees with holes -/

/-- An expression with holes, as a tree with holes (as `Spec.exprRT`). -/
def hexprRT {H : Type} (B : ℕ) : HExpr H → HRT H
  | .db r => HRT.ofRT (tallyRT .db (min r B))
  | .ext l => HRT.ofRT (tallyRT .ext (min l B))
  | .const a => .node .const (a.map fun n => HRT.ofRT (numRT n))
  | .union e₁ e₂ => .node .union [hexprRT B e₁, hexprRT B e₂]
  | .diff e₁ e₂ => .node .diff [hexprRT B e₁, hexprRT B e₂]
  | .prod e₁ e₂ => .node .prod [hexprRT B e₁, hexprRT B e₂]
  | .select i j e => .node .select [HRT.ofRT (numRT i), HRT.ofRT (numRT j), hexprRT B e]
  | .proj s e => .node .proj [HRT.ofRT (numsRT s), hexprRT B e]
  | .hole h => .hole h

theorem fill_hexprRT {H : Type} (B : ℕ) (f : H → Expr) :
    ∀ E : HExpr H, (hexprRT B E).fill (fun h => exprRT B (f h)) = exprRT B (E.fill f)
  | .db r => by simp [hexprRT, HExpr.fill, exprRT, HRT.fill_ofRT]
  | .ext l => by simp [hexprRT, HExpr.fill, exprRT, HRT.fill_ofRT]
  | .const a => by simp [hexprRT, HExpr.fill, exprRT, HRT.fill_ofRT, List.map_map,
      Function.comp_def]
  | .union e₁ e₂ => by simp [hexprRT, HExpr.fill, exprRT, fill_hexprRT B f e₁, fill_hexprRT B f e₂]
  | .diff e₁ e₂ => by simp [hexprRT, HExpr.fill, exprRT, fill_hexprRT B f e₁, fill_hexprRT B f e₂]
  | .prod e₁ e₂ => by simp [hexprRT, HExpr.fill, exprRT, fill_hexprRT B f e₁, fill_hexprRT B f e₂]
  | .select i j e => by simp [hexprRT, HExpr.fill, exprRT, HRT.fill_ofRT, fill_hexprRT B f e]
  | .proj s e => by simp [hexprRT, HExpr.fill, exprRT, HRT.fill_ofRT, fill_hexprRT B f e]
  | .hole h => by simp [hexprRT, HExpr.fill, HRT.fill]

/-! ## Indices -/

/-- All predicate indices of the expression are at most `B`. -/
def IdxLe (B : ℕ) : Expr → Prop
  | .db r => r ≤ B
  | .ext l => l ≤ B
  | .const _ => True
  | .union e₁ e₂ => IdxLe B e₁ ∧ IdxLe B e₂
  | .diff e₁ e₂ => IdxLe B e₁ ∧ IdxLe B e₂
  | .prod e₁ e₂ => IdxLe B e₁ ∧ IdxLe B e₂
  | .select _ _ e => IdxLe B e
  | .proj _ e => IdxLe B e

theorem capExpr_of_idxLe (B : ℕ) : ∀ E : Expr, IdxLe B E → capExpr B E = E
  | .db r, h => by simp [capExpr, Nat.min_eq_left (show r ≤ B from h)]
  | .ext l, h => by simp [capExpr, Nat.min_eq_left (show l ≤ B from h)]
  | .const _, _ => rfl
  | .union e₁ e₂, h => by rw [capExpr, capExpr_of_idxLe B e₁ h.1, capExpr_of_idxLe B e₂ h.2]
  | .diff e₁ e₂, h => by rw [capExpr, capExpr_of_idxLe B e₁ h.1, capExpr_of_idxLe B e₂ h.2]
  | .prod e₁ e₂, h => by rw [capExpr, capExpr_of_idxLe B e₁ h.1, capExpr_of_idxLe B e₂ h.2]
  | .select _ _ e, h => by rw [capExpr, capExpr_of_idxLe B e h]
  | .proj _ e, h => by rw [capExpr, capExpr_of_idxLe B e h]

/-- All predicate indices of an expression with holes are at most `B`. -/
def HIdxLe {H : Type} (B : ℕ) : HExpr H → Prop
  | .db r => r ≤ B
  | .ext l => l ≤ B
  | .const _ => True
  | .union e₁ e₂ => HIdxLe B e₁ ∧ HIdxLe B e₂
  | .diff e₁ e₂ => HIdxLe B e₁ ∧ HIdxLe B e₂
  | .prod e₁ e₂ => HIdxLe B e₁ ∧ HIdxLe B e₂
  | .select _ _ e => HIdxLe B e
  | .proj _ e => HIdxLe B e
  | .hole _ => True

theorem idxLe_fill {H : Type} (B : ℕ) (f : H → Expr) (hf : ∀ h, IdxLe B (f h)) :
    ∀ E : HExpr H, HIdxLe B E → IdxLe B (E.fill f)
  | .db _, h => h
  | .ext _, h => h
  | .const _, _ => trivial
  | .union e₁ e₂, h => ⟨idxLe_fill B f hf e₁ h.1, idxLe_fill B f hf e₂ h.2⟩
  | .diff e₁ e₂, h => ⟨idxLe_fill B f hf e₁ h.1, idxLe_fill B f hf e₂ h.2⟩
  | .prod e₁ e₂, h => ⟨idxLe_fill B f hf e₁ h.1, idxLe_fill B f hf e₂ h.2⟩
  | .select _ _ e, h => idxLe_fill B f hf e h
  | .proj _ e, h => idxLe_fill B f hf e h
  | .hole h, _ => hf h

theorem hIdxLe_Un {H : Type} (B : ℕ) : ∀ n, HIdxLe B (Un n : HExpr H)
  | 0 => trivial
  | n + 1 => by simp only [Un, HIdxLe]; exact ⟨hIdxLe_Un B n, Nat.zero_le _⟩

theorem hIdxLe_sels {H : Type} (B : ℕ) (E : HExpr H) (hE : HIdxLe B E) :
    ∀ ps, HIdxLe B (sels E ps)
  | [] => hE
  | _ :: ps => hIdxLe_sels B E hE ps

theorem hIdxLe_trans {L' : FirstOrder.Language.{0, 0}} {H : Type} (B : ℕ)
    (kind : ∀ {k : ℕ}, L'.Relations k → H ⊕ ℕ) (hk : ∀ {k} (R : L'.Relations k) r,
      kind R = .inr r → r ≤ B) :
    ∀ {n : ℕ} (ψ : L'.BoundedFormula Empty n), HIdxLe B (trans kind ψ)
  | _, .falsum => by simp only [trans, HIdxLe]; exact ⟨hIdxLe_Un B _, hIdxLe_Un B _⟩
  | _, .equal _ _ => by simp only [trans, HIdxLe]; exact hIdxLe_Un B _
  | _, .rel R _ => by
    simp only [trans, HIdxLe]
    refine hIdxLe_sels B _ ?_ _
    simp only [HIdxLe]
    refine ⟨?_, hIdxLe_Un B _⟩
    unfold atomH
    split
    · trivial
    · next r hr => exact hk R r hr
  | _, .imp f₁ f₂ => by
    simp only [trans, HIdxLe]
    exact ⟨hIdxLe_Un B _, hIdxLe_trans B kind hk f₁, hIdxLe_trans B kind hk f₂⟩
  | _, .all f => by
    simp only [trans, HIdxLe]; exact ⟨hIdxLe_Un B _, hIdxLe_Un B _, hIdxLe_trans B kind hk f⟩

end Proof
