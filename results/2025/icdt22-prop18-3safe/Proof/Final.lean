import Proof.TemplGood
import Proof.Yes

/-!
# The template of the produced instance
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity Problem
open Spec (Tok numToks listToks)

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {B : SOBlock} (φ : (Lst L B).Sentence)

/-- `X ⊄ Y`. -/
def pIT (X Y : Tm L) : Tm L := .prj [] (.bin .diff X Y)

/-- `⋃_a N_a`. -/
def T1t : Tm L := .tbl 1 ⊤ [0] (.fix (emp 1))
/-- `⋃_a N_a × N_a`. -/
def TEqt : Tm L := .tbl 1 ⊤ [0, 0] (.fix (emp 2))
/-- `⋃_{a ≠ b} N_a × N_b`. -/
def TNet : Tm L := .tbl 2 neF [0, 1] (.fix (emp 2))
/-- The table of a relation. -/
def TRt {l : ℕ} (r : L.Relations l) : Tm L := .tbl l (relF r) (List.finRange l) (.fix (emp l))

/-- The pieces of a symbol. -/
def lpieceT (j : ℕ) : (Σ l, (Lst L B).Relations l) → List (Tm L)
  | ⟨_, Sum.inl (Sum.inl r)⟩ => [pIT (TRt r) (.fix (.db (2 + j))), pIT (.fix (.db (2 + j))) (TRt r)]
  | _ => []

/-- The fixed pieces. -/
def fixedPieceTs : List (Tm L) :=
  [pIT T1t (.fix (.db 1)), pIT (.fix (.db 1)) T1t, pIT T1t (.fix (.db 0)),
    .prj [] (.bin .diff TEqt (.sel 1 2 TEqt)), .prj [] (.sel 1 2 TNet)]

/-- All pieces. -/
def pieceTs : List (Tm L) :=
  ((List.finRange (syms φ).length).flatMap fun j : Fin (syms φ).length => lpieceT (L := L) j (syms φ)[j]) ++
    fixedPieceTs

/-- The template of the expression. -/
noncomputable def mainT : Tm L :=
  .bin .prod (.fix (.ext 0)) (.bin .prod (.fix (trans (nm φ) φ))
    (.bin .diff (.prj [] (.pc (.fix (.const [])))) ((pieceTs φ).foldr (fun p acc => .bin .union p acc)
      (.fix (emp 0)))))

/-- The word specification of the schema part. -/
def preSpec : List (Seg L) :=
  (listToks .dbEntry .db ([1, 1] ++ (syms φ).map Sigma.fst)).map (fun t => .fx t none) ++
    [.ch 1 ⊤ [.tok .dbEntry .none, .tok (.bit .db true) .none] ] ++
    [.fx .accEntry none, .fx (.bit .acc true) none]

/-- The word specification of the produced instance. -/
noncomputable def specA : List (Seg L) := preSpec φ ++ (mainT φ).spec (c0 φ)

variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A]

theorem tuplesF_top_one :
    tuplesF (A := A) (⊤ : (L.sum Language.order).Formula (Fin 1)) = (sortedA A).map (fun a _ => a) := by
  classical
  unfold tuplesF
  rw [List.filter_eq_self.mpr (by intro a _; simp)]
  simp only [tuplesL, List.map_cons, List.map_nil]
  have : ∀ l : List A, l.flatMap (fun a => [(Fin.cons a Fin.elim0 : Fin 1 → A)]) = l.map (fun a _ => a) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.map_cons, ih, List.singleton_append]
      congr 1
      funext i; fin_cases i; rfl
  exact this _


theorem pcChain_eq (c : ℕ) : pcChain (L := L) A c (.const []) = pcE A c := by
  rw [pcChain, tuplesF_top_one, List.foldr_map]
  rfl

theorem inst_foldr_union (c : ℕ) (ps : List (Tm L)) (t : Tm L) :
    (ps.foldr (fun p acc => .bin .union p acc) t).inst A c = (ps.map (Tm.inst A c)).foldr .union (t.inst A c) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr_cons, Tm.inst, ih, List.map_cons]; rfl

theorem map_inst_pieceTs : (pieceTs φ).map (Tm.inst A (c0 φ)) = pieces φ A := by
  simp only [pieceTs, pieces, List.map_append, List.map_flatMap]
  congr 1
  congr 1; funext j
  generalize (syms φ)[j] = s
  rcases s with ⟨l, (r | o) | i⟩ <;> rfl

theorem inst_mainT : (mainT φ).inst A (c0 φ) = mainE φ A := by
  simp only [mainT, Tm.inst, inst_foldr_union, map_inst_pieceTs, pcChain_eq]
  rfl

end Proof
