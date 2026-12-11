import Proof.Correct
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# The reduction is computable in polynomial time
-/

namespace Proof
open Problem Cslib.Logic.PL Turing.MultiTapeTM

/-! ## Constructors of the output syntax -/

theorem mkAtom_pt : ComputableInPolyTime (fun t : ℕ × SRE × ℕ => (⟨t.1, t.2.1, t.2.2⟩ : SREAtom))
    (encPair encNat (encPair Spec.encSRE encNat)) Spec.encAtom :=
  ComputableInPolyTime.of_eq (fun _ => rfl)

theorem mkAtom' {γ : Type} {encIn : γ ↪ List Bool} {x1 : γ → ℕ} {x2 : γ → SRE} {x3 : γ → ℕ}
    (h1 : ComputableInPolyTime x1 encIn encNat) (h2 : ComputableInPolyTime x2 encIn Spec.encSRE)
    (h3 : ComputableInPolyTime x3 encIn encNat) :
    ComputableInPolyTime (fun x => SREAtom.mk (x1 x) (x2 x) (x3 x)) encIn Spec.encAtom := by
  have h23 : ComputableInPolyTime (fun x => (x2 x, x3 x)) encIn (encPair Spec.encSRE encNat) :=
    ComputableInPolyTime.pair (enc₁ := Spec.encSRE) (enc₂ := encNat) h2 h3
  have h123 : ComputableInPolyTime (fun x => (x1 x, x2 x, x3 x)) encIn
      (encPair encNat (encPair Spec.encSRE encNat)) :=
    ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encPair Spec.encSRE encNat) h1 h23
  have := ComputableInPolyTime.comp mkAtom_pt h123
  exact this

attribute [fun_prop] mkAtom'

theorem mkAlt_pt : ComputableInPolyTime (fun ls : List ℕ => [SREFactor.alt ls])
    (encList encNat) Spec.encSRE := by
  have h := ComputableInPolyTime.sumInr (α := ℕ) encNat (encList encNat)
  have h2 : ComputableInPolyTime (fun s : ℕ ⊕ List ℕ => Spec.factorEquiv.symm s)
      (encSum encNat (encList encNat)) Spec.encFactor :=
    ComputableInPolyTime.of_eq (fun s => by cases s <;> rfl)
  have h3 := ComputableInPolyTime.comp h2 h
  have h4 : ComputableInPolyTime (fun f : SREFactor => [f]) Spec.encFactor
      (encList Spec.encFactor) := by fun_prop
  exact ComputableInPolyTime.comp h4 h3

@[fun_prop]
theorem mkAlt' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => [SREFactor.alt (l x)]) encIn Spec.encSRE :=
  ComputableInPolyTime.comp mkAlt_pt hl

abbrev encTri : Tri ↪ List Bool := encPair encNat (encPair (encList encNat) encNat)

theorem toAtom_pt : ComputableInPolyTime toAtom encTri Spec.encAtom := by
  unfold toAtom
  fun_prop

abbrev encOp : Op ↪ List Bool := encPair encBool (encPair encBool (encPair encBool encBool))

abbrev encCon : Con ↪ List Bool := encPair encOp (encPair encNat (encPair encNat encNat))

theorem opLetters_pt : ComputableInPolyTime opLetters encOp (encList encNat) :=
  ComputableInPolyTime.of_finite _

theorem vid_pt {γ : Type} {encIn : γ ↪ List Bool} {t a b : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => vid (t x) (a x) (b x)) encIn encNat := by
  unfold vid
  fun_prop

theorem tvar_pt : ComputableInPolyTime (fun c : Con => tvar c.2.1 c.2.2.1 c.2.2.2) encCon encNat := by
  unfold tvar vid
  have hx : ComputableInPolyTime (fun c : Con => c.2.1) encCon encNat := by fun_prop
  have hy : ComputableInPolyTime (fun c : Con => c.2.2.1) encCon encNat := by fun_prop
  have hz : ComputableInPolyTime (fun c : Con => c.2.2.2) encCon encNat := by fun_prop
  have h1 := ComputableInPolyTime.binary_pair' hy hz
  have h2 := ComputableInPolyTime.binary_pair' hx h1
  have h3 := ComputableInPolyTime.binary_pair' (ComputableInPolyTime.const (encIn := encCon) (encOut := encNat) 3) h2
  fun_prop

theorem tri_pt {γ : Type} {encIn : γ ↪ List Bool} {a : γ → ℕ} {b : γ → List ℕ} {d : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn (encList encNat))
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => ((a x, b x, d x) : Tri)) encIn encTri := by
  have h1 : ComputableInPolyTime (fun x => (b x, d x)) encIn (encPair (encList encNat) encNat) :=
    ComputableInPolyTime.pair (enc₁ := encList encNat) (enc₂ := encNat) hb hd
  have h2 : ComputableInPolyTime (fun x => (a x, b x, d x)) encIn encTri :=
    ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encPair (encList encNat) encNat) ha h1
  exact h2

theorem conTris_pt : ComputableInPolyTime conTris encCon (encList encTri) := by
  have hw := tvar_pt
  have hx : ComputableInPolyTime (fun c : Con => c.2.1) encCon encNat := by fun_prop
  have hy : ComputableInPolyTime (fun c : Con => c.2.2.1) encCon encNat := by fun_prop
  have hz : ComputableInPolyTime (fun c : Con => c.2.2.2) encCon encNat := by fun_prop
  have hop : ComputableInPolyTime (fun c : Con => c.1) encCon encOp := by fun_prop
  have hl1 : ComputableInPolyTime (fun c : Con => 0 :: opLetters c.1) encCon (encList encNat) := by
    have := ComputableInPolyTime.comp opLetters_pt hop
    fun_prop
  have hl2 : ComputableInPolyTime (fun _ : Con => 0 :: role1) encCon (encList encNat) :=
    ComputableInPolyTime.const _
  have hl3 : ComputableInPolyTime (fun _ : Con => 0 :: role2) encCon (encList encNat) :=
    ComputableInPolyTime.const _
  have t1 := tri_pt hw hl1 hx
  have t2 := tri_pt hw hl2 hy
  have t3 := tri_pt hw hl3 hz
  have hnil : ComputableInPolyTime (fun _ : Con => ([] : List Tri)) encCon (encList encTri) :=
    ComputableInPolyTime.const _
  have := ComputableInPolyTime.cons' t1 (ComputableInPolyTime.cons' t2
    (ComputableInPolyTime.cons' t3 hnil))
  exact this

theorem lin_pt (a b : ℕ) : ComputableInPolyTime (fun i : ℕ => a + b * i) encNat encNat := by
  fun_prop

theorem vidI_pt (t : ℕ) : ComputableInPolyTime (fun i : ℕ => vid t i 0) encNat encNat :=
  vid_pt (ComputableInPolyTime.const _) ComputableInPolyTime.id' (ComputableInPolyTime.const _)

theorem readerTris2_pt : ComputableInPolyTime readerTris2 encNat (encList encTri) := by
  unfold readerTris2
  have h0 : ComputableInPolyTime (fun _ : ℕ => 0) encNat encNat := ComputableInPolyTime.const _
  have hnilN : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encNat (encList encNat) :=
    ComputableInPolyTime.const _
  have l3 : ∀ a b : ℕ, ComputableInPolyTime (fun i : ℕ => [0, a + 8 * i, b + 8 * i]) encNat
      (encList encNat) := fun a b =>
    ComputableInPolyTime.cons' h0 (ComputableInPolyTime.cons' (lin_pt a 8)
      (ComputableInPolyTime.cons' (lin_pt b 8) hnilN))
  have hbv : ComputableInPolyTime (fun i : ℕ => bv i) encNat encNat := vidI_pt 0
  have t1 := tri_pt (vidI_pt 4) (l3 25 29) (vidI_pt 5)
  have t2 := tri_pt (vidI_pt 4) (l3 27 30) hbv
  have t3 := tri_pt (vidI_pt 6) (l3 26 31) (vidI_pt 7)
  have t4 := tri_pt (vidI_pt 6) (l3 28 32) hbv
  have hnil : ComputableInPolyTime (fun _ : ℕ => ([] : List Tri)) encNat (encList encTri) :=
    ComputableInPolyTime.const _
  have := ComputableInPolyTime.cons' t1 (ComputableInPolyTime.cons' t2
    (ComputableInPolyTime.cons' t3 (ComputableInPolyTime.cons' t4 hnil)))
  exact this

/-! ## `D1` -/

def readerList (i : ℕ) : List Tri :=
  [(22 + 6 * i, [25 + 8 * i, 26 + 8 * i], 4), (22 + 6 * i, [27 + 8 * i], 0),
   (22 + 6 * i, [28 + 8 * i], 2), (24 + 6 * i, [29 + 8 * i], 4), (24 + 6 * i, [30 + 8 * i], 2),
   (26 + 6 * i, [31 + 8 * i], 4), (26 + 6 * i, [32 + 8 * i], 0)]

def D1' (n1 : ℕ) : List Tri := (List.range 24).map tableTri ++ (List.range n1).flatMap readerList

theorem readers_eq (n : ℕ) :
    (List.range (7 * n)).map (fun k => atom1 (24 + k)) = (List.range n).flatMap readerList := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 7 * (n + 1) = 7 * n + 7 by ring, List.range_add, List.map_append, ih,
      List.range_succ (n := n), List.flatMap_append, List.flatMap_singleton, List.map_map]
    congr 1
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, Function.comp_apply]
    rw [show 24 + (7 * n + 0) = 24 + 7 * n + 0 by ring, show 24 + (7 * n + 1) = 24 + 7 * n + 1 by ring,
      show 24 + (7 * n + 2) = 24 + 7 * n + 2 by ring, show 24 + (7 * n + 3) = 24 + 7 * n + 3 by ring,
      show 24 + (7 * n + 4) = 24 + 7 * n + 4 by ring, show 24 + (7 * n + 5) = 24 + 7 * n + 5 by ring,
      show 24 + (7 * n + 6) = 24 + 7 * n + 6 by ring]
    simp only [atom1_reader n _ (by norm_num : (0 : ℕ) < 7), atom1_reader n _ (by norm_num : (1 : ℕ) < 7),
      atom1_reader n _ (by norm_num : (2 : ℕ) < 7), atom1_reader n _ (by norm_num : (3 : ℕ) < 7),
      atom1_reader n _ (by norm_num : (4 : ℕ) < 7), atom1_reader n _ (by norm_num : (5 : ℕ) < 7),
      atom1_reader n _ (by norm_num : (6 : ℕ) < 7),
      readerTri_eq n _ (by norm_num : (0 : ℕ) < 7), readerTri_eq n _ (by norm_num : (1 : ℕ) < 7),
      readerTri_eq n _ (by norm_num : (2 : ℕ) < 7), readerTri_eq n _ (by norm_num : (3 : ℕ) < 7),
      readerTri_eq n _ (by norm_num : (4 : ℕ) < 7), readerTri_eq n _ (by norm_num : (5 : ℕ) < 7),
      readerTri_eq n _ (by norm_num : (6 : ℕ) < 7)]
    simp [readerList]

theorem D1_eq (n1 : ℕ) : D1 n1 = D1' n1 := by
  unfold D1 D1'
  rw [List.range_add, List.map_append, List.map_map]
  have h1 : (List.range 24).map atom1 = (List.range 24).map tableTri :=
    List.map_congr_left fun j hj => atom1_lt (List.mem_range.1 hj)
  rw [h1, ← readers_eq n1]
  rfl

theorem range_binary' : ComputableInPolyTime List.range encUnary (encList encNat) := by
  simpa [Function.comp_def] using
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      ComputableInPolyTime.range

theorem readerList_pt : ComputableInPolyTime readerList encNat (encList encTri) := by
  unfold readerList
  have hnilN : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encNat (encList encNat) :=
    ComputableInPolyTime.const _
  have l1 : ∀ a : ℕ, ComputableInPolyTime (fun i : ℕ => [a + 8 * i]) encNat (encList encNat) :=
    fun a => ComputableInPolyTime.cons' (lin_pt a 8) hnilN
  have l2 : ComputableInPolyTime (fun i : ℕ => [25 + 8 * i, 26 + 8 * i]) encNat (encList encNat) :=
    ComputableInPolyTime.cons' (lin_pt 25 8) (l1 26)
  have c : ∀ a : ℕ, ComputableInPolyTime (fun _ : ℕ => a) encNat encNat :=
    fun a => ComputableInPolyTime.const _
  have t1 := tri_pt (lin_pt 22 6) l2 (c 4)
  have t2 := tri_pt (lin_pt 22 6) (l1 27) (c 0)
  have t3 := tri_pt (lin_pt 22 6) (l1 28) (c 2)
  have t4 := tri_pt (lin_pt 24 6) (l1 29) (c 4)
  have t5 := tri_pt (lin_pt 24 6) (l1 30) (c 2)
  have t6 := tri_pt (lin_pt 26 6) (l1 31) (c 4)
  have t7 := tri_pt (lin_pt 26 6) (l1 32) (c 0)
  have hnil : ComputableInPolyTime (fun _ : ℕ => ([] : List Tri)) encNat (encList encTri) :=
    ComputableInPolyTime.const _
  have := ComputableInPolyTime.cons' t1 (ComputableInPolyTime.cons' t2
    (ComputableInPolyTime.cons' t3 (ComputableInPolyTime.cons' t4 (ComputableInPolyTime.cons' t5
    (ComputableInPolyTime.cons' t6 (ComputableInPolyTime.cons' t7 hnil))))))
  exact this

theorem flatMap_range_pt {f : ℕ → List Tri} (hf : ComputableInPolyTime f encNat (encList encTri)) :
    ComputableInPolyTime (fun n => (List.range n).flatMap f) encUnary (encList encTri) := by
  have h1 := (ComputableInPolyTime.map hf).comp range_binary'
  have h2 := (ComputableInPolyTime.flatten encTri).comp h1
  simpa [Function.comp_def, List.flatMap] using h2

theorem D1_pt : ComputableInPolyTime D1 encUnary (encList encTri) := by
  have h : D1 = D1' := funext D1_eq
  rw [h]
  unfold D1'
  have h1 : ComputableInPolyTime (fun _ : ℕ => (List.range 24).map tableTri) encUnary
      (encList encTri) := ComputableInPolyTime.const _
  have h2 := flatMap_range_pt readerList_pt
  have := ComputableInPolyTime.listAppend' h1 h2
  exact this

/-! ## Constraints -/

theorem ite_prop {γ β : Type} {encIn : γ ↪ List Bool} {enc : β ↪ List Bool} {P : γ → Prop}
    [DecidablePred P] {f g : γ → β}
    (hc : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hf : ComputableInPolyTime f encIn enc) (hg : ComputableInPolyTime g encIn enc) :
    ComputableInPolyTime (fun x => if P x then f x else g x) encIn enc := by
  have := ComputableInPolyTime.ite hc hf hg
  simpa using this

theorem con_pt {γ : Type} {encIn : γ ↪ List Bool} (o : Op) {a b c : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => ((o, a x, b x, c x) : Con)) encIn encCon := by
  have h1 : ComputableInPolyTime (fun x => (b x, c x)) encIn (encPair encNat encNat) :=
    ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat) hb hc
  have h2 : ComputableInPolyTime (fun x => (a x, b x, c x)) encIn
      (encPair encNat (encPair encNat encNat)) :=
    ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encPair encNat encNat) ha h1
  have h0 : ComputableInPolyTime (fun _ : γ => o) encIn encOp := ComputableInPolyTime.const _
  have h3 : ComputableInPolyTime (fun x => (o, a x, b x, c x)) encIn encCon :=
    ComputableInPolyTime.pair (enc₁ := encOp) (enc₂ := encPair encNat (encPair encNat encNat))
      h0 h2
  exact h3

theorem vidU_pt {γ : Type} {encIn : γ ↪ List Bool} (t : ℕ) {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => vid t (a x) (b x)) encIn encNat :=
  vid_pt (ComputableInPolyTime.const _) (ComputableInPolyTime.unary_to_binary.comp ha)
    (ComputableInPolyTime.unary_to_binary.comp hb)

abbrev encCIn : (List ℕ × ℕ × ℕ) ↪ List Bool := encPair (encList encNat) (encPair encUnary encNat)

theorem chainStep_pt : ComputableInPolyTime
    (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) => chainStep p.1.2.1 p.1.2.2 p.2)
    (encPair encCIn (encPair encNat encUnary)) encCon := by
  unfold chainStep bv cv
  have hj : ComputableInPolyTime (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) => p.1.2.1)
      (encPair encCIn (encPair encNat encUnary)) encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) => p.1.2.2)
      (encPair encCIn (encPair encNat encUnary)) encNat := by fun_prop
  have hx : ComputableInPolyTime (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) => p.2.1)
      (encPair encCIn (encPair encNat encUnary)) encNat := by fun_prop
  have hi : ComputableInPolyTime (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) => p.2.2)
      (encPair encCIn (encPair encNat encUnary)) encUnary := by fun_prop
  have hi1 : ComputableInPolyTime (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) => p.2.2 + 1)
      (encPair encCIn (encPair encNat encUnary)) encUnary := by fun_prop
  have h0 : ComputableInPolyTime (fun _ : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) => 0)
      (encPair encCIn (encPair encNat encUnary)) encUnary := ComputableInPolyTime.const _
  have hs := ite_prop (P := fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ) => p.2.1 = p.1.2.2)
    (ComputableInPolyTime.decide_eq' hx hv) (vidU_pt 0 hi h0) (vidU_pt 1 hj hi)
  have := con_pt opCopy hs hs (vidU_pt 1 hj hi1)
  exact this

theorem chainCons_pt : ComputableInPolyTime (fun t : List ℕ × ℕ × ℕ => chainCons t.1 t.2.1 t.2.2)
    encCIn (encList encCon) := by
  unfold chainCons cv
  have hj : ComputableInPolyTime (fun t : List ℕ × ℕ × ℕ => t.2.1) encCIn encUnary := by fun_prop
  have h0 : ComputableInPolyTime (fun _ : List ℕ × ℕ × ℕ => 0) encCIn encUnary :=
    ComputableInPolyTime.const _
  have hc0 := con_pt opF (vidU_pt 1 hj h0) (vidU_pt 1 hj h0) (vidU_pt 1 hj h0)
  have hL : ComputableInPolyTime (fun t : List ℕ × ℕ × ℕ => t.1.zipIdx) encCIn
      (encList (encPair encNat encUnary)) := by fun_prop
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (t : List ℕ × ℕ × ℕ) q => chainStep t.2.1 t.2.2 q) hL chainStep_pt
  have := ComputableInPolyTime.cons' hc0 hmap
  exact this

abbrev encGIn : (ℕ × ℕ × ℕ × QBF.Kind) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary Cslib.Complexity.TQBF.encKind))

theorem gridCon_pt : ComputableInPolyTime
    (fun t : ℕ × ℕ × ℕ × QBF.Kind => gridCon t.1 t.2.1 t.2.2.1 t.2.2.2) encGIn encCon := by
  have hk : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × QBF.Kind => t.2.2.2) encGIn
      Cslib.Complexity.TQBF.encKind := by fun_prop
  have hnL : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × QBF.Kind => t.1) encGIn encUnary := by
    fun_prop
  have hj : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × QBF.Kind => t.2.1) encGIn encUnary := by
    fun_prop
  have hp : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × QBF.Kind => t.2.2.1) encGIn encUnary := by
    fun_prop
  have hj1 : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × QBF.Kind => t.2.1 + 1) encGIn encUnary := by
    fun_prop
  have hpm : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × QBF.Kind => t.2.2.1 - 1) encGIn
      encUnary := by fun_prop
  have hpp : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × QBF.Kind => t.2.2.1 + 1) encGIn
      encUnary := by fun_prop
  have h0 : ComputableInPolyTime (fun _ : ℕ × ℕ × ℕ × QBF.Kind => 0) encGIn encUnary :=
    ComputableInPolyTime.const _
  have hc : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ × QBF.Kind => decide (t.2.2.1 = 0)) encGIn
      encBool := ComputableInPolyTime.decide_eq' hp h0
  have cvN := vidU_pt 1 hj hnL
  have gvP := vidU_pt 2 hj hp
  have gvM := vidU_pt 2 hj hpm
  have gvS := vidU_pt 2 hj hpp
  have gvO := vidU_pt 2 hj1 hp
  refine ComputableInPolyTime.finite_cases (tagEncoding := Cslib.Complexity.TQBF.encKind)
    (tag := fun t : ℕ × ℕ × ℕ × QBF.Kind => t.2.2.2)
    (branch := fun k t => gridCon t.1 t.2.1 t.2.2.1 k) hk fun k => ?_
  cases k <;> simp only [gridCon]
  · exact ite_prop hc (con_pt opCopy cvN cvN gvO) (con_pt opCopy gvM gvM gvO)
  · exact ite_prop hc (con_pt opT gvP gvP gvO) (con_pt opCopy gvM gvM gvO)
  · exact ite_prop hc (con_pt opF gvP gvP gvO) (con_pt opCopy gvM gvM gvO)
  · exact ite_prop hc (con_pt opNot gvP gvP gvO) (con_pt opCopy gvP gvP gvO)
  · exact ite_prop hc (con_pt opAnd gvP gvS gvO) (con_pt opCopy gvS gvS gvO)
  · exact ite_prop hc (con_pt opOr gvP gvS gvO) (con_pt opCopy gvS gvS gvO)
  · exact con_pt opCopy gvP gvP gvO
  · exact con_pt opCopy gvP gvP gvO

abbrev encTok : (QBF.Kind × ℕ) ↪ List Bool := Cslib.Complexity.TQBF.encToken

abbrev encAIn : (List ℕ × List (QBF.Kind × ℕ)) ↪ List Bool :=
  encPair (encList encNat) (encList encTok)

abbrev Ain := List ℕ × List (QBF.Kind × ℕ)

theorem allCons_pt : ComputableInPolyTime (fun x : Ain => allCons x.1 x.2) encAIn
    (encList encCon) := by
  unfold allCons
  have hz : ComputableInPolyTime (fun x : Ain => x.2.zipIdx) encAIn
      (encList (encPair encTok encUnary)) := by fun_prop
  -- chains
  have hA : ComputableInPolyTime (fun x : Ain => x.2.zipIdx.flatMap fun q => chainCons x.1 q.2 q.1.2)
      encAIn (encList encCon) := by
    have hin : ComputableInPolyTime (fun p : Ain × ((QBF.Kind × ℕ) × ℕ) => (p.1.1, p.2.2, p.2.1.2))
        (encPair encAIn (encPair encTok encUnary)) encCIn := by fun_prop
    have := ComputableInPolyTime.comp chainCons_pt hin
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (x : Ain) (q : (QBF.Kind × ℕ) × ℕ) => chainCons x.1 q.2 q.1.2) hz this
  -- grid
  have hB : ComputableInPolyTime (fun x : Ain => x.2.zipIdx.flatMap fun q =>
      (List.range (x.2.length + 1)).map fun p => gridCon x.1.length q.2 p q.1.1)
      encAIn (encList encCon) := by
    have hr : ComputableInPolyTime (fun y : Ain × ((QBF.Kind × ℕ) × ℕ) =>
        List.range (y.1.2.length + 1)) (encPair encAIn (encPair encTok encUnary))
        (encList encUnary) := by fun_prop
    have hin : ComputableInPolyTime (fun z : (Ain × ((QBF.Kind × ℕ) × ℕ)) × ℕ =>
        (z.1.1.1.length, z.1.2.2, z.2, z.1.2.1.1))
        (encPair (encPair encAIn (encPair encTok encUnary)) encUnary) encGIn := by fun_prop
    have hg := ComputableInPolyTime.comp gridCon_pt hin
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (y : Ain × ((QBF.Kind × ℕ) × ℕ)) (p : ℕ) => gridCon y.1.1.length y.2.2 p y.2.1.1)
      hr hg
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (x : Ain) (q : (QBF.Kind × ℕ) × ℕ) =>
        (List.range (x.2.length + 1)).map fun p => gridCon x.1.length q.2 p q.1.1) hz hmap
  -- final constraint
  have hC : ComputableInPolyTime (fun x : Ain =>
      [((opF, gv x.2.length 0, gv x.2.length 0, gv x.2.length 0) : Con)]) encAIn
      (encList encCon) := by
    have hm : ComputableInPolyTime (fun x : Ain => x.2.length) encAIn encUnary := by fun_prop
    have h0 : ComputableInPolyTime (fun _ : Ain => 0) encAIn encUnary :=
      ComputableInPolyTime.const _
    have hg := vidU_pt 2 hm h0
    have hcon := con_pt opF hg hg hg
    have hnil : ComputableInPolyTime (fun _ : Ain => ([] : List Con)) encAIn (encList encCon) :=
      ComputableInPolyTime.const _
    have := ComputableInPolyTime.cons' hcon hnil
    exact this
  have := ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hA hB) hC
  exact this

/-! ## The whole reduction -/

theorem mkInst_pt : ComputableInPolyTime (fun t : ℕ × List SRECRPQ × ℕ => (⟨t.1, t.2.1, t.2.2⟩ : Instance))
    (encPair encUnary (encPair (encList Spec.encCRPQ) encNat)) Spec.enc :=
  ComputableInPolyTime.of_eq (fun _ => rfl)

theorem mkSRECRPQ_pt : ComputableInPolyTime (fun t : List ℕ × List SREAtom => (⟨t.1, t.2⟩ : SRECRPQ))
    (encPair (encList encNat) (encList Spec.encAtom)) Spec.encCRPQ :=
  ComputableInPolyTime.of_eq (fun _ => rfl)

theorem tokens_pt : ComputableInPolyTime QBF.tokens Cslib.Complexity.encQBF (encList encTok) :=
  ComputableInPolyTime.of_eq (fun _ => rfl)

theorem D1_length (n1 : ℕ) : (D1 n1).length = 24 + 7 * n1 := by simp [D1]

theorem reduce_eq (P : Cslib.Complexity.PrenexQBF) : reduce P =
    ⟨alpha (nOne P), [⟨[], (D1 (nOne P) ++ D2 (nOne P) P.blocks.flatten
      P.matrix.tokens.reverse).map toAtom⟩], 24 + 7 * nOne P⟩ := by
  simp [reduce, mkInstance, mkCRPQ, D1_length]

theorem reduce_pt : ComputableInPolyTime reduce Cslib.Complexity.encPrenexQBF Spec.enc := by
  have hn1 : ComputableInPolyTime nOne Cslib.Complexity.encPrenexQBF encUnary := by
    unfold nOne; fun_prop
  have hL : ComputableInPolyTime (fun P : Cslib.Complexity.PrenexQBF => P.blocks.flatten)
      Cslib.Complexity.encPrenexQBF (encList encNat) := by fun_prop
  have hM : ComputableInPolyTime (fun P : Cslib.Complexity.PrenexQBF => P.matrix)
      Cslib.Complexity.encPrenexQBF Cslib.Complexity.encQBF := by fun_prop
  have htoks0 := ComputableInPolyTime.comp tokens_pt hM
  have htoks : ComputableInPolyTime (fun P : Cslib.Complexity.PrenexQBF => P.matrix.tokens.reverse)
      Cslib.Complexity.encPrenexQBF (encList encTok) := by
    have := (ComputableInPolyTime.listReverse encTok).comp htoks0
    exact this
  have hin : ComputableInPolyTime (fun P : Cslib.Complexity.PrenexQBF =>
      (P.blocks.flatten, P.matrix.tokens.reverse)) Cslib.Complexity.encPrenexQBF encAIn :=
    ComputableInPolyTime.pair (enc₁ := encList encNat) (enc₂ := encList encTok) hL htoks
  have hcons := ComputableInPolyTime.comp allCons_pt hin
  have hcT := (ComputableInPolyTime.flatten encTri).comp
    ((ComputableInPolyTime.map conTris_pt).comp hcons)
  have hrd := ComputableInPolyTime.comp (flatMap_range_pt readerTris2_pt) hn1
  have hD2 : ComputableInPolyTime (fun P : Cslib.Complexity.PrenexQBF =>
      D2 (nOne P) P.blocks.flatten P.matrix.tokens.reverse) Cslib.Complexity.encPrenexQBF
      (encList encTri) := by
    unfold D2
    have := ComputableInPolyTime.listAppend' hcT hrd
    simpa [Function.comp_def, List.flatMap] using this
  have hD1 := ComputableInPolyTime.comp D1_pt hn1
  have hatoms := (ComputableInPolyTime.map toAtom_pt).comp (ComputableInPolyTime.listAppend' hD1 hD2)
  have hnil : ComputableInPolyTime (fun _ : Cslib.Complexity.PrenexQBF => ([] : List ℕ))
      Cslib.Complexity.encPrenexQBF (encList encNat) := ComputableInPolyTime.const _
  have hq := ComputableInPolyTime.comp mkSRECRPQ_pt
    (ComputableInPolyTime.pair (enc₁ := encList encNat) (enc₂ := encList Spec.encAtom)
      (enc := encPair (encList encNat) (encList Spec.encAtom)) hnil hatoms)
  have hqs : ComputableInPolyTime (fun P : Cslib.Complexity.PrenexQBF =>
      [(⟨[], (D1 (nOne P) ++ D2 (nOne P) P.blocks.flatten P.matrix.tokens.reverse).map toAtom⟩ :
        SRECRPQ)]) Cslib.Complexity.encPrenexQBF (encList Spec.encCRPQ) := by
    have hnil' : ComputableInPolyTime (fun _ : Cslib.Complexity.PrenexQBF => ([] : List SRECRPQ))
        Cslib.Complexity.encPrenexQBF (encList Spec.encCRPQ) := ComputableInPolyTime.const _
    have := ComputableInPolyTime.cons' hq hnil'
    exact this
  have hal : ComputableInPolyTime (fun P : Cslib.Complexity.PrenexQBF => alpha (nOne P))
      Cslib.Complexity.encPrenexQBF encUnary := by
    unfold alpha; fun_prop
  have hk : ComputableInPolyTime (fun P : Cslib.Complexity.PrenexQBF => 24 + 7 * nOne P)
      Cslib.Complexity.encPrenexQBF encNat := by fun_prop
  have h2 := ComputableInPolyTime.pair (enc₁ := encList Spec.encCRPQ) (enc₂ := encNat)
    (enc := encPair (encList Spec.encCRPQ) encNat) hqs hk
  have h3 := ComputableInPolyTime.pair (enc₁ := encUnary)
    (enc₂ := encPair (encList Spec.encCRPQ) encNat)
    (enc := encPair encUnary (encPair (encList Spec.encCRPQ) encNat)) hal h2
  have h4 := ComputableInPolyTime.comp mkInst_pt h3
  have heq : reduce = fun P => reduce P := rfl
  rw [heq]
  simp only [reduce_eq]
  exact h4

end Proof
