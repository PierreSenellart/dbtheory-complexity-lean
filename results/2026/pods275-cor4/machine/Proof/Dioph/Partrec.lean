import Mathlib
import Proof.Dioph.BQT

/-!
# Partial recursive functions have Diophantine graphs (DPRM theorem, ℕ →. ℕ form)

Consequently the domain of the universal partial recursive function, an undecidable set,
is Diophantine.
-/

open Dioph Function Vector3 Fin2
open scoped Vector3

namespace DPRM

local infixr:67 " ::ₒ " => Option.elim'
local infixr:65 " ⊗ " => Sum.elim

theorem mem_fmap {α β : Type} {f : α → β} {o : Part α} {b : β} :
    b ∈ f <$> o ↔ ∃ a ∈ o, f a = b :=
  Part.mem_map_iff f

/-- The graph of `f` is Diophantine. -/
def GDioph (f : ℕ →. ℕ) : Prop := Dioph {v : Vector3 ℕ 2 | v &1 ∈ f (v &0)}

theorem GDioph.comp {α : Type} {f : ℕ →. ℕ} (hf : GDioph f) {g h : (α → ℕ) → ℕ}
    (dg : DiophFn g) (dh : DiophFn h) : Dioph {v | h v ∈ f (g v)} :=
  dioph_comp2 (S := fun a b => b ∈ f a) dg dh hf

theorem pair_dioph_vec : DiophFn fun v : Vector3 ℕ 2 => Nat.pair (v &0) (v &1) := by
  refine (diophFn_vec _).2 (Dioph.ext ((D&1 D< D&2 D∧ D&0 D= D&2 D* D&2 D+ D&1) D∨
    (D&2 D≤ D&1 D∧ D&0 D= D&1 D* D&1 D+ D&1 D+ D&2)) fun v => ?_)
  show (v &1 < v &2 ∧ v &0 = v &2 * v &2 + v &1) ∨ (v &2 ≤ v &1 ∧ v &0 = v &1 * v &1 + v &1 + v &2)
    ↔ Nat.pair (v &1) (v &2) = v &0
  unfold Nat.pair
  split_ifs with h <;> omega

theorem pair_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) :=
  diophFn_comp2 df dg pair_dioph_vec

theorem unpair1_dioph_vec : DiophFn fun v : Vector3 ℕ 1 => (v &0).unpair.1 := by
  have hS : Dioph {u : Vector3 ℕ 3 | u &2 = Nat.pair (u &1) (u &0)} :=
    Dioph.ext (eq_dioph (D&2) (pair_dioph (D&1) (D&0))) fun u => Iff.rfl
  refine (diophFn_vec _).2 (Dioph.ext ((D∃) 2 hS) fun v => ?_)
  show (∃ b, v &1 = Nat.pair (v &0) b) ↔ (v &1).unpair.1 = v &0
  constructor
  · rintro ⟨b, hb⟩; rw [hb, Nat.unpair_pair]
  · intro h; exact ⟨(v &1).unpair.2, by rw [← h, Nat.pair_unpair]⟩

theorem unpair2_dioph_vec : DiophFn fun v : Vector3 ℕ 1 => (v &0).unpair.2 := by
  have hS : Dioph {u : Vector3 ℕ 3 | u &2 = Nat.pair (u &0) (u &1)} :=
    Dioph.ext (eq_dioph (D&2) (pair_dioph (D&0) (D&1))) fun u => Iff.rfl
  refine (diophFn_vec _).2 (Dioph.ext ((D∃) 2 hS) fun v => ?_)
  show (∃ a, v &1 = Nat.pair a (v &0)) ↔ (v &1).unpair.2 = v &0
  constructor
  · rintro ⟨b, hb⟩; rw [hb, Nat.unpair_pair]
  · intro h; exact ⟨(v &1).unpair.1, by rw [← h, Nat.pair_unpair]⟩

theorem unpair1_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).unpair.1 :=
  diophFn_comp unpair1_dioph_vec [f] df

theorem unpair2_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).unpair.2 :=
  diophFn_comp unpair2_dioph_vec [f] df

theorem beta_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.beta (f v) (g v) :=
  mod_dioph (unpair1_dioph df)
    (add_dioph (mul_dioph (add_dioph dg (const_dioph 1)) (unpair2_dioph df)) (const_dioph 1))

/-- Characterization of primitive recursion by a finite sequence. -/
theorem prec_mem_iff_seq (f g : ℕ →. ℕ) (a : ℕ) : ∀ (n z : ℕ),
    z ∈ (Nat.rec (f a) (fun y IH => IH >>= fun i => g (Nat.pair a (Nat.pair y i))) n : Part ℕ) ↔
    ∃ s : ℕ → ℕ, s 0 ∈ f a ∧ (∀ i < n, s (i + 1) ∈ g (Nat.pair a (Nat.pair i (s i)))) ∧ z = s n
  | 0, z => by
    constructor
    · intro h; exact ⟨fun _ => z, h, fun i hi => absurd hi (Nat.not_lt_zero _), rfl⟩
    · rintro ⟨s, h0, -, rfl⟩; exact h0
  | n + 1, z => by
    constructor
    · intro h
      obtain ⟨i, hi, hz⟩ := Part.mem_bind_iff.mp h
      obtain ⟨s, h0, hs, rfl⟩ := (prec_mem_iff_seq f g a n i).mp hi
      refine ⟨fun j => if j ≤ n then s j else z, by simpa using h0, fun j hj => ?_, by simp⟩
      by_cases hjn : j + 1 ≤ n
      · simp only [hjn, ite_true, show j ≤ n by omega]
        exact hs j (by omega)
      · have : j = n := by omega
        subst this
        simpa using hz
    · rintro ⟨s, h0, hs, rfl⟩
      exact Part.mem_bind_iff.mpr ⟨s n, (prec_mem_iff_seq f g a n (s n)).mpr
        ⟨s, h0, fun i hi => hs i (by omega), rfl⟩, hs n (by omega)⟩

theorem prec_mem_iff_beta (f g : ℕ →. ℕ) (a n z : ℕ) :
    z ∈ (Nat.rec (f a) (fun y IH => IH >>= fun i => g (Nat.pair a (Nat.pair y i))) n : Part ℕ) ↔
    ∃ s : ℕ, Nat.beta s 0 ∈ f a ∧
      (∀ i < n, Nat.beta s (i + 1) ∈ g (Nat.pair a (Nat.pair i (Nat.beta s i)))) ∧
      z = Nat.beta s n := by
  rw [prec_mem_iff_seq]
  constructor
  · rintro ⟨s, h0, hs, rfl⟩
    let l : List ℕ := List.ofFn fun i : Fin (n + 1) => s i
    have hb : ∀ i ≤ n, Nat.beta (Nat.unbeta l) i = s i := by
      intro i hi
      have := Nat.beta_unbeta_coe l ⟨i, by simp [l]; omega⟩
      simp only [l, Fin.getElem_fin, List.getElem_ofFn] at this
      exact this
    refine ⟨Nat.unbeta l, by rw [hb 0 (by omega)]; exact h0, fun i hi => ?_, by rw [hb n le_rfl]⟩
    rw [hb i (by omega), hb (i + 1) (by omega)]
    exact hs i hi
  · rintro ⟨s, h0, hs, rfl⟩
    exact ⟨Nat.beta s, h0, hs, rfl⟩

theorem rfind_mem_iff (f : ℕ →. ℕ) (a z : ℕ) :
    z ∈ Nat.rfind (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)) ↔
      0 ∈ f (Nat.pair a z) ∧ ∀ m < z, ∃ w ∈ f (Nat.pair a m), w ≠ 0 := by
  refine Nat.mem_rfind.trans ?_
  simp only [mem_fmap, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h2⟩
    exact ⟨hw, fun m hm => h2 hm⟩
  · rintro ⟨h0, h2⟩
    exact ⟨⟨0, h0, rfl⟩, fun {m} hm => h2 m hm⟩

/-- **DPRM** (for partial recursive functions `ℕ →. ℕ`): graphs are Diophantine. -/
theorem partrec_gdioph {f : ℕ →. ℕ} (hf : Nat.Partrec f) : GDioph f := by
  induction hf with
  | zero =>
    exact Dioph.ext (D&1 D= D.0) fun v => by
      show v &1 = 0 ↔ v &1 ∈ (pure 0 : Part ℕ)
      simp
  | succ =>
    exact Dioph.ext (D&1 D= D&0 D+ D.1) fun v => by
      show v &1 = v &0 + 1 ↔ v &1 ∈ Part.some (Nat.succ (v &0))
      simp
  | left =>
    exact Dioph.ext (D&1 D= unpair1_dioph (D&0)) fun v => by
      show v &1 = (v &0).unpair.1 ↔ v &1 ∈ Part.some ((v &0).unpair.1)
      simp
  | right =>
    exact Dioph.ext (D&1 D= unpair2_dioph (D&0)) fun v => by
      show v &1 = (v &0).unpair.2 ↔ v &1 ∈ Part.some ((v &0).unpair.2)
      simp
  | @pair f g _ _ ihf ihg =>
    have hS : Dioph {u : Vector3 ℕ 4 | u &1 ∈ f (u &2) ∧ u &0 ∈ g (u &2) ∧
        u &3 = Nat.pair (u &1) (u &0)} :=
      Dioph.ext (ihf.comp (D&2) (D&1) D∧ ihg.comp (D&2) (D&0) D∧
        (D&3 D= pair_dioph (D&1) (D&0))) fun u => Iff.rfl
    refine Dioph.ext ((D∃) 2 ((D∃) 3 hS)) fun v => ?_
    show (∃ a b, a ∈ f (v &0) ∧ b ∈ g (v &0) ∧ v &1 = Nat.pair a b) ↔
      v &1 ∈ (Nat.pair <$> f (v &0) <*> g (v &0))
    simp only [Seq.seq, Part.mem_bind_iff, mem_fmap, Part.mem_map_iff]
    constructor
    · rintro ⟨a, b, ha, hb, h⟩; exact ⟨_, ⟨a, ha, rfl⟩, b, hb, h.symm⟩
    · rintro ⟨φ, ⟨a, ha, rfl⟩, b, hb, h⟩; exact ⟨a, b, ha, hb, h.symm⟩
  | @comp f g _ _ ihf ihg =>
    have hS : Dioph {u : Vector3 ℕ 3 | u &0 ∈ g (u &1) ∧ u &2 ∈ f (u &0)} :=
      Dioph.ext (ihg.comp (D&1) (D&0) D∧ ihf.comp (D&0) (D&2)) fun u => Iff.rfl
    refine Dioph.ext ((D∃) 2 hS) fun v => ?_
    show (∃ z, z ∈ g (v &0) ∧ v &1 ∈ f z) ↔ v &1 ∈ (g (v &0) >>= f)
    exact Part.mem_bind_iff.symm
  | @prec f g _ _ ihf ihg =>
    -- the inner set, quantified over `i`
    have hS2 : Dioph {w : Option (Fin2 3) → ℕ |
        Nat.beta (w (some &0)) (w none + 1) ∈ g (Nat.pair (w (some &1)).unpair.1
          (Nat.pair (w none) (Nat.beta (w (some &0)) (w none))))} :=
      ihg.comp (pair_dioph (unpair1_dioph (proj_dioph (some &1)))
          (pair_dioph (proj_dioph none) (beta_dioph (proj_dioph (some &0)) (proj_dioph none))))
        (beta_dioph (proj_dioph (some &0)) (add_dioph (proj_dioph none) (const_dioph 1)))
    have hA2 := bqt hS2 (unpair2_dioph (D&1 : DiophFn fun u : Vector3 ℕ 3 => u &1))
    have hS : Dioph {u : Vector3 ℕ 3 | Nat.beta (u &0) 0 ∈ f (u &1).unpair.1 ∧
        (∀ i < (u &1).unpair.2, Nat.beta (u &0) (i + 1) ∈
          g (Nat.pair (u &1).unpair.1 (Nat.pair i (Nat.beta (u &0) i)))) ∧
        u &2 = Nat.beta (u &0) (u &1).unpair.2} :=
      Dioph.ext (ihf.comp (unpair1_dioph (D&1)) (beta_dioph (D&0) (D.0)) D∧ hA2 D∧
        (D&2 D= beta_dioph (D&0) (unpair2_dioph (D&1)))) fun u => Iff.rfl
    refine Dioph.ext ((D∃) 2 hS) fun v => ?_
    show (∃ s, Nat.beta s 0 ∈ f (v &0).unpair.1 ∧
        (∀ i < (v &0).unpair.2, Nat.beta s (i + 1) ∈
          g (Nat.pair (v &0).unpair.1 (Nat.pair i (Nat.beta s i)))) ∧
        v &1 = Nat.beta s (v &0).unpair.2) ↔
      v &1 ∈ (Nat.rec (f (v &0).unpair.1) (fun y IH => IH >>= fun i =>
        g (Nat.pair (v &0).unpair.1 (Nat.pair y i))) (v &0).unpair.2 : Part ℕ)
    rw [prec_mem_iff_beta]
  | @rfind f _ ihf =>
    have hS3 : Dioph {u : Option (Option (Fin2 2)) → ℕ |
        u none ∈ f (Nat.pair (u (some (some &0))) (u (some none))) ∧ u none ≠ 0} :=
      ihf.comp (pair_dioph (proj_dioph (some (some &0))) (proj_dioph (some none)))
        (proj_dioph none) D∧ ne_dioph (proj_dioph none) (const_dioph 0)
    have hS2 : Dioph {w : Option (Fin2 2) → ℕ |
        ∃ x : ℕ, x ∈ f (Nat.pair (w (some &0)) (w none)) ∧ x ≠ 0} :=
      Dioph.ext (ex1_dioph hS3) fun w => Iff.rfl
    have hA2 := bqt hS2 (D&1 : DiophFn fun u : Vector3 ℕ 2 => u &1)
    refine Dioph.ext (ihf.comp (pair_dioph (D&0) (D&1)) (D.0) D∧ hA2) fun v => ?_
    show (0 ∈ f (Nat.pair (v &0) (v &1)) ∧ ∀ m < v &1, ∃ x, x ∈ f (Nat.pair (v &0) m) ∧ x ≠ 0) ↔
      v &1 ∈ Nat.rfind (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair (v &0) n))
    exact (rfind_mem_iff f _ _).symm

/-- A fixed polynomial whose solvability, with the code of `c` substituted, says that
`c` halts on input `0`. -/
theorem halting_poly : ∃ (n : ℕ) (p : Poly (Fin2 1 ⊕ Fin n)), ∀ c : Nat.Partrec.Code,
    (c.eval 0).Dom ↔ ∃ t, p ((fun _ => Encodable.encode c) ⊗ t) = 0 := by
  let F : ℕ →. ℕ := fun x => Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code x) 0
  have hF : Nat.Partrec F := Partrec.nat_iff.mp
    (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0))
  have G := partrec_gdioph hF
  have hD : Dioph {v : Vector3 ℕ 1 | ∃ y, y ∈ F (v &0)} :=
    Dioph.ext ((D∃) 1 (G.comp (D&1) (D&0))) fun v => Iff.rfl
  obtain ⟨n, p, hp⟩ := dioph_fin_dummies hD
  refine ⟨n, p, fun c => ?_⟩
  rw [← hp]
  show _ ↔ ∃ y, y ∈ F (Encodable.encode c)
  simp only [F, Denumerable.ofNat_encode]
  exact Part.dom_iff_mem

end DPRM
