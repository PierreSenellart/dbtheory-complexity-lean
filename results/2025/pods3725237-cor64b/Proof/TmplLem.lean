import Proof.Tmpl
import DescriptiveComplexity.Ordered

/-!
# Generic facts about token templates: coordinates, tokens, order
-/

set_option linter.unusedSectionVars false

namespace Tmpl

open FirstOrder Language Structure Spec DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}
variable {A : Type} [L.Structure A] [LinearOrder A]

/-! ## Well-formed templates -/

def WF : ∀ {d : ℕ}, TT L D d → Prop
  | _, .raw t => t.isReg = false
  | _, .seq a b => WF a ∧ WF b
  | _, .zero => True
  | _, .eps => True
  | _, .char _ a b _ => nd a = nd b
  | _, .plus r s => WF r ∧ WF s
  | _, .comp r s => WF r ∧ WF s
  | _, .star r => WF r
  | _, .fold _ _ _ body last => WF body ∧ WF last

theorem upd_apply_self {d : ℕ} (hd : d < D) (w : Fin D → A) (p : A) :
    upd hd w p ⟨d, hd⟩ = p := by simp [upd]

theorem upd_apply_lt {d : ℕ} (hd : d < D) (w : Fin D → A) (p : A) (j : Fin D) (hj : j.val < d) :
    upd hd w p j = w j := by
  simp only [upd]
  rw [Function.update_of_ne]
  intro h; rw [h] at hj; simp at hj

/-! ## Coordinates of elements -/

theorem elems_coord (els : List A) : ∀ {d : ℕ} (T : TT L D d) (w : Fin D → A),
    ∀ e ∈ elems els T w, ∀ j : Fin D, j.val < d → e.2 j = w j := by
  intro d T
  induction T with
  | raw t => intro w e he; simp [elems] at he; subst he; simp
  | zero => intro w e he; simp [elems] at he; subst he; simp
  | eps => intro w e he; simp [elems] at he; subst he; simp
  | char hd a b φ =>
    intro w e he
    simp only [elems, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨i, -, rfl⟩ <;> simp
  | seq a b iha ihb =>
    intro w e he j hj
    simp only [elems, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact iha w e' he' j hj
    · exact ihb w e' he' j hj
  | plus r s ihr ihs =>
    intro w e he j hj
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · rfl
    · exact ihr w e' he' j hj
    · exact ihs w e' he' j hj
  | comp r s ihr ihs =>
    intro w e he j hj
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · rfl
    · exact ihr w e' he' j hj
    · exact ihs w e' he' j hj
  | star r ihr =>
    intro w e he j hj
    simp only [elems, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩
    · rfl
    · exact ihr w e' he' j hj
  | fold isPlus hd φ body last ihb ihl =>
    intro w e he j hj
    simp only [elems, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at he
    rcases he with ⟨p, -, rfl | ⟨e', he', rfl⟩⟩ | ⟨e', he', rfl⟩
    · exact upd_apply_lt hd w p j hj
    · show e'.2 j = w j
      rw [ihb _ e' he' j (by omega)]; exact upd_apply_lt hd w p j hj
    · exact ihl w e' he' j hj

/-! ## Tokens -/

theorem map_digits_getD (l : List Bool) (n : ℕ) (h : l.length = n) :
    (List.range n).map (fun i => Tok.digit .charLetter (l.getD i false)) =
      l.map (Tok.digit .charLetter) := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h1
  simp [h1]

theorem nd_letter {d : ℕ} (hd : d ≤ D) (a b : ℕ) (φ : (L.sum Language.order).Formula (Fin d))
    (w : Fin D → A) (h : nd a = nd b) : (binDigits (letter hd a b φ w)).length = nd a := by
  unfold letter
  split
  · rfl
  · exact h.symm

theorem elems_toks (els : List A) : ∀ {d : ℕ} (T : TT L D d), WF T → ∀ (w : Fin D → A),
    (elems els T w).map (fun e => tokAt T e.1 e.2) = toks els T w := by
  intro d T
  induction T with
  | raw t => intro _ w; rfl
  | zero => intro _ w; rfl
  | eps => intro _ w; rfl
  | char hd a b φ =>
    intro hwf w
    simp only [elems, toks, List.map_cons, List.map_map, numToks]
    congr 1
    rw [← map_digits_getD _ (nd a) (nd_letter hd a b φ w hwf)]
    rfl
  | seq a b iha ihb =>
    intro hwf w
    simp only [elems, toks, List.map_append, List.map_map]
    rw [← iha hwf.1 w, ← ihb hwf.2 w]
    rfl
  | plus r s ihr ihs =>
    intro hwf w
    simp only [elems, toks, List.map_cons, List.map_append, List.map_map]
    rw [← ihr hwf.1 w, ← ihs hwf.2 w]
    rfl
  | comp r s ihr ihs =>
    intro hwf w
    simp only [elems, toks, List.map_cons, List.map_append, List.map_map]
    rw [← ihr hwf.1 w, ← ihs hwf.2 w]
    rfl
  | star r ihr =>
    intro hwf w
    simp only [elems, toks, List.map_cons, List.map_map]
    rw [← ihr hwf w]
    rfl
  | fold isPlus hd φ body last ihb ihl =>
    intro hwf w
    simp only [elems, toks, List.map_append, List.map_flatMap, List.map_cons, List.map_map]
    rw [← ihl hwf.2 w]
    congr 1
    apply List.flatMap_congr
    intro p _
    rw [← ihb hwf.1]
    rfl

/-! ## Order keys -/

def cLt : ℕ ⊕ A → ℕ ⊕ A → Prop
  | .inl a, .inl b => a < b
  | .inr a, .inr b => a < b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False

def kLt : List (ℕ ⊕ A) → List (ℕ ⊕ A) → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: k, b :: k' => cLt a b ∨ (a = b ∧ kLt k k')

theorem cLt_irrefl (a : ℕ ⊕ A) : ¬ cLt a a := by
  cases a <;> simp [cLt]

theorem cLt_asymm {a b : ℕ ⊕ A} (h : cLt a b) : ¬ cLt b a := by
  cases a <;> cases b <;> simp_all [cLt] <;> exact le_of_lt h

theorem kLt_irrefl : ∀ (k : List (ℕ ⊕ A)), ¬ kLt k k
  | [] => by simp [kLt]
  | a :: k => by
    simp only [kLt, not_or, not_and]
    exact ⟨cLt_irrefl a, fun _ => kLt_irrefl k⟩

theorem kLt_asymm : ∀ {k k' : List (ℕ ⊕ A)}, kLt k k' → ¬ kLt k' k
  | [], [], h => by simp [kLt] at h
  | [], _ :: _, _ => by simp [kLt]
  | _ :: _, [], h => by simp [kLt] at h
  | a :: k, b :: k', h => by
    simp only [kLt] at h ⊢
    rintro (h' | ⟨rfl, h'⟩)
    · rcases h with h | ⟨rfl, -⟩
      · exact cLt_asymm h h'
      · exact cLt_irrefl _ h'
    · rcases h with h | ⟨-, h⟩
      · exact cLt_irrefl _ h
      · exact kLt_asymm h h'

theorem kLt_cons_same (c : ℕ ⊕ A) (k k' : List (ℕ ⊕ A)) : kLt (c :: k) (c :: k') ↔ kLt k k' := by
  simp [kLt, cLt_irrefl]

def realKey (k : List (ℕ ⊕ Fin D)) (w : Fin D → A) : List (ℕ ⊕ A) := k.map (Sum.map id w)

def rk {d : ℕ} (T : TT L D d) (e : Elem D A) : List (ℕ ⊕ A) := realKey (key T e.1) e.2

theorem pairwise_map_pre {l : List (Elem D A)} {R : Elem D A → Elem D A → Prop}
    {R' : Elem D A → Elem D A → Prop} (g : Elem D A → Elem D A) (h : ∀ x y, R x y → R' (g x) (g y))
    (hl : l.Pairwise R) : (l.map g).Pairwise R' := by
  rw [List.pairwise_map]
  exact hl.imp (h _ _)

theorem sorted_elems (els : List A) (hs : els.Pairwise (· < ·)) :
    ∀ {d : ℕ} (T : TT L D d) (w : Fin D → A),
    (elems els T w).Pairwise (fun e e' => kLt (rk T e) (rk T e')) := by
  intro d T
  induction T with
  | raw t => intro w; simp [elems]
  | zero => intro w; simp [elems]
  | eps => intro w; simp [elems]
  | char hd a b φ =>
    intro w
    simp only [elems, List.pairwise_cons, List.mem_map, List.mem_range, forall_exists_index,
      and_imp]
    refine ⟨?_, ?_⟩
    · rintro _ i - rfl
      simp [rk, realKey, key, kLt, cLt]
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := nd a))
      intro i j hij
      simp [rk, realKey, key, kLt, cLt, hij]
  | seq a b iha ihb =>
    intro w
    simp only [elems]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact pairwise_map_pre _ (fun x y h => by
        simpa [rk, realKey, pre, key, kLt_cons_same] using h) (iha w)
    · exact pairwise_map_pre _ (fun x y h => by
        simpa [rk, realKey, pre, key, kLt_cons_same] using h) (ihb w)
    · intro x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨x', -, rfl⟩ := hx
      obtain ⟨y', -, rfl⟩ := hy
      simp [rk, realKey, pre, key, kLt, cLt]
  | plus r s ihr ihs =>
    intro w
    simp only [elems, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [List.mem_append, List.mem_map] at hy
      rcases hy with ⟨y', -, rfl⟩ | ⟨y', -, rfl⟩ <;> simp [rk, realKey, pre, key, kLt, cLt]
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact pairwise_map_pre _ (fun x y h => by
          simpa [rk, realKey, pre, key, kLt_cons_same] using h) (ihr w)
      · exact pairwise_map_pre _ (fun x y h => by
          simpa [rk, realKey, pre, key, kLt_cons_same] using h) (ihs w)
      · intro x hx y hy
        simp only [List.mem_map] at hx hy
        obtain ⟨x', -, rfl⟩ := hx
        obtain ⟨y', -, rfl⟩ := hy
        simp [rk, realKey, pre, key, kLt, cLt]
  | comp r s ihr ihs =>
    intro w
    simp only [elems, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [List.mem_append, List.mem_map] at hy
      rcases hy with ⟨y', -, rfl⟩ | ⟨y', -, rfl⟩ <;> simp [rk, realKey, pre, key, kLt, cLt]
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact pairwise_map_pre _ (fun x y h => by
          simpa [rk, realKey, pre, key, kLt_cons_same] using h) (ihr w)
      · exact pairwise_map_pre _ (fun x y h => by
          simpa [rk, realKey, pre, key, kLt_cons_same] using h) (ihs w)
      · intro x hx y hy
        simp only [List.mem_map] at hx hy
        obtain ⟨x', -, rfl⟩ := hx
        obtain ⟨y', -, rfl⟩ := hy
        simp [rk, realKey, pre, key, kLt, cLt]
  | star r ihr =>
    intro w
    simp only [elems, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨y', -, rfl⟩ := hy
      simp [rk, realKey, pre, key, kLt, cLt]
    · exact pairwise_map_pre _ (fun x y h => by
        simpa [rk, realKey, pre, key, kLt_cons_same] using h) (ihr w)
  | fold isPlus hd φ body last ihb ihl =>
    intro w
    simp only [elems]
    rw [List.pairwise_append]
    -- the coordinate `d` of the elements of an iteration
    have hcoord : ∀ p, ∀ e ∈ ([0, 0], upd hd w p) :: (elems els body (upd hd w p)).map pre2,
        e.2 ⟨_, hd⟩ = p := by
      intro p e he
      simp only [List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact upd_apply_self hd w p
      · simp only [pre2]
        rw [elems_coord els body _ e' he' ⟨_, hd⟩ (by simp)]
        exact upd_apply_self hd w p
    have hk0 : ∀ p, ∀ e ∈ ([0, 0], upd hd w p) :: (elems els body (upd hd w p)).map pre2,
        ∃ k, rk (TT.fold isPlus hd φ body last) e = .inl 0 :: .inr (e.2 ⟨_, hd⟩) :: k := by
      intro p e he
      simp only [List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun p _ => ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, ?_⟩
        · simp only [List.mem_map] at hy
          obtain ⟨y', hy', rfl⟩ := hy
          have := elems_coord els body _ y' hy' ⟨_, hd⟩ (by simp)
          simp [rk, realKey, pre2, key, kLt, cLt, this]
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ (ihb (upd hd w p))
          intro x y hx hy h
          have h1 := elems_coord els body _ x hx ⟨_, hd⟩ (by simp)
          have h2 := elems_coord els body _ y hy ⟨_, hd⟩ (by simp)
          simp only [rk, realKey, pre2, key, List.map_cons, Sum.map_inl, Sum.map_inr, id, h1, h2,
            kLt_cons_same]
          exact h
      · refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.sublist List.filter_sublist hs)
        intro p q _ _ hpq x hx y hy
        obtain ⟨kx, hkx⟩ := hk0 p x hx
        obtain ⟨ky, hky⟩ := hk0 q y hy
        rw [hkx, hky, hcoord p x hx, hcoord q y hy]
        simp [kLt, cLt, hpq]
    · exact pairwise_map_pre _ (fun x y h => by
        simpa [rk, realKey, pre, key, kLt_cons_same] using h) (ihl w)
    · intro x hx y hy
      simp only [List.mem_flatMap] at hx
      obtain ⟨p, -, hx⟩ := hx
      obtain ⟨kx, hkx⟩ := hk0 p x hx
      simp only [List.mem_map] at hy
      obtain ⟨y', -, rfl⟩ := hy
      rw [hkx]
      simp [rk, realKey, pre, key, kLt, cLt]

end Tmpl
