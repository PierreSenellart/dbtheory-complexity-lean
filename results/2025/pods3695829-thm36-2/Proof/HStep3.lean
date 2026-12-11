import Proof.HStep2b

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

section Exist

variable [Finite A] (hwf : QsatWf A)
include hwf

theorem var_succ_or_last {x : A} (hx : IsQVar x) : (∃ y, QSucc x y) ∨ QLast x := by
  by_cases h : ∃ w, IsQVar w ∧ QPrec x w
  · left
    have : IsTrans A (fun a b => QPrec a b) := ⟨fun a b c => hwf.trans a b c⟩
    have : Std.Irrefl (fun a b : A => QPrec a b) := ⟨hwf.irrefl⟩
    have wf : WellFounded (fun a b : A => QPrec a b) := Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨y, ⟨hy, hxy⟩, hmin⟩ := wf.has_min {w | IsQVar w ∧ QPrec x w} h
    exact ⟨y, hx, hy, hxy, fun w hw hxw hwy => hmin w ⟨hw, hxw⟩ hwy⟩
  · right
    exact ⟨hx, fun y hy hxy => h ⟨y, hy, hxy⟩⟩

omit hwf in
theorem clStart_exists : ∃ u : Cst A, ClStart u := by
  by_cases h : ∃ c : A, IsCl c
  · obtain ⟨c, hc, hmin⟩ := (wellFounded_lt (α := A)).has_min {c | IsCl c} h
    exact ⟨.cl c, Or.inl ⟨c, rfl, hc, fun d hd => not_lt.mp (hmin d hd)⟩⟩
  · exact ⟨.e, Or.inr ⟨rfl, fun c hc => h ⟨c, hc⟩⟩⟩

theorem hdb_Ff {x : A} (hx : IsQVar x) : HDb (Ff x) := by
  rcases var_succ_or_last hwf hx with ⟨y, hy⟩ | hl
  · rw [Ff_succ hwf hy]; exact .f x y hy
  · obtain ⟨u, hu⟩ := clStart_exists (A := A)
    rw [Ff_last hl hu]; exact .fl x u hl hu

omit hwf in
omit [Finite A] in
theorem hdb_Qf {x : A} (hx : IsQVar x) : HDb (Qf x) := by
  unfold Qf; split_ifs with h
  · exact .qa x hx h
  · exact .qe x hx h

end Exist

theorem hMult_Qf (x : A) : hMult (Qf x) = 2 ^ cntU x := by
  unfold Qf; split_ifs <;> simp [hMult, headVar]

theorem hMult_Ff (x : A) : hMult (Ff x) = 2 ^ (cntU x + if Univ x then 1 else 0) := by
  by_cases h : ∃ y, QSucc x y
  · rw [Ff, dif_pos h]; simp [hMult, headVar]
  · rw [Ff, dif_neg h]; simp [hMult, headVar]

theorem chT_child (x : A) {a : GFact (Cst A)} {cs : List (GTree (Cst A))} {c : GTree (Cst A)}
    (hc : c ∈ cs) : chT x c ≤ chT x (.node a cs) := by
  rw [chT, chL_eq]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := chT x) hc)
  omega

theorem chT_sub (x : A) {T v : GTree (Cst A)} {S : List (GFact (Cst A))} (h : SubAt T S v) :
    chT x v ≤ chT x T := by
  induction h with
  | root => exact le_rfl
  | down _ hc ih => exact (chT_child x hc).trans ih

/-- **Step 2.** Every `A`-child of a `P`-node is derived by a main rule. -/
theorem no_cheap [Finite A] (hwf : QsatWf A) {T : GTree (Cst A)} (hT : (absInst A).IsPT qH T)
    (hroot : T.label = ⟨0, [.s]⟩) (hn : GNonRec T) (hbag : (absInst A).BagEq T)
    {x : A} (hx : IsQVar x) {S : List (GFact (Cst A))} {cs : List (GTree (Cst A))}
    (h : SubAt T S (.node ⟨1, [.var x]⟩ cs)) : ∀ c ∈ cs, c.children.length ≠ 1 := by
  have hc := claim_all hwf hT hroot hn x T [] .root
  unfold Claim at hc
  have hF := hbag.2 _ (hdb_Ff hwf hx)
  have hQ := hbag.2 _ (hdb_Qf (A := A) hx)
  simp only [absInst] at hF hQ
  rw [hMult_Ff] at hF
  rw [hMult_Qf] at hQ
  obtain ⟨⟨p, l⟩, cs0⟩ := T
  simp only [GTree.label_node] at hroot
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ l = [.s] := by simpa using hroot
  rw [isLeafOf_Q_node x _ _ (by simp) (by simp), isLeafOf_F_node x _ _ (by simp) (by simp),
    mainRoot_node x _ _ (by simp), hF, hQ] at hc
  have h0 : chT x (.node ⟨0, [.s]⟩ cs0) = 0 := by
    have hk : kOf x * 2 ^ cntU x = 2 ^ (cntU x + if Univ x then 1 else 0) := by
      unfold kOf Univ; split_ifs <;> simp_all [pow_succ, mul_comm]
    omega
  have h1 := chT_sub x h
  rw [h0, chT] at h1
  simp only [if_true] at h1
  have h2 : cheapCnt cs = 0 := by omega
  intro c hc' hlen
  unfold cheapCnt at h2
  rw [List.countP_eq_zero] at h2
  exact h2 c hc' (by simpa using hlen)

end Hard
