import Proof.Mem.PolyTime

/-!
# Membership in PSPACE: a round adds polynomially many bits to the state
-/

namespace Mem

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

variable (Q : Param) (a : Instance)

theorem length_encSt (o : Option Bool) (L : List Fact) (B : List ℕ) (P : List Fact) :
    (encSt (o, L, B, P)).length = 2 * (encOption encBool o).length + 1 +
      (2 * (encList encF L).length + 1 + (2 * (encList encNat B).length + 1 +
        (encList encF P).length)) := by
  simp [length_encPair]

theorem length_encOption_le (o : Option Bool) : (encOption encBool o).length ≤ 2 := by
  rcases o with _ | b
  · simp [encOption_none]
  · cases b <;> exact le_of_eq rfl

theorem size_le_of_mem_domL {c : ℕ} (hc : c ∈ domL a) : Nat.size c ≤ Len a := by
  simp only [domL, List.mem_flatMap, mem_dbL] at hc
  obtain ⟨f, hf, hcf⟩ := hc
  have h1 : Nat.size c ≤ (Spec.encFact f).length := by
    rw [Spec.length_encFact]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * Nat.size a + 1) hcf)
    omega
  have h2 : (Spec.encFact f).length ≤ ∑ g ∈ a.db, (2 * (Spec.encFact g).length + 1) :=
    (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))).trans
      (Finset.single_le_sum (f := fun g => 2 * (Spec.encFact g).length + 1)
        (fun _ _ => Nat.zero_le _) hf)
  have h3 := len_eq a
  rw [Spec.length_encFinset] at h3
  omega

/-- The cost of instantiating a raw atom with values of at most `L` bits. -/
def atomCost (L : ℕ) (q : RawAtom) : ℕ := 2 * (2 * Nat.size q.1 + 1 + q.2.length * (2 * L + 1)) + 1

noncomputable def Gb (L : ℕ) : ℕ := ((rawRules Q).map fun r => (r.2.1.map (atomCost L)).sum).sum

theorem length_encF_instR (vs vals : List ℕ) (q : RawAtom) (M : ℕ)
    (hv : ∀ v ∈ vals, Nat.size v ≤ M) :
    2 * (encF (instR vs vals q)).length + 1 ≤ atomCost M q := by
  rw [show encF (instR vs vals q) = Spec.encFact (instR vs vals q) from rfl, Spec.length_encFact]
  simp only [instR, atomCost, List.map_map]
  have : ((q.2.map ((fun a => 2 * Nat.size a + 1) ∘ fun v => vals.getD (vs.idxOf v) 0))).sum ≤
      q.2.length * (2 * M + 1) := by
    have h := List.sum_le_sum (l := q.2) (g := fun _ => 2 * M + 1)
      (f := (fun a => 2 * Nat.size a + 1) ∘ fun v => vals.getD (vs.idxOf v) 0) (fun v _ => by
        simp only [Function.comp_apply]
        rcases Nat.lt_or_ge (vs.idxOf v) vals.length with h | h
        · rw [List.getD_eq_getElem _ _ h]; have := hv _ (List.getElem_mem h); omega
        · rw [List.getD_eq_default _ _ h]; simp)
    simpa [List.map_const', List.sum_replicate] using h
  omega

theorem length_encBody_le (x : List Bool) :
    (encList encF ((((rawRules Q).getD (rIdx Q x) ((0, []), [], [])).2.1).map
      (instR ((rawRules Q).getD (rIdx Q x) ((0, []), [], [])).2.2
        ((hIdx Q x (Len a)).map fun k => (domL a).getD k 0)))).length ≤ Gb Q (Len a) := by
  have hv : ∀ v ∈ (hIdx Q x (Len a)).map (fun k => (domL a).getD k 0), Nat.size v ≤ Len a := by
    intro v hv
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
    rcases Nat.lt_or_ge k (domL a).length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact size_le_of_mem_domL a (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; simp
  set r := (rawRules Q).getD (rIdx Q x) ((0, []), [], [])
  have hr : (encList encF (r.2.1.map (instR r.2.2 ((hIdx Q x (Len a)).map
      fun k => (domL a).getD k 0)))).length ≤ (r.2.1.map (atomCost (Len a))).sum := by
    rw [length_encList, List.map_map]
    exact List.sum_le_sum fun q _ => length_encF_instR _ _ q _ hv
  refine hr.trans ?_
  rcases Nat.lt_or_ge (rIdx Q x) (rawRules Q).length with h | h
  · have hmem : r ∈ rawRules Q := by
      simp only [r]; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : RawRule =>
      (r.2.1.map (atomCost (Len a))).sum) hmem)
  · simp only [r]; rw [List.getD_eq_default _ _ h]; simp

theorem binaryValue_lt (w : List Bool) : Cslib.BitString.binaryValue w < 2 ^ w.length := by
  induction w with
  | nil => simp [Cslib.BitString.binaryValue]
  | cons b w ih =>
    rw [binaryValue_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem length_bDec_le (x : List Bool) (L k : ℕ) :
    (encList encNat (bDec x L k)).length ≤ k * (2 * L + 1) := by
  rw [length_encList]
  have h := List.sum_le_sum (l := bDec x L k) (g := fun _ => 2 * L + 1)
    (f := fun a => 2 * (encNat a).length + 1) (fun n hn => by
      simp only [bDec, List.mem_map, List.mem_range] at hn
      obtain ⟨j, -, rfl⟩ := hn
      have h1 := binaryValue_lt (slot x (j * L) L)
      have h2 : (slot x (j * L) L).length ≤ L := by simp [slot]
      have h3 : Nat.size (Cslib.BitString.binaryValue (slot x (j * L) L)) ≤ L :=
        Nat.size_le.2 (h1.trans_le (Nat.pow_le_pow_right (by omega) h2))
      rw [Spec.length_encNat]
      omega)
  refine h.trans (le_of_eq ?_)
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  simp [bDec]

theorem length_zipWith_sub_le (B B1 : List ℕ) :
    (encList encNat (List.zipWith (· - ·) B B1)).length ≤ (encList encNat B).length := by
  induction B generalizing B1 with
  | nil => simp
  | cons b B ih =>
    cases B1 with
    | nil => simp
    | cons c B1 =>
      simp only [List.zipWith_cons_cons, encList_cons, List.length_append]
      have := ih B1
      have h : (encNat (b - c)).length ≤ (encNat b).length := by
        rw [Spec.length_encNat, Spec.length_encNat]
        exact Nat.size_le_size (Nat.sub_le _ _)
      rw [length_frame, length_frame]
      omega

/-- The growth of the state in a round. -/
noncomputable def grow : ℕ := 2 * Gb Q (Len a) + 2 * ((bagL a).length * (2 * Len a + 1)) + 8

theorem step2_growth (st : St) (x y : List Bool) :
    (encSt (step2 Q a st x y)).length ≤ (encSt st).length + grow Q a := by
  obtain ⟨o, L, B, P⟩ := st
  have ho := length_encOption_le o
  unfold grow
  simp only [step2]
  split_ifs with h1 h2 h3 h4
  · omega
  · rw [length_encSt, length_encSt]; have := length_encOption_le (some ((B.all (· == 0))))
    omega
  · rw [length_encSt, length_encSt]
    have := length_encOption_le (some (decide (L.headD default ∈ bf a) &&
      decide (B = ind (bf a) (L.headD default))))
    omega
  · -- expansion
    obtain ⟨β, rfl⟩ : ∃ β, L = [β] := by
      rcases L with _ | ⟨β, _ | ⟨γ, L⟩⟩ <;> simp_all
    have hb := length_encBody_le Q a x
    unfold expand
    simp only [List.headD_cons]
    split_ifs
    · rw [length_encSt, length_encSt]
      simp only [encList_cons, List.length_append, length_frame, encList_nil, List.length_nil]
      have := length_encOption_le none
      omega
    · rw [length_encSt, length_encSt]
      have := length_encOption_le (some false)
      simp only [encList_nil, List.length_nil]
      omega
  · -- split
    have hL : L ≠ [] := by rintro rfl; simp at h2
    have hB1 := length_bDec_le x (Len a) (bagL a).length
    simp only [split]
    split_ifs
    · rw [length_encSt, length_encSt]
      have : (encList encF [L.headD default]).length ≤ (encList encF L).length := by
        obtain ⟨β, L', rfl⟩ := List.exists_cons_of_ne_nil hL
        simp [encList_cons, length_frame]
      have := length_encOption_le none
      omega
    · rw [length_encSt, length_encSt]
      have : (encList encF L.tail).length ≤ (encList encF L).length := by
        obtain ⟨β, L', rfl⟩ := List.exists_cons_of_ne_nil hL
        simp [encList_cons, length_frame]
      have := length_zipWith_sub_le B (bDec x (Len a) (bagL a).length)
      have := length_encOption_le none
      omega
    · rw [length_encSt, length_encSt]
      have := length_encOption_le (some false)
      omega

theorem atomCost_le (L : ℕ) (q : RawAtom) : atomCost L q ≤ atomCost 1 q * (L + 1) := by
  unfold atomCost
  nlinarith

theorem Gb_le (L : ℕ) : Gb Q L ≤ Gb Q 1 * (L + 1) := by
  unfold Gb
  have h : ((rawRules Q).map fun r => (r.2.1.map (atomCost L)).sum).sum ≤
      ((rawRules Q).map fun r => (r.2.1.map fun q => atomCost 1 q * (L + 1)).sum).sum :=
    List.sum_le_sum fun r _ => List.sum_le_sum fun q _ => atomCost_le L q
  refine h.trans (le_of_eq ?_)
  simp [List.sum_map_mul_right]

theorem grow_le : grow Q a ≤ (2 * Gb Q 1 + 14) * (Len a + 1) ^ 2 := by
  have h1 := Gb_le Q (Len a)
  have h2 := length_bagL_le a
  have h3 : (bagL a).length * (2 * Len a + 1) ≤ Len a * (2 * Len a + 1) :=
    Nat.mul_le_mul_right _ h2
  unfold grow
  nlinarith

end Mem
