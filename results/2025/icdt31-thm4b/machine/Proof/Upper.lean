import Proof.FOMain

/-!
# Answering linear datalog^○◇ queries is in `NL`
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

theorem domList_length_le (i : Instance) : (domList i.db).length ≤ (toks i).length := by
  classical
  -- a position for each object
  have hpos : ∀ d ∈ domList i.db, ∃ q < (toks i).length, runAt (toks i) q = d.bits := by
    intro d hd
    obtain ⟨S, hS, g, hg, hdg⟩ := mem_domList.1 hd
    obtain ⟨t, ht, u, hu, rfl⟩ := mem_slice_iff i hS hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdg
    have hlt := sStart_add_sLen_lt i ht
    have hend := aStart_lt_end i ht hu
    have hjF : j + 2 ≤ (fieldNums (atomAt i t u)).length := by simp [fieldNums]; omega
    have hle := fStart_le_end i t u hjF
    refine ⟨fStart i t u (j + 2), by omega, ?_⟩
    rw [runAt_field i ht hu (by simp [fieldNums]; omega)]
    simp [fieldNums, List.getD_eq_getElem?_getD, hj]
  let f : ℕ → ℕ := fun d => if h : d ∈ domList i.db then (hpos d h).choose else 0
  have hf : ∀ d ∈ domList i.db, f d < (toks i).length ∧ runAt (toks i) (f d) = d.bits := by
    intro d hd
    simp only [f, dif_pos hd]
    exact (hpos d hd).choose_spec
  have hinj : Set.InjOn f {d | d ∈ domList i.db} := by
    intro d₁ h₁ d₂ h₂ he
    have e1 := (hf d₁ h₁).2
    have e2 := (hf d₂ h₂).2
    rw [he] at e1
    exact bits_inj (e1.symm.trans e2)
  have hnd : (domList i.db).Nodup := List.nodup_dedup _
  calc (domList i.db).length = (domList i.db).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = ((domList i.db).toFinset.image f).card := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj (by simpa using ha)
          (by simpa using hb) h)]
    _ ≤ (Finset.range (toks i).length).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image, List.mem_toFinset] at hy
        obtain ⟨d, hd, rfl⟩ := hy
        simpa using (hf d hd).1
    _ = (toks i).length := Finset.card_range _

theorem bound_ok {n N c a K : ℕ} (hn : K + 1 + (c + 1) ^ 2 + 3 ≤ n)
    (hN : N ≤ c * (n + 1) ^ a) : K + 1 + N * (N + 1) ≤ n ^ (4 * a + 1) := by
  have hn2 : 2 ≤ n := by nlinarith
  have h1 : (n + 1) ^ a ≤ n ^ (2 * a) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) a
  have hpos : 1 ≤ n ^ (2 * a) := Nat.one_le_pow _ _ (by omega)
  have hN' : N ≤ c * n ^ (2 * a) := hN.trans (Nat.mul_le_mul_left c h1)
  have hN1 : N + 1 ≤ (c + 1) * n ^ (2 * a) := by nlinarith
  have h2 : N * (N + 1) ≤ (c + 1) ^ 2 * n ^ (4 * a) := by
    calc N * (N + 1) ≤ (c * n ^ (2 * a)) * ((c + 1) * n ^ (2 * a)) := Nat.mul_le_mul hN' hN1
      _ ≤ ((c + 1) * n ^ (2 * a)) * ((c + 1) * n ^ (2 * a)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = (c + 1) ^ 2 * n ^ (4 * a) := by
          rw [show 4 * a = 2 * a + 2 * a by ring, pow_add]; ring
  have hpos4 : 1 ≤ n ^ (4 * a) := Nat.one_le_pow _ _ (by omega)
  calc K + 1 + N * (N + 1) ≤ K + 1 + (c + 1) ^ 2 * n ^ (4 * a) := by omega
    _ ≤ (K + 1 + (c + 1) ^ 2) * n ^ (4 * a) := by nlinarith
    _ ≤ n * n ^ (4 * a) := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ (4 * a + 1) := by ring

/-! ### The parameters of the sentence of a query -/

section Params

variable (π : Program)

/-- The number of object slots. -/
def aSl : ℕ := arBound π

/-- The number of timestamp digits. -/
def kTd : ℕ := 4 * aSl π + 2

/-- The constant of the size of the vertex set. -/
def cV : ℕ := π.length + trCount π

/-- The padding of the token structures. -/
def pad : ℕ := opsBound π + 1 + (cV π + 1) ^ 2 + 3 + (labList π).length

theorem objCount_le {l : Lab} (hl : l ∈ labList π) : objCount π l ≤ aSl π := by
  simp only [labList, List.mem_append, List.mem_map] at hl
  rcases hl with ⟨C, hC, rfl⟩ | hl
  · simp only [idbList, List.mem_dedup, List.mem_map] at hC
    obtain ⟨r, hr, rfl⟩ := hC
    exact List.le_sum_of_mem (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩)
  · cases l with
    | node C =>
      simp [trLabs] at hl
    | tr k j ii m =>
      obtain ⟨r, b, hr, hb, -⟩ := mem_trLabs hl
      rw [objCount_tr hr hb]
      exact List.le_sum_of_mem (List.mem_flatMap.2 ⟨r, List.mem_of_getElem? hr,
        List.mem_cons_of_mem _ (List.mem_map.2 ⟨b, List.mem_of_getElem? hb, rfl⟩)⟩)

end Params

theorem vset_card_le (π : Program) (i : Instance) :
    (vset π i.db).card ≤ cV π * ((toks i).length + 1) ^ aSl π := by
  have h1 : (vset π i.db).card ≤ (vlist π i.db).length := List.toFinset_card_le _
  have h2 := length_vlist_le (π := π) (D := i.db)
  have h3 := domList_length_le i
  have h4 : ((domList i.db).length + 1) ^ arBound π ≤ ((toks i).length + 1) ^ arBound π :=
    Nat.pow_le_pow_left (by omega) _
  calc (vset π i.db).card ≤ _ := h1.trans h2
    _ ≤ cV π * ((toks i).length + 1) ^ aSl π := Nat.mul_le_mul_left _ h4

/-- **Answering a linear datalog^○◇ query is in `NL`.** -/
theorem upper (q : Param) : {i | IsYes q i} ∈ Cslib.Complexity.NL Spec.enc := by
  obtain ⟨Q, hwfQ, hlinQ⟩ := q
  set π := Q.prog
  set G := Q.goal
  set A := aSl π
  set kT := kTd π
  set P := pad π
  have hP : 2 ≤ P := by simp only [P, pad]; omega
  refine mem_NL_of_def P hP (def_phiF π G A kT) fun i => ?_
  set M := decoded tokVoc (tokStruct P i) (by simp [tokStruct]; omega)
  have hsize : M.size = (toks i).length + P := rfl
  have hM : RepW M (toks i) := ⟨by omega, fun x p => tokAt_decoded P hP i x p⟩
  have hwf : WFR π := fun r hr => ⟨(hwfQ.1 r hr).1, (hwfQ.1 r hr).2.1⟩
  have hlin : ∀ r ∈ π, r.IsLinear π := hlinQ
  have hG : IsIDB π G := hwfQ.2
  have hk : 2 ≤ kT := by simp only [kT, kTd]; omega
  have hn : opsBound π + 1 + (cV π + 1) ^ 2 + 3 ≤ M.size := by
    rw [hsize]; simp only [P, pad]; omega
  have hpow : M.size ≤ M.size ^ (kT - 1) := Nat.le_self_pow (by simp only [kT, kTd]; omega) _
  have hpow2 : M.size ^ kT = M.size ^ (kT - 1) * M.size := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ kT)]
  have h3n : 3 ≤ M.size := by omega
  have hW1 : opsBound π ≤ M.size ^ (kT - 1) := by omega
  have hW2 : M.size ^ (kT - 1) + M.size + opsBound π < M.size ^ kT := by
    rw [hpow2]; nlinarith
  have hA : ∀ l ∈ labList π, objCount π l ≤ A := fun l hl => objCount_le π hl
  have hlab : (labList π).length ≤ M.size := by rw [hsize]; simp only [P, pad]; omega
  have hN := vset_card_le π i
  have hb : opsBound π + 1 + (vset π i.db).card * ((vset π i.db).card + 1) ≤
      M.size ^ (kT - 1) := by
    have : kT - 1 = 4 * aSl π + 1 := by simp only [kT, kTd]; omega
    rw [this]
    refine bound_ok hn (hN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  have hsl := slices_lt_size hM
  have hb1 : (opsBound π : ℤ) + 1 + (vset π i.db).card * ((vset π i.db).card + 1) ≤
      (M.size ^ (kT - 1) : ℕ) := by exact_mod_cast hb
  have hb2 : (opsBound π : ℤ) + 1 + (vset π i.db).card * ((vset π i.db).card + 1) ≤
      (M.size ^ kT : ℕ) - (M.size ^ (kT - 1) : ℕ) - i.db.slices.length := by
    have : M.size ^ (kT - 1) * 3 ≤ M.size ^ kT := by rw [hpow2]; exact Nat.mul_le_mul_left _ h3n
    have : ((opsBound π + 1 + (vset π i.db).card * ((vset π i.db).card + 1) : ℕ) : ℤ) ≤
        (M.size ^ (kT - 1) : ℕ) := by exact_mod_cast hb
    push_cast at this
    omega
  show IsYes ⟨Q, hwfQ, hlinQ⟩ i ↔ PhiF π G A kT M
  simp only [IsYes, PhiF, TemporalDB.OverEDB]
  rw [v1_iff hM, v2_iff π hM, v3_iff G hM]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, (v4_iff G hM h3).2 h4, ?_⟩
    exact (mainF_iff hM hk hW1 hW2 hwf hlin hA hlab hG (fun S hS a ha => (h2 S hS a ha).2) h3 h4
      hb1 hb2).2 ⟨h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h4' := (v4_iff G hM h3).1 h4
    obtain ⟨h6, h7⟩ := (mainF_iff hM hk hW1 hW2 hwf hlin hA hlab hG
      (fun S hS a ha => (h2 S hS a ha).2) h3 h4' hb1 hb2).1 h5
    exact ⟨⟨h1, h2⟩, h3, h4', h6, h7⟩

end Proof
