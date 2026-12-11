import Proof.Basic
import Proof.Compute

/-!
# The NP upper bound

Under the promise, the edit distance is a minimum over permutations `ρ` with `ρ(y) = x` of
`|I_{q₁} ⊕ ρ(I_{q₂})|` (`Proof.isYes_iff`). The set `Proof.S` of well-formed instances with such a
`ρ` of cost at most `n` is in `NP`: the witness is the graph of `ρ` on the variables of `q₂`,
checked by `Proof.check`. A short witness exists because variables that `ρ` sends outside of the
variables of `q₁` can be sent to fresh variables `2 ^ B + u` instead, without increasing the cost
("mapping the variables ... to fresh variables", as in the paper's proof).
-/

namespace Proof

open Problem Turing.MultiTapeTM Spec Cslib.Complexity

/-- The problem verified in NP; it agrees with `IsYes` under the promise. -/
def S : Set Instance :=
  {i | WellFormed i ∧
    ∃ ρ : Equiv.Perm ℕ, i.q2.head.map ρ = i.q1.head ∧ dist i.q1 i.q2 ρ ≤ i.n}

/-! ### The Boolean tests -/

theorem nodupB_iff (l : List ℕ) : nodupB l = true ↔ l.Nodup := by
  simp [nodupB]

theorem safeB_iff (q : CQ) : safeB q = true ↔ q.Safe := by
  simp [safeB, CQ.Safe]

theorem schemaB_iff (l : List Atom) :
    schemaB l = true ↔ ∀ α ∈ l, ∀ β ∈ l, α.rel = β.rel → α.args.length = β.args.length := by
  simp only [schemaB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  exact forall₂_congr fun _ _ => forall₂_congr fun _ _ => imp_iff_not_or.symm

theorem wfB_iff (i : Instance) : wfB i = true ↔ WellFormed i := by
  simp only [wfB, Bool.and_eq_true, decide_eq_true_eq, nodupB_iff, safeB_iff, schemaB_iff,
    WellFormed, and_assoc]

theorem card'_eq (l : List Atom) : card' l = l.toFinset.card := by
  unfold card'
  have hnd := List.nodup_eraseDupsBy_eq l
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp only [List.mem_toFinset]
  constructor
  · exact fun h => (List.eraseDupsBy_sublist l).subset h
  · intro h
    obtain ⟨b, hb, e⟩ := List.exists_mem_eraseDupsBy (r := fun a b => decide (a = b)) h
    rcases e with rfl | e
    · exact hb
    · exact (of_decide_eq_true e) ▸ hb

theorem symmCount_eq (L1 L2 : List Atom) :
    symmCount L1 L2 = (symmDiffFacts L1.toFinset L2.toFinset).card := by
  rw [card_symmDiffFacts, symmCount, card'_eq, card'_eq]
  congr 2 <;> ext a <;> simp

theorem toFinset_map_rename (l : List Atom) (f : ℕ → ℕ) :
    (l.map (Atom.rename f)).toFinset = l.toFinset.image (Atom.rename f) := by
  ext a; simp

theorem symmCount_eq_dist (q1 q2 : CQ) (f : ℕ → ℕ) :
    symmCount q1.body (q2.body.map (Atom.rename f)) = dist q1 q2 f := by
  rw [symmCount_eq, toFinset_map_rename]
  rfl

/-! ### Renamings described by lists of pairs -/

theorem ren_eq {w : List (ℕ × ℕ)} (hw : (w.map Prod.fst).Nodup) {u v : ℕ} (h : (u, v) ∈ w) :
    ren w u = v := by
  induction w with
  | nil => simp at h
  | cons p w ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hw
    rcases List.mem_cons.1 h with rfl | h
    · simp [ren]
    · have hne : p.1 ≠ u := fun e => hw.1 ⟨(u, v), h, e.symm⟩
      have := ih hw.2 h
      simpa [ren, List.filter_cons, hne] using this

theorem mem_ren {w : List (ℕ × ℕ)} {u : ℕ} (h : u ∈ w.map Prod.fst) : (u, ren w u) ∈ w := by
  induction w with
  | nil => simp at h
  | cons p w ih =>
    by_cases hp : p.1 = u
    · subst hp; simp [ren]
    · have hu : u ∈ w.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left (Ne.symm hp)
      have := ih hu
      simp only [ren, List.filter_cons, hp, decide_false] at this ⊢
      exact List.mem_cons_of_mem _ this

theorem mem_adom_iff (q : CQ) (v : ℕ) : v ∈ adom q.canonicalInstance ↔ v ∈ vars q := by
  simp [adom, vars, CQ.canonicalInstance]

theorem image_congr {q : CQ} {f g : ℕ → ℕ} (h : ∀ v ∈ vars q, f v = g v) :
    q.canonicalInstance.image (Atom.rename f) = q.canonicalInstance.image (Atom.rename g) :=
  Finset.image_congr fun α hα => rename_congr fun v hv =>
    h v ((mem_adom_iff q v).1 ⟨α, hα, hv⟩)

theorem dist_congr {q1 q2 : CQ} {f g : ℕ → ℕ} (h : ∀ v ∈ vars q2, f v = g v) :
    dist q1 q2 f = dist q1 q2 g := by
  unfold dist; rw [image_congr h]

/-- Replacing a renaming `g` by `f`, injective on the variables of `q₂` and agreeing with `g` on
the atoms that `g` maps into `I_{q₁}`, does not increase the cost. -/
theorem dist_le_of_agree {q1 q2 : CQ} {f g : ℕ → ℕ}
    (hf : Set.InjOn f (adom q2.canonicalInstance)) (hg : Set.InjOn g (adom q2.canonicalInstance))
    (hagree : ∀ α ∈ q2.canonicalInstance, α.rename g ∈ q1.canonicalInstance →
      α.rename f = α.rename g) :
    dist q1 q2 f ≤ dist q1 q2 g := by
  unfold dist
  have h1 := card_symmDiffFacts_add q1.canonicalInstance
    (q2.canonicalInstance.image (Atom.rename f))
  have h2 := card_symmDiffFacts_add q1.canonicalInstance
    (q2.canonicalInstance.image (Atom.rename g))
  rw [Finset.card_image_of_injOn (rename_injOn hf)] at h1
  rw [Finset.card_image_of_injOn (rename_injOn hg)] at h2
  have hsub : q1.canonicalInstance ∩ q2.canonicalInstance.image (Atom.rename g) ⊆
      q1.canonicalInstance ∩ q2.canonicalInstance.image (Atom.rename f) := by
    intro β hβ
    obtain ⟨hβ1, hβ2⟩ := Finset.mem_inter.1 hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ2
    exact Finset.mem_inter.2 ⟨hβ1, Finset.mem_image.2 ⟨α, hα, hagree α hα hβ1⟩⟩
  have := Finset.card_le_card hsub
  omega

/-! ### Soundness -/

theorem check_sound {i : Instance} {w : List (ℕ × ℕ)} (h : check (i, w) = true) : i ∈ S := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, nodupB_iff, wfB_iff, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨hwf, hfst⟩, hsnd⟩, hcov⟩, hhead⟩, hcount⟩ := h
  have hinj : Set.InjOn (ren w) ((vars i.q2).toFinset : Set ℕ) := by
    intro u hu v hv e
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hu hv
    have := List.inj_on_of_nodup_map hsnd (mem_ren (hcov u hu)) (mem_ren (hcov v hv)) (by simpa)
    simpa using congrArg Prod.fst this
  obtain ⟨ρ, hρ⟩ := exists_perm_extend _ _ hinj
  have hρ' : ∀ v ∈ vars i.q2, ρ v = ren w v := fun v hv => hρ v (List.mem_toFinset.2 hv)
  refine ⟨hwf, ρ, ?_, ?_⟩
  · rw [← hhead]
    refine List.map_congr_left fun y hy => hρ' y ?_
    obtain ⟨α, hα, hyα⟩ := hwf.2.2.2.2.1 y hy
    exact List.mem_flatMap.2 ⟨α, hα, hyα⟩
  · rw [dist_congr hρ', ← symmCount_eq_dist]
    exact hcount

/-! ### Size bounds -/

theorem length_le_sum_binLen (l : List ℕ) : l.length ≤ (l.map binLen).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := one_le_binLen a
    omega

theorem size_le_of_mem_vars {q : CQ} {v : ℕ} (hv : v ∈ vars q) : Nat.size v ≤ q.size := by
  obtain ⟨α, hα, hvα⟩ := List.mem_flatMap.1 hv
  have h1 : binLen v ≤ (α.args.map binLen).sum := List.le_sum_of_mem (List.mem_map_of_mem hvα)
  have h2 : α.size ≤ (q.body.map Atom.size).sum := List.le_sum_of_mem (List.mem_map_of_mem hα)
  have h3 : Nat.size v ≤ binLen v := le_max_right _ _
  have h4 : (α.args.map binLen).sum ≤ α.size := by unfold Atom.size; omega
  have h5 : (q.body.map Atom.size).sum ≤ q.size := by unfold CQ.size; omega
  omega

theorem length_vars_le (q : CQ) : (vars q).length ≤ q.size := by
  have key : ∀ l : List Atom, (l.flatMap Atom.args).length ≤ (l.map Atom.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have := length_le_sum_binLen a.args
      have h4 : (a.args.map binLen).sum ≤ a.size := by unfold Atom.size; omega
      omega
  have := key q.body
  have h5 : (q.body.map Atom.size).sum ≤ q.size := by unfold CQ.size; omega
  unfold vars
  omega

theorem size_le_enc (i : Instance) : i.q1.size + i.q2.size ≤ (Spec.enc i).length := by
  simp only [Spec.enc, encInstance_apply, encInstanceFields, length_encPair]
  have := size_le_length_encCQ i.q1
  have := size_le_length_encCQ i.q2
  omega

theorem length_encList_pairs_le (l : List (ℕ × ℕ)) (K : ℕ)
    (h : ∀ p ∈ l, Nat.size p.1 ≤ K ∧ Nat.size p.2 ≤ K) :
    (encList (encPair encNat encNat) l).length ≤ l.length * (6 * K + 3) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [encList_cons, List.length_append, length_frame, length_encPair, length_encNat,
      List.length_cons]
    have := h p (by simp)
    have := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    nlinarith

/-! ### Completeness -/

theorem check_complete {i : Instance} (hi : i ∈ S) :
    ∃ w, check (i, w) = true ∧
      (encList (encPair encNat encNat) w).length ≤
        (6 * Polynomial.X ^ 2 + 9 * Polynomial.X : Polynomial ℕ).eval (Spec.enc i).length := by
  obtain ⟨hwf, ρ, hhead, hdist⟩ := hi
  set B := (Spec.enc i).length
  have hB := size_le_enc i
  have hsize1 : ∀ v ∈ vars i.q1, Nat.size v ≤ B := fun v hv => by
    have := size_le_of_mem_vars hv; omega
  have hsize2 : ∀ v ∈ vars i.q2, Nat.size v ≤ B := fun v hv => by
    have := size_le_of_mem_vars hv; omega
  have hlt1 : ∀ v ∈ vars i.q1, v < 2 ^ B := fun v hv => Nat.size_le.1 (hsize1 v hv)
  have hlt2 : ∀ v ∈ vars i.q2, v < 2 ^ B := fun v hv => Nat.size_le.1 (hsize2 v hv)
  -- the modified renaming
  let f : ℕ → ℕ := fun u => if ρ u ∈ vars i.q1 then ρ u else 2 ^ B + u
  have hfinj : Set.InjOn f {u | u ∈ vars i.q2} := by
    intro u hu v hv e
    simp only [f] at e
    split_ifs at e with h1 h2 h2
    · exact ρ.injective e
    · have := hlt1 _ h1; omega
    · have := hlt1 _ h2; omega
    · omega
  have hfinj' : Set.InjOn f (adom i.q2.canonicalInstance) := fun u hu v hv =>
    hfinj ((mem_adom_iff _ _).1 hu) ((mem_adom_iff _ _).1 hv)
  have hfsize : ∀ u ∈ vars i.q2, Nat.size (f u) ≤ B + 1 := by
    intro u hu
    simp only [f]
    split_ifs with h
    · have := hsize1 _ h; omega
    · refine Nat.size_le.2 ?_
      have := hlt2 u hu
      rw [pow_succ]; omega
  -- the head variables are mapped as by ρ
  have hhead2 : ∀ y ∈ i.q2.head, y ∈ vars i.q2 := fun y hy => by
    obtain ⟨α, hα, hyα⟩ := hwf.2.2.2.2.1 y hy
    exact List.mem_flatMap.2 ⟨α, hα, hyα⟩
  have hfhead : ∀ y ∈ i.q2.head, f y = ρ y := by
    intro y hy
    have : ρ y ∈ i.q1.head := hhead ▸ List.mem_map_of_mem hy
    obtain ⟨α, hα, hα'⟩ := hwf.2.2.2.1 _ this
    simp [f, show ρ y ∈ vars i.q1 from List.mem_flatMap.2 ⟨α, hα, hα'⟩]
  -- the witness
  let w : List (ℕ × ℕ) := (vars i.q2).dedup.map fun u => (u, f u)
  have hwfst : w.map Prod.fst = (vars i.q2).dedup := by simp [w, Function.comp_def]
  have hfst : (w.map Prod.fst).Nodup := hwfst ▸ List.nodup_dedup _
  have hrenw : ∀ u ∈ vars i.q2, ren w u = f u := fun u hu =>
    ren_eq hfst (List.mem_map.2 ⟨u, List.mem_dedup.2 hu, rfl⟩)
  refine ⟨w, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, nodupB_iff, wfB_iff, List.all_eq_true,
      List.contains_iff_mem]
    refine ⟨⟨⟨⟨⟨hwf, hfst⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [w, List.map_map]
      exact (List.nodup_dedup _).map_on fun x hx y hy e =>
        hfinj (List.mem_dedup.1 hx) (List.mem_dedup.1 hy) e
    · intro u hu; rw [hwfst]; exact List.mem_dedup.2 hu
    · rw [← hhead]
      exact List.map_congr_left fun y hy => (hrenw y (hhead2 y hy)).trans (hfhead y hy)
    · rw [symmCount_eq_dist, dist_congr hrenw]
      refine le_trans (dist_le_of_agree hfinj' (ρ.injective.injOn) ?_) hdist
      intro α hα hρα
      refine rename_congr fun v hv => ?_
      have : ρ v ∈ vars i.q1 := by
        refine List.mem_flatMap.2 ⟨_, List.mem_toFinset.1 hρα, ?_⟩
        simpa using List.mem_map_of_mem (f := ρ) hv
      simp [f, this]
  · have hlen : w.length ≤ B := by
      have := length_vars_le i.q2
      have := (List.dedup_sublist (vars i.q2)).length_le
      simp only [w, List.length_map]
      omega
    have := length_encList_pairs_le w (B + 1) fun p hp => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      have hu' := List.mem_dedup.1 hu
      exact ⟨by have := hsize2 u hu'; dsimp only; omega, hfsize u hu'⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    nlinarith

/-! ### Membership in NP -/

theorem S_mem_NP : S ∈ NP Spec.enc :=
  mem_NP_of_check (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
    (p := 6 * Polynomial.X ^ 2 + 9 * Polynomial.X) check_polyTime
    (fun _ _ h => check_sound h) (fun _ hi => check_complete hi)

theorem S_iff {i : Instance} (hp : Promise i) : i ∈ S ↔ IsYes i :=
  (isYes_iff hp).symm

end Proof
