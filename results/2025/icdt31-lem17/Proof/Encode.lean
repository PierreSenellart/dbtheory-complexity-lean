import Proof.Concrete

/-! # Encoding descriptors as tagged tuples, and sortedness of the enumeration -/

namespace Proof

open DescriptiveComplexity Spec

namespace Conc

noncomputable section

open Classical

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A]

def rT : RD A → Fin 5 × (Fin 4 → Fin 11)
  | .gf => (0, ![0, 0, 0, 0])
  | .ch ℓ => (1, ![labT ℓ, 0, 0, 0])
  | .ini σ ℓ => (2, ![slotT σ, labT ℓ, 0, 0])
  | .win a b c d => (3, ![labT a, labT b, labT c, labT d])
  | .goal => (4, ![0, 0, 0, 0])

def rC : RD A → Fin 8 → A
  | .ch ℓ => ![labX ℓ, labY ℓ, m A, m A, m A, m A, m A, m A]
  | .ini σ ℓ => ![slotX σ, slotY σ, labX ℓ, labY ℓ, m A, m A, m A, m A]
  | .win a b c d => ![labX a, labY a, labX b, labY b, labX c, labY c, labX d, labY d]
  | _ => fun _ => m A

def tT : TD A → Fin 3 × Fin 11 × Fin 3
  | .hd j => (0, 0, Fin.castSucc j)
  | .pa σ j => (1, slotT σ, j)
  | .tl a j => (2, Fin.castLE (by norm_num) a, Fin.castSucc j)

def tC : TD A → A
  | .pa σ _ => slotX σ
  | _ => m A

def dT : DD A → Fin 3 × Fin 11
  | .mk => (0, 0)
  | .ld => (1, 0)
  | .sl σ => (2, slotT σ)

def dC : DD A → Fin 2 → A
  | .sl σ => ![slotX σ, slotY σ]
  | _ => fun _ => m A

def enc (s : RD A × TD A × DD A) : E A :=
  ((rT s.1, tT s.2.1, dT s.2.2),
    ![rC s.1 0, rC s.1 1, rC s.1 2, rC s.1 3, rC s.1 4, rC s.1 5, rC s.1 6, rC s.1 7,
      tC s.2.1, dC s.2.2 0, dC s.2.2 1])

/-- The key of an output element: its lexicographic position. -/
def key (e : E A) : List (ℕ ⊕ A) :=
  [.inl e.1.1.1, .inl (e.1.1.2 0), .inr (e.2 0), .inr (e.2 1), .inl (e.1.1.2 1), .inr (e.2 2),
    .inr (e.2 3), .inl (e.1.1.2 2), .inr (e.2 4), .inr (e.2 5), .inl (e.1.1.2 3), .inr (e.2 6),
    .inr (e.2 7), .inl e.1.2.1.1, .inl e.1.2.1.2.1, .inr (e.2 8), .inl e.1.2.1.2.2,
    .inl e.1.2.2.1, .inl e.1.2.2.2, .inr (e.2 9), .inr (e.2 10)]

def keyR (r : RD A) : List (ℕ ⊕ A) :=
  [.inl (rT r).1, .inl ((rT r).2 0), .inr (rC r 0), .inr (rC r 1), .inl ((rT r).2 1),
    .inr (rC r 2), .inr (rC r 3), .inl ((rT r).2 2), .inr (rC r 4), .inr (rC r 5),
    .inl ((rT r).2 3), .inr (rC r 6), .inr (rC r 7)]

def keyT (t : TD A) : List (ℕ ⊕ A) :=
  [.inl (tT t).1, .inl (tT t).2.1, .inr (tC t), .inl (tT t).2.2]

def keyD (d : DD A) : List (ℕ ⊕ A) :=
  [.inl (dT d).1, .inl (dT d).2, .inr (dC d 0), .inr (dC d 1)]

theorem key_enc (s : RD A × TD A × DD A) :
    key (enc s) = keyR s.1 ++ (keyT s.2.1 ++ keyD s.2.2) := by
  simp [key, enc, keyR, keyT, keyD]

theorem key_injective : Function.Injective (key (A := A)) := by
  rintro ⟨⟨⟨f, t⟩, ⟨s, a, k⟩, ⟨d, st⟩⟩, v⟩ ⟨⟨⟨f', t'⟩, ⟨s', a', k'⟩, ⟨d', st'⟩⟩, v'⟩ h
  simp only [key, List.cons.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.val_inj] at h
  obtain ⟨rfl, h0, e0, e1, h1, e2, e3, h2, e4, e5, h3, e6, e7, rfl, rfl, e8, rfl, rfl, rfl, e9,
    e10, -⟩ := h
  have ht : t = t' := by
    funext i; fin_cases i <;> simp_all
  have hv : v = v' := by
    funext i; fin_cases i <;> simp_all
  subst ht hv; rfl

/-! ### Sortedness -/

theorem keyS_src {σ : Slot A} (h : σ ∈ srcs M) : slotY σ = m A := by
  simp only [srcs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at h
  rcases h with ((rfl | rfl) | ⟨x, -, rfl⟩) | rfl <;> rfl

theorem srcs_sorted (M : TMData A) : (srcs M).Pairwise fun a b => KLt (keyS a) (keyS b) := by
  have hsub : (srcs M).Sublist (slots A) := by
    simp only [srcs, slots, posAs, List.append_assoc]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    refine List.Sublist.append (List.Sublist.refl _) (List.Sublist.append ?_ ?_)
    · exact List.filter_sublist.map _
    · exact List.Sublist.cons_cons _ (List.nil_sublist _)
  exact slots_sorted.sublist hsub

theorem KLt_pad {a : ℕ} {k k' p : List (ℕ ⊕ A)} (hl : k.length = k'.length) (h : KLt k k') :
    KLt (.inl a :: (k ++ p)) (.inl a :: (k' ++ p)) := by
  rw [KLt_inl]
  exact Or.inr ⟨rfl, KLt_append_left _ _ _ _ hl h⟩

theorem keyR_ch (ℓ : Lab A) : keyR (RD.ch ℓ) = .inl 1 :: (keyL ℓ ++
    [.inl 0, .inr (m A), .inr (m A), .inl 0, .inr (m A), .inr (m A), .inl 0, .inr (m A),
      .inr (m A)]) := by
  simp [keyR, rT, rC, keyL]

theorem keyR_ini (σ : Slot A) (ℓ : Lab A) : keyR (RD.ini σ ℓ) = .inl 2 :: ((keyS σ ++ keyL ℓ) ++
    [.inl 0, .inr (m A), .inr (m A), .inl 0, .inr (m A), .inr (m A)]) := by
  simp [keyR, rT, rC, keyL, keyS]

theorem keyR_win (a b c d : Lab A) : keyR (RD.win a b c d) =
    .inl 3 :: ((keyL a ++ (keyL b ++ (keyL c ++ keyL d))) ++ []) := by
  simp [keyR, rT, rC, keyL]

theorem initPs_sorted (M : TMData A) :
    (initPs M).Pairwise fun p q => KLt (keyS p.1 ++ keyL p.2) (keyS q.1 ++ keyL q.2) := by
  unfold initPs
  refine pairwise_flatMap_key _ _ keyS (fun p => keyL p.2) _ 3 (fun _ => rfl) ?_ (srcs_sorted M)
    ?_
  · intro σ _ p hp
    simp only [List.mem_map] at hp; obtain ⟨ℓ, -, rfl⟩ := hp; rfl
  · intro σ _
    rw [List.pairwise_map]; exact labs_sorted

theorem winPs_sorted : (winPs A).Pairwise fun p q =>
    KLt (keyL p.1 ++ (keyL p.2.1 ++ (keyL p.2.2.1 ++ keyL p.2.2.2)))
      (keyL q.1 ++ (keyL q.2.1 ++ (keyL q.2.2.1 ++ keyL q.2.2.2))) := by
  unfold winPs
  refine pairwise_flatMap_key _ _ keyL (fun p => keyL p.2.1 ++ (keyL p.2.2.1 ++ keyL p.2.2.2)) _
    3 (fun _ => rfl) ?_ labs_sorted ?_
  · intro a _ p hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨b, -, c, -, d, -, rfl⟩ := hp; rfl
  intro a _
  refine pairwise_flatMap_key _ _ keyL (fun p => keyL p.2.2.1 ++ keyL p.2.2.2) _
    3 (fun _ => rfl) ?_ labs_sorted ?_
  · intro b _ p hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨c, -, d, -, rfl⟩ := hp; rfl
  intro b _
  refine pairwise_flatMap_key _ _ keyL (fun p => keyL p.2.2.2) _
    3 (fun _ => rfl) ?_ labs_sorted ?_
  · intro c _ p hp
    simp only [List.mem_map] at hp
    obtain ⟨d, -, rfl⟩ := hp; rfl
  intro c _
  rw [List.pairwise_map]; exact labs_sorted

theorem rdList_sorted (M : TMData A) :
    (rdList M).Pairwise fun a b => KLt (keyR a) (keyR b) := by
  have hk : ∀ r : RD A, ∃ s, keyR r = .inl ((rT r).1 : ℕ) :: s := fun r => ⟨_, rfl⟩
  have hfam : ∀ r ∈ (labs A).map RD.ch, ((rT r).1 : ℕ) = 1 := by
    intro r hr; simp only [List.mem_map] at hr; obtain ⟨_, -, rfl⟩ := hr; rfl
  have hfam2 : ∀ r ∈ ((initPs M).filter fun p => decide (InitErrC M p.1 p.2)).map
      (fun p => RD.ini p.1 p.2), ((rT r).1 : ℕ) = 2 := by
    intro r hr; simp only [List.mem_map] at hr; obtain ⟨_, -, rfl⟩ := hr; rfl
  have hfam3 : ∀ r ∈ ((winPs A).filter fun p => decide (ErrC M p.1 p.2.1 p.2.2.1 p.2.2.2)).map
      (fun p => RD.win p.1 p.2.1 p.2.2.1 p.2.2.2), ((rT r).1 : ℕ) = 3 := by
    intro r hr; simp only [List.mem_map] at hr; obtain ⟨_, -, rfl⟩ := hr; rfl
  unfold rdList rdReal
  refine pairwise_append_tag keyR _ _ (fun r => (rT r).1) (fun r => (rT r).1)
    (fun r _ => hk r) (fun r _ => hk r) ?_ ?_ (by simp)
  · intro a ha b hb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha | ha | ha
    · simp [rT]
    · rw [hfam a ha]; simp [rT]
    · rw [hfam2 a ha]; simp [rT]
    · rw [hfam3 a ha]; simp [rT]
  refine pairwise_append_tag keyR _ _ (fun r => (rT r).1) (fun r => (rT r).1)
    (fun r _ => hk r) (fun r _ => hk r) ?_ ?_ ?_
  · intro a ha b hb
    rw [hfam3 b hb]
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha | ha
    · simp [rT]
    · rw [hfam a ha]; simp
    · rw [hfam2 a ha]; simp
  · refine pairwise_append_tag keyR _ _ (fun r => (rT r).1) (fun r => (rT r).1)
      (fun r _ => hk r) (fun r _ => hk r) ?_ ?_ ?_
    · intro a ha b hb
      rw [hfam2 b hb]
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | ha
      · simp [rT]
      · rw [hfam a ha]; simp
    · refine pairwise_append_tag keyR _ _ (fun r => (rT r).1) (fun r => (rT r).1)
        (fun r _ => hk r) (fun r _ => hk r) ?_ (by simp) ?_
      · intro a ha b hb
        rw [hfam b hb]
        simp only [List.mem_singleton] at ha; subst ha; simp [rT]
      · rw [List.pairwise_map]
        exact labs_sorted.imp fun h => by rw [keyR_ch, keyR_ch]; exact KLt_pad rfl h
    · rw [List.pairwise_map]
      refine ((initPs_sorted M).filter _).imp fun h => ?_
      rw [keyR_ini, keyR_ini]; exact KLt_pad rfl h
  · rw [List.pairwise_map]
    refine (winPs_sorted.filter _).imp fun h => ?_
    rw [keyR_win, keyR_win]; exact KLt_pad rfl h

theorem tdList_sorted (M : TMData A) (r : RD A) :
    (tdList M r).Pairwise fun a b => KLt (keyT a) (keyT b) := by
  have hpa : ((srcs M).flatMap fun σ => [TD.pa σ 0, TD.pa σ 1, TD.pa σ 2]).Pairwise
      fun a b => KLt (keyT a) (keyT b) := by
    refine pairwise_flatMap_key _ _ (fun σ => [.inl 1, .inl (slotT σ), .inr (slotX σ)])
      (fun t => [.inl (tT t).2.2]) _ 3 (fun _ => rfl) ?_ ?_ ?_
    · intro σ _ t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> rfl
    · refine (srcs_sorted M).imp_of_mem fun {σ τ} hσ hτ h => ?_
      simp only [keyS, keyS_src hσ, keyS_src hτ] at h
      simp only [KLt_inl, KLt_inr, KLt_nil, lt_irrefl, true_and, false_or, and_false,
        or_false] at h ⊢
      exact h
    · intro σ _
      simp [KLt, tT]
  have htl : ∀ r : RD A, (tails r).Pairwise fun a b => KLt (keyT a) (keyT b) := by
    intro r
    cases r <;> simp only [tails, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, keyT, tT, tC, KLt_inl, KLt_inr, KLt_nil, Fin.coe_castLE,
      Fin.coe_castSucc, List.Pairwise.nil, IsEmpty.forall_iff, implies_true] <;> simp
  have hk : ∀ t : TD A, ∃ s, keyT t = .inl ((tT t).1 : ℕ) :: s := fun t => ⟨_, rfl⟩
  have h2 : ∀ r : RD A, ∀ b ∈ tails r, ((tT b).1 : ℕ) = 2 := by
    intro r b hb
    cases r <;> simp only [tails, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      rcases hb with rfl | hb <;> (try rcases hb with rfl | hb) <;> (try rcases hb with rfl | hb) <;>
      (try rcases hb with rfl | hb) <;> (try rcases hb with rfl | hb) <;>
      (try rcases hb with rfl | hb) <;> (try rcases hb with rfl | hb) <;>
      (try rcases hb with rfl | hb) <;> rfl
  have hsrc1 : ∀ b ∈ (srcs M).flatMap (fun σ => [TD.pa σ 0, TD.pa σ 1, TD.pa σ 2]),
      ((tT b).1 : ℕ) = 1 := by
    intro b hb
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain ⟨σ, -, rfl | rfl | rfl⟩ := hb <;> rfl
  have hmain : ∀ r : RD A, ([TD.hd 0, TD.hd 1] ++ (srcs M).flatMap (fun σ => [TD.pa σ 0, TD.pa σ 1,
      TD.pa σ 2]) ++ tails r).Pairwise fun a b => KLt (keyT a) (keyT b) := by
    intro r
    refine pairwise_append_tag keyT _ _ (fun t => (tT t).1) (fun t => (tT t).1)
      (fun t _ => hk t) (fun t _ => hk t) ?_ ?_ (htl _)
    · intro a ha b hb
      rw [h2 r b hb]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with (rfl | rfl) | ha
      · simp [tT]
      · simp [tT]
      · rw [hsrc1 a ha]; omega
    · refine pairwise_append_tag keyT _ _ (fun t => (tT t).1) (fun t => (tT t).1)
        (fun t _ => hk t) (fun t _ => hk t) ?_ (by simp [keyT, tT, tC]) hpa
      intro a ha b hb
      rw [hsrc1 b hb]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [tT]
  cases r with
  | goal => simp [tdList]
  | gf => exact hmain _
  | ch ℓ => exact hmain _
  | ini σ ℓ => exact hmain _
  | win a b c d => exact hmain _

theorem ddList_sorted : (ddList A).Pairwise fun a b => KLt (keyD a) (keyD b) := by
  have hk : ∀ d : DD A, ∃ s, keyD d = .inl ((dT d).1 : ℕ) :: s := fun d => ⟨_, rfl⟩
  unfold ddList
  refine pairwise_append_tag keyD _ _ (fun t => (dT t).1) (fun t => (dT t).1)
    (fun t _ => hk t) (fun t _ => hk t) ?_ (by simp [keyD, dT, dC]) ?_
  · intro a ha b hb
    simp only [List.mem_map] at hb
    obtain ⟨σ, -, rfl⟩ := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [dT]
  · rw [List.pairwise_map]
    refine slots_sorted.imp fun {a b} h => ?_
    have e : ∀ σ : Slot A, keyD (DD.sl σ) = .inl 2 :: (keyS σ ++ []) := fun σ => by
      simp [keyD, dT, dC, keyS]
    rw [e, e]; exact KLt_pad rfl h

/-- **The enumeration is sorted.** -/
theorem enum_sorted (M : TMData A) :
    ((enumS M).map enc).Pairwise fun a b => KLt (key a) (key b) := by
  rw [List.pairwise_map]
  unfold enumS
  refine pairwise_flatMap_key _ _ keyR (fun s => keyT s.2.1 ++ keyD s.2.2) _ 13 (fun _ => rfl)
    ?_ (rdList_sorted M) ?_
  · intro r _ s hs
    simp only [List.mem_flatMap, List.mem_map] at hs
    obtain ⟨t, -, d, -, rfl⟩ := hs
    exact key_enc _
  intro r _
  refine pairwise_flatMap_key _ _ keyT (fun s => keyD s.2.2) _ 4 (fun _ => rfl)
    ?_ (tdList_sorted M r) ?_
  · intro t _ s hs
    simp only [List.mem_map] at hs
    obtain ⟨d, -, rfl⟩ := hs
    rfl
  intro t _
  rw [List.pairwise_map]
  exact ddList_sorted

end

end Conc

end Proof
