import Proof.Interp

/-!
# The interpreted structures are well-formed
-/

namespace Thm27

open FirstOrder Language Structure DescriptiveComplexity

variable {V : Type} [Language.graph.Structure V] [LinearOrder V] [Finite V] [Nonempty V]

variable (V) in
/-- The least vertex. -/
noncomputable def bot : V := (Finite.exists_min (id : V → V)).choose

theorem bot_le (z : V) : bot V ≤ z := (Finite.exists_min (id : V → V)).choose_spec z

theorem isBot_iff (a : V) : (∀ z, a ≤ z) ↔ a = bot V :=
  ⟨fun h => le_antisymm (h _) (bot_le a), fun h z => h ▸ bot_le z⟩

theorem fin2_ext {f g : Fin 2 → V} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  funext i; fin_cases i <;> assumption

theorem proper_single {x : interp.Map V} (hs : x.1.shape = .single) :
    Proper x ↔ x = mk x.1 (fun _ => bot V) := by
  rw [Proper, hs, ShapeP, isBot_iff, isBot_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact Prod.ext rfl (fin2_ext h0 h1)
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

theorem proper_vert {x : interp.Map V} (hs : x.1.shape = .vert) :
    Proper x ↔ x = mk x.1 ![x.2 0, bot V] := by
  rw [Proper, hs, ShapeP, isBot_iff]
  constructor
  · intro h1
    exact Prod.ext rfl (fin2_ext rfl h1)
  · intro h
    rw [h]
    rfl

theorem proper_mk_single {t : Tg} (hs : t.shape = .single) : Proper (mk t (fun _ => bot V)) := by
  rw [proper_single hs]; rfl

theorem proper_mk_vert {t : Tg} (hs : t.shape = .vert) (v : V) : Proper (mk t ![v, bot V]) := by
  rw [proper_vert hs]; rfl

/-- Two proper elements with the same tag, not an edge tag, and the same first coordinate
when they are per-vertex, are equal. -/
theorem proper_ext {x y : interp.Map V} (hx : Proper x) (hy : Proper y) (ht : x.1 = y.1)
    (he : x.1.shape ≠ .edge) (hv : x.1.shape = .vert → x.2 0 = y.2 0) : x = y := by
  rcases hs : x.1.shape with _ | _ | _ | _
  · rw [proper_single hs] at hx
    rw [ht] at hs
    rw [proper_single hs] at hy
    rw [hx, hy, ht]
  · rw [proper_vert hs] at hx
    have h0 := hv hs
    rw [ht] at hs
    rw [proper_vert hs] at hy
    rw [hx, hy, ht, h0]
  · exact absurd hs he
  · rw [Proper, hs] at hx
    exact hx.elim

/-! ### Tag facts -/

theorem argTag_some {t : Tg} {k : Fin 2} {t' : Tg} (h : t.argTag k = some t') :
    (t.kind = .posE ∨ t.kind = .negE) ∧ (t'.kind = .varS ∨ t'.kind = .cstS) ∧
      (t'.shape = .single ∨ t' = .su) ∧ t'.shape ≠ .edge ∧ (t'.shape = .vert → t' = .su) ∧
      (t' = .su → t'.shape = .vert) := by
  cases t <;> fin_cases k <;> simp [Tg.argTag] at h <;> subst h <;> simp [Tg.kind, Tg.shape]

theorem argTag_zero_of_one {t t' : Tg} (h : t.argTag 1 = some t') : ∃ t₀, t.argTag 0 = some t₀ := by
  cases t <;> simp [Tg.argTag] at h ⊢

theorem pt_inj {k k' : Fin 2} (h : Tg.pt k = Tg.pt k') : k = k' := by
  fin_cases k <;> fin_cases k' <;> simp_all [Tg.pt]

theorem pt_shape (k : Fin 2) : (Tg.pt k).shape = .single := by fin_cases k <;> rfl
theorem pt_kind (k : Fin 2) : (Tg.pt k).kind = .point := by fin_cases k <;> rfl

/-! ### Well-formedness -/

theorem wf : Spec.WF (interp.Map V) := by
  refine ⟨fun x => ?_, fun x y h => ?_, fun a j h => ?_, fun s j h => ?_, fun a j s h => ?_,
    fun x h => ?_, fun x y z h => ?_, fun x y h => ?_, fun a j s t h => ?_, fun a j s i h => ?_⟩
  · simp only [posAtom_iff, negAtom_iff, isVar_iff, isCst_iff, num_iff]
    generalize x.1.kind = k
    cases k <;> by_cases hP : Proper x <;> simp [hP]
  · rw [lt_iff] at h
    rcases x with ⟨tx, fx⟩
    rcases y with ⟨ty, fy⟩
    simp only [Tg.ltTag] at h
    obtain ⟨hx, hy, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl, -⟩⟩ := h <;>
      exact ⟨(num_iff _).mpr ⟨rfl, hx⟩, (num_iff _).mpr ⟨rfl, hy⟩⟩
  · rw [predBit_iff] at h
    obtain ⟨ha, hj, hk, k, hjk, -⟩ := h
    refine ⟨?_, (num_iff _).mpr ⟨by rw [hjk]; exact pt_kind k, hj⟩⟩
    rcases hk with hk | hk
    · exact Or.inl ((posAtom_iff _).mpr ⟨hk, ha⟩)
    · exact Or.inr ((negAtom_iff _).mpr ⟨hk, ha⟩)
  · rw [nameBit_iff] at h
    obtain ⟨hs, hj, ⟨hk, -, k, hjk, -⟩ | ⟨h1, h2, -⟩⟩ := h
    · refine ⟨?_, (num_iff _).mpr ⟨by rw [hjk]; exact pt_kind k, hj⟩⟩
      rcases hk with hk | hk
      · exact Or.inl ((isVar_iff _).mpr ⟨hk, hs⟩)
      · exact Or.inr ((isCst_iff _).mpr (Or.inl hk))
    · exact ⟨Or.inl ((isVar_iff _).mpr ⟨by rw [h1]; rfl, hs⟩),
        (num_iff _).mpr ⟨by rw [h2]; rfl, hj⟩⟩
  · rw [arg_iff] at h
    obtain ⟨ha, hj, hs, k, ⟨hjk, hk⟩, -⟩ := h
    obtain ⟨h1, h2, -⟩ := argTag_some hk
    refine ⟨?_, (num_iff _).mpr ⟨by rw [hjk]; exact pt_kind k, hj⟩, ?_⟩
    · rcases h1 with h1 | h1
      · exact Or.inl ((posAtom_iff _).mpr ⟨h1, ha⟩)
      · exact Or.inr ((negAtom_iff _).mpr ⟨h1, ha⟩)
    · rcases h2 with h2 | h2
      · exact Or.inl ((isVar_iff _).mpr ⟨h2, hs⟩)
      · exact Or.inr ((isCst_iff _).mpr (Or.inl h2))
  · rw [lt_iff] at h
    rcases x with ⟨tx, fx⟩
    simp only at h
    obtain ⟨-, -, h | ⟨-, -, h⟩⟩ := h
    · rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> exact Tg.noConfusion h2
    · exact lt_irrefl _ h
  · obtain ⟨h1, h2⟩ := h
    rw [lt_iff] at h1 h2 ⊢
    obtain ⟨hx, hy, h1⟩ := h1
    obtain ⟨-, hz, h2⟩ := h2
    refine ⟨hx, hz, ?_⟩
    rcases x with ⟨tx, fx⟩
    rcases y with ⟨ty, fy⟩
    rcases z with ⟨tz, fz⟩
    simp only at h1 h2 ⊢
    unfold Tg.ltTag at h1 h2 ⊢
    rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl, a3⟩ <;>
    rcases h2 with (⟨b1, rfl⟩ | ⟨b1, rfl⟩ | ⟨b1, rfl⟩) | ⟨b1, rfl, b3⟩ <;>
    first | exact Or.inr ⟨rfl, rfl, lt_trans a3 b3⟩ | simp_all
  · obtain ⟨hx, hy⟩ := h
    rw [num_iff] at hx hy
    rw [lt_iff, lt_iff]
    obtain ⟨kx, px⟩ := hx
    obtain ⟨ky, py⟩ := hy
    rcases x with ⟨tx, fx⟩
    rcases y with ⟨ty, fy⟩
    cases tx <;> simp [Tg.kind] at kx <;> cases ty <;> simp [Tg.kind] at ky <;>
      simp [Tg.ltTag, px, py]
    · exact proper_ext px py rfl (by simp [Tg.shape]) (by simp [Tg.shape])
    · exact proper_ext px py rfl (by simp [Tg.shape]) (by simp [Tg.shape])
    · rcases lt_trichotomy (fx 0) (fy 0) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (proper_ext px py rfl (by simp [Tg.shape]) (fun _ => h)))
      · exact Or.inr (Or.inr h)
  · obtain ⟨h1, h2⟩ := h
    rw [arg_iff] at h1 h2
    obtain ⟨-, -, hs, k, ⟨hjk, hk⟩, hc⟩ := h1
    obtain ⟨-, -, ht, k', ⟨hjk', hk'⟩, hc'⟩ := h2
    obtain rfl := pt_inj (hjk.symm.trans hjk')
    rw [hk] at hk'
    obtain ⟨-, -, -, he, hv, -⟩ := argTag_some hk
    have hst : s.1 = t.1 := Option.some_inj.mp hk'
    refine proper_ext hs ht hst he fun hsv => ?_
    have := hv hsv
    rw [hc this, hc' (hst ▸ this)]
  · obtain ⟨h1, h2⟩ := h
    rw [arg_iff] at h1
    obtain ⟨ha, hj, -, k, ⟨hjk, hk⟩, -⟩ := h1
    rw [lt_iff] at h2
    obtain ⟨hi, -, h2⟩ := h2
    -- `j` is `p1`, so `k = 1` and `i = p0`
    have hi0 : i.1 = Tg.pt 0 ∧ k = 1 := by
      unfold Tg.ltTag at h2
      fin_cases k <;> simp [Tg.pt] at hjk <;> simp_all [Tg.pt]
    obtain ⟨hi0, rfl⟩ := hi0
    obtain ⟨t₀, ht₀⟩ := argTag_zero_of_one hk
    obtain ⟨-, -, hsh, -, -, hsu⟩ := argTag_some ht₀
    refine ⟨mk t₀ (if t₀ = .su then ![a.2 (a.1.argCoord 0), bot V] else fun _ => bot V), ?_⟩
    rw [arg_iff]
    refine ⟨ha, hi, ?_, 0, ⟨hi0, ht₀⟩, fun h => ?_⟩
    · by_cases h : t₀ = .su
      · simp only [h, ite_true]
        exact proper_mk_vert rfl _
      · simp only [h, ite_false]
        exact proper_mk_single (hsh.resolve_right h)
    · simp only [mk_fst] at h
      simp [h]

end Thm27
