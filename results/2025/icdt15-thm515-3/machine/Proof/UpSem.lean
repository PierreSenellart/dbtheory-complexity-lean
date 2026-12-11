import Proof.Basic
import Proof.HardU
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Upper bound, part 1: Boolean checks on raw lists and their meaning

Finite maps are given as association lists `List (ℕ × ℕ)`, read with default `0` (`lk`).
-/

namespace Problem.Up

open Finset

abbrev Map := List (ℕ × ℕ)

def lk (m : Map) (v : ℕ) : ℕ := ((m.find? fun p => decide (p.1 = v)).map Prod.snd).getD 0

def mapOf (f : ℕ → ℕ) (K : List ℕ) : Map := K.map fun u => (u, f u)

lemma lk_mapOf (f : ℕ → ℕ) {K : List ℕ} {u : ℕ} (hu : u ∈ K) : lk (mapOf f K) u = f u := by
  unfold lk mapOf
  induction K with
  | nil => simp at hu
  | cons a K ih =>
    by_cases hau : a = u
    · subst hau; simp
    · have hu' : u ∈ K := by simpa [Ne.symm hau] using hu
      simp only [List.map_cons, List.find?_cons, hau, decide_false]
      exact ih hu'

lemma lk_of_mem {m : Map} {u v : ℕ} (hnd : (m.map Prod.fst).Nodup) (h : (u, v) ∈ m) :
    lk m u = v := by
  unfold lk
  induction m with
  | nil => simp at h
  | cons p m ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hpu : p.1 ≠ u := fun e => hnd.1 ⟨(u, v), h, e.symm ▸ rfl⟩
      simp only [List.find?_cons, hpu, decide_false]
      exact ih hnd.2 h

lemma mem_of_lk {m : Map} {u : ℕ} (hu : u ∈ m.map Prod.fst) : (u, lk m u) ∈ m := by
  unfold lk
  induction m with
  | nil => simp at hu
  | cons p m ih =>
    by_cases hpu : p.1 = u
    · obtain ⟨a, b⟩ := p
      simp only at hpu
      subst hpu
      simp
    · have hu' : u ∈ m.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hu
        exact hu.resolve_left (Ne.symm hpu)
      simp only [List.find?_cons, hpu, decide_false]
      exact List.mem_cons_of_mem _ (ih hu')

/-! ### Finite sets of atoms from raw lists -/

def fs (F : List RA) : Finset Atom := (F.map toAtom).toFinset

lemma mem_fs {F : List RA} {α : Atom} : α ∈ fs F ↔ ∃ a ∈ F, toAtom a = α := by
  simp [fs]

lemma toAtom_mem_fs {F : List RA} {a : RA} : toAtom a ∈ fs F ↔ a ∈ F := by
  simp only [mem_fs]
  exact ⟨fun ⟨b, hb, e⟩ => toAtom_injective e ▸ hb, fun h => ⟨a, h, rfl⟩⟩

def renR (m : Map) (a : RA) : RA := (a.1, a.2.map (lk m))

lemma toAtom_renR (m : Map) (a : RA) : toAtom (renR m a) = (toAtom a).rename (lk m) := rfl

def adomR (F : List RA) : List ℕ := F.flatMap Prod.snd

lemma mem_adomR {F : List RA} {v : ℕ} : v ∈ adomR F ↔ v ∈ adom (fs F) := by
  rw [mem_adom]
  simp only [adomR, List.mem_flatMap, mem_fs]
  constructor
  · rintro ⟨a, ha, hv⟩; exact ⟨_, ⟨a, ha, rfl⟩, hv⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩; exact ⟨a, ha, hv⟩

/-! ### Homomorphisms -/

def homR (m : Map) (t : List ℕ) (F : List RA) (t' : List ℕ) (F' : List RA) : Bool :=
  decide (t.map (lk m) = t') && F.all fun a => decide (renR m a ∈ F')

lemma isHom_iff_raw {f : ℕ → ℕ} {t t' : List ℕ} {F F' : List RA} :
    IsHom (fs F, t) (fs F', t') f ↔ t.map f = t' ∧ ∀ a ∈ F, toAtom (a.1, a.2.map f) ∈ fs F' := by
  unfold IsHom
  simp only
  apply and_congr_right
  intro _
  constructor
  · intro h a ha; exact h _ (toAtom_mem_fs.2 ha)
  · intro h α hα
    obtain ⟨a, ha, rfl⟩ := mem_fs.1 hα
    exact h a ha

lemma homR_iff {m : Map} {t t' : List ℕ} {F F' : List RA} :
    homR m t F t' F' = true ↔ IsHom (fs F, t) (fs F', t') (lk m) := by
  rw [isHom_iff_raw]
  simp only [homR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply and_congr_right
  intro _
  exact forall₂_congr fun a _ => by rw [← toAtom_mem_fs]; rfl

/-- A map restricted to the relevant variables. -/
lemma isHom_mapOf {f : ℕ → ℕ} {t t' : List ℕ} {F F' : List RA} (h : IsHom (fs F, t) (fs F', t') f) :
    IsHom (fs F, t) (fs F', t') (lk (mapOf f (t ++ adomR F))) :=
  h.congr fun x hx => lk_mapOf f (by
    rcases hx with hx | hx
    · exact List.mem_append_right _ (mem_adomR.2 hx)
    · exact List.mem_append_left _ hx)

/-- The values of a homomorphism on the relevant variables lie in the target. -/
lemma isHom_values {f : ℕ → ℕ} {t t' : List ℕ} {F F' : List RA} (h : IsHom (fs F, t) (fs F', t') f)
    {u : ℕ} (hu : u ∈ t ++ adomR F) : f u ∈ t' ++ adomR F' := by
  rcases List.mem_append.1 hu with hu | hu
  · have h1 : t.map f = t' := h.1
    rw [← h1]; exact List.mem_append_left _ (List.mem_map_of_mem hu)
  · exact List.mem_append_right _ (mem_adomR.2 (h.mapsTo_adom u (mem_adomR.1 hu)))

/-! ### Cores -/

def surjR (m : Map) (F : List RA) : Bool :=
  (adomR F).all fun v => (adomR F).any fun u => decide (lk m u = v)

lemma surjR_iff {m : Map} {F : List RA} :
    surjR m F = true ↔ ∀ v ∈ adom (fs F), ∃ u ∈ adom (fs F), lk m u = v := by
  simp only [surjR, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, mem_adomR]

def coreR (m : Map) (t : List ℕ) (F : List RA) : Bool := !homR m t F t F || surjR m F

lemma coreR_of_isCoreEx {t : List ℕ} {F : List RA} (h : IsCoreEx (fs F, t)) (m : Map) :
    coreR m t F = true := by
  unfold coreR
  cases hh : homR m t F t F
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    exact surjR_iff.2 (h _ (homR_iff.1 hh))

/-- Small maps: keys and values in given lists, and no more entries than keys. -/
def Small (K V : List ℕ) (m : Map) : Prop :=
  (∀ p ∈ m, p.1 ∈ K ∧ p.2 ∈ V) ∧ m.length ≤ K.length

lemma small_mapOf {f : ℕ → ℕ} {K V : List ℕ} (h : ∀ u ∈ K, f u ∈ V) : Small K V (mapOf f K) := by
  refine ⟨fun p hp => ?_, by simp [mapOf]⟩
  simp only [mapOf, List.mem_map] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  exact ⟨hu, h u hu⟩

lemma isCoreEx_of_coreR {t : List ℕ} {F : List RA}
    (h : ∀ m, Small (t ++ adomR F) (t ++ adomR F) m → coreR m t F = true) :
    IsCoreEx (fs F, t) := by
  intro f hf v hv
  have hc := h _ (small_mapOf (fun u hu => isHom_values hf hu))
  unfold coreR at hc
  rw [homR_iff.2 (isHom_mapOf hf)] at hc
  simp only [Bool.not_true, Bool.false_or] at hc
  obtain ⟨u, hu, e⟩ := surjR_iff.1 hc v hv
  refine ⟨u, hu, ?_⟩
  rw [← e, lk_mapOf f (List.mem_append_right _ (mem_adomR.2 hu))]

/-! ### Duplicate-free lists -/

def dd {α : Type} [DecidableEq α] (l : List α) : List α := l.eraseDupsBy fun a b => decide (a = b)

lemma mem_dd {α : Type} [DecidableEq α] {l : List α} {a : α} : a ∈ dd l ↔ a ∈ l :=
  List.mem_eraseDupsBy_eq

lemma nodup_dd {α : Type} [DecidableEq α] (l : List α) : (dd l).Nodup := List.nodup_eraseDupsBy_eq l

lemma length_dd_eq_card (F : List RA) : (dd F).length = (fs F).card := by
  have : fs F = ((dd F).map toAtom).toFinset := by
    ext α; simp [fs, mem_dd]
  rw [this, List.toFinset_card_of_nodup ((nodup_dd F).map toAtom_injective), List.length_map]

lemma length_filter_dd_eq_card (F : List RA) (p : RA → Bool) :
    ((dd F).filter p).length = ((fs F).filter fun α => p (α.rel, α.args)).card := by
  have : (fs F).filter (fun α => p (α.rel, α.args)) = (((dd F).filter p).map toAtom).toFinset := by
    ext α
    simp only [Finset.mem_filter, mem_fs, List.mem_toFinset, List.mem_map, List.mem_filter, mem_dd]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hp⟩; exact ⟨a, ⟨ha, hp⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hp⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hp⟩
  rw [this, List.toFinset_card_of_nodup (((nodup_dd F).filter _).map toAtom_injective),
    List.length_map]

end Problem.Up
