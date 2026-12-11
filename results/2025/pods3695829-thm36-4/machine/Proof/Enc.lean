import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-! # Viewing encoded instances as plain lists -/

namespace Proof
open Problem Turing.MultiTapeTM

/-- A fact as a raw pair (predicate, constants). -/
abbrev RFact := ℕ × List ℕ

abbrev encRF : RFact ↪ List Bool := encPair encNat (encList encNat)

def raw (f : Fact) : RFact := (f.pred, f.args)
def ofRaw (r : RFact) : Fact := ⟨r.1, r.2⟩

@[simp] theorem ofRaw_raw (f : Fact) : ofRaw (raw f) = f := rfl
@[simp] theorem raw_ofRaw (r : RFact) : raw (ofRaw r) = r := rfl

theorem raw_injective : Function.Injective raw := fun a b h => by
  rw [← ofRaw_raw a, h, ofRaw_raw]

theorem encFact_eq (f : Fact) : Spec.encFact f = encRF (raw f) := rfl

def decRF : Decoder encRF := Decoder.pair Decoder.nat (Decoder.list Decoder.nat)

section viewSet
variable {α β : Type} (e : α ↪ List Bool) (e' : β ↪ List Bool) (D : Decoder e') (r : α → β)

/-- The list of decoded codes of a finite set, in the order of `Spec.encFinset`. -/
def viewSet (s : Finset α) : List β := (Spec.sortedCodes e s).map D.decode

variable {e e' D r}

theorem mem_sortedCodes {s : Finset α} {c : List Bool} :
    c ∈ Spec.sortedCodes e s ↔ ∃ a ∈ s, e a = c := by
  simp [Spec.sortedCodes]

theorem encList_viewSet (hr : ∀ a, e' (r a) = e a) (s : Finset α) :
    encList e' (viewSet e e' D s) = Spec.encFinset e s := by
  change _ = encList encBits (Spec.sortedCodes e s)
  rw [encList_eq_encList_bits_map, viewSet, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id (Spec.sortedCodes e s)]
  apply List.map_congr_left
  intro c hc
  obtain ⟨a, -, rfl⟩ := mem_sortedCodes.1 hc
  simp [← hr a, D.decode_enc]

theorem mem_viewSet (hr : ∀ a, e' (r a) = e a) {s : Finset α} {b : β} :
    b ∈ viewSet e e' D s ↔ ∃ a ∈ s, r a = b := by
  simp only [viewSet, List.mem_map, mem_sortedCodes]
  constructor
  · rintro ⟨c, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by rw [← hr a, D.decode_enc]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, by rw [← hr a, D.decode_enc]⟩

end viewSet

/-- The view of an instance: database, tuple and bag as plain lists. -/
abbrev View := List RFact × List ℕ × List (RFact × ℕ)

abbrev encView : View ↪ List Bool :=
  encPair (encList encRF) (encPair (encList encNat) (encList (encPair encRF encNat)))

def rawPair (p : Fact × ℕ) : RFact × ℕ := (raw p.1, p.2)

def dbView (s : Finset Fact) : List RFact := viewSet Spec.encFact encRF decRF s

def bagView (s : Finset (Fact × ℕ)) : List (RFact × ℕ) :=
  viewSet (encPair Spec.encFact encNat) (encPair encRF encNat) (Decoder.pair decRF Decoder.nat) s

def view (i : Instance) : View := (dbView i.db, i.tuple, bagView i.bag)

theorem encView_view (i : Instance) : encView (view i) = Spec.enc i := by
  change _ = Spec.encTriple (Spec.toTriple i)
  simp only [view, Spec.encTriple, Spec.toTriple, encView, encPair_apply]
  rw [dbView, bagView, encList_viewSet (r := raw) (fun _ => rfl),
    encList_viewSet (r := rawPair) (fun _ => rfl)]

theorem mem_dbView {s : Finset Fact} {f : RFact} : f ∈ dbView s ↔ ofRaw f ∈ s := by
  rw [dbView, mem_viewSet (r := raw) (fun _ => rfl)]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_bagView {s : Finset (Fact × ℕ)} {p : RFact × ℕ} :
    p ∈ bagView s ↔ (ofRaw p.1, p.2) ∈ s := by
  rw [bagView, mem_viewSet (r := rawPair) (fun _ => rfl)]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa [rawPair] using ha
  · intro h; exact ⟨_, h, rfl⟩

theorem view_polyTime : ComputableInPolyTime view Spec.enc encView :=
  ComputableInPolyTime.of_eq encView_view

end Proof
