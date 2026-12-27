module
public import WeakUnits.TrackCoverage

@[expose] public section

/-! # One homotopy on the alphabet of changes supplies all simultaneous extensions -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison
variable {Y : Pre (siteCat 2)}

open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}

variable {G K L : U.Ends → Type}

namespace Tracks
variable {Q : Choices K} {b : Scene K Y 0} (T : Tracks Q b)
    (f : ∀ u, G u → K u) (t : Subst G K)
variable (a : Domain G) (w : a.terms.New)
variable (h : ∀ g, Nonempty (Codes Q f t g))

include h in
theorem extends_slots : Globes.Extends (a.attachment w) (a.terms.ground w)
    (ends f t a w b) (T.readers f t a w) := by
  intro x
  obtain ⟨c,r⟩ := a.add_missing w h x
  refine ⟨a.cut w (T.path f t c),?_,?_,?_⟩
  · intro j
    have e : j = 0 ∨ j = 1 := by omega
    rcases e with rfl|rfl
    · exact congrArg (fun z => a.cut w z) (T.left_end f t c)
    exact congrArg (fun z => a.cut w z) (T.right_end f t c)
  · apply Site.Label.ext
    intro X s e
    exact T.lower f t c s e
  intro i
  exact (a.slot_value w (T.path f t c) i).trans
    ((T.reads f t c _).trans (congrArg (T.readers f t a w i) (r i)))

def representatives : Globes.Representatives (a.attachment w) (a.terms.ground w)
    (ends f t a w b) :=
  Globes.representativesOf _ _ _ _ (T.covers_slots f t a w) (T.extends_slots f t a w h)

theorem available (i : Slot a w) : Nonempty ((T.representatives f t a w h).letters i) :=
  Globes.availableOf _ _ _ _ (T.covers_slots f t a w) (T.extends_slots f t a w h)
    (fun j => h (a.origin w j)) i

end Tracks

end Comparison

end
end WeakUnits.Cells.Plane
