module
public import WeakUnits.AdjoinedEndpoints

@[expose] public section

/-! # Combining old paths and the added weak units in the padded source -/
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

namespace Values
variable (v : Values (paths E) Y)

variable (η : v.Units) (f : v.Assignment G)

variable (a : Domain G) (w : a.terms.New) (R : Paths.Amount G)

variable (h : ¬ (letters₂ (Adjoin G)).generated ((Adjoin.pad R).word w.val))

theorem slot_path (p : v.UnitTest η) (g : (space ((v.problem a f).base w) Y).obj 1)
    (k : (v.problem a f).Input w g)
    (i : Slot (Domain.all (Adjoin G)) (newWord a w R h)) :
    v.Along (v.extend η f) i.val (v.liftPath f a w R g) := by
  rcases i with ⟨_,⟨⟨u,t⟩,rfl⟩,s⟩
  cases t with
  | old y => exact v.old_path η f a w R g k ⟨_,y⟩ s
  | extra t b d j e =>
    exact v.extra_path η f p _ (v.extended_ends η f a w R g k) t b d j e

theorem inputs (p : v.UnitTest η) : (v.insert η f a w R h).Inputs := by
  intro g k
  refine ⟨v.liftPath f a w R g,?_,v.extended_ends η f a w R g k,?_⟩
  · apply Site.Label.ext
    intro X s u
    exact (moved (Adjoin.pad R) (Adjoin.pad R) (v.lowerPath a f w g) s u).symm
  intro i
  exact (v.runs_iff (Domain.all (Adjoin G)) (v.extend η f) (newWord a w R h)
    _ i).mpr (v.slot_path η f a w R h p g k i)

end Values

end Comparison

end
end WeakUnits.Cells.Plane
