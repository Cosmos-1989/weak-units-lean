module
public import WeakUnits.WireCoverage

@[expose] public section

/-! # Two-dimensional comparison from coverage of loops and changes -/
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
open Theta.Positive.Rect
section
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    (u : Presents T R) (k : Outer.CompleteSegal T) (z : Multi.Top T)
    (v : Values (paths E) (Presents.lower₂ R))
    {Q : ∀ j, Choices (v.letters j)} (H : ∀ j, Tracks (Q j) (v.images j))
    (p : v.CoversLoops) (c : ContractsPadding E)
include u k z H p c

theorem covered_on_factors (a : Domain G) (f : v.Assignment G) :
    a.terms.Relative (v.maps a f) := by
  obtain ⟨η,t⟩ := v.units_exist u.lower.lower
    (Outer.UnitPaths.Globe.segal (Outer.UnitPaths.Globe.segal k.fibrant)).injective p
  exact relative_on_factors u k z v η H t c a f

theorem covered_on_nerve (f : v.Assignment G) :
    PathRestriction.All (select (Presents.lower₂ R) (top (letters₂ G).core)) (v.interpreted f) :=
  v.whole f (covered_on_factors u k z v H p c (Domain.all G) f)

end

end Comparison

end
end WeakUnits.Cells.Plane
