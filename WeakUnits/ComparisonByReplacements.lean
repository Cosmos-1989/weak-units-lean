module
public import WeakUnits.LabelsOnWords
public import WeakUnits.ComparisonByCells

@[expose] public section

/-! # The degree-two comparison from ordinary replacement labels -/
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
    {Q : ∀ j, Choices (v.letters j)}
    (F : ∀ j, Replacements (Q j) (v.images j))
    (r : ∀ j, (F j).Covers)
    (p : v.CoversLoops) (c : ContractsPadding E)
include u k z F r p c


theorem by_replacements (a : Domain G) (f : v.Assignment G) :
    a.terms.Relative (v.maps a f) := by
  have s := Outer.UnitPaths.Globe.segal k.fibrant
  have e : Fold.Complete Fold.Top.three (Outer.UnitPaths.Globe.cutLast T) := Fold.Top.cut_complete k
  exact by_cells u k z v (Q := fun j => (F j).valid u.lower) (D := Thicken.changes u.lower)
    (Thicken.into u.lower) (Thicken.into_equiv u.lower (Thicken.complete_cut k))
    (Thicken.faces_agree u.lower) (fun j => (F j).labels u.lower s e)
    (fun j => (F j).covers u.lower s e (r j)) p c a f

theorem nerve_by_replacements (f : v.Assignment G) :
    PathRestriction.All (select (Presents.lower₂ R) (top (letters₂ G).core)) (v.interpreted f) :=
  v.whole f (by_replacements u k z v F r p c (Domain.all G) f)

end

end Comparison

end
end WeakUnits.Cells.Plane
