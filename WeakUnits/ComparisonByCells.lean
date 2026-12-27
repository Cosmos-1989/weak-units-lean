module
public import WeakUnits.TracksFromCells
public import WeakUnits.ComparisonFromCoverage

@[expose] public section

/-! # Degree-two comparison with cell labels and a common diagram of changes -/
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
    {D : Fold.Top.Diagram u.lower} {A : Pre (siteCat 2)} (i : Transform A D.space)
    (e : ∀ w, Pasting.HEquiv (i.val w)) (w : i.thenMap D.start = i.thenMap D.finish)
    (F : ∀ j, Labels D (Q j) (v.images j)) (r : ∀ j, (F j).Covers)
    (p : v.CoversLoops) (c : ContractsPadding E)
include u k z i e w F r p c

theorem by_cells (a : Domain G) (f : v.Assignment G) :
    a.terms.Relative (v.maps a f) := by
  obtain ⟨H⟩ := D.exists_relative i e w
  exact covered_on_factors u k z v (Q := Q) (fun j => (F j).tracks H
    (Fold.Top.cut_fibrant k) (Fold.Top.cut_complete k) (r j)) p c a f

theorem nerve_by_cells (f : v.Assignment G) :
    PathRestriction.All (select (Presents.lower₂ R) (top (letters₂ G).core)) (v.interpreted f) :=
  v.whole f (by_cells u k z v i e w F r p c (Domain.all G) f)

end

end Comparison

end
end WeakUnits.Cells.Plane
