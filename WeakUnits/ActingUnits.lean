module
public import WeakUnits.UnitSheets
public import WeakUnits.UnitsOnWires
public import WeakUnits.FreeTwoInduction

@[expose] public section

/-! # Realizing the equivalence between any generator and its padded image -/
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
variable {Q : Choices K} {b : Scene K Y 0}

/-- The representative needed for an action follows from coverage of
    the relative path classes as soon as the two evaluations agree there. -/
theorem represents (T : Tracks Q b) (k : InjectiveFibrant Y) (w : U.Ends) (x : K w)
    (y : Terms K w) (u : Chart.Equivalent b (Tile.symbol x) ⟨w,y⟩) : Nonempty (Q w x y) := by
  obtain ⟨t,l,r,h⟩ := Pasting.Arc.Rel.compress (evaluate_fib k _) u
  have d (j) : atEnd t j = Change.endpoints b w x y j := by
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
    · exact l
    exact r
  have e : (evaluate Y boundary).app t = Change.fixing b w x :=
    (h.atEnd 0).trans (congrArg (fun z => (space boundary Y).constant
      ((evaluate Y boundary).app z) 1) l)
  exact ⟨(T.covers w x y (PathRestriction.point t d e)).choose⟩

end Tracks

namespace Values
variable (v : Values (paths E) Y)

variable {X : Pre (theta 2)} (q : Presents X Y) (η : v.Units)

theorem on_units (p : v.Identities q η) (j : Fin 2) :
    Chart.Units q (v.images j) (v.unitsAt η j) := by
  intro n m e
  exact ⟨rfl,(congrArg (Fold.Identity diskPair q) ((v.images j).congr _ _
    (on_letter (η j) ⟨_,Loops.atWire e⟩))).mp (p j e)⟩

theorem acts (k : InjectiveFibrant X) (h : SegalFibrant (system 2) Y)
    (p : v.Identities q η) (j : Fin 2) {Q : Choices (v.letters j)}
    (T : Tracks Q (v.images j)) : v.Acts η j Q := by
  intro w x y _ _ s
  exact T.represents q.fibrant w x y
    (Chart.action q (v.images j) k h s (v.on_units q η p j) (v.on_units q η p j))

end Values

end Comparison

end
end WeakUnits.Cells.Plane
