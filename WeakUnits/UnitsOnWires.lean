module
public import WeakUnits.ConstantDiskFaces
public import WeakUnits.BlankDisk

@[expose] public section

/-! # Pointwise identity classes provide all prescribed unit paths on wires -/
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

theorem projected (f : v.Assignment G) (x : Alphabet.Word (two G)) (j : Fin 2) :
    (evaluate Y boundary).app (v.point f x j) = rimAt x (v.bottom f j) := by
  apply Site.Label.ext
  intro A s _
  exact ((v.images j).natural s ((Subst.rename (f j)).word x) trivial).symm.trans
    ((v.images j).congr _ _ ((Subst.rename (f j)).nerve.natural s x).symm)

variable {X : Pre (theta 2)} (q : Presents X Y) (η : v.Units)

def Identities : Prop := ∀ j e, Fold.Identity diskPair q (v.point η (blank e) j)

/-- This only asks that each unit value belong to the identity class.
    No choice of a path between the two comparisons is needed here. -/
theorem unit_test (k : InjectiveFibrant X) (p : v.Identities q η) : v.UnitTest η := by
  intro l h e
  have t (j) : (evaluate Y boundary).app (v.point η (blank e) j) =
      atEnd (rimAt (blank e) l) j :=
    (v.projected η _ j).trans (congrArg (rimAt (blank e)) (h j))
  exact Fold.joins_over diskPair q k skin_eq face_on (rimAt (blank e) l) (sides_blank e l)
    (p 0 e) (p 1 e) (t 0) (t 1)

end Values

end Comparison

end
end WeakUnits.Cells.Plane
