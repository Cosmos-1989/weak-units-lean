module
public import WeakUnits.FoldedBoundary
public import WeakUnits.PaddedInputs

@[expose] public section

/-! # Both sides of an added loop are exactly the same generating wire -/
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


abbrev diskPair : Disks.Pair 2 := Disks.pair 2 1

theorem skin_eq : boundary = Fold.skin diskPair := top_boundary 2

theorem face_on (i : Bool) :
    boundary.has (x := Fold.small diskPair) (Fold.face diskPair i) := by
  rw [skin_eq]
  exact Fold.side _ _

theorem blank_faces (e : Sigma E) :
    (pureNerve (two (Loops E))).res (Fold.face diskPair false) (blank e) =
      (pureNerve (two (Loops E))).res (Fold.face diskPair true) (blank e) := by
  refine Native.String.ext (fun _ _ => rfl) ?_
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  refine Native.String.ext ?_ (fun j => Fin.elim0 j)
  intro k hk
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
  rfl

theorem sides_blank (e : Sigma E) {n} (l : (space (Base (Loops E)) Y).obj n) :
    (rimAt (blank e) l).val _ (face_on false) = (rimAt (blank e) l).val _ (face_on true) :=
  l.congr _ _ (blank_faces e)

end Comparison

end
end WeakUnits.Cells.Plane
