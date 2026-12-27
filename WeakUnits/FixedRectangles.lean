module
public import WeakUnits.RectangularCoverage

@[expose] public section

/-! # Comparing the fixed rectangular coordinates with the whole globe boundary -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace FixedCells
open Pasting.Coordinates (joint)
open Pasting.Arc (fibre Rel from_fibre)
open Fold.Top (two three)
variable (R : Pre (siteCat 4))

theorem side_plane (i : Bool) :
    (rect R).act (side₂ i) (allowed₂ _) = (Presents.lower₂ R).act (Fold.face two i) := by
  apply congrArg (@R.act (Fold.small (Disks.pair 4 1)) (Fold.large (Disks.pair 4 1)))
  apply Subtype.ext
  change (rho 4).map (side₂ i) =
    (Reduction.top 3).i.map ((Reduction.top 2).i.map (two.faces.face i))
  cases i <;> exact Hom.ext rfl (fun _ _ _ _ => point_one rfl)

theorem side_cube (i : Bool) :
    (rect R).act (side₃ i) (allowed₃ _) = (Presents.lower₃ R).act (Fold.face three i) := by
  apply congrArg (@R.act (Fold.small (Disks.pair 4 2)) (Fold.large (Disks.pair 4 2)))
  apply Subtype.ext
  change (rho 4).map (side₃ i) = (Reduction.top 3).i.map (three.faces.face i)
  cases i <;> exact Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => point_one rfl))

theorem plane : ends₂ R = pair two (Presents.lower₂ R) :=
  congr (congrArg joint (side_plane R false)) (side_plane R true)

theorem cube : ends₃ R = pair three (Presents.lower₃ R) :=
  congr (congrArg joint (side_cube R false)) (side_cube R true)

variable {Y : Pre (siteCat n)} {r : Disks.Pair n}

theorem fixed {a b : (Y.obj (Fold.large r)).obj 0} (h : Rel (pair r Y) a b) :
    Rel (Fold.projection r Y) a b := by
  apply Pasting.Arc.send (Pasting.identity _) h
  intro u e
  have c := e.atEnd 0
  refine ⟨(Fold.projection r Y).app (Pasting.Arc.atEnd u 0),Fold.detect r ?_⟩
  intro i
  cases i
  · exact congrArg Prod.fst c
  exact congrArg Prod.snd c

end FixedCells

end
end WeakUnits.Theta.Positive.PureSite
