module
public import Geometry.MarkedPairs

@[expose] public section

/-! # Functoriality of marked homotopy ends on the positive, pure and rectangular sites -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}

def positive (n : ℕ) : Pairs n ⥤ SSet.{0} where
  obj a := coherent (marks a) (value a)
  map f := Geometry.arrow ((input f).derivedAction (output f))
  map_id a := congrArg Geometry.arrow (Marking.Hom.derived_id (marks a) (read (value a)))
  map_comp f g := congrArg Geometry.arrow
    ((input g).derived_comp (output f) (input f) (output g))

def onPure (n : ℕ) : Pairs n ⥤ SSet.{0} where
  obj a := pureSite (marks a) (value a)
  map f := Geometry.arrow (PureSite.pureAction (input f) (output f))
  map_id a := congrArg Geometry.arrow (Marking.Hom.derived_id
    (PureSite.marking (marks a)) ((read (value a)).pull (PureSite.incl n).toFun))
  map_comp f g := congrArg Geometry.arrow
    ((PureSite.pullMarking (input g)).derived_comp ((output f).pull (PureSite.incl n).toFun)
      (PureSite.pullMarking (input f)) ((output g).pull (PureSite.incl n).toFun))

def onRows (n : ℕ) : Pairs n ⥤ SSet.{0} where
  obj a := grid (marks a) (value a)
  map f := Geometry.arrow (PureSite.rowAction (input f) (output f))
  map_id a := congrArg Geometry.arrow (Marking.Hom.derived_id
    (Disks.rectMarks (marks a)) ((read (value a)).pull (Rect.rho n).toFun))
  map_comp f g := congrArg Geometry.arrow
    ((Disks.moved (input g)).derived_comp ((output f).pull (Rect.rho n).toFun)
      (Disks.moved (input f)) ((output g).pull (Rect.rho n).toFun))

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
