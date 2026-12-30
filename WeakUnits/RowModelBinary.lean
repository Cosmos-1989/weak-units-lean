module
public import WeakUnits.RowModelMaps
public import WeakUnits.ProductNerveIso
public import WeakUnits.SelectorProduct

@[expose] public section

/-! # Closure of the marked positive nerve under binary products -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
variable {n : Nat} {P Q R : Space (site n)}
    {A : Marking (globes n) P} {F : Marking (globes n) Q} {G : Marking (globes n) R}
namespace ModelFor
open Assembly (pairMarks)
open Tower.Tensor
open Cells.Native.Globular.Products (base binary)

def change (X : ModelFor A) (u : Marking.Hom A F) (v : Marking.Hom F A)
    (l : u.seq v = Marking.Hom.unit _) (r : v.seq u = Marking.Hom.unit _) : ModelFor F where
  obj := X.obj
  encode := X.encode.seq u
  decode := v.seq X.decode
  left := (congrArg (fun t : Marking.Hom A A => X.encode.seq (t.seq X.decode)) l).trans X.left
  right := (congrArg (fun t : Marking.Hom A A => v.seq (t.seq u)) X.right).trans r

def binaryNerve (X Y : Model n) :
    ModelFor (pairMarks (Decoding.weakUnits X) (Decoding.weakUnits Y)) where
  obj := Globular.Products.binary X Y
  encode := nervePair (base n) (base n) X.property Y.property PUnit.unit
  decode := nerveMerge (base n) (base n) X.property Y.property PUnit.unit
  left := project_inverse (base n) (base n) X.property Y.property PUnit.unit
  right := inverse_project (base n) (base n) X.property Y.property PUnit.unit

def pair (X : ModelFor A) (Y : ModelFor F) : ModelFor (pairMarks A F) :=
  change (binaryNerve X.obj Y.obj) (Selector.over X.encode Y.encode)
    (Selector.over X.decode Y.decode)
    (congr (congrArg Selector.over X.left) Y.left)
    (congr (congrArg Selector.over X.right) Y.right)

end ModelFor
end
end WeakUnits.Cells.Native
