module
public import Geometry.ModelForProducts
public import Geometry.StrictSourceSums
public import WeakUnits.RowModelSums

@[expose] public section

/-! # The coproduct of represented diagrams with its marked nerve cocone -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Disks (globes)
noncomputable section
variable {n : ℕ} {I : Type} {E : I → Space (site n)} {D : ∀ i, Marking (globes n) (E i)}
    (Y : ∀ i, ModelFor (D i))
abbrev indexed (i : I) := object (Y i)
def cofan : Cofan (indexed Y) :=
  Cofan.mk (object (ModelFor.sum Y)) (fun i =>
    ModelFor.map (Y i) (ModelFor.sum Y) (Assembly.Coproduct.injection D i))

theorem inclusion (i : I) :
    (cofan Y).inj i = StrictSums.ι (indexed Y) i :=
  ModelFor.map_inclusion Y i

theorem same_cofan : cofan Y = StrictSums.fan (indexed Y) := by
  have e : (fun i => (cofan Y).inj i) = (fun i => StrictSums.ι (indexed Y) i) :=
    funext (inclusion Y)
  exact congrArg (Cofan.mk (object (ModelFor.sum Y))) e

def sumUniversal : IsColimit (cofan Y) :=
  (same_cofan Y).symm ▸ StrictSums.colimitFan (indexed Y)

end
end WeakUnits.Geometry.GlobularRows
