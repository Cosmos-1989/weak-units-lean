module
public import WeakUnits.PrincipalStrata

@[expose] public section

/-! # Base shapes at the second and third levels inside the strict three-category -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
noncomputable section
variable (P : Internal.Computad)

/-- A base in the plane has at most one box in each column,
measured directly on the three-dimensional shape. -/
def PlaneBase (x : (theta 3).Obj) : Prop := ∀ i, Shape.len (Shape.slot x i) ≤ 1

def VolumeBase (x : (theta 3).Obj) : Prop :=
  ∀ i j, Shape.len (Shape.slot (Shape.slot x i) j) ≤ 1

theorem plane_base (x : (theta 2).Obj) :
    PlaneBase ((Ambient.inc 2).obj x) ↔ NoTopCut 2 x := Iff.rfl

theorem volume_base (x : (theta 3).Obj) : VolumeBase x ↔ NoTopCut 3 x := Iff.rfl

/-- The three embeddings into the ambient skeleton have the
expected shapes, independently of how their labels were constructed. -/
theorem path_shape (a : P.partitions.Arrow₁) (p : Fibre P.partitions.nerve₁ a) :
    ((P.partitions.change₁ a).all.to p).shape =
      (Ambient.inc 3).obj ((Ambient.inc 2).obj ((Ambient.inc 1).obj p.shape)) := rfl

theorem plane_shape (a : P.partitions.Arrow₂) (p : Fibre P.partitions.nerve₂ a) :
    ((P.partitions.change₂ a).all.to p).shape =
      (Ambient.inc 3).obj ((Ambient.inc 2).obj p.shape) := rfl

theorem volume_shape (a : P.partitions.Arrow₃) (p : Fibre P.partitions.nerve₃ a) :
    ((P.partitions.change₃ a).all.to p).shape = (Ambient.inc 3).obj p.shape := rfl

end
end WeakUnits.StrictTower.Globes.Internal.Computad
