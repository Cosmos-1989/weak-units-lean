module
public import WeakUnits.TripleComposition

@[expose] public section

/-! # The actual row of three two-cells on the four-dimensional site -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

open Rewriting.Computad
open StrictTower.Computad
open Rewriting.Computad.HorizontalScreen

variable {O E I J : Type} {A B C : Three.Obj}

abbrev Row (A : Three.Obj) := Triple (cells 2 1) A

def factors (f : Cell tripleShape A) : Row A := (globular 2 1).factors f

def composeName (t : Row A) : Cell tripleShape A := (globular 2 1).composeName t

theorem factors_name (t : Row A) : factors (composeName t) = t :=
  (globular 2 1).factors_compose t

theorem name_factors (f : Cell tripleShape A) : composeName (factors f) = f :=
  (globular 2 1).compose_factors f

theorem total_product (f : Cell tripleShape A) :
    (globular 3 2).read (Three.mul (test.on row.total) f) = (factors f).total (pairs 2 1) :=
  (congrArg (fun u => (globular 3 2).read (Three.mul ((description 3).on u) f))
    total_shape).trans ((globular 2 1).factors_total (pairs 2 1) f)

theorem middle_factor (f : Cell tripleShape A) :
    (globular 3 2).read (Three.mul (test.on row.middle) f) = (factors f).middle :=
  (congrArg (fun u => (globular 3 2).read (Three.mul ((description 3).on u) f))
    middle_shape).trans ((globular 2 1).factors_middle f)

end
end WeakUnits.StrictTower.Globes
