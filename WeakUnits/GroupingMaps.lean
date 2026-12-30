module
public import WeakUnits.BlockRefinements

@[expose] public section

/-! # Coordinate descriptions of all active positive maps between pure two-shapes -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Interval

def arrow (f : Grouping (sizeOfShape X) (sizeOfShape Y)) : Theta.Hom X.outer Y.outer where
  outer := f.outer.map
  inner i j h := OrdinalShape.map (X.slot i).shape (Y.slot j).shape (f.inner i j h).map

theorem positive (f : Grouping (sizeOfShape X) (sizeOfShape Y)) :
    (site 2).has (arrow f) :=
  ⟨f.outer.strict,fun i j h => ⟨(f.inner i j h).strict,fun _ _ _ => trivial⟩⟩

theorem active (f : Grouping (sizeOfShape X) (sizeOfShape Y)) :
    (Support.thetaSystem 2).active (arrow f) :=
  ⟨f.outer.ends,fun i j h => ⟨(f.inner i j h).ends,fun _ _ _ => trivial⟩⟩

def group (g : Theta.Hom X.outer Y.outer) (p : (site 2).has g)
    (q : (Support.thetaSystem 2).active g) : Grouping (sizeOfShape X) (sizeOfShape Y) where
  outer := ⟨g.outer,p.1,q.1⟩
  inner i j h := ⟨Theta.Hom.outer (g.inner i j h),(p.2 i j h).1,(q.2 i j h).1⟩

theorem arrow_group (g : Theta.Hom X.outer Y.outer) (p : (site 2).has g)
    (q : (Support.thetaSystem 2).active g) : arrow (group g p q) = g :=
  Theta.Hom.ext rfl (fun _ _ _ _ => OrdinalShape.ext rfl)

theorem group_arrow (f : Grouping (sizeOfShape X) (sizeOfShape Y)) :
    group (arrow f) (positive f) (active f) = f := rfl

def pull (f : Grouping (sizeOfShape X) (sizeOfShape Y)) (t : Label G Y) : Label G X :=
  Panel.restrict (arrow f) (positive f) t

theorem pull_product (f : Grouping (sizeOfShape X) (sizeOfShape Y)) (t : Label G Y) :
    product (pull f t) = product t := Panel.active _ _ (active f) t

end
end WeakUnits.Cells.Plane.Tiling
