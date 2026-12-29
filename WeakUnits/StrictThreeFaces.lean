module
public import WeakUnits.GlobeSideEvaluation
public import WeakUnits.StrictThreePasting

@[expose] public section

/-! # The three pairs of faces used in the attachment theorem -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

open Rewriting.Computad
open StrictTower.Computad

theorem first_face (e : Bool) : (Reduction.top 3).r.map (faces₁.face e) = face 3 0 e := by
  cases e <;> exact point_one rfl

theorem second_face (e : Bool) : (Reduction.top 3).r.map (faces₂.face e) = face 3 1 e := by
  cases e <;> exact Hom.ext rfl (fun _ _ _ _ => point_one rfl)

theorem third_face (e : Bool) : (Reduction.top 3).r.map (faces₃.face e) = face 3 2 e := by
  cases e <;> exact Hom.ext rfl (fun _ _ _ _ => Hom.ext rfl (fun _ _ _ _ => point_one rfl))

variable {A : Three.Obj}

theorem first_side (e : Bool) (f : Cell disk₁ A) :
    (globular 3 0).read (Three.mul (test.on (faces₁.face e)) f) =
      side 3 0 e A ((globular 3 1).read f) :=
  (congrArg (fun u => (globular 3 0).read (Three.mul ((description 3).on u) f))
    (first_face e)).trans (side_read 3 0 e f)

theorem second_side (e : Bool) (f : Cell disk₂ A) :
    (globular 3 1).read (Three.mul (test.on (faces₂.face e)) f) =
      side 3 1 e A ((globular 3 2).read f) :=
  (congrArg (fun u => (globular 3 1).read (Three.mul ((description 3).on u) f))
    (second_face e)).trans (side_read 3 1 e f)

theorem third_side (e : Bool) (f : Cell disk₃ A) :
    (globular 3 2).read (Three.mul (test.on (faces₃.face e)) f) =
      side 3 2 e A ((globular 3 3).read f) :=
  (congrArg (fun u => (globular 3 2).read (Three.mul ((description 3).on u) f))
    (third_face e)).trans (side_read 3 2 e f)

end
end WeakUnits.StrictTower.Globes
