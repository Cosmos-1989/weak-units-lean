module
public import WeakUnits.InsideBase

@[expose] public section

/-! # Removing the top ordinal at each two-position of Θ₃ -/
namespace WeakUnits.Interval
open Theta Pasting

abbrev Roof := Shape (theta 2)

namespace Roof
variable {X Y Z : Roof}

/-- The lower shape retains every two-position, even an empty top string. -/
def down (X : Roof) : Stack.Board :=
  ⟨X.len,fun i => OrdinalShape.std (Shape.len (X.slot i))⟩

def project (f : Hom X Y) : Hom X.down Y.down where
  outer := f.outer
  inner i j h := ⟨Hom.outer (C := theta 1) (X := X.slot i) (Y := Y.slot j) (f.inner i j h),
    fun _ _ _ => ()⟩

theorem project_active {f : Hom X Y} (h : (Support.thetaSystem 3).active f) :
    (Support.thetaSystem 2).active (project f) :=
  ⟨h.1,fun i j k => (OrdinalShape.active_iff _).mpr (h.2 i j k).1⟩

theorem project_id (X : Roof) : project (Theta.unit X) = Theta.unit X.down := by
  refine Hom.ext rfl ?_
  intro i j a b
  obtain rfl := cross_id (i := i) (j := j) a
  exact OrdinalShape.ext rfl

theorem project_mul (f : Hom X Y) (g : Hom Y Z) :
    project (Theta.mul f g) = Theta.mul (project f) (project g) := by
  refine Hom.ext rfl ?_
  intro i k a b
  obtain ⟨j,u,v⟩ := split_cross (f := f.outer) (g := g.outer) a
  apply OrdinalShape.ext
  rw [component (project f) (project g) i j k u v b]
  exact congrArg (Hom.outer (C := theta 1) (X := X.slot i) (Y := Z.slot k)) (component f g i j k u v a)

end Roof
end WeakUnits.Interval
