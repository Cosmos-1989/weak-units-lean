module
public import Geometry.SingleCylinderLegs
public import WeakUnits.MarkingFunctor

@[expose] public section

/-! # Maps preserving marked vertices reindex the individual cylinders -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

namespace Change
variable {A} {D : Marks B Y} (h : Marks.Hom A D)

def upperMap : sourceSum A ⟶ sourceSum D :=
  Sigma.desc (fun a => Sigma.ι (cells (high D)) (h.send a))

def cylinderMap : all A ⟶ all D :=
  Sigma.desc (fun a => Sigma.ι (cylinder D) (h.send a))

theorem upper_at (a : A.Idx) :
    Sigma.ι (cells (high A)) a ≫ upperMap h = Sigma.ι (cells (high D)) (h.send a) :=
  Sigma.ι_comp_desc _ _

theorem cylinders_at (a : A.Idx) :
    Sigma.ι (cylinder A) a ≫ cylinderMap h = Sigma.ι (cylinder D) (h.send a) :=
  Sigma.ι_comp_desc _ _

theorem part (a : A.Idx) : summand A a ≫ transform h.push = summand D (h.send a) := by
  apply (Cylinder.square (individual A a)).hom_ext
  · erw [← Category.assoc,on_side]
    change _ = Cylinder.side (individual D (h.send a)) ≫ _
    rw [on_side]
    exact read_injective (Transform.ext fun _ _ _ => rfl)
  erw [← Category.assoc,on_cap]
  change _ = Cylinder.cap (individual D (h.send a)) ≫ _
  rw [on_cap]
  exact read_injective (Transform.ext fun _ _ _ => rfl)

theorem reindex :
    cylinderMap h ≫ pieces D = pieces A ≫ transform h.push := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc,cylinders_at,← Category.assoc (Sigma.ι _ i)]
  exact (part h i).symm

theorem rim : upperMap h ≫ starts D = starts A ≫ cylinderMap h := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc,upper_at,← Category.assoc (Sigma.ι _ i)]
  have leg {X : Pre C} (M : Marks B X) (u : M.Idx) :
      Sigma.ι (cells (high M)) u ≫ starts M =
        Cylinder.base (individual M u) ≫ Sigma.ι (cylinder M) u :=
    Sigma.ι_map _ _
  erw [leg A i,leg D (h.send i)]
  exact ((Category.assoc (Cylinder.base (individual A i)) (Sigma.ι (cylinder A) i)
    (cylinderMap h)).trans
    (congrArg (fun t => Cylinder.base (individual A i) ≫ t) (cylinders_at h i))).symm

theorem chosen_cells :
    upperMap h ≫ chosen D = chosen A ≫ transform h.map := by
  apply Sigma.hom_ext
  intro i
  erw [← Category.assoc,upper_at,selected_at D (h.send i),← Category.assoc (Sigma.ι _ i),selected_at A i]
  apply read_injective
  exact Transform.ext fun x n f => h.marked_at i f n

end Change
end Cylinders
end
end WeakUnits.Geometry.Sites
