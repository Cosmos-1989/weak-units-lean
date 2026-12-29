module
public import Geometry.GeneratorModelReplacement
public import Geometry.PresheafRepresentation

@[expose] public section

/-! # From the four algebraic comparisons to natural transformations on the category of models -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PrescribedFillers.Tower
open Rewriting.Construction
open Rewriting.Construction.Tower (Choices)
open Rewriting.Construction.Tower.Replacement (Index local_test choices)
open Presented (completeTheta topTheta)
variable {A B : Full (theta 4)}
open Ordinary (RelFun Leg)
open Rewriting.Construction.Tower.Replacement (Q)
abbrev Target := (spaces 4).FullSubcategory
abbrev W := Rewriting.Construction.Tower.Replacement.models
variable {x y : Target} {F G : RelFun W W}

abbrev fromTarget : RelFun (thetaModels 4) W := (theta_description 4).parse
abbrev toTarget : RelFun W (thetaModels 4) := (theta_description 4).write

abbrev written (f : RelFun W W) := (fromTarget.follow f).follow toTarget

def evaluate (f : RelFun W W) : Target ⥤ Full (theta 4) where
  obj X := ((written f).obj X).obj
  map a := ((written f).map a).hom
  map_id X := congrArg (fun a => a.hom) ((written f).one X)
  map_comp u v := congrArg (fun a => a.hom) ((written f).mul u v)

theorem closed (f : RelFun W W) (X : Target) : spaces 4 ((evaluate f).obj X) :=
  ((written f).obj X).property

theorem relative (f : RelFun W W) (a : x ⟶ y) (h : pointwise _ a.hom) :
    pointwise _ ((evaluate f).map a) := (written f).weak a h

def comparison (e : Leg (Ordinary.restrict F (fun _ => True)) (Ordinary.restrict G (fun _ => True))) : evaluate F ⟶ evaluate G where
  app X := (toTarget.map (e.atObj (fromTarget.obj X))).hom
  naturality X Y a := by
    let t : Ordinary.Edge W := ⟨fromTarget.obj X,fromTarget.obj Y,fromTarget.map a⟩
    exact congrArg (fun b => (toTarget.map b).hom) (e.square t trivial)

theorem compare_weak (e : Leg (Ordinary.restrict F (fun _ => True)) (Ordinary.restrict G (fun _ => True))) (X : Target) :
    pointwise _ ((comparison e).app X) :=
  toTarget.weak (e.atObj (fromTarget.obj X)) (e.we (fromTarget.obj X))

theorem compare_inverse (e : Leg (Ordinary.restrict F (fun _ => True)) (Ordinary.restrict G (fun _ => True))) (X : Target) :
    ∃ k, Inverse ((comparison e).app X) k :=
  (pointwise_iff_inverse (closed F X).1.1 (closed G X).1.1 _).mp (compare_weak e X)

end PrescribedFillers.Tower
end
end WeakUnits.Geometry.Sites
