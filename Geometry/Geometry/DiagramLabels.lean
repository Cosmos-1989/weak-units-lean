module
public import Geometry.LambdaNaturality
public import Geometry.StrictCylinderFunctor

@[expose] public section

/-! # The completed adjoint on diagrams of marked labels -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
universe u v
variable {n : ℕ} {J : Type u} [Category.{v} J]
    {A : J ⥤ PositiveDiagram n} {X : J ⥤ Full (theta n)}

structure Labels (A : J ⥤ PositiveDiagram n) (X : J ⥤ Full (theta n)) where
  fibrant : ∀ j, Complete (X.obj j)
  val : ∀ j, Mor (A.obj j).space (restrict (site n) (read (X.obj j)))
  valid : ∀ j, ((A.obj j).marking.valid (read (X.obj j))).has (val j).plain
  commute : ∀ {i j : J} (f : i ⟶ j),
    (val i).seq (Positive.arrow (site n) (readMap (X.map f))) =
      (show Marking.Hom (A.obj i).marking (A.obj j).marking from A.map f).map.seq (val j)

namespace Labels
variable (p : Labels A X)

def induced : A ⋙ realization n ⟶ X ⋙ lambda n where
  app j := link _ (p.fibrant j) (p.val j) (p.valid j)
  naturality i j f :=
    (natural_link (p.fibrant i) (p.val i) (p.valid i) (p.fibrant j) (p.val j)
      (p.valid j) (A.map f) (X.map f) (p.commute f)).symm

def right (X : J ⥤ Full (theta n)) : X ⟶ X ⋙ lambda n where
  app j := unit (X.obj j)
  naturality _ _ f := (natural (X.map f)).symm

def Universal : Prop :=
  ∀ j, Realization.Presents (A.obj j).marking (p.val j) (p.valid j)

theorem test : p.Universal ↔ ∀ j, pointwise _ (p.induced.app j) :=
  forall_congr' fun j => (link_test _ (p.fibrant j) (p.val j) (p.valid j)).symm

theorem diagram (w : p.Universal) (j : J) :
    pointwise _ ((right X).app j) ∧ pointwise _ (p.induced.app j) ∧
    (label (A.obj j).marking).seq (Positive.arrow (site n) (readMap (p.induced.app j))) =
      (p.val j).seq (Positive.arrow (site n) (readMap ((right X).app j))) :=
  zigzag _ (p.fibrant j) (p.val j) (p.valid j) (w j)

end Labels

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
