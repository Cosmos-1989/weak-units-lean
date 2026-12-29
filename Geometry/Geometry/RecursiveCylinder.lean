module
public import Geometry.CylinderRealization
public import WeakUnits.RecursiveRealizationTheorem

@[expose] public section

/-! # Comparing the cylinder colimit with the recursively completed hom diagrams -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.GlobularCylinder
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells.Native
variable {n : ℕ} {A B D : Globular.Model n}
namespace Recursive
variable (P : Globular.Display A) (Q : Globular.Display B) (R : Globular.Display D)

abbrev obj := simplicial P.obj

def act (f : Globular.Arrow A B) : obj P ⟶ obj Q := transform (P.action Q f)

def leg : completed (weakUnits A) ⟶ obj P :=
  (iso (weakUnits A)).hom ≫ transform P.compare

theorem agrees : (label (weakUnits A)).seq (Positive.arrow (site n) (readMap (leg P))) = P.label := by
  refine Eq.trans ?_ P.agrees
  exact congrArg (fun q => Mor.seq q (Positive.arrow (site n) P.compare)) (identify_label _)

theorem target : spaces n (obj P) :=
  ((theta_description n).objects _).mpr P.truncated_obj

theorem weak : pointwise _ (leg P) :=
  (pointwise_fibrant _ (fixed _) (target P).1.1).mpr
    (fun t => (point_iso (iso (weakUnits A)) t).comp (P.weak t))

theorem square (f : Globular.Arrow A B) : component (leg P ≫ act P Q f) =
    component (send (marked f) ≫ leg Q) := by
  unfold leg
  rw [Category.assoc, ← Category.assoc (send _), natural,Category.assoc]
  exact same.mpr (Related.pre (P.action_represents Q f) (readMap (iso (weakUnits A)).hom))

theorem one : component (act P P (Globular.Arrow.id A)) = component (𝟙 (obj P)) :=
  same.mpr P.action_one

theorem mul (f : Globular.Arrow A B) (g : Globular.Arrow B D) :
    component (act P R (f.seq g)) = component (act P Q f ≫ act Q R g) :=
  same.mpr (P.action_comp Q R f g)

theorem detects (f : Globular.Arrow A B) :
    pointwise (theta n) (act P Q f) ↔ f.read.DK :=
  (pointwise_fibrant _ (target P).1.1 (target Q).1.1).trans (P.action_criterion Q f)

end Recursive
end
end WeakUnits.Geometry.Sites.MarkedCompletion.GlobularCylinder
