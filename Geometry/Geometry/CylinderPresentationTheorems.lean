module
public import Geometry.RepresentedIsomorphism
public import Geometry.CylinderClasses

@[expose] public section

/-! # One inverse functor for the representatives and the localization comparison -/

namespace WeakUnits.Geometry.Localization.ByCylinders
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan hiding pre post
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Sites.Presented (allTheta thetaInclusion)
open Multi.Global (allComplete gridInclusion)
open Sites.MarkedCompletion.GlobularCylinder
open Joyal.Marked (IsLocalization)
variable {n : ℕ} {Y : SSet.{1}}

open Sites.Presented (topTheta)
open SegalFibre (Detected liftSmall)
open Sites (Mapping)
open SSet (π₀ mapπ₀)
open Large (upSet raiseComponents)
open Sites.MarkedCompletion (completed label labelled project derived forget rectangular)

variable {i : original C ⟶ Y}
    {p : ∀ x y : C.Obj, HomSpace x y ⟶ imageSpace i x y}
    {r : ∀ x y : C.Obj, imageSpace i x y ⟶ RealizedSpace (P := topTheta 4) (realize 4) x y}

abbrev D := Sites.thetaModels 4
abbrev roundTrip := choose.follow (realize 4)
abbrev representative (A : D.Obj) := choose.obj A

/-- The two directions are natural after taking components of the
presheaf mapping spaces. Their components are genuine presheaf maps. -/
def comparison : Sites.RealizedChange roundTrip (RelFun.identity D) :=
  Sites.RealizedChange.ofIso
    (Sites.iso_of_zigzag (fun _ h => h.1.1) theta_inverse.2.rev).some

def counit (A : D.Obj) : value (representative A) ⟶ A.obj :=
  comparison.forward A

def sectionMap (A : D.Obj) : A.obj ⟶ value (representative A) :=
  comparison.backward A

theorem represent (A : D.Obj) :
    Sites.pointwise _ (counit A) ∧ Sites.pointwise _ (sectionMap A) ∧
      Sites.Inverse (counit A) (sectionMap A) :=
  ⟨(comparison.pointwise A).1,(comparison.pointwise A).2,comparison.inverse A⟩

theorem natural {A B : D.Obj} (g : D.Hom A B) :
    Sites.component (((realize 4).map (choose.map g)).hom ≫ counit B) =
      Sites.component (counit A ≫ g.hom) ∧
    Sites.component (g.hom ≫ sectionMap B) =
      Sites.component (sectionMap A ≫ ((realize 4).map (choose.map g)).hom) :=
  ⟨comparison.natural g,comparison.reverse g⟩

/-- All conclusions are about the functor which attaches the individual
mapping cylinders, followed by complete Segal replacement. -/
theorem joint :
    (∀ A : D.Obj, Sites.pointwise _ (counit A) ∧ Sites.pointwise _ (sectionMap A) ∧
      Sites.Inverse (counit A) (sectionMap A)) ∧
    FullPresentation theta (thetaCondition 4) ∧
    Independent (realize 4) choose ∧
    (∀ {X : SSet.{1}} {k : original C ⟶ X},
      ∀ a : IsLocalization (marked C) k, ∃ p r, OnAllSites a p r) ∧
    Independent toTamsamani ofTamsamani ∧ Categories.Pair toTamsamani ofTamsamani :=
  ⟨represent,theorem_1_2.1,theorem_1_2.2.1,fun a => on_all_sites a,corollary_15_2⟩

end
end WeakUnits.Geometry.Localization.ByCylinders
