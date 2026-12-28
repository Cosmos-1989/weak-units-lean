module
public import Geometry.CylinderRepresentatives
public import Geometry.IntrinsicPresentation
public import Geometry.CorollaryOverGrid

@[expose] public section

/-! # Realization of cells with the recursive test for all weak units -/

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

abbrev realize (n : ℕ) [J.UpToFour n] : RelFun (CellModel.source n) (Sites.thetaModels n) :=
  CellModel.toGlobular.follow (Sites.MarkedCompletion.GlobularCylinder.forward n)

abbrev choose := Sites.choose.follow CellModel.ofGlobular

theorem detect (n : ℕ) [J.UpToFour n] : Tamsamani.DetectsWeak (realize n) :=
  fun f => (detects n (CellModel.toGlobular.map f)).trans (detects_cells n f)

theorem theta_inverse : DiagramInverses (realize 4) choose :=
  CellModel.change_diagrams.comp diagrams

theorem theta_comparison : Comparison (realize 4) choose :=
  compared (Strings.both (theta_inverse.localize_both CellModel.cell_laws
    (Sites.laws _) CellModel.cell_ids (Sites.identities _)))

theorem cell_criterion [J.UpToFour n] {U V : CellModel.Model n} (f : CellModel.Arrow U V) :
    f.read.cellDK ↔ ∃ g, Sites.Inverse ((realize n).map f).hom g :=
  ((detect n f).symm.trans (Sites.pointwise_iff_inverse
    ((realize n).obj U).property.1.1 ((realize n).obj V).property.1.1 _))

abbrev theta := (realize 4).follow (thetaInclusion 4)

theorem theorem_1_1 (A : Sites.Full (Theta.theta 4)) (c : Sites.Complete A)
    (t : Sites.Truncated A) :
    ∃ U : CellModel.Model 4, ∃ f : (theta.obj U).obj ⟶ A,
      Sites.pointwise _ f ∧ ∃ g : A ⟶ (theta.obj U).obj, Sites.pointwise _ g ∧
        Sites.Inverse f g := by
  obtain ⟨X,f,w,g,h,e⟩ := Sites.MarkedCompletion.GlobularCylinder.theorem_1_1 A c t
  exact ⟨CellModel.ofModel X,f,w,g,h,e⟩

end
end WeakUnits.Geometry.Localization.ByCylinders
