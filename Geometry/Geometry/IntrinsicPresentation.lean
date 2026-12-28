module
public import Geometry.IntrinsicTargets

@[expose] public section

/-! # Representation, localization and the DK test for one intrinsic realization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Cells.Native.CellModel
open Ordinary.Relative (Saturated)
open Sites.Presented (allTheta thetaInclusion)
open Multi.Global (allComplete gridInclusion)
open scoped WeakUnits.Geometry.Multi.Global

abbrev CellsFour := Base (CellModel.source 4)

theorem intrinsic_detection {u v : CellsFour} (f : u ⟶ v)
    {j : original (allTheta 4) ⟶ Y} (d : IsLocalization (marked (allTheta 4)) j) :
    (CellModel.Arrow.read (X := u.val) (Y := v.val) f).cellDK ↔
      Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((localizer intrinsicTheta).functor.map f))) :=
  LocalizesInto.realized_edge (F := intrinsicTheta) (P := thetaCondition 4)
    intrinsic_theta_test.localizes (exact_cells 4) d f

/-- The same strict realization has the required representatives, gives the
localization into the full target, and detects the equivalences in the
ambient category of all complete presheaves. -/
theorem representation_and_localization :
    (∀ A : Sites.Full (Theta.theta 4), Sites.Complete A → Sites.Truncated A →
      ∃ U : CellModel.Model 4, ∃ f : (intrinsicTheta.obj U).obj ⟶ A,
        Sites.pointwise _ f ∧ ∃ g : A ⟶ (intrinsicTheta.obj U).obj,
          Sites.pointwise _ g ∧ Sites.Inverse f g) ∧
    FullPresentation intrinsicTheta (thetaCondition 4) ∧
    ∀ {Y : SSet.{1}} {j : original (allTheta 4) ⟶ Y},
      IsLocalization (marked (allTheta 4)) j → ∀ {u v : CellsFour} (f : u ⟶ v),
        (CellModel.Arrow.read (X := u.val) (Y := v.val) f).cellDK ↔
          Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
            (ComposableArrows.mk₁ ((localizer intrinsicTheta).functor.map f))) :=
  ⟨intrinsic_representative, intrinsic_theta_test.presentation, by
    intro Y j d u v f
    exact intrinsic_detection f d⟩

theorem intrinsic_grid_presentation :
    FullPresentation intrinsicGrid (gridCondition 4) :=
  intrinsic_grid_test.presentation

theorem grid_detection {u v : CellsFour} (f : u ⟶ v)
    {j : original (allComplete 4) ⟶ Y} (d : IsLocalization (marked (allComplete 4)) j) :
    (CellModel.Arrow.read (X := u.val) (Y := v.val) f).cellDK ↔
      Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((localizer intrinsicGrid).functor.map f))) :=
  LocalizesInto.realized_edge (F := intrinsicGrid) (P := gridCondition 4)
    intrinsic_grid_presentation.localizes (exact_cells 4) d f

end
end WeakUnits.Geometry.Localization
