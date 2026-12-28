module
public import Geometry.IntrinsicWeakArrows

@[expose] public section

/-! # The intrinsic cell source with values in the two unrestricted presheaf categories -/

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

abbrev intrinsicTheta : RelFun (CellModel.source 4) (allTheta 4) :=
  CellModel.toGlobular.follow strictTheta

abbrev intrinsicGrid : RelFun (CellModel.source 4) (allComplete 4) :=
  CellModel.toGlobular.follow strictGrid

theorem intrinsic_theta_test : ImageTest intrinsicTheta (thetaCondition 4) :=
  strict_theta_test.precompose (F := CellModel.toGlobular) (Intrinsic.change 4).categorical.1

theorem intrinsic_grid_test : ImageTest intrinsicGrid (gridCondition 4) :=
  strict_grid_test.precompose (F := CellModel.toGlobular) (Intrinsic.change 4).categorical.1

theorem intrinsic_representative (A : Sites.Full (Theta.theta 4)) (c : Sites.Complete A)
    (t : Sites.Truncated A) :
    ∃ U : CellModel.Model 4, ∃ f : (intrinsicTheta.obj U).obj ⟶ A,
      Sites.pointwise _ f ∧ ∃ g : A ⟶ (intrinsicTheta.obj U).obj,
        Sites.pointwise _ g ∧ Sites.Inverse f g := by
  obtain ⟨U,f,w,g,h,e⟩ := Sites.theorem_1_1 A c t
  exact ⟨CellModel.ofModel U,f,w,g,h,e⟩

theorem intrinsic_realization (U : CellModel.Model 4) :
    (intrinsicTheta.obj U).obj = ((cellRealization 4).obj U).obj := rfl

theorem intrinsic_action {U V : CellModel.Model 4} (f : CellModel.Arrow U V) :
    (intrinsicTheta.map (a := U) (b := V) f).hom =
      ((cellRealization 4).map (a := U) (b := V) f).hom := rfl

end
end WeakUnits.Geometry.Localization
