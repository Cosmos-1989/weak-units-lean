module
public import Geometry.ConservativeOnStrictMaps
public import Geometry.EnrichedSectionLocalization
public import Geometry.FullThetaTarget

@[expose] public section

/-! # Testing conservativity on strict arrows of weakly unital four-categories -/
namespace WeakUnits.Geometry.Localization.StrictTest
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Joyal.Marked (IsLocalization)
open Joyal (IsoEdge)
variable {C D : Relative.{1,0}} {X Y Z : SSet.{1}}
open Cells.Native
open Sites.PrescribedFillers.Tower.Enriched (comparison_on_models)
open Sites.Diagrams.Free.Enriched (reconstruct)
open scoped WeakUnits.Geometry.RecursiveEnrichment WeakUnits.Geometry.Sites
open scoped WeakUnits.Geometry.Strings
open CategoryTheory.ComposableArrows (mk₁)
abbrev Four := Enrichment.relative 3
variable {i : original Four ⟶ X}
theorem four (a : IsLocalization (marked Four) i) (g : X ⟶ Y)
    (k : ∀ ⦃x y : Base Four⦄ (f : x ⟶ y),
      IsoEdge (X := Y) ((i ≫ g).app (op ⦋1⦌) (mk₁ f)) → weak Four f) :
    Conservative g :=
  of_test a reconstruct comparison_on_models.diagrams.localized.higher.swap.ordinary
    (full_models (Sites.Presented.topTheta 4)) g k

theorem contravariant [Y.Quasicategory] (a : IsLocalization (marked Four) i)
    (g : X.op ⟶ Y)
    (k : ∀ ⦃x y : Base Four⦄ (f : x ⟶ y), IsoEdge (X := Y)
      (g.app (op ⦋1⦌) (SSet.opObjEquiv.symm (i.app (op ⦋1⦌) (mk₁ f)))) → weak Four f) :
    Conservative g := by
  let _ := a.target
  apply opposite_criterion g
  apply four a
  intro x y f h
  exact k f (Joyal.Reversal.restore_edge h)

end
end WeakUnits.Geometry.Localization.StrictTest
