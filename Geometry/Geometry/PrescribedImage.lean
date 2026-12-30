module
public import Geometry.CompleteLabelEdges

@[expose] public section

/-! # The essential image described by the selected cell sets and a specified coherent equivalence -/
namespace WeakUnits.Geometry.Localization.Recursive
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global WeakUnits.Geometry.Sites.Presented
open scoped WeakUnits.Geometry.RecursiveEnrichment
open Sites.Presented (allTheta thetaInclusion thetaImage weakTheta truncateTheta)
open Multi.Global (allComplete gridInclusion gridImage weakGrid truncateGrid)
open Sites.Diagrams.Free.Enriched (reconstruct exact_enriched grid gridBack grid_inverses)
open Sites.PrescribedFillers.Tower.Enriched (comparison_on_models)
open Joyal.Marked (IsLocalization)
open Joyal.Image (into incl)
variable {Y : SSet.{1}}
open Multi.Iteration.Iterated (Level stages)
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
variable {n : ℕ}
open Joyal.Image (Linked)
open Sites.Skeleton.Selection.Recursive
open Sites.MarkedCompletion
variable {j : original (allTheta 4) ⟶ Y} {X : Sites.Full (Theta.theta 4)}
    (c : Sites.Complete X) (t : Sites.Truncated X)

def Carries (j : original (allTheta 4) ⟶ Y) :=
  ∃ f : Enriched.target (data c t) ⟶ X, Matching c t f ∧
    ∃ u : SSet.coherentIso ⟶ Y,
      u.app _ SSet.coherentIso.hom.edge =
        j.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrowTo c (data c t) f))

theorem carries_selected (b : IsLocalization (marked (allTheta 4)) j) : Carries c t j := by
  obtain ⟨f,e,_⟩ := selected_map c t
  exact ⟨f,e,(coherent_test c t b f).mp (every_map c t e).2.1⟩

theorem selected_link (b : IsLocalization (marked (allTheta 4)) j) :
    Linked (X := Y) (j.app _ (CategoryTheory.nerveEquiv.symm (atSource (data c t))))
      (j.app _ (CategoryTheory.nerveEquiv.symm (atObject c))) := by
  obtain ⟨f,_,w⟩ := selected_map c t
  exact linked c b f w

/-- Every vertex of the full target is represented by the selected
enrichment of a complete input. The arrow to that input can be required
both to agree with the prescribed label and to extend to a coherent
isomorphism in the ambient localization. -/
theorem image_iff (b : IsLocalization (marked (allTheta 4)) j) (y : Y _⦋0⦌) :
    RepresentsProperty j (thetaCondition 4) y ↔
      ∃ (D : Sites.Full (Theta.theta 4)) (a : Sites.Complete D) (u : Sites.Truncated D),
        PrescribedRealization a u ∧ Carries a u j ∧
        Linked (X := Y) (j.app _ (CategoryTheory.nerveEquiv.symm (atSource (data a u)))) y := by
  constructor
  · rintro ⟨⟨⟨D,a⟩⟩,u,l⟩
    exact ⟨D,a,u,prescribed_realization a u,carries_selected a u b,
      (selected_link a u b).trans l⟩
  rintro ⟨D,a,u,_,_,l⟩
  exact ⟨atObject a,u,(selected_link a u b).symm.trans l⟩

end
end WeakUnits.Geometry.Localization.Recursive
