module
public import Geometry.FibrantSelectedModel
public import Geometry.RectangularCharacterization

@[expose] public section

/-! # Edges out of the marked realization in any localization of complete theta spaces -/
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
open Sites.MarkedCompletion
open Enrichment.Reconstruction (built)
open Joyal.Image (Linked)
variable {j : original (allTheta (n+1)) ⟶ Y}
    {A : Enrichment.Category n} {X : Sites.Full (Theta.theta (n+1))}
    (c : Sites.Complete X) (t : Sites.Truncated X)

theorem ambient_exact (m : ℕ) : ExactMarks (allTheta m) :=
  exact_marks (saturated_presheaves (Sites.Presented.completeTheta m).agrees)

abbrev atObject {m : ℕ} {V : Sites.Full (Theta.theta m)} (h : Sites.Complete V) :
    Base (allTheta m) := ⟨⟨V,h⟩⟩

abbrev atSource (A : Enrichment.Category n) :=
  atObject (GlobularCylinder.target (built A)).1

def arrowTo (A : Enrichment.Category n) (f : Enriched.target A ⟶ X) :
    atSource A ⟶ atObject c := ObjectProperty.homMk f

include t in
theorem edge_test (b : IsLocalization (marked (allTheta (n+1))) j)
    (f : Enriched.target A ⟶ X) :
    RecognitionTest.ExactCells (built A).val (Enriched.transported A f) ↔
      Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrowTo c A f))) :=
  (Enriched.exact_iff c t f).trans ((ambient_exact _).edge b (arrowTo c A f))

include t in
theorem coherent_test (b : IsLocalization (marked (allTheta (n+1))) j)
    (f : Enriched.target A ⟶ X) :
    RecognitionTest.ExactCells (built A).val (Enriched.transported A f) ↔
      ∃ u : SSet.coherentIso ⟶ Y,
        u.app _ SSet.coherentIso.hom.edge =
          j.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrowTo c A f)) :=
  (Enriched.exact_iff c t f).trans ((ambient_exact _).coherent_in b (arrowTo c A f))

theorem linked (b : IsLocalization (marked (allTheta (n+1))) j)
    (f : Enriched.target A ⟶ X) (w : Sites.pointwise _ f) :
    Linked (X := Y) (j.app _ (CategoryTheory.nerveEquiv.symm (atSource A)))
      (j.app _ (CategoryTheory.nerveEquiv.symm (atObject c))) := by
  have v : IsIso ((chosenHo j).map (arrowTo c A f)) :=
    ((ambient_exact _).chosen b (arrowTo c A f)).mp w
  exact ⟨@asIso _ _ _ _ _ v⟩

end
end WeakUnits.Geometry.Localization.Recursive
