module
public import Geometry.SelectedEssentialSurjectivity

@[expose] public section

/-! # The same selected representatives on the grid and on the theta site -/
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
open Joyal.Image (link)
open SimplicialHo (Pair Related)
variable {j : original (allTheta 4) ⟶ Y} {Z : SSet.{1}} {k : original (allComplete 4) ⟶ Z}
namespace Compatible
variable {T : Level 4} (K : Compatible j k T)

abbrev imageObject (T : Level 4) (A : Base (Enrichment.relative 3)) : Base T.relative :=
  (localizer (strictToT T)).functor.obj A

theorem same_object {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    {a : original C ⟶ Y} {b : original D ⟶ Y} (h : OverTarget F G a b) (A : Base C) :
    Linked (X := Y) (a.app _ (namedVertex A))
      (b.app _ (namedVertex ((localizer F).functor.obj A))) := by
  have u := link h.forward (namedVertex A)
  change Linked (X := Y) _ (b.app _ ((originalMap F).app _ (namedVertex A))) at u
  rw [nerve_vertex] at u
  exact u

include K

theorem on_theta (b : IsLocalization (marked (allTheta 4)) j) (y : (W j) _⦋0⦌) :
    ∃ (D : Sites.Full (Theta.theta 4)) (a : Sites.Complete D) (u : Sites.Truncated D),
      PrescribedRealization a u ∧ Carries a u j ∧
      Linked (X := W j) (K.strictTheta.app _ (namedVertex (selectedSource a u))) y ∧
      Linked (X := W j) (K.stagesTheta.app _ (namedVertex
        (imageObject T (selectedSource a u)))) y := by
  obtain ⟨D,a,u,p,q,h⟩ := selected_onto K.strictTheta K.strict_theta b y
  exact ⟨D,a,u,p,q,h,(same_object K.theta (selectedSource a u)).symm.trans h⟩

theorem on_grid (b : IsLocalization (marked (allTheta 4)) j) (z : (gridTarget k) _⦋0⦌) :
    ∃ (D : Sites.Full (Theta.theta 4)) (a : Sites.Complete D) (u : Sites.Truncated D),
      PrescribedRealization a u ∧ Carries a u j ∧
      Linked (X := gridTarget k) (K.strictGrid.app _ (namedVertex (selectedSource a u))) z ∧
      Linked (X := gridTarget k) (K.stagesGrid.app _ (namedVertex
        (imageObject T (selectedSource a u)))) z := by
  obtain ⟨r,s,w,d,_⟩ := K.equivalence
  obtain ⟨D,a,u,p,q,h,_⟩ := K.on_theta b (s.app _ z)
  let v := selectedSource a u
  have l := (link d (namedVertex v)).symm.trans ((h.map r).trans (link w.counit z).symm)
  exact ⟨D,a,u,p,q,l,(same_object K.grid v).symm.trans l⟩

end Compatible

end
end WeakUnits.Geometry.Localization.Recursive
