module
public import Geometry.RecursiveVertices

@[expose] public section

/-! # Equivalence in the ambient localization if and only if a single strict DK span exists -/
namespace WeakUnits.Geometry.Localization.RecursiveSource
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Wreath (present extract presentation)
open Joyal.Marked (IsLocalization)
open Joyal.Image (Linked)
open Sites.Presented (completeTheta)
open Ordinary (CommonObject)
variable {Y : SSet.{1}} {j : original (allTheta 4) ⟶ Y}
theorem strict_span (a : IsLocalization (marked (allTheta 4)) j) (A B : source.Obj) :
    Linked (X := Y) (vertex j A) (vertex j B) ↔ CommonObject source A B := by
  constructor
  · intro e
    obtain ⟨f,w⟩ := (realized_link a A B).mp e
    exact Cells.DefinitionSeven.refinement.of_realization natural_inverse f w
  rintro ⟨M,p,q,b,c⟩
  have l := (realized_link a M A).mpr ⟨send.map p,send.weak p b⟩
  have r := (realized_link a M B).mpr ⟨send.map q,send.weak q c⟩
  exact l.symm.trans r

/-- At any vertex in the full subcategory, a single choice works
against every other representative, without a chosen presentation of
the ambient localization by fibrant replacements. -/
theorem representatives (a : IsLocalization (marked (allTheta 4)) j)
    (y : Y _⦋0⦌) (e : RepresentsProperty j (thetaCondition 4) y) :
    ∃ A : source.Obj, Linked (X := Y) (vertex j A) y ∧
      ∀ B : source.Obj, Linked (X := Y) (vertex j B) y ↔
        ∃ M : source.Obj, ∃ (p : source.Hom M A) (q : source.Hom M B),
          p.property.DwyerKan ∧ q.property.DwyerKan := by
  obtain ⟨A,u⟩ := (vertices a y).mp e
  exact ⟨A,u,fun B => ⟨fun v => (strict_span a A B).mp (u.trans v.symm),
    fun t => ((strict_span a A B).mpr t).symm.trans u⟩⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource
