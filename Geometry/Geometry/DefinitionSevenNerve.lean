module
public import Geometry.DefinitionSevenCorollary
public import WeakUnits.MarkedFourEquivalence
public import Geometry.EnrichedSpaceComparisons

@[expose] public section

/-! # The marked positive nerve embeds the recursive source and detects precisely its DK arrows -/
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
namespace Positive
open Cells.Native.FourNerve
open Cells.DefinitionSeven.Decode (encode decode)
open Sites.MarkedCompletion (PositiveDiagram)
open Sites.MarkedCompletion.Bivariant (ExactSource)
open Cells.DefinitionSeven.Decode (encode_decode decode_encode encode_id encode_seq)
def markedNerve : Base source ⥤ PositiveDiagram 4 where
  obj X := ⟨nerve X.val.val,marks X.val.val⟩
  map {A B} f := encode (A := A.val) (B := B.val) f
  map_id X := encode_id X.val
  map_comp f g := encode_seq f g

def embedding : markedNerve.FullyFaithful where
  preimage {A B} u := decode (A := A.val) (B := B.val) u
  map_preimage {A B} u := encode_decode (A := A.val) (B := B.val) u
  preimage_map f := decode_encode f

theorem exact_nerve : ExactSource markedNerve (weak source) := by
  intro A B f
  let u : Cells.DefinitionSeven.Arrow A.val B.val := f
  exact u.property.realization.trans
    (Sites.MarkedCompletion.detects (encode (A := A.val) (B := B.val) f)).symm

theorem value (A : Base source) :
    (Sites.MarkedCompletion.prescribedFunctor 4).obj (markedNerve.obj A) =
      (ambient.obj A.val).obj := rfl

end Positive
end
end WeakUnits.Geometry.Localization.RecursiveSource
