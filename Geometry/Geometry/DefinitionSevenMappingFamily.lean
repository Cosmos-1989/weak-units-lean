module
public import Geometry.DefinitionSevenMappingTests
public import Geometry.PrescribedComparisonCoherence

@[expose] public section

/-! # The five-simplex for Definition 7.1 with arbitrary localization units satisfying the extension test -/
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
open Sites.MarkedCompletion.Bivariant
open Sites.MarkedCompletion (Equivalent)
open scoped WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open MonoidalCategory
open SimplicialHo (diagrams)
open Joyal.Nerves (localized)
open Joyal.Marked (ExtensionTest Inverts)
open Joyal.Nerves (mark)
variable {L M T : SSet.{1}} {i : CategoryTheory.nerve (Base source)ᵒᵖ ⟶ L}
    {j : CategoryTheory.nerve (Targets 4) ⟶ M}
    {l : CategoryTheory.nerve SSet.{0} ⟶ T}
theorem mapping_family [T.Quasicategory]
    (a : ExtensionTest (mark (weak source).op) i)
    (b : ExtensionTest (mark (targetWeak 4)) j)
    (d : Joyal.Marked.Inverts (mark Small.weak) l) :
    ∃ r : CategoryTheory.nerve (Tests 4) ⟶ diagrams (L ⊗ M) T,
      ExtendsTests markedNerve i j l r ∧
      (∀ {F : Pairs 4 ⥤ SSet.{0}} (s : Test F),
        (i ⊗ₘ j) ≫ entry r s = Sites.MarkedCompletion.Bivariant.raw markedNerve F ≫ l) ∧
      Chain.FiveCoherent (K := diagrams (L ⊗ M) T) (Chain.five r) := by
  obtain ⟨r,h⟩ := exact_nerve.extends_tests a b d
  exact ⟨r,h,fun s => h.entry_at s,Chain.five_coherent h a.localization b.localization d⟩

theorem prescribed_arrow {A B : Base source} (f : A ⟶ B) :
    weak source f ↔ passes (prescribedMaps 4) f :=
  exact_nerve.detects (prescribedTest 4) f

theorem original_value (X : Base source) (K : Targets 4) :
    (prescribedMaps 4).obj (op (markedNerve.obj X),K) =
      Sites.Mapping (ambient.obj X.val).obj K.obj := rfl

end Positive
end
end WeakUnits.Geometry.Localization.RecursiveSource
