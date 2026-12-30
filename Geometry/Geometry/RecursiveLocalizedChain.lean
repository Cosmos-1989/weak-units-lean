module
public import Geometry.DefinitionSevenMappingFamily
public import Geometry.CoherentLocalizedComparisons

@[expose] public section

/-! # Localized mapping spaces of recursive four-categories without extra extension hypotheses -/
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
theorem proposition_7_4 [T.Quasicategory]
    (a : IsLocalization (mark (weak source).op) i)
    (b : IsLocalization (mark (targetWeak 4)) j)
    (d : Joyal.Marked.Inverts (mark Small.weak) l) :
    ∃ r : CategoryTheory.nerve (Tests 4) ⟶ diagrams (L ⊗ M) T,
      LiftedTests markedNerve i j l r ∧
      (∀ s, LiftedTests markedNerve i j l s → Related r s) ∧
      (∀ {F : Pairs 4 ⥤ SSet.{0}} (s : Test F),
        Lifts markedNerve F i j l (entry r s)) ∧
      Chain.AllEdges (K := diagrams (L ⊗ M) T) (Chain.five r) :=
  exact_nerve.localized_chain a b d

/-- At a fixed target the first vertex is exactly precomposition with
the realization of the input strict functor. -/
theorem at_target {A B : Base source} (f : A ⟶ B) (X : Targets 4) :
    (prescribedMaps 4).map (atTarget (markedNerve.map f) X) =
      Sites.pre (ambient.map f).hom X.obj :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Theta.Transform.ext fun _ _ _ => rfl

end Positive
end
end WeakUnits.Geometry.Localization.RecursiveSource
