module
public import Geometry.LocalizerModelIndependence
public import Geometry.LocalizerDiagramEquivalence
public import Geometry.DefinitionSevenCorollary

@[expose] public section

/-! # Applying the diagram criterion to the functors of §§1, 13 and 15 -/

namespace WeakUnits.Geometry.DiagramCriterion
open CategoryTheory Categories
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open scoped WeakUnits.Geometry.Localization.Wreath WeakUnits.Geometry.Localization.RecursiveSource
open scoped WeakUnits.Geometry.Multi WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Multi.Iteration.Iterated (stages)
open WeakUnits.Geometry.Localization.RecursiveSource (send back toSets ofSets tuple_pair)
open Cells.DefinitionSeven (choose)
noncomputable section
variable {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}

theorem laws (C : Relative.{1,0}) [(weak C).IsMultiplicative] : Laws C :=
  ⟨fun x => (weak C).id_mem ⟨x⟩,fun {x y z f g} a b =>
    (weak C).comp_mem (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) f g a b⟩

/-- The localizers, the strict models, arbitrary localization maps and the
ordinary equivalence use the very same pair of relative functors. -/
def Compares (F : RelFun C D) (G : RelFun D C) : Prop :=
  Native.DiagramTest (localizer F) (localizer G) ∧
  Realizes F G ∧ AnyModels F G ∧ OrdinaryModels F G

theorem compare [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
    (e : DiagramInverses F G) : Compares F G :=
  ⟨Native.diagram_iff.mp e,from_diagrams (laws C) (laws D) e⟩

/-- Theorem 1.2 for the recursive source and each presentation of Θ₄-spaces. -/
theorem theorem_1_2 : Compares Cells.DefinitionSeven.realize choose ∧ Compares send back :=
  ⟨compare Cells.DefinitionSeven.inverse,
    compare (Cells.DefinitionSeven.diagrams.comp
      (Cells.Algebraic.theta_diagrams.comp (Sites.theta_description 4).diagrams_inverse))⟩

/-- Proposition 15.1 in all finite dimensions for the recursively defined stages. -/
theorem proposition_15_1 (n : ℕ) :
    Compares (stages n).realize (stages n).components :=
  compare (stages n).inverses

/-- Corollary 15.2 uses the same strict realization as Theorem 1.2. -/
theorem corollary_15_2 :
    Compares (toSets (stages 4)) (ofSets (stages 4)) ∧
    toSets (stages 4) = (send.follow (Multi.fromTheta 4)).follow (stages 4).components :=
  ⟨compare (tuple_pair (stages 4)).diagrams,
    Localization.RecursiveSource.components (stages 4)⟩

end
end WeakUnits.Geometry.DiagramCriterion
