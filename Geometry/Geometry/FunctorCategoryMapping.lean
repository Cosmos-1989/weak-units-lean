module
public import Geometry.LocalizedFunctorEquivalence
public import Geometry.ArrowWords

@[expose] public section

/-! # Natural transformations and mapping spaces after diagram localization -/

namespace WeakUnits.Geometry.Localization.Diagrams
open CategoryTheory Opposite Categories
open scoped Simplicial
open Ordinary (Relative RelFun DiagramInverses SingleRefinement LocalizedInverses)
open Rezk.Kan (RelativeIso)
open Sites.Diagrams (sourceData sourceFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {I : Relative.{0,0}} {C D E : Relative.{1,0}}

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Cells.Native ByCylinders

open SSet (π₀ mapπ₀)
variable {W : MorphismProperty J}
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

/-- Fixed source and target diagrams. Morphisms in the localization
may be represented by words in strict natural transformations. -/
abbrev Arrows (A B : Models W C) :=
  quasiMaps (C := relative W C) A B

def classes (A B : Models W C) : (relative W C).loc.Hom A B ≃ π₀ (Arrows A B) :=
  wordsInArrows (C := relative W C) A B

theorem natural_class {A B : Models W C} (f : A ⟶ B) :
    classes A B ((relative W C).embed.map (a := A) (b := B) f) =
      π₀.mk (originalArrow (C := relative W C) A B
        (originalVertex (C := relative W C) (x := A) (y := B) f)) :=
  wordsInArrows_generator (C := relative W C) (x := A) (y := B) f

abbrev onArrows (F : RelFun C D) (A B : Models W C) :
    Arrows A B ⟶ Arrows ((post W F).obj A) ((post W F).obj B) :=
  quasiOnMaps (applyTo W F) A B

theorem on_classes (F : RelFun C D) (A B : Models W C)
    (w : (relative W C).loc.Hom A B) :
    mapπ₀ (onArrows F A B) (classes A B w) =
      classes ((post W F).obj A) ((post W F).obj B)
        ((applyTo W F).induced.map (a := A) (b := B) w) :=
  wordsInArrows_map (applyTo W F) A B w

theorem on_transformations_class (F : RelFun C D) {A B : Models W C} (f : A ⟶ B) :
    mapπ₀ (onArrows F A B) (classes A B ((relative W C).embed.map (a := A) (b := B) f)) =
      classes ((post W F).obj A) ((post W F).obj B)
        ((relative W D).embed.map (a := (post W F).obj A) (b := (post W F).obj B)
          ((post W F).map f)) := by
  refine (on_classes F A B ((relative W C).embed.map (a := A) (b := B) f)).trans ?_
  exact congrArg (classes ((post W F).obj A) ((post W F).obj B)) ((applyTo W F).map_embed (x := A) (y := B) f)

end
end WeakUnits.Geometry.Localization.Diagrams
