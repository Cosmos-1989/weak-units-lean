module
public import Geometry.FunctorCategoryMapping

@[expose] public section

/-! # Detection on mapping spaces and exact comparison of localized transformations -/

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

variable {W : MorphismProperty J}
    {A B : Models W (CellModel.source 4)}

/-- Here the fixed endpoints are entire diagrams. -/
theorem fixed_diagrams (A B : Models W (CellModel.source 4)) :
    Bisimplicial.SegalFibre.Detected (onArrows (ByCylinders.realize 4) A B) ∧
      Bisimplicial.SegalFibre.Detected (onArrows grid A B) ∧
      Bisimplicial.SegalFibre.Detected (onArrows toTamsamani A B) :=
  ⟨(theta_comparison W).fullOnSpaces.1.arrows A B,
    (grid_comparison W).fullOnSpaces.1.arrows A B,
    (sets_comparison W).fullOnSpaces.1.arrows A B⟩

abbrev classOf {A B : Models W C} [(weak C).IsMultiplicative] (f : A ⟶ B) :=
  classes A B ((relative W C).embed.map (a := A) (b := B) f)

theorem class_iff [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
    {A B : Models W C} {F : RelFun C D} {G : RelFun D C}
    (h : Comparison (applyTo W F) (applyTo W G)) (f g : A ⟶ B) :
    classOf f = classOf g ↔ classOf ((post W F).map f) = classOf ((post W F).map g) := by
  have d : Bisimplicial.SegalFibre.Detected (onArrows F A B) := h.fullOnSpaces.1.arrows A B
  have a : SSet.mapπ₀ (onArrows F A B) (classOf f) = classOf ((post W F).map f) :=
    on_transformations_class F f
  have b : SSet.mapπ₀ (onArrows F A B) (classOf g) = classOf ((post W F).map g) :=
    on_transformations_class F g
  rw [← a,← b]
  exact d.simplicial.1.eq_iff.symm

theorem compare_classes (f g : A ⟶ B) :
    let k := classOf f = classOf g
    (k ↔ classOf ((post W (ByCylinders.realize 4)).map f) =
      classOf ((post W (ByCylinders.realize 4)).map g)) ∧
    (k ↔ classOf ((post W grid).map f) = classOf ((post W grid).map g)) ∧
    (k ↔ classOf ((post W toTamsamani).map f) = classOf ((post W toTamsamani).map g)) :=
  ⟨class_iff (F := ByCylinders.realize 4) (G := ByCylinders.choose) (theta_comparison W) f g,
    class_iff (F := grid) (G := fromGrid) (grid_comparison W) f g,
    class_iff (F := toTamsamani) (G := ofTamsamani) (sets_comparison W) f g⟩

end
end WeakUnits.Geometry.Localization.Diagrams
