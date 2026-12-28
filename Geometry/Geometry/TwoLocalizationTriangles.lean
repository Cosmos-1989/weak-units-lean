module
public import Geometry.ExplicitGridLocalization

@[expose] public section

/-! # Comparison triangles on both ordinary and higher localizations -/

namespace WeakUnits.Geometry.Localization.Wreath.Tuples
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Localization.Diagrams
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (UniversalRealization Presentation backward spaces space_laws space_ids)
open Theta.Direct.Grid
open Theta.Positive.Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets)
open Cells.Algebraic (source)
noncomputable section
open Joyal.Marked (IsLocalization)
open SimplicialHo (Related)

variable {C D E : Relative.{1,0}}

structure Triangle (P : RelFun C D) (Q : RelFun D E) (H : RelFun C E) : Prop where
  change : Zigzag H (P.follow Q)
  ordinary : ∀ {A B T : Type 1} [Category.{1} A] [Category.{1} B] [Category.{1} T]
    (a : Base C ⥤ A) (b : Base D ⥤ B) (c : Base E ⥤ T)
    [a.IsLocalization (weak C)] [c.IsLocalization (weak E)]
    {p : A ⥤ B} {q : B ⥤ T} {r : A ⥤ T},
    ((localizer P).functor ⋙ b ≅ a ⋙ p) → ((localizer Q).functor ⋙ c ≅ b ⋙ q) →
    ((localizer H).functor ⋙ c ≅ a ⋙ r) → Nonempty (r ≅ p ⋙ q)
  higher : ∀ {X Y Z : SSet.{1}} {i : original C ⟶ X} {j : original D ⟶ Y}
    {k : original E ⟶ Z}, IsLocalization (marked C) i → IsLocalization (marked E) k →
    ∀ {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z},
      OverFunctor P i j p → OverFunctor Q j k q → OverFunctor H i k r → Related r (p ≫ q)

theorem triangle {P : RelFun C D} {Q : RelFun D E} {H : RelFun C E}
    (h : Zigzag H (P.follow Q)) : Triangle P Q H where
  change := h
  ordinary a b c _ _ _ _ _ := Changes.ordinary_triangle a b c h
  higher a b := Changes.triangle h a b

theorem via_sets (R : UniversalRealization) :
    Triangle (tuples R.functor) (fromSets 4) R.functor :=
  triangle (theta_triangle R.functor)

theorem via_grid (R : UniversalRealization) :
    Triangle (tuples R.functor) (completeGrid 4) (R.functor.follow (restrictGrid 4)) :=
  triangle (grid_triangle R.functor)

theorem via_section :
    Triangle (toSets 4) (sectionOf backward) backward :=
  triangle (section_triangle backward)

end
end WeakUnits.Geometry.Localization.Wreath.Tuples
