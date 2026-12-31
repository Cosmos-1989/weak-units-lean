module
public import Geometry.StrictNaturalRepresentatives
public import Geometry.ZigzagOfDiagrams

@[expose] public section

/-! # Strict representatives of diagrams of arbitrary presheaves -/
namespace WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath Fibrant)
open Sites.Presented (topTheta completeTheta presheaves basic_iff fibrantDiagrams)
open scoped WeakUnits.Geometry.Sites.Presented
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Joyal.Marked (IsLocalization)
open Theta (theta)
variable {n : ℕ}
open Sites.Presented (Projects)
open Wreath.Resolution (Lifts theta_families family_iff)
open Ordinary (Change)
universe i j
variable {J : Type i} [Category.{j} J]
def chooseAll : Shape ⥤ Base source where
  obj X := ⟨representative.obj X⟩
  map f := representative.map f
  map_id X := representative.one X
  map_comp f g := representative.mul f g

abbrev display : Base source ⥤ Shape := Sites.underlyingDiagram send

def Span (A : J ⥤ Shape) (B : J ⥤ Base source) :=
  ∃ (D : J ⥤ Shape) (l : D ⟶ A) (r : D ⟶ B ⋙ display), Projects l ∧
    ∀ j, pointwise _ (r.app j)

theorem necessary {A : J ⥤ Shape} {B : J ⥤ Base source} (s : Span A B) (j : J) :
    Eligible (A.obj j) := by
  obtain ⟨D,l,r,h,w⟩ := s
  exact (eligible_change (l.app j) (h.weak j)).mp
    (realizes _ (U := (B.obj j).val) (r.app j) (w j))

theorem chosen_span (A : J ⥤ Shape) :
    (∀ j, Eligible (A.obj j)) ↔ Span A (A ⋙ chooseAll) := by
  refine ⟨fun h => ?_,necessary⟩
  obtain ⟨D,l,r,k,w⟩ := strict_natural
  exact ⟨A ⋙ D,A.whiskerLeft l,A.whiskerLeft r,
    fun j t => k (A.obj j) t,fun j => (w (A.obj j)).2.mpr (h j)⟩

theorem strict_diagram (A : J ⥤ Shape) :
    (∀ j, Eligible (A.obj j)) ↔
      ∃ B : J ⥤ Base source, Span A B ∧
        ∀ {x y : J} (f : x ⟶ y), weak source (B.map f) ↔ pointwise _ (A.map f) := by
  refine ⟨fun h => ⟨A ⋙ chooseAll,(chosen_span A).mp h,fun {x y} f =>
    (on_eligible (A.map f) (h x) (h y)).symm⟩,?_⟩
  rintro ⟨B,s,_⟩
  exact necessary s

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
