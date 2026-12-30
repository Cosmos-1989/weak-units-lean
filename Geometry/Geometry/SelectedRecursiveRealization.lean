module
public import Geometry.StrictSelectionTheorem
public import Geometry.RecursiveCylinder
public import Geometry.CompletedEnrichedTheorem
public import WeakUnits.EnrichedSelectedTheorem

@[expose] public section

/-! # The selected weakly unital enrichment presents the given simplicial presheaf -/
namespace WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open StrictTower.Globes.Boundary (Realized)
open Rewriting.Construction (Representative)
open Cells.Native
open Enrichment.Reconstruction.Selection (strict input rebuilt stages leg Represents Realizes)
open MarkedCompletion
noncomputable section
variable {X : Full (theta 4)} (c : Complete X) (t : Truncated X)
abbrev segal := (complete_iff _).mp c
abbrev top := (truncated_iff _).mp t
abbrev data := input (segal c) (top t)
abbrev display := stages (segal c) (top t)
abbrev result := simplicial (display c t).obj
abbrev base := simplicial ((strict (segal c) (top t)).val.real .unit)

def toResult : base c t ⟶ result c t := transform (leg (segal c) (top t))
def fromCylinder : Enriched.target (data c t) ⟶ result c t :=
  GlobularCylinder.Recursive.leg (display c t)

theorem values : spaces 4 (result c t) := GlobularCylinder.Recursive.target (display c t)

theorem via_cylinder : pointwise _ (fromCylinder c t) ∧
    ∃ b : result c t ⟶ Enriched.target (data c t), Inverse (fromCylinder c t) b :=
  let w := GlobularCylinder.Recursive.weak (display c t)
  ⟨w,(pointwise_iff_inverse (GlobularCylinder.target (rebuilt (segal c) (top t))).1.1
    (values c t).1.1 _).mp w⟩

structure Comparison (j : base c t ⟶ X) (f : result c t ⟶ X) (g : X ⟶ result c t) : Prop where
  first : pointwise _ j
  forward : pointwise _ f
  backward : pointwise _ g
  triangle : component (toResult c t ≫ f) = component j
  inverse : Inverse f g
  unique : ∀ f' : result c t ⟶ X, component (toResult c t ≫ f') = component j →
    component f' = component f

theorem compare : ∃ j f g, Comparison c t j f g := by
  obtain ⟨j,f,g,h⟩ := (Enrichment.Reconstruction.Selection.realizes (segal c) (top t)).realization
  have k : Fibrant (base c t) := (fibrant_iff _).mpr
    ((strict (segal c) (top t)).val.complete .unit).fibrant.injective
  have l : Fibrant (result c t) := (values c t).1.1
  refine ⟨maps _ _ j,maps _ _ f,maps _ _ g,(pointwise_fibrant _ k c.1).mpr h.first,
    (pointwise_fibrant _ l c.1).mpr h.forward,(pointwise_fibrant _ c.1 l).mpr h.backward,
    same.mpr (Theta.Direct.Interval.related h.triangle),
    ⟨same.mpr (Theta.Direct.Interval.related h.left),
      same.mpr (Theta.Direct.Interval.related h.right)⟩,?_⟩
  intro f' z
  exact same.mpr (Theta.Direct.Interval.related (h.unique (readMap f')
    (Theta.Direct.Interval.of_related (segal c).fibrant.injective (same.mp z))))

end
end WeakUnits.Geometry.Sites.Skeleton.Selection.Recursive
