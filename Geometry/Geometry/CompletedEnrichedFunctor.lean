module
public import Geometry.CompletedEnrichedLabels
public import Geometry.CylinderAsFunctor
public import Geometry.EnrichedEmbedding

@[expose] public section

/-! # Strict functoriality before and after marking the positive nerve of an enrichment -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor Comparison)
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {n : ℕ} {A B : Enrichment.Category n}
open Enrichment.Reconstruction (reverse)
open RecursiveEnrichment (Enriched)

def nerve (n : ℕ) : Enriched n ⥤ PositiveDiagram (n+1) :=
  Categories.functor (reverse n).toFun ⋙ GlobularCylinder.nerve (n+1)

def realizationFunctor (n : ℕ) : Enriched n ⥤ Full (theta (n+1)) :=
  nerve n ⋙ realization (n+1)

theorem objects (A : Enrichment.Category n) :
    (realizationFunctor n).obj ⟨A⟩ = target A := rfl

theorem arrows (F : Enrichment.Functor A B) :
    (realizationFunctor n).map (X := ⟨A⟩) (Y := ⟨B⟩) F = realize F := rfl

theorem labels (F : Enrichment.Functor A B) :
    (label (weakUnits (built A))).seq (Positive.arrow (site (n+1)) (readMap (realize F))) =
    ((onFunctor F).read.onNerve.mor .unit).seq (label (weakUnits (built B))) :=
  natural_label (marked (onFunctor F))

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
