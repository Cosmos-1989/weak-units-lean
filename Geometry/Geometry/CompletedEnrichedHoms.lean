module
public import Geometry.CompletedEnrichedLabels

@[expose] public section

/-! # Compare the actual completions of the specified hom categories to completed mapping objects -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor Comparison)
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {n : ℕ} {A B : Enrichment.Category n}
open Enrichment.Reconstruction.Comparison (commutes onPairs)
open GlobularCylinder (criterion)
variable (F : Enrichment.Functor A B)

abbrev lower (C : Enrichment.Category n) (x y : C.O) := completed (weakUnits (C.hom x y))
abbrev fibre (C : Enrichment.Category n) (x y : C.O) :=
  Outer.Action.hom (C := theta n) (read (target C)) (name C x) (name C y)

def homComparison (C : Enrichment.Category n) (x y : C.O) :
    Transform (read (lower C x y)) (fibre C x y) :=
  (readMap (iso (weakUnits (C.hom x y))).hom).thenMap ((evaluation C).compare x y)

theorem hom_equivalence (C : Enrichment.Category n) (x y : C.O) :
    Realization.Pointwise (homComparison C x y) :=
  fun t => (point_iso (iso (weakUnits (C.hom x y))) t).comp ((evaluation C).correct x y t)

theorem name_natural (x : A.O) :
    Outer.DK.sends (C := theta n) (readMap (realize F)) (name A x) = name B (F.obj x) :=
  commutes (evaluation A) (evaluation B) F _ (compatible F) x

abbrev fibreMap (x y : A.O) : Transform (fibre A x y) (fibre B (F.obj x) (F.obj y)) :=
  Outer.DK.onHomAt (readMap (realize F)) (name_natural F x) (name_natural F y)

def lowerMap (x y : A.O) : lower A x y ⟶ lower B (F.obj x) (F.obj y) :=
  send (marked (F.arr x y))

theorem hom_criterion (x y : A.O) :
    Realization.Pointwise (fibreMap F x y) ↔ pointwise (theta n) (lowerMap F x y) :=
  (Comparison.local_criterion (evaluation A) (evaluation B) F _ (compatible F) x y).trans
    (criterion (F.arr x y)).symm

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
