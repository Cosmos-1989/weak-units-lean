module
public import Geometry.CompletedEnrichedTheorem
public import WeakUnits.EnrichedTrackTransport

@[expose] public section

/-! # The two sides of the completed hom square agree on the entire positive hom nerve -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor Comparison)
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {n : ℕ} {A B : Enrichment.Category n}
open Enrichment.Reconstruction
variable (F : Enrichment.Functor A B) (x y : A.O)
abbrev firstRoute := (homComparison A x y).thenMap (fibreMap F x y)
abbrev secondRoute := (readMap (lowerMap F x y)).thenMap (homComparison B (F.obj x) (F.obj y))

theorem agrees_on_homs :
    (label (weakUnits (A.hom x y))).seq (Positive.arrow (site n) (firstRoute F x y)) =
    (label (weakUnits (A.hom x y))).seq (Positive.arrow (site n) (secondRoute F x y)) :=
  Tracks.change_source (label (weakUnits (A.hom x y))) ((A.hom x y).val.label .unit)
    (readMap (iso (weakUnits (A.hom x y))).hom)
    (readMap (iso (weakUnits (B.hom (F.obj x) (F.obj y)))).hom)
    (readMap (lowerMap F x y)) (F.arr x y).send
    (((evaluation A).compare x y).thenMap (fibreMap F x y))
    ((evaluation B).compare (F.obj x) (F.obj y)) (identify_label _) (lower_compatible F x y)
    (Comparison.labels (evaluation A) (evaluation B) F _ (compatible F) x y)

def homotopies := Tracks.homotopies (weakUnits (A.hom x y))
  (label (weakUnits (A.hom x y))) (labelled _) (firstRoute F x y) (secondRoute F x y)

theorem complete_fibre (C : Enrichment.Category n) (a b : C.O) :
    Outer.CompleteSegal (fibre C a b) :=
  (evaluation C).target.hom (name C a) (name C b)

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
