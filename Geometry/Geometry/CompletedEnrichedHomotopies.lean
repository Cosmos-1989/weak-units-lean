module
public import Geometry.CompletedEnrichedTracks
public import Geometry.ReplacementLiftSpaces

@[expose] public section

/-! # Contractibility of homotopies of the enriched cylinder comparison relative to every strict label -/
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
theorem acyclic : Pasting.Fillers.Acyclic (homotopies F x y) :=
  Tracks.relative _ _ _ _ _
    (lifting (weakUnits (A.hom x y)) _ (complete_fibre B (F.obj x) (F.obj y)))
    (agrees_on_homs F x y)

theorem hom_interval : Theta.Direct.Interval (firstRoute F x y) (secondRoute F x y) :=
  Tracks.interval _ _ _ _ _
    (lifting (weakUnits (A.hom x y)) _ (complete_fibre B (F.obj x) (F.obj y)))
    (agrees_on_homs F x y)

theorem contractible : ContractibleSpace (Geometry.space (homotopies F x y)) :=
  acyclic_space (acyclic F x y)

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
