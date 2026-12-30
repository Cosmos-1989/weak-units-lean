module
public import Geometry.StrictCylinderComparison
public import Geometry.EnrichedModelRealization

@[expose] public section

/-! # The actual labels on the pure restriction of the completed enriched nerve -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Categories (Base weak)
open Ordinary (RelFun Relative)
open RecursiveEnrichment (Enriched)
open Enrichment.Reconstruction (reverse built onFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
open scoped WeakUnits.Geometry.RecursiveEnrichment
open MarkedCompletion.GlobularCylinder (weakUnits marked)
open MarkedCompletion (label)
open Theta.Positive.PureSite
abbrev onTowers := Categories.functor (MarkedCompletion.GlobularCylinder.forward 4).toFun

def towerUnit : globularPure ⟶ onTowers ⋙ toPure where
  app X := positiveMap ((label (weakUnits X.val)).pull (PureSite.incl 4))
  naturality := by
    intro X Y p
    exact congrArg (fun t : Mor _ (restrict (site 4)
      (Sites.read (MarkedCompletion.completed (weakUnits Y.val)))) =>
        positiveMap (t.pull (PureSite.incl 4))) (MarkedCompletion.natural_label (marked p)).symm

theorem unit_eq :
    Standard.cylindricalUnit =
      CategoryTheory.Functor.whiskerLeft (Categories.functor toTower.toFun) towerUnit :=
  NatTrans.ext (funext Standard.is_label)

abbrev fibrant := Categories.functor RecursiveEnrichment.Realization.fibrant.toFun

def insertion : pure ⟶ fibrant ⋙ toPure :=
  CategoryTheory.Functor.whiskerLeft (Categories.functor (reverse 3).toFun) towerUnit

theorem actual (X : Enriched 3) :
    insertion.app X =
      positiveMap ((label (weakUnits (built X.val))).pull (PureSite.incl 4)) := rfl

theorem over_towers :
    raw ⋙ Categories.functor toTower.toFun = Categories.functor (reverse 3).toFun := by
  change Categories.functor ((reverse 3).follow (fromTower.follow toTower)).toFun = _
  rw [inverse]
  rfl

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
