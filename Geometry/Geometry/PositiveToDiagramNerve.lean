module
public import Geometry.NaturalStrictSpan
public import Geometry.CompletedEnrichedFunctor

@[expose] public section

/-! # The unmarked pure restriction of the nerve used for marked completion -/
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
def onPure : MarkedCompletion.PositiveDiagram 4 ⥤ Pure where
  obj X := (Sites.index (PureSite.incl 4)).op ⋙ positive X.space
  map f := CategoryTheory.Functor.whiskerLeft (Sites.index (PureSite.incl 4)).op (positiveMap f.map)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev toTower := Algebraic.toRecursive.follow FourNerve.toTower
abbrev fromTower := FourNerve.iso.inverse.follow Algebraic.fromRecursive

theorem inverse : fromTower.follow toTower = RelFun.identity (Globular.source 4) :=
  FourNerve.iso.inv_forward

abbrev globularPure := MarkedCompletion.GlobularCylinder.nerve 4 ⋙ onPure

theorem tower_pure :
    Categories.functor toTower.toFun ⋙ globularPure = forget ⋙ Free.nerve := rfl

theorem pure_tower :
    Categories.functor fromTower.toFun ⋙ (forget ⋙ Free.nerve) = globularPure := by
  rw [← tower_pure]
  change Categories.functor (fromTower.follow toTower).toFun ⋙ globularPure = _
  rw [inverse]
  rfl

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Enriched
