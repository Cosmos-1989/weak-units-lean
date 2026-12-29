module
public import Geometry.LocalizedMappingCones

@[expose] public section

/-! # Products and coproducts tested in the actual arrow fibres of the localization -/
namespace WeakUnits.Geometry.Localization.Outer
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Theta.Positive.Rect.Multi (Fold)
open Theta.Positive.Rect.Multi.Presentation renaming folded → foldedTheory
open Theta.Positive.Rect.Algebra.DwyerKan renaming realize → realizeOuter
open Theta.Positive.Rect.Algebra.DwyerKan
open Rezk.Kan.Enriched.ViaModels
open SegalFibre (Detected detect)
variable {I : Type} {n : ℕ}

open Derived (prodObj sumObj)
variable (R : I → (relative n).Obj) (T : (relative n).Obj)

abbrev outgoing := fun i => MG.maps (ids n) T (R i)
abbrev incoming := fun i => MG.maps (ids n) (R i) T

def intoProduct : HomSpace (C := relative n) T (prodObj R) ⟶ Arrows.family (outgoing R T) :=
  Large.induced (testCone (ids n) (Y := prodObj R) (R := R) (Derived.π R) T)

def fromSum : HomSpace (C := relative n) (sumObj R) T ⟶ Arrows.family (incoming R T) :=
  Large.induced (testCocone (ids n) (X := sumObj R) (R := R) (Derived.ι R) T)

theorem projection (i : I) :
    intoProduct R T ≫ Arrows.coord (outgoing R T) i =
      Large.induced (MG.after (ids n) (y := prodObj R) (z := R i) T (Derived.π R i)) := rfl

theorem injection (i : I) :
    fromSum R T ≫ Arrows.coord (incoming R T) i =
      Large.induced (MG.before (ids n) (x := R i) (y := sumObj R) (Derived.ι R i) T) := rfl

theorem product : Detected (intoProduct R T) :=
  detect (Derived.localized_product R (Enrichment.presents (foldedTheory (n+1))) T)

theorem coproduct : Detected (fromSum R T) :=
  detect (Derived.localized_sum R (Enrichment.presents (foldedTheory (n+1))) T)

end
end WeakUnits.Geometry.Localization.Outer
