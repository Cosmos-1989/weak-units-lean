module
public import Geometry.StrictSourceSums
public import Geometry.StrictProductArrows
public import WeakUnits.StrictSumLocalization

@[expose] public section

/-! # Mapping out of every small coproduct in the localization of strict four-categories -/
namespace WeakUnits.Geometry.Localization.StrictSums
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial WeakUnits.Geometry.Strings
noncomputable section
open Rezk.Kan Cells.Native
open Cells.Native.Union.Real
open Theta.Positive (Theory)
open Outer
open SegalFibre (Detected detect)
open Limits
variable {I : Type} (F : I → Globular.Model 4) (T : Globular.Model 4)
abbrev incoming := fun i => MG.maps (Globular.identities 4) (F i) T

def fromSum : HomSpace (C := Globular.source 4) (obj F) T ⟶
    Arrows.family (incoming F T) :=
  Large.induced (Enriched.ViaModels.testCocone (A := Globular.source 4)
    (X := obj F) (I := I) (Globular.identities 4) (R := F) (inc F) T)

theorem injection (i : I) :
    fromSum F T ≫ Arrows.coord (incoming F T) i =
      Large.induced (MG.before (Globular.identities 4) (x := F i) (y := obj F)
        (inc F i) T) := rfl

def universal : IsLimit (Fan.mk (Arrows.family (incoming F T)) (Arrows.coord (incoming F T))) :=
  Arrows.limiting (incoming F T)

theorem localized_sum : Detected (fromSum F T) :=
  detect (Union.Real.localized F T (Enrichment.presents (Theory.truncated 4)))

end
end WeakUnits.Geometry.Localization.StrictSums
