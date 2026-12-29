module
public import Geometry.OriginalMappingSpaces
public import WeakUnits.OuterLocalizedFamilies

@[expose] public section

/-! # Every ordinary map gives its prescribed point of the localized mapping space -/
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

scoped instance multiplicative (n : ℕ) : (Categories.weak (relative n)).IsMultiplicative :=
  Strings.multiplicative (laws n) (ids n)

def comparisonData (n : ℕ) : Enriched.ViaModels.Comparison (realizeOuter n) (ids n) :=
  Derived.over_arrows (Enrichment.presents (foldedTheory (n+1)))

open TupleFrame (enter leave)
variable (X Y : (relative n).Obj)

abbrev complex := Large.lifted (Enriched.ViaModels.space (realizeOuter n) X Y)

def toHomSpace : complex X Y ⟶ HomSpace (C := relative n) X Y :=
  Large.induced ((leave _).comp (Enriched.ViaModels.comparison (comparisonData n) X Y))

theorem mapping : Detected (toHomSpace X Y) := by
  have a : Rezk.Kan.Invertible (leave (Enriched.ViaModels.space (realizeOuter n) X Y)) := ⟨enter _,.refl _,.refl _⟩
  exact detect (a.comp (Enriched.ViaModels.equivalence (comparisonData n) X Y))

theorem ordinary (f : (relative n).Hom X Y) :
    ((toHomSpace X Y).app (op ⦋0⦌) (ULift.up ((realizeOuter n).map f).plain)).val =
      (MG.localize (ids n)).app (p := MG.edge) (k := 0) (MG.segment (A := relative n) f) :=
  congrArg Subtype.val (Enriched.ViaModels.point (comparisonData n) f 0)

end
end WeakUnits.Geometry.Localization.Outer
