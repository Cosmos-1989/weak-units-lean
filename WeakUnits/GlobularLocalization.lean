module
public import WeakUnits.FourTowerRealization
public import WeakUnits.RelativeIsoLocalization
public import WeakUnits.LocalizationComparisons

@[expose] public section

/-! # Theorem 1.2 and Corollary 15.2 directly on the recursive finite tower category -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Positive
noncomputable section
open Rect.Multi (truncated four realizeFour)
open Tamsamani.Coordinates (discretize)
open Tamsamani.Coordinates.Completion (toTam)
open Tamsamani.Recursive.Essential (sets)
open Ordinary (RelFun)
open FourNerve (toTower)

def folded (n : Nat) : RelFun (source n) (truncated n).target :=
  (realization n).follow (truncated n).toFold

def toSets (n : Nat) : RelFun (source n) (sets.{0} n) :=
  (folded n).follow (discretize n)

theorem folded_eq : toTower.follow (folded 4) = realizeFour :=
  congrArg (fun f => f.follow (truncated 4).toFold) FourNerve.realization_eq

theorem sets_eq : toTower.follow (toSets 4) = toTam :=
  congrArg (fun f => f.follow (discretize 4)) folded_eq

theorem theorem_1_2 : Rezk.Kan.MG.Equivalence (realization 4) :=
  FourNerve.iso.cancel (FourNerve.realization_eq.symm ▸ Rezk.Kan.MG.strict_theta)

theorem folded_localization : Rezk.Kan.MG.Equivalence (folded 4) :=
  FourNerve.iso.cancel (folded_eq.symm ▸ Rezk.Kan.MG.strict_four)

theorem corollary_15_2 : Rezk.Kan.MG.Equivalence (toSets 4) :=
  folded_localization.comp (Rezk.Kan.MG.discretization 4)

end
end WeakUnits.Cells.Native.Globular
