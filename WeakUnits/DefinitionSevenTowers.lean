module
public import WeakUnits.DefinitionSevenDiagrams
public import WeakUnits.UnitPreimageCriterion
public import WeakUnits.FourTowerRealization

@[expose] public section

/-! # The realized source and the finite-height tower agree over the forgetful maps -/
namespace WeakUnits.Cells.DefinitionSeven
open Ordinary (Relative RelFun DiagramInverses)
open Native.FourNerve
open Recursive
noncomputable section
open Native
open Rewriting.Construction.Tower.Replacement (withHoms)
open Rezk.Kan (RelativeIso)
def asTower : RelFun source (Globular.source 4) :=
  (toCellular.follow Algebraic.toRecursive).follow toTower

def asFour : RelFun (Globular.source 4) source :=
  (FourNerve.iso.inverse.follow Algebraic.fromRecursive).follow fromCellular

theorem asTower_asFour : asTower.follow asFour = .identity source := by
  change ((toCellular.follow Algebraic.toRecursive).follow
    (toTower.follow FourNerve.iso.inverse)).follow
    (Algebraic.fromRecursive.follow fromCellular) = _
  rw [FourNerve.iso.forward_inv]
  rfl

theorem asFour_asTower : asFour.follow asTower = .identity (Globular.source 4) := by
  change (FourNerve.iso.inverse.follow
    ((Algebraic.fromRecursive.follow fromCellular).follow
    (toCellular.follow Algebraic.toRecursive))).follow toTower = _
  have e : (Algebraic.fromRecursive.follow fromCellular).follow
      (toCellular.follow Algebraic.toRecursive) = .identity withHoms := rfl
  rw [e]
  exact FourNerve.iso.inv_forward

theorem realization_agrees :
    asTower.follow (Globular.realization 4) = toCellular.follow Algebraic.realize :=
  congrArg (fun p => (toCellular.follow Algebraic.toRecursive).follow p)
    FourNerve.realization_eq

theorem units {A B : Structure} (u : StrictMap A.val B.val) :
    (strict u).Marked ↔ UpToUnits A.property B.property u :=
  (marked_iff A.property B.property).trans (A.property.upTo_iff_unital B.property u).symm

theorem preimages {A B : Structure} (u : StrictMap A.val B.val) :
    (strict u).Marked ↔ StrictMap.LocalUnits u :=
  (marked_iff A.property B.property).trans (StrictMap.unit_preimages u
    A.property.coherent.has B.property.coherent)

end
end WeakUnits.Cells.DefinitionSeven
