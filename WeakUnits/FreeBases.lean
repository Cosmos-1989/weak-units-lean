module
public import WeakUnits.ComputadBases
public import WeakUnits.FreeDimensions

@[expose] public section

/-! # The intrinsic base test on arbitrary free extensions -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Interval.Stack Strict3 Cube CutMaps Cutting Join
open Join.Nerves (comparison induced typeOf)
open Pasting (HEquiv KanTest)
open Pasting.Fillers (Acyclic)

abbrev Base₂ (x : X.Arrow₂) :=
  Column.bases (free (rules X.newPos)).row (X.read₂ x).principal.val

def projection₂ (x : X.Arrow₂) :
    BaseSection (Fibre.all X.nerve₂ x) (X.Base₂ x) (Fibre.IsBase (N := X.nerve₂) (r := x)) :=
  (Computad.PlanarFibre.projection (X.read₂ x)).along
    (Fibre.exchange X.present₂.iso rfl) _ (fun _ => Iff.rfl)

theorem over₂ (x : X.Arrow₂) (p : Fibre X.nerve₂ x) :
    (X.projection₂ x).project.app p = ((X.partitions₂ x).to p).1 := rfl

def bases₂ (x : X.Arrow₂) : OrderIso (Fibre.bases X.nerve₂ x) (X.Base₂ x) :=
  (X.projection₂ x).identify

theorem finite₂ (x : X.Arrow₂) : FiniteOrder (Fibre.all X.nerve₂ x) :=
  (Fibre.exchange X.present₂.iso rfl).finite
    ((Computad.PlanarFibre.forget (X.read₂ x)).finite (plane_finite _))

def properBases₂ (x : X.Arrow₂) (h : X.genuine₂ x) :
    OrderIso (Fibre.properBases X.nerve₂ x) (X.Base₂ x).rest :=
  (X.projection₂ x).punctured Fibre.Proper
    (fun p _ => Fibre.proper_iff (X.nd₂ x h) (X.finite₂ x) p)

abbrev Base₃ (x : X.Arrow₃) :=
  Over.all (strict (volume (C := stageTwo X.newPos) X.newAdm)).high.stack (X.read₃ x).principal.val

def projection₃ (x : X.Arrow₃) :
    BaseSection (Fibre.all X.nerve₃ x) (X.Base₃ x) (Fibre.IsBase (N := X.nerve₃) (r := x)) :=
  (Computad.SpatialFibre.projection (X.read₃ x)).along
    (Fibre.exchange X.present₃.iso rfl) _ (fun _ => Iff.rfl)

theorem over₃ (x : X.Arrow₃) (p : Fibre X.nerve₃ x) :
    (X.projection₃ x).project.app p = ((X.partitions₃ x).to p).1 := rfl

def bases₃ (x : X.Arrow₃) : OrderIso (Fibre.bases X.nerve₃ x) (X.Base₃ x) :=
  (X.projection₃ x).identify

theorem finite₃ (x : X.Arrow₃) : FiniteOrder (Fibre.all X.nerve₃ x) :=
  (Fibre.exchange X.present₃.iso rfl).finite
    ((Computad.SpatialFibre.forget (X.read₃ x)).finite (spatial_finite _))

def properBases₃ (x : X.Arrow₃) (h : X.genuine₃ x) :
    OrderIso (Fibre.properBases X.nerve₃ x) (X.Base₃ x).rest :=
  (X.projection₃ x).punctured Fibre.Proper
    (fun p _ => Fibre.proper_iff (X.nd₃ x h) (X.finite₃ x) p)

end FreeTower

end
end WeakUnits.Rewriting
