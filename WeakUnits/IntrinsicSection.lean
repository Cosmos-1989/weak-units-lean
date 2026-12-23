module
public import WeakUnits.IntrinsicRecovery
public import WeakUnits.RecursiveSection

@[expose] public section

/-! # The section and its source detected by the four intrinsic tests -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure
open Theta.SmallObject
open Theta.Positive.Realization.Completion
namespace Replacement


open Representative (W₄)
open Theta.Positive
open Cells.Native.FourNerve
open Cells.FreeComparison (ambient)

theorem intrinsic_source (A : ambient.{0}.Obj) : hasComparisons A ↔ Intrinsic A.val :=
  (source_iff A).trans (intrinsic_iff A.val).symm

theorem intrinsic_objects (A : withHoms.Obj) : Intrinsic A.val.val :=
  (intrinsic_source A.val).mp A.property

theorem section_intrinsic (A : models.Obj) : Intrinsic (Q.obj A).val :=
  (section_recursive A).intrinsic

theorem intrinsic_maps {U V : Cells.Four.{0}} (a : Intrinsic U) (b : Intrinsic V)
    (f : Cells.StrictMap U V) :
    (Recursive.PreservesUnits a.recursive b.recursive f ↔ Cells.StrictMap.Unital f) ∧
      ∀ u : Cells.StrictMap.Unital f,
        Realization.Pointwise (action u) ↔ Cells.StrictMap.Weak f :=
  ⟨a.recursive.maps_iff b.recursive f,fun u => a.recursive.criterion u b.recursive⟩

end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
