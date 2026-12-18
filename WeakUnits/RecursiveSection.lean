module
public import WeakUnits.RecursiveRealization
public import WeakUnits.SectionConsequences

@[expose] public section

/-! # The relative section lands in the recursive category of weak units -/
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

theorem source_iff (A : ambient.{0}.Obj) : hasComparisons A ↔ Recursive A.val :=
  ⟨fun h => (recursive_iff _).mpr ⟨A.property,h⟩,fun r => r.comparisons⟩

theorem recursive_source (A : withHoms.Obj) : Recursive A.val.val :=
  (source_iff _).mp A.property

theorem section_recursive (A : models.Obj) : Recursive (Q.obj A).val :=
  recursive_source (sectionFunctor.obj A)

theorem section_dk {A B : withHoms.Obj} (f : withHoms.Hom A B) :
    withHoms.weak f ↔ Recursive.DK f.property :=
  (recursive_source A).weak_iff (recursive_source B) f.property

theorem section_units {A B : withHoms.Obj} (f : Cells.StrictMap A.val.val B.val.val) :
    Recursive.PreservesUnits (recursive_source A) (recursive_source B) f ↔
      Cells.StrictMap.Unital f :=
  (recursive_source A).maps_iff (recursive_source B) f
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
