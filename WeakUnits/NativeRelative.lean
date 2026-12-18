module
public import WeakUnits.NativeTruncated
public import WeakUnits.NativeRepresentative
public import WeakUnits.GeneralSection

@[expose] public section

/-! # Realization and its relative section on the full subcategory satisfying the hom comparison -/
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

open Representative (W₄ Morphism)
open Theta.Positive Theta.Positive.Realization
open Ordinary (RelFun)
variable {a : W₄ X} {b : W₄ Y} {c : W₄ Z} {f : Transform X Y} {g : Transform Y Z}

open Cells.Native.FourNerve
open Cells.FreeComparison (ambient)
open Ordinary (Relative)

def hasComparisons (A : ambient.{0}.Obj) : Prop := HomComparison A.val

def withHoms : Relative.{1,0} := Coreflection.full ambient.{0} hasComparisons

def realizationFunctor : RelFun withHoms models where
  obj A := ⟨real A.val.val,is_complete _,HomComparison.truncated A.property⟩
  map f := action f.property
  one A := action_id A.val.val
  mul f g := action_seq f.property g.property
  weak {A B} f h :=
    (detects f.property A.property B.property A.val.property B.val.property).mpr h

theorem realizes_iff {A B : withHoms.Obj} (f : withHoms.Hom A B) :
    models.weak (realizationFunctor.map f) ↔ withHoms.weak f :=
  detects f.property A.property B.property A.val.property B.val.property

theorem q_has (A : models.Obj) : hasComparisons (Q.obj A) :=
  (representative A.property).native_comparisons (complete _).complete

def sectionFunctor : RelFun models withHoms where
  obj A := ⟨Q.obj A,q_has A⟩
  map f := Q.map f
  one A := Q.one A
  mul f g := Q.mul f g
  weak f := Q.weak f

theorem section_iff {A B : models.Obj} (f : models.Hom A B) :
    withHoms.weak (sectionFunctor.map f) ↔ models.weak f :=
  (criterion A.property B.property f).symm

theorem section_chain :
    Rezk.NaturalChain (.identity models) (sectionFunctor.follow realizationFunctor) :=
  native_chain
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
