module
public import WeakUnits.CategoryOnTuples
public import WeakUnits.NestedSubcategories

@[expose] public section

/-! # The same Segal condition on the two sides of the globular family comparison -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

namespace SegalPart
open Coreflection (full)

def allPre (C : Cat) : Relative.{1,0} where
  Obj := Pre (delta C)
  Hom := Transform
  one := Transform.id
  mul := Transform.thenMap
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak := Theory.Pointwise

abbrev allFamilies (C : Cat) := Bisimplex.Total.Families.families (tuples C)
variable (P : Inner C)

def accepted (M : (basedFamilies C).Obj) := IsBundle P M.val
def admitted (X : (reduced C).Obj) := CategoryObject P X.val

theorem underlying (M : Bundle C) (s : IsBundle P M) : Based M :=
  segal_based ((Rows.algebra_iff _ _).mp s).1

theorem stable : Global.Stable (J := basedFamilies C) (accepted P) :=
  fun f h => transport_bundle P (f := f) h

theorem correspondence (X : (reduced C).Obj) :
    accepted P ((split C).obj X) ↔ admitted P X :=
  category_iff P X.property

def forward := Global.restrict (split C) (Global.forwards _ (correspondence P))
def backward := Global.restrict (realize C)
  ((globular_comparison C).backwards (stable P) (correspondence P))

theorem middle : Global (forward P) (backward P) :=
  (globular_comparison C).restrict_test (stable P) (correspondence P)

def input : RelFun (Multi.diagrams (CategoryObject P)) (full (reduced C) (admitted P)) :=
  Nested.gather (allPre C) (S := CategoryObject P) (R := Reduced)
    (fun _ h => CategoryObject.toReduced h)

def output : RelFun (full (basedFamilies C) (accepted P)) (bundles P) :=
  Nested.forget (allFamilies C) Based (IsBundle P)

def dropInput : RelFun (full (reduced C) (admitted P)) (Multi.diagrams (CategoryObject P)) :=
  Nested.forget (allPre C) Reduced (CategoryObject P)

def addOutput : RelFun (bundles P) (full (basedFamilies C) (accepted P)) :=
  Nested.gather (allFamilies C) (R := Based) (S := IsBundle P) (underlying P)

theorem source : Global (input P) (dropInput P) := Global.by_identity rfl rfl

theorem target : Global (output P) (addOutput P) := Global.by_identity rfl rfl

end SegalPart

end
end WeakUnits.Theta.Positive.Rect.Algebra
