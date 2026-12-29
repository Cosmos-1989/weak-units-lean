module
public import WeakUnits.DKAlgebraComparison

@[expose] public section

/-! # On complete algebras the Dwyer–Kan condition coincides with the object and hom test -/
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

namespace DwyerKan
open Prolong.Full (axis AxisComplete axis_transport)
open CategoryObject (values values_good morphism)
variable {P : Inner C}

open Multi (Fold Onto OnHoms)
open Multi.OuterStep (obj map η fold unit_homs unit_onto)
open OverConstant (hom_objects rows_of_homs)
variable {U V W : Pre (product (n+1))}


open Theta.Direct.Grid (Enlargement)
open Tamsamani.Coordinates.Completion (Local)

open CompleteComparison (iterated algebraPart toValues toRows agrees)

def inclusion (n : Nat) : RelFun (algebraPart (iterated n)) (algebraic n) where
  obj A := A.val
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {_ Y} f h := Diagram.weak_dk Y.val.property (f := f) h

theorem inclusion_iff {X Y : (algebraPart (iterated n)).Obj}
    (f : (algebraPart (iterated n)).Hom X Y) :
    Diagram.DK f ↔ Labels.System.Weak f := by
  let U := (categoryOf (iterated n)).obj X.val
  let V := (categoryOf (iterated n)).obj Y.val
  have u : AxisComplete U.val := (agrees _ X.val).mpr X.property
  have v : AxisComplete V.val := (agrees _ Y.val).mpr Y.property
  exact (assemble_iff (n := n) (X := X.val) (Y := Y.val) f).trans
    ((complete_iff U.property V.property u v
      ((categoryOf (iterated n)).map (a := X.val) (b := Y.val) f)).trans
        ((comparison_of_categories (iterated n)).reflects f))

theorem complete_edge_test {X Y : (algebraPart (iterated n)).Obj}
    (f : (algebraPart (iterated n)).Hom X Y) :
    Diagram.DK f ↔ HEquiv f.base ∧ Diagram.FullyFaithful f :=
  (inclusion_iff (X := X) (Y := Y) f).trans
    (algebra_edge_test X.val.property Y.val.property f)

def completion (n : Nat) : RelFun (algebraic n) (algebraPart (iterated n)) :=
  ((assemble n).follow (realize n)).follow (toValues n)

def alternative (n : Nat) :=
  (toRows n).follow ((includeComplete n).follow (extract n))

theorem alternative_comparison (n : Nat) : Global (completion n) (alternative n) :=
  ((comparisonDK n).swap.thenPair (comparison n)).thenPair
    (CompleteComparison.compare _ (hom_objects n))

theorem on_complete (n : Nat) : Zigzag (inclusion n) (alternative n) :=
  (comparisonDK n).counit.pre (inclusion n)

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
