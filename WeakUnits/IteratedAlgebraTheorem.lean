module
public import WeakUnits.CompleteAlgebraLocalization
public import WeakUnits.CategoryObjectMaps

@[expose] public section

/-! # The comparison of complete iterated Segal spaces and complete categorical algebras -/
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

open Pasting (WeakMap KanTest Sub)
open Prolong.Full (axis identityAt side AxisComplete axis_transport axis_natural)
namespace CompleteComparison
open Coreflection (full full_laws)

open OverConstant (hom_objects bounded_hom_objects)

theorem extracted_complete_iff {P : Inner C} (d : CategoryObject P X) :
    Diagram.Complete (CategoryObject.values d) ↔ AxisComplete X :=
  (agrees P ((algebraOf P).obj ⟨X,d⟩)).symm.trans
    (Global.stable_along (stable P) (comparison_of_categories P).unit ⟨X,d⟩).symm

def iterated (n : Nat) := Inner.complete 0 n
def bounded (n : Nat) := Inner.truncated 0 n

def toValues (n : Nat) :
    RelFun (Multi.diagrams (Multi.Fold (n+1))) (algebraPart (iterated n)) :=
  label _ (hom_objects n)

def toRows (n : Nat) :
    RelFun (algebraPart (iterated n)) (Multi.diagrams (Multi.Fold (n+1))) :=
  assemble _ (hom_objects n)

def truncatedValues (n : Nat) :
    RelFun (Multi.diagrams (Mixed.Truncated 0 (n+1))) (algebraPart (bounded n)) :=
  label _ (bounded_hom_objects n)

def truncatedRows (n : Nat) :
    RelFun (algebraPart (bounded n)) (Multi.diagrams (Mixed.Truncated 0 (n+1))) :=
  assemble _ (bounded_hom_objects n)

theorem complete_segal (n : Nat) : LocalizedInverses (toValues n) (toRows n) :=
  equivalence _ (hom_objects n)

theorem complete_truncated (n : Nat) : LocalizedInverses (truncatedValues n) (truncatedRows n) :=
  equivalence _ (bounded_hom_objects n)

theorem complete_diagrams (n : Nat) (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (toValues n))
      (Ordinary.Diagrams.post I (toRows n)) :=
  on_diagrams _ (hom_objects n) I

theorem truncated_diagrams (n : Nat) (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (truncatedValues n))
      (Ordinary.Diagrams.post I (truncatedRows n)) :=
  on_diagrams _ (bounded_hom_objects n) I

end CompleteComparison
end
end WeakUnits.Theta.Positive.Rect.Algebra
