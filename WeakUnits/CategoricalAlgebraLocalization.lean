module
public import WeakUnits.SegalSubcategories

@[expose] public section

/-! # Category objects and Segal algebras on the simplices of object strings -/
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

variable (P : Inner C)
open SegalPart (forward backward input output addOutput dropInput)

def categories := Multi.diagrams (CategoryObject P)
def asBundle : RelFun (categories P) (bundles P) :=
  ((input P).follow (forward P)).follow (output P)
def asCategory : RelFun (bundles P) (categories P) :=
  (addOutput P).follow ((backward P).follow (dropInput P))

theorem asBundle_comparison : Global (asBundle P) (asCategory P) :=
  ((SegalPart.source P).thenPair (SegalPart.middle P)).thenPair (SegalPart.target P)

def algebraOf := (asBundle P).follow (toAlgebra P)
def categoryOf := (toBundle P).follow (asCategory P)

theorem comparison_of_categories : Global (algebraOf P) (categoryOf P) :=
  (asBundle_comparison P).thenPair (segal_comparison P)

theorem equivalence_of_categories :
    LocalizedInverses (algebraOf P) (categoryOf P) :=
  (comparison_of_categories P).diagrams.localize_both
    (Theory.model_laws _) (algebra_laws P) (Theory.model_ids _) (algebra_ids P)

theorem equivalence_on_diagrams (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (algebraOf P))
      (Ordinary.Diagrams.post I (categoryOf P)) :=
  Ordinary.Diagrams.localized I (comparison_of_categories P).diagrams
    (Theory.model_laws _) (algebra_laws P) (Theory.model_ids _) (algebra_ids P)

/-- This specialization places the hom objects in complete r-fold
Segal spaces. Completeness of the outer category is a separate test. -/
theorem iterated_equivalence (r : Nat) :
    LocalizedInverses (algebraOf (Inner.complete 0 r)) (categoryOf (Inner.complete 0 r)) :=
  equivalence_of_categories _

end
end WeakUnits.Theta.Positive.Rect.Algebra
