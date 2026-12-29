module
public import WeakUnits.RelativeCategoryObjects

@[expose] public section

/-! # Completion localizes category objects at the Dwyer–Kan maps in every positive height -/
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


def completionUnit (n : Nat) : Change (.identity (relative n))
    ((realize n).follow (includeComplete n)) where
  val X := η X.val
  weak X := unit_dk X.property
  natural f := (Multi.OuterStep.natural f).symm

def stableUnit (n : Nat) : Change (.identity (Multi.diagrams (Fold (n+1))))
    ((includeComplete n).follow (realize n)) where
  val X := η X.val
  weak X := Multi.OuterStep.stable X.property
  natural f := (Multi.OuterStep.natural f).symm

theorem comparison (n : Nat) : Global (realize n) (includeComplete n) where
  detects {X Y} f := (completion_iff X.property Y.property f).symm
  reflects {X Y} f :=
    let a := (hom_objects _ _).mp X.property
    let b := (hom_objects _ _).mp Y.property
    complete_iff a.1 b.1 a.2 b.2 f
  unit := .step (completionUnit n)
  counit := .step (stableUnit n)

theorem localization (n : Nat) :
    LocalizedInverses (realize n) (includeComplete n) :=
  (comparison n).diagrams.localize_both (laws n) (Theory.model_laws _)
    (ids n) (Theory.model_ids _)

theorem diagram_localization (n : Nat) (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (realize n))
      (Ordinary.Diagrams.post I (includeComplete n)) :=
  Ordinary.Diagrams.localized I (comparison n).diagrams (laws n)
    (Theory.model_laws _) (ids n) (Theory.model_ids _)

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
