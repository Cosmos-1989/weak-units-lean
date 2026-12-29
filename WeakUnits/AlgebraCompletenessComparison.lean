module
public import WeakUnits.AlgebraEquivalences

@[expose] public section

/-! # The identity and equivalence spaces give matching full subcategories -/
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

variable (P : Inner C)

def onCategories (Y : (categories P).Obj) := AxisComplete Y.val
def onAlgebras (D : (algebras P).Obj) := Diagram.Complete D.val

theorem agrees (D : (algebras P).Obj) :
    onCategories P ((categoryOf P).obj D) ↔ onAlgebras P D := by
  have s : Based (Diagram.resolved D.val) :=
    SegalPart.underlying P _ ((toBundle P).obj D).property
  exact ((axis_transport (Resolve.unit (Diagram.resolved D.val).space)
    (Resolve.strong _ (total_kan _))).symm.trans (Diagram.complete_iff s).symm)

theorem stable : Global.Stable (J := categories P) (onCategories P) :=
  fun f h => axis_transport f h

def categoryPart := full (categories P) (onCategories P)
def algebraPart := full (algebras P) (onAlgebras P)

def build : RelFun (algebraPart P) (categoryPart P) :=
  Global.restrict (categoryOf P) (Global.forwards _ (agrees P))

def extract : RelFun (categoryPart P) (algebraPart P) :=
  Global.restrict (algebraOf P) ((comparison_of_categories P).swap.backwards
    (stable P) (agrees P))

theorem comparison : Global (extract P) (build P) :=
  ((comparison_of_categories P).swap.restrict_test (stable P) (agrees P)).swap

theorem laws : Rezk.WeakLaws (algebraPart P) :=
  full_laws _ _ (algebra_laws P)

theorem ids : Rezk.Kan.MG.Ids (algebraPart P) :=
  Global.full_ids _ (algebra_ids P)

end CompleteComparison
end
end WeakUnits.Theta.Positive.Rect.Algebra
