module
public import WeakUnits.TwoObjectMappingTest
public import WeakUnits.DKCompletionLocalization
public import WeakUnits.FaithfulModelNaturality
public import WeakUnits.GridGenerators

@[expose] public section

/-! # Faithfulness of outer completion on ordinary maps and its comparison over all arrows -/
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


namespace Derived
open Rezk.Kan.Enriched (via)
open Rezk.Kan.Enriched.ViaModels (Comparison)
open Multi.Presentation (folded)

theorem faithful (U V : Pre (product (n+1))) :
    Function.Injective (map (R := U) (S := V)) := by
  intro f g e
  have c : f.thenMap (η V) = g.thenMap (η V) :=
    (Multi.OuterStep.natural f).symm.trans
      ((congrArg (η U).thenMap e).trans (Multi.OuterStep.natural g))
  exact Transform.ext fun x m t => Multi.OuterStep.mono V x m (SmallObject.apply_eq c t)

def over_arrows (p : Rezk.Kan.MG.Presents (via (Fold (n+1)))) :
    Comparison (realize n) (ids n) where
  theory := folded (n+1)
  presents := p
  equivalence := (localization n).infinity
  injective {X Y} := faithful X.val Y.val

end Derived
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
