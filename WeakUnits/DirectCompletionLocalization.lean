module
public import WeakUnits.DirectAlgebraCompletion

@[expose] public section

/-! # Both inverse comparisons are restrictions of the same completion unit -/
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

namespace DirectUnit

open CompleteComparison (algebraPart iterated toRows toValues)
open DwyerKan (categoryTests algebraTests algebraic relative inclusion assemble extract
  comparisonDK algebraic_laws)
open Theta.Direct.Grid (Enlargement)

def restricted (n : Nat) : Change (.identity (algebraPart (iterated n)))
    ((inclusion n).follow (complete n)) where
  val A := arrow A.val
  weak A := (characterization A.val).mp A.property
  natural f := natural f

theorem global (n : Nat) : Global (complete n) (inclusion n) where
  detects f := ((comparison_global n).thenPair (DwyerKan.comparison n) |>.thenPair
    (CompleteComparison.compare _ (OverConstant.hom_objects n))).detects f
  reflects {X Y} f := DwyerKan.inclusion_iff (X := X) (Y := Y) f
  unit := .step (unit n)
  counit := .step (restricted n)

theorem localization (n : Nat) : LocalizedInverses (complete n) (inclusion n) :=
  (global n).diagrams.localize_both (algebraic_laws n) (CompleteComparison.laws _)
    (DwyerKan.algebraic_ids _) (CompleteComparison.ids _)

theorem diagrams (n : Nat) (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (complete n))
      (Ordinary.Diagrams.post I (inclusion n)) :=
  Ordinary.Diagrams.localized I (global n).diagrams (algebraic_laws n)
    (CompleteComparison.laws _) (DwyerKan.algebraic_ids _) (CompleteComparison.ids _)

theorem detects {A B : (algebraic n).Obj} (f : (algebraic n).Hom A B) :
    Labels.System.Weak ((complete n).map f) ↔ Diagram.DK f :=
  (global n).detects f

end DirectUnit
end
end WeakUnits.Theta.Positive.Rect.Algebra
