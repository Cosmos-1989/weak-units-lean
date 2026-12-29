module
public import WeakUnits.DKEnlargements

@[expose] public section

/-! # The algebra comparison with fully faithful and essentially surjective maps marked -/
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

def extract (n : Nat) : RelFun (relative n) (algebraic n) :=
  Enlargement.lift (categoryTests n) (algebraTests _) (algebraOf _)
    (Enlargement.direct _ _ (labels_match n))

def assemble (n : Nat) : RelFun (algebraic n) (relative n) :=
  Enlargement.lift (algebraTests _) (categoryTests n) (categoryOf _)
    (Enlargement.reverse _ _ (comparison_of_categories _) (labels_match n))

theorem comparisonDK (n : Nat) : Global (extract n) (assemble n) :=
  Enlargement.transfer _ _ (comparison_of_categories _) (labels_match n)

theorem algebraic_laws (n : Nat) : Rezk.WeakLaws (algebraic n) where
  compose {X Y Z} {f g} a b := by
    apply ((comparisonDK n).reflects _).mp
    rw [(assemble n).mul]
    exact (laws n).compose ((assemble n).weak f a) ((assemble n).weak g b)
  cancel {X Y Z} {f g} b a := by
    apply ((comparisonDK n).reflects _).mp
    apply (laws n).cancel ((assemble n).weak g b)
    rw [← (assemble n).mul]
    exact (assemble n).weak _ a

theorem algebraic_ids (n : Nat) : Rezk.Kan.MG.Ids (algebraic n) :=
  fun A => (algebraTests (Inner.complete 0 n)).contains (algebra_ids _ A)

theorem labels_localization (n : Nat) : LocalizedInverses (extract n) (assemble n) :=
  (comparisonDK n).diagrams.localize_both (laws n) (algebraic_laws n)
    (ids n) (algebraic_ids n)

theorem assemble_iff {X Y : (algebraic n).Obj} (f : (algebraic n).Hom X Y) :
    Diagram.DK f ↔ Test ((assemble n).obj Y).property ((assemble n).map f) :=
  ((comparisonDK n).reflects f).symm

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
