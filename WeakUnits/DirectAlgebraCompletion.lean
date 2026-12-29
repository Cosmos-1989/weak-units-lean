module
public import WeakUnits.NormalizedDKFunctor

@[expose] public section

/-! # A strictly natural, fully faithful and essentially surjective map to a complete algebra -/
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

def complete (n : Nat) : RelFun (algebraic n) (algebraPart (iterated n)) :=
  ((associated n).follow (DwyerKan.realize n)).follow (toValues n)

def unit (n : Nat) : Change (.identity (algebraic n))
    ((complete n).follow (inclusion n)) :=
  (beforeCompletion n).seq
    (((DwyerKan.completionUnit n).before (associated n)).after (extract n))
    (algebraic_laws n)

abbrev arrow (A : (algebraic n).Obj) := (unit n).val A

theorem fully_faithful (A : (algebraic n).Obj) : Diagram.FullyFaithful (arrow A) :=
  ((unit n).weak A).2

theorem essentially_surjective (A : (algebraic n).Obj) : Diagram.Essential (arrow A) :=
  ((unit n).weak A).1

theorem natural {A B : (algebraic n).Obj} (f : (algebraic n).Hom A B) :
    Labels.System.comp f (arrow B) = Labels.System.comp (arrow A) ((complete n).map f) :=
  (unit n).natural f

theorem complete_target (A : (algebraic n).Obj) :
    Diagram.Complete ((complete n).obj A).val.val :=
  ((complete n).obj A).property

theorem characterization (A : (algebraic n).Obj) :
    Diagram.Complete A.val ↔ Labels.System.Weak (arrow A) := by
  constructor
  · intro h
    exact (DwyerKan.inclusion_iff (n := n) (X := ⟨A,h⟩) (Y := (complete n).obj A)
      (arrow A)).mp ((unit n).weak A)
  intro h
  have t := CompleteComparison.agrees (iterated n) A
  apply t.mp
  exact (Prolong.Full.axis_transport ((categoryOf (iterated n)).map (arrow A))
    ((categoryOf (iterated n)).weak (arrow A) h)).mpr
      ((CompleteComparison.agrees _ _).mpr (complete_target A))

end DirectUnit
end
end WeakUnits.Theta.Positive.Rect.Algebra
