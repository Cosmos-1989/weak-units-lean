module
public import WeakUnits.DirectCompletionLocalization

@[expose] public section

/-! # The components of the completion are precisely the classes of equivalent objects -/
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

open Diagram (Equivalent onObj objects Obj)

abbrev target (A : (algebraic n).Obj) := ((complete n).obj A).val.val

theorem all_values (A : (algebraic n).Obj) :
    (Diagram.induced (arrow A) 0).Weak :=
  Rows.Mor.Weak.of_edges (f := Diagram.induced (arrow A) 0)
    ((Rows.algebra_iff _ _).mp (A.property 0)).1
    ((Rows.algebra_iff _ _).mp (((complete n).obj A).val.property 0)).1 (fully_faithful A)

theorem target_classes (A : (algebraic n).Obj) (a b : Obj (target A)) :
    Equivalent (target A) a b ↔
      (objects (target A)).cls a = (objects (target A)).cls b :=
  let d := ((associated n).obj A).property
  DwyerKan.related_iff (DwyerKan.result d) (DwyerKan.complete d) a b

def objectClass (A : (algebraic n).Obj) (a : Obj A.val) :=
  (objects (target A)).cls (onObj (arrow A) a)

theorem class_iff (A : (algebraic n).Obj) (a b : Obj A.val) :
    Equivalent A.val a b ↔ objectClass A a = objectClass A b :=
  (Rows.Mor.Weak.related_iff (all_values A) a b).trans (target_classes A _ _)

theorem class_surjective (A : (algebraic n).Obj) : Function.Surjective (objectClass A) := by
  intro x
  obtain ⟨b,rfl⟩ := (objects (target A)).quotient_onto 0 x
  obtain ⟨a,h⟩ := essentially_surjective A b
  exact ⟨a,((target_classes A _ _).mp h).trans ((objects (target A)).quotient_zero _).symm⟩

theorem equivalent_iff (A : (algebraic n).Obj) (h : Diagram.Complete A.val) (a b : Obj A.val) :
    Equivalent A.val a b ↔ (objects A.val).cls a = (objects A.val).cls b := by
  rw [class_iff]
  exact ⟨fun e => ((characterization A).mp h).1.one e,
    fun e => congrArg (Pasting.Map.components (arrow A).base) e⟩

end DirectUnit
end
end WeakUnits.Theta.Positive.Rect.Algebra
