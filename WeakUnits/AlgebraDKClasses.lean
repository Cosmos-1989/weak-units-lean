module
public import WeakUnits.CompletedClassesFunctor

@[expose] public section

/-! # Full faithfulness and the bijection criterion on object classes -/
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

open Diagram (Equivalent onObj)

variable {A B : (algebraic n).Obj} (f : (algebraic n).Hom A B)

theorem values_iff (h : Diagram.FullyFaithful f) :
    ∀ a b, Equivalent A.val a b ↔ Equivalent B.val (onObj f a) (onObj f b) :=
  Rows.Mor.Weak.related_iff
    (Rows.Mor.Weak.of_edges (f := Diagram.induced f 0)
      ((Rows.algebra_iff _ _).mp (A.property 0)).1
      ((Rows.algebra_iff _ _).mp (B.property 0)).1 h)

theorem injective (h : Diagram.FullyFaithful f) : Function.Injective (classesMap f) := by
  intro x y
  exact Quotient.inductionOn₂ x y fun a b e =>
    Quotient.sound ((values_iff f h a b).mpr (Quotient.exact e))

theorem dk_iff : Diagram.DK f ↔ Diagram.FullyFaithful f ∧
    Function.Injective (classesMap f) ∧ Function.Surjective (classesMap f) :=
  ⟨fun h => ⟨h.2,injective f h.2,(onto_iff f).mp h.1⟩,
    fun h => ⟨(onto_iff f).mpr h.2.2,h.1⟩⟩

theorem classes_id (A : (algebraic n).Obj) :
    classesMap ((algebraic n).one A) = id :=
  funext fun x => Quotient.inductionOn x fun _ => rfl

theorem classes_comp {D : (algebraic n).Obj} (g : (algebraic n).Hom B D) :
    classesMap ((algebraic n).mul f g) = classesMap g ∘ classesMap f :=
  funext fun x => Quotient.inductionOn x fun _ => rfl

end DirectUnit
end
end WeakUnits.Theta.Positive.Rect.Algebra
