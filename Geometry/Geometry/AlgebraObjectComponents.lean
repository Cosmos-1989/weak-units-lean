module
public import Geometry.AlgebraDKMapping
public import Geometry.SmallZeroType
public import WeakUnits.AlgebraDKClasses

@[expose] public section

/-! # Object classes are naturally the Mathlib components of the completed object space -/
namespace WeakUnits.Geometry.KanQuillen.Sections
open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect.Algebra.DwyerKan (algebraic)
open Theta.Positive.Rect.Algebra.DirectUnit (target Classes identify bijective classesMap)
open Theta.Positive.Rect.Algebra.Diagram (objects)
variable {n : ℕ} {A B : (algebraic n).Obj}

open Theta.Positive.Rect.Algebra

def completedClasses (A : (algebraic n).Obj) :
    Classes A ≃ SSet.π₀ (diagram (objects (target A))) :=
  (Equiv.ofBijective (identify A) (bijective A)).trans (Small.components (diagram (objects (target A))))

theorem classes_at_object (x : Diagram.Obj A.val) :
    completedClasses A (Quotient.mk _ x) =
      SSet.π₀.mk (X := diagram (objects (target A))) (Diagram.onObj (DirectUnit.arrow A) x) := rfl

theorem components_square (f : (algebraic n).Hom A B) (a : Classes A) :
    completedClasses B (classesMap f a) =
      SSet.mapπ₀ (arrow ((DirectUnit.complete n).map f).base) (completedClasses A a) := by
  refine Quotient.inductionOn a ?_
  intro x
  exact congrArg (fun y => SSet.π₀.mk (X := diagram (objects (target B))) y)
    (congrArg (fun g => Diagram.onObj g x) (DirectUnit.natural f))

theorem dk_classes (f : (algebraic n).Hom A B) :
    Diagram.DK f ↔ Diagram.FullyFaithful f ∧ Function.Bijective (classesMap f) :=
  DirectUnit.dk_iff f

end
end WeakUnits.Geometry.KanQuillen.Sections
