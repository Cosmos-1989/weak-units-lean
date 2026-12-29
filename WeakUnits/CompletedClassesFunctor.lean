module
public import WeakUnits.CompletionObjectClasses

@[expose] public section

/-! # Naturality of the bijection between object classes and completed components -/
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

def equivalence (A : (algebraic n).Obj) : Setoid (Obj A.val) where
  r := Equivalent A.val
  iseqv :=
    { refl := fun a => (class_iff A a a).mpr rfl
      symm := fun h => (class_iff A _ _).mpr ((class_iff A _ _).mp h).symm
      trans := fun h k => (class_iff A _ _).mpr
        (((class_iff A _ _).mp h).trans ((class_iff A _ _).mp k)) }

abbrev Classes (A : (algebraic n).Obj) := Quotient (equivalence A)

def identify (A : (algebraic n).Obj) : Classes A → (objects (target A)).components :=
  Quotient.lift (objectClass A) (fun _ _ => (class_iff A _ _).mp)

theorem bijective (A : (algebraic n).Obj) :
    Function.Injective (identify A) ∧ Function.Surjective (identify A) := by
  constructor
  · intro x y
    exact Quotient.inductionOn₂ x y fun a b h => Quotient.sound ((class_iff A a b).mpr h)
  intro y
  obtain ⟨x,e⟩ := class_surjective A y
  exact ⟨Quotient.mk _ x,e⟩

variable {A B : (algebraic n).Obj} (f : (algebraic n).Hom A B)

def classesMap : Classes A → Classes B :=
  Quotient.lift (fun a => Quotient.mk (equivalence B) (onObj f a))
    (fun _ _ h => Quotient.sound ((Diagram.induced f 0).related h))

theorem classes_natural (x : Classes A) :
    identify B (classesMap f x) =
      (Pasting.Map.components ((complete n).map f).base) (identify A x) := by
  refine Quotient.inductionOn x ?_
  intro a
  exact congrArg (objects (target B)).cls
    (congrArg (fun g => onObj g a) (natural f))

theorem onto_iff : Diagram.Essential f ↔ Function.Surjective (classesMap f) := by
  constructor
  · intro h z
    refine Quotient.inductionOn z ?_
    intro b
    obtain ⟨a,e⟩ := h b
    exact ⟨Quotient.mk _ a,Quotient.sound e⟩
  intro h b
  obtain ⟨x,e⟩ := h (Quotient.mk _ b)
  revert e
  exact Quotient.inductionOn x fun a l => ⟨a,Quotient.exact l⟩

end DirectUnit
end
end WeakUnits.Theta.Positive.Rect.Algebra
