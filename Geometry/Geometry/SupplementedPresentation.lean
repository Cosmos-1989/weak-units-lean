module
public import Geometry.PresheafFibrantObjects
public import WeakUnits.ChosenExtensions

@[expose] public section

/-! # Adding prescribed trivial cofibrations to a presentation without changing the model category -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PrescribedFillers
variable {I : Theta.Cat} {A B T : Full I} {J : Type} (P : Presented I)
    (D : J → SmallObject.Test I)
    (w : ∀ j, P.tested (transform (D j).inc))

def enlargedTests : P.theory.Key ⊕ J → SmallObject.Test I
  | .inl i => P.theory.test i
  | .inr j => D j

def supplemented (w : ∀ j, P.tested (transform (D j).inc)) : Presented I where
  models := P.models
  condition := P.condition
  agrees := P.agrees
  theory := {
    Key := P.theory.Key ⊕ J
    test := enlargedTests P D
    fibrant := P.theory.fibrant
    valid := by
      intro X k s
      cases s with
      | inl i => exact P.theory.valid k i
      | inr j => exact P.theory.local_trivial (D j).mono ((P.read_test _).mp (w j)) k
    criterion h e := P.theory.criterion h (fun i => e (.inl i)) }

include w in
theorem unchanged : (supplemented P D w).tested = P.tested := rfl

include w in
theorem same_model :
    WeakUnits.Geometry.Sites.Recognition.model (supplemented P D w) =
      WeakUnits.Geometry.Sites.Recognition.model P := rfl

abbrev resolve (w : ∀ j, P.tested (transform (D j).inc)) := (supplemented P D w).replacement
abbrev into (w : ∀ j, P.tested (transform (D j).inc)) := (supplemented P D w).unit

include w in
theorem fibrant_replacement (A : Full I) :
    letI := WeakUnits.Geometry.Sites.Recognition.model P
    IsFibrant ((resolve P D w).obj A) ∧ Cofibration ((into P D w).app A) ∧
      WeakEquivalence ((into P D w).app A) :=
  WeakUnits.Geometry.Sites.Recognition.replacement (supplemented P D w) A

include w in
theorem on_models (k : P.models A) :
    pointwise I ((into P D w).app A) :=
  (supplemented P D w).unit_weak k

include w in
theorem maps_into (k : P.models T) (A : Full I) :
    Small.Trivial (pre ((into P D w).app A) T) :=
  (supplemented P D w).universal A k

end PrescribedFillers
end
end WeakUnits.Geometry.Sites
