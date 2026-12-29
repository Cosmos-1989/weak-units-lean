module
public import WeakUnits.TreeMonomorphisms

@[expose] public section

/-! # Local equivalences detected before coherent injective replacement -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Positive.Theory
open Entire
variable {M : Pre C → Prop} (P : Theory M)

abbrev generators := Fill.tests P.test

theorem raw_criterion (a : Transform X Y) :
    Local M a ↔ Pointwise (SmallObject.map P.generators a) := by
  let u (Z : Pre C) := transform (Ran.eta (whole (Fill.raw P.test Z)))
  have h (Z : Pre C) : Pointwise (u Z) := Ran.unit_id _
  have e : (u X).thenMap (P.map a) = (SmallObject.map P.generators a).thenMap (u Y) :=
    congrArg transform (Ran.unit_natural (Ran.identical _)
      (asMor (SmallObject.map P.generators a)))
  rw [P.detects]
  have d (x : C.Obj) := congrArg (fun z => Transform.val z x) e
  constructor
  · intro k x
    apply HEquiv.cancel_right (h Y x)
    exact Eq.mp (congrArg HEquiv (d x)) ((h X x).comp (k x))
  intro k x
  apply HEquiv.cancel_left (h X x)
  exact Eq.mpr (congrArg HEquiv (d x)) ((k x).comp (h Y x))

end Positive.Theory

end
end WeakUnits.Theta
