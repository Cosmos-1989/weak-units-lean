module
public import WeakUnits.TranslationComponents

@[expose] public section

/-! # One-sided cancellation on endomorphism components detects weak units when a unit exists -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

open Pasting.Translation (Test)
open Labels.Arrays (WeakAt)
variable {x : A.X a} {p : U.layer.X (bd x x)}

open Pasting (HEquiv)
open Pasting.Translation (evaluate test_iff flip)
open Pasting.Coordinates (joint)

open Pasting (Homotopic)
open Labels (entry ClassOf)
open Labels.Arrays (left_value right_value)
variable {y : A.X a} (r : U.Recursive) (D : Binary h U a)

abbrev Idempotent (h : d < w) (p : U.layer.X (bd x x)) :=
  equivalent U (bd x x) (U.layer.op (high h x x x) p p) p

variable {e : U.layer.X (bd x x)} (k : WeakUnit D e)
include r k

/-- Once some unit exists, left cancellation on the endomorphism classes
suffices to test any idempotent. -/
theorem left_cancel (p : U.layer.X (bd x x)) :
    WeakUnit D p ↔ Idempotent (U := U) h p ∧
      Function.Injective (lambda D p x (theta n).pt).components := by
  refine ⟨fun v => ⟨v.idem,injective_of_equiv (v.left x _)⟩,?_⟩
  rintro ⟨l,g⟩
  apply (unit_class r D k p).2.mpr
  refine (classes r _ p e).mp ?_
  apply g
  have b := (unit_class r D k e).1.mp k
  exact ((lambda_class r D p p).trans ((classes r _ _ _).mpr l)).trans
    ((lambda_class r D p e).trans ((classes r _ _ _).mpr (b.2 x p))).symm

/-- The same argument works for right cancellation alone. -/
theorem right_cancel (p : U.layer.X (bd x x)) :
    WeakUnit D p ↔ Idempotent (U := U) h p ∧
      Function.Injective (rho D p x (theta n).pt).components := by
  refine ⟨fun v => ⟨v.idem,injective_of_equiv (v.right x _)⟩,?_⟩
  rintro ⟨l,g⟩
  apply (unit_class r D k p).2.mpr
  refine (classes r _ p e).mp ?_
  apply g
  have b := (unit_class r D k e).1.mp k
  exact ((rho_class r D p p).trans ((classes r _ _ _).mpr l)).trans
    ((rho_class r D p e).trans ((classes r _ _ _).mpr (b.1 x p))).symm

end
end WeakUnits.Cells.Native.Tower.Tensor
