module
public import WeakUnits.RepresentableAssembly
public import WeakUnits.StrictSegalRaise

@[expose] public section

/-! # Representable nerves and their lower restrictions are strict on every theta site -/

namespace WeakUnits.Theta.Strings.Representable
open Site Collapse.Wreath
open Pasting (Arrow)
noncomputable section
variable {C D : Cat} {S : Support C} {F : Fun C D} {X : Shape C} {Y : Shape D}
  {x y : C.Obj}

def identity (C : Cat) : Fun C C := ⟨id,fun v => v,fun _ => rfl,fun _ _ => rfl⟩

def Preserves (S : Support C) (F : Fun C D) :=
  ∀ y, StrictSegal S ((yo (C := D) y).pull F)

theorem slots (c : ConstantOn S) (h : Preserves S F) :
    Preserves (Support.wreathSystem S) F.slots :=
  fun Y => strict (Y := Y) (F := F) c fun j => h (Y.slot j)

theorem zero (F : Fun (theta 0) D) : Preserves (Support.thetaSystem 0) F :=
  fun _ => (PresentationByCategory.zero _).strict

theorem all (n : Nat) : Preserves (Support.thetaSystem n) (identity (theta n)) := by
  induction n with
  | zero => exact zero _
  | succ n ih => exact slots (theta_constant n) ih

theorem strict_yo {n : Nat} (Z : (theta n).Obj) :
    StrictSegal (Support.thetaSystem n) (yo (C := theta n) Z) := all n Z

theorem inclusion (n : Nat) :
    Preserves (Support.thetaSystem n) (Reduction.top n).i := by
  induction n with
  | zero => exact zero _
  | succ n ih => exact slots (theta_constant n) ih

def category {n : Nat} (Z : (theta n).Obj) :
    PresentationByCategory (yo (C := theta n) Z) :=
  .recognize _ (strict_yo Z)

def skeleton {n : Nat} (Z : (theta (n+1)).Obj) :
    PresentationByCategory ((yo (C := theta (n+1)) Z).pull (Reduction.top n).i) :=
  .recognize _ (inclusion n Z)

end
end WeakUnits.Theta.Strings.Representable
