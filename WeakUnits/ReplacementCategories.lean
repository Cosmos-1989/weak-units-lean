module
public import WeakUnits.ReplacementComposition
public import WeakUnits.GlobularInverses

@[expose] public section

/-! # The category of all labelled replacements retracts onto the strict source -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

namespace Replacement
open Parameters (Maps const compose)
open Pasting.Fork (first last)
variable {X : Replacement A} {Y : Replacement B} {Z : Replacement D}
open Ordinary (Relative RelFun Change Zigzag DiagramInverses)

abbrev Objects (n : Nat) := Σ A : Model n, Replacement A

def category (n m : Nat) : Relative.{1,0} where
  Obj := Objects n
  Hom X Y := (hom X.2 Y.2).obj m
  one X := one X.2 m
  mul := mul
  left := left
  right := right
  assoc := assoc
  weak f := (Arrow.read f.fst).DK

def down (n m : Nat) : RelFun (category n m) (source n) where
  obj X := X.1
  map f := f.fst
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def includeModel (n m : Nat) : RelFun (source n) (category n m) where
  obj A := ⟨A,canonical A⟩
  map f := ⟨f,const _ (Arrow.send f),rfl⟩
  one A := Pasting.Fork.Pair.ext rfl (congrArg (const (simplex m)) (Arrow.identity A))
  mul f g := Pasting.Fork.Pair.ext rfl (congrArg (const (simplex m)) (Arrow.compose f g))
  weak _ h := h

theorem section_eq (n m : Nat) : (includeModel n m).follow (down n m) = .identity _ := rfl

def inclusion (X : Replacement A) (m : Nat) : (hom (canonical A) X).obj m :=
  ⟨Arrow.id A,const _ X.inc,congrArg
    (fun q => const (simplex m) (Transform.thenMap q X.inc)) (Arrow.identity A)⟩

def toModel (n m : Nat) :
    Change ((down n m).follow (includeModel n m)) (.identity _) where
  val X := inclusion X.2 m
  weak X := identities n X.1
  natural f := Pasting.Fork.Pair.ext
    (((source n).right f.fst).trans ((source n).left f.fst).symm) f.meet

theorem inverse (n m : Nat) : DiagramInverses (down n m) (includeModel n m) :=
  ⟨fun _ u => (Zigzag.rev (.step (toModel n m))).pre u,.refl _⟩

end Replacement
end
end WeakUnits.Cells.Native.Globular
