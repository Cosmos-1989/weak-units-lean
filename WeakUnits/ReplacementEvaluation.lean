module
public import WeakUnits.ReplacementCategories

@[expose] public section

/-! # The degreewise comparison on labels, mapping complexes and weak arrows -/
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

theorem detects (u : (hom X Y).obj m) (t : (simplex m).obj 0) :
    Pointwise (Parameters.atVertex t u.snd) ↔ (Arrow.read u.fst).DK := by
  rw [← Arrow.criterion u.fst]
  constructor
  · intro w x
    apply HEquiv.cancel_right (Y.weak x)
    rw [show ((Arrow.send u.fst).val x).thenMap (Y.inc.val x) = _
      from congrArg (fun p => Transform.val p x) (point u t)]
    exact (X.weak x).comp (w x)
  intro w x
  apply HEquiv.cancel_left (X.weak x)
  rw [← show _ = (X.inc.val x).thenMap ((Parameters.atVertex t u.snd).val x)
    from congrArg (fun p => Transform.val p x) (point u t)]
  exact (w x).comp (Y.weak x)

def frames (n m : Nat) := Parameters.family (truncated n).contains (simplex m)

def evaluate (n m : Nat) : RelFun (category n m) (frames n m) where
  obj X := ⟨X.2.obj,X.2.truncated_obj⟩
  map f := f.snd
  one _ := rfl
  mul _ _ := rfl
  weak u h t := (detects u t).mpr h

theorem reflects_weak (n m : Nat) {a b : (category n m).Obj} (f : (category n m).Hom a b) :
    (frames n m).weak ((evaluate n m).map f) ↔ (category n m).weak f :=
  ⟨fun w => (detects f (Pasting.Arrow.pick 0)).mp (w (Pasting.Arrow.pick 0)),
    (evaluate n m).weak f⟩

def compare (n m : Nat) : Change (((down n m).follow (realization n)).follow
    (Parameters.enter (truncated n).contains (simplex m))) (evaluate n m) where
  val X := const _ X.2.inc
  weak X _ := X.2.weak
  natural f := f.meet

theorem exact_section (n m : Nat) :
    (includeModel n m).follow (evaluate n m) =
      (realization n).follow (Parameters.enter (truncated n).contains (simplex m)) := rfl

end Replacement
end
end WeakUnits.Cells.Native.Globular
