module
public import WeakUnits.EnrichmentMultiplication

@[expose] public section

/-! # The initial boundary signature has exactly the composable pairs of hom objects -/
namespace WeakUnits.Cells.Native.Enrichment
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (base binary first second pair)
open Tower.Tensor (merge project project_merge merge_project)
noncomputable section
variable {n : Nat} {X Y Z M : Model n} {t u : (theta n).Obj}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
abbrev front (O : Type) (n : Nat) := objects O (n+1)
abbrev Wall (O : Type) (n : Nat) := (front O n).Ends
abbrev bounds (n : Nat) (x y : O) : Wall O n := ⟨PUnit.unit,x,y⟩
abbrev hom (H : O → O → Model n) (a : Wall O n) := H a.src a.tgt

variable {a b c : Wall O n} {i : Fin (n+1)}

theorem middle (p : (front O n).next.P i a b c) : a.tgt = b.src := by
  cases p with
  | low q => exact False.elim q
  | top => rfl

theorem destination (p : (front O n).next.P i a b c) : c = bounds n a.src b.tgt := by
  cases p with
  | low q => exact False.elim q
  | top => rfl

theorem direction (p : (front O n).next.P i a b c) : i.val = 0 := by
  cases p with
  | low q => exact False.elim q
  | top h => exact h

def operation (p : (front O n).next.P i a b c) (u : At (hom H a) t) (v : At (hom H b) t) :
    At (hom H c) t :=
  Eq.mpr (congrArg (fun w => At (hom H w) t) (destination p))
    (times D (x := a.src) (y := a.tgt) (z := b.tgt) u
      (Eq.mpr (congrArg (fun y => At (H y b.tgt) t) (middle p)) v))

theorem eval {i : Fin (n+1)} (hi : i.val = 0) (u : At (H x y) t) (v : At (H y z) t) :
    operation D (i := i) (a := bounds n x y) (b := bounds n y z) (c := bounds n x z)
      (Layer.Join.top (A := front O n) (a := PUnit.unit) hi x y z) u v = times D u v := rfl

end
end WeakUnits.Cells.Native.Enrichment
