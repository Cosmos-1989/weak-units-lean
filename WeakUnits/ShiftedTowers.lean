module
public import WeakUnits.ShiftedRestrictions

@[expose] public section

/-! # Cutting out a tower of smaller width at a specified parallel boundary -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
structure Cut (f : Shift S T) (V : Tower v T n) where
  obj : Tower w S n
  iso : Compare f obj.system V.system

def cut (f : Shift S T) (V : Tower v T n) (b : d + n ≤ w) : Cut f V := by
  induction V generalizing B d with
  | last L =>
    exact ⟨.last (f.layer L),
      ⟨fun _ _ => id,fun _ _ => id,fun _ _ _ => rfl,fun _ _ _ => rfl,
        fun _ _ _ => rfl,fun _ _ _ => rfl⟩⟩
  | @step C e n T j L V ih =>
    have h : d < w := by omega
    let R := ih (f.next L) (by omega)
    exact ⟨.step h _ R.obj,R.iso.step h j⟩

def fibre (V : Tower v T n) (b : e+n ≤ v) (a : C) : Globular n :=
  ((atWall (T := T) a b).cut V (Nat.le_of_eq (Nat.zero_add n))).obj

def fibreIso (V : Tower v T n) (b : e+n ≤ v) (a : C) :
    Compare (atWall a b) (fibre V b a).system V.system :=
  ((atWall (T := T) a b).cut V (Nat.le_of_eq (Nat.zero_add n))).iso

theorem shift_layer (f : Shift S T) (V : Tower v T n) (b : d + n ≤ w) :
    (f.cut V b).obj.layer = f.layer V.layer := by
  cases V <;> rfl

theorem fibre_layer (V : Tower v T n) (b : e+n ≤ v) (a : C) :
    (fibre V b a).layer.X PUnit.unit = V.layer.X a := by
  cases V <;> rfl

end
end WeakUnits.Cells.Native.Shift
