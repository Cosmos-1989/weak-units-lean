module
public import WeakUnits.ShiftedMarkings
public import WeakUnits.MarkedStrictFunctors

@[expose] public section

/-! # The realized hom of a tower is the realization of a standalone globular model -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
open Recognition (Covers recognize Recognized)
open Labels.Joint (individual Dense)
open Tower
variable (f : Shift S T) {V : Tower v T n} (b : d+n ≤ w) (r : V.Recursive) (a : B)

def into (r : V.Recursive) : Marking.Hom ((f.cut V b).obj.marks a) (V.marks (f.wall a)) :=
  ⟨(f.cut V b).iso.forward a,fun i t => (marks f b r a i t).mp⟩

def back (r : V.Recursive) : Marking.Hom (V.marks (f.wall a)) ((f.cut V b).obj.marks a) where
  map := (f.cut V b).iso.reverse a
  keep := by
    intro i t u
    apply (marks f b r a i _).mpr
    erw [(f.cut V b).iso.right]
    exact u

theorem into_back (r : V.Recursive) :
    (into f b a r).seq (back f b a r) = Marking.Hom.unit ((f.cut V b).obj.marks a) :=
  Marking.Hom.ext ((f.cut V b).iso.forward_reverse a)

theorem back_into (r : V.Recursive) :
    (back f b a r).seq (into f b a r) = Marking.Hom.unit (V.marks (f.wall a)) :=
  Marking.Hom.ext ((f.cut V b).iso.reverse_forward a)

def model (V : Tower v T n) (r : V.Recursive) (z : e+n ≤ v) (l : C) : Globular.Model n :=
  ⟨fibre V z l,recursive (atWall l z) (Nat.le_of_eq (Nat.zero_add n)) r⟩

variable (z : e+n ≤ v) (l : C)
open Realization (send send_comp send_unit)

def compare (r : V.Recursive) : Transform ((model V r z l).val.real PUnit.unit) (V.real l) :=
  send (into (atWall l z) (Nat.le_of_eq (Nat.zero_add n)) PUnit.unit r)

def uncompare (r : V.Recursive) : Transform (V.real l) ((model V r z l).val.real PUnit.unit) :=
  send (back (atWall l z) (Nat.le_of_eq (Nat.zero_add n)) PUnit.unit r)

theorem compare_uncompare (r : V.Recursive) :
    (compare z l r).thenMap (uncompare z l r) = Transform.id ((model V r z l).val.real PUnit.unit) := by
  unfold compare uncompare
  erw [← send_comp,into_back,send_unit]
  rfl

theorem uncompare_compare (r : V.Recursive) :
    (uncompare z l r).thenMap (compare z l r) = Transform.id (V.real l) := by
  unfold compare uncompare
  erw [← send_comp,back_into,send_unit]
  rfl

end
end WeakUnits.Cells.Native.Shift
