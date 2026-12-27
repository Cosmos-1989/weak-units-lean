module
public import WeakUnits.SlotTransformations

@[expose] public section

/-! # Replacing each top position by an interval in the next dimension -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Thicken
open Collapse.Wreath

def raise : (n : Nat) → Theta.Fun (theta n) (theta (n+1))
  | 0 => ⟨fun _ => (Disks.start 0).high,fun _ => (theta 1).unit _,
      fun _ => rfl,fun _ _ => ((theta 1).left _).symm⟩
  | n+1 => (raise n).slots

def front (i : Bool) : (n : Nat) → Direction (Reduction.top n).i (raise n)
  | 0 => ⟨fun _ => (Disks.start 0).faces.face i,fun _ =>
      ((theta 1).left _).trans ((theta 1).right _).symm⟩
  | n+1 => (front i n).slots

def shrink : (n : Nat) → Direction (raise n) (Reduction.top n).i
  | 0 => ⟨fun _ => (Disks.start 0).down,fun _ =>
      ((theta 1).left _).trans ((theta 1).right _).symm⟩
  | n+1 => (shrink n).slots

theorem split (i) (n) (x : (theta n).Obj) :
    (theta (n+1)).mul ((front i n).val x) ((shrink n).val x) =
      (theta (n+1)).unit ((Reduction.top n).i.obj x) := by
  induction n with
  | zero => exact (Disks.start 0).split i
  | succ n ih => exact Direction.split (front i n) (shrink n) x (fun j => ih (Shape.slot x j))

theorem low_faces (n) (x : (theta n).Obj) (l : (height n).low x) :
    (front false n).val x = (front true n).val x := by
  induction n with
  | zero => exact False.elim l
  | succ n ih =>
    exact Direction.equal (front false n) (front true n) x
      (fun j => ih (Shape.slot x j) (l j))

theorem positive (n) {x y} (f : (theta n).hom x y) (u : (site n).has f) :
    (site (n+1)).has ((raise n).map f) := by
  induction n with
  | zero => exact (site 1).unit _
  | succ n ih => exact ⟨u.1,fun i j a => ih (Hom.inner f i j a) (u.2 i j a)⟩

theorem embedded (i) (n) (x : (theta n).Obj) :
    (site (n+1)).has ((front i n).val x) := by
  induction n with
  | zero => exact inert_mem _ _ ((Disks.start 0).faces.embedded i)
  | succ n ih =>
    refine ⟨Increasing.ident _,?_⟩
    intro a b h
    obtain rfl := cross_id (i := a) (j := b) h
    exact ih (Shape.slot x a)

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
