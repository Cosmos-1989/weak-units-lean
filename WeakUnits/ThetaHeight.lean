module
public import WeakUnits.StrictLocal
public import WeakUnits.ThetaCollapseDrop
public import WeakUnits.CoreReduction

@[expose] public section

/-! # Recognizing lower-dimensional shapes in the wreath description -/
namespace WeakUnits.Theta
open Collapse Pasting

def Height.slots {C : Cat} {S : Support C} (d : Height S) :
    Height (Support.wreathSystem S) where
  low x := ∀ i, d.low (Shape.slot x i)
  active := by
    intro x y f u l j
    obtain ⟨i,h⟩ := Support.Ordinal.onto u.1 j
    exact d.active (u.2 i j h) (l i)
  inert := by
    intro x y f u l i
    obtain ⟨j,h⟩ := Support.Ordinal.covers u.1 i
    exact d.inert (u.2 i j h) (l j)

noncomputable def height : (n : Nat) → Height (Support.thetaSystem n)
  | 0 => ⟨fun _ => False,fun _ h => h,fun _ h => h⟩
  | n+1 => (height n).slots

namespace Reduction

theorem low_obj (n : Nat) (y : (theta n).Obj) :
    (height (n+1)).low ((top n).i.obj y) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih => exact fun i => ih (Shape.slot y i)

theorem low_iff (n : Nat) (x : (theta (n+1)).Obj) :
    (height (n+1)).low x ↔ ∃ y, (top n).i.obj y = x := by
  refine ⟨?_,by rintro ⟨y,rfl⟩; exact low_obj n y⟩
  induction n with
  | zero =>
    intro h
    change Shape (theta 0) at x
    rcases x with ⟨m,v⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_not_pos (fun a => h ⟨0,a⟩)
    refine ⟨(),?_⟩
    apply congrArg (Shape.mk 0)
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    intro h
    change Shape (theta (n+1)) at x
    rcases x with ⟨m,v⟩
    have all (i : Fin m) := ih (v i) (h i)
    refine ⟨(⟨m,fun i => (all i).choose⟩ : Shape (theta n)),?_⟩
    apply congrArg (Shape.mk m)
    exact funext fun i => (all i).choose_spec

theorem projection_split (n : Nat) (x : (theta (n+1)).Obj) :
    Split (C := theta (n+1)) ((top n).projection x) := by
  induction n with
  | zero =>
    let g := Classical.choice ((thetaClosed 1).connected (theta 1).pt x)
    exact ⟨g,(theta 1).unique _ |>.trans ((theta 1).unique ((theta 1).unit (theta 1).pt)).symm⟩
  | succ n ih =>
    change Shape (theta (n+1)) at x
    let p : Hom x ((top (n+1)).i.obj ((top (n+1)).r.obj x)) := (top (n+1)).projection x
    let b (j i : Fin x.len) (u : Cross (Arrow.ident _) j i) :
        (theta (n+1)).hom ((top n).i.obj ((top n).r.obj (x.slot j))) (x.slot i) :=
      (cross_id u) ▸ (ih (x.slot j)).choose
    refine ⟨_,Wreath.liftSec (p := p) (u := Arrow.ident _) rfl b ?_⟩
    intro i j h
    obtain rfl := cross_id (i := i) (j := j) h
    exact (ih (x.slot i)).choose_spec

end Reduction
end WeakUnits.Theta
