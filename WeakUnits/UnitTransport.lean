module
public import WeakUnits.TransportArrows

@[expose] public section

/-! # A map respects the relative unit test on every suspended object -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

variable {Y : Pre (wreath C)} {R : Simp} {B : Boundary (restrict W.step Y) R}

theorem Transport.unitAt (p : Transform X Y) {a : (ob X).obj 0} {b : (ob Y).obj 0}
    {s : (arr X).obj 0} {t : (arr Y).obj 0}
    (h : (objects p).app a = b) (e : Same B ((arrows p).app s) t)
    (q : Same A s ((one X).app a)) : Same B t ((one Y).app b) :=
  e.symm.trans ((same p B q).trans (.of_eq ((p.natural _ _).trans (congrArg (one Y).app h))))
end
end Outer

end Positive
end WeakUnits.Theta
