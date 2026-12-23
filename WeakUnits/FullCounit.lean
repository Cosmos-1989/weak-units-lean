module
public import WeakUnits.RectangleDegeneracies
public import WeakUnits.GlobularCounit
public import WeakUnits.TransferPositive

@[expose] public section

/-! # The full right Kan extension recovers every rectangular value -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Full

open Unital.Extension.Pin (unital_spine)
variable {Y Z : Pre (delta C)}

abbrev rows (Y : Pre (delta C)) := restrict (lattice C) Y
abbrev recover (Y : Pre (delta C)) := (index C).rightObj Y
abbrev sample (X : Pre (wreath C)) := X.pull (index C).toFun
abbrev εfull (Y : Pre (delta C)) : Transform (sample (recover Y)) Y := (index C).eval Y

structure Regular (Y : Pre (delta C)) : Prop where
  injective : InjectiveFibrant Y
  zero : Fixed.Globular (rows Y)
  spines : Segal (rows Y)

variable (k : Regular Y)
include k

theorem Regular.fibrant : Fibrant (rows Y) := (forms C).restrict_fibrant k.injective
theorem Regular.extended : InjectiveFibrant (recover Y) := (index C).right_fibrant k.injective

theorem Regular.counit (x) : HEquiv ((εfull Y).val x) := by
  have h : (Index.forgetRight (index C) Y).Weak :=
    fun t => HEquiv.of_iso ((exact_forms C).right_iso Y t).symm
  change HEquiv (((arrow (lattice C) ((index C).eval Y)).val x))
  rw [← (index C).forget_eval Y]
  exact (h _).comp (Fixed.recovered k.fibrant k.zero k.spines x)

theorem Regular.spinal (S : Support C) (W : Wide C) (R : Shape C) :
    (Boundary.closed W.step (recover Y)).Spinal R :=
  unital_spine (C := C) (P := Prolong.extended (rows Y))
    (Prolong.fibrant _ k.fibrant) ((exact_forms C).restore Y) S W k.extended
    (fun t => HEquiv.of_iso ((exact_forms C).right_iso Y t))
    (Fixed.spinal k.fibrant k.zero k.spines) R


end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
