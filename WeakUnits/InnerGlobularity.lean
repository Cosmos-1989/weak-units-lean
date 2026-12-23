module
public import WeakUnits.TransferOuterTests

@[expose] public section

/-! # Detecting homotopy constancy of the object row on rectangular indices -/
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


namespace InnerIndex
open Ran
variable {Y Z : Pre (delta D)} {B E : Pre (delta C)}
variable (F : Index V W)

open Pasting (StringDiagram)
variable (p : Transform (descend F B) Y)

theorem collapse_iff (B : Pre (delta C)) :
    Fixed.Globular (rows B) ↔ ∀ t, HEquiv ((lane B 0).act (C.last t)) := Iff.rfl

theorem all_weak {X : Pre C} (l : ∀ t, HEquiv (X.act (C.last t)))
    {x y} (f : C.hom x y) : HEquiv (X.act f) := by
  have e : (X.act (C.last y)).thenMap (X.act f) = X.act (C.last x) :=
    Map.ext fun z => (X.comp f (C.last y) z).trans
      (congrArg (fun g => (X.act (x := x) (y := C.pt) g).app z) (C.unique _))
  exact HEquiv.cancel_left (l y) ((congrArg HEquiv e).mpr (l x))

theorem action_iff {X Y : Pre C} (f : Transform X Y) (w : ∀ t, HEquiv (f.val t))
    {s t} (u : C.hom s t) : HEquiv (X.act u) ↔ HEquiv (Y.act u) := by
  have e : (X.act u).thenMap (f.val s) = (f.val t).thenMap (Y.act u) :=
    Map.ext (f.natural u)
  exact ⟨fun h => HEquiv.cancel_left (w _) ((congrArg HEquiv e).mp (h.comp (w _))),
    fun h => HEquiv.cancel_right (w _) ((congrArg HEquiv e).mpr ((w _).comp h))⟩

include p in
theorem globular (w : ∀ t, HEquiv (p.val t)) (h : Fixed.Globular (rows B)) :
    Fixed.Globular (rows Y) :=
  fun t => (action_iff (laneMap p 0) (fun _ => w _) (D.last t)).mp
    (all_weak (X := lane B 0) h (F.map (D.last t)))

variable {B : Pre (delta (theta n))} {Y : Pre (product (n+1))}

theorem reflect_globular (q : Transform (descend (rho n) B) Y)
    (w : ∀ t, HEquiv (q.val t)) (k : Outer.CompleteSegal (lane B 0))
    (h : Fixed.Globular (rows Y)) : Fixed.Globular (rows B) := by
  apply detect_constant k
  intro t
  have e : HEquiv ((lane B 0).act ((rho n).map ((product n).last t))) :=
    (action_iff (laneMap q 0) (fun _ => w _) ((product n).last t)).mpr (h t)
  have r {x y : (theta n).Obj} (f : (theta n).hom x y) (a : y = (theta n).pt)
      (l : HEquiv ((lane B 0).act f)) : HEquiv ((lane B 0).act ((theta n).last x)) := by
    subst y
    rwa [(theta n).unique f] at l
  exact r _ (rho_terminal n) e

end InnerIndex

end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
