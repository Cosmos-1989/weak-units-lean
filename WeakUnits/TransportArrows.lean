module
public import WeakUnits.HomsSegal
public import WeakUnits.FibreDeformation

@[expose] public section

/-! # Invariance of inverse triangles under a map of Segal diagrams -/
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

namespace Transport
variable {Y : Pre (wreath C)} {R : Simp} {B : Boundary (restrict W.step Y) R}
    (p : Transform X Y)
    {f g : (arr X).obj 0}

abbrev arrows := p.val (susp C.pt)
abbrev objects := p.val (pt C)

theorem left (t : (arr X).obj n) :
    (dom Y).app ((arrows p).app t) = (objects p).app ((dom X).app t) :=
  (p.natural _ _).symm

theorem right (t : (arr X).obj n) :
    (cod Y).app ((arrows p).app t) = (objects p).app ((cod X).app t) :=
  (p.natural _ _).symm

theorem same (B : Boundary (restrict W.step Y) R) (h : Same A f g) :
    Same B ((arrows p).app f) ((arrows p).app g) := by
  apply Pasting.Arc.send (arrows p) h
  intro u v
  have t := still_ends v 0
  let q := (arrows p).app (atEnd u 0)
  refine ⟨(edgeBase B).app q,Boundary.Pair.ext ?_ ?_⟩
  · exact (left p u).trans ((congrArg (objects p).app t.1).trans
      (((objects p).natural _ _).trans
        (congrArg (fun x => (ob Y).constant x 1) (left p _).symm)))
  exact (right p u).trans ((congrArg (objects p).app t.2).trans
    (((objects p).natural _ _).trans
      (congrArg (fun x => (ob Y).constant x 1) (right p _).symm)))

theorem cancels (B : Boundary (restrict W.step Y) R) (h : Cancels A f g) :
    Cancels B ((arrows p).app f) ((arrows p).app g) := by
  obtain ⟨t,u,w⟩ := h
  exact ⟨_,u.map (p.level _),(same p B w).trans (Rel.of_eq
    ((p.natural _ _).trans (congrArg (one Y).app (left p f).symm)))⟩

theorem invertible (B : Boundary (restrict W.step Y) R) (k : Invertible A f) :
    Invertible B ((arrows p).app f) := by
  obtain ⟨g,h⟩ := k
  exact ⟨(arrows p).app g,
    (right p _).trans ((congrArg (objects p).app h.forward).trans (left p _).symm),
    (right p _).trans ((congrArg (objects p).app h.backward).trans (left p _).symm),
    cancels p B h.left,cancels p B h.right⟩
end Transport
end
end Outer

end Positive
end WeakUnits.Theta
