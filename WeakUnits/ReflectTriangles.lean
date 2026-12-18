module
public import WeakUnits.CompleteSlice
public import WeakUnits.GeneratedPresheaves

@[expose] public section

/-! # Reflecting finite inverse data along a monomorphism -/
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

open SmallObject
open Entire.Generated (Hit Request)

theorem reflect_still (m : Mono p) {u : (arr X).obj 1} (h : Still (edgeBase B) ((arrows p).app u)) :
    Still (edgeBase A) u := by
  have w := still_ends h 0
  have l := Pasting.Arc.natural (arrows p) u 0
  rw [← l] at w
  refine ⟨(edgeBase A).app (atEnd u 0),Boundary.Pair.ext ?_ ?_⟩
  · apply m (pt C) 1
    exact (left p u).symm.trans (w.1.trans
      ((congrArg (fun t => (ob Y).constant t 1) (left p _)).trans
        ((objects p).natural _ _).symm))
  apply m (pt C) 1
  exact (right p u).symm.trans (w.2.trans
    ((congrArg (fun t => (ob Y).constant t 1) (right p _)).trans
      ((objects p).natural _ _).symm))

structure Evidence (A : Boundary (restrict W.step X) Z) (f g : (arr X).obj 0)
    (t : (tri X).obj 0) (u : (arr X).obj 1) : Prop where
  fst : (legMap X .fst).app t = f
  snd : (legMap X .snd).app t = g
  start : atEnd u 0 = (legMap X .out).app t
  finish : atEnd u 1 = (one X).app ((dom X).app f)
  still : Still (edgeBase A) u

theorem evidence (h : Cancels A f g) (k : KanFibration (edgeBase A)) :
    ∃ t u, Evidence A f g t u := by
  obtain ⟨v,⟨t,l,r,w⟩,z⟩ := h
  obtain ⟨u,e,b,a⟩ := Rel.compress k z
  exact ⟨t,u,l,r,e.trans w.symm,b,a⟩

theorem reflect_cancels (m : Mono p) {t : (tri X).obj 0} {u : (arr X).obj 1}
    (w : Evidence B ((arrows p).app f) ((arrows p).app g) ((p.val _).app t) ((arrows p).app u)) :
    Cancels A f g := by
  refine ⟨(legMap X .out).app t,⟨t,
      m _ _ ((p.natural _ _).trans w.fst),m _ _ ((p.natural _ _).trans w.snd),rfl⟩,
    Rel.step (reflect_still p m w.still) (m _ _ ?_) (m _ _ ?_)⟩
  · exact (Pasting.Arc.natural (arrows p) u 0).trans (w.start.trans (p.natural _ _).symm)
  exact (Pasting.Arc.natural (arrows p) u 1).trans (w.finish.trans
    ((congrArg (one Y).app (left p f)).trans (p.natural _ _).symm))

theorem reflect_ends (m : Mono p)
    (h : (cod Y).app ((arrows p).app f) = (dom Y).app ((arrows p).app g)) :
    (cod X).app f = (dom X).app g :=
  m _ _ ((right p _).symm.trans (h.trans (left p _)))
end Transport
end
end Outer

end Positive
end WeakUnits.Theta
