module
public import WeakUnits.OuterJoin

@[expose] public section

/-! # Independent movement of the two entries of a Segal spine -/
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

variable {f g h j r s : (arr X).obj 0} {a b c : (ob X).obj 0}

theorem move_pair {u v : (arr X).obj 1} (w : (cod X).app u = (dom X).app v)
    (a : Still (edgeBase A) u) (b : Still (edgeBase A) v)
    (h : (cod X).app (atEnd u 0) = (dom X).app (atEnd v 0))
    (k : (cod X).app (atEnd u 1) = (dom X).app (atEnd v 1)) :
    Rel (extremities A) (join A h) (join A k) := by
  refine Rel.step (u := join A w) ?_ (chain_ext A rfl rfl) (chain_ext A rfl rfl)
  exact ⟨(extremities A).app (join A h),
    Boundary.Pair.ext (still_ends a 0).1 (still_ends b 0).2⟩

theorem still_const (p : Map K Z) (x : K.obj 0) : Still p (K.constant x 1) :=
  ⟨_,p.natural _ x⟩

theorem move_first (l : Same A f g) (e : (cod X).app f = (dom X).app h)
    (d : (cod X).app g = (dom X).app h) :
    Rel (extremities A) (join A e) (join A d) := by
  induction l with
  | step z =>
    obtain ⟨u,rfl,rfl,t⟩ := z
    have b : (cod X).app u = (dom X).app ((arr X).constant h 1) :=
      (still_ends t 0).2.trans ((congrArg (fun y => (ob X).constant y 1) e).trans
        ((dom X).natural (Arrow.drop 1) h).symm)
    have l i := congrArg (dom X).app (Pasting.Arc.constant h i)
    refine Rel.trans (Rel.of_eq ?_)
      ((move_pair b t (still_const _ h) (e.trans (l 0).symm) (d.trans (l 1).symm)).trans
        (Rel.of_eq ?_))
    · exact chain_ext A rfl (Pasting.Arc.constant h 0).symm
    · exact chain_ext A rfl (Pasting.Arc.constant h 1)
  | rev _ ih => exact (ih d e).symm
  | concat p _ ih jh =>
    have m := (same_ends p).2.symm.trans e
    exact (ih e m).trans (jh m d)

theorem move_second (l : Same A f g) (e : (cod X).app h = (dom X).app f)
    (d : (cod X).app h = (dom X).app g) :
    Rel (extremities A) (join A e) (join A d) := by
  induction l with
  | step z =>
    obtain ⟨u,rfl,rfl,t⟩ := z
    have b : (cod X).app ((arr X).constant h 1) = (dom X).app u :=
      ((cod X).natural (Arrow.drop 1) h).trans ((congrArg (fun y => (ob X).constant y 1) e).trans
        (still_ends t 0).1.symm)
    have l i := congrArg (cod X).app (Pasting.Arc.constant h i)
    refine Rel.trans (Rel.of_eq ?_)
      ((move_pair b (still_const _ h) t ((l 0).trans e) ((l 1).trans d)).trans
        (Rel.of_eq ?_))
    · exact chain_ext A (Pasting.Arc.constant h 0).symm rfl
    · exact chain_ext A (Pasting.Arc.constant h 1) rfl
  | rev _ ih => exact (ih d e).symm
  | concat p _ ih jh =>
    have m := e.trans (same_ends p).1
    exact (ih e m).trans (jh m d)

end
end Outer

end Positive
end WeakUnits.Theta
