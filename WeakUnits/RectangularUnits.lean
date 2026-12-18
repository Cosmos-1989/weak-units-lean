module
public import WeakUnits.TriangleComparison

@[expose] public section

/-! # Weak units expressed using the three restrictions of a rectangular two-simplex -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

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

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

open Pasting.Translation (hold Faces hold_apply)
variable (k : KanRows R) (g : Segal R)

abbrev Candidate (B : Objects R (discrete I)) :=
  ∀ u, ((band B C.pt u u).toSimp).obj 0
variable (e : Candidate B)

def pushUnit (a : Obj (rectified R)) : (Room (rectified R) C.pt a a).obj 0 :=
  (toRoom B a a C.pt).app (e (name B a))

def atUnit (u : I) (r : C.Obj) : (R.obj (1,r)).obj 0 :=
  ((rowAt R 1).act (C.last r)).app (e u).val

def baseUnit (u : I) : Map (discrete Unit) (R.obj (1,C.pt)) :=
  hold _ (e u).val

def ActionL (u : I) (r : C.Obj) (v : I) :=
  ∃ (K : Simp) (l w : Map K (band B r u v).toSimp), HEquiv l ∧ HEquiv w ∧
    (triangle R r).Forms (hold K (atUnit B e u r))
      (l.thenMap (band B r u v).incl) (w.thenMap (band B r u v).incl)

def ActionR (u : I) (r : C.Obj) (v : I) :=
  ∃ (K : Simp) (l w : Map K (band B r v u).toSimp), HEquiv l ∧ HEquiv w ∧
    (triangle R r).Forms (l.thenMap (band B r v u).incl)
      (hold K (atUnit B e u r)) (w.thenMap (band B r v u).incl)

structure UnitLaws : Prop where
  idem : ∀ u, (triangle R C.pt).Forms (baseUnit B e u) (baseUnit B e u) (baseUnit B e u)
  left : ∀ u r v, ActionL B e u r v
  right : ∀ u r v, ActionR B e u r v

theorem move_unit (a : Obj (rectified R)) (r : C.Obj) :
    ((arrowMap B).val r).app (atUnit B e (name B a) r) =
      ((move r a).app (pushUnit B e a)).val :=
  (arrowMap B).natural (C.last r) _

theorem hold_move (a : Obj (rectified R)) (r : C.Obj) (K : Simp) :
    (hold K (atUnit B e (name B a) r)).thenMap ((arrowMap B).val r) =
      forget (hold K ((move r a).app (pushUnit B e a))) := by
  exact (hold_apply _ _).trans ((congrArg (hold K) (move_unit B e a r)).trans
    (hold_apply ((move r a).app (pushUnit B e a)) (room a a r).incl).symm)

theorem hold_fixed (a : Obj (rectified R)) :
    (baseUnit B e (name B a)).thenMap ((arrowMap B).val C.pt) =
      forget (hold (discrete Unit) (pushUnit B e a)) :=
  (hold_apply _ _).trans (hold_apply (pushUnit B e a) (room a a C.pt).incl).symm

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
