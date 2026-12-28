module
public import WeakUnits.RectangleRestriction

@[expose] public section

/-! # Natural comparison squares before and after rectangular restriction -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
namespace Grid
open Rect.Multi (truncated model)
open Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets tuples_iff)
namespace Fibres
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Multi (Fold)
open Pasting (Simp Map)
variable {n m k : Nat}
  {X : Pre (theta n)} {U : Pre (product n)}
variable {Y : Pre (theta n)} {V : Pre (product n)}
  {p : Bridge X U} {q : Bridge Y V}

structure Square (p : Bridge X U) (q : Bridge Y V) where
  left : Transform X Y
  right : Transform U V
  comm : p.map.thenMap right = (left.pull (rho n).toFun).thenMap q.map

def thetaSquare {X Y : (spaces n).Obj} (f : (spaces n).Hom X Y) :
    Square (fromTheta X) (fromTheta Y) where
  left := f
  right := (restrictGrid n).map f
  comm := Row.replace_natural (f.pull (rho n).toFun)

def gridSquare {U V : (models n).Obj} (f : (models n).Hom U V) :
    Square (fromGrid U) (fromGrid V) where
  left := (extendGrid n).map f
  right := f
  comm := ((rho n).eval_natural f).symm

namespace Square
variable (s : Square p q)

theorem component (t : (product n).Obj) (x : ((multi X).obj t).obj k) :
    (s.right.val t).app ((p.map.val t).app x) =
      (q.map.val t).app ((s.left.val ((rho n).obj t)).app x) :=
  congrArg (fun f => (f.val t).app x) s.comm

theorem detects (t : (product n).Obj) : HEquiv (s.right.val t) ↔
    HEquiv (s.left.val ((rho n).obj t)) := by
  have h : (p.map.val t).thenMap (s.right.val t) =
      (s.left.val ((rho n).obj t)).thenMap (q.map.val t) :=
    congrArg (fun f => f.val t) s.comm
  exact ⟨fun w => HEquiv.cancel_right (q.equiv t) (h ▸ (p.equiv t).comp w),
    fun w => HEquiv.cancel_left (p.equiv t) (h.symm ▸ w.comp (q.equiv t))⟩

end Square

end Fibres
end Grid
end
end WeakUnits.Theta.Direct
