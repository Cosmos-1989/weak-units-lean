module
public import WeakUnits.SuspendedMap

@[expose] public section

/-! # Suspension transfers lifting problems with fixed endpoints to the ambient diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace TwoPoints
noncomputable section
variable {P Q : Pre C} {R T U : Shape C} {i : Fin 2} {j : Fin R.len}

open Boundary (under)
open Outer (ob)
variable {X : Pre (wreath C)} {b : Fin 2 → (ob X).obj 0} {v : Transform P (under X)}

def back (w : Transform (extend P) X) : Transform P (under X) where
  val x := ((elem P).val x).thenMap (w.val (susp x))
  natural f t := (congrArg (w.val _).app ((elem P).natural f t)).trans (w.natural _ _)

def vertices (w : Transform (extend P) X) (i : Fin 2) : (ob X).obj 0 :=
  (w.val (pt C)).app (m := 0) (Cell.point i)

theorem fixed (w : Transform (extend P) X) : Fixed (vertices w) (back w) := by
  intro x n t i
  exact (w.natural _ _).symm.trans ((congrArg (w.val _).app (elem_side t i)).trans
    ((w.val (pt C)).natural (Arrow.drop n) (Cell.point i)))

theorem push_vertices (h : Fixed b v) (i) : vertices (push h) i = b i :=
  (congrArg (fun g => (X.act g).app ((ob X).constant (b i) 0))
    ((wreath C).unique ((wreath C).unit (pt C))).symm).trans
      ((X.ident _).trans ((ob X).constant_zero _))

theorem back_push (h : Fixed b v) : back (push h) = v :=
  Transform.ext fun _ _ t => (eval_read h (Theta.unit _) t).trans (X.ident _)

theorem back_natural (f : Transform P Q) (w : Transform (extend Q) X) :
    back ((map f).thenMap w) = f.thenMap (back w) :=
  Transform.ext fun _ _ t => congrArg (w.val _).app (send_read f _ t)

theorem extend_relative (f : Transform P Q) (h : Fixed b v) (w : Transform (extend Q) X)
    (e : (map f).thenMap w = push h) :
    Fixed b (back w) ∧ f.thenMap (back w) = v := by
  have s : vertices w = b :=
    funext fun i => (congrArg (fun q => vertices q i) e).trans (push_vertices h i)
  exact ⟨s ▸ fixed w,(back_natural f w).symm.trans
    ((congrArg back e).trans (back_push h))⟩
end
end TwoPoints
end Positive
end WeakUnits.Theta
