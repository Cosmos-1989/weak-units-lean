module
public import WeakUnits.EndRestriction

@[expose] public section

/-! # Evaluating a coherent map on an arbitrary string of a comma category -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

variable (r : (derived L T).obj n)

def eval (p : Strand V m) (u : Arrow m n) (x : (L.obj p.last).obj m) :
    (T.obj p.first).obj m :=
  (r.val p u trivial).app (m := m) (x,Arrow.ident m)

theorem eval_at (p : Strand V m) (u : Arrow m n) (v : Arrow k m)
    (x : (L.obj p.last).obj k) :
    (r.val p u trivial).app (m := k) (x,v) =
      (T.act (p.front v).val (p.front v).property).app
        (eval r (p.res v) (v.comp u) ((L.act (p.rear v).val (p.rear v).property).app x)) :=
  congrArg (fun h : ((mapping L T).atString p).obj k => h.app (m := k) (x,Arrow.ident k))
    (r.natural v p u trivial)

theorem eval_move (p : Strand V m) (u : Arrow m n) (v : Arrow k m)
    (x : (L.obj p.last).obj m) :
    (T.obj p.first).act v (eval r p u x) =
      (T.act (p.front v).val (p.front v).property).app
        (eval r (p.res v) (v.comp u)
          ((L.act (p.rear v).val (p.rear v).property).app ((L.obj p.last).act v x))) :=
  ((r.val p u trivial).natural v (x,Arrow.ident m)).symm.trans (eval_at r p u v _)

def feed (P : Space W) (p : Bar.String (Slice.cat F x) m)
    (a : (P.obj x).obj k) (u : Arrow m k) :
    (P.obj (F.obj p.last.src)).obj m := (P.act p.last.arrow p.last.pos).app ((P.obj x).act u a)

theorem feed_move (P : Space W) (p : Bar.String (Slice.cat F x) m)
    (a : (P.obj x).obj k) (u : Arrow m k) (v : Arrow l m) :
    ((P.pull F).act (p.rear v).leg (p.rear v).mem).app
      ((P.obj (F.obj p.last.src)).act v (feed P p a u)) = feed P (p.res v) a (v.comp u) := by
  refine Eq.trans (congrArg ((P.pull F).act (p.rear v).leg (p.rear v).mem).app
    ((P.act p.last.arrow p.last.pos).natural v _).symm) ?_
  exact (congrArg (fun b => ((P.pull F).act (p.rear v).leg (p.rear v).mem).app
    ((P.act p.last.arrow p.last.pos).app b)) ((P.obj x).comp v u a)).trans
      (Boundary.compat a _ (p.rear v))

end Ran
end Positive
end WeakUnits.Theta
