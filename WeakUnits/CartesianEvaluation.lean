module
public import WeakUnits.ConstantCone

@[expose] public section

/-! # Fibrewise evaluation of coherent limits on a contracted category -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

variable {S : Diagram J}
open Pasting.Fork (Pair)

namespace Deform
open Pasting.Over (Cartesian)
variable {F G : Fun J J} {x : J.Obj} (f : NatMap P Q)

variable (x : J.Obj) (a : Change (ident J) G) (b : Change (constant J x) G)

theorem evaluated (x : J.Obj) (t : P.limit.obj n) :
    (f.val x).app ((P.eval x).app t) = (Q.eval x).app (f.onLimit.app t) := rfl

include a b

theorem at_fibre (l : ∀ j, KanFibration (f.val j)) (u : ∀ j, KanObject (Q.obj j))
    (p : CartesianAlong f a) (q : CartesianAlong f b) :
    Cartesian f.onLimit (f.val x) (evaluated f x) := by
  let F := constant J x
  have c := (forward f b l u q).mpr ((forward f a l u p).mp (start f))
  intro t
  have e := Pasting.Over.equiv (f.reindex F).onLimit (f.val x)
    (evaluated (f.reindex F) x) (x := (Q.restrict F).app t) rfl
    ((f.reindex F).kan fun _ => l _) (l x) (limit_kan (P := Q.reindex F) fun _ => u x) (u x)
    (evaluate_const P x a b) (evaluate_const Q x a b)
  exact (c t).comp e

theorem restriction_equiv (l : ∀ j, KanFibration (f.val j)) (u : ∀ j, KanObject (Q.obj j))
    (p : CartesianAlong f a) (q : CartesianAlong f b) (h : HEquiv (Q.eval x)) :
    HEquiv (P.eval x) :=
  MappingPath.by_fibres f.onLimit (f.val x) (evaluated f x) (f.kan l) (l x)
    (limit_kan u) (u x) h (at_fibre f x a b l u p q)


end Deform
end Diagram
end WeakUnits.Bar
