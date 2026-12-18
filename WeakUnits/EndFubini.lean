module
public import WeakUnits.EndCurrying
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # Fubini isomorphism for simplicial homotopy ends -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

namespace Fubini

variable {a b c d x y : J.Obj} {t u v z : K.Obj} {E F G : Bifunctor (product J K)}

theorem recover (f : (outer E).hoend.obj k) (p : String J n) (t : Arrow n k)
    (q : String K m) (u : Arrow m n) :
    (f.val p t trivial).val q u trivial =
      ((shift E (p.front u) (p.rear u)).on q).app
        ((f.val (p.res u) (u.comp t) trivial).val q (Arrow.ident _) trivial) :=
  congrArg (fun z : (inner E p.first p.last).hoend.obj m =>
    z.val q (Arrow.ident _) trivial) (f.natural u p t trivial)

theorem joined (f : (outer E).hoend.obj k) (p : String J n) (q : String K n)
    (u : Arrow m n) (t : Arrow n k) :
    (E.atString (pair p q)).act u ((f.val p t trivial).val q (Arrow.ident _) trivial) =
      (E.move (pair p q) u).app ((f.val (p.res u) (u.comp t) trivial).val (q.res u) (Arrow.ident _) trivial) := by
  refine ((f.val p t trivial).natural u q (Arrow.ident n) trivial).trans ?_
  refine (congrArg _ (recover f p t (q.res u) u)).trans ?_
  exact ((shift E (p.front u) (p.rear u)).comm q u _).symm.trans (move_pair E p q u _).symm

def uncurry (E : Bifunctor (product J K)) : Map (outer E).hoend E.hoend where
  app f := ⟨fun p t _ => (f.val (left p) t trivial).val (right p) (Arrow.ident _) trivial,
    fun u p t _ => joined f (left p) (right p) u t⟩
  natural _ _ := rfl

def iso (E : Bifunctor (product J K)) : SimpIso E.hoend (outer E).hoend where
  to := curry E
  inv := uncurry E
  left f := by
    apply Family.ext
    intro n p u h
    refine Eq.trans ?_ (E.unit (f.val p u h))
    exact same (Prod.ext ((left p).front_id) rfl) (Prod.ext ((left p).unit n _) rfl)
  right f := Family.ext fun p t _ => Family.ext fun q v _ => (recover f p t q v).symm

end Fubini
end Bifunctor
end WeakUnits.Bar
